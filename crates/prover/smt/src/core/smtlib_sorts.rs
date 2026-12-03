use std::collections::{HashMap, HashSet};
use std::hash::Hash;

#[derive(Clone)]
pub(super) enum SortDecl<'a, S> {
    Fixed(S),
    Constructor {
        id: usize,
        arity: usize,
    },
    Alias {
        id: usize,
        params: Vec<Option<&'a str>>,
        body: usize,
    },
}

impl<S> SortDecl<'_, S> {
    fn arity(&self) -> usize {
        match self {
            Self::Fixed(_) => 0,
            Self::Constructor { arity, .. } => *arity,
            Self::Alias { params, .. } => params.len(),
        }
    }
}

enum Task<'a, S> {
    Visit(usize),
    Apply(&'a str, &'a SortDecl<'a, S>),
    Cache((usize, Vec<S>)),
}

pub(super) trait SortContext<'a, S: Copy + Eq + Hash> {
    fn sort_symbol(&self, id: usize) -> Option<&'a str>;
    fn sort_list(&self, id: usize) -> Option<&[usize]>;
    fn sort_decl(&self, name: &str) -> Option<&SortDecl<'a, S>>;

    fn sort_app(&self, id: usize) -> Result<(&'a str, &[usize]), String> {
        let (head, args) = match self.sort_list(id) {
            Some([head, args @ ..]) if !args.is_empty() => (*head, args),
            Some(_) => return Err("invalid sort application".into()),
            None => (id, &[][..]),
        };
        Ok((self.sort_symbol(head).ok_or("expected a sort name")?, args))
    }

    fn alias(&self, id: usize, params: usize, body: usize) -> Result<SortDecl<'a, S>, String> {
        let mut names = HashSet::new();
        let mut bindings = Vec::new();
        for &param in self.sort_list(params).ok_or("expected sort parameters")? {
            let name = self.sort_symbol(param).ok_or("invalid sort parameter")?;
            if crate::core::script_subset::is_builtin_sort_name(name)
                && self.sort_decl(name).is_none()
            {
                return Err(format!("unavailable sort parameter {name}"));
            }
            if !names.insert(name) {
                return Err(format!("duplicate sort parameter {name}"));
            }
            // Z3 resolves existing sort declarations before the new parameter.
            bindings.push(self.sort_decl(name).is_none().then_some(name));
        }
        let mut pending = vec![body];
        while let Some(id) = pending.pop() {
            let (name, args) = self.sort_app(id)?;
            let arity = if bindings.contains(&Some(name)) {
                0
            } else {
                self.sort_decl(name)
                    .ok_or_else(|| format!("unknown sort {name}"))?
                    .arity()
            };
            if arity != args.len() {
                return Err(format!("wrong arity for sort {name}"));
            }
            pending.extend(args.iter().rev());
        }
        Ok(SortDecl::Alias {
            id,
            params: bindings,
            body,
        })
    }

    fn instantiate_sort(
        &self,
        id: usize,
        cache: &mut HashMap<(usize, Vec<S>), S>,
        mut allocate: impl FnMut(&str, usize) -> S,
    ) -> Result<S, String> {
        let mut tasks = vec![Task::Visit(id)];
        let mut params: Vec<(&[Option<&str>], Vec<S>)> = Vec::new();
        let mut results = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(id) => {
                    let (name, args) = self.sort_app(id)?;
                    if let Some((names, values)) = params.last()
                        && let Some(index) = names.iter().position(|&param| param == Some(name))
                    {
                        if !args.is_empty() {
                            return Err(format!("wrong arity for sort {name}"));
                        }
                        results.push(values[index]);
                        continue;
                    }
                    let def = self
                        .sort_decl(name)
                        .ok_or_else(|| format!("unknown sort {name}"))?;
                    if args.len() != def.arity() {
                        return Err(format!("wrong arity for sort {name}"));
                    }
                    tasks.push(Task::Apply(name, def));
                    tasks.extend(args.iter().rev().map(|id| Task::Visit(*id)));
                }
                Task::Apply(name, def) => {
                    let (id, arity) = match def {
                        SortDecl::Fixed(sort) => {
                            results.push(*sort);
                            continue;
                        }
                        SortDecl::Constructor { id, arity } => (*id, *arity),
                        SortDecl::Alias { id, params, .. } => (*id, params.len()),
                    };
                    let key = (id, results.split_off(results.len() - arity));
                    if let Some(sort) = cache.get(&key) {
                        results.push(*sort);
                    } else if let SortDecl::Alias {
                        params: names,
                        body,
                        ..
                    } = def
                    {
                        params.push((names, key.1.clone()));
                        tasks.push(Task::Cache(key));
                        tasks.push(Task::Visit(*body));
                    } else {
                        let sort = allocate(name, cache.len());
                        cache.insert(key, sort);
                        results.push(sort);
                    }
                }
                Task::Cache(key) => {
                    params.pop();
                    cache.insert(key, *results.last().unwrap());
                }
            }
        }
        Ok(results[0])
    }
}
