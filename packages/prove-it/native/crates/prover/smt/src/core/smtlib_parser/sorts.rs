use super::{
    AstManager, SExprId, SORT_BOOL, SORT_INT, SORT_REAL, SmtError, SmtlibParser, Sort, SortDecl,
};
use crate::core::script_subset::is_builtin_sort_name;
use crate::core::smtlib_sorts::SortContext;

impl<'a> SortContext<'a, Sort> for SmtlibParser<'a> {
    fn sort_symbol(&self, id: usize) -> Option<&'a str> {
        self.identifier(Some(id)).ok()
    }

    fn sort_list(&self, id: usize) -> Option<&[usize]> {
        self.get_list(Some(id))
    }

    fn sort_decl(&self, name: &str) -> Option<&SortDecl<'a, Sort>> {
        match name {
            "Bool" => Some(&SortDecl::Fixed(SORT_BOOL)),
            "Int" if self.ints_enabled => Some(&SortDecl::Fixed(SORT_INT)),
            "Real" if self.arith_enabled => Some(&SortDecl::Fixed(SORT_REAL)),
            _ => self
                .commands
                .iter()
                .rev()
                .find_map(|scope| scope.sorts.get(name)),
        }
    }
}

impl<'a> SmtlibParser<'a> {
    pub(super) fn add_sort(
        &mut self,
        name: &'a str,
        decl: SortDecl<'a, Sort>,
    ) -> Result<(), SmtError> {
        if is_builtin_sort_name(name) || self.sort_decl(name).is_some() {
            return Err(SmtError::Parse(format!("sort {name} is already declared")));
        }
        self.commands.last_mut().unwrap().sorts.insert(name, decl);
        Ok(())
    }

    pub(super) fn define_sort(
        &mut self,
        command: SExprId,
        list: &[SExprId],
    ) -> Result<(), SmtError> {
        let [_, name, params, body] = *list else {
            return Err(SmtError::Parse("invalid sort definition".into()));
        };
        let name = self.identifier(Some(name))?;
        let decl = self.alias(command, params, body).map_err(SmtError::Parse)?;
        self.add_sort(name, decl)
    }

    pub(super) fn parse_sort(
        &mut self,
        m: &mut AstManager,
        id: Option<SExprId>,
    ) -> Result<Sort, SmtError> {
        let id = id.ok_or_else(|| SmtError::Parse("expected a symbol".into()))?;
        let mut cache = std::mem::take(&mut self.sort_instances);
        let result = self.instantiate_sort(id, &mut cache, |name, _| m.mk_sort(name));
        self.sort_instances = cache;
        self.has_real_sort |= result == Ok(SORT_REAL);
        result.map_err(SmtError::Parse)
    }
}
