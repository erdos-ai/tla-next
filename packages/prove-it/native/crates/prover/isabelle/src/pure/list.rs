use std::rc::Rc;

pub struct ListCell<T> {
    pub head: T,
    pub tail: List<T>,
}

/// A list, `None` when empty.
pub type List<T> = Option<Rc<ListCell<T>>>;

pub fn cons<T>(head: T, tail: List<T>) -> List<T> {
    Some(Rc::new(ListCell { head, tail }))
}

pub fn list_iter<T>(list: &List<T>) -> impl Iterator<Item = &T> {
    std::iter::successors(list.as_deref(), |cell| cell.tail.as_deref()).map(|cell| &cell.head)
}

impl<T> Drop for ListCell<T> {
    fn drop(&mut self) {
        let mut tail = self.tail.take();
        while let Some(cell) = tail {
            tail = match Rc::try_unwrap(cell) {
                Ok(mut cell) => cell.tail.take(),
                Err(_) => None,
            };
        }
    }
}
