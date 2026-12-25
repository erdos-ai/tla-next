// Ported from Z3 (src/math/lp/static_matrix.h, src/math/lp/static_matrix_def.h), MIT license, see
// z3-license.txt.
use prove_num::Rational;

use crate::lp::lar_term::LarTerm;

const NO_OFFSET: usize = usize::MAX;

fn get_term_cells(term: &LarTerm) -> Vec<(usize, Rational)> {
    term.iter()
        .map(|entry| (entry.0, entry.1.clone()))
        .collect()
}

fn erase_from_index(index: &mut Vec<usize>, column: usize) {
    if let Some(position) = index.iter().position(|entry| *entry == column) {
        index.remove(position);
    }
}

#[derive(Clone, Debug)]
pub struct RowCell {
    pub column: usize,
    pub offset: usize,
    pub coeff: Rational,
}

#[derive(Clone, Copy, Debug)]
pub struct ColumnCell {
    pub row: usize,
    pub offset: usize,
}

#[derive(Default)]
pub struct StaticMatrix {
    pub rows: Vec<Vec<RowCell>>,
    pub columns: Vec<Vec<ColumnCell>>,
    row_offsets: Vec<usize>,
}

impl StaticMatrix {
    pub fn new() -> StaticMatrix {
        StaticMatrix::default()
    }

    pub fn get_row_count(&self) -> usize {
        self.rows.len()
    }

    pub fn get_column_count(&self) -> usize {
        self.columns.len()
    }

    pub fn get_val(&self, cell: &ColumnCell) -> &Rational {
        &self.rows[cell.row][cell.offset].coeff
    }

    pub fn add_row(&mut self) {
        self.rows.push(Vec::new());
    }

    pub fn add_column(&mut self) {
        self.columns.push(Vec::new());
        self.row_offsets.push(NO_OFFSET);
    }

    pub fn pop_column(&mut self) {
        self.columns.pop();
        self.row_offsets.pop();
    }

    pub fn add_columns_up_to(&mut self, column: usize) {
        while column >= self.columns.len() {
            self.add_column();
        }
    }

    pub fn clear(&mut self) {
        self.rows.clear();
        self.columns.clear();
        self.row_offsets.clear();
    }

    pub fn set(&mut self, row: usize, column: usize, coeff: Rational) {
        if coeff.is_zero() {
            return;
        }
        self.add_new_element(row, column, coeff);
    }

    pub fn add_new_element(&mut self, row: usize, column: usize, coeff: Rational) {
        let column_offset = self.columns[column].len();
        self.rows[row].push(RowCell {
            column,
            offset: column_offset,
            coeff,
        });
        let row_offset = self.rows[row].len() - 1;
        self.columns[column].push(ColumnCell {
            row,
            offset: row_offset,
        });
    }

    pub fn remove_element(&mut self, row: usize, cell_offset: usize) {
        let column = self.rows[row][cell_offset].column;
        let column_offset = self.rows[row][cell_offset].offset;
        let row_offset = self.columns[column][column_offset].offset;
        let last_column_offset = self.columns[column].len() - 1;
        if column_offset != last_column_offset {
            let moved = self.columns[column][last_column_offset];
            self.columns[column][column_offset] = moved;
            self.rows[moved.row][moved.offset].offset = column_offset;
        }
        let last_row_offset = self.rows[row].len() - 1;
        if row_offset != last_row_offset {
            let tail = self.rows[row][last_row_offset].clone();
            self.columns[tail.column][tail.offset].offset = row_offset;
            self.rows[row][row_offset] = tail;
        }
        self.columns[column].pop();
        self.rows[row].pop();
    }

    fn scan_row_to_offsets(&mut self, row: usize) {
        for (index, cell) in self.rows[row].iter().enumerate() {
            self.row_offsets[cell.column] = index;
        }
    }

    pub fn pivot_row_to_row_given_cell(
        &mut self,
        pivot_row: usize,
        cell: ColumnCell,
        pivot_column: usize,
    ) {
        let target = cell.row;
        let alpha = self.get_val(&cell).neg();
        self.remove_element(target, cell.offset);
        self.scan_row_to_offsets(target);
        let previous_size = self.rows[target].len();
        let mut cancelled = 0;
        for index in 0..self.rows[pivot_row].len() {
            let column = self.rows[pivot_row][index].column;
            if column == pivot_column {
                continue;
            }
            let offset = self.row_offsets[column];
            if offset == NO_OFFSET {
                let coeff = alpha.mul(&self.rows[pivot_row][index].coeff);
                self.add_new_element(target, column, coeff);
                continue;
            }
            let product = self.rows[pivot_row][index].coeff.mul(&alpha);
            let target_cell = &mut self.rows[target][offset];
            target_cell.coeff = target_cell.coeff.add(&product);
            if target_cell.coeff.is_zero() {
                cancelled += 1;
            }
        }
        for index in 0..previous_size {
            let column = self.rows[target][index].column;
            self.row_offsets[column] = NO_OFFSET;
        }
        let mut index = previous_size;
        while index > 0 && cancelled > 0 {
            index -= 1;
            if !self.rows[target][index].coeff.is_zero() {
                continue;
            }
            self.remove_element(target, index);
            cancelled -= 1;
        }
    }

    pub fn multiply_row(&mut self, row: usize, alpha: &Rational) {
        for cell in &mut self.rows[row] {
            cell.coeff = cell.coeff.mul(alpha);
        }
    }

    pub fn divide_row(&mut self, row: usize, alpha: &Rational) {
        for cell in &mut self.rows[row] {
            cell.coeff = cell.coeff.div(alpha);
        }
    }

    pub fn add_rows(&mut self, alpha: &Rational, from: usize, to: usize) {
        let cells: Vec<(usize, Rational)> = self.rows[from]
            .iter()
            .map(|cell| (cell.column, cell.coeff.clone()))
            .collect();
        self.add_cells_to_row(to, &cells, alpha, NO_OFFSET);
    }

    pub fn pivot_row_to_row_given_cell_with_sign(
        &mut self,
        pivot_row: usize,
        cell: ColumnCell,
        pivot_column: usize,
        sign: i64,
    ) {
        let cells: Vec<(usize, Rational)> = self.rows[pivot_row]
            .iter()
            .map(|cell| (cell.column, cell.coeff.clone()))
            .collect();
        self.pivot_cells_to_row(&cells, cell, pivot_column, sign);
    }

    pub fn pivot_term_to_row_given_cell(
        &mut self,
        term: &LarTerm,
        cell: ColumnCell,
        pivot_column: usize,
        sign: i64,
    ) {
        self.pivot_cells_to_row(&get_term_cells(term), cell, pivot_column, sign);
    }

    pub fn add_term_to_row(&mut self, alpha: &Rational, term: &LarTerm, row: usize) {
        for entry in term.iter() {
            self.add_columns_up_to(entry.0);
        }
        self.add_cells_to_row(row, &get_term_cells(term), alpha, NO_OFFSET);
    }

    fn pivot_cells_to_row(
        &mut self,
        cells: &[(usize, Rational)],
        cell: ColumnCell,
        pivot_column: usize,
        sign: i64,
    ) {
        let target = cell.row;
        let alpha = self.get_val(&cell).neg().mul(&Rational::from_i64(sign));
        self.remove_element(target, cell.offset);
        self.add_cells_to_row(target, cells, &alpha, pivot_column);
    }

    fn add_cells_to_row(
        &mut self,
        row: usize,
        cells: &[(usize, Rational)],
        alpha: &Rational,
        skipped_column: usize,
    ) {
        self.scan_row_to_offsets(row);
        let previous_size = self.rows[row].len();
        for source in cells {
            if source.0 == skipped_column {
                continue;
            }
            let offset = self.row_offsets[source.0];
            if offset == NO_OFFSET {
                self.add_new_element(row, source.0, alpha.mul(&source.1));
            } else {
                let target_cell = &mut self.rows[row][offset];
                target_cell.coeff = target_cell.coeff.add(&source.1.mul(alpha));
            }
        }
        for index in 0..previous_size {
            let column = self.rows[row][index].column;
            self.row_offsets[column] = NO_OFFSET;
        }
        for index in (0..self.rows[row].len()).rev() {
            if self.rows[row][index].coeff.is_zero() {
                self.remove_element(row, index);
            }
        }
    }

    pub fn transpose_rows(&mut self, first: usize, second: usize) {
        self.rows.swap(first, second);
        for cell in &self.rows[first] {
            self.columns[cell.column][cell.offset].row = first;
        }
        for cell in &self.rows[second] {
            self.columns[cell.column][cell.offset].row = second;
        }
    }

    fn get_value_slot(
        &mut self,
        values: &mut Vec<Rational>,
        touched: &mut Vec<usize>,
        column: usize,
    ) -> usize {
        if self.row_offsets[column] == NO_OFFSET {
            self.row_offsets[column] = values.len();
            values.push(Rational::zero());
            touched.push(column);
        }
        self.row_offsets[column]
    }

    pub fn fill_last_row_with_pivoting(
        &mut self,
        term: &LarTerm,
        basic: usize,
        basis_heading: &[i64],
    ) {
        // The entries of the row: row_offsets gives a touched column's place in values.
        let mut values: Vec<Rational> = Vec::new();
        let mut touched: Vec<usize> = Vec::new();
        let mut index: Vec<usize> = Vec::new();
        let slot = self.get_value_slot(&mut values, &mut touched, basic);
        values[slot] = Rational::one();
        index.push(basic);
        for entry in term.iter() {
            let slot = self.get_value_slot(&mut values, &mut touched, entry.0);
            values[slot] = entry.1.neg();
            index.push(entry.0);
        }
        for pivot in 0..touched.len() {
            let column = touched[pivot];
            let row_index = basis_heading[column];
            if row_index < 0 {
                continue;
            }
            let alpha = std::mem::replace(&mut values[pivot], Rational::zero());
            if alpha.is_zero() {
                continue;
            }
            for cell_index in 0..self.rows[row_index as usize].len() {
                let cell_column = self.rows[row_index as usize][cell_index].column;
                if cell_column == column {
                    continue;
                }
                let slot = self.get_value_slot(&mut values, &mut touched, cell_column);
                let product = alpha.mul(&self.rows[row_index as usize][cell_index].coeff);
                let was_zero = values[slot].is_zero();
                values[slot] = values[slot].sub(&product);
                if was_zero {
                    index.push(cell_column);
                } else if values[slot].is_zero() {
                    erase_from_index(&mut index, cell_column);
                }
            }
            erase_from_index(&mut index, column);
        }
        let last_row = self.rows.len() - 1;
        for column in index {
            let slot = self.row_offsets[column];
            let value = std::mem::replace(&mut values[slot], Rational::zero());
            self.set(last_row, column, value);
        }
        for column in touched {
            self.row_offsets[column] = NO_OFFSET;
        }
        let last_column = self.columns.len() - 1;
        self.set(last_row, last_column, Rational::one());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::random_gen::RandomGen;

    impl StaticMatrix {
        /// fill_last_row_with_pivoting with a work vector as long as the row.
        fn fill_last_row_densely(&mut self, term: &LarTerm, basic: usize, basis_heading: &[i64]) {
            let mut work = vec![Rational::zero(); self.columns.len()];
            work[basic] = Rational::one();
            let mut index = vec![basic];
            for entry in term.iter() {
                work[entry.0] = entry.1.neg();
                index.push(entry.0);
            }
            for column in index.clone() {
                if basis_heading[column] < 0 || work[column].is_zero() {
                    continue;
                }
                let alpha = work[column].clone();
                for cell in &self.rows[basis_heading[column] as usize] {
                    if cell.column == column {
                        continue;
                    }
                    let was_zero = work[cell.column].is_zero();
                    work[cell.column] = work[cell.column].sub(&alpha.mul(&cell.coeff));
                    if was_zero {
                        index.push(cell.column);
                    } else if work[cell.column].is_zero() {
                        erase_from_index(&mut index, cell.column);
                    }
                }
                work[column] = Rational::zero();
                erase_from_index(&mut index, column);
            }
            let last_row = self.rows.len() - 1;
            for column in index {
                self.set(last_row, column, work[column].clone());
            }
            self.set(last_row, self.columns.len() - 1, Rational::one());
        }

        fn get_cells(&self) -> String {
            format!("{:?} {:?}", self.rows, self.columns)
        }

        fn pivot(&mut self, row: usize, cell_index: usize) {
            let column = self.rows[row][cell_index].column;
            let coeff = self.rows[row][cell_index].coeff.clone();
            self.divide_row(row, &coeff);
            while let Some(cell) = self.columns[column].iter().find(|cell| cell.row != row) {
                self.pivot_row_to_row_given_cell(row, *cell, column);
            }
        }
    }

    #[test]
    fn a_term_fills_its_row_as_with_a_dense_work_vector() {
        for seed in 0..20 {
            let mut random = RandomGen::new(seed);
            let mut next = |limit: usize| random.next() as usize % limit;
            let mut sparse = StaticMatrix::new();
            let mut dense = StaticMatrix::new();
            let mut heading: Vec<i64> = Vec::new();
            let mut basis: Vec<usize> = Vec::new();
            for _ in 0..12 {
                sparse.add_column();
                dense.add_column();
                heading.push(-1);
            }
            for _ in 0..60 {
                let basic = heading.len();
                let mut term = LarTerm::new();
                for _ in 0..=next(5) {
                    let coeff = Rational::from_i64(next(7) as i64 - 3);
                    term.add_monomial(&coeff, next(basic));
                }
                for matrix in [&mut sparse, &mut dense] {
                    matrix.add_row();
                    matrix.add_column();
                }
                heading.push(basis.len() as i64);
                basis.push(basic);
                sparse.fill_last_row_with_pivoting(&term, basic, &heading);
                dense.fill_last_row_densely(&term, basic, &heading);
                assert_eq!(sparse.get_cells(), dense.get_cells());
                assert!(sparse.row_offsets.iter().all(|offset| *offset == NO_OFFSET));

                let row = next(basis.len());
                let cell_index = next(sparse.rows[row].len());
                let entering = sparse.rows[row][cell_index].column;
                if entering != basis[row] {
                    sparse.pivot(row, cell_index);
                    dense.pivot(row, cell_index);
                    heading[basis[row]] = -1;
                    heading[entering] = row as i64;
                    basis[row] = entering;
                }
            }
        }
    }
}
