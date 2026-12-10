fn select_readings(xs: &[u32]) -> Vec<u32> {
    xs.iter().copied().filter(|&x| x >= 5).collect()
}

fn main() {
    let out = select_readings(&[2, 7, 5, 2, 9, 5]);
    println!("{}", out.iter().map(u32::to_string).collect::<Vec<_>>().join(" "));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_case_keeps_order_and_duplicates() {
        assert_eq!(select_readings(&[2, 7, 5, 2, 9, 5]), [7, 5, 9, 5]);
    }

    #[test]
    fn finite_lists_and_every_split() {
        let alphabet = [4, 5, 9];
        for n in 0..=7 {
            for mut key in 0..3_usize.pow(n) {
                let xs: Vec<_> = (0..n).map(|_| {
                    let x = alphabet[key % 3];
                    key /= 3;
                    x
                }).collect();

                let out = select_readings(&xs);
                assert_eq!(select_readings(&out), out);
                for k in 0..=xs.len() {
                    let (a, b) = xs.split_at(k);
                    assert_eq!([select_readings(a), select_readings(b)].concat(), out);
                }
            }
        }
    }
}
