// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::Zero;

pub(crate) fn nat_sub(x: BigUint, y: BigUint) -> BigUint {
    if y > x { BigUint::zero() } else { x - y }
}

pub(crate) fn nat_div(x: BigUint, y: BigUint) -> BigUint {
    if y.is_zero() { BigUint::zero() } else { x / y }
}

pub(crate) fn nat_mod(x: BigUint, y: BigUint) -> BigUint {
    if y.is_zero() { x } else { x % y }
}

pub(crate) fn nat_gcd(x: &BigUint, y: &BigUint) -> BigUint {
    x.gcd(y)
}

pub(crate) fn nat_xor(x: &BigUint, y: &BigUint) -> BigUint {
    x ^ y
}

fn shift_amount(y: &BigUint) -> Option<u64> {
    u64::try_from(y).ok()
}

pub(crate) fn nat_shl(x: BigUint, y: &BigUint) -> BigUint {
    if x.is_zero() {
        return x;
    }
    let sh = shift_amount(y).expect("Nat.shiftLeft: shift does not fit in a machine word");
    x << sh
}

pub(crate) fn nat_shr(x: BigUint, y: &BigUint) -> BigUint {
    if y >= &BigUint::from(x.bits()) {
        return BigUint::zero();
    }
    x >> u64::try_from(y).unwrap()
}

pub(crate) fn nat_land(x: BigUint, y: BigUint) -> BigUint {
    x & y
}
pub(crate) fn nat_lor(x: BigUint, y: BigUint) -> BigUint {
    x | y
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigRng010;
    use num_bigint::BigUint;
    use num_traits::{One, Zero};

    fn pred(x: BigUint) -> BigUint {
        if x == BigUint::zero() {
            x
        } else {
            x - BigUint::one()
        }
    }

    /*
    ```
    theorem Nat.div_le_self (n : Nat) (k : Nat) : n / k ≤ n
    ```
     */
    #[test]
    fn nat_div_le_self() {
        let mut rng = rand::rng();
        for size in 0..1024 {
            for _ in 0..10 {
                let (n, k) = (rng.random_biguint(size), rng.random_biguint(size));
                assert!(nat_div(n.clone(), k) <= n);
            }
        }
    }

    /// Test that the theorem defining natural number division in Lean 4
    /// is equal to `nat_div`, where `nat_div` is the "fast" operation
    /// on the bignum type we're using. This is mostly just a mental health
    /// check relative to `nat_div`.
    ///
    /// `x / y = if 0 < y ∧ y ≤ x then (x - y) / y + 1 else 0`
    #[test]
    fn nat_div_eq() {
        fn nat_div_eq_f(x: BigUint, y: BigUint) -> BigUint {
            if BigUint::zero() < y && y <= x {
                nat_div_eq_f(x - y.clone(), y) + BigUint::one()
            } else {
                BigUint::zero()
            }
        }
        let mut rng = rand::rng();
        for size in 0..8 {
            for _ in 0..32 {
                let (x, y) = (rng.random_biguint(size), rng.random_biguint(size));
                assert_eq!(nat_div_eq_f(x.clone(), y.clone()), nat_div(x, y));
            }
        }
    }

    #[test]
    fn nat_shr_eq() {
        //def shiftRight : @& Nat → @& Nat → Nat
        //  | n, 0 => n
        //  | n, succ m => shiftRight n m / 2
        // m >>> n = m / 2 ^ n
        fn nat_shr_eq_f(x: BigUint, y: BigUint) -> BigUint {
            if y.is_zero() {
                x
            } else {
                nat_shr_eq_f(x, y - BigUint::one()) / BigUint::from(2u8)
            }
        }
        assert_eq!(
            nat_shr(BigUint::from(4u8), &BigUint::from(2u8)),
            BigUint::one()
        );
        assert_eq!(
            nat_shr(BigUint::from(8u8), &BigUint::from(2u8)),
            BigUint::from(2u8)
        );
        assert_eq!(
            nat_shr(BigUint::from(8u8), &BigUint::from(3u8)),
            BigUint::one()
        );
        assert_eq!(
            nat_shr(BigUint::from(0u8), &BigUint::from(3u8)),
            BigUint::zero()
        );
        let mut rng = rand::rng();
        for size in 0..8 {
            for _ in 0..32 {
                let (x, y) = (rng.random_biguint(size), rng.random_biguint(size % 6));
                assert_eq!(nat_shr_eq_f(x.clone(), y.clone()), nat_shr(x, &y));
            }
        }
    }

    #[test]
    fn nat_shl_eq() {
        // def shiftLeft : @& Nat → @& Nat → Nat
        //   | n, 0 => n
        //   | n, succ m => shiftLeft (2*n) m
        // a <<< b = a * 2 ^ b
        fn nat_shl_eq_f(x: BigUint, y: BigUint) -> BigUint {
            if y.is_zero() {
                x
            } else {
                nat_shl_eq_f(BigUint::from(2u8) * x, y - BigUint::one())
            }
        }
        assert_eq!(
            nat_shl(BigUint::one(), &BigUint::from(2u8)),
            BigUint::from(4u8)
        );
        assert_eq!(
            nat_shl(BigUint::one(), &BigUint::from(3u8)),
            BigUint::from(8u8)
        );
        assert_eq!(
            nat_shl(BigUint::zero(), &BigUint::from(3u8)),
            BigUint::zero()
        );
        assert_eq!(
            nat_shl(BigUint::from(0xf1_u32), &BigUint::from(4u8)),
            BigUint::from(0xf10_u32)
        );

        let mut rng = rand::rng();
        for size in 0..8 {
            for _ in 0..32 {
                let (x, y) = (rng.random_biguint(size), rng.random_biguint(size % 6));
                assert_eq!(nat_shl_eq_f(x.clone(), y.clone()), nat_shl(x, &y));
            }
        }
    }

    #[test]
    fn nat_sub_eq() {
        fn nat_sub_eq_f(x: BigUint, y: BigUint) -> BigUint {
            if BigUint::zero() == y {
                x
            } else {
                pred(nat_sub_eq_f(x, y - BigUint::one()))
            }
        }
        let mut rng = rand::rng();
        for size in 0..8 {
            for _ in 0..32 {
                let (x, y) = (rng.random_biguint(size), rng.random_biguint(size));
                assert_eq!(nat_sub_eq_f(x.clone(), y.clone()), nat_sub(x, y));
            }
        }
    }

    /// Test that the theorem defining natural number mod in Lean 4
    /// is equal to `nad_mod`, where `nat_mod` is the "fast" operation
    /// on the bignum type we're using. This is mostly just a mental health
    /// check relative to `nat_mod`.
    ///
    /// `x % y = if 0 < y ∧ y ≤ x then (x - y) % y else x`
    #[test]
    fn nat_mod_eq() {
        fn nat_mod_eq_f(x: BigUint, y: BigUint) -> BigUint {
            if BigUint::zero() < y && y <= x {
                nat_mod_eq_f(x - y.clone(), y)
            } else {
                x
            }
        }
        let mut rng = rand::rng();
        for size in 0..8 {
            for _ in 0..32 {
                let (x, y) = (rng.random_biguint(size), rng.random_biguint(size));
                assert_eq!(nat_mod_eq_f(x.clone(), y.clone()), nat_mod(x, y));
            }
        }
    }

    //.. Nat.div_add_mod (m : Nat) (n : Nat) :
    //n * (m / n) + m % n = m
    #[test]
    fn nat_div_add_mod() {
        let mut rng = rand::rng();
        for size in 0..128 {
            for _ in 0..32 {
                let (n, m) = (rng.random_biguint(size), rng.random_biguint(size));
                let m_div_n = nat_div(m.clone(), n.clone());
                let m_mod_n = nat_mod(m.clone(), n.clone());
                let nat_mul_div = n.clone() * m_div_n;
                assert_eq!((nat_mul_div + m_mod_n), m);
            }
        }
    }
    /*
    theorem Nat.mod_eq_sub_mod {a : Nat} {b : Nat} (h : a ≥ b) :
    a % b = (a - b) % b
     */
    #[test]
    fn nat_mod_eq_sub_mod() {
        let mut rng = rand::rng();
        for size in 0..128 {
            let mut iterations = 0;
            while iterations < 32 {
                let (a, b) = (rng.random_biguint(size), rng.random_biguint(size));
                if a >= b {
                    iterations += 1;
                    assert_eq!(
                        nat_mod(a.clone(), b.clone()),
                        nat_mod(a.clone() - b.clone(), b)
                    );
                } else {
                    assert!(b > a);
                }
            }
        }
    }
}
