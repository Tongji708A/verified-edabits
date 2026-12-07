import Mathlib.Data.Int.Basic

namespace VerifiedEdaBits.EdaBitsSoundnessExtractor

/-- Dropping the wrap term `2^{k - m} * [c < r]` from a right shift by `m`
moves the opened truncation by a full high block: here `k = 8`, `m = 2`,
`M = 256`, `S = 4`, secret `x = 12` (true quotient `3`), mask `r = 252`,
opened `c = (12 + 252) % 256 = 8`. The naive residue is `195`, which is
`-64 ≡ 192 (mod 256)` away from `3`. Restoring `+ 64 * [8 < 252]`
recovers `3`. The low-bit carry `(12 % 4 + 252 % 4 ≥ 4)` is `0`. -/
theorem omitting_wrap_borrow_term_causes_off_by_2_pow_k_minus_m_truncation_error :
    let k : ℕ := 8
    let M : ℕ := 2 ^ k
    let m : ℕ := 2
    let S : ℕ := 2 ^ m
    let shift : ℕ := 2 ^ (k - m)
    let x : ℕ := 12
    let r : ℕ := 252
    let c : ℕ := (x + r) % M
    let naiveTrunc : ℕ := (c / S + M - r / S) % M
    let wrap : ℕ := if c < r then 1 else 0
    let lowCarry : ℕ := if S ≤ x % S + r % S then 1 else 0
    let exactCore : ℕ := (c / S + shift * wrap + M - r / S) % M
    M = 256 ∧ S = 4 ∧ shift = 64 ∧ r < M ∧ c = 8 ∧
      naiveTrunc = 195 ∧ naiveTrunc ≠ x / S ∧
      wrap = 1 ∧ lowCarry = 0 ∧
      (c / S + shift * 1 + M - r / S) % M = 3 ∧
      exactCore = 3 ∧ exactCore = x / S := by
  decide

/-- A dealer who publishes `r_A = 100` while the bit shares reconstruct
`r_bits = 0` opens `c = (10 + 100) % 256 = 110`. Comparing against the bits
yields `decide (110 < 0) = false`, and `c - r_bits = 110 ≠ 10`, so the
perceived secret is shifted by `+100` unless a bucket check forces
`r_A = r_bits`. -/
theorem inconsistent_malicious_edabit_flips_comparison_decision_without_cut_and_choose :
    let M : ℕ := 256
    let x : ℕ := 10
    let rA : ℕ := 100
    let rBits : ℕ := 0
    let c : ℕ := (x + rA) % M
    rA ≠ rBits ∧ c = 110 ∧ decide (c < rBits) = false ∧
      c - rBits = 110 ∧ c - rBits ≠ x := by
  decide

/-- One inconsistent pair inside a sacrificed bucket makes the opened sums disagree. -/
theorem bucket_sacrifice_catches_inconsistent_pair_sum
    (rA1 rB1 rA2 rB2 : ℕ) (hMismatch : rA1 ≠ rB1) (hMatch : rA2 = rB2) :
    rA1 + rA2 ≠ rB1 + rB2 := by
  omega

/-- A secret sitting just below the modulus, here `-4 ≡ 252 (mod 256)`,
plus a small mask `r = 10` already crosses `256`, so the wrap bit is forced. -/
theorem signed_negative_value_wraps_with_high_probability_making_wrap_bit_mandatory :
    let xNeg : ℕ := 256 - 4
    let r : ℕ := 10
    (xNeg : ℤ) = -4 + (256 : ℤ) ∧ 256 ≤ xNeg + r := by
  decide

end VerifiedEdaBits.EdaBitsSoundnessExtractor
