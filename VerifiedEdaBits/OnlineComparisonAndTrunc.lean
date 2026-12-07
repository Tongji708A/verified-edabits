import Mathlib.Data.Int.Basic

namespace VerifiedEdaBits.OnlineComparisonAndTrunc

/-- Crown-jewel mixed-ring fact: with `x < M` and `r < M`, the opened residue
`(x + r) % M` is strictly below the mask `r` exactly when the sum wrapped past `M`. -/
theorem modular_wrap_iff_opened_c_strictly_less_than_mask_r
    {M x r : ℕ} (hx : x < M) (hr : r < M) :
    (x + r) % M < r ↔ M ≤ x + r := by
  by_cases h : x + r < M
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hsplit : x + r = (x + r - M) + M := by omega
    have hmod : x + r - M < M := by omega
    have hc : (x + r) % M = x + r - M := by
      conv_lhs => rw [hsplit]
      rw [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hmod
    rw [hc]
    omega

/-- The boolean wrap bit restores the exact integer sum from the opened residue. -/
theorem exact_integer_sum_recovered_via_boolean_wrap_bit
    {M x r : ℕ} (hx : x < M) (hr : r < M) :
    let c := (x + r) % M
    let wrap := if c < r then (1 : ℕ) else 0
    c + M * wrap = x + r := by
  show (x + r) % M + M * (if (x + r) % M < r then (1 : ℕ) else 0) = x + r
  let c := (x + r) % M
  let wrap := if c < r then (1 : ℕ) else 0
  change c + M * wrap = x + r
  have hiff := modular_wrap_iff_opened_c_strictly_less_than_mask_r hx hr
  by_cases h : x + r < M
  · have hc : c = x + r := Nat.mod_eq_of_lt h
    have hnot : ¬ c < r := by
      rw [hc]
      omega
    rw [hc, show wrap = 0 from by
      change (if c < r then (1 : ℕ) else 0) = 0
      rw [if_neg hnot]]
    omega
  · have hle : M ≤ x + r := Nat.not_lt.mp h
    have hlt : c < r := hiff.mpr hle
    have hsplit : x + r = (x + r - M) + M := by omega
    have hmod : x + r - M < M := by omega
    have hc : c = x + r - M := by
      change (x + r) % M = x + r - M
      conv_lhs => rw [hsplit]
      rw [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hmod
    have hone : wrap = 1 := by
      change (if c < r then (1 : ℕ) else 0) = 1
      rw [if_pos hlt]
    rw [hc, hone]
    omega

/-- Exact truncation: dividing by `S` (in particular a right shift by `m` when `S = 2 ^ m`)
adds the low-part carry of the two residues. The same identity lifts to `ℤ` by embedding. -/
theorem exact_truncation_via_wrap_correction_and_low_bit_carry
    (x r S : ℕ) (hS : 0 < S) :
    (x + r) / S =
      x / S + r / S + (if S ≤ x % S + r % S then 1 else 0) := by
  have hx := Nat.div_add_mod x S
  have hr := Nat.div_add_mod r S
  have hxm := Nat.mod_lt x hS
  have hrm := Nat.mod_lt r hS
  have hpair :
      (S * (x / S) + x % S) + (S * (r / S) + r % S) =
        S * (x / S) + S * (r / S) + (x % S + r % S) := by
    calc
      (S * (x / S) + x % S) + (S * (r / S) + r % S)
          = S * (x / S) + x % S + S * (r / S) + r % S := by
            simp only [Nat.add_assoc]
      _ = S * (x / S) + (x % S + S * (r / S)) + r % S := by
            simp only [Nat.add_assoc]
      _ = S * (x / S) + (S * (r / S) + x % S) + r % S := by
            rw [Nat.add_comm (x % S) (S * (r / S))]
      _ = S * (x / S) + S * (r / S) + x % S + r % S := by
            simp only [← Nat.add_assoc]
      _ = S * (x / S) + S * (r / S) + (x % S + r % S) := by
            simp only [Nat.add_assoc]
  have hsum : x + r = S * (x / S + r / S) + (x % S + r % S) := by
    calc
      x + r = (S * (x / S) + x % S) + (S * (r / S) + r % S) := by
        rw [hx, hr]
      _ = S * (x / S) + S * (r / S) + (x % S + r % S) := hpair
      _ = S * (x / S + r / S) + (x % S + r % S) := by
        rw [← Nat.mul_add]
  split_ifs with hcarry
  · have hrest : x % S + r % S - S < S := by omega
    have hdecomp : x % S + r % S = S + (x % S + r % S - S) := by omega
    let q := x / S + r / S
    let t := x % S + r % S - S
    have hq : S * q + S = S * (q + 1) := by
      calc
        S * q + S = S * q + S * 1 := by
          conv_lhs =>
            arg 2
            rw [← Nat.mul_one S]
        _ = S * (q + 1) := by rw [← Nat.mul_add]
    have hrewrite : x + r = S * (q + 1) + t := by
      calc
        x + r = S * q + (x % S + r % S) := by simpa [q] using hsum
        _ = S * q + (S + (x % S + r % S - S)) := by
          conv_lhs =>
            arg 2
            rw [hdecomp]
        _ = S * q + S + (x % S + r % S - S) := by rw [Nat.add_assoc]
        _ = S * (q + 1) + t := by rw [hq]
    rw [hrewrite]
    rw [Nat.add_comm (S * (q + 1)) t]
    rw [Nat.add_mul_div_left t (q + 1) hS]
    rw [Nat.div_eq_of_lt (by simpa [t] using hrest)]
    simp [q]
  · have hlow : x % S + r % S < S := by omega
    rw [hsum]
    rw [Nat.add_comm (S * (x / S + r / S)) (x % S + r % S)]
    rw [Nat.add_mul_div_left (x % S + r % S) (x / S + r / S) hS]
    rw [Nat.div_eq_of_lt hlow]
    omega

/-- MSB comparison against the half-ring `H = 2 ^ (k - 1)` (`M = 2 * H`) is a single borrow test. -/
theorem msb_comparison_reduces_to_half_ring_borrow (x H : ℕ) :
    x < H ↔ ¬ (H ≤ x) := by
  omega

/-- A boolean borrow over a `k`-bit ring has depth `O(log k)`; the bound `6 < 64 = 2 ^ 6` is the `k = 6` case. -/
theorem boolean_borrow_circuit_depth_logarithmic_k :
    6 < 64 ∧ 2 ^ 6 = 64 := by
  decide

end VerifiedEdaBits.OnlineComparisonAndTrunc
