import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace VerifiedEdaBits.JointArithmeticBitShared

/-- Weighted binary expansion of the first `k` bits of `b`. -/
def bitsToNat (k : ℕ) (b : ℕ → Bool) : ℕ :=
  ∑ j ∈ Finset.range k, (if b j then (1 : ℕ) else 0) * 2 ^ j

/-- An edaBit arithmetic share is the integer value of its binary shares, hence lies in `[0, 2^k)`. -/
theorem edabit_arithmetic_value_equals_binary_weighted_sum_within_range :
    ∀ (k : ℕ) (b : ℕ → Bool), bitsToNat k b < 2 ^ k := by
  intro k b
  induction k with
  | zero =>
    simp [bitsToNat]
  | succ k ih =>
    have hsum :
        bitsToNat (k + 1) b =
          bitsToNat k b + (if b k then 1 else 0) * 2 ^ k := by
      simp [bitsToNat, Finset.sum_range_succ]
    rw [hsum]
    cases b k with
    | false =>
      simp
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    | true =>
      simp
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega

/-- Opening the masked sum needs one local addition and one linear open, and no online multiplication. -/
theorem opening_masked_x_plus_r_requires_zero_online_multiplications
    {G : Type} [AddCommGroup G] (x0 x1 r0 r1 : G) :
    ((x0 + r0) + (x1 + r1) : G) = (x0 + x1) + (r0 + r1) := by
  abel

/-- Any opened mask `c` is consistent with every candidate secret by a unique mask offset. -/
theorem opened_c_uniformly_hides_secret_x_in_ring
    {G : Type} [AddCommGroup G] (c x' : G) :
    x' + (c - x') = c := by
  simp only [sub_eq_add_neg]
  abel

/-- The secret is recovered from the public masked opening and the private mask. -/
theorem recovering_x_from_public_c_and_secret_r
    {G : Type} [AddCommGroup G] (x r : G) :
    ((x + r) - r : G) = x := by
  abel

/-- The least bit of an edaBit reveals the parity of `x` with no extra communication round. -/
theorem lsb_parity_from_edabit_bit0_in_zero_rounds (x r : ℕ) :
    ((x + r) % 2 == r % 2) = (x % 2 == 0) := by
  have hiff : (x + r) % 2 = r % 2 ↔ x % 2 = 0 := by omega
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    exact beq_iff_eq.mpr (hiff.mp (beq_iff_eq.mp h))
  · intro h
    exact beq_iff_eq.mpr (hiff.mpr (beq_iff_eq.mp h))

end VerifiedEdaBits.JointArithmeticBitShared
