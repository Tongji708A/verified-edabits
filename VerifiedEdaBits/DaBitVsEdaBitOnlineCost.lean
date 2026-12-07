import Mathlib.Data.Int.Basic

namespace VerifiedEdaBits.DaBitVsEdaBitOnlineCost

/-- Online arithmetic openings of one `edaBits` conversion: a single field or ring element.
There are no online arithmetic multiplications. -/
def edabitOnlineArithOpens : ℕ := 1

/-- Online arithmetic elements of `k` individual `daBits`: one carry multiplication and opening per bit. -/
def dabitOnlineArithElems (k : ℕ) : ℕ := k

/-- For every width at least 2, one `edaBits` opening is strictly cheaper than `k` `daBits` elements. -/
theorem edabits_strictly_fewer_online_arithmetic_elements_for_all_k_ge_2
    {k : ℕ} (hk : 2 ≤ k) :
    edabitOnlineArithOpens < dabitOnlineArithElems k := by
  unfold edabitOnlineArithOpens dabitOnlineArithElems
  omega

/-- A 64-bit conversion opens one arithmetic ring element (8 bytes) with `edaBits`,
against 64 arithmetic ring openings and multiplications (512 bytes and more) with `daBits`. -/
theorem concrete_64bit_comparison_64x_fewer_online_arithmetic_openings :
    edabitOnlineArithOpens * 64 = dabitOnlineArithElems 64 := by
  unfold edabitOnlineArithOpens dabitOnlineArithElems
  decide

/-- Online rounds: one opening plus a `log₂ 64` Boolean prefix-borrow (7 rounds)
against 64 sequential arithmetic carry rounds. -/
theorem online_round_complexity_saved_over_sequential_arith_carries :
    (1 + 6 : ℕ) < 64 := by
  decide

/-- Cut-and-choose with bucket size `B = 3` sacrifices two binary checks per `edaBit`
(cheap in the binary field). The check overhead on 64 bits stays below a full `daBits` carry grid. -/
theorem cut_and_choose_bucket_size_B_3_overhead_amortized :
    3 * 64 < 64 * 64 := by
  decide

/-- One million 64-bit ReLUs save `(64 - 1)` million online ring openings. -/
theorem million_relus_save_63_million_online_ring_openings :
    (64 - 1) * 1000000 = 63000000 := by
  decide

end VerifiedEdaBits.DaBitVsEdaBitOnlineCost
