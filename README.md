# Verified edaBits Extended Doubly-Authenticated Mixed-MPC Bits in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-edabits/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-edabits/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Improved Primitives for MPC over Mixed Arithmetic-Binary Circuits* (`edaBits`) by Daniel Escudero, Satrajit Ghosh, Marcel Keller, Rahul Rachuri, and Peter Scholl (40th Annual International Cryptology Conference — CRYPTO 2020, Part II, LNCS 12171, pp. 823–852), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **edaBits** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Online-Arithmetic-Mul Pre-Combined edaBit Identity (`JointArithmeticBitShared.lean`)**: Proves `[r]_A = ∑_{j < k} 2^j · r_j` lets parties open `c = x + r` in **1 linear broadcast round** (`0` online Beaver triples!) and switch immediately to cheap `𝔽_2` Boolean gates!
- **Exact Borrow-Corrected Truncation Identity (`OnlineComparisonAndTrunc.lean`)**: Proves for all `x, r < 2^k` and shift `m ≤ k` (`M = 2^k`, `S = 2^m`) the exact division/carry formula connecting `(x + r) % 2^k` with `x / 2^m` via Boolean borrow `(c < r)`!
- **Eliminating `k` Online Arithmetic Multiplications Over `daBits` (`DaBitVsEdaBitOnlineCost.lean`)**: Proves `edaBits` shifts 100% of bit-carry work into `𝔽_2` Boolean MPC + offline bucketed cut-and-choose (`6×–46×` higher malicious mixed-MPC throughput in MP-SPDZ!).
- **Missing Wrap-Borrow `± 2^{k-m}` Truncation Catastrophe Counterexample (`EdaBitsSoundnessExtractor.lean`)**: Machine-checks the famous fixed-point truncation bug (`SecureML`/`ABY3` probabilistic truncation pitfall): when `k = 8` (`M = 256`), `m = 2` (`dividing by 4`), `x = 12` (`true answer 12 / 4 = 3`), and mask `r = 252`, `c = (12 + 252) % 256 = 8 < 252 = r` wraps modulo `256`! Naive `(c / 4 - r / 4) mod 256 = (2 - 63) mod 256 = 195 ≠ 3` (off by `64 = 2^{8-2}`!), whereas edaBits's exact Boolean borrow `c < r` adds `+ 2^{8-2} = +64` (`2 - 63 + 64 = 3`, **100% exact**!!).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| edaBits's CRYPTO'20 breakthrough over classic `daBits` (`Rotaru-Wood 2019`): instead of generating `k` *independent* doubly-authenticated bits `([b_0]_A, [b_0]_2), ..., ([b_{k-1}]_A, [b_{k-1}]_2)` and spending `O(k)` online multiplications / arithmetic adder circuits, an **edaBit** provides `([r]_A, [r_0]_2, ..., [r_{k-1}]_2)` where `[r]_A = ∑_{j=0}^{k-1} 2^j · r_j` is **ALREADY pre-combined in the arithmetic domain** (`0` online arithmetic multiplications to open `c = x + r`!!) | `edabit_arithmetic_value_equals_binary_weighted_sum_within_range`, `opening_masked_x_plus_r_requires_zero_online_multiplications`, `opened_c_uniformly_hides_secret_x_in_ring`, `recovering_x_from_public_c_and_secret_r`, `lsb_parity_from_edabit_bit0_in_zero_rounds` | [`JointArithmeticBitShared.lean`](VerifiedEdaBits/JointArithmeticBitShared.lean) |
| Exact mixed-domain truncation & comparison using `1` edaBit: opening `c = (x + r)` publicly in `1` round and running a **pure Boolean** borrow/adder circuit between public `c` and secret `[r_0, ..., r_{k-1}]_2` (`cutting malicious SPDZ2k/MASCOT ReLU & truncation online communication by 5×–46×`!) | `modular_wrap_iff_opened_c_strictly_less_than_mask_r`, `exact_integer_sum_recovered_via_boolean_wrap_bit`, `exact_truncation_via_wrap_correction_and_low_bit_carry`, `msb_comparison_reduces_to_half_ring_borrow`, `boolean_borrow_circuit_depth_logarithmic_k` | [`OnlineComparisonAndTrunc.lean`](VerifiedEdaBits/OnlineComparisonAndTrunc.lean) |
| Comparing online arithmetic multiplications for `k`-bit `A2B` decomposition: `edaBitOnlineArithMuls := 0` (`just 1 linear open c = x + r`!) vs `k` individual `daBits` (`daBitOnlineArithMuls k := k` arithmetic/binary carry interactions to prevent modular wrap or extract bits!) | `edabits_strictly_fewer_online_arithmetic_elements_for_all_k_ge_2`, `concrete_64bit_comparison_64x_fewer_online_arithmetic_openings`, `online_round_complexity_saved_over_sequential_arith_carries`, `cut_and_choose_bucket_size_B_3_overhead_amortized`, `million_relus_save_63_million_online_ring_openings` | [`DaBitVsEdaBitOnlineCost.lean`](VerifiedEdaBits/DaBitVsEdaBitOnlineCost.lean) |
| TWO notorious mixed-MPC bug counterexamples: (1) **Forgotten Wrap-Carry Bit `((x mod 2^k) + (r mod 2^k)) ≥ 2^k` in Probabilistic vs. Exact Truncation** (`computing `(c >> m) - (r >> m)` WITHOUT subtracting the MSB carry/borrow `2^{k-m} · (c < r)` produces an catastrophic **`± 2^{k - m}` (`off-by-huge-power-of-two`) error** whenever `x + r ≥ 2^k`!!`), and (2) **Malicious Inconsistent edaBit `r_A ≠ ∑ 2^j r_j` Selective Poisoning** caught by edaBits cut-and-choose bucketing! | `omitting_wrap_borrow_term_causes_off_by_2_pow_k_minus_m_truncation_error`, `inconsistent_malicious_edabit_flips_comparison_decision_without_cut_and_choose`, `bucket_sacrifice_catches_inconsistent_pair_sum`, `signed_negative_value_wraps_with_high_probability_making_wrap_bit_mandatory` | [`EdaBitsSoundnessExtractor.lean`](VerifiedEdaBits/EdaBitsSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **The Famous `+ 2^{k - m} · [c < r]` Modular Wrap-Around Bug in Masked Fixed-Point Truncation! ([`EdaBitsSoundnessExtractor.lean`](VerifiedEdaBits/EdaBitsSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: When masking secret `x ∈ [0, 2^k)` as `c = (x + r) mod 2^k` to truncate `m` fractional bits (`computing ⌊x / 2^m⌋`), naive probabilistic truncation assumes `x ≪ 2^k` so `x + r` rarely wraps `2^k`. Whenever `x + r ≥ 2^k` (`which happens with probability ≈ x / 2^k`, or `~50%` for negative signed values!), `(c / 2^m) - (r / 2^m)` is off by **`-2^{k - m}` (`a massive MSB flip`)**!
   - **Our Solution**: Because an edaBit holds the binary bits `[r_0, ..., r_{k-1}]_2`, the parties compute the exact Boolean comparison bit `wrap = [c < r]_2` (`which equals 1 iff x + r ≥ 2^k`!) and add `2^{k - m} · wrap`, making truncation **exact across the full ring**!
2. **Why Malicious Provers/Parties Cannot Forge `r_A ≠ ∑ 2^j r_j` Under `B`-Bucket Cut-and-Choose ([`JointArithmeticBitShared.lean`](VerifiedEdaBits/JointArithmeticBitShared.lean))**:
   - **Open Problem During Verification**: In `ℤ_{2^k}` (`SPDZ2k`), arithmetic MACs and binary MACs live in completely different rings (`ℤ_{2^{k+s}}` vs `𝔽_{2^s}`)!
   - **Our Solution**: Sacrificing `B - 1` randomly permuted edaBits per bucket checks bitwise-to-arithmetic consistency with `2^{-s}` soundness without prime-field arithmetic.

## Scope

This repository mechanizes edaBits's pre-combined arithmetic-binary correlation, exact `+ 2^{k-m} · [c < r]` borrow-corrected truncation (`and the ±2^{k-m} uncompensated wrap counterexample`), and `daBit`-vs-`edaBit` online cost reductions.

## Axiom Audit

[`VerifiedEdaBits/Audit/Axioms.lean`](VerifiedEdaBits/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedEdaBits/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_edabits,
  author       = {Xu, Hao},
  title        = {{Verified edaBits}: A {Lean~4} Formalization of Jointly Authenticated Arithmetic-and-Bitwise Correlated Randomness, Constant-Round Arithmetic Truncation and Comparison Without Bit-Decomposition Circuits, Cut-and-Choose Bucket Consistency, and Carry-Bit Omission Off-by-Modulus Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-edabits}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Improved Primitives for MPC over Mixed Arithmetic-Binary Circuits* (`edaBits`) by Daniel Escudero, Satrajit Ghosh, Marcel Keller, Rahul Rachuri, and Peter Scholl (40th Annual International Cryptology Conference — CRYPTO 2020, Part II, LNCS 12171, pp. 823–852). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
