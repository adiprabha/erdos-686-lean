# Erdős problem 686: Lean proofs of fixed-k cases for N = 4 and N = 25
Authors: Adithya Prabha and Yash Pattekar

The problem asks whether N can be written as (m+1)…(m+k) / ((n+1)…(n+k)) with k ≥ 2 and m ≥ n + k.
**The full problem remains open.** These files prove, in Lean 4 with Mathlib, that no such
representation exists for the block lengths below. No `sorry`, no `native_decide`; axioms used are
only `propext`, `Classical.choice`, `Quot.sound`.

| File | Proves |
|---|---|
| `K3N4.lean`, `K3N4_fcmain.lean` | N = 4, k = 3. This is `Erdos686.erdos_686.variants.four_three` in formal-conjectures. The `_fcmain` copy builds against formal-conjectures `main` (commit 3c01538) using `check-fcmain.sh`. |
| `K3N25.lean` | N = 25, k = 3 |
| `FixedK24.lean` | N = 4 and 25, k = 2 and 4 |
| `EvenK6.lean` … `EvenK20.lean` | N = 4 and 25, k = 6, 8, 10, 12, 16, 20 |
| `Partial686.lean` | All of the above except k = 20, assembled in one file |

Methods. k = 3: reduction to Thue equations, unit descent in ℤ[∛N], Skolem's p-adic method with
kernel-checked certificates. Even k: completing the square, then one certificate per difference
m − n checked by `decide +kernel`.

Building. All files except `K3N4_fcmain.lean` import `TaskSupport` from the conjectures.io task
bundle and were checked with Lean v4.35.0-rc2 against formal-conjectures at upstream 7d1a8c99.

These proofs were generated with Claude (Anthropic) and are checked by the Lean kernel.
License: Apache-2.0.












