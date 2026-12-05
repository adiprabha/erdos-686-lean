import Mathlib
import FormalConjectures.ErdosProblems.«686»
import TaskSupport

/-! Erdős 686, k = 3, N = 25: no `m ≥ n + 3` with `P₃(m) = 25 P₃(n)`.
Route: reduction to the norm equation `25u³ - v³ = n`, `n ∣ 15600` in `ℤ[θ]`, `θ³ = 5`; local filter
(mod 27, 125); unit reduction (`ε = 41 + 24θ + 14θ²`) to a box enumerated by a kernel check in slices;
Skolem's p-adic method with kernel-checked covers. The ring `ℤ[θ]`, the reduction lemma, Skolem's lemma and
the cover machinery are copied (renamed) from the N = 4 file `lean/work/l3/K3N4.lean`. -/

namespace Bounty

structure t25_Z3 (d : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ

namespace t25_Z3

variable {d : ℤ}

theorem ext' {x y : t25_Z3 d} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance t25_instDecEq : DecidableEq (t25_Z3 d) := fun x y =>
  decidable_of_iff (x.a = y.a ∧ x.b = y.b ∧ x.c = y.c)
    ⟨fun h => ext' h.1 h.2.1 h.2.2, fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩⟩

instance t25_instAdd : Add (t25_Z3 d) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance t25_instNeg : Neg (t25_Z3 d) := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance t25_instZero : Zero (t25_Z3 d) := ⟨⟨0, 0, 0⟩⟩
instance t25_instOne : One (t25_Z3 d) := ⟨⟨1, 0, 0⟩⟩
instance t25_instMul : Mul (t25_Z3 d) := ⟨fun x y =>
  ⟨x.a * y.a + d * (x.b * y.c + x.c * y.b), x.a * y.b + x.b * y.a + d * x.c * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a⟩⟩
instance t25_instNatCast : NatCast (t25_Z3 d) := ⟨fun n => ⟨n, 0, 0⟩⟩
instance t25_instIntCast : IntCast (t25_Z3 d) := ⟨fun n => ⟨n, 0, 0⟩⟩

theorem add_a (x y : t25_Z3 d) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : t25_Z3 d) : (x + y).b = x.b + y.b := rfl
theorem add_c (x y : t25_Z3 d) : (x + y).c = x.c + y.c := rfl
theorem neg_a (x : t25_Z3 d) : (-x).a = -x.a := rfl
theorem neg_b (x : t25_Z3 d) : (-x).b = -x.b := rfl
theorem neg_c (x : t25_Z3 d) : (-x).c = -x.c := rfl
theorem zero_a : (0 : t25_Z3 d).a = 0 := rfl
theorem zero_b : (0 : t25_Z3 d).b = 0 := rfl
theorem zero_c : (0 : t25_Z3 d).c = 0 := rfl
theorem one_a : (1 : t25_Z3 d).a = 1 := rfl
theorem one_b : (1 : t25_Z3 d).b = 0 := rfl
theorem one_c : (1 : t25_Z3 d).c = 0 := rfl
theorem mul_a (x y : t25_Z3 d) : (x * y).a = x.a * y.a + d * (x.b * y.c + x.c * y.b) := rfl
theorem mul_b (x y : t25_Z3 d) : (x * y).b = x.a * y.b + x.b * y.a + d * x.c * y.c := rfl
theorem mul_c (x y : t25_Z3 d) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl
theorem natCast_a (n : ℕ) : (n : t25_Z3 d).a = n := rfl
theorem natCast_b (n : ℕ) : (n : t25_Z3 d).b = 0 := rfl
theorem natCast_c (n : ℕ) : (n : t25_Z3 d).c = 0 := rfl
theorem intCast_a (n : ℤ) : (n : t25_Z3 d).a = n := rfl
theorem intCast_b (n : ℤ) : (n : t25_Z3 d).b = 0 := rfl
theorem intCast_c (n : ℤ) : (n : t25_Z3 d).c = 0 := rfl

instance t25_instCommRing : CommRing (t25_Z3 d) where
  add_assoc x y z := ext' (by simp only [add_a]; ring) (by simp only [add_b]; ring)
    (by simp only [add_c]; ring)
  zero_add x := ext' (by simp only [add_a, zero_a]; ring) (by simp only [add_b, zero_b]; ring)
    (by simp only [add_c, zero_c]; ring)
  add_zero x := ext' (by simp only [add_a, zero_a]; ring) (by simp only [add_b, zero_b]; ring)
    (by simp only [add_c, zero_c]; ring)
  add_comm x y := ext' (by simp only [add_a]; ring) (by simp only [add_b]; ring)
    (by simp only [add_c]; ring)
  neg_add_cancel x := ext' (by simp only [add_a, neg_a, zero_a]; ring)
    (by simp only [add_b, neg_b, zero_b]; ring) (by simp only [add_c, neg_c, zero_c]; ring)
  mul_assoc x y z := ext' (by simp only [mul_a, mul_b, mul_c]; ring)
    (by simp only [mul_a, mul_b, mul_c]; ring) (by simp only [mul_a, mul_b, mul_c]; ring)
  one_mul x := ext' (by simp only [mul_a, one_a, one_b, one_c]; ring)
    (by simp only [mul_b, one_a, one_b, one_c]; ring) (by simp only [mul_c, one_a, one_b, one_c]; ring)
  mul_one x := ext' (by simp only [mul_a, one_a, one_b, one_c]; ring)
    (by simp only [mul_b, one_a, one_b, one_c]; ring) (by simp only [mul_c, one_a, one_b, one_c]; ring)
  zero_mul x := ext' (by simp only [mul_a, zero_a, zero_b, zero_c]; ring)
    (by simp only [mul_b, zero_a, zero_b, zero_c]; ring)
    (by simp only [mul_c, zero_a, zero_b, zero_c]; ring)
  mul_zero x := ext' (by simp only [mul_a, zero_a, zero_b, zero_c]; ring)
    (by simp only [mul_b, zero_a, zero_b, zero_c]; ring)
    (by simp only [mul_c, zero_a, zero_b, zero_c]; ring)
  left_distrib x y z := ext' (by simp only [mul_a, add_a, add_b, add_c]; ring)
    (by simp only [mul_b, add_a, add_b, add_c]; ring) (by simp only [mul_c, add_a, add_b, add_c]; ring)
  right_distrib x y z := ext' (by simp only [mul_a, add_a, add_b, add_c]; ring)
    (by simp only [mul_b, add_a, add_b, add_c]; ring) (by simp only [mul_c, add_a, add_b, add_c]; ring)
  mul_comm x y := ext' (by simp only [mul_a]; ring) (by simp only [mul_b]; ring)
    (by simp only [mul_c]; ring)
  natCast_zero := ext' (by simp only [natCast_a, zero_a]; simp) rfl rfl
  natCast_succ n := ext' (by simp only [natCast_a, add_a, one_a]; push_cast; ring)
    (by simp only [natCast_b, add_b, one_b]; ring) (by simp only [natCast_c, add_c, one_c]; ring)
  intCast_ofNat n := ext' (by simp only [intCast_a, natCast_a]) rfl rfl
  intCast_negSucc n := ext' (by simp only [intCast_a, neg_a, natCast_a]; rw [Int.negSucc_eq]; push_cast; ring)
    (by simp only [intCast_b, neg_b, natCast_b]; ring) (by simp only [intCast_c, neg_c, natCast_c]; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem sub_b (x y : t25_Z3 d) : (x - y).b = x.b - y.b := by
  rw [sub_eq_add_neg, add_b, neg_b]; ring

theorem intCast_mul_b (n : ℤ) (x : t25_Z3 d) : ((n : t25_Z3 d) * x).b = n * x.b := by
  rw [mul_b, intCast_a, intCast_b, intCast_c]; ring

/-- The norm form. -/
def nm (x : t25_Z3 d) : ℤ := x.a ^ 3 + d * x.b ^ 3 + d ^ 2 * x.c ^ 3 - 3 * d * x.a * x.b * x.c

theorem nm_mul (x y : t25_Z3 d) : nm (x * y) = nm x * nm y := by
  simp only [nm, mul_a, mul_b, mul_c]; ring

end t25_Z3

open t25_Z3

/- ## Claim 2: reduction to a norm equation -/

theorem t25_reduce (N X Y : ℤ) (hN : 2 ≤ N) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (h : X ^ 3 - X = N * (Y ^ 3 - Y)) :
    ∃ D u v : ℤ, 0 < D ∧ X = D * v ∧ Y = D * u ∧ 0 < u ∧ 0 < v ∧ IsCoprime u v ∧
      D ^ 2 * (v ^ 3 - N * u ^ 3) = v - N * u ∧ (v ^ 3 - N * u ^ 3) ∣ N ^ 3 - N ∧
      v ^ 3 - N * u ^ 3 ≠ 0 := by
  set D : ℤ := (Int.gcd X Y : ℤ) with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]; exact_mod_cast Int.gcd_pos_of_ne_zero_left Y (by omega)
  obtain ⟨v, hv⟩ := Int.gcd_dvd_left (a := X) (b := Y)
  obtain ⟨u, hu⟩ := Int.gcd_dvd_right (a := X) (b := Y)
  rw [← hDdef] at hv hu
  have hu0 : 0 < u := by
    by_contra hc; push Not at hc; nlinarith
  have hv0 : 0 < v := by
    by_contra hc; push Not at hc; nlinarith
  have hcop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_div_gcd_div_gcd (i := X) (j := Y) (Int.gcd_pos_of_ne_zero_left Y (by omega))
    have e1 : X / (X.gcd Y : ℤ) = v := by
      rw [← hDdef, hv]; exact Int.mul_ediv_cancel_left v (ne_of_gt hDpos)
    have e2 : Y / (X.gcd Y : ℤ) = u := by
      rw [← hDdef, hu]; exact Int.mul_ediv_cancel_left u (ne_of_gt hDpos)
    rw [e1, e2] at this
    rw [Int.gcd_comm]; exact this
  have hkey : D ^ 2 * (v ^ 3 - N * u ^ 3) = v - N * u := by
    have h' : D * (D ^ 2 * (v ^ 3 - N * u ^ 3) - (v - N * u)) = 0 := by
      rw [hv, hu] at h; linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · omega
    · linarith
  set c := v ^ 3 - N * u ^ 3 with hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkey
    have hv' : v = N * u := by linarith
    have : (N ^ 3 - N) * u ^ 3 = 0 := by
      have h0' : v ^ 3 - N * u ^ 3 = 0 := h0
      rw [hv'] at h0'; linear_combination h0'
    rcases mul_eq_zero.mp this with h1 | h1
    · have e3 : N ^ 3 - N = N * ((N - 1) * (N + 1)) := by ring
      rw [e3] at h1
      have : 0 < N * ((N - 1) * (N + 1)) :=
        mul_pos (by omega) (mul_pos (by omega) (by omega))
      omega
    · have : u = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h1
      omega
  refine ⟨D, u, v, hDpos, hv, hu, hu0, hv0, hcop, hkey, ?_, hc0⟩
  have hdvd1 : c ∣ v - N * u := ⟨D ^ 2, by rw [← hkey]; ring⟩
  have hdvd2 : c ∣ (N ^ 3 - N) * u ^ 3 := by
    have : (N ^ 3 - N) * u ^ 3 = c - (v - N * u) * (v ^ 2 + N * u * v + N ^ 2 * u ^ 2) := by
      rw [hc]; ring
    rw [this]; exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left hdvd1 _)
  have hcop2 : IsCoprime c (u ^ 3) := by
    have h1 : IsCoprime (v ^ 3) u := (hcop.symm.pow_left (m := 3))
    have h2 : IsCoprime (v ^ 3 + u * (-(N * u ^ 2))) u := h1.add_mul_left_left _
    have h3 : v ^ 3 + u * (-(N * u ^ 2)) = c := by rw [hc]; ring
    rw [h3] at h2
    exact h2.pow_right
  exact hcop2.dvd_of_dvd_mul_right hdvd2

/- ## Claim 4: Skolem's uniqueness lemma -/

section Skolem

variable {R : Type*} [CommRing R]

theorem t25_one_add_pow_expand (y : R) (n : ℕ) :
    ∃ z : R, (1 + y) ^ n = 1 + (n : R) * y + ((n.choose 2 : ℕ) : R) * y ^ 2 + y ^ 3 * z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(n.choose 2 : R) + z + y * z, ?_⟩
    rw [pow_succ, hz, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast; ring

theorem t25_one_add_pow_lin (y : R) (n : ℕ) : ∃ z : R, (1 + y) ^ n = 1 + (n : R) * y + y ^ 2 * z := by
  obtain ⟨z, hz⟩ := t25_one_add_pow_expand y n
  exact ⟨(n.choose 2 : R) + y * z, by rw [hz]; ring⟩

/-- `(1 + p^(e+1) x)^p = 1 + p^(e+2) (x + p w)` for odd `p`. -/
theorem t25_pow_p_step (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (e : ℕ) (x : R) :
    ∃ w : R, (1 + ((p : R) ^ (e + 1)) * x) ^ p = 1 + ((p : R) ^ (e + 2)) * (x + (p : R) * w) := by
  obtain ⟨z, hz⟩ := t25_one_add_pow_expand (((p : R) ^ (e + 1)) * x) p
  obtain ⟨q, hq⟩ : 2 ∣ p - 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
  have hch : p.choose 2 = p * q := by
    rw [Nat.choose_two_right]
    have : p * (p - 1) = 2 * (p * q) := by rw [hq]; ring
    rw [this]; simp
  refine ⟨(q : R) * (p : R) ^ e * x ^ 2 + (p : R) ^ (2 * e) * x ^ 3 * z, ?_⟩
  rw [hz, hch]; push_cast; ring

theorem t25_pow_p_pow (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (η : R) (e : ℕ) :
    ∃ w : R, (1 + (p : R) * η) ^ (p ^ e) = 1 + ((p : R) ^ (e + 1)) * (η + (p : R) * w) := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨w', hw'⟩ := t25_pow_p_step p hp hp3 e (η + (p : R) * w)
    refine ⟨w + w', ?_⟩
    rw [pow_succ, pow_mul, hw, hw']; ring

end Skolem

/-- Skolem's uniqueness lemma in `ℤ[θ]`: if `p ∤ coef₁(δ η)` then the θ-coefficient of
`δ (1 + p η)^h` differs from that of `δ` for every `h ≥ 1`. -/
theorem t25_skolem_unique (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (δ η : t25_Z3 d)
    (hη : ¬ (p : ℤ) ∣ (δ * η).b) (h : ℕ) (hh : 1 ≤ h) :
    (δ * (1 + (p : t25_Z3 d) * η) ^ h).b ≠ δ.b := by
  obtain ⟨e, h', hh', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := h) (by omega) p hp.one_lt.ne'
  obtain ⟨w, hw⟩ := t25_pow_p_pow p hp hp3 η e
  obtain ⟨z, hz⟩ := t25_one_add_pow_lin (((p : t25_Z3 d) ^ (e + 1)) * (η + (p : t25_Z3 d) * w)) h'
  intro heq
  rw [pow_mul, hw, hz] at heq
  set P : ℤ := (p : ℤ) ^ (e + 1) with hP
  have expand : δ * (1 + (h' : t25_Z3 d) * ((p : t25_Z3 d) ^ (e + 1) * (η + (p : t25_Z3 d) * w)) +
      ((p : t25_Z3 d) ^ (e + 1) * (η + (p : t25_Z3 d) * w)) ^ 2 * z) =
      δ + ((h' * P : ℤ) : t25_Z3 d) * (δ * η) + ((h' * P * p : ℤ) : t25_Z3 d) * (δ * w) +
        ((P * P : ℤ) : t25_Z3 d) * (δ * (η + ((p : ℤ) : t25_Z3 d) * w) ^ 2 * z) := by
    rw [hP]; push_cast; ring
  rw [expand, add_b, add_b, add_b, intCast_mul_b, intCast_mul_b, intCast_mul_b] at heq
  have hPpos : P ≠ 0 := by rw [hP]; exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key : (h' : ℤ) * (δ * η).b =
      -(P * (δ * (η + ((p : ℤ) : t25_Z3 d) * w) ^ 2 * z).b + p * (h' * (δ * w).b)) := by
    have : P * ((h' : ℤ) * (δ * η).b +
        (P * (δ * (η + ((p : ℤ) : t25_Z3 d) * w) ^ 2 * z).b + p * (h' * (δ * w).b))) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hPpos
    · linarith
  have hdvd : (p : ℤ) ∣ (h' : ℤ) * (δ * η).b := by
    rw [key]; apply dvd_neg.mpr
    apply dvd_add
    · rw [hP]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · exact dvd_mul_right _ _
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpp.dvd_or_dvd hdvd with h1 | h1
  · exact hh' (Int.natCast_dvd_natCast.mp h1)
  · exact hη h1



namespace t25_Z3

variable {d : ℤ}

/-- Powers by structural recursion (for kernel evaluation). -/
def pw (e : t25_Z3 d) : ℕ → t25_Z3 d
  | 0 => 1
  | n + 1 => pw e n * e

theorem pw_eq (e : t25_Z3 d) (n : ℕ) : pw e n = e ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, ih, pow_succ]

theorem natCast_mul_b (n : ℕ) (x : t25_Z3 d) : ((n : t25_Z3 d) * x).b = n * x.b := by
  rw [mul_b, natCast_a, natCast_b, natCast_c]; ring

end t25_Z3

open t25_Z3

variable {d : ℤ}

theorem t25_mul_pow_cong (p : ℕ) (η x : t25_Z3 d) (t : ℕ) :
    ∃ y : t25_Z3 d, x * (1 + (p : t25_Z3 d) * η) ^ t = x + (p : t25_Z3 d) * y := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨x * η + y * (1 + (p : t25_Z3 d) * η), by rw [pow_succ, ← mul_assoc, hy]; ring⟩

theorem t25_dvd_b_pow_iff (p : ℕ) (η x : t25_Z3 d) (t : ℕ) :
    (p : ℤ) ∣ (x * (1 + (p : t25_Z3 d) * η) ^ t).b ↔ (p : ℤ) ∣ x.b := by
  obtain ⟨y, hy⟩ := t25_mul_pow_cong p η x t
  rw [hy, add_b, natCast_mul_b]
  exact (dvd_add_left (dvd_mul_right _ _))

theorem t25_orbit_zero_unique (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (η δ : t25_Z3 d)
    (hη : ¬ (p : ℤ) ∣ (δ * η).b) (h0 : δ.b = 0) (h : ℕ)
    (hz : (δ * (1 + (p : t25_Z3 d) * η) ^ h).b = 0) : h = 0 := by
  by_contra hne
  exact t25_skolem_unique p hp hp3 δ η hη h (by omega) (by rw [hz, h0])

/-- A residue `r` mod `L` is t25_good: either the θ-coefficient is nonzero mod `p` on the whole
class, or the class contains an exhibited zero and Skolem's lemma applies. -/
def t25_good (β e e' η : t25_Z3 d) (p L : ℕ) (Z Z' : List ℕ) (r : ℕ) : Bool :=
  ((β * pw e r).b % (p : ℤ) != 0) ||
    (((β * pw e r * η).b % (p : ℤ) != 0) &&
      (Z.any (fun k0 => k0 % L == r && (β * pw e k0).b == 0) ||
       Z'.any (fun j => decide (0 < j) && (j + r) % L == 0 && (β * pw e' j).b == 0)))

theorem t25_good_sound (β e e' η : t25_Z3 d) (p L : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hL : 0 < L)
    (hee : e' * e = 1) (hμ : pw e L = 1 + (p : t25_Z3 d) * η) (Z Z' : List ℕ) (k : ℕ)
    (hk : (β * pw e k).b = 0) (hg : t25_good β e e' η p L Z Z' (k % L) = true) : k ∈ Z := by
  have hpowL : ∀ n, e ^ (L * n) = (1 + (p : t25_Z3 d) * η) ^ n := by
    intro n; rw [pow_mul, ← pw_eq e L, hμ]
  have hxk : ∀ r t, β * pw e (r + L * t) = (β * pw e r) * (1 + (p : t25_Z3 d) * η) ^ t := by
    intro r t; rw [pw_eq, pw_eq, pow_add, hpowL]; ring
  have hkrt : k = k % L + L * (k / L) := (Nat.mod_add_div k L).symm
  simp only [t25_good, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hg
  rcases hg with hA | ⟨hB, ⟨k0, hk0Z, hk0r, hk0z⟩ | ⟨j, hjZ, ⟨hj0, hjr⟩, hjz⟩⟩
  · exfalso
    apply hA
    apply Int.emod_eq_zero_of_dvd
    rw [← t25_dvd_b_pow_iff p η _ (k / L), ← hxk, ← hkrt, hk]
    exact dvd_zero _
  · have hBd : ¬ (p : ℤ) ∣ (β * pw e (k % L) * η).b := fun h => hB (Int.emod_eq_zero_of_dvd h)
    have hk0 : k0 = k % L + L * (k0 / L) := by rw [← hk0r]; exact (Nat.mod_add_div k0 L).symm
    rcases lt_trichotomy (k / L) (k0 / L) with hlt | heq | hgt
    · exfalso
      have := t25_orbit_zero_unique p hp hp3 η ((β * pw e (k % L)) * (1 + (p : t25_Z3 d) * η) ^ (k / L))
        (by
          rw [show (β * pw e (k % L)) * (1 + (p : t25_Z3 d) * η) ^ (k / L) * η =
            (β * pw e (k % L) * η) * (1 + (p : t25_Z3 d) * η) ^ (k / L) by ring, t25_dvd_b_pow_iff]
          exact hBd)
        (by rw [← hxk, ← hkrt, hk]) (k0 / L - k / L)
        (by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, ← hxk, ← hk0, hk0z])
      omega
    · rw [hkrt, heq, ← hk0]; exact hk0Z
    · exfalso
      have := t25_orbit_zero_unique p hp hp3 η ((β * pw e (k % L)) * (1 + (p : t25_Z3 d) * η) ^ (k0 / L))
        (by
          rw [show (β * pw e (k % L)) * (1 + (p : t25_Z3 d) * η) ^ (k0 / L) * η =
            (β * pw e (k % L) * η) * (1 + (p : t25_Z3 d) * η) ^ (k0 / L) by ring, t25_dvd_b_pow_iff]
          exact hBd)
        (by rw [← hxk, ← hk0, hk0z]) (k / L - k0 / L)
        (by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le, ← hxk, ← hkrt, hk])
      omega
  · exfalso
    have hBd : ¬ (p : ℤ) ∣ (β * pw e (k % L) * η).b := fun h => hB (Int.emod_eq_zero_of_dvd h)
    have hs : j + k % L = L * ((j + k % L) / L) := by
      have := Nat.mod_add_div (j + k % L) L; rw [hjr] at this; omega
    have hδ : (β * pw e' j) * (1 + (p : t25_Z3 d) * η) ^ ((j + k % L) / L) = β * pw e (k % L) := by
      rw [← hpowL, ← hs, pw_eq, pw_eq, pow_add]
      calc β * e' ^ j * (e ^ j * e ^ (k % L)) = β * (e' * e) ^ j * e ^ (k % L) := by ring
        _ = β * e ^ (k % L) := by rw [hee, one_pow, mul_one]
    have h1 := t25_orbit_zero_unique p hp hp3 η (β * pw e' j)
      (by
        intro hd
        apply hBd
        rw [← hδ, show β * pw e' j * (1 + (p : t25_Z3 d) * η) ^ ((j + k % L) / L) * η =
          (β * pw e' j * η) * (1 + (p : t25_Z3 d) * η) ^ ((j + k % L) / L) by ring, t25_dvd_b_pow_iff]
        exact hd)
      hjz ((j + k % L) / L + k / L)
      (by rw [pow_add, ← mul_assoc, hδ, ← hxk, ← hkrt, hk])
    obtain ⟨h3, -⟩ := Nat.add_eq_zero_iff.mp h1
    rw [h3, mul_zero] at hs
    omega

theorem t25_zeros_of_cover1 (β e e' η : t25_Z3 d) (p L : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hL : 0 < L)
    (hee : e' * e = 1) (hμ : pw e L = 1 + (p : t25_Z3 d) * η) (Z Z' : List ℕ)
    (hc : ∀ r < L, t25_good β e e' η p L Z Z' r = true) :
    ∀ k, (β * pw e k).b = 0 → k ∈ Z := fun k hk =>
  t25_good_sound β e e' η p L hp hp3 hL hee hμ Z Z' k hk (hc _ (Nat.mod_lt _ hL))

theorem t25_zeros_of_cover2 (β e e' η₁ η₂ : t25_Z3 d) (p₁ L₁ p₂ L₂ l : ℕ) (hp₁ : p₁.Prime)
    (hp₁3 : 3 ≤ p₁) (hL₁ : 0 < L₁) (hp₂ : p₂.Prime) (hp₂3 : 3 ≤ p₂) (hL₂ : 0 < L₂)
    (hl : 0 < l) (h₁ : L₁ ∣ l) (h₂ : L₂ ∣ l)
    (hee : e' * e = 1) (hμ₁ : pw e L₁ = 1 + (p₁ : t25_Z3 d) * η₁)
    (hμ₂ : pw e L₂ = 1 + (p₂ : t25_Z3 d) * η₂) (Z Z' : List ℕ)
    (hc : ∀ s < l, t25_good β e e' η₁ p₁ L₁ Z Z' (s % L₁) = true ∨
      t25_good β e e' η₂ p₂ L₂ Z Z' (s % L₂) = true) :
    ∀ k, (β * pw e k).b = 0 → k ∈ Z := by
  intro k hk
  rcases hc (k % l) (Nat.mod_lt _ hl) with h | h
  · rw [Nat.mod_mod_of_dvd _ h₁] at h
    exact t25_good_sound β e e' η₁ p₁ L₁ hp₁ hp₁3 hL₁ hee hμ₁ Z Z' k hk h
  · rw [Nat.mod_mod_of_dvd _ h₂] at h
    exact t25_good_sound β e e' η₂ p₂ L₂ hp₂ hp₂3 hL₂ hee hμ₂ Z Z' k hk h

/- ## Generated data (work/l3b/genlean.py) -/

def t25_A : List ℤ := [1, 2, 3, 6, 8, 12, 16, 24, 25, 26, 39, 48, 52, 75, 78, 100, 150, 156, 200, 208, 300, 312, 325, 600, 624, 650, 975, 1200, 1950, 2600, 3900, 5200, 7800, 15600]

def t25_S27 : List ℤ := [1, 2, 3, 6, 7, 8, 10, 11, 12, 15, 16, 17, 19, 20, 21, 24, 25, 26]

def t25_S125 : List ℤ := [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124]

def t25_boxL : List (t25_Z3 5) := [⟨-65, 15, 14⟩, ⟨-45, -5, 19⟩, ⟨-45, 15, 7⟩, ⟨-25, 0, 9⟩, ⟨-15, 0, 7⟩, ⟨-15, 10, 1⟩, ⟨-10, -15, 13⟩, ⟨-10, 0, 4⟩, ⟨-10, 20, -6⟩, ⟨-8, 2, 2⟩, ⟨-6, -2, 4⟩, ⟨-5, -15, 11⟩, ⟨-5, -5, 7⟩, ⟨-5, 10, -3⟩, ⟨-5, 10, 3⟩, ⟨-5, 15, -1⟩, ⟨-3, -1, 2⟩, ⟨-3, 1, 1⟩, ⟨-2, 1, 1⟩, ⟨-2, 4, 0⟩, ⟨-1, -1, 3⟩, ⟨-1, 0, 1⟩, ⟨-1, 2, 0⟩, ⟨-1, 5, 0⟩, ⟨0, -10, 8⟩, ⟨0, -5, 4⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 5, -1⟩, ⟨0, 5, 1⟩, ⟨0, 10, 2⟩, ⟨1, -3, 2⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 3, -1⟩, ⟨2, 0, 0⟩, ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨2, 2, 0⟩, ⟨2, 3, -1⟩, ⟨2, 3, 1⟩, ⟨3, -1, 2⟩, ⟨3, 0, 1⟩, ⟨3, 1, -1⟩, ⟨3, 1, 1⟩, ⟨3, 2, 1⟩, ⟨3, 3, 1⟩, ⟨4, 0, -1⟩, ⟨4, 3, 2⟩, ⟨4, 6, 2⟩, ⟨5, -5, 4⟩, ⟨5, 0, -1⟩, ⟨5, 0, 1⟩, ⟨5, 0, 2⟩, ⟨5, 5, -4⟩, ⟨5, 5, -3⟩, ⟨5, 5, 2⟩, ⟨5, 5, 3⟩, ⟨5, 5, 6⟩, ⟨5, 5, 9⟩, ⟨6, 1, 1⟩, ⟨6, 4, 2⟩, ⟨7, -3, 0⟩, ⟨7, -1, -1⟩, ⟨7, 3, 2⟩, ⟨7, 3, 3⟩, ⟨7, 4, 3⟩, ⟨7, 6, 3⟩, ⟨8, 0, -2⟩, ⟨8, 3, 1⟩, ⟨8, 5, 3⟩, ⟨8, 6, 4⟩, ⟨9, 1, 1⟩, ⟨9, 4, -5⟩, ⟨10, 0, -3⟩, ⟨10, 0, -1⟩, ⟨10, 0, 2⟩, ⟨10, 0, 4⟩, ⟨10, 5, 2⟩, ⟨10, 10, -8⟩, ⟨11, 5, 3⟩, ⟨11, 7, 4⟩, ⟨12, 7, 4⟩, ⟨13, 7, 4⟩, ⟨14, 8, 6⟩, ⟨15, -5, 1⟩, ⟨15, -5, 2⟩, ⟨15, 5, 2⟩, ⟨15, 5, 8⟩, ⟨15, 10, 4⟩, ⟨15, 10, 7⟩, ⟨15, 15, 7⟩, ⟨17, 9, 5⟩, ⟨20, -25, 9⟩, ⟨20, 0, -6⟩, ⟨20, 0, -2⟩, ⟨20, 5, -9⟩, ⟨20, 10, 4⟩, ⟨20, 15, 7⟩, ⟨20, 15, 9⟩, ⟨21, 12, 7⟩, ⟨21, 13, 7⟩, ⟨22, 14, 8⟩, ⟨24, 13, 7⟩, ⟨24, 14, 8⟩, ⟨25, 0, -1⟩, ⟨25, 15, 8⟩, ⟨25, 15, 9⟩, ⟨25, 15, 11⟩, ⟨26, 15, 9⟩, ⟨29, 17, 9⟩, ⟨30, -20, 2⟩, ⟨30, 10, 4⟩, ⟨30, 15, 7⟩, ⟨30, 20, 8⟩, ⟨31, 18, 11⟩, ⟨33, 19, 11⟩, ⟨33, 20, 11⟩, ⟨35, 20, 11⟩, ⟨35, 20, 12⟩, ⟨41, 24, 14⟩, ⟨60, 10, -26⟩]

def t25_candL : List (t25_Z3 5) := [⟨-70, 0, 24⟩, ⟨-35, 0, 12⟩, ⟨-25, 0, 9⟩, ⟨-15, 0, 7⟩, ⟨-10, 0, 4⟩, ⟨-5, 0, 2⟩, ⟨-1, 0, 1⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨2, 0, 0⟩, ⟨2, 0, 2⟩, ⟨3, 0, -1⟩, ⟨3, 0, 1⟩, ⟨4, 0, -1⟩, ⟨5, 0, -1⟩, ⟨5, 0, 1⟩, ⟨5, 0, 2⟩, ⟨6, 0, -2⟩, ⟨8, 0, -2⟩, ⟨10, 0, -3⟩, ⟨10, 0, -1⟩, ⟨10, 0, 2⟩, ⟨10, 0, 4⟩, ⟨20, 0, -6⟩, ⟨20, 0, -2⟩, ⟨25, 0, -1⟩, ⟨155, 0, -53⟩, ⟨310, 0, -106⟩]

/- ## Part B: the real embedding of ℤ[∛5], unit reduction, and the box -/

theorem t25_nm_one : nm (1 : t25_Z3 d) = 1 := by simp [nm, one_a, one_b, one_c]

theorem t25_nm_pw (e : t25_Z3 d) (he : nm e = 1) (n : ℕ) : nm (pw e n) = 1 := by
  induction n with
  | zero => exact t25_nm_one
  | succ n ih => rw [pw, nm_mul, ih, he, one_mul]

def t25_adj (x : t25_Z3 5) : t25_Z3 5 :=
  ⟨x.a * x.a - 5 * x.b * x.c, 5 * x.c * x.c - x.a * x.b, x.b * x.b - x.a * x.c⟩

theorem t25_mul_adj (x : t25_Z3 5) : x * t25_adj x = ((nm x : ℤ) : t25_Z3 5) := by
  apply ext' <;> simp only [mul_a, mul_b, mul_c, t25_adj, intCast_a, intCast_b, intCast_c, nm] <;> ring

noncomputable def t25_val (θ : ℝ) (x : t25_Z3 5) : ℝ := x.a + x.b * θ + x.c * θ ^ 2

theorem t25_val_mul (θ : ℝ) (hθ : θ ^ 3 = 5) (x y : t25_Z3 5) :
    t25_val θ (x * y) = t25_val θ x * t25_val θ y := by
  simp only [t25_val, mul_a, mul_b, mul_c]; push_cast
  linear_combination (-(x.b : ℝ) * y.c - x.c * y.b - x.c * y.c * θ) * hθ

theorem t25_val_intCast (θ : ℝ) (n : ℤ) : t25_val θ (n : t25_Z3 5) = n := by
  simp only [t25_val, intCast_a, intCast_b, intCast_c]; push_cast; ring

theorem t25_val_one (θ : ℝ) : t25_val θ 1 = 1 := by
  simp only [t25_val, one_a, one_b, one_c]; push_cast; ring

theorem t25_val_adj_nonneg (θ : ℝ) (hθ : θ ^ 3 = 5) (x : t25_Z3 5) : 0 ≤ t25_val θ (t25_adj x) := by
  have h : 2 * t25_val θ (t25_adj x) = ((x.a : ℝ) - x.b * θ) ^ 2 + ((x.b : ℝ) * θ - x.c * θ ^ 2) ^ 2 +
      ((x.c : ℝ) * θ ^ 2 - x.a) ^ 2 := by
    simp only [t25_val, t25_adj]; push_cast
    linear_combination (-2 * (x.c : ℝ) * (-x.b + x.c * θ)) * hθ
  nlinarith [sq_nonneg ((x.a : ℝ) - x.b * θ), sq_nonneg ((x.b : ℝ) * θ - x.c * θ ^ 2),
    sq_nonneg ((x.c : ℝ) * θ ^ 2 - x.a)]

theorem t25_id_b (θ : ℝ) (hθ : θ ^ 3 = 5) (x : t25_Z3 5) :
    4 * t25_val θ (t25_adj x) - (3 * x.b * θ - t25_val θ x) ^ 2 = 3 * ((x.c : ℝ) * θ ^ 2 - x.a) ^ 2 := by
  simp only [t25_val, t25_adj]; push_cast
  linear_combination (-4 * (x.c : ℝ) * (-x.b + x.c * θ)) * hθ

theorem t25_id_c (θ : ℝ) (hθ : θ ^ 3 = 5) (x : t25_Z3 5) :
    4 * t25_val θ (t25_adj x) - (3 * x.c * θ ^ 2 - t25_val θ x) ^ 2 = 3 * ((x.a : ℝ) - x.b * θ) ^ 2 := by
  simp only [t25_val, t25_adj]; push_cast
  linear_combination (-4 * (x.c : ℝ) * (-x.b + x.c * θ)) * hθ

theorem t25_val_nm (θ : ℝ) (hθ : θ ^ 3 = 5) (x : t25_Z3 5) :
    t25_val θ x * t25_val θ (t25_adj x) = nm x := by
  rw [← t25_val_mul θ hθ, t25_mul_adj, t25_val_intCast]

theorem t25_val_pw (θ : ℝ) (hθ : θ ^ 3 = 5) (e : t25_Z3 5) (n : ℕ) :
    t25_val θ (pw e n) = t25_val θ e ^ n := by
  induction n with
  | zero => exact t25_val_one θ
  | succ n ih => rw [pw, t25_val_mul θ hθ, ih, pow_succ]

def t25_eps : t25_Z3 5 := ⟨41, 24, 14⟩
def t25_epsi : t25_Z3 5 := ⟨1, -4, 2⟩
theorem t25_hee_i : t25_epsi * t25_eps = 1 := by decide +kernel
theorem t25_hee_e : t25_eps * t25_epsi = 1 := by decide +kernel

theorem t25_theta_bounds (θ : ℝ) (hθ : θ ^ 3 = 5) (hθ0 : 0 < θ) :
    (1709975 : ℝ) < 1000000 * θ ∧ 1000000 * θ < 1709976 ∧
      (2924017 : ℝ) < 1000000 * θ ^ 2 ∧ 1000000 * θ ^ 2 < 2924018 := by
  have h6 : (θ ^ 2) ^ 3 = 25 := by rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hθ]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h; push_neg at h
    have := pow_le_pow_left₀ hθ0.le (show θ ≤ 1709975 / 1000000 by linarith) 3
    rw [hθ] at this; norm_num at this
  · by_contra h; push_neg at h
    have := pow_le_pow_left₀ (by norm_num) (show (1709976 : ℝ) / 1000000 ≤ θ by linarith) 3
    rw [hθ] at this; norm_num at this
  · by_contra h; push_neg at h
    have := pow_le_pow_left₀ (sq_nonneg θ) (show θ ^ 2 ≤ 2924017 / 1000000 by linarith) 3
    rw [h6] at this; norm_num at this
  · by_contra h; push_neg at h
    have := pow_le_pow_left₀ (by norm_num) (show (2924018 : ℝ) / 1000000 ≤ θ ^ 2 by linarith) 3
    rw [h6] at this; norm_num at this

theorem t25_val_eps_lt (θ : ℝ) (hθ : θ ^ 3 = 5) (hθ0 : 0 < θ) : t25_val θ t25_eps < 123 := by
  obtain ⟨-, h2, -, h4⟩ := t25_theta_bounds θ hθ hθ0
  simp only [t25_val, t25_eps]; push_cast; nlinarith

/-- Claim 3: every `α` of positive norm is `β ε^m` or `β ε^{-m}` with `1 ≤ β₁ < ε₁`. -/
theorem t25_unit_reduce (θ : ℝ) (hθ : θ ^ 3 = 5) (hθ0 : 0 < θ) (α : t25_Z3 5) (hpos : 0 < nm α) :
    ∃ β : t25_Z3 5, ∃ m : ℕ, nm β = nm α ∧ 1 ≤ t25_val θ β ∧ t25_val θ β < t25_val θ t25_eps ∧
      (α = β * pw t25_eps m ∨ α = β * pw t25_epsi m) := by
  have hE1 : 1 < t25_val θ t25_eps := by
    simp only [t25_val, t25_eps]; push_cast; nlinarith [sq_nonneg θ]
  have hEpos : 0 < t25_val θ t25_eps := by linarith
  have hinv : t25_val θ t25_epsi * t25_val θ t25_eps = 1 := by
    rw [← t25_val_mul θ hθ, t25_hee_i, t25_val_one]
  have hnme : nm t25_eps = 1 := by decide +kernel
  have hnmi : nm t25_epsi = 1 := by decide +kernel
  have hv : 0 < t25_val θ α := by
    have h := t25_val_nm θ hθ α
    have h' := t25_val_adj_nonneg θ hθ α
    have hp : (0 : ℝ) < nm α := by exact_mod_cast hpos
    by_contra hc; push_neg at hc; nlinarith
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hv hE1
  rcases n with m | m
  · simp only [Int.ofNat_eq_natCast, zpow_natCast] at hn1 hn2
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at hn2
    have hvb : t25_val θ (α * pw t25_epsi m) * t25_val θ t25_eps ^ m = t25_val θ α := by
      rw [t25_val_mul θ hθ, t25_val_pw θ hθ, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
    have hpm : 0 < t25_val θ t25_eps ^ m := pow_pos hEpos m
    refine ⟨α * pw t25_epsi m, m, by rw [nm_mul, t25_nm_pw _ hnmi, mul_one], ?_, ?_, Or.inl ?_⟩
    · by_contra hc; push_neg at hc
      have : t25_val θ (α * pw t25_epsi m) * t25_val θ t25_eps ^ m < 1 * t25_val θ t25_eps ^ m :=
        mul_lt_mul_of_pos_right hc hpm
      linarith
    · by_contra hc; push_neg at hc
      have : t25_val θ t25_eps * t25_val θ t25_eps ^ m ≤
          t25_val θ (α * pw t25_epsi m) * t25_val θ t25_eps ^ m :=
        mul_le_mul_of_nonneg_right hc hpm.le
      rw [pow_succ] at hn2; nlinarith
    · rw [mul_assoc, pw_eq, pw_eq, ← mul_pow, t25_hee_i, one_pow, mul_one]
  · rw [zpow_negSucc] at hn1
    rw [show Int.negSucc m + 1 = -((m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast] at hn2
    have hvb : t25_val θ (α * pw t25_eps (m + 1)) = t25_val θ α * t25_val θ t25_eps ^ (m + 1) := by
      rw [t25_val_mul θ hθ, t25_val_pw θ hθ]
    have hpm : 0 < t25_val θ t25_eps ^ m := pow_pos hEpos m
    have hpm1 : 0 < t25_val θ t25_eps ^ (m + 1) := pow_pos hEpos (m + 1)
    refine ⟨α * pw t25_eps (m + 1), m + 1, by rw [nm_mul, t25_nm_pw _ hnme, mul_one], ?_, ?_, Or.inr ?_⟩
    · rw [hvb]
      have := mul_le_mul_of_nonneg_right hn1 hpm1.le
      rwa [inv_mul_cancel₀ hpm1.ne'] at this
    · rw [hvb]
      calc t25_val θ α * t25_val θ t25_eps ^ (m + 1)
          < (t25_val θ t25_eps ^ m)⁻¹ * t25_val θ t25_eps ^ (m + 1) :=
            mul_lt_mul_of_pos_right hn2 hpm1
        _ = t25_val θ t25_eps := by rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ hpm.ne', one_mul]
    · rw [mul_assoc, pw_eq, pw_eq, ← mul_pow, t25_hee_e, one_pow, mul_one]

/- ### Integer interval bounds for `k θ`, `k θ²` (scaled by 10⁶) -/

def t25_ub1 (k lo hi : ℤ) : ℤ := if 0 ≤ k then k * hi else k * lo
def t25_lb1 (k lo hi : ℤ) : ℤ := if 0 ≤ k then k * lo else k * hi

theorem t25_ub1_spec (k lo hi : ℤ) (x : ℝ) (h1 : (lo : ℝ) < x) (h2 : x < hi) :
    (k : ℝ) * x ≤ t25_ub1 k lo hi := by
  unfold t25_ub1
  split_ifs with hk
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; nlinarith
  · have : (k : ℝ) < 0 := by exact_mod_cast (by omega : k < 0)
    push_cast; nlinarith

theorem t25_lb1_spec (k lo hi : ℤ) (x : ℝ) (h1 : (lo : ℝ) < x) (h2 : x < hi) :
    (t25_lb1 k lo hi : ℝ) ≤ k * x := by
  unfold t25_lb1
  split_ifs with hk
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; nlinarith
  · have : (k : ℝ) < 0 := by exact_mod_cast (by omega : k < 0)
    push_cast; nlinarith

def t25_ubf (b c : ℤ) : ℤ := t25_ub1 b 1709975 1709976 + t25_ub1 c 2924017 2924018
def t25_lbf (b c : ℤ) : ℤ := t25_lb1 b 1709975 1709976 + t25_lb1 c 2924017 2924018

def t25_nm5 (x : t25_Z3 5) : ℤ :=
  x.a * x.a * x.a + 5 * (x.b * x.b * x.b) + 25 * (x.c * x.c * x.c) - 15 * (x.a * x.b * x.c)

theorem t25_nm5_eq (x : t25_Z3 5) : t25_nm5 x = nm x := by simp only [t25_nm5, nm]; ring

/-- Point check of the box enumeration. -/
def t25_chk (L : ℤ) (x : t25_Z3 5) : Bool :=
  !(decide (0 < t25_nm5 x) && 15600 % t25_nm5 x == 0 && t25_A.contains (t25_nm5 x)) ||
  !(decide (L * ((t25_adj x).a * 1000000 + t25_lbf (t25_adj x).b (t25_adj x).c) ≤
      t25_nm5 x * 1000000)) ||
  t25_boxL.contains x

def t25_allR (f : ℤ → Bool) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, x => f x && t25_allR f n (x + 1)

theorem t25_allR_spec (f : ℤ → Bool) (n : ℕ) (x0 : ℤ) (h : t25_allR f n x0 = true) (x : ℤ)
    (h1 : x0 ≤ x) (h2 : x < x0 + n) : f x = true := by
  induction n generalizing x0 with
  | zero => push_cast at h2; omega
  | succ n ih =>
    simp only [t25_allR, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with h3 | h3
    · rw [← h3]; exact h.1
    · exact ih (x0 + 1) h.2 (by omega) (by push_cast at h2 ⊢; omega)

/-- Joins two consecutive runs of `t25_allR`; used to split large kernel checks into several
declarations, so that the kernel's caches are released between them. -/
theorem t25_allR_add_true (f : ℤ → Bool) (a b : ℕ) (x y : ℤ) (hy : y = x + a)
    (h1 : t25_allR f a x = true) (h2 : t25_allR f b y = true) : t25_allR f (a + b) x = true := by
  induction a generalizing x with
  | zero =>
    rw [Nat.zero_add]
    have : y = x := by simpa using hy
    subst this; exact h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [t25_allR, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (x + 1) (by rw [hy]; push_cast; ring) h1.2⟩

/-- One slice `L ≤ β₁ < U` of the box: `b`, `c` range over fixed intervals, `a` over the interval
cut out by `L ≤ a + bθ + cθ² < U`. -/
def t25_slice (L U blo : ℤ) (nb : ℕ) (clo : ℤ) (nc : ℕ) : Bool :=
  t25_allR (fun b => t25_allR (fun c =>
    t25_allR (fun a => t25_chk L ⟨a, b, c⟩)
      ((U * 1000000 - t25_lbf b c) / 1000000 - (L * 1000000 - t25_ubf b c) / 1000000 + 1).toNat
      ((L * 1000000 - t25_ubf b c) / 1000000)) nc clo) nb blo

def t25_side (L U r blo : ℤ) (nb : ℕ) (clo : ℤ) (nc : ℕ) : Bool :=
  decide (0 < L) && decide (0 ≤ r) && decide (4 * 15600 ≤ r * r * L) &&
  decide (3 * t25_ub1 (blo - 1) 1709975 1709976 < (L - r) * 1000000) &&
  decide ((U + r) * 1000000 ≤ 3 * t25_lb1 (blo + nb) 1709975 1709976) &&
  decide (3 * t25_ub1 (clo - 1) 2924017 2924018 < (L - r) * 1000000) &&
  decide ((U + r) * 1000000 ≤ 3 * t25_lb1 (clo + nc) 2924017 2924018)

theorem t25_A_prop : ∀ n ∈ t25_A, (decide (0 < n) && 15600 % n == 0 && t25_A.contains n) = true ∧
    0 < n ∧ n ≤ 15600 := by
  decide +kernel

/-- Lower coordinate bound used in `t25_slice_sound` (split out to stay within the heartbeat limit). -/
theorem t25_coord_lo (t v L r : ℝ) (y k ub : ℤ) (ht : 0 ≤ t) (hL : L ≤ v)
    (h3r : -r ≤ 3 * (y : ℝ) * t - v) (h2 : (k : ℝ) * (1000000 * t) ≤ ub)
    (h3 : 3 * (ub : ℝ) < (L - r) * 1000000) : k + 1 ≤ y := by
  by_contra hcon
  have h1 : (y : ℝ) ≤ k := by exact_mod_cast (by omega : y ≤ k)
  have h4 : (y : ℝ) * t ≤ k * t := mul_le_mul_of_nonneg_right h1 ht
  nlinarith

/-- Upper coordinate bound used in `t25_slice_sound`. -/
theorem t25_coord_hi (t v U r : ℝ) (y k lb : ℤ) (ht : 0 ≤ t) (hU : v < U)
    (h3r : 3 * (y : ℝ) * t - v ≤ r) (h2 : (lb : ℝ) ≤ k * (1000000 * t))
    (h3 : (U + r) * 1000000 ≤ 3 * (lb : ℝ)) : y < k := by
  by_contra hcon
  have h1 : (k : ℝ) ≤ y := by exact_mod_cast (by omega : k ≤ y)
  have h4 : (k : ℝ) * t ≤ y * t := mul_le_mul_of_nonneg_right h1 ht
  nlinarith

/-- Lower bound on `a` used in `t25_slice_sound`. -/
theorem t25_abound_lo (θ : ℝ) (x : t25_Z3 5) (L : ℤ)
    (tl : ((1709975 : ℤ) : ℝ) < 1000000 * θ) (th : 1000000 * θ < ((1709976 : ℤ) : ℝ))
    (ql : ((2924017 : ℤ) : ℝ) < 1000000 * θ ^ 2) (qh : 1000000 * θ ^ 2 < ((2924018 : ℤ) : ℝ))
    (hL : (L : ℝ) ≤ t25_val θ x) : L * 1000000 - t25_ubf x.b x.c ≤ x.a * 1000000 := by
  have hub := t25_ub1_spec x.b 1709975 1709976 _ tl th
  have huc := t25_ub1_spec x.c 2924017 2924018 _ ql qh
  have hV : t25_val θ x = x.a + x.b * θ + x.c * θ ^ 2 := rfl
  have : ((L * 1000000 - t25_ubf x.b x.c : ℤ) : ℝ) ≤ ((x.a * 1000000 : ℤ) : ℝ) := by
    simp only [t25_ubf]; push_cast; nlinarith
  exact_mod_cast this

/-- Upper bound on `a` used in `t25_slice_sound`. -/
theorem t25_abound_hi (θ : ℝ) (x : t25_Z3 5) (U : ℤ)
    (tl : ((1709975 : ℤ) : ℝ) < 1000000 * θ) (th : 1000000 * θ < ((1709976 : ℤ) : ℝ))
    (ql : ((2924017 : ℤ) : ℝ) < 1000000 * θ ^ 2) (qh : 1000000 * θ ^ 2 < ((2924018 : ℤ) : ℝ))
    (hU : t25_val θ x < U) : x.a * 1000000 < U * 1000000 - t25_lbf x.b x.c := by
  have hlb := t25_lb1_spec x.b 1709975 1709976 _ tl th
  have hlc := t25_lb1_spec x.c 2924017 2924018 _ ql qh
  have hV : t25_val θ x = x.a + x.b * θ + x.c * θ ^ 2 := rfl
  have : ((x.a * 1000000 : ℤ) : ℝ) < ((U * 1000000 - t25_lbf x.b x.c : ℤ) : ℝ) := by
    simp only [t25_lbf]; push_cast; nlinarith
  exact_mod_cast this

/-- The adjugate condition checked by `t25_chk`, used in `t25_slice_sound`. -/
theorem t25_adj_cond (θ : ℝ) (x : t25_Z3 5) (L : ℤ)
    (tl : ((1709975 : ℤ) : ℝ) < 1000000 * θ) (th : 1000000 * θ < ((1709976 : ℤ) : ℝ))
    (ql : ((2924017 : ℤ) : ℝ) < 1000000 * θ ^ 2) (qh : 1000000 * θ ^ 2 < ((2924018 : ℤ) : ℝ))
    (hL0R : (0 : ℝ) < L) (hLW : (L : ℝ) * t25_val θ (t25_adj x) ≤ nm x) :
    L * ((t25_adj x).a * 1000000 + t25_lbf (t25_adj x).b (t25_adj x).c) ≤ t25_nm5 x * 1000000 := by
  have hW : t25_val θ (t25_adj x) = (t25_adj x).a + (t25_adj x).b * θ + (t25_adj x).c * θ ^ 2 := rfl
  have g1 := t25_lb1_spec (t25_adj x).b 1709975 1709976 _ tl th
  have g2 := t25_lb1_spec (t25_adj x).c 2924017 2924018 _ ql qh
  have g3 : ((t25_adj x).a : ℝ) * 1000000 + (t25_lbf (t25_adj x).b (t25_adj x).c : ℝ) ≤
      1000000 * t25_val θ (t25_adj x) := by
    simp only [t25_lbf]; push_cast; rw [hW]; nlinarith
  have g4 : ((L * ((t25_adj x).a * 1000000 + t25_lbf (t25_adj x).b (t25_adj x).c) : ℤ) : ℝ) ≤
      ((t25_nm5 x * 1000000 : ℤ) : ℝ) := by
    rw [t25_nm5_eq]; push_cast
    have := mul_le_mul_of_nonneg_left g3 hL0R.le
    nlinarith
  exact_mod_cast g4

theorem t25_slice_sound (θ : ℝ) (hθ : θ ^ 3 = 5) (hθ0 : 0 < θ) (L U r blo : ℤ) (nb : ℕ) (clo : ℤ)
    (nc : ℕ) (hside : t25_side L U r blo nb clo nc = true) (hchk : t25_slice L U blo nb clo nc = true)
    (x : t25_Z3 5) (hL : (L : ℝ) ≤ t25_val θ x) (hU : t25_val θ x < U) (hA : nm x ∈ t25_A) :
    x ∈ t25_boxL := by
  simp only [t25_side, Bool.and_eq_true, decide_eq_true_eq] at hside
  obtain ⟨⟨⟨⟨⟨⟨hL0, hr0⟩, hr⟩, hb1⟩, hb2⟩, hc1⟩, hc2⟩ := hside
  obtain ⟨t1, t2, q1, q2⟩ := t25_theta_bounds θ hθ hθ0
  obtain ⟨e1, hn0, hn1⟩ := t25_A_prop _ hA
  have hVW := t25_val_nm θ hθ x
  have hW0 := t25_val_adj_nonneg θ hθ x
  have hidb := t25_id_b θ hθ x
  have hidc := t25_id_c θ hθ x
  have hnR : ((nm x : ℤ) : ℝ) ≤ 15600 := by exact_mod_cast hn1
  have hL0R : (0 : ℝ) < L := by exact_mod_cast hL0
  have hLW : (L : ℝ) * t25_val θ (t25_adj x) ≤ nm x := by
    rw [← hVW]; exact mul_le_mul_of_nonneg_right hL hW0
  have hrR : (4 * 15600 : ℝ) ≤ r * r * L := by exact_mod_cast hr
  have hr0R : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hW4 : 4 * t25_val θ (t25_adj x) ≤ (r : ℝ) ^ 2 := by
    have : 4 * t25_val θ (t25_adj x) * L ≤ (r : ℝ) ^ 2 * L := by nlinarith
    exact le_of_mul_le_mul_right this hL0R
  have hb' : (3 * x.b * θ - t25_val θ x) ^ 2 ≤ (r : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((x.c : ℝ) * θ ^ 2 - x.a)]
  have hc' : (3 * x.c * θ ^ 2 - t25_val θ x) ^ 2 ≤ (r : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((x.a : ℝ) - x.b * θ)]
  obtain ⟨hb3, hb4⟩ := abs_le_of_sq_le_sq' hb' hr0R
  obtain ⟨hc3, hc4⟩ := abs_le_of_sq_le_sq' hc' hr0R
  have tl : ((1709975 : ℤ) : ℝ) < 1000000 * θ := by exact_mod_cast t1
  have th : 1000000 * θ < ((1709976 : ℤ) : ℝ) := by exact_mod_cast t2
  have ql : ((2924017 : ℤ) : ℝ) < 1000000 * θ ^ 2 := by exact_mod_cast q1
  have qh : 1000000 * θ ^ 2 < ((2924018 : ℤ) : ℝ) := by exact_mod_cast q2
  have hθ2 : 0 < θ ^ 2 := by positivity
  -- bounds on b
  have hblo : blo ≤ x.b := by
    have := t25_coord_lo θ (t25_val θ x) L r x.b (blo - 1) (t25_ub1 (blo - 1) 1709975 1709976) hθ0.le
      hL hb3 (t25_ub1_spec (blo - 1) 1709975 1709976 _ tl th) (by exact_mod_cast hb1)
    omega
  have hbhi : x.b < blo + nb := by
    have := t25_coord_hi θ (t25_val θ x) U r x.b (blo + nb) (t25_lb1 (blo + nb) 1709975 1709976) hθ0.le
      hU hb4 (t25_lb1_spec (blo + nb) 1709975 1709976 _ tl th) (by exact_mod_cast hb2)
    exact_mod_cast this
  -- bounds on c
  have hclo : clo ≤ x.c := by
    have := t25_coord_lo (θ ^ 2) (t25_val θ x) L r x.c (clo - 1) (t25_ub1 (clo - 1) 2924017 2924018)
      hθ2.le hL hc3 (t25_ub1_spec (clo - 1) 2924017 2924018 _ ql qh) (by exact_mod_cast hc1)
    omega
  have hchi : x.c < clo + nc := by
    have := t25_coord_hi (θ ^ 2) (t25_val θ x) U r x.c (clo + nc) (t25_lb1 (clo + nc) 2924017 2924018)
      hθ2.le hU hc4 (t25_lb1_spec (clo + nc) 2924017 2924018 _ ql qh) (by exact_mod_cast hc2)
    exact_mod_cast this
  -- bounds on a
  have halo := t25_abound_lo θ x L tl th ql qh hL
  have hahi := t25_abound_hi θ x U tl th ql qh hU
  -- the adjugate condition
  have hadj := t25_adj_cond θ x L tl th ql qh hL0R hLW
  -- run the enumeration
  have H1 := t25_allR_spec _ _ _ hchk x.b hblo hbhi
  beta_reduce at H1
  have H2 := t25_allR_spec _ _ _ H1 x.c hclo hchi
  beta_reduce at H2
  have H3 := t25_allR_spec _ _ _ H2 x.a (by omega) (by omega)
  beta_reduce at H3
  change t25_chk L x = true at H3
  rw [← t25_nm5_eq] at e1
  have e2 := decide_eq_true hadj
  simp only [t25_chk, e1, e2] at H3
  simpa using H3

/- ## Part C: local filter (mod 27 and mod 125) -/

def t25_locchk (M p : ℤ) (S : List ℤ) : Bool :=
  t25_allR (fun r => t25_allR (fun s =>
    (r % p == 0 && s % p == 0) || S.contains ((25 * r ^ 3 - s ^ 3) % M)) M.toNat 0) M.toNat 0

theorem t25_loc_sound (M p : ℤ) (S : List ℤ) (hM : 0 < M) (hpM : p ∣ M) (hp : ¬ IsUnit p)
    (h : t25_locchk M p S = true) (u v : ℤ) (huv : IsCoprime u v) : (25 * u ^ 3 - v ^ 3) % M ∈ S := by
  have hu0 : 0 ≤ u % M := Int.emod_nonneg _ hM.ne'
  have hu1 : u % M < M := Int.emod_lt_of_pos _ hM
  have hv0 : 0 ≤ v % M := Int.emod_nonneg _ hM.ne'
  have hv1 : v % M < M := Int.emod_lt_of_pos _ hM
  have H1 := t25_allR_spec _ _ _ h (u % M) hu0 (by omega)
  beta_reduce at H1
  have H2 := t25_allR_spec _ _ _ H1 (v % M) hv0 (by omega)
  beta_reduce at H2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at H2
  rcases H2 with ⟨h1, h2⟩ | h2
  · exfalso
    have hdu : p ∣ u := by
      have := Int.dvd_of_emod_eq_zero h1
      rw [← Int.emod_add_mul_ediv u M]; exact dvd_add this (dvd_mul_of_dvd_left hpM _)
    have hdv : p ∣ v := by
      have := Int.dvd_of_emod_eq_zero h2
      rw [← Int.emod_add_mul_ediv v M]; exact dvd_add this (dvd_mul_of_dvd_left hpM _)
    exact hp (huv.isUnit_of_dvd' hdu hdv)
  · have := (((Int.mod_modEq u M).pow 3).mul_left 25).sub ((Int.mod_modEq v M).pow 3)
    unfold Int.ModEq at this
    rw [← this]; exact h2


/- ## Generated kernel checks and certificates (work/l3b/genlean.py) -/

theorem t25_loc27 : t25_locchk 27 3 t25_S27 = true := by decide +kernel

theorem t25_loc125_0 : t25_allR (fun r => t25_allR (fun s => (r % 5 == 0 && s % 5 == 0) || t25_S125.contains ((25 * r ^ 3 - s ^ 3) % 125)) 125 0) 25 0 = true := by decide +kernel

theorem t25_loc125_1 : t25_allR (fun r => t25_allR (fun s => (r % 5 == 0 && s % 5 == 0) || t25_S125.contains ((25 * r ^ 3 - s ^ 3) % 125)) 125 0) 25 25 = true := by decide +kernel

theorem t25_loc125_2 : t25_allR (fun r => t25_allR (fun s => (r % 5 == 0 && s % 5 == 0) || t25_S125.contains ((25 * r ^ 3 - s ^ 3) % 125)) 125 0) 25 50 = true := by decide +kernel

theorem t25_loc125_3 : t25_allR (fun r => t25_allR (fun s => (r % 5 == 0 && s % 5 == 0) || t25_S125.contains ((25 * r ^ 3 - s ^ 3) % 125)) 125 0) 25 75 = true := by decide +kernel

theorem t25_loc125_4 : t25_allR (fun r => t25_allR (fun s => (r % 5 == 0 && s % 5 == 0) || t25_S125.contains ((25 * r ^ 3 - s ^ 3) % 125)) 125 0) 25 100 = true := by decide +kernel

theorem t25_loc125 : t25_locchk 125 5 t25_S125 = true :=
  t25_allR_add_true _ 25 100 0 25 (by norm_num) t25_loc125_0 (t25_allR_add_true _ 25 75 25 50 (by norm_num) t25_loc125_1 (t25_allR_add_true _ 25 50 50 75 (by norm_num) t25_loc125_2 (t25_allR_add_true _ 25 25 75 100 (by norm_num) t25_loc125_3 (t25_loc125_4))))

theorem t25_alive_chk : t25_allR (fun n => !(15600 % n == 0 && t25_S27.contains (n % 27) &&
    t25_S125.contains (n % 125)) || t25_A.contains n) 15600 1 = true := by decide +kernel

theorem t25_side0 : t25_side 1 2 250 (-48) 98 (-28) 57 = true := by decide +kernel

theorem t25_sl0 : t25_slice 1 2 (-48) 98 (-28) 57 = true := by decide +kernel

theorem t25_side1 : t25_side 2 4 177 (-34) 70 (-19) 40 = true := by decide +kernel

theorem t25_sl1 : t25_slice 2 4 (-34) 70 (-19) 40 = true := by decide +kernel

theorem t25_side2 : t25_side 4 8 125 (-23) 49 (-13) 29 = true := by decide +kernel

theorem t25_sl2 : t25_slice 4 8 (-23) 49 (-13) 29 = true := by decide +kernel

theorem t25_side3 : t25_side 8 16 89 (-15) 36 (-9) 21 = true := by decide +kernel

theorem t25_sl3 : t25_slice 8 16 (-15) 36 (-9) 21 = true := by decide +kernel

theorem t25_side4 : t25_side 16 32 63 (-9) 28 (-5) 16 = true := by decide +kernel

theorem t25_sl4 : t25_slice 16 32 (-9) 28 (-5) 16 = true := by decide +kernel

theorem t25_side5 : t25_side 32 64 45 (-2) 24 (-1) 14 = true := by decide +kernel

theorem t25_sl5 : t25_slice 32 64 (-2) 24 (-1) 14 = true := by decide +kernel

theorem t25_side6 : t25_side 64 123 32 (7) 24 (4) 14 = true := by decide +kernel

theorem t25_sl6 : t25_slice 64 123 (7) 24 (4) 14 = true := by decide +kernel

theorem t25_box_mem (θ : ℝ) (hθ : θ ^ 3 = 5) (hθ0 : 0 < θ) (x : t25_Z3 5) (h1 : 1 ≤ t25_val θ x)
    (h2 : t25_val θ x < t25_val θ t25_eps) (hA : nm x ∈ t25_A) : x ∈ t25_boxL := by
  have hE := t25_val_eps_lt θ hθ hθ0
  rcases lt_or_ge (t25_val θ x) 2 with h | g0
  · exact t25_slice_sound θ hθ hθ0 1 2 250 (-48) 98 (-28) 57 t25_side0 t25_sl0 x (by exact_mod_cast h1) (by exact_mod_cast h) hA
  rcases lt_or_ge (t25_val θ x) 4 with h | g1
  · exact t25_slice_sound θ hθ hθ0 2 4 177 (-34) 70 (-19) 40 t25_side1 t25_sl1 x (by exact_mod_cast g0) (by exact_mod_cast h) hA
  rcases lt_or_ge (t25_val θ x) 8 with h | g2
  · exact t25_slice_sound θ hθ hθ0 4 8 125 (-23) 49 (-13) 29 t25_side2 t25_sl2 x (by exact_mod_cast g1) (by exact_mod_cast h) hA
  rcases lt_or_ge (t25_val θ x) 16 with h | g3
  · exact t25_slice_sound θ hθ hθ0 8 16 89 (-15) 36 (-9) 21 t25_side3 t25_sl3 x (by exact_mod_cast g2) (by exact_mod_cast h) hA
  rcases lt_or_ge (t25_val θ x) 32 with h | g4
  · exact t25_slice_sound θ hθ hθ0 16 32 63 (-9) 28 (-5) 16 t25_side4 t25_sl4 x (by exact_mod_cast g3) (by exact_mod_cast h) hA
  rcases lt_or_ge (t25_val θ x) 64 with h | g5
  · exact t25_slice_sound θ hθ hθ0 32 64 45 (-2) 24 (-1) 14 t25_side5 t25_sl5 x (by exact_mod_cast g4) (by exact_mod_cast h) hA
  exact t25_slice_sound θ hθ hθ0 64 123 32 (7) 24 (4) 14 t25_side6 t25_sl6 x (by exact_mod_cast g5) (by push_cast; linarith) hA

theorem t25_mu_e_7 : pw t25_eps 19 = 1 + ((7 : ℕ) : t25_Z3 5) * (⟨242295599227922961255468685351400340400, 141695326006672470901146906292477927068, 82863929333073027563796866275677463526⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_i_7 : pw t25_epsi 19 = 1 + ((7 : ℕ) : t25_Z3 5) * (⟨-3670037349128461080, -1822200046383213808, 2320764169722320042⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_e_13 : pw t25_eps 12 = 1 + ((13 : ℕ) : t25_Z3 5) * (⟨306736746083250123775680, 179380737301823846179176, 104902491552847051551288⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_i_13 : pw t25_epsi 12 = 1 + ((13 : ℕ) : t25_Z3 5) * (⟨-9382052160, 92447536344, -50855030520⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_e_23 : pw t25_eps 44 = 1 + ((23 : ℕ) : t25_Z3 5) * (⟨1297764104822084253593209115409103772492539274348629852534345020974498396943860633753985600, 758937052503143126117289746944979134472089639981431368321614730317749278583132457194765112, 443829080741235949170677694257992099946281919693890017120452804783204089174569114866703784⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_i_23 : pw t25_epsi 44 = 1 + ((23 : ℕ) : t25_Z3 5) * (⟨259525180374417119481502935306543333095113280, -120841525680009097362524189203078593303025272, -18087810279226456698787584665295753096874472⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_e_67 : pw t25_eps 22 = 1 + ((67 : ℕ) : t25_Z3 5) * (⟨47078906485531966550881036712124676362875920, 27531911531872042430547198952292459807436084, 16100759537220242819375838260642010451251692⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_i_67 : pw t25_epsi 22 = 1 + ((67 : ℕ) : t25_Z3 5) * (⟨954821612190791327760, -359603642846419094404, -116246911960884957820⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_e_79 : pw t25_eps 43 = 1 + ((79 : ℕ) : t25_Z3 5) * (⟨3072396780535699001376102444028123045814398057699917048772572850910331437056542942454480, 1796748537022897207320192929558936850497341887261759189133442630269891123136261132339148, 1050744918672593587627209592588752683405618920313388921034560577312489630183452312647270⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_i_79 : pw t25_epsi 43 = 1 + ((79 : ℕ) : t25_Z3 5) * (⟨3228257944249068718222654441741130929716360, 2316029125000960201029095690919543009896192, -2458470735610859975013919123624372367039254⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_e_127 : pw t25_eps 126 = 1 + ((127 : ℕ) : t25_Z3 5) * (⟨544871839735044784993678689221160574866065635068254255596381782957450462085744803975597134562500238979260352085171736612583984198113812932553922702101617826283700544457064093833870911505525702427411003880244553909343051887069051647260610180115833091209473597520, 318642984887589779255151298481691008490303045020101864719437741866044000748444084859019897024972486705660471912159654732106697675340523462032920286300961715366560679564281171852436640832850447100640346109186040537453065693329373732174285881794329085352482017012, 186343547993681345820785353083221862354968341152434554315982858639111978252326915397325664795155976467461378891971538820404772047174360969337144333776617768248737465337369025915773521237307986126083082847585371031376182070365833933567465231028240204828792657132⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_mu_i_127 : pw t25_epsi 126 = 1 + ((127 : ℕ) : t25_Z3 5) * (⟨544653677923786454413560104836514121267082699560553863596069598758116454030974900645127965385307989574730411933008799564589010000, 1020226501379345008381803185412755001506139060381565178926179322387573117148823196932357418732483404067648839133176095021575226748, -782901015109345886996692951395013253247016198225334291661793593215357859165145068902400145683523203025172575847304494341441928124⟩ : t25_Z3 5) := by
  decide +kernel

theorem t25_cls0 : ∀ k, ((⟨-65, 15, 14⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-65, 15, 14⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls1 : ∀ k, ((⟨-65, 15, 14⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-65, 15, 14⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls2 : ∀ k, ((⟨-45, -5, 19⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-45, -5, 19⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls3 : ∀ k, ((⟨-45, -5, 19⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-45, -5, 19⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls4 : ∀ k, ((⟨-45, 15, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-45, 15, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls5 : ∀ k, ((⟨-45, 15, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-45, 15, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls6 : ∀ k, ((⟨-25, 0, 9⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-25, 0, 9⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls7 : ∀ k, ((⟨-25, 0, 9⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-25, 0, 9⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls8 : ∀ k, ((⟨-15, 0, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-15, 0, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 7 19 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_7 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls9 : ∀ k, ((⟨-15, 0, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-15, 0, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 7 19 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_7 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls10 : ∀ k, ((⟨-15, 10, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-15, 10, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls11 : ∀ k, ((⟨-15, 10, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-15, 10, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls12 : ∀ k, ((⟨-10, -15, 13⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-10, -15, 13⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls13 : ∀ k, ((⟨-10, -15, 13⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-10, -15, 13⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls14 : ∀ k, ((⟨-10, 0, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-10, 0, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls15 : ∀ k, ((⟨-10, 0, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-10, 0, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls16 : ∀ k, ((⟨-10, 20, -6⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-10, 20, -6⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [1] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls17 : ∀ k, ((⟨-10, 20, -6⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-10, 20, -6⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [1] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls18 : ∀ k, ((⟨-8, 2, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-8, 2, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls19 : ∀ k, ((⟨-8, 2, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-8, 2, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls20 : ∀ k, ((⟨-6, -2, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-6, -2, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls21 : ∀ k, ((⟨-6, -2, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-6, -2, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls22 : ∀ k, ((⟨-5, -15, 11⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-5, -15, 11⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls23 : ∀ k, ((⟨-5, -15, 11⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-5, -15, 11⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls24 : ∀ k, ((⟨-5, -5, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-5, -5, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls25 : ∀ k, ((⟨-5, -5, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-5, -5, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls26 : ∀ k, ((⟨-5, 10, -3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-5, 10, -3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [1] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls27 : ∀ k, ((⟨-5, 10, -3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-5, 10, -3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [1] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls28 : ∀ k, ((⟨-5, 10, 3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-5, 10, 3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls29 : ∀ k, ((⟨-5, 10, 3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-5, 10, 3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls30 : ∀ k, ((⟨-5, 15, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-5, 15, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls31 : ∀ k, ((⟨-5, 15, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-5, 15, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls32 : ∀ k, ((⟨-3, -1, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-3, -1, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls33 : ∀ k, ((⟨-3, -1, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-3, -1, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls34 : ∀ k, ((⟨-3, 1, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-3, 1, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls35 : ∀ k, ((⟨-3, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-3, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls36 : ∀ k, ((⟨-2, 1, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-2, 1, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls37 : ∀ k, ((⟨-2, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-2, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls38 : ∀ k, ((⟨-2, 4, 0⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-2, 4, 0⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls39 : ∀ k, ((⟨-2, 4, 0⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-2, 4, 0⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls40 : ∀ k, ((⟨-1, -1, 3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-1, -1, 3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls41 : ∀ k, ((⟨-1, -1, 3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-1, -1, 3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls42 : ∀ k, ((⟨-1, 0, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-1, 0, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls43 : ∀ k, ((⟨-1, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-1, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls44 : ∀ k, ((⟨-1, 2, 0⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-1, 2, 0⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls45 : ∀ k, ((⟨-1, 2, 0⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-1, 2, 0⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls46 : ∀ k, ((⟨-1, 5, 0⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨-1, 5, 0⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls47 : ∀ k, ((⟨-1, 5, 0⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨-1, 5, 0⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls48 : ∀ k, ((⟨0, -10, 8⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨0, -10, 8⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls49 : ∀ k, ((⟨0, -10, 8⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨0, -10, 8⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls50 : ∀ k, ((⟨0, -5, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨0, -5, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls51 : ∀ k, ((⟨0, -5, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨0, -5, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls52 : ∀ k, ((⟨0, 0, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨0, 0, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls53 : ∀ k, ((⟨0, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨0, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls54 : ∀ k, ((⟨0, 0, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨0, 0, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls55 : ∀ k, ((⟨0, 0, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨0, 0, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls56 : ∀ k, ((⟨0, 5, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨0, 5, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls57 : ∀ k, ((⟨0, 5, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨0, 5, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls58 : ∀ k, ((⟨0, 5, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨0, 5, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls59 : ∀ k, ((⟨0, 5, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨0, 5, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls60 : ∀ k, ((⟨0, 10, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨0, 10, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls61 : ∀ k, ((⟨0, 10, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨0, 10, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls62 : ∀ k, ((⟨1, -3, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨1, -3, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls63 : ∀ k, ((⟨1, -3, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨1, -3, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls64 : ∀ k, ((⟨1, 0, 0⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨1, 0, 0⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 7 19 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_7 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls65 : ∀ k, ((⟨1, 0, 0⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨1, 0, 0⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 7 19 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_7 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls66 : ∀ k, ((⟨1, 0, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨1, 0, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_79 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls67 : ∀ k, ((⟨1, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨1, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_79 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls68 : ∀ k, ((⟨1, 1, 0⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨1, 1, 0⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_79 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls69 : ∀ k, ((⟨1, 1, 0⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨1, 1, 0⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_79 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls70 : ∀ k, ((⟨1, 1, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨1, 1, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls71 : ∀ k, ((⟨1, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨1, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls72 : ∀ k, ((⟨1, 3, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨1, 3, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls73 : ∀ k, ((⟨1, 3, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨1, 3, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls74 : ∀ k, ((⟨2, 0, 0⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨2, 0, 0⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 7 19 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_7 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls75 : ∀ k, ((⟨2, 0, 0⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨2, 0, 0⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 7 19 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_7 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls76 : ∀ k, ((⟨2, 0, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨2, 0, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_79 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls77 : ∀ k, ((⟨2, 0, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨2, 0, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_79 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls78 : ∀ k, ((⟨2, 1, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨2, 1, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls79 : ∀ k, ((⟨2, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨2, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls80 : ∀ k, ((⟨2, 2, 0⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨2, 2, 0⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_79 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls81 : ∀ k, ((⟨2, 2, 0⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨2, 2, 0⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_79 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls82 : ∀ k, ((⟨2, 3, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨2, 3, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls83 : ∀ k, ((⟨2, 3, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨2, 3, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls84 : ∀ k, ((⟨2, 3, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨2, 3, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls85 : ∀ k, ((⟨2, 3, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨2, 3, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls86 : ∀ k, ((⟨3, -1, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨3, -1, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls87 : ∀ k, ((⟨3, -1, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨3, -1, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls88 : ∀ k, ((⟨3, 0, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨3, 0, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls89 : ∀ k, ((⟨3, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨3, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls90 : ∀ k, ((⟨3, 1, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨3, 1, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls91 : ∀ k, ((⟨3, 1, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨3, 1, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls92 : ∀ k, ((⟨3, 1, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨3, 1, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls93 : ∀ k, ((⟨3, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨3, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls94 : ∀ k, ((⟨3, 2, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨3, 2, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [1] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls95 : ∀ k, ((⟨3, 2, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨3, 2, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [1] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls96 : ∀ k, ((⟨3, 3, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨3, 3, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls97 : ∀ k, ((⟨3, 3, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨3, 3, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls98 : ∀ k, ((⟨4, 0, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨4, 0, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover2 _ t25_eps t25_epsi _ _ 23 44 67 22 44 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) t25_hee_i t25_mu_e_23 t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls99 : ∀ k, ((⟨4, 0, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨4, 0, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover2 _ t25_epsi t25_eps _ _ 23 44 67 22 44 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) t25_hee_e t25_mu_i_23 t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls100 : ∀ k, ((⟨4, 3, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨4, 3, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls101 : ∀ k, ((⟨4, 3, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨4, 3, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls102 : ∀ k, ((⟨4, 6, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨4, 6, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls103 : ∀ k, ((⟨4, 6, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨4, 6, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls104 : ∀ k, ((⟨5, -5, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, -5, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_79 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls105 : ∀ k, ((⟨5, -5, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, -5, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 79 43 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_79 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls106 : ∀ k, ((⟨5, 0, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, 0, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls107 : ∀ k, ((⟨5, 0, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, 0, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls108 : ∀ k, ((⟨5, 0, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, 0, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls109 : ∀ k, ((⟨5, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, 0, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls110 : ∀ k, ((⟨5, 0, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, 0, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 23 44 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_23 [0] [1] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls111 : ∀ k, ((⟨5, 0, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, 0, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 23 44 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_23 [0, 1] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide +kernel

theorem t25_cls112 : ∀ k, ((⟨5, 5, -4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, 5, -4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls113 : ∀ k, ((⟨5, 5, -4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, 5, -4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls114 : ∀ k, ((⟨5, 5, -3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, 5, -3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls115 : ∀ k, ((⟨5, 5, -3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, 5, -3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls116 : ∀ k, ((⟨5, 5, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, 5, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls117 : ∀ k, ((⟨5, 5, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, 5, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls118 : ∀ k, ((⟨5, 5, 3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, 5, 3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls119 : ∀ k, ((⟨5, 5, 3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, 5, 3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls120 : ∀ k, ((⟨5, 5, 6⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, 5, 6⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls121 : ∀ k, ((⟨5, 5, 6⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, 5, 6⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls122 : ∀ k, ((⟨5, 5, 9⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨5, 5, 9⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls123 : ∀ k, ((⟨5, 5, 9⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨5, 5, 9⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls124 : ∀ k, ((⟨6, 1, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨6, 1, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls125 : ∀ k, ((⟨6, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨6, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls126 : ∀ k, ((⟨6, 4, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨6, 4, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [1] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls127 : ∀ k, ((⟨6, 4, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨6, 4, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [1] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls128 : ∀ k, ((⟨7, -3, 0⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨7, -3, 0⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls129 : ∀ k, ((⟨7, -3, 0⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨7, -3, 0⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls130 : ∀ k, ((⟨7, -1, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨7, -1, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls131 : ∀ k, ((⟨7, -1, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨7, -1, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls132 : ∀ k, ((⟨7, 3, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨7, 3, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls133 : ∀ k, ((⟨7, 3, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨7, 3, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls134 : ∀ k, ((⟨7, 3, 3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨7, 3, 3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls135 : ∀ k, ((⟨7, 3, 3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨7, 3, 3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls136 : ∀ k, ((⟨7, 4, 3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨7, 4, 3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls137 : ∀ k, ((⟨7, 4, 3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨7, 4, 3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls138 : ∀ k, ((⟨7, 6, 3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨7, 6, 3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls139 : ∀ k, ((⟨7, 6, 3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨7, 6, 3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls140 : ∀ k, ((⟨8, 0, -2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨8, 0, -2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover2 _ t25_eps t25_epsi _ _ 23 44 67 22 44 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) t25_hee_i t25_mu_e_23 t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls141 : ∀ k, ((⟨8, 0, -2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨8, 0, -2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover2 _ t25_epsi t25_eps _ _ 23 44 67 22 44 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) t25_hee_e t25_mu_i_23 t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls142 : ∀ k, ((⟨8, 3, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨8, 3, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls143 : ∀ k, ((⟨8, 3, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨8, 3, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls144 : ∀ k, ((⟨8, 5, 3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨8, 5, 3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls145 : ∀ k, ((⟨8, 5, 3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨8, 5, 3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls146 : ∀ k, ((⟨8, 6, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨8, 6, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls147 : ∀ k, ((⟨8, 6, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨8, 6, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls148 : ∀ k, ((⟨9, 1, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨9, 1, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls149 : ∀ k, ((⟨9, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨9, 1, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls150 : ∀ k, ((⟨9, 4, -5⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨9, 4, -5⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls151 : ∀ k, ((⟨9, 4, -5⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨9, 4, -5⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls152 : ∀ k, ((⟨10, 0, -3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨10, 0, -3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls153 : ∀ k, ((⟨10, 0, -3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨10, 0, -3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls154 : ∀ k, ((⟨10, 0, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨10, 0, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls155 : ∀ k, ((⟨10, 0, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨10, 0, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls156 : ∀ k, ((⟨10, 0, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨10, 0, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls157 : ∀ k, ((⟨10, 0, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨10, 0, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls158 : ∀ k, ((⟨10, 0, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨10, 0, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 23 44 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_23 [0] [1] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls159 : ∀ k, ((⟨10, 0, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨10, 0, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 23 44 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_23 [0, 1] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide +kernel

theorem t25_cls160 : ∀ k, ((⟨10, 5, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨10, 5, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls161 : ∀ k, ((⟨10, 5, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨10, 5, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls162 : ∀ k, ((⟨10, 10, -8⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨10, 10, -8⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls163 : ∀ k, ((⟨10, 10, -8⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨10, 10, -8⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls164 : ∀ k, ((⟨11, 5, 3⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨11, 5, 3⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls165 : ∀ k, ((⟨11, 5, 3⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨11, 5, 3⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls166 : ∀ k, ((⟨11, 7, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨11, 7, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls167 : ∀ k, ((⟨11, 7, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨11, 7, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls168 : ∀ k, ((⟨12, 7, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨12, 7, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls169 : ∀ k, ((⟨12, 7, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨12, 7, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls170 : ∀ k, ((⟨13, 7, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨13, 7, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls171 : ∀ k, ((⟨13, 7, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨13, 7, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls172 : ∀ k, ((⟨14, 8, 6⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨14, 8, 6⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls173 : ∀ k, ((⟨14, 8, 6⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨14, 8, 6⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls174 : ∀ k, ((⟨15, -5, 1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨15, -5, 1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls175 : ∀ k, ((⟨15, -5, 1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨15, -5, 1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls176 : ∀ k, ((⟨15, -5, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨15, -5, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls177 : ∀ k, ((⟨15, -5, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨15, -5, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls178 : ∀ k, ((⟨15, 5, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨15, 5, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls179 : ∀ k, ((⟨15, 5, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨15, 5, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls180 : ∀ k, ((⟨15, 5, 8⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨15, 5, 8⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls181 : ∀ k, ((⟨15, 5, 8⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨15, 5, 8⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls182 : ∀ k, ((⟨15, 10, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨15, 10, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls183 : ∀ k, ((⟨15, 10, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨15, 10, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls184 : ∀ k, ((⟨15, 10, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨15, 10, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls185 : ∀ k, ((⟨15, 10, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨15, 10, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls186 : ∀ k, ((⟨15, 15, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨15, 15, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls187 : ∀ k, ((⟨15, 15, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨15, 15, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls188 : ∀ k, ((⟨17, 9, 5⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨17, 9, 5⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls189 : ∀ k, ((⟨17, 9, 5⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨17, 9, 5⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls190 : ∀ k, ((⟨20, -25, 9⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨20, -25, 9⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls191 : ∀ k, ((⟨20, -25, 9⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨20, -25, 9⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls192 : ∀ k, ((⟨20, 0, -6⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨20, 0, -6⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls193 : ∀ k, ((⟨20, 0, -6⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨20, 0, -6⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls194 : ∀ k, ((⟨20, 0, -2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨20, 0, -2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls195 : ∀ k, ((⟨20, 0, -2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨20, 0, -2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls196 : ∀ k, ((⟨20, 5, -9⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨20, 5, -9⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls197 : ∀ k, ((⟨20, 5, -9⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨20, 5, -9⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls198 : ∀ k, ((⟨20, 10, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨20, 10, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls199 : ∀ k, ((⟨20, 10, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨20, 10, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls200 : ∀ k, ((⟨20, 15, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨20, 15, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls201 : ∀ k, ((⟨20, 15, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨20, 15, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls202 : ∀ k, ((⟨20, 15, 9⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨20, 15, 9⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls203 : ∀ k, ((⟨20, 15, 9⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨20, 15, 9⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls204 : ∀ k, ((⟨21, 12, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨21, 12, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls205 : ∀ k, ((⟨21, 12, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨21, 12, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls206 : ∀ k, ((⟨21, 13, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨21, 13, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls207 : ∀ k, ((⟨21, 13, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨21, 13, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls208 : ∀ k, ((⟨22, 14, 8⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨22, 14, 8⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls209 : ∀ k, ((⟨22, 14, 8⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨22, 14, 8⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls210 : ∀ k, ((⟨24, 13, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨24, 13, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 127 126 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_127 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls211 : ∀ k, ((⟨24, 13, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨24, 13, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 127 126 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_127 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls212 : ∀ k, ((⟨24, 14, 8⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨24, 14, 8⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls213 : ∀ k, ((⟨24, 14, 8⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨24, 14, 8⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls214 : ∀ k, ((⟨25, 0, -1⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨25, 0, -1⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls215 : ∀ k, ((⟨25, 0, -1⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨25, 0, -1⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [0] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls216 : ∀ k, ((⟨25, 15, 8⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨25, 15, 8⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls217 : ∀ k, ((⟨25, 15, 8⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨25, 15, 8⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls218 : ∀ k, ((⟨25, 15, 9⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨25, 15, 9⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls219 : ∀ k, ((⟨25, 15, 9⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨25, 15, 9⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls220 : ∀ k, ((⟨25, 15, 11⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨25, 15, 11⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls221 : ∀ k, ((⟨25, 15, 11⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨25, 15, 11⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls222 : ∀ k, ((⟨26, 15, 9⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨26, 15, 9⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls223 : ∀ k, ((⟨26, 15, 9⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨26, 15, 9⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls224 : ∀ k, ((⟨29, 17, 9⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨29, 17, 9⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls225 : ∀ k, ((⟨29, 17, 9⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨29, 17, 9⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls226 : ∀ k, ((⟨30, -20, 2⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨30, -20, 2⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls227 : ∀ k, ((⟨30, -20, 2⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨30, -20, 2⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls228 : ∀ k, ((⟨30, 10, 4⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨30, 10, 4⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls229 : ∀ k, ((⟨30, 10, 4⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨30, 10, 4⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls230 : ∀ k, ((⟨30, 15, 7⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨30, 15, 7⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls231 : ∀ k, ((⟨30, 15, 7⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨30, 15, 7⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls232 : ∀ k, ((⟨30, 20, 8⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨30, 20, 8⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls233 : ∀ k, ((⟨30, 20, 8⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨30, 20, 8⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls234 : ∀ k, ((⟨31, 18, 11⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨31, 18, 11⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls235 : ∀ k, ((⟨31, 18, 11⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨31, 18, 11⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls236 : ∀ k, ((⟨33, 19, 11⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨33, 19, 11⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls237 : ∀ k, ((⟨33, 19, 11⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨33, 19, 11⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls238 : ∀ k, ((⟨33, 20, 11⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨33, 20, 11⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls239 : ∀ k, ((⟨33, 20, 11⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨33, 20, 11⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls240 : ∀ k, ((⟨35, 20, 11⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨35, 20, 11⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls241 : ∀ k, ((⟨35, 20, 11⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨35, 20, 11⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls242 : ∀ k, ((⟨35, 20, 12⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨35, 20, 12⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_67 [] [1] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls243 : ∀ k, ((⟨35, 20, 12⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨35, 20, 12⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 67 22 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_67 [1] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls244 : ∀ k, ((⟨41, 24, 14⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨41, 24, 14⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 7 19 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_7 [] [1] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls245 : ∀ k, ((⟨41, 24, 14⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨41, 24, 14⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 7 19 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_7 [1] [] (by decide +kernel) k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> decide +kernel

theorem t25_cls246 : ∀ k, ((⟨60, 10, -26⟩ : t25_Z3 5) * pw t25_eps k).b = 0 →
    (⟨60, 10, -26⟩ : t25_Z3 5) * pw t25_eps k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_eps t25_epsi _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_i
      t25_mu_e_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_cls247 : ∀ k, ((⟨60, 10, -26⟩ : t25_Z3 5) * pw t25_epsi k).b = 0 →
    (⟨60, 10, -26⟩ : t25_Z3 5) * pw t25_epsi k ∈ t25_candL := by
  intro k hk
  have h := t25_zeros_of_cover1 _ t25_epsi t25_eps _ 13 12 (by norm_num) (by norm_num) (by norm_num) t25_hee_e
      t25_mu_i_13 [] [] (by decide +kernel) k hk
  simp only [List.not_mem_nil] at h

theorem t25_zc_e : ∀ β ∈ t25_boxL, ∀ k, (β * pw t25_eps k).b = 0 → β * pw t25_eps k ∈ t25_candL := by
  intro β hβ
  simp only [t25_boxL, List.mem_cons, List.not_mem_nil, or_false] at hβ
  rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact t25_cls0
  · exact t25_cls2
  · exact t25_cls4
  · exact t25_cls6
  · exact t25_cls8
  · exact t25_cls10
  · exact t25_cls12
  · exact t25_cls14
  · exact t25_cls16
  · exact t25_cls18
  · exact t25_cls20
  · exact t25_cls22
  · exact t25_cls24
  · exact t25_cls26
  · exact t25_cls28
  · exact t25_cls30
  · exact t25_cls32
  · exact t25_cls34
  · exact t25_cls36
  · exact t25_cls38
  · exact t25_cls40
  · exact t25_cls42
  · exact t25_cls44
  · exact t25_cls46
  · exact t25_cls48
  · exact t25_cls50
  · exact t25_cls52
  · exact t25_cls54
  · exact t25_cls56
  · exact t25_cls58
  · exact t25_cls60
  · exact t25_cls62
  · exact t25_cls64
  · exact t25_cls66
  · exact t25_cls68
  · exact t25_cls70
  · exact t25_cls72
  · exact t25_cls74
  · exact t25_cls76
  · exact t25_cls78
  · exact t25_cls80
  · exact t25_cls82
  · exact t25_cls84
  · exact t25_cls86
  · exact t25_cls88
  · exact t25_cls90
  · exact t25_cls92
  · exact t25_cls94
  · exact t25_cls96
  · exact t25_cls98
  · exact t25_cls100
  · exact t25_cls102
  · exact t25_cls104
  · exact t25_cls106
  · exact t25_cls108
  · exact t25_cls110
  · exact t25_cls112
  · exact t25_cls114
  · exact t25_cls116
  · exact t25_cls118
  · exact t25_cls120
  · exact t25_cls122
  · exact t25_cls124
  · exact t25_cls126
  · exact t25_cls128
  · exact t25_cls130
  · exact t25_cls132
  · exact t25_cls134
  · exact t25_cls136
  · exact t25_cls138
  · exact t25_cls140
  · exact t25_cls142
  · exact t25_cls144
  · exact t25_cls146
  · exact t25_cls148
  · exact t25_cls150
  · exact t25_cls152
  · exact t25_cls154
  · exact t25_cls156
  · exact t25_cls158
  · exact t25_cls160
  · exact t25_cls162
  · exact t25_cls164
  · exact t25_cls166
  · exact t25_cls168
  · exact t25_cls170
  · exact t25_cls172
  · exact t25_cls174
  · exact t25_cls176
  · exact t25_cls178
  · exact t25_cls180
  · exact t25_cls182
  · exact t25_cls184
  · exact t25_cls186
  · exact t25_cls188
  · exact t25_cls190
  · exact t25_cls192
  · exact t25_cls194
  · exact t25_cls196
  · exact t25_cls198
  · exact t25_cls200
  · exact t25_cls202
  · exact t25_cls204
  · exact t25_cls206
  · exact t25_cls208
  · exact t25_cls210
  · exact t25_cls212
  · exact t25_cls214
  · exact t25_cls216
  · exact t25_cls218
  · exact t25_cls220
  · exact t25_cls222
  · exact t25_cls224
  · exact t25_cls226
  · exact t25_cls228
  · exact t25_cls230
  · exact t25_cls232
  · exact t25_cls234
  · exact t25_cls236
  · exact t25_cls238
  · exact t25_cls240
  · exact t25_cls242
  · exact t25_cls244
  · exact t25_cls246

theorem t25_zc_i : ∀ β ∈ t25_boxL, ∀ k, (β * pw t25_epsi k).b = 0 → β * pw t25_epsi k ∈ t25_candL := by
  intro β hβ
  simp only [t25_boxL, List.mem_cons, List.not_mem_nil, or_false] at hβ
  rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact t25_cls1
  · exact t25_cls3
  · exact t25_cls5
  · exact t25_cls7
  · exact t25_cls9
  · exact t25_cls11
  · exact t25_cls13
  · exact t25_cls15
  · exact t25_cls17
  · exact t25_cls19
  · exact t25_cls21
  · exact t25_cls23
  · exact t25_cls25
  · exact t25_cls27
  · exact t25_cls29
  · exact t25_cls31
  · exact t25_cls33
  · exact t25_cls35
  · exact t25_cls37
  · exact t25_cls39
  · exact t25_cls41
  · exact t25_cls43
  · exact t25_cls45
  · exact t25_cls47
  · exact t25_cls49
  · exact t25_cls51
  · exact t25_cls53
  · exact t25_cls55
  · exact t25_cls57
  · exact t25_cls59
  · exact t25_cls61
  · exact t25_cls63
  · exact t25_cls65
  · exact t25_cls67
  · exact t25_cls69
  · exact t25_cls71
  · exact t25_cls73
  · exact t25_cls75
  · exact t25_cls77
  · exact t25_cls79
  · exact t25_cls81
  · exact t25_cls83
  · exact t25_cls85
  · exact t25_cls87
  · exact t25_cls89
  · exact t25_cls91
  · exact t25_cls93
  · exact t25_cls95
  · exact t25_cls97
  · exact t25_cls99
  · exact t25_cls101
  · exact t25_cls103
  · exact t25_cls105
  · exact t25_cls107
  · exact t25_cls109
  · exact t25_cls111
  · exact t25_cls113
  · exact t25_cls115
  · exact t25_cls117
  · exact t25_cls119
  · exact t25_cls121
  · exact t25_cls123
  · exact t25_cls125
  · exact t25_cls127
  · exact t25_cls129
  · exact t25_cls131
  · exact t25_cls133
  · exact t25_cls135
  · exact t25_cls137
  · exact t25_cls139
  · exact t25_cls141
  · exact t25_cls143
  · exact t25_cls145
  · exact t25_cls147
  · exact t25_cls149
  · exact t25_cls151
  · exact t25_cls153
  · exact t25_cls155
  · exact t25_cls157
  · exact t25_cls159
  · exact t25_cls161
  · exact t25_cls163
  · exact t25_cls165
  · exact t25_cls167
  · exact t25_cls169
  · exact t25_cls171
  · exact t25_cls173
  · exact t25_cls175
  · exact t25_cls177
  · exact t25_cls179
  · exact t25_cls181
  · exact t25_cls183
  · exact t25_cls185
  · exact t25_cls187
  · exact t25_cls189
  · exact t25_cls191
  · exact t25_cls193
  · exact t25_cls195
  · exact t25_cls197
  · exact t25_cls199
  · exact t25_cls201
  · exact t25_cls203
  · exact t25_cls205
  · exact t25_cls207
  · exact t25_cls209
  · exact t25_cls211
  · exact t25_cls213
  · exact t25_cls215
  · exact t25_cls217
  · exact t25_cls219
  · exact t25_cls221
  · exact t25_cls223
  · exact t25_cls225
  · exact t25_cls227
  · exact t25_cls229
  · exact t25_cls231
  · exact t25_cls233
  · exact t25_cls235
  · exact t25_cls237
  · exact t25_cls239
  · exact t25_cls241
  · exact t25_cls243
  · exact t25_cls245
  · exact t25_cls247

theorem t25_cand_ok : ∀ x ∈ t25_candL, ∀ v u D : ℤ, 0 < u → 0 < v → 0 < D → D * u + 3 ≤ D * v →
    D ^ 2 * (v ^ 3 - 25 * u ^ 3) = v - 25 * u → x = ⟨-v, 0, u⟩ → False := by
  intro x hx v u D hu hv hD hX hk hxe
  simp only [t25_candL, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    have ev : v = 70 := by omega
    have eu : u = 24 := by omega
    subst ev eu
    have h4 : D ^ 2 * (2600) = 530 := by linear_combination (-1 : ℤ) * hk
    generalize D ^ 2 = E at h4
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    have ev : v = 35 := by omega
    have eu : u = 12 := by omega
    subst ev eu
    have h4 : D ^ 2 * (325) = 265 := by linear_combination (-1 : ℤ) * hk
    generalize D ^ 2 = E at h4
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    have ev : v = 25 := by omega
    have eu : u = 9 := by omega
    subst ev eu
    have h4 : D ^ 2 * (2600) = 200 := by linear_combination (-1 : ℤ) * hk
    generalize D ^ 2 = E at h4
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    have ev : v = 15 := by omega
    have eu : u = 7 := by omega
    subst ev eu
    have h4 : D ^ 2 * (5200) = 160 := by linear_combination (-1 : ℤ) * hk
    generalize D ^ 2 = E at h4
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    have ev : v = 10 := by omega
    have eu : u = 4 := by omega
    subst ev eu
    have h4 : D ^ 2 * (600) = 90 := by linear_combination (-1 : ℤ) * hk
    generalize D ^ 2 = E at h4
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    have ev : v = 5 := by omega
    have eu : u = 2 := by omega
    subst ev eu
    have h4 : D ^ 2 * (75) = 45 := by linear_combination (-1 : ℤ) * hk
    generalize D ^ 2 = E at h4
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    have ev : v = 1 := by omega
    have eu : u = 1 := by omega
    subst ev eu
    have h4 : D ^ 2 * (24) = 24 := by linear_combination (-1 : ℤ) * hk
    generalize D ^ 2 = E at h4
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega
  · simp only [t25_Z3.mk.injEq] at hxe
    obtain ⟨h1, -, h3⟩ := hxe
    omega

/- ## Assembly -/

theorem t25_alive (u v : ℤ) (huv : IsCoprime u v) (h0 : 0 < 25 * u ^ 3 - v ^ 3)
    (hd : 25 * u ^ 3 - v ^ 3 ∣ 15600) : 25 * u ^ 3 - v ^ 3 ∈ t25_A := by
  have h27 := t25_loc_sound 27 3 t25_S27 (by norm_num) (by norm_num)
    (by rw [Int.isUnit_iff]; norm_num) t25_loc27 u v huv
  have h125 := t25_loc_sound 125 5 t25_S125 (by norm_num) (by norm_num)
    (by rw [Int.isUnit_iff]; norm_num) t25_loc125 u v huv
  generalize 25 * u ^ 3 - v ^ 3 = n at *
  have hle : n ≤ 15600 := Int.le_of_dvd (by norm_num) hd
  have hmod : 15600 % n = 0 := Int.emod_eq_zero_of_dvd hd
  have H := t25_allR_spec _ _ _ t25_alive_chk n (by omega) (by omega)
  beta_reduce at H
  have e : (15600 % n == 0 && t25_S27.contains (n % 27) && t25_S125.contains (n % 125)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
    exact ⟨⟨hmod, h27⟩, h125⟩
  rw [e] at H
  simpa using H

theorem k3_twentyfive_no_solution (n m : ℕ) (hm : n + 3 ≤ m)
    (h : (m + 1) * (m + 2) * (m + 3) = 25 * ((n + 1) * (n + 2) * (n + 3))) : False := by
  have hZ : ((m : ℤ) + 2) ^ 3 - ((m : ℤ) + 2) = 25 * (((n : ℤ) + 2) ^ 3 - ((n : ℤ) + 2)) := by
    have h' : ((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3) =
        25 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)) := by exact_mod_cast h
    linear_combination h'
  obtain ⟨D, u, v, hD, hX, hY, hu, hv, hcop, hk, hdvd, hc0⟩ :=
    t25_reduce 25 ((m : ℤ) + 2) ((n : ℤ) + 2) (by norm_num) (by omega) (by omega) hZ
  have hX3 : D * u + 3 ≤ D * v := by rw [← hX, ← hY]; push_cast; omega
  have hdvd' : v ^ 3 - 25 * u ^ 3 ∣ 15600 := by
    have e : (25 : ℤ) ^ 3 - 25 = 15600 := by norm_num
    rwa [e] at hdvd
  -- the sign: c = v³ - 25u³ is negative
  have hneg : v ^ 3 - 25 * u ^ 3 < 0 := by
    rcases lt_or_gt_of_ne hc0 with h1 | h1
    · exact h1
    · exfalso
      have hle : v ^ 3 - 25 * u ^ 3 ≤ 15600 := Int.le_of_dvd (by norm_num) hdvd'
      have hD2 : 1 ≤ D ^ 2 := by nlinarith
      have h2 : 1 ≤ v - 25 * u := by
        have : 1 * (v ^ 3 - 25 * u ^ 3) ≤ D ^ 2 * (v ^ 3 - 25 * u ^ 3) :=
          mul_le_mul_of_nonneg_right hD2 h1.le
        linarith
      have h3 : (25 * u + 1) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by omega) (by linarith) 3
      have hu2 : 1 ≤ u * u := by nlinarith
      have hu3 : 1 ≤ u * u * u := by nlinarith
      nlinarith
  have hnpos : 0 < 25 * u ^ 3 - v ^ 3 := by linarith
  have hnd : 25 * u ^ 3 - v ^ 3 ∣ 15600 := by
    rw [show 25 * u ^ 3 - v ^ 3 = -(v ^ 3 - 25 * u ^ 3) by ring, neg_dvd]; exact hdvd'
  have hA := t25_alive u v hcop hnpos hnd
  obtain ⟨θ, hθ0, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ^ 3 = 5 :=
    ⟨(5 : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ), by positivity, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩
  have hnmα : nm (⟨-v, 0, u⟩ : t25_Z3 5) = 25 * u ^ 3 - v ^ 3 := by simp only [nm]; ring
  obtain ⟨β, k, hnm, h1, h2, hα⟩ := t25_unit_reduce θ hθ hθ0 ⟨-v, 0, u⟩ (by rw [hnmα]; exact hnpos)
  have hβ : β ∈ t25_boxL := t25_box_mem θ hθ hθ0 β h1 h2 (by rw [hnm, hnmα]; exact hA)
  rcases hα with hα | hα
  · have hb : (β * pw t25_eps k).b = 0 := by rw [← hα]
    have hmem := t25_zc_e β hβ k hb
    rw [← hα] at hmem
    exact t25_cand_ok _ hmem v u D hu hv hD hX3 hk rfl
  · have hb : (β * pw t25_epsi k).b = 0 := by rw [← hα]
    have hmem := t25_zc_i β hβ k hb
    rw [← hα] at hmem
    exact t25_cand_ok _ hmem v u D hu hv hD hX3 hk rfl

theorem t25_prod_Icc_len3 (x : ℕ) :
    ∏ i ∈ Finset.Icc 1 3, (x + i) = (x + 1) * (x + 2) * (x + 3) := by
  rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

theorem no_rep_k3_n25 (n m : ℕ) (hm : n + 3 ≤ m) :
    ∏ i ∈ Finset.Icc 1 3, (m + i) ≠ 25 * ∏ i ∈ Finset.Icc 1 3, (n + i) := by
  rw [t25_prod_Icc_len3, t25_prod_Icc_len3]
  intro h
  exact k3_twentyfive_no_solution n m hm h

end Bounty
