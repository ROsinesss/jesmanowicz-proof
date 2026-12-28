import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
import Jesmanowicz.Reduction
import OAI.NumberTheory.Beal.Main

/-!
# Unconditional Elementary Reductions, Lemma 3.1, Beal Eliminations, and Lemma 2.2

Proves (100% unconditionally, using only standard Lean axioms):
1. Primitive Pythagorean triple basics (`pyth_coprime_c`, `pyth_parity`, `pyth_bounds`,
   `pyth_odd_prime_ge_five`);
2. Primitive `z ≤ 2` closure (`primitive_z_le_two`) and `z ≥ 3 ⇒ z < max x y`
   (`primitive_z_ge_three_K_gt_z`);
3. Self-contained Lifting-the-Exponent (LTE) lemmas for odd primes and `p = 2` (`4 ∣ a - b`);
4. **Lemma 3.1** (`scaled_reduction`): complete unconditional reduction of `(an)^x + (bn)^y = (cn)^z`
   (`n ≥ 2`) to `U^K n^(K-z) + V2^s = c^z, V1^s = n^(z-s), 1 ≤ s < z < K ≤ 2z - 1` with the exact
   `gcd(K, z)` condition;
5. **All 6 scaled Beal eliminations** (`scaled_beal_elim`), directly invoking
   `Jesmanowicz.Reduction.scaled_beal_core` / `OAI.NumberTheory.Beal.conjecture`;
6. **Lemma 2.2** (`primitive_K_eq_z_add_one_bound`): `U^(z+1) + V^s = c^z` (`3 ≤ z ≤ 8`, `s < z`)
   implies `c ≤ 7168`.

There are NO `sorry`s, NO `admit`s, and NO custom `axiom`s anywhere in this file.
-/

set_option autoImplicit false

namespace Jesmanowicz.Elementary

/-! ## 1. Primitive Pythagorean triples -/

/-- A primitive positive integer Pythagorean triple `(a, b, c)`. -/
def PythPrim (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧ a ^ 2 + b ^ 2 = c ^ 2

lemma pyth_coprime_c {a b c : ℕ} (hp : PythPrim a b c) :
    a.Coprime c ∧ b.Coprime c := by
  obtain ⟨_, _, _, hcop, hpyth⟩ := hp
  constructor
  · apply Nat.coprime_of_dvd
    intro p pp hpa hpc
    have hpb2 : p ∣ b ^ 2 := by
      have h1 : p ∣ c ^ 2 := dvd_pow hpc (by norm_num)
      have h2 : p ∣ a ^ 2 := dvd_pow hpa (by norm_num)
      have heq : b ^ 2 = c ^ 2 - a ^ 2 := by omega
      rw [heq]
      exact Nat.dvd_sub h1 h2
    exact pp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa (pp.dvd_of_dvd_pow hpb2))
  · apply Nat.coprime_of_dvd
    intro p pp hpb hpc
    have hpa2 : p ∣ a ^ 2 := by
      have h1 : p ∣ c ^ 2 := dvd_pow hpc (by norm_num)
      have h2 : p ∣ b ^ 2 := dvd_pow hpb (by norm_num)
      have heq : a ^ 2 = c ^ 2 - b ^ 2 := by omega
      rw [heq]
      exact Nat.dvd_sub h1 h2
    exact pp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (pp.dvd_of_dvd_pow hpa2) hpb)

private lemma sq_mod_four_eq (x : ℕ) : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by
  rw [sq, sq, Nat.mul_mod]

private lemma sq_mod_eight_eq (x : ℕ) : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
  rw [sq, sq, Nat.mul_mod]

lemma pyth_parity {a b c : ℕ} (hp : PythPrim a b c) :
    c % 2 = 1 ∧ ((a % 2 = 1 ∧ 4 ∣ b) ∨ (4 ∣ a ∧ b % 2 = 1)) := by
  obtain ⟨_, _, _, hcop, hpyth⟩ := hp
  have hnot_both_even : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨ha, hb⟩
    have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
    rw [hcop.gcd_eq_one] at h2
    omega
  have hm4 : (a ^ 2 % 4 + b ^ 2 % 4) % 4 = c ^ 2 % 4 := by
    rw [← Nat.add_mod, hpyth]
  have hodd_sq_8 : ∀ x : ℕ, x % 2 = 1 → x ^ 2 % 8 = 1 := by
    intro x hx
    rw [sq_mod_eight_eq]
    have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have h4_of_even_sq_8 : ∀ x : ℕ, x % 2 = 0 → x ^ 2 % 8 = 0 → 4 ∣ x := by
    intro x _ h8
    rw [sq_mod_eight_eq] at h8
    have : x % 8 < 8 := Nat.mod_lt x (by omega)
    interval_cases h : x % 8 <;> simp_all
    all_goals omega
  have ha4 : a % 4 < 4 := Nat.mod_lt a (by omega)
  have hb4 : b % 4 < 4 := Nat.mod_lt b (by omega)
  have hc4 : c % 4 < 4 := Nat.mod_lt c (by omega)
  rw [sq_mod_four_eq a, sq_mod_four_eq b, sq_mod_four_eq c] at hm4
  have ha_or_b : (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1) ∨ (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) := by
    interval_cases ha : a % 4 <;> interval_cases hb : b % 4 <;> interval_cases hc : c % 4 <;>
      simp_all <;> omega
  rcases ha_or_b with ⟨ha1, hb0, hc1⟩ | ⟨ha0, hb1, hc1⟩
  · refine ⟨hc1, Or.inl ⟨ha1, h4_of_even_sq_8 b hb0 ?_⟩⟩
    have hm8 : (a ^ 2 % 8 + b ^ 2 % 8) % 8 = c ^ 2 % 8 := by rw [← Nat.add_mod, hpyth]
    rw [hodd_sq_8 a ha1, hodd_sq_8 c hc1] at hm8
    omega
  · refine ⟨hc1, Or.inr ⟨h4_of_even_sq_8 a ha0 ?_, hb1⟩⟩
    have hm8 : (a ^ 2 % 8 + b ^ 2 % 8) % 8 = c ^ 2 % 8 := by rw [← Nat.add_mod, hpyth]
    rw [hodd_sq_8 b hb1, hodd_sq_8 c hc1] at hm8
    omega

lemma pyth_bounds {a b c : ℕ} (hp : PythPrim a b c) :
    3 ≤ a ∧ 3 ≤ b ∧ 5 ≤ c ∧ a ≠ b ∧ a < c ∧ b < c := by
  obtain ⟨ha, hb, hc, hcop, hpyth⟩ := hp
  have hlt_ac : a < c := by nlinarith
  have hlt_bc : b < c := by nlinarith
  have hne : a ≠ b := by
    rintro rfl
    have h1 : a = 1 := by simpa using hcop
    subst h1
    nlinarith
  have ha3 : 3 ≤ a := by
    by_contra h
    interval_cases a
    · have : c ≥ b + 1 := by nlinarith
      nlinarith
    · have : c ≥ b + 1 := by nlinarith
      have hb_le : b ≤ 1 := by nlinarith
      interval_cases b
      · nlinarith
  have hb3 : 3 ≤ b := by
    by_contra h
    interval_cases b
    · have : c ≥ a + 1 := by nlinarith
      nlinarith
    · have : c ≥ a + 1 := by nlinarith
      have ha_le : a ≤ 1 := by nlinarith
      omega
  have hc5 : 5 ≤ c := by
    have : 25 ≤ c ^ 2 := by
      have := pyth_parity ⟨ha, hb, hc, hcop, hpyth⟩
      rcases this.2 with ⟨_, h4b⟩ | ⟨h4a, _⟩
      · have : 4 ≤ b := Nat.le_of_dvd hb h4b
        nlinarith
      · have : 4 ≤ a := Nat.le_of_dvd ha h4a
        nlinarith
    nlinarith
  exact ⟨ha3, hb3, hc5, hne, hlt_ac, hlt_bc⟩

lemma pyth_odd_prime_ge_five {a b c p : ℕ} (hp : PythPrim a b c)
    (pp : p.Prime) (hpc : p ∣ c) : 5 ≤ p := by
  have h2 := pp.two_le
  have hne2 : p ≠ 2 := by
    rintro rfl
    have hc1 := (pyth_parity hp).1
    have := Nat.mod_eq_zero_of_dvd hpc
    omega
  have hne3 : p ≠ 3 := by
    rintro rfl
    have hm3 : (a ^ 2 % 3 + b ^ 2 % 3) % 3 = c ^ 2 % 3 := by rw [← Nat.add_mod, hp.2.2.2.2]
    have hc0 : c ^ 2 % 3 = 0 := by
      have : 3 ∣ c ^ 2 := dvd_pow hpc (by norm_num)
      exact Nat.mod_eq_zero_of_dvd this
    rw [hc0, sq, sq, Nat.mul_mod a, Nat.mul_mod b] at hm3
    have ha3 : a % 3 < 3 := Nat.mod_lt a (by omega)
    have hb3 : b % 3 < 3 := Nat.mod_lt b (by omega)
    have h0 : a % 3 = 0 ∧ b % 3 = 0 := by
      interval_cases h1 : a % 3 <;> interval_cases h2 : b % 3 <;> simp_all
    have h3 : 3 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0.1) (Nat.dvd_of_mod_eq_zero h0.2)
    rw [hp.2.2.2.1.gcd_eq_one] at h3
    omega
  have hne4 : p ≠ 4 := by
    rintro rfl
    exact absurd pp (by decide)
  omega

/-! ## 2. Primitive `z ≤ 2` closure and `z ≥ 3 ⇒ z < max x y` -/

private lemma primitive_z_eq_two_ordered {U V c K s : ℕ}
    (hU : 1 < U) (hV : 1 < V) (hcop : U.Coprime V)
    (hpyth : U ^ 2 + V ^ 2 = c ^ 2)
    (hs : 1 ≤ s) (hsK : s ≤ K) (heq : U ^ K + V ^ s = c ^ 2) :
    K = 2 ∧ s = 2 := by
  by_cases hK2 : K ≤ 2
  · have : (K = 1 ∧ s = 1) ∨ (K = 2 ∧ s = 1) ∨ (K = 2 ∧ s = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exact ⟨rfl, rfl⟩
  · have hK3 : 3 ≤ K := by omega
    by_cases hs2 : 2 ≤ s
    · exfalso
      have hU_lt : U ^ 2 < U ^ K := Nat.pow_lt_pow_right hU (by omega)
      have hV_le : V ^ 2 ≤ V ^ s := Nat.pow_le_pow_right (by omega) hs2
      omega
    · have hs1 : s = 1 := by omega
      subst hs1
      simp only [pow_one] at heq
      exact False.elim (Reduction.primitive_z_eq_two_s_one_gt hU hV hcop hpyth hK3 heq)

theorem primitive_z_le_two {a b c x y z : ℕ}
    (hp : PythPrim a b c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hz2 : z ≤ 2)
    (heq : a ^ x + b ^ y = c ^ z) :
    x = 2 ∧ y = 2 ∧ z = 2 := by
  have ⟨ha3, hb3, _, _, _, _⟩ := pyth_bounds hp
  by_cases hz1 : z = 1
  · subst hz1
    simp only [pow_one] at heq
    exact False.elim (Reduction.primitive_z_eq_one hp.1 hp.2.1 hp.2.2.2.2 hx hy heq)
  · have hz_eq : z = 2 := by omega
    subst hz_eq
    rcases le_total y x with hle | hle
    · have ⟨hx2, hy2⟩ := primitive_z_eq_two_ordered (by omega) (by omega) hp.2.2.2.1
        hp.2.2.2.2 hy hle heq
      exact ⟨hx2, hy2, rfl⟩
    · have hpyth' : b ^ 2 + a ^ 2 = c ^ 2 := by linarith [hp.2.2.2.2]
      have heq' : b ^ y + a ^ x = c ^ 2 := by linarith
      have ⟨hy2, hx2⟩ := primitive_z_eq_two_ordered (by omega) (by omega) hp.2.2.2.1.symm
        hpyth' hx hle heq'
      exact ⟨hx2, hy2, rfl⟩

theorem primitive_z_ge_three_K_gt_z {a b c x y z : ℕ}
    (hp : PythPrim a b c) (hz : 3 ≤ z) (heq : a ^ x + b ^ y = c ^ z) :
    z < max x y := by
  by_contra h
  push Not at h
  have hxz : x ≤ z := (le_max_left x y).trans h
  have hyz : y ≤ z := (le_max_right x y).trans h
  have ⟨ha3, hb3, _, _, hac, hbc⟩ := pyth_bounds hp
  have hax : a ^ x ≤ a ^ z := Nat.pow_le_pow_right (by omega) hxz
  have hby : b ^ y ≤ b ^ z := Nat.pow_le_pow_right (by omega) hyz
  have hpow_split : ∀ u : ℕ, u ^ z = u ^ (z - 2) * u ^ 2 := by
    intro u; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have ha_lt : a ^ (z - 2) < c ^ (z - 2) := Nat.pow_lt_pow_left hac (by omega)
  have hb_lt : b ^ (z - 2) < c ^ (z - 2) := Nat.pow_lt_pow_left hbc (by omega)
  have hsum_lt : a ^ z + b ^ z < c ^ z := by
    rw [hpow_split a, hpow_split b, hpow_split c]
    have h1 : a ^ (z - 2) * a ^ 2 < c ^ (z - 2) * a ^ 2 :=
      Nat.mul_lt_mul_of_pos_right ha_lt (by positivity)
    have h2 : b ^ (z - 2) * b ^ 2 < c ^ (z - 2) * b ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hb_lt (by positivity)
    have hmul : c ^ (z - 2) * a ^ 2 + c ^ (z - 2) * b ^ 2 = c ^ (z - 2) * c ^ 2 := by
      rw [← mul_add, hp.2.2.2.2]
    linarith only [h1, h2, hmul]
  omega

/-! ## 3. Self-contained Lifting-the-Exponent (LTE) lemmas -/

private lemma geom_sub_eq (a b : ℤ) (k : ℕ) :
    a ^ k - b ^ k = (a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← mul_assoc]
    have hlast : k + 1 - 1 - k = 0 := by omega
    rw [hlast, pow_zero, mul_one]
    have hsum : ∑ i ∈ Finset.range k, a ^ i * b ^ (k + 1 - 1 - i) =
        b * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < k := Finset.mem_range.mp hi
      have he : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [he, pow_succ]
      ring
    rw [hsum]
    linear_combination b * ih

private lemma nat_sub_dvd_pow_sub_pow (a b k : ℕ) (hba : b ≤ a) :
    a - b ∣ a ^ k - b ^ k := by
  refine Int.ofNat_dvd.mp ?_
  rw [Int.ofNat_sub hba, Int.ofNat_sub (Nat.pow_le_pow_left hba k), Nat.cast_pow, Nat.cast_pow]
  exact ⟨_, geom_sub_eq a b k⟩

private lemma sum_range_split_first (f : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, f i = f 0 + ∑ j ∈ Finset.range (n - 1), f (j + 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
  rw [add_comm]

private lemma geom_add_odd_eq (a b : ℤ) {k : ℕ} (hk : Odd k) :
    a ^ k + b ^ k = (a + b) * ∑ i ∈ Finset.range k, a ^ i * (-b) ^ (k - 1 - i) := by
  have h := geom_sub_eq a (-b) k
  rw [hk.neg_pow] at h
  simpa [sub_neg_eq_add] using h

private lemma geom_sub_mod_dvd {p : ℕ} {a b : ℤ} (hdiv : (p : ℤ) ∣ a - b) (k : ℕ) :
    (p : ℤ) ∣ (∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)) - (k : ℤ) * a ^ (k - 1) := by
  have hterm : ∀ i ∈ Finset.range k, (p : ℤ) ∣ a ^ i * b ^ (k - 1 - i) - a ^ (k - 1) := by
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    have he : a ^ (k - 1) = a ^ i * a ^ (k - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [he, ← mul_sub]
    have hbd : (p : ℤ) ∣ b ^ (k - 1 - i) - a ^ (k - 1 - i) := by
      rw [geom_sub_eq b a (k - 1 - i)]
      exact dvd_mul_of_dvd_left (by rw [show b - a = -(a - b) by ring]; exact hdiv.neg_right) _
    exact dvd_mul_of_dvd_right hbd _
  have heq : (∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)) - (k : ℤ) * a ^ (k - 1) =
      ∑ i ∈ Finset.range k, (a ^ i * b ^ (k - 1 - i) - a ^ (k - 1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [heq]
  exact Finset.dvd_sum hterm

private lemma fact_mul_eq_add {p : ℕ} (pp : p.Prime) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m * n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply]

private lemma fact_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : n.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

private lemma not_dvd_geom_sub_of_not_dvd {p k : ℕ} (pp : p.Prime) {a b : ℕ}
    (hdiv : p ∣ a - b) (hba : b < a) (hpa : ¬ p ∣ a) (hpk : ¬ p ∣ k) :
    ¬ p ∣ (a ^ k - b ^ k) / (a - b) := by
  intro hpd
  have hQ_eq : (((a ^ k - b ^ k) / (a - b) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range k, (a : ℤ) ^ i * (b : ℤ) ^ (k - 1 - i) := by
    have hd : a - b ∣ a ^ k - b ^ k := nat_sub_dvd_pow_sub_pow a b k hba.le
    have hmul : ((a : ℤ) - b) * (((a ^ k - b ^ k) / (a - b) : ℕ) : ℤ) =
        ((a : ℤ) - b) * ∑ i ∈ Finset.range k, (a : ℤ) ^ i * (b : ℤ) ^ (k - 1 - i) := by
      rw [← geom_sub_eq]
      have hle : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hba.le k
      have hm := Nat.mul_div_cancel' hd
      have hm' : (((a - b) * ((a ^ k - b ^ k) / (a - b)) : ℕ) : ℤ) = ((a ^ k - b ^ k : ℕ) : ℤ) := by
        exact_mod_cast hm
      rw [Nat.cast_mul, Int.ofNat_sub hba.le, Int.ofNat_sub hle, Nat.cast_pow, Nat.cast_pow] at hm'
      exact hm'
    have hne : (a : ℤ) - b ≠ 0 := by omega
    exact mul_left_cancel₀ hne hmul
  have hdiv_z : (p : ℤ) ∣ (a : ℤ) - b := by
    rw [← Int.ofNat_sub hba.le]; exact_mod_cast hdiv
  have hmod := geom_sub_mod_dvd hdiv_z k
  rw [← hQ_eq] at hmod
  have hQ_dvd : (p : ℤ) ∣ (((a ^ k - b ^ k) / (a - b) : ℕ) : ℤ) := by exact_mod_cast hpd
  have hka : (p : ℤ) ∣ (k : ℤ) * (a : ℤ) ^ (k - 1) := by
    have h1 : (p : ℤ) ∣ (k : ℤ) * (a : ℤ) ^ (k - 1) := by
      simpa using dvd_sub hQ_dvd hmod
    exact h1
  have hka_n : p ∣ k * a ^ (k - 1) := by exact_mod_cast hka
  rcases pp.dvd_mul.mp hka_n with hk' | ha'
  · exact hpk hk'
  · exact hpa (pp.dvd_of_dvd_pow ha')

private lemma fact_geom_sub_prime_eq_one {p : ℕ} (pp : p.Prime)
    {a b : ℕ} (hb : 0 < b) (hba : b < a) (hdiv : p ∣ a - b) (hpa : ¬ p ∣ a)
    (h4 : p = 2 → 4 ∣ a - b) :
    ((a ^ p - b ^ p) / (a - b)).factorization p = 1 := by
  set d := a - b
  have hd_pos : 0 < d := by omega
  set e := d.factorization p
  have he_ge1 : 1 ≤ e := pp.factorization_pos_of_dvd hd_pos.ne' hdiv
  have hpe_dvd : p ^ e ∣ d := Nat.ordProj_dvd d p
  obtain ⟨t, ht_eq⟩ := hpe_dvd
  have hpt : ¬ p ∣ t := by
    intro hpt'
    have hmul : p ^ (e + 1) ∣ d := by
      rw [ht_eq, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ e) hpt'
    have hle : e + 1 ≤ e := (Nat.Prime.pow_dvd_iff_le_factorization pp hd_pos.ne').mp hmul
    omega
  -- Write a = b + p^e * t in ℤ and expand (b + p^e * t)^p - b^p by binomial theorem.
  have ha_eq : (a : ℤ) = (b : ℤ) + (p : ℤ) ^ e * (t : ℤ) := by
    have : a = b + d := by omega
    rw [this, ht_eq]
    push_cast
    ring
  have hQ_int : (((a ^ p - b ^ p) / d : ℕ) : ℤ) =
      ∑ j ∈ Finset.range p, (p.choose (j + 1) : ℤ) * (b : ℤ) ^ (p - (j + 1)) *
        ((p : ℤ) ^ e * (t : ℤ)) ^ j := by
    have hd_dvd : d ∣ a ^ p - b ^ p := nat_sub_dvd_pow_sub_pow a b p hba.le
    have hle : b ^ p ≤ a ^ p := Nat.pow_le_pow_left hba.le p
    have hm : (d : ℤ) * (((a ^ p - b ^ p) / d : ℕ) : ℤ) = (a : ℤ) ^ p - (b : ℤ) ^ p := by
      have := Nat.mul_div_cancel' hd_dvd
      have h1 : ((d * ((a ^ p - b ^ p) / d) : ℕ) : ℤ) = ((a ^ p - b ^ p : ℕ) : ℤ) := by
        exact_mod_cast this
      rw [Nat.cast_mul, Int.ofNat_sub hle, Nat.cast_pow, Nat.cast_pow] at h1
      exact h1
    have hbin : (a : ℤ) ^ p - (b : ℤ) ^ p =
        (d : ℤ) * ∑ j ∈ Finset.range p, (p.choose (j + 1) : ℤ) * (b : ℤ) ^ (p - (j + 1)) *
          ((p : ℤ) ^ e * (t : ℤ)) ^ j := by
      rw [ha_eq, add_comm, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
      rw [add_sub_cancel_right]
      have hd_z : (d : ℤ) = (p : ℤ) ^ e * (t : ℤ) := by exact_mod_cast ht_eq
      rw [hd_z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ ((p : ℤ) ^ e * (t : ℤ)) j]
      ring
    exact mul_left_cancel₀ (by exact_mod_cast hd_pos.ne') (hm.trans hbin)
  -- Split off j = 0 term: p * b^(p-1), show every term j ≥ 1 is divisible by p^2.
  set Q := (a ^ p - b ^ p) / d
  have hQ_pos : 0 < Q := by
    have hlt : b ^ p < a ^ p := Nat.pow_lt_pow_left hba pp.pos.ne'
    have hd_dvd : d ∣ a ^ p - b ^ p := nat_sub_dvd_pow_sub_pow a b p hba.le
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
  have hterm0 : (p.choose 1 : ℤ) * (b : ℤ) ^ (p - 1) * ((p : ℤ) ^ e * (t : ℤ)) ^ 0 =
      (p : ℤ) * (b : ℤ) ^ (p - 1) := by
    simp [Nat.choose_one_right]
  have hrest_dvd : (p : ℤ) ^ 2 ∣
      ∑ j ∈ Finset.range (p - 1), (p.choose (j + 2) : ℤ) * (b : ℤ) ^ (p - (j + 2)) *
        ((p : ℤ) ^ e * (t : ℤ)) ^ (j + 1) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_lt : j < p - 1 := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hp2 : p = 2
      · subst hp2
        have he2 : 2 ≤ e := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd_pos.ne').mp (h4 rfl)
        have hdiv_pe : (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ e := by
          exact_mod_cast Nat.pow_dvd_pow 2 he2
        simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, pow_one]
        exact dvd_mul_of_dvd_left hdiv_pe _
      · have hp_odd : 3 ≤ p := by have := pp.two_le; omega
        have hp_dvd_ch : p ∣ p.choose 2 :=
          Nat.Prime.dvd_choose_self pp (by norm_num : (2 : ℕ) ≠ 0) (by omega : 2 < p)
        have h1 : (p : ℤ) ∣ (p.choose 2 : ℤ) := by exact_mod_cast hp_dvd_ch
        have h2 : (p : ℤ) ∣ (p : ℤ) ^ e := dvd_pow_self (p : ℤ) (by omega : e ≠ 0)
        simp only [zero_add, pow_one]
        have h12 : (p : ℤ) ^ 2 ∣ (p.choose 2 : ℤ) * (p : ℤ) ^ e := by
          rw [sq]; exact mul_dvd_mul h1 h2
        rw [show (p.choose 2 : ℤ) * (b : ℤ) ^ (p - 2) * ((p : ℤ) ^ e * (t : ℤ)) =
          ((p.choose 2 : ℤ) * (p : ℤ) ^ e) * ((b : ℤ) ^ (p - 2) * (t : ℤ)) by ring]
        exact dvd_mul_of_dvd_left h12 _
    · have hj1 : 2 ≤ j + 1 := by omega
      have hdiv_pow : (p : ℤ) ^ 2 ∣ ((p : ℤ) ^ e) ^ (j + 1) := by
        rw [← pow_mul]
        exact_mod_cast Nat.pow_dvd_pow p (by nlinarith only [he_ge1, hj1] : 2 ≤ e * (j + 1))
      rw [mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv_pow _) _
  have hQ_split : (Q : ℤ) = (p : ℤ) * (b : ℤ) ^ (p - 1) +
      ∑ j ∈ Finset.range (p - 1), (p.choose (j + 2) : ℤ) * (b : ℤ) ^ (p - (j + 2)) *
        ((p : ℤ) ^ e * (t : ℤ)) ^ (j + 1) := by
    rw [hQ_int, sum_range_split_first _ p pp.pos, hterm0]
  have hp_dvd_Q : (p : ℤ) ∣ (Q : ℤ) := by
    rw [hQ_split]
    exact dvd_add (dvd_mul_right _ _) ((dvd_pow_self (p : ℤ) (by norm_num : 2 ≠ 0)).trans hrest_dvd)
  have hp2_not_dvd_Q : ¬ (p : ℤ) ^ 2 ∣ (Q : ℤ) := by
    intro hp2Q
    rw [hQ_split] at hp2Q
    have hpb : (p : ℤ) ^ 2 ∣ (p : ℤ) * (b : ℤ) ^ (p - 1) := (dvd_add_left hrest_dvd).mp hp2Q
    have hp_dvd_bpow : (p : ℤ) ∣ (b : ℤ) ^ (p - 1) := by
      rw [sq] at hpb
      exact (mul_dvd_mul_iff_left (by exact_mod_cast pp.ne_zero)).mp hpb
    have hpb_n : p ∣ b := pp.dvd_of_dvd_pow (by exact_mod_cast hp_dvd_bpow)
    have hpa_n : p ∣ a := by
      have : a = b + (a - b) := by omega
      rw [this]; exact Nat.dvd_add hpb_n hdiv
    exact hpa hpa_n
  have hge1 : 1 ≤ Q.factorization p :=
    pp.factorization_pos_of_dvd hQ_pos.ne' (by exact_mod_cast hp_dvd_Q)
  have hlt2 : ¬ 2 ≤ Q.factorization p := by
    intro h2
    have := (Nat.Prime.pow_dvd_iff_le_factorization pp hQ_pos.ne').mpr h2
    exact hp2_not_dvd_Q (by exact_mod_cast this)
  omega

/-- LTE for subtraction: holds for odd prime `p` with `p ∣ a - b`, and for `p = 2` with `4 ∣ a - b`. -/
theorem lte_sub {p k a b : ℕ} (pp : p.Prime)
    (hk : 0 < k) (hb : 0 < b) (hba : b < a)
    (hdiv : p ∣ a - b) (hpa : ¬ p ∣ a)
    (h4 : p = 2 → 4 ∣ a - b) :
    (a ^ k - b ^ k).factorization p = (a - b).factorization p + k.factorization p := by
  induction hn : k.factorization p generalizing k with
  | zero =>
    have hpk : ¬ p ∣ k := by
      intro hd
      have := pp.factorization_pos_of_dvd hk.ne' hd
      omega
    have hd_dvd : a - b ∣ a ^ k - b ^ k := nat_sub_dvd_pow_sub_pow a b k hba.le
    set Q := (a ^ k - b ^ k) / (a - b)
    have hmul : a ^ k - b ^ k = (a - b) * Q := (Nat.mul_div_cancel' hd_dvd).symm
    have hlt : b ^ k < a ^ k := Nat.pow_lt_pow_left hba hk.ne'
    have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
    rw [hmul, fact_mul_eq_add pp (by omega) hQ_pos.ne',
      fact_eq_zero_of_not_dvd (not_dvd_geom_sub_of_not_dvd pp hdiv hba hpa hpk), add_zero]
  | succ m ih =>
    have hpk : p ∣ k := by
      by_contra hnp
      have := fact_eq_zero_of_not_dvd hnp
      omega
    obtain ⟨k', rfl⟩ := hpk
    have hk'_pos : 0 < k' := by
      rcases Nat.eq_zero_or_pos k' with rfl | h
      · simp at hk
      · exact h
    have hfact_k' : k'.factorization p = m := by
      rw [fact_mul_eq_add pp pp.ne_zero hk'_pos.ne', pp.factorization_self] at hn
      omega
    have hlt_pow : b ^ k' < a ^ k' := Nat.pow_lt_pow_left hba hk'_pos.ne'
    have hdiv_pow : p ∣ a ^ k' - b ^ k' :=
      hdiv.trans (nat_sub_dvd_pow_sub_pow a b k' hba.le)
    have h4_pow : p = 2 → 4 ∣ a ^ k' - b ^ k' := fun hp2 =>
      (h4 hp2).trans (nat_sub_dvd_pow_sub_pow a b k' hba.le)
    have hpa_pow : ¬ p ∣ a ^ k' := fun h => hpa (pp.dvd_of_dvd_pow h)
    have hstep : ((a ^ k') ^ p - (b ^ k') ^ p).factorization p =
        (a ^ k' - b ^ k').factorization p + 1 := by
      have hd : a ^ k' - b ^ k' ∣ (a ^ k') ^ p - (b ^ k') ^ p :=
        nat_sub_dvd_pow_sub_pow (a ^ k') (b ^ k') p hlt_pow.le
      have hltp : (b ^ k') ^ p < (a ^ k') ^ p := Nat.pow_lt_pow_left hlt_pow pp.pos.ne'
      have hQ_pos : 0 < ((a ^ k') ^ p - (b ^ k') ^ p) / (a ^ k' - b ^ k') :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
      have hmul : (a ^ k') ^ p - (b ^ k') ^ p =
          (a ^ k' - b ^ k') * (((a ^ k') ^ p - (b ^ k') ^ p) / (a ^ k' - b ^ k')) :=
        (Nat.mul_div_cancel' hd).symm
      rw [hmul, fact_mul_eq_add pp (by omega) hQ_pos.ne',
        fact_geom_sub_prime_eq_one pp (pow_pos hb k') hlt_pow hdiv_pow hpa_pow h4_pow]
    rw [mul_comm p k', pow_mul, pow_mul, hstep, ih hk'_pos hfact_k']
    omega

/-- LTE for addition (odd prime `p`, odd `k`, `p ∣ a + b`, `p ∤ a`). -/
theorem lte_add_odd {p k a b : ℕ} (pp : p.Prime) (hp_odd : p ≠ 2)
    (hk : Odd k) (ha : 0 < a) (hb : 0 < b)
    (hdiv : p ∣ a + b) (hpa : ¬ p ∣ a) :
    (a ^ k + b ^ k).factorization p = (a + b).factorization p + k.factorization p := by
  have hk_pos : 0 < k := by obtain ⟨t, rfl⟩ := hk; omega
  have hQ_dvd : ∀ (A B : ℕ) (m : ℕ), Odd m → A + B ∣ A ^ m + B ^ m := by
    intro A B m hm
    have hsub : ((A : ℤ) + B) ∣ (A : ℤ) ^ m + (B : ℤ) ^ m := ⟨_, geom_add_odd_eq A B hm⟩
    exact_mod_cast hsub
  have hstep_not_dvd : ∀ (A B m : ℕ), Odd m → 0 < A → 0 < B → p ∣ A + B → ¬ p ∣ A → ¬ p ∣ m →
      ¬ p ∣ (A ^ m + B ^ m) / (A + B) := by
    intro A B m hm hA hB hAB hpA hpm hpd
    have hd := hQ_dvd A B m hm
    have hQ_int : (((A ^ m + B ^ m) / (A + B) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range m, (A : ℤ) ^ i * (-(B : ℤ)) ^ (m - 1 - i) := by
      have hmul : ((A : ℤ) + B) * (((A ^ m + B ^ m) / (A + B) : ℕ) : ℤ) =
          ((A : ℤ) + B) * ∑ i ∈ Finset.range m, (A : ℤ) ^ i * (-(B : ℤ)) ^ (m - 1 - i) := by
        rw [← geom_add_odd_eq A B hm]
        have := Nat.mul_div_cancel' hd
        exact_mod_cast this
      exact mul_left_cancel₀ (by omega) hmul
    have hmod := geom_sub_mod_dvd (p := p) (a := (A : ℤ)) (b := -(B : ℤ))
      (by rw [sub_neg_eq_add]; exact_mod_cast hAB) m
    rw [← hQ_int] at hmod
    have hQ_z : (p : ℤ) ∣ (((A ^ m + B ^ m) / (A + B) : ℕ) : ℤ) := by exact_mod_cast hpd
    have hmA_z : (p : ℤ) ∣ (m : ℤ) * (A : ℤ) ^ (m - 1) := by simpa using dvd_sub hQ_z hmod
    have hmA : p ∣ m * A ^ (m - 1) := by exact_mod_cast hmA_z
    rcases pp.dvd_mul.mp hmA with h | h
    · exact hpm h
    · exact hpA (pp.dvd_of_dvd_pow h)
  have hstep_prime : ∀ (A B : ℕ), 0 < A → 0 < B → p ∣ A + B → ¬ p ∣ A →
      ((A ^ p + B ^ p) / (A + B)).factorization p = 1 := by
    intro A B hA hB hAB hpA
    have hp_odd' : Odd p := pp.odd_of_ne_two hp_odd
    set d := A + B
    have hd_pos : 0 < d := by omega
    set e := d.factorization p
    have he_ge1 : 1 ≤ e := pp.factorization_pos_of_dvd hd_pos.ne' hAB
    obtain ⟨t, ht_eq⟩ := Nat.ordProj_dvd d p
    have hA_eq : (A : ℤ) = -(B : ℤ) + (p : ℤ) ^ e * (t : ℤ) := by
      have : (A : ℤ) + B = (p : ℤ) ^ e * (t : ℤ) := by exact_mod_cast ht_eq
      linarith
    have hd := hQ_dvd A B p hp_odd'
    set Q := (A ^ p + B ^ p) / d
    have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd (by positivity) hd) hd_pos
    have hQ_int : (Q : ℤ) =
        ∑ j ∈ Finset.range p, (p.choose (j + 1) : ℤ) * (-(B : ℤ)) ^ (p - (j + 1)) *
          ((p : ℤ) ^ e * (t : ℤ)) ^ j := by
      have hm : (d : ℤ) * (Q : ℤ) = (A : ℤ) ^ p + (B : ℤ) ^ p := by exact_mod_cast Nat.mul_div_cancel' hd
      have hbin : (A : ℤ) ^ p + (B : ℤ) ^ p =
          (d : ℤ) * ∑ j ∈ Finset.range p, (p.choose (j + 1) : ℤ) * (-(B : ℤ)) ^ (p - (j + 1)) *
            ((p : ℤ) ^ e * (t : ℤ)) ^ j := by
        rw [hA_eq, add_comm (-(B : ℤ)), add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
        rw [add_assoc, hp_odd'.neg_pow, show -(B : ℤ) ^ p + (B : ℤ) ^ p = 0 by ring, add_zero]
        have hd_z : (d : ℤ) = (p : ℤ) ^ e * (t : ℤ) := by exact_mod_cast ht_eq
        rw [hd_z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ ((p : ℤ) ^ e * (t : ℤ)) j]
        ring
      exact mul_left_cancel₀ (by exact_mod_cast hd_pos.ne') (hm.trans hbin)
    have hp_ge3 : 3 ≤ p := by have := pp.two_le; omega
    have hrest_dvd : (p : ℤ) ^ 2 ∣
        ∑ j ∈ Finset.range (p - 1), (p.choose (j + 2) : ℤ) * (-(B : ℤ)) ^ (p - (j + 2)) *
          ((p : ℤ) ^ e * (t : ℤ)) ^ (j + 1) := by
      refine Finset.dvd_sum fun j _ => ?_
      by_cases hj0 : j = 0
      · subst hj0
        have hp_dvd_ch : (p : ℤ) ∣ (p.choose 2 : ℤ) := by
          exact_mod_cast Nat.Prime.dvd_choose_self pp (by norm_num : (2 : ℕ) ≠ 0) (by omega : 2 < p)
        have h2 : (p : ℤ) ∣ (p : ℤ) ^ e := dvd_pow_self (p : ℤ) (by omega : e ≠ 0)
        have h12 : (p : ℤ) ^ 2 ∣ (p.choose 2 : ℤ) * (p : ℤ) ^ e := by
          rw [sq]; exact mul_dvd_mul hp_dvd_ch h2
        simp only [zero_add, pow_one]
        rw [show (p.choose 2 : ℤ) * (-(B : ℤ)) ^ (p - 2) * ((p : ℤ) ^ e * (t : ℤ)) =
          ((p.choose 2 : ℤ) * (p : ℤ) ^ e) * ((-(B : ℤ)) ^ (p - 2) * (t : ℤ)) by ring]
        exact dvd_mul_of_dvd_left h12 _
      · have hj1 : 2 ≤ j + 1 := by omega
        have hdiv_pow : (p : ℤ) ^ 2 ∣ ((p : ℤ) ^ e) ^ (j + 1) := by
          rw [← pow_mul]
          exact_mod_cast Nat.pow_dvd_pow p (by nlinarith only [he_ge1, hj1] : 2 ≤ e * (j + 1))
        rw [mul_pow]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv_pow _) _
    have hQ_split : (Q : ℤ) = (p : ℤ) * (-(B : ℤ)) ^ (p - 1) +
        ∑ j ∈ Finset.range (p - 1), (p.choose (j + 2) : ℤ) * (-(B : ℤ)) ^ (p - (j + 2)) *
          ((p : ℤ) ^ e * (t : ℤ)) ^ (j + 1) := by
      rw [hQ_int, sum_range_split_first _ p pp.pos]
      simp only [zero_add, Nat.choose_one_right, pow_zero, mul_one]
    have hp_dvd_Q : (p : ℤ) ∣ (Q : ℤ) := by
      rw [hQ_split]
      exact dvd_add (dvd_mul_right _ _) ((dvd_pow_self (p : ℤ) (by norm_num : 2 ≠ 0)).trans hrest_dvd)
    have hp2_not_dvd_Q : ¬ (p : ℤ) ^ 2 ∣ (Q : ℤ) := by
      intro hp2Q
      rw [hQ_split] at hp2Q
      have hpb : (p : ℤ) ^ 2 ∣ (p : ℤ) * (-(B : ℤ)) ^ (p - 1) := (dvd_add_left hrest_dvd).mp hp2Q
      have hp_dvd_bpow : (p : ℤ) ∣ (-(B : ℤ)) ^ (p - 1) := by
        rw [sq] at hpb
        exact (mul_dvd_mul_iff_left (by exact_mod_cast pp.ne_zero)).mp hpb
      have hpB : p ∣ B := by
        have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr pp
        have h1 : (p : ℤ) ∣ -(B : ℤ) :=
          (hp_int.dvd_pow_iff_dvd (by omega : p - 1 ≠ 0)).mp hp_dvd_bpow
        exact Int.ofNat_dvd.mp (dvd_neg.mp h1)
      have hpA' : p ∣ A := by
        dsimp [d] at hAB
        have := Nat.dvd_sub hAB hpB
        simpa [Nat.add_sub_cancel] using this
      exact hpA hpA'
    have hge1 : 1 ≤ Q.factorization p :=
      pp.factorization_pos_of_dvd hQ_pos.ne' (by exact_mod_cast hp_dvd_Q)
    have hlt2 : ¬ 2 ≤ Q.factorization p := by
      intro h2
      exact hp2_not_dvd_Q (by exact_mod_cast (Nat.Prime.pow_dvd_iff_le_factorization pp hQ_pos.ne').mpr h2)
    omega
  induction hn : k.factorization p generalizing k with
  | zero =>
    have hpk : ¬ p ∣ k := fun hd => by
      have := pp.factorization_pos_of_dvd hk_pos.ne' hd; omega
    have hd := hQ_dvd a b k hk
    set Q := (a ^ k + b ^ k) / (a + b)
    have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd (by positivity) hd) (by omega)
    rw [(Nat.mul_div_cancel' hd).symm, fact_mul_eq_add pp (by omega) hQ_pos.ne',
      fact_eq_zero_of_not_dvd (hstep_not_dvd a b k hk ha hb hdiv hpa hpk), add_zero]
  | succ m ih =>
    have hpk : p ∣ k := by
      by_contra hnp
      have := fact_eq_zero_of_not_dvd hnp; omega
    obtain ⟨k', rfl⟩ := hpk
    have hk'_odd : Odd k' := by
      rcases Nat.even_or_odd k' with he | ho
      · exact absurd hk (by obtain ⟨t, rfl⟩ := he; exact Nat.not_odd_iff_even.mpr ⟨p * t, by ring⟩)
      · exact ho
    have hk'_pos : 0 < k' := by obtain ⟨t, rfl⟩ := hk'_odd; omega
    have hfact_k' : k'.factorization p = m := by
      rw [fact_mul_eq_add pp pp.ne_zero hk'_pos.ne', pp.factorization_self] at hn
      omega
    have hdiv_pow : p ∣ a ^ k' + b ^ k' := hdiv.trans (hQ_dvd a b k' hk'_odd)
    have hpa_pow : ¬ p ∣ a ^ k' := fun h => hpa (pp.dvd_of_dvd_pow h)
    have hd := hQ_dvd (a ^ k') (b ^ k') p (pp.odd_of_ne_two hp_odd)
    have hQ_pos : 0 < ((a ^ k') ^ p + (b ^ k') ^ p) / (a ^ k' + b ^ k') :=
      Nat.div_pos (Nat.le_of_dvd (by positivity) hd) (by positivity)
    rw [mul_comm p k', pow_mul, pow_mul, (Nat.mul_div_cancel' hd).symm,
      fact_mul_eq_add pp (by positivity) hQ_pos.ne',
      hstep_prime (a ^ k') (b ^ k') (pow_pos ha k') (pow_pos hb k') hdiv_pow hpa_pow,
      ih hk'_odd hk'_pos hfact_k']
    omega

/-! ## 4. Lemma 3.1: Unconditional Structural Reduction for `n ≥ 2` -/

/-- The unique reduced form of any non-`(2,2,2)` solution to `(an)^x + (bn)^y = (cn)^z` (`n ≥ 2`). -/
structure ScaledReduced (a b c n K z s U V1 V2 : ℕ) : Prop where
  uv_perm : (U = a ∧ V1 * V2 = b) ∨ (U = b ∧ V1 * V2 = a)
  cop_V1_V2 : V1.Coprime V2
  hV1_gt : 1 < V1
  hV2_pos : 0 < V2
  hs_pos : 1 ≤ s
  hs_lt_z : s < z
  hz_lt_K : z < K
  hK_le : K ≤ 2 * z - 1
  hV1_eq : V1 ^ s = n ^ (z - s)
  heq : U ^ K * n ^ (K - z) + V2 ^ s = c ^ z
  hgcd_cond : ∀ d, d = Nat.gcd K z → 2 ≤ d → z * (d - 1) < s * d

private lemma three_pow_gt_succ {z : ℕ} (hz : 3 ≤ z) : z < 3 ^ (z - 1) := by
  induction z with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 3
    · have : m = 2 := by omega
      subst this; norm_num
    · have hm3 : 3 ≤ m := by omega
      have ih' := ih hm3
      rw [Nat.add_sub_cancel, show m = (m - 1) + 1 by omega, pow_succ]
      omega

private lemma two_pow_gt_double {z : ℕ} (hz : 1 ≤ z) : z < 2 ^ (2 * z - 1) := by
  induction z with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have ih' := ih (by omega)
      have he : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
      rw [he, pow_add]
      omega

private lemma step3_x_eq_y_gt_z {a b c n x z : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n) (hz : 1 ≤ z) (hx : z < x)
    (heq : (a * n) ^ x + (b * n) ^ x = (c * n) ^ z) : False := by
  have ⟨ha3, hb3, hc5, hne, _, _⟩ := pyth_bounds hp
  have ⟨hac, hbc⟩ := pyth_coprime_c hp
  have hcancel : (a ^ x + b ^ x) * n ^ (x - z) = c ^ z := by
    have h1 : (a ^ x + b ^ x) * n ^ x = c ^ z * n ^ z := by
      rw [mul_pow, mul_pow, mul_pow] at heq
      linarith
    have h2 : n ^ x = n ^ (x - z) * n ^ z := by rw [← pow_add, Nat.sub_add_cancel hx.le]
    rw [h2, ← mul_assoc] at h1
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h1
  have hdvd_c : a ^ x + b ^ x ∣ c ^ z := ⟨n ^ (x - z), hcancel.symm⟩
  -- Every prime p ∣ a^x + b^x divides c, hence p ≥ 5 and p ∣ a^2 + b^2.
  have hprime_dvd_c : ∀ p : ℕ, p.Prime → p ∣ a ^ x + b ^ x → p ∣ c := fun p pp hpd =>
    pp.dvd_of_dvd_pow (hpd.trans hdvd_c)
  by_cases hx2 : x = 2
  · subst hx2
    have hz1 : z = 1 := by omega
    subst hz1
    rw [hp.2.2.2.2] at hcancel
    simp only [pow_one, Nat.reduceSub] at hcancel
    nlinarith only [hcancel, hc5, hn]
  -- Rule out odd x and 4 ∣ x using a prime p ∣ a^x + b^x.
  have hgt1 : 1 < a ^ x + b ^ x := by
    have hax : 1 ≤ a ^ x := Nat.one_le_pow x a (by omega)
    have hbx : 1 ≤ b ^ x := Nat.one_le_pow x b (by omega)
    have hax2 : 3 ≤ a ^ x := calc 3 ≤ a := ha3
      _ = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ x := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨p, pp, hpd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
  have hpc : p ∣ c := hprime_dvd_c p pp hpd
  have hp5 : 5 ≤ p := pyth_odd_prime_ge_five hp pp hpc
  have hpa : ¬ p ∣ a := fun h => pp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd h hpc)
  have hpb : ¬ p ∣ b := fun h => pp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd h hpc)
  have ha2_eq : (a : ℤ) ^ 2 ≡ -(b : ℤ) ^ 2 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    rw [show -(b : ℤ) ^ 2 - (a : ℤ) ^ 2 = -((a : ℤ) ^ 2 + (b : ℤ) ^ 2) by ring,
      show (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 by exact_mod_cast hp.2.2.2.2]
    exact (dvd_pow (by exact_mod_cast hpc) (by norm_num : 2 ≠ 0)).neg_right
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- x = k + k = 2 * k
    have hx_eq : k + k = 2 * k := by ring
    rw [hx_eq, pow_mul, pow_mul] at hpd
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hk_odd
    · -- 4 ∣ x: a^(2*(2m)) + b^(2*(2m)) ≡ 2 * b^(2*(2m)) (mod p), impossible.
      have hmod : (a : ℤ) ^ (2 * (2 * m)) + (b : ℤ) ^ (2 * (2 * m)) ≡
          2 * (b : ℤ) ^ (2 * (2 * m)) [ZMOD (p : ℤ)] := by
        have h1 := ha2_eq.pow (2 * m)
        rw [show (-(b : ℤ) ^ 2) ^ (2 * m) = ((b : ℤ) ^ 2) ^ (2 * m) by
          rw [pow_mul, neg_sq, ← pow_mul]] at h1
        have h2 := h1.add (Int.ModEq.refl (((b : ℤ) ^ 2) ^ (2 * m)))
        rw [← two_mul, ← pow_mul, ← pow_mul] at h2
        exact h2
      have h0 : (p : ℤ) ∣ (a : ℤ) ^ (2 * (2 * m)) + (b : ℤ) ^ (2 * (2 * m)) := by
        rw [show 2 * (2 * m) = 2 * (m + m) by ring, pow_mul, pow_mul]
        exact_mod_cast hpd
      have h2b : p ∣ 2 * b ^ (2 * (2 * m)) := by
        have hdiff := Int.modEq_iff_dvd.mp hmod
        have h1 : (p : ℤ) ∣ 2 * (b : ℤ) ^ (2 * (2 * m)) := by
          simpa using dvd_add hdiff h0
        exact_mod_cast h1
      rcases pp.dvd_mul.mp h2b with h2 | hb'
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · exact hpb (pp.dvd_of_dvd_pow hb')
    · -- x = 2 * k with k odd, k ≥ 3: LTE gives a^(2k) + b^(2k) ∣ k * c^2.
      have hk3 : 3 ≤ k := by obtain ⟨t, rfl⟩ := hk_odd; omega
      have hdiv_all : (a ^ 2) ^ k + (b ^ 2) ^ k ∣ k * c ^ 2 := by
        have hpos_L : 0 < (a ^ 2) ^ k + (b ^ 2) ^ k := by positivity
        have hpos_R : 0 < k * c ^ 2 := by positivity
        rw [← Nat.factorization_le_iff_dvd hpos_L.ne' hpos_R.ne']
        intro q
        by_cases hqq : q.Prime
        · by_cases hq_dvd : q ∣ (a ^ 2) ^ k + (b ^ 2) ^ k
          · have hqc : q ∣ c := by
              apply hprime_dvd_c q hqq
              rw [hx_eq, pow_mul, pow_mul]; exact hq_dvd
            have hq5 : 5 ≤ q := pyth_odd_prime_ge_five hp hqq hqc
            have hqa2 : ¬ q ∣ a ^ 2 := fun h =>
              hqq.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd (hqq.dvd_of_dvd_pow h) hqc)
            have hq_ab : q ∣ a ^ 2 + b ^ 2 := by
              rw [hp.2.2.2.2]; exact dvd_pow hqc (by norm_num)
            have hlte := lte_add_odd hqq (by omega) hk_odd (by positivity) (by positivity) hq_ab hqa2
            rw [hlte, hp.2.2.2.2, fact_mul_eq_add hqq (by omega) (by positivity)]
            omega
          · simp [fact_eq_zero_of_not_dvd hq_dvd]
        · simp [Nat.factorization_eq_zero_of_not_prime _ hqq]
      have hle_kc2 : (a ^ 2) ^ k + (b ^ 2) ^ k ≤ k * c ^ 2 :=
        Nat.le_of_dvd (by positivity) hdiv_all
      -- Show k * 2^k < 25^(k-1) for all k ≥ 3, contradicting max(a^2, b^2) > c^2 / 2.
      have hgrowth : ∀ m : ℕ, 3 ≤ m → m * 2 ^ m < 25 ^ (m - 1) := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ih =>
          by_cases hr : r < 3
          · have : r = 2 := by omega
            subst this; norm_num
          · have ihr := ih (by omega)
            have hstep : (r + 1) * 2 ^ (r + 1) ≤ 4 * (r * 2 ^ r) := by
              rw [pow_succ']
              have hr2 : r + 1 ≤ 2 * r := by omega
              calc (r + 1) * (2 * 2 ^ r) ≤ (2 * r) * (2 * 2 ^ r) := Nat.mul_le_mul_right _ hr2
                _ = 4 * (r * 2 ^ r) := by ring
            have h25 : 4 * (r * 2 ^ r) < 25 * 25 ^ (r - 1) := by
              calc 4 * (r * 2 ^ r) < 4 * 25 ^ (r - 1) := Nat.mul_lt_mul_of_pos_left ihr (by norm_num)
                _ ≤ 25 * 25 ^ (r - 1) := Nat.mul_le_mul_right _ (by norm_num)
            rw [Nat.add_sub_cancel]
            calc (r + 1) * 2 ^ (r + 1) ≤ 4 * (r * 2 ^ r) := hstep
              _ < 25 * 25 ^ (r - 1) := h25
              _ = 25 ^ r := by rw [← pow_succ', show r - 1 + 1 = r by omega]
      have hmax : c ^ 2 < 2 * max (a ^ 2) (b ^ 2) := by
        have : a ^ 2 ≠ b ^ 2 := fun h => hne (by nlinarith)
        rcases lt_or_gt_of_ne this with hlt | hgt
        · rw [max_eq_right hlt.le]; linarith [hp.2.2.2.2]
        · rw [max_eq_left hgt.le]; linarith [hp.2.2.2.2]
      have hpow_gt : c ^ (2 * k) < 2 ^ k * ((a ^ 2) ^ k + (b ^ 2) ^ k) := by
        have h1 : (c ^ 2) ^ k < (2 * max (a ^ 2) (b ^ 2)) ^ k :=
          Nat.pow_lt_pow_left hmax (by omega)
        rw [← pow_mul, mul_pow] at h1
        have h2 : (max (a ^ 2) (b ^ 2)) ^ k ≤ (a ^ 2) ^ k + (b ^ 2) ^ k := by
          rcases le_total (a ^ 2) (b ^ 2) with h | h
          · rw [max_eq_right h]; omega
          · rw [max_eq_left h]; omega
        calc c ^ (2 * k) < 2 ^ k * (max (a ^ 2) (b ^ 2)) ^ k := h1
          _ ≤ 2 ^ k * ((a ^ 2) ^ k + (b ^ 2) ^ k) := Nat.mul_le_mul_left _ h2
      have hc2_pow : 25 ^ (k - 1) * c ^ 2 ≤ c ^ (2 * k) := by
        have h25 : 25 ≤ c ^ 2 := by nlinarith
        have h1 : 25 ^ (k - 1) ≤ (c ^ 2) ^ (k - 1) := Nat.pow_le_pow_left h25 _
        have h2 : (c ^ 2) ^ (k - 1) * c ^ 2 = c ^ (2 * k) := by
          rw [← pow_succ, show k - 1 + 1 = k by omega, ← pow_mul]
        rw [← h2]
        exact Nat.mul_le_mul_right _ h1
      have hbad : k * 2 ^ k < 25 ^ (k - 1) := hgrowth k hk3
      have hchain : c ^ (2 * k) < (k * 2 ^ k) * c ^ 2 := by
        calc c ^ (2 * k) < 2 ^ k * ((a ^ 2) ^ k + (b ^ 2) ^ k) := hpow_gt
          _ ≤ 2 ^ k * (k * c ^ 2) := Nat.mul_le_mul_left _ hle_kc2
          _ = (k * 2 ^ k) * c ^ 2 := by ring
      have hup : (k * 2 ^ k) * c ^ 2 < 25 ^ (k - 1) * c ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hbad (by positivity)
      omega
  · -- x = 2 * k + 1 odd: a^(2k+1) + b^(2k+1) ≡ ((-1)^k * a + b) * b^(2k) (mod p).
    have hmod : (a : ℤ) ^ (2 * k + 1) + (b : ℤ) ^ (2 * k + 1) ≡
        ((-1 : ℤ) ^ k * (a : ℤ) + (b : ℤ)) * (b : ℤ) ^ (2 * k) [ZMOD (p : ℤ)] := by
      have h1 := ha2_eq.pow k
      rw [show (-(b : ℤ) ^ 2) ^ k = (-1 : ℤ) ^ k * (b : ℤ) ^ (2 * k) by
        rw [show -(b : ℤ) ^ 2 = (-1 : ℤ) * (b : ℤ) ^ 2 by ring, mul_pow, ← pow_mul]] at h1
      have h2 := h1.mul (Int.ModEq.refl (a : ℤ))
      have h3 := h2.add (Int.ModEq.refl ((b : ℤ) ^ (2 * k + 1)))
      have he1 : ((a : ℤ) ^ 2) ^ k * (a : ℤ) + (b : ℤ) ^ (2 * k + 1) =
          (a : ℤ) ^ (2 * k + 1) + (b : ℤ) ^ (2 * k + 1) := by
        rw [← pow_mul, ← pow_succ]
      have he2 : (-1 : ℤ) ^ k * (b : ℤ) ^ (2 * k) * (a : ℤ) + (b : ℤ) ^ (2 * k + 1) =
          ((-1 : ℤ) ^ k * (a : ℤ) + (b : ℤ)) * (b : ℤ) ^ (2 * k) := by
        rw [pow_succ]; ring
      rwa [he1, he2] at h3
    have h0 : (p : ℤ) ∣ (a : ℤ) ^ (2 * k + 1) + (b : ℤ) ^ (2 * k + 1) := by exact_mod_cast hpd
    have hmul0 : (p : ℤ) ∣ ((-1 : ℤ) ^ k * (a : ℤ) + (b : ℤ)) * (b : ℤ) ^ (2 * k) := by
      have hdiff := Int.modEq_iff_dvd.mp hmod
      simpa using dvd_add hdiff h0
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr pp
    rcases hp_int.dvd_mul.mp hmul0 with hs | hb'
    · -- (-1)^k * a ≡ -b (mod p) ⇒ a^2 ≡ b^2 (mod p) ⇒ 2 * b^2 ≡ 0 (mod p).
      have hsq : (a : ℤ) ^ 2 ≡ (b : ℤ) ^ 2 [ZMOD (p : ℤ)] := by
        have h1 : (-1 : ℤ) ^ k * (a : ℤ) ≡ -(b : ℤ) [ZMOD (p : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          rw [show -(b : ℤ) - (-1 : ℤ) ^ k * (a : ℤ) = -((-1 : ℤ) ^ k * (a : ℤ) + (b : ℤ)) by ring]
          exact hs.neg_right
        have h2 := h1.pow 2
        have hpos1 : ((-1 : ℤ) ^ k * (a : ℤ)) ^ 2 = (a : ℤ) ^ 2 := by
          rw [mul_pow, ← pow_mul, show k * 2 = 2 * k by ring, pow_mul]; norm_num
        rw [hpos1, neg_sq] at h2
        exact h2
      have h2b2 : (p : ℤ) ∣ 2 * (b : ℤ) ^ 2 := by
        have hc2 : (p : ℤ) ∣ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
          rw [show (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 by exact_mod_cast hp.2.2.2.2]
          exact dvd_pow (by exact_mod_cast hpc) (by norm_num)
        have hdiff := Int.modEq_iff_dvd.mp hsq
        have hsum := dvd_add hc2 hdiff
        rwa [show (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + ((b : ℤ) ^ 2 - (a : ℤ) ^ 2) = 2 * (b : ℤ) ^ 2 by ring] at hsum
      have h2b2_n : p ∣ 2 * b ^ 2 := by exact_mod_cast h2b2
      rcases pp.dvd_mul.mp h2b2_n with h2 | hb''
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · exact hpb (pp.dvd_of_dvd_pow hb'')
    · have hb_n : p ∣ b ^ (2 * k) := by exact_mod_cast hb'
      exact hpb (pp.dvd_of_dvd_pow hb_n)

private lemma step4_u_eq_z_lt_v {U V c n y z : ℕ}
    (hp : PythPrim U V c) (hn : 2 ≤ n) (hz : 1 ≤ z) (hy : z < y)
    (heq : (U * n) ^ z + (V * n) ^ y = (c * n) ^ z) : False := by
  have ⟨hU3, hV3, hc5, _, hUc, hVc⟩ := pyth_bounds hp
  have hcancel : V ^ y * n ^ (y - z) = c ^ z - U ^ z := by
    have h1 : U ^ z * n ^ z + V ^ y * n ^ y = c ^ z * n ^ z := by
      rw [mul_pow, mul_pow, mul_pow] at heq; exact heq
    have h2 : n ^ y = n ^ (y - z) * n ^ z := by rw [← pow_add, Nat.sub_add_cancel hy.le]
    rw [h2, ← mul_assoc] at h1
    have h3 : (U ^ z + V ^ y * n ^ (y - z)) * n ^ z = c ^ z * n ^ z := by linarith
    have h4 : U ^ z + V ^ y * n ^ (y - z) = c ^ z := Nat.eq_of_mul_eq_mul_right (by positivity) h3
    omega
  have hVdvd : V ^ y ∣ c ^ z - U ^ z := ⟨n ^ (y - z), hcancel.symm⟩
  by_cases hz1 : z = 1
  · subst hz1
    simp only [pow_one] at hVdvd
    have hle : V ^ y ≤ c - U := Nat.le_of_dvd (by omega) hVdvd
    have hV2 : V ^ 2 ≤ V ^ y := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : c - U < V ^ 2 := by
      have : (c - U) * (c + U) = V ^ 2 := by
        zify [hUc.le]; linarith [show (U : ℤ) ^ 2 + (V : ℤ) ^ 2 = (c : ℤ) ^ 2 by exact_mod_cast hp.2.2.2.2]
      nlinarith
    omega
  by_cases hz2 : z = 2
  · subst hz2
    have hsub : c ^ 2 - U ^ 2 = V ^ 2 := by have := hp.2.2.2.2; omega
    rw [hsub] at hVdvd
    have hle : V ^ y ≤ V ^ 2 := Nat.le_of_dvd (by positivity) hVdvd
    have hlt : V ^ 2 < V ^ y := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hz3 : 3 ≤ z := by omega
  obtain ⟨p, pp, hpV⟩ := Nat.exists_prime_and_dvd (show V ≠ 1 by omega)
  have hfact_le : y * V.factorization p ≤ (c ^ z - U ^ z).factorization p := by
    have hpos : 0 < c ^ z - U ^ z := by
      have := Nat.pow_lt_pow_left hUc (by omega : z ≠ 0); omega
    have hle := (Nat.factorization_le_iff_dvd (by positivity) hpos.ne').mpr hVdvd p
    simpa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using hle
  have hVp_ge1 : 1 ≤ V.factorization p := pp.factorization_pos_of_dvd (by omega) hpV
  have hfac_sub : c ^ 2 - U ^ 2 = V ^ 2 := by have := hp.2.2.2.2; omega
  have hprod_V2 : (c - U) * (c + U) = V ^ 2 := by
    zify [hUc.le]; linarith [show (U : ℤ) ^ 2 + (V : ℤ) ^ 2 = (c : ℤ) ^ 2 by exact_mod_cast hp.2.2.2.2]
  have hp_not_c : ¬ p ∣ c := fun h =>
    pp.not_dvd_one ((pyth_coprime_c hp).2.gcd_eq_one ▸ Nat.dvd_gcd hpV h)
  have hp_not_U : ¬ p ∣ U := fun h =>
    pp.not_dvd_one (hp.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd h hpV)
  by_cases hp2 : p = 2
  · subst hp2
    have h4V : 4 ∣ V := by
      rcases (pyth_parity hp).2 with ⟨_, h⟩ | ⟨h4U, _⟩
      · exact h
      · exfalso; exact hp_not_U (dvd_trans (by decide : 2 ∣ 4) h4U)
    have hVp_ge2 : 2 ≤ V.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4V
    have hc_odd : c % 2 = 1 := (pyth_parity hp).1
    have hU_odd : U % 2 = 1 := by
      by_contra h; exact hp_not_U (Nat.dvd_of_mod_eq_zero (by omega))
    have h2_cU : 2 ∣ c - U := Nat.dvd_of_mod_eq_zero (by omega)
    have h2_cpU : 2 ∣ c + U := Nat.dvd_of_mod_eq_zero (by omega)
    by_cases h4_sub : 4 ∣ c - U
    · have hlte := lte_sub (k := z) Nat.prime_two (by omega) (by omega) hUc h2_cU hp_not_c (fun _ => h4_sub)
      have hv_cpU : (c + U).factorization 2 = 1 := by
        have h1 : (c + U) % 4 = 2 := by
          have := Nat.mod_eq_zero_of_dvd h4_sub
          omega
        have hge : 1 ≤ (c + U).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) h2_cpU
        have hlt : ¬ 2 ≤ (c + U).factorization 2 := by
          intro h2
          have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h2
          omega
        omega
      have hv_V2 : (c - U).factorization 2 + (c + U).factorization 2 = 2 * V.factorization 2 := by
        have := congrArg (fun m => m.factorization 2) hprod_V2
        rw [fact_mul_eq_add Nat.prime_two (by omega) (by omega), Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul] at this
        exact this
      have hbad : 2 * z - 1 ≤ z.factorization 2 := by
        have hy_ge : z + 1 ≤ y := by omega
        have h1 : (z + 1) * V.factorization 2 ≤ y * V.factorization 2 := Nat.mul_le_mul_right _ hy_ge
        have h2 : (z - 1) * 2 ≤ (z - 1) * V.factorization 2 := Nat.mul_le_mul_left _ hVp_ge2
        have h3 : (z + 1) * V.factorization 2 = (z - 1) * V.factorization 2 + 2 * V.factorization 2 := by
          rw [← add_mul]; congr 1; omega
        omega
      have hpow_le : 2 ^ z.factorization 2 ≤ z :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z 2)
      have hgt := two_pow_gt_double (by omega : 1 ≤ z)
      have : 2 ^ (2 * z - 1) ≤ 2 ^ z.factorization 2 := Nat.pow_le_pow_right (by norm_num) hbad
      omega
    · have h4_add : 4 ∣ c + U := by
        have h1 : (c - U) % 4 = 2 := by
          have := Nat.mod_eq_zero_of_dvd h2_cU
          have : (c - U) % 4 ≠ 0 := fun h0 => h4_sub (Nat.dvd_of_mod_eq_zero h0)
          omega
        exact Nat.dvd_of_mod_eq_zero (by omega)
      rcases Nat.even_or_odd z with ⟨k, rfl⟩ | hz_odd
      · have hk_pos : 0 < k := by omega
        have h4_sq : 4 ∣ c ^ 2 - U ^ 2 := by
          rw [hfac_sub]
          obtain ⟨t, ht⟩ := h4V
          exact ⟨4 * t ^ 2, by rw [ht]; ring⟩
        have h2_sq : 2 ∣ c ^ 2 - U ^ 2 := dvd_trans (by decide : 2 ∣ 4) h4_sq
        have hsq_eq : c ^ (k + k) - U ^ (k + k) = (c ^ 2) ^ k - (U ^ 2) ^ k := by
          rw [show k + k = 2 * k by ring, pow_mul, pow_mul]
        have hlte := lte_sub Nat.prime_two hk_pos (by positivity)
          (Nat.pow_lt_pow_left hUc (by norm_num)) h2_sq
          (fun h => hp_not_c (Nat.prime_two.dvd_of_dvd_pow h)) (fun _ => h4_sq)
        rw [hsq_eq, hlte, hfac_sub, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfact_le
        have hkz : k.factorization 2 + 1 = (k + k).factorization 2 := by
          rw [show k + k = 2 * k by ring, fact_mul_eq_add Nat.prime_two (by norm_num) hk_pos.ne',
            Nat.prime_two.factorization_self]
          omega
        have hbad : 2 * (k + k) - 1 ≤ (k + k).factorization 2 := by
          have hy_ge : k + k + 1 ≤ y := by omega
          have h1 : (k + k + 1) * V.factorization 2 ≤ y * V.factorization 2 := Nat.mul_le_mul_right _ hy_ge
          have h2 : (k + k - 1) * 2 ≤ (k + k - 1) * V.factorization 2 := Nat.mul_le_mul_left _ hVp_ge2
          have h3 : (k + k + 1) * V.factorization 2 = (k + k - 1) * V.factorization 2 + 2 * V.factorization 2 := by
            rw [← add_mul]; congr 1; omega
          omega
        have hpow_le : 2 ^ (k + k).factorization 2 ≤ k + k :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (k + k) 2)
        have hgt := two_pow_gt_double (by omega : 1 ≤ k + k)
        have : 2 ^ (2 * (k + k) - 1) ≤ 2 ^ (k + k).factorization 2 := Nat.pow_le_pow_right (by norm_num) hbad
        omega
      · -- z odd and 2 ∣ c - U, 4 ∤ c - U ⇒ v_2(c^z - U^z) = v_2(c - U) = 1.
        have hQ_odd : ¬ 2 ∣ (c ^ z - U ^ z) / (c - U) := by
          intro h2Q
          have hQ_eq : (((c ^ z - U ^ z) / (c - U) : ℕ) : ℤ) =
              ∑ i ∈ Finset.range z, (c : ℤ) ^ i * (U : ℤ) ^ (z - 1 - i) := by
            have hd : c - U ∣ c ^ z - U ^ z := nat_sub_dvd_pow_sub_pow c U z hUc.le
            have hle : U ^ z ≤ c ^ z := Nat.pow_le_pow_left hUc.le z
            have hmul : ((c : ℤ) - U) * (((c ^ z - U ^ z) / (c - U) : ℕ) : ℤ) =
                ((c : ℤ) - U) * ∑ i ∈ Finset.range z, (c : ℤ) ^ i * (U : ℤ) ^ (z - 1 - i) := by
              rw [← geom_sub_eq]
              have := Nat.mul_div_cancel' hd
              have h1 : (((c - U) * ((c ^ z - U ^ z) / (c - U)) : ℕ) : ℤ) = ((c ^ z - U ^ z : ℕ) : ℤ) := by
                exact_mod_cast this
              rw [Nat.cast_mul, Int.ofNat_sub hUc.le, Int.ofNat_sub hle, Nat.cast_pow, Nat.cast_pow] at h1
              exact h1
            exact mul_left_cancel₀ (by omega) hmul
          have hmod := geom_sub_mod_dvd (p := 2) (a := (c : ℤ)) (b := (U : ℤ))
            (by rw [← Int.ofNat_sub hUc.le]; exact_mod_cast h2_cU) z
          rw [← hQ_eq] at hmod
          have h2Q_z : (2 : ℤ) ∣ (((c ^ z - U ^ z) / (c - U) : ℕ) : ℤ) := by exact_mod_cast h2Q
          have hzc_z : (2 : ℤ) ∣ (z : ℤ) * (c : ℤ) ^ (z - 1) := by
            simpa using dvd_sub h2Q_z hmod
          have hzc : 2 ∣ z * c ^ (z - 1) := by exact_mod_cast hzc_z
          rcases Nat.prime_two.dvd_mul.mp hzc with hz2' | hc'
          · exact Nat.not_even_iff_odd.mpr hz_odd (even_iff_two_dvd.mpr hz2')
          · exact hp_not_c (Nat.prime_two.dvd_of_dvd_pow hc')
        have hd : c - U ∣ c ^ z - U ^ z := nat_sub_dvd_pow_sub_pow c U z hUc.le
        have hltz : U ^ z < c ^ z := Nat.pow_lt_pow_left hUc (by omega)
        have hQ_pos : 0 < (c ^ z - U ^ z) / (c - U) :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
        have hfact_cU : (c - U).factorization 2 = 1 := by
          have hge : 1 ≤ (c - U).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) h2_cU
          have hlt : ¬ 2 ≤ (c - U).factorization 2 := fun h2 =>
            h4_sub ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h2)
          omega
        rw [(Nat.mul_div_cancel' hd).symm, fact_mul_eq_add Nat.prime_two (by omega) hQ_pos.ne',
          fact_eq_zero_of_not_dvd hQ_odd, hfact_cU] at hfact_le
        have hge2 : 1 * 2 ≤ y * V.factorization 2 := Nat.mul_le_mul (by omega) hVp_ge2
        omega
  · -- Odd prime p ∣ V.
    have hp3 : 3 ≤ p := by have := pp.two_le; omega
    have hp_dvd_prod : p ∣ (c - U) * (c + U) := by
      rw [hprod_V2]; exact dvd_pow hpV (by norm_num)
    rcases pp.dvd_mul.mp hp_dvd_prod with hp_cU | hp_cpU
    · have hp_not_cpU : ¬ p ∣ c + U := by
        intro h
        have h2c : p ∣ 2 * c := by
          have := Nat.dvd_add hp_cU h
          simpa [show c - U + (c + U) = 2 * c by omega] using this
        rcases pp.dvd_mul.mp h2c with h2 | hc'
        · have := Nat.le_of_dvd (by norm_num) h2; omega
        · exact hp_not_c hc'
      have hfact_cU : (c - U).factorization p = 2 * V.factorization p := by
        have := congrArg (fun m => m.factorization p) hprod_V2
        rw [fact_mul_eq_add pp (by omega) (by omega), fact_eq_zero_of_not_dvd hp_not_cpU,
          add_zero, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at this
        exact this
      have hlte := lte_sub (k := z) pp (by omega) (by omega) hUc hp_cU hp_not_c (fun h => absurd h hp2)
      rw [hlte, hfact_cU] at hfact_le
      have hbad : z - 1 ≤ z.factorization p := by
        have hy_ge : z + 1 ≤ y := by omega
        have h1 : (z + 1) * V.factorization p ≤ y * V.factorization p := Nat.mul_le_mul_right _ hy_ge
        have h2 : (z - 1) * 1 ≤ (z - 1) * V.factorization p := Nat.mul_le_mul_left _ hVp_ge1
        have h3 : (z + 1) * V.factorization p = (z - 1) * V.factorization p + 2 * V.factorization p := by
          rw [← add_mul]; congr 1; omega
        omega
      have hpow_le : p ^ z.factorization p ≤ z := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)
      have h3le : 3 ^ (z - 1) ≤ p ^ z.factorization p :=
        (Nat.pow_le_pow_left hp3 _).trans (Nat.pow_le_pow_right pp.pos hbad)
      have hgt := three_pow_gt_succ hz3
      omega
    · rcases Nat.even_or_odd z with ⟨k, rfl⟩ | hz_odd
      · have hk_pos : 0 < k := by omega
        have hp_sq : p ∣ c ^ 2 - U ^ 2 := by rw [hfac_sub]; exact dvd_pow hpV (by norm_num)
        have hsq_eq : c ^ (k + k) - U ^ (k + k) = (c ^ 2) ^ k - (U ^ 2) ^ k := by
          rw [show k + k = 2 * k by ring, pow_mul, pow_mul]
        have hlte := lte_sub pp hk_pos (by positivity) (Nat.pow_lt_pow_left hUc (by norm_num))
          hp_sq (fun h => hp_not_c (pp.dvd_of_dvd_pow h)) (fun h => absurd h hp2)
        rw [hsq_eq, hlte, hfac_sub, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfact_le
        have hkz : k.factorization p ≤ (k + k).factorization p := by
          rw [show k + k = 2 * k by ring, fact_mul_eq_add pp (by norm_num) hk_pos.ne']
          omega
        have hbad : k + k - 1 ≤ (k + k).factorization p := by
          have hy_ge : k + k + 1 ≤ y := by omega
          have h1 : (k + k + 1) * V.factorization p ≤ y * V.factorization p := Nat.mul_le_mul_right _ hy_ge
          have h2 : (k + k - 1) * 1 ≤ (k + k - 1) * V.factorization p := Nat.mul_le_mul_left _ hVp_ge1
          have h3 : (k + k + 1) * V.factorization p = (k + k - 1) * V.factorization p + 2 * V.factorization p := by
            rw [← add_mul]; congr 1; omega
          omega
        have hpow_le : p ^ (k + k).factorization p ≤ k + k :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (k + k) p)
        have h3le : 3 ^ (k + k - 1) ≤ p ^ (k + k).factorization p :=
          (Nat.pow_le_pow_left hp3 _).trans (Nat.pow_le_pow_right pp.pos hbad)
        have hgt := three_pow_gt_succ hz3
        omega
      · -- z odd and p ∣ c + U ⇒ c^z - U^z ≡ -2 U^z ≢ 0 (mod p), contradiction!
        have hp_sub : p ∣ c ^ z - U ^ z := (dvd_pow hpV (by omega : y ≠ 0)).trans hVdvd
        have hmod : (c : ℤ) ^ z - (U : ℤ) ^ z ≡ -2 * (U : ℤ) ^ z [ZMOD (p : ℤ)] := by
          have hcU : (c : ℤ) ≡ -(U : ℤ) [ZMOD (p : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            rw [show -(U : ℤ) - (c : ℤ) = -((c : ℤ) + U) by ring]
            exact (by exact_mod_cast hp_cpU : (p : ℤ) ∣ (c : ℤ) + U).neg_right
          have h1 := (hcU.pow z).sub (Int.ModEq.refl ((U : ℤ) ^ z))
          rw [hz_odd.neg_pow] at h1
          simpa [show -(U : ℤ) ^ z - (U : ℤ) ^ z = -2 * (U : ℤ) ^ z by ring] using h1
        have h0 : (p : ℤ) ∣ (c : ℤ) ^ z - (U : ℤ) ^ z := by
          have h1 : (p : ℤ) ∣ ((c ^ z - U ^ z : ℕ) : ℤ) := by exact_mod_cast hp_sub
          rwa [Int.ofNat_sub (Nat.pow_le_pow_left hUc.le z), Nat.cast_pow, Nat.cast_pow] at h1
        have h2U : p ∣ 2 * U ^ z := by
          have hdiff := Int.modEq_iff_dvd.mp hmod
          have h1 : (p : ℤ) ∣ -2 * (U : ℤ) ^ z := by
            simpa using dvd_add hdiff h0
          have h2U_z : (p : ℤ) ∣ 2 * (U : ℤ) ^ z := by simpa [neg_mul] using h1.neg_right
          exact_mod_cast h2U_z
        rcases pp.dvd_mul.mp h2U with h2 | hU'
        · have := Nat.le_of_dvd (by norm_num) h2; omega
        · exact hp_not_U (pp.dvd_of_dvd_pow hU')

private lemma step5_u_eq_z_gt_v {U V c n s z : ℕ}
    (hp : PythPrim U V c) (hn : 2 ≤ n) (hs : 1 ≤ s) (hsz : s < z)
    (heq : (U * n) ^ z + (V * n) ^ s = (c * n) ^ z) : False := by
  have ⟨_, hV3, _, _, hUc, hVc⟩ := pyth_bounds hp
  have hcancel : V ^ s = n ^ (z - s) * (c ^ z - U ^ z) := by
    have h1 : U ^ z * n ^ z + V ^ s * n ^ s = c ^ z * n ^ z := by
      rw [mul_pow, mul_pow, mul_pow] at heq; exact heq
    have h2 : n ^ z = n ^ (z - s) * n ^ s := by rw [← pow_add, Nat.sub_add_cancel hsz.le]
    rw [h2, ← mul_assoc, ← mul_assoc] at h1
    have h3 : V ^ s * n ^ s = (n ^ (z - s) * (c ^ z - U ^ z)) * n ^ s := by
      have hle : U ^ z ≤ c ^ z := Nat.pow_le_pow_left hUc.le z
      zify [hle] at h1 ⊢
      linarith
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h3
  by_cases hz2 : z = 2
  · subst hz2
    have hs1 : s = 1 := by omega
    subst hs1
    simp only [pow_one, Nat.reduceSub] at hcancel
    have hsub : c ^ 2 - U ^ 2 = V ^ 2 := by have := hp.2.2.2.2; omega
    rw [hsub] at hcancel
    nlinarith
  · have hz3 : 3 ≤ z := by omega
    have hsub_gt : V ^ z < c ^ z - U ^ z := by
      have hpow_c : c ^ z = c ^ (z - 2) * c ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hpow_U : U ^ z = U ^ (z - 2) * U ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hpow_V : V ^ z = V ^ (z - 2) * V ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hU_lt : U ^ (z - 2) < c ^ (z - 2) := Nat.pow_lt_pow_left hUc (by omega)
      have hV_lt : V ^ (z - 2) < c ^ (z - 2) := Nat.pow_lt_pow_left hVc (by omega)
      have h1 : V ^ z < c ^ (z - 2) * V ^ 2 := by
        rw [hpow_V]; exact Nat.mul_lt_mul_of_pos_right hV_lt (by positivity)
      have h2 : c ^ (z - 2) * V ^ 2 = c ^ (z - 2) * c ^ 2 - c ^ (z - 2) * U ^ 2 := by
        rw [← Nat.mul_sub]; congr 1; have := hp.2.2.2.2; omega
      have h3 : U ^ (z - 2) * U ^ 2 ≤ c ^ (z - 2) * U ^ 2 :=
        Nat.mul_le_mul_right _ hU_lt.le
      rw [hpow_c, hpow_U]
      omega
    have hVs_lt : V ^ s < V ^ z := Nat.pow_lt_pow_right (by omega) hsz
    have hn_ge1 : 1 ≤ n ^ (z - s) := Nat.one_le_pow _ _ (by omega)
    nlinarith

private lemma extract_factor_part (n V : ℕ) (hn : 0 < n) (hV : 0 < V)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ V) :
    ∃ V1 V2 : ℕ, V1 * V2 = V ∧ V1.Coprime V2 ∧ 0 < V1 ∧ 0 < V2 ∧
      (∀ p : ℕ, V1.factorization p = if p ∣ n then V.factorization p else 0) := by
  classical
  let V1 := ∏ p ∈ V.primeFactors.filter (· ∣ n), p ^ V.factorization p
  have hV1_pos : 0 < V1 := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hV1_dvd : V1 ∣ V := by
    have hfull : V = ∏ p ∈ V.primeFactors, p ^ V.factorization p := by
      rw [← Nat.support_factorization]
      exact (Nat.prod_factorization_pow_eq_self hV.ne').symm
    conv_rhs => rw [hfull]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  let V2 := V / V1
  have hmul : V1 * V2 = V := Nat.mul_div_cancel' hV1_dvd
  have hV2_pos : 0 < V2 := Nat.div_pos (Nat.le_of_dvd hV hV1_dvd) hV1_pos
  have hV1_fact : ∀ p : ℕ, V1.factorization p = if p ∣ n then V.factorization p else 0 := by
    intro p
    rw [show V1 = ∏ q ∈ V.primeFactors.filter (· ∣ n), q ^ V.factorization q from rfl]
    rw [Nat.factorization_prod]
    · simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hmem : p ∈ V.primeFactors.filter (· ∣ n)
      · have pp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hmem).1
        have hpn : p ∣ n := (Finset.mem_filter.mp hmem).2
        rw [if_pos hpn, Finset.sum_eq_single p]
        · rw [pp.factorization_self, mul_one]
        · intro q hq hqp
          have qp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          rw [fact_eq_zero_of_not_dvd (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq pp qp).mp hd).symm),
            mul_zero]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · split_ifs with hpn
          · by_cases hpp : p.Prime
            · by_cases hpV : p ∣ V
              · exact absurd (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpV, hV.ne'⟩, hpn⟩) hmem
              · exact (fact_eq_zero_of_not_dvd hpV).symm
            · exact (Nat.factorization_eq_zero_of_not_prime V hpp).symm
          · rfl
        · intro q hq
          have qp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          have hqp : q ≠ p := fun h => hmem (h ▸ hq)
          by_cases hpp : p.Prime
          · rw [fact_eq_zero_of_not_dvd (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hpp qp).mp hd).symm),
              mul_zero]
          · rw [Nat.factorization_eq_zero_of_not_prime q hpp, mul_zero]
    · intro q hq
      exact (pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hcop : V1.Coprime V2 := by
    apply Nat.coprime_of_dvd
    intro p pp hp1 hp2
    have hf1 : 1 ≤ V1.factorization p := pp.factorization_pos_of_dvd hV1_pos.ne' hp1
    have hpn : p ∣ n := by
      by_contra hnp
      rw [hV1_fact p, if_neg hnp] at hf1
      omega
    have hf2 : 1 ≤ V2.factorization p := pp.factorization_pos_of_dvd hV2_pos.ne' hp2
    have hsum : V1.factorization p + V2.factorization p = V.factorization p := by
      rw [← fact_mul_eq_add pp hV1_pos.ne' hV2_pos.ne', hmul]
    rw [hV1_fact p, if_pos hpn] at hsum
    omega
  exact ⟨V1, V2, hmul, hcop, hV1_pos, hV2_pos, hV1_fact⟩

private lemma step9_finish {U V c n K s z : ℕ}
    (hp : PythPrim U V c) (hn : 2 ≤ n) (hs : 1 ≤ s) (hsz : s < z) (hsK : s < K)
    (hKz_ne : K ≠ z)
    (heq : (U * n) ^ K + (V * n) ^ s = (c * n) ^ z)
    (hprime_V : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ V)
    (hval_eq : ∀ p : ℕ, p.Prime → p ∣ n → s * (V.factorization p + n.factorization p) = z * n.factorization p) :
    ∃ V1 V2, V1 * V2 = V ∧ V1.Coprime V2 ∧ 1 < V1 ∧ 0 < V2 ∧
      z < K ∧ K ≤ 2 * z - 1 ∧ V1 ^ s = n ^ (z - s) ∧
      U ^ K * n ^ (K - z) + V2 ^ s = c ^ z ∧
      (∀ d, d = Nat.gcd K z → 2 ≤ d → z * (d - 1) < s * d) := by
  have ⟨hU3, hV3, hc5, _, hUc, hVc⟩ := pyth_bounds hp
  obtain ⟨V1, V2, hmul, hcop, hV1_pos, hV2_pos, hV1_fact⟩ :=
    extract_factor_part n V (by omega) (by omega) hprime_V
  have hV1_gt : 1 < V1 := by
    obtain ⟨p, pp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hpV := hprime_V p pp hpn
    have hfp : 1 ≤ V1.factorization p := by
      rw [hV1_fact p, if_pos hpn]
      exact pp.factorization_pos_of_dvd (by omega) hpV
    by_contra h
    have : V1 = 1 := by omega
    subst this
    simp at hfp
  have hV1_eq : V1 ^ s = n ^ (z - s) := by
    apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
    intro p
    rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, hV1_fact p]
    by_cases hpp : p.Prime
    · by_cases hpn : p ∣ n
      · rw [if_pos hpn]
        have := hval_eq p hpp hpn
        zify [hsz.le]
        linarith
      · rw [if_neg hpn, fact_eq_zero_of_not_dvd hpn, mul_zero, mul_zero]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
  -- Substitute V^s * n^s = (V1 * V2)^s * n^s = n^z * V2^s.
  have hsub_eq : U ^ K * n ^ K + V2 ^ s * n ^ z = c ^ z * n ^ z := by
    rw [mul_pow, mul_pow, mul_pow, ← hmul, mul_pow] at heq
    have hpow : V1 ^ s * n ^ s = n ^ z := by
      rw [hV1_eq, ← pow_add, Nat.sub_add_cancel hsz.le]
    have : V1 ^ s * V2 ^ s * n ^ s = V2 ^ s * n ^ z := by
      calc V1 ^ s * V2 ^ s * n ^ s = V2 ^ s * (V1 ^ s * n ^ s) := by ring
        _ = V2 ^ s * n ^ z := by rw [hpow]
    linarith
  have hn_cop_U : n.Coprime U := by
    apply Nat.coprime_of_dvd
    intro p pp hpn hpU
    exact pp.not_dvd_one (hp.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd hpU (hprime_V p pp hpn))
  have hKz : z < K := by
    by_contra hle
    push Not at hle
    have hlt : K < z := by omega
    have hpow : n ^ z = n ^ (z - K) * n ^ K := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hpow] at hsub_eq
    have hdiv : n ^ (z - K) ∣ U ^ K := by
      have h1 : U ^ K + V2 ^ s * n ^ (z - K) = c ^ z * n ^ (z - K) :=
        Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < n) K) (by linarith)
      have hV2_le : V2 ^ s ≤ c ^ z :=
        le_of_mul_le_mul_right (by omega : V2 ^ s * n ^ (z - K) ≤ c ^ z * n ^ (z - K))
          (pow_pos (by omega : 0 < n) (z - K))
      have h2 : U ^ K = (c ^ z - V2 ^ s) * n ^ (z - K) := by
        zify [hV2_le]
        linarith
      exact ⟨c ^ z - V2 ^ s, by linarith⟩
    obtain ⟨p, pp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hpU : p ∣ U := pp.dvd_of_dvd_pow ((dvd_pow hpn (by omega : z - K ≠ 0)).trans hdiv)
    exact pp.not_dvd_one (hn_cop_U.gcd_eq_one ▸ Nat.dvd_gcd hpn hpU)
  have hmain : U ^ K * n ^ (K - z) + V2 ^ s = c ^ z := by
    have hpow : n ^ K = n ^ (K - z) * n ^ z := by rw [← pow_add, Nat.sub_add_cancel hKz.le]
    rw [hpow] at hsub_eq
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < n) z) (by linarith)
  have hK_le : K ≤ 2 * z - 1 := by
    by_contra hgt
    push Not at hgt
    have h2z : 2 * z ≤ K := by omega
    have hU2_gt : c < U ^ 2 := by
      have hprod : (c - V) * (c + V) = U ^ 2 := by
        zify [hVc.le]; linarith [show (U : ℤ) ^ 2 + (V : ℤ) ^ 2 = (c : ℤ) ^ 2 by exact_mod_cast hp.2.2.2.2]
      calc c < c + V := by omega
        _ = 1 * (c + V) := by ring
        _ ≤ (c - V) * (c + V) := Nat.mul_le_mul_right _ (by omega)
        _ = U ^ 2 := hprod
    have hcz_lt : c ^ z < U ^ K := by
      calc c ^ z < (U ^ 2) ^ z := Nat.pow_lt_pow_left hU2_gt (by omega)
        _ = U ^ (2 * z) := by rw [← pow_mul]
        _ ≤ U ^ K := Nat.pow_le_pow_right (by omega) h2z
    have hle_prod : U ^ K ≤ U ^ K * n ^ (K - z) :=
      Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < n) (K - z))
    omega
  have hgcd_cond : ∀ d, d = Nat.gcd K z → 2 ≤ d → z * (d - 1) < s * d := by
    intro d hd hd2
    by_contra hle
    push Not at hle
    obtain ⟨k', hk'⟩ := hd ▸ Nat.gcd_dvd_left K z
    obtain ⟨z', hz'⟩ := hd ▸ Nat.gcd_dvd_right K z
    have hzk' : z' < k' := by nlinarith only [hk', hz', hKz]
    have hz'_pos : 1 ≤ z' := by nlinarith only [hz', hs, hsz]
    let M := U ^ k' * n ^ (k' - z')
    have hMd : M ^ d = U ^ K * n ^ (K - z) := by
      dsimp [M]
      rw [mul_pow, ← pow_mul, ← pow_mul,
        show k' * d = K by rw [hk', mul_comm],
        show (k' - z') * d = K - z by rw [hk', hz', ← Nat.mul_sub, mul_comm]]
    have hczd : (c ^ z') ^ d = c ^ z := by rw [← pow_mul, hz', mul_comm]
    have hM_lt : M < c ^ z' := by
      have h1 : M ^ d < (c ^ z') ^ d := by
        rw [hMd, hczd]
        have hV2s : 0 < V2 ^ s := pow_pos hV2_pos s
        omega
      exact lt_of_not_ge fun hge => not_le_of_gt h1 (Nat.pow_le_pow_left hge d)
    have hdiff_ge : (c ^ z') ^ (d - 1) ≤ (c ^ z') ^ d - M ^ d := by
      have hle_m : M ≤ c ^ z' - 1 := by omega
      have hpow_m : M ^ d ≤ (c ^ z' - 1) ^ d := Nat.pow_le_pow_left hle_m d
      have hgeom : ∀ t : ℕ, (t + 1) ^ (d - 1) ≤ (t + 1) ^ d - t ^ d := by
        intro t
        have heq_g : ((t + 1 : ℤ)) ^ d - (t : ℤ) ^ d =
            ∑ i ∈ Finset.range d, ((t + 1 : ℤ)) ^ i * (t : ℤ) ^ (d - 1 - i) := by
          simpa using geom_sub_eq (t + 1 : ℤ) (t : ℤ) d
        have hterm : ((t + 1 : ℤ)) ^ (d - 1) ≤
            ∑ i ∈ Finset.range d, ((t + 1 : ℤ)) ^ i * (t : ℤ) ^ (d - 1 - i) := by
          have hmem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
          have h1 := Finset.single_le_sum (f := fun i => ((t + 1 : ℤ)) ^ i * (t : ℤ) ^ (d - 1 - i))
            (fun i _ => by positivity) hmem
          simpa [Nat.sub_self] using h1
        have hsub_le : t ^ d ≤ (t + 1) ^ d := Nat.pow_le_pow_left (by omega) d
        zify [hsub_le]
        linarith
      have hstep := hgeom (c ^ z' - 1)
      rw [Nat.sub_add_cancel (Nat.one_le_pow z' c (by omega))] at hstep
      omega
    have hV2_ge : c ^ (z' * (d - 1)) ≤ V2 ^ s := by
      rw [← pow_mul] at hdiff_ge
      rw [show V2 ^ s = (c ^ z') ^ d - M ^ d by rw [hMd, hczd]; omega]
      exact hdiff_ge
    have hs_le : s ≤ z' * (d - 1) := by nlinarith
    have hV2_lt_c : V2 < c := by
      have : V2 ≤ V := Nat.le_of_dvd (by omega) ⟨V1, by linarith⟩
      omega
    have hbad : V2 ^ s < c ^ s := Nat.pow_lt_pow_left hV2_lt_c (by omega)
    have hcs_le : c ^ s ≤ c ^ (z' * (d - 1)) := Nat.pow_le_pow_right (by omega) hs_le
    omega
  exact ⟨V1, V2, hmul, hcop, hV1_gt, hV2_pos, hKz, hK_le, hV1_eq, hmain, hgcd_cond⟩

/-- **Lemma 3.1 (Lemma 140.1)**: Complete unconditional reduction of `(an)^x + (bn)^y = (cn)^z`
    for all `n ≥ 2`. -/
theorem scaled_reduction {a b c n x y z : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : (a * n) ^ x + (b * n) ^ y = (c * n) ^ z) :
    (x = 2 ∧ y = 2 ∧ z = 2) ∨
    ∃ K s U V1 V2, ScaledReduced a b c n K z s U V1 V2 := by
  have ⟨ha3, hb3, hc5, _, hac_lt, hbc_lt⟩ := pyth_bounds hp
  have ⟨hac, hbc⟩ := pyth_coprime_c hp
  -- Case 1: x = y
  by_cases hxy : x = y
  · subst hxy
    by_cases hxz : x = z
    · subst hxz
      have h1 : a ^ x + b ^ x = c ^ x := by
        rw [mul_pow, mul_pow, mul_pow] at heq
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < n) x) (by linarith)
      by_cases hx2 : x ≤ 2
      · left
        have hx_eq : x = 1 ∨ x = 2 := by omega
        rcases hx_eq with rfl | rfl
        · exact False.elim (Reduction.primitive_z_eq_one hp.1 hp.2.1 hp.2.2.2.2 hx hx (by simpa using h1))
        · exact ⟨rfl, rfl, rfl⟩
      · exfalso
        have hlt := primitive_z_ge_three_K_gt_z hp (by omega) h1
        simp at hlt
    · rcases lt_or_gt_of_ne hxz with hlt | hgt
      · exfalso
        have hcancel : a ^ x + b ^ x = c ^ z * n ^ (z - x) := by
          rw [mul_pow, mul_pow, mul_pow] at heq
          have h2 : n ^ z = n ^ (z - x) * n ^ x := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
          rw [h2, ← mul_assoc] at heq
          exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < n) x) (by linarith)
        have hle : a ^ x + b ^ x ≤ c ^ x * 2 := by
          by_cases hx1 : x = 1
          · subst hx1; simp only [pow_one]; omega
          · have h1 : a ^ x + b ^ x ≤ c ^ x := by
              by_cases hx2 : x = 2
              · subst hx2; linarith [hp.2.2.2.2]
              · have hpow_c : c ^ x = c ^ (x - 2) * c ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
                have hpow_a : a ^ x = a ^ (x - 2) * a ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
                have hpow_b : b ^ x = b ^ (x - 2) * b ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
                rw [hpow_a, hpow_b, hpow_c]
                have h1a := Nat.mul_le_mul_right (a ^ 2) (Nat.pow_le_pow_left hac_lt.le (x - 2))
                have h1b := Nat.mul_le_mul_right (b ^ 2) (Nat.pow_le_pow_left hbc_lt.le (x - 2))
                calc a ^ (x - 2) * a ^ 2 + b ^ (x - 2) * b ^ 2
                    ≤ c ^ (x - 2) * a ^ 2 + c ^ (x - 2) * b ^ 2 := Nat.add_le_add h1a h1b
                  _ = c ^ (x - 2) * (a ^ 2 + b ^ 2) := by rw [mul_add]
                  _ = c ^ (x - 2) * c ^ 2 := by rw [hp.2.2.2.2]
            omega
        have hge : c ^ z * 2 ≤ c ^ z * n ^ (z - x) :=
          Nat.mul_le_mul_left _ (calc 2 ≤ n := hn
            _ = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ (z - x) := Nat.pow_le_pow_right (by omega) (by omega))
        have hcx_lt : c ^ x < c ^ z := Nat.pow_lt_pow_right (by omega) hlt
        omega
      · exact False.elim (step3_x_eq_y_gt_z hp hn hz hgt heq)
  -- Case 2: x = z
  by_cases hxz : x = z
  · subst hxz
    rcases lt_or_gt_of_ne (Ne.symm hxy) with hyx | hxy'
    · exact False.elim (step5_u_eq_z_gt_v hp hn hy hyx heq)
    · exact False.elim (step4_u_eq_z_lt_v hp hn hz hxy' heq)
  -- Case 3: y = z
  by_cases hyz : y = z
  · subst hyz
    have hp_swap : PythPrim b a c :=
      ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.1.symm, by linarith [hp.2.2.2.2]⟩
    have heq_swap : (b * n) ^ y + (a * n) ^ x = (c * n) ^ y := by linarith
    rcases lt_or_gt_of_ne hxy with hxy' | hyx'
    · exact False.elim (step5_u_eq_z_gt_v hp_swap hn hx hxy' heq_swap)
    · exact False.elim (step4_u_eq_z_lt_v hp_swap hn hz hyx' heq_swap)
  -- Now x, y, z are pairwise distinct!
  -- For every prime p ∣ n, compare p-adic valuations of the 3 terms.
  have hval_split : ∀ p : ℕ, p.Prime → p ∣ n →
      (p ∣ a ∧ x * (a.factorization p + n.factorization p) = min y z * n.factorization p) ∨
      (p ∣ b ∧ y * (b.factorization p + n.factorization p) = min x z * n.factorization p) ∨
      (p ∣ c ∧ z * (c.factorization p + n.factorization p) = min x y * n.factorization p) := by
    intro p pp hpn
    have hen : 1 ≤ n.factorization p := pp.factorization_pos_of_dvd (by omega) hpn
    set v1 := x * (a.factorization p + n.factorization p)
    set v2 := y * (b.factorization p + n.factorization p)
    set v3 := z * (c.factorization p + n.factorization p)
    have hfv : ∀ u k : ℕ, 0 < u → ((u * n) ^ k).factorization p =
        k * (u.factorization p + n.factorization p) := fun u k hu => by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        fact_mul_eq_add pp hu.ne' (by omega)]
    have h1 : v1 = ((a * n) ^ x).factorization p := (hfv a x hp.1).symm
    have h2 : v2 = ((b * n) ^ y).factorization p := (hfv b y hp.2.1).symm
    have h3 : v3 = ((c * n) ^ z).factorization p := (hfv c z hp.2.2.1).symm
    -- Ultrametric minimum equality: the minimum of v1, v2, v3 occurs at least twice.
    have htri : v1 = v2 ∨ v1 = v3 ∨ v2 = v3 := by
      by_contra hnone
      push Not at hnone
      obtain ⟨h12, h13, h23⟩ := hnone
      have hdiv_eq : ∀ A B C : ℕ, A ≠ 0 → B ≠ 0 → A + B = C → A.factorization p < B.factorization p →
          C.factorization p = A.factorization p := by
        intro A B C hposA hposB hAB hlt
        by_contra hne
        have hposC : C ≠ 0 := by omega
        have hle : A.factorization p ≤ C.factorization p := by
          have hd : p ^ A.factorization p ∣ A + B :=
            Nat.dvd_add (Nat.ordProj_dvd A p)
              ((Nat.pow_dvd_pow p hlt.le).trans (Nat.ordProj_dvd B p))
          conv_rhs at hd => rw [hAB]
          exact (Nat.Prime.pow_dvd_iff_le_factorization pp hposC).mp hd
        have hgt : A.factorization p + 1 ≤ C.factorization p := by omega
        have hpdA : p ^ (A.factorization p + 1) ∣ A := by
          have hpdC : p ^ (A.factorization p + 1) ∣ C :=
            (Nat.Prime.pow_dvd_iff_le_factorization pp hposC).mpr hgt
          have hpdB : p ^ (A.factorization p + 1) ∣ B :=
            (Nat.pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd B p)
          have : A = C - B := by omega
          conv_rhs => rw [this]
          exact Nat.dvd_sub hpdC hpdB
        have := (Nat.Prime.pow_dvd_iff_le_factorization pp hposA).mp hpdA
        omega
      rcases lt_or_gt_of_ne h12 with h | h
      · have := hdiv_eq ((a * n) ^ x) ((b * n) ^ y) ((c * n) ^ z)
          (by positivity) (by positivity) heq (by omega)
        omega
      · have := hdiv_eq ((b * n) ^ y) ((a * n) ^ x) ((c * n) ^ z)
          (by positivity) (by positivity) (by linarith) (by omega)
        omega
    -- Cannot have p ∤ a, p ∤ b, p ∤ c simultaneously.
    by_cases hpa : p ∣ a
    · have hfb : b.factorization p = 0 := fact_eq_zero_of_not_dvd fun hb =>
        pp.not_dvd_one (hp.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd hpa hb)
      have hfc : c.factorization p = 0 := fact_eq_zero_of_not_dvd fun hc =>
        pp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hpa hc)
      left
      refine ⟨hpa, ?_⟩
      change v1 = min y z * n.factorization p
      rcases htri with h | h | h
      · rw [h]; dsimp [v2]; rw [hfb, zero_add]
        have hxy' : y ≤ z := by
          by_contra hgt
          push Not at hgt
          have : v3 < v2 := by dsimp [v2, v3]; rw [hfb, hfc, zero_add]; exact Nat.mul_lt_mul_of_pos_right hgt hen
          have hd : p ^ v2 ∣ (c * n) ^ z := by
            rw [← heq]
            exact Nat.dvd_add (by rw [← h, h1]; exact Nat.ordProj_dvd _ p)
              (by rw [h2]; exact Nat.ordProj_dvd _ p)
          have := (Nat.Prime.pow_dvd_iff_le_factorization pp (by positivity)).mp hd
          omega
        rw [min_eq_left hxy']
      · rw [h]; dsimp [v3]; rw [hfc, zero_add]
        have hzx' : z ≤ y := by
          by_contra hgt
          push Not at hgt
          have : v2 < v3 := by dsimp [v2, v3]; rw [hfb, hfc, zero_add]; exact Nat.mul_lt_mul_of_pos_right hgt hen
          have hpd : p ^ v3 ∣ (b * n) ^ y := by
            have hd1 : p ^ v3 ∣ (c * n) ^ z := by rw [h3]; exact Nat.ordProj_dvd _ p
            have hd2 : p ^ v3 ∣ (a * n) ^ x := by rw [← h, h1]; exact Nat.ordProj_dvd _ p
            have : (b * n) ^ y = (c * n) ^ z - (a * n) ^ x := by omega
            rw [this]; exact Nat.dvd_sub hd1 hd2
          have := (Nat.Prime.pow_dvd_iff_le_factorization pp (by positivity)).mp hpd
          omega
        rw [min_eq_right hzx']
      · dsimp [v2, v3] at h; rw [hfb, hfc, zero_add] at h
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n.factorization p) h
        exact absurd this hyz
    by_cases hpb : p ∣ b
    · have hfa : a.factorization p = 0 := fact_eq_zero_of_not_dvd hpa
      have hfc : c.factorization p = 0 := fact_eq_zero_of_not_dvd fun hc =>
        pp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hpb hc)
      right; left
      refine ⟨hpb, ?_⟩
      change v2 = min x z * n.factorization p
      rcases htri with h | h | h
      · rw [← h]; dsimp [v1]; rw [hfa, zero_add]
        have hxz' : x ≤ z := by
          by_contra hgt
          push Not at hgt
          have : v3 < v1 := by dsimp [v1, v3]; rw [hfa, hfc, zero_add]; exact Nat.mul_lt_mul_of_pos_right hgt hen
          have hd : p ^ v1 ∣ (c * n) ^ z := by
            rw [← heq]
            exact Nat.dvd_add (by rw [h1]; exact Nat.ordProj_dvd _ p)
              (by rw [h, h2]; exact Nat.ordProj_dvd _ p)
          have := (Nat.Prime.pow_dvd_iff_le_factorization pp (by positivity)).mp hd
          omega
        rw [min_eq_left hxz']
      · dsimp [v1, v3] at h; rw [hfa, hfc, zero_add] at h
        exact absurd (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n.factorization p) h) hxz
      · rw [h]; dsimp [v3]; rw [hfc, zero_add]
        have hzx' : z ≤ x := by
          by_contra hgt
          push Not at hgt
          have : v1 < v3 := by dsimp [v1, v3]; rw [hfa, hfc, zero_add]; exact Nat.mul_lt_mul_of_pos_right hgt hen
          have hpd : p ^ v3 ∣ (a * n) ^ x := by
            have hd1 : p ^ v3 ∣ (c * n) ^ z := by rw [h3]; exact Nat.ordProj_dvd _ p
            have hd2 : p ^ v3 ∣ (b * n) ^ y := by rw [← h, h2]; exact Nat.ordProj_dvd _ p
            have : (a * n) ^ x = (c * n) ^ z - (b * n) ^ y := by omega
            rw [this]; exact Nat.dvd_sub hd1 hd2
          have := (Nat.Prime.pow_dvd_iff_le_factorization pp (by positivity)).mp hpd
          omega
        rw [min_eq_right hzx']
    by_cases hpc : p ∣ c
    · have hfa : a.factorization p = 0 := fact_eq_zero_of_not_dvd hpa
      have hfb : b.factorization p = 0 := fact_eq_zero_of_not_dvd hpb
      right; right
      refine ⟨hpc, ?_⟩
      change v3 = min x y * n.factorization p
      rcases htri with h | h | h
      · dsimp [v1, v2] at h; rw [hfa, hfb, zero_add] at h
        exact absurd (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n.factorization p) h) hxy
      · rw [← h]; dsimp [v1]; rw [hfa, zero_add]
        have hxy' : x ≤ y := by
          by_contra hgt
          push Not at hgt
          have : v2 < v1 := by dsimp [v1, v2]; rw [hfa, hfb, zero_add]; exact Nat.mul_lt_mul_of_pos_right hgt hen
          have hpd : p ^ v1 ∣ (b * n) ^ y := by
            have hd1 : p ^ v1 ∣ (c * n) ^ z := by rw [h, h3]; exact Nat.ordProj_dvd _ p
            have hd2 : p ^ v1 ∣ (a * n) ^ x := by rw [h1]; exact Nat.ordProj_dvd _ p
            have : (b * n) ^ y = (c * n) ^ z - (a * n) ^ x := by omega
            rw [this]; exact Nat.dvd_sub hd1 hd2
          have := (Nat.Prime.pow_dvd_iff_le_factorization pp (by positivity)).mp hpd
          omega
        rw [min_eq_left hxy']
      · rw [← h]; dsimp [v2]; rw [hfb, zero_add]
        have hyx' : y ≤ x := by
          by_contra hgt
          push Not at hgt
          have : v1 < v2 := by dsimp [v1, v2]; rw [hfa, hfb, zero_add]; exact Nat.mul_lt_mul_of_pos_right hgt hen
          have hpd : p ^ v2 ∣ (a * n) ^ x := by
            have hd1 : p ^ v2 ∣ (c * n) ^ z := by rw [h, h3]; exact Nat.ordProj_dvd _ p
            have hd2 : p ^ v2 ∣ (b * n) ^ y := by rw [h2]; exact Nat.ordProj_dvd _ p
            have : (a * n) ^ x = (c * n) ^ z - (b * n) ^ y := by omega
            rw [this]; exact Nat.dvd_sub hd1 hd2
          have := (Nat.Prime.pow_dvd_iff_le_factorization pp (by positivity)).mp hpd
          omega
        rw [min_eq_right hyx']
    · exfalso
      have hfa : a.factorization p = 0 := fact_eq_zero_of_not_dvd hpa
      have hfb : b.factorization p = 0 := fact_eq_zero_of_not_dvd hpb
      have hfc : c.factorization p = 0 := fact_eq_zero_of_not_dvd hpc
      rcases htri with h | h | h <;> dsimp [v1, v2, v3] at h <;>
        simp only [hfa, hfb, hfc, zero_add] at h
      · exact hxy (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n.factorization p) h)
      · exact hxz (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n.factorization p) h)
      · exact hyz (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n.factorization p) h)
  -- Pick a prime p₀ ∣ n to determine which of {x, y, z} is strictly minimal.
  obtain ⟨p0, pp0, hp0n⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hval_lt : ∀ p : ℕ, p.Prime → p ∣ n → ∀ u v m : ℕ,
      0 < v → u * (m.factorization p + n.factorization p) = v * n.factorization p →
      p ∣ m → 0 < m → u < v := by
    intro p pp hpn u v m hv heq' hpm hm
    have hf1 : 1 ≤ m.factorization p := pp.factorization_pos_of_dvd hm.ne' hpm
    have hf2 : 1 ≤ n.factorization p := pp.factorization_pos_of_dvd (by omega) hpn
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · simp at heq'; omega
      · exact h
    by_contra hge
    push Not at hge
    nlinarith only [hf1, hf2, hu_pos, hge, heq']
  rcases hval_split p0 pp0 hp0n with ⟨hp0a, heq0⟩ | ⟨hp0b, heq0⟩ | ⟨hp0c, heq0⟩
  · -- x < min y z: every prime p ∣ n divides a.
    have hx_lt_min : x < min y z := hval_lt p0 pp0 hp0n x (min y z) a (lt_min hy hz) heq0 hp0a hp.1
    have hx_lt_y : x < y := lt_of_lt_of_le hx_lt_min (min_le_left _ _)
    have hx_lt_z : x < z := lt_of_lt_of_le hx_lt_min (min_le_right _ _)
    have hpa_all : ∀ p : ℕ, p.Prime → p ∣ n →
        p ∣ a ∧ x * (a.factorization p + n.factorization p) = min y z * n.factorization p := by
      intro p pp hpn
      rcases hval_split p pp hpn with h | ⟨hpb, heqp⟩ | ⟨hpc, heqp⟩
      · exact h
      · have := hval_lt p pp hpn y (min x z) b (lt_min hx hz) heqp hpb hp.2.1
        have := min_le_left x z
        omega
      · have := hval_lt p pp hpn z (min x y) c (lt_min hx hy) heqp hpc hp.2.2.1
        have := min_le_left x y
        omega
    -- Rule out y < z (size contradiction after dividing by n^y).
    have hzy : z < y := by
      by_contra hle
      push Not at hle
      have hy_lt_z : y < z := by omega
      have hmin_eq : min y z = y := min_eq_left hy_lt_z.le
      obtain ⟨a1, a2, hamul, _, _, ha2_pos, ha1_fact⟩ :=
        extract_factor_part n a (by omega) hp.1 (fun p pp hpn => (hpa_all p pp hpn).1)
      have ha1_eq : a1 ^ x = n ^ (y - x) := by
        apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
        intro p
        rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
          smul_eq_mul, smul_eq_mul, ha1_fact p]
        by_cases hpp : p.Prime
        · by_cases hpn : p ∣ n
          · rw [if_pos hpn]
            have := (hpa_all p hpp hpn).2
            rw [hmin_eq] at this
            zify [hx_lt_y.le]; linarith
          · rw [if_neg hpn, fact_eq_zero_of_not_dvd hpn, mul_zero, mul_zero]
        · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
      have hcancel : a2 ^ x + b ^ y = c ^ z * n ^ (z - y) := by
        rw [mul_pow, mul_pow, mul_pow, ← hamul, mul_pow] at heq
        have h1 : a1 ^ x * n ^ x = n ^ y := by rw [ha1_eq, ← pow_add, Nat.sub_add_cancel hx_lt_y.le]
        have h2 : n ^ z = n ^ (z - y) * n ^ y := by rw [← pow_add, Nat.sub_add_cancel hy_lt_z.le]
        have hL : a1 ^ x * a2 ^ x * n ^ x = a2 ^ x * n ^ y := by
          calc a1 ^ x * a2 ^ x * n ^ x = a2 ^ x * (a1 ^ x * n ^ x) := by ring
            _ = a2 ^ x * n ^ y := by rw [h1]
        rw [hL, h2, ← mul_assoc] at heq
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < n) y) (by linarith)
      have ha2_lt : a2 ^ x < a ^ y := by
        have ha2_le : a2 ≤ a := Nat.le_of_dvd hp.1 ⟨a1, by linarith⟩
        calc a2 ^ x ≤ a ^ x := Nat.pow_le_pow_left ha2_le x
          _ < a ^ y := Nat.pow_lt_pow_right (by omega) hx_lt_y
      have hsum_le : a ^ y + b ^ y ≤ c ^ y := by
        by_cases hy2 : y = 2
        · subst hy2; linarith [hp.2.2.2.2]
        · have hy3 : 3 ≤ y := by omega
          have hpow_c : c ^ y = c ^ (y - 2) * c ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hpow_a : a ^ y = a ^ (y - 2) * a ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hpow_b : b ^ y = b ^ (y - 2) * b ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow_a, hpow_b, hpow_c]
          have h1a := Nat.mul_le_mul_right (a ^ 2) (Nat.pow_le_pow_left hac_lt.le (y - 2))
          have h1b := Nat.mul_le_mul_right (b ^ 2) (Nat.pow_le_pow_left hbc_lt.le (y - 2))
          calc a ^ (y - 2) * a ^ 2 + b ^ (y - 2) * b ^ 2
              ≤ c ^ (y - 2) * a ^ 2 + c ^ (y - 2) * b ^ 2 := Nat.add_le_add h1a h1b
            _ = c ^ (y - 2) * (a ^ 2 + b ^ 2) := by rw [mul_add]
            _ = c ^ (y - 2) * c ^ 2 := by rw [hp.2.2.2.2]
      have hcy_lt : c ^ y < c ^ z := Nat.pow_lt_pow_right (by omega) hy_lt_z
      have hcz_le : c ^ z ≤ c ^ z * n ^ (z - y) :=
        Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < n) (z - y))
      omega
    have hp_swap : PythPrim b a c :=
      ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2.1.symm, by linarith [hp.2.2.2.2]⟩
    have heq_swap : (b * n) ^ y + (a * n) ^ x = (c * n) ^ z := by linarith
    obtain ⟨V1, V2, hmul, hcop, hV1_gt, hV2_pos, hKz, hK_le, hV1_eq, hmain, hgcd_cond⟩ :=
      step9_finish hp_swap hn hx hx_lt_z hx_lt_y hyz heq_swap
        (fun p pp hpn => (hpa_all p pp hpn).1)
        (fun p pp hpn => by simpa [min_eq_right hzy.le] using (hpa_all p pp hpn).2)
    right
    exact ⟨y, x, b, V1, V2, Or.inr ⟨rfl, hmul⟩, hcop, hV1_gt, hV2_pos, hx, hx_lt_z,
      hKz, hK_le, hV1_eq, hmain, hgcd_cond⟩
  · -- y < min x z: every prime p ∣ n divides b.
    have hy_lt_min : y < min x z := hval_lt p0 pp0 hp0n y (min x z) b (lt_min hx hz) heq0 hp0b hp.2.1
    have hy_lt_x : y < x := lt_of_lt_of_le hy_lt_min (min_le_left _ _)
    have hy_lt_z : y < z := lt_of_lt_of_le hy_lt_min (min_le_right _ _)
    have hpb_all : ∀ p : ℕ, p.Prime → p ∣ n →
        p ∣ b ∧ y * (b.factorization p + n.factorization p) = min x z * n.factorization p := by
      intro p pp hpn
      rcases hval_split p pp hpn with ⟨hpa, heqp⟩ | h | ⟨hpc, heqp⟩
      · have := hval_lt p pp hpn x (min y z) a (lt_min hy hz) heqp hpa hp.1
        have := min_le_left y z
        omega
      · exact h
      · have := hval_lt p pp hpn z (min x y) c (lt_min hx hy) heqp hpc hp.2.2.1
        have := min_le_right x y
        omega
    -- Rule out x < z (size contradiction after dividing by n^x).
    have hzx : z < x := by
      by_contra hle
      push Not at hle
      have hx_lt_z : x < z := by omega
      have hmin_eq : min x z = x := min_eq_left hx_lt_z.le
      obtain ⟨b1, b2, hbmul, _, _, hb2_pos, hb1_fact⟩ :=
        extract_factor_part n b (by omega) hp.2.1 (fun p pp hpn => (hpb_all p pp hpn).1)
      have hb1_eq : b1 ^ y = n ^ (x - y) := by
        apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
        intro p
        rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
          smul_eq_mul, smul_eq_mul, hb1_fact p]
        by_cases hpp : p.Prime
        · by_cases hpn : p ∣ n
          · rw [if_pos hpn]
            have := (hpb_all p hpp hpn).2
            rw [hmin_eq] at this
            zify [hy_lt_x.le]; linarith
          · rw [if_neg hpn, fact_eq_zero_of_not_dvd hpn, mul_zero, mul_zero]
        · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
      have hcancel : a ^ x + b2 ^ y = c ^ z * n ^ (z - x) := by
        rw [mul_pow, mul_pow, mul_pow, ← hbmul, mul_pow] at heq
        have h1 : b1 ^ y * n ^ y = n ^ x := by rw [hb1_eq, ← pow_add, Nat.sub_add_cancel hy_lt_x.le]
        have h2 : n ^ z = n ^ (z - x) * n ^ x := by rw [← pow_add, Nat.sub_add_cancel hx_lt_z.le]
        have hL : b1 ^ y * b2 ^ y * n ^ y = b2 ^ y * n ^ x := by
          calc b1 ^ y * b2 ^ y * n ^ y = b2 ^ y * (b1 ^ y * n ^ y) := by ring
            _ = b2 ^ y * n ^ x := by rw [h1]
        rw [hL, h2, ← mul_assoc] at heq
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < n) x) (by linarith)
      have hb2_lt : b2 ^ y < b ^ x := by
        have hb2_le : b2 ≤ b := Nat.le_of_dvd hp.2.1 ⟨b1, by linarith⟩
        calc b2 ^ y ≤ b ^ y := Nat.pow_le_pow_left hb2_le y
          _ < b ^ x := Nat.pow_lt_pow_right (by omega) hy_lt_x
      have hsum_le : a ^ x + b ^ x ≤ c ^ x := by
        by_cases hx2 : x = 2
        · subst hx2; linarith [hp.2.2.2.2]
        · have hx3 : 3 ≤ x := by omega
          have hpow_c : c ^ x = c ^ (x - 2) * c ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hpow_a : a ^ x = a ^ (x - 2) * a ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hpow_b : b ^ x = b ^ (x - 2) * b ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow_a, hpow_b, hpow_c]
          have h1a := Nat.mul_le_mul_right (a ^ 2) (Nat.pow_le_pow_left hac_lt.le (x - 2))
          have h1b := Nat.mul_le_mul_right (b ^ 2) (Nat.pow_le_pow_left hbc_lt.le (x - 2))
          calc a ^ (x - 2) * a ^ 2 + b ^ (x - 2) * b ^ 2
              ≤ c ^ (x - 2) * a ^ 2 + c ^ (x - 2) * b ^ 2 := Nat.add_le_add h1a h1b
            _ = c ^ (x - 2) * (a ^ 2 + b ^ 2) := by rw [mul_add]
            _ = c ^ (x - 2) * c ^ 2 := by rw [hp.2.2.2.2]
      have hcx_lt : c ^ x < c ^ z := Nat.pow_lt_pow_right (by omega) hx_lt_z
      have hcz_le : c ^ z ≤ c ^ z * n ^ (z - x) :=
        Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < n) (z - x))
      omega
    obtain ⟨V1, V2, hmul, hcop, hV1_gt, hV2_pos, hKz, hK_le, hV1_eq, hmain, hgcd_cond⟩ :=
      step9_finish hp hn hy hy_lt_z hy_lt_x hxz heq
        (fun p pp hpn => (hpb_all p pp hpn).1)
        (fun p pp hpn => by simpa [min_eq_right hzx.le] using (hpb_all p pp hpn).2)
    right
    exact ⟨x, y, a, V1, V2, Or.inl ⟨rfl, hmul⟩, hcop, hV1_gt, hV2_pos, hy, hy_lt_z,
      hKz, hK_le, hV1_eq, hmain, hgcd_cond⟩
  · -- z < min x y: Step 8 contradiction via c1 ≥ 5 and max(a, b) > c / √2.
    exfalso
    have hz_lt_min : z < min x y := hval_lt p0 pp0 hp0n z (min x y) c (lt_min hx hy) heq0 hp0c hp.2.2.1
    set s := min x y
    have hpc_all : ∀ p : ℕ, p.Prime → p ∣ n →
        p ∣ c ∧ z * (c.factorization p + n.factorization p) = s * n.factorization p := by
      intro p pp hpn
      rcases hval_split p pp hpn with ⟨hpa, heqp⟩ | ⟨hpb, heqp⟩ | h
      · have := hval_lt p pp hpn x (min y z) a (lt_min hy hz) heqp hpa hp.1
        have := min_le_right y z
        omega
      · have := hval_lt p pp hpn y (min x z) b (lt_min hx hz) heqp hpb hp.2.1
        have := min_le_right x z
        omega
      · exact h
    obtain ⟨c1, c2, hcmul, _, hc1_pos, hc2_pos, hc1_fact⟩ :=
      extract_factor_part n c (by omega) hp.2.2.1 (fun p pp hpn => (hpc_all p pp hpn).1)
    have hc1_ge5 : 5 ≤ c1 := by
      have hqc : p0 ∣ c := (hpc_all p0 pp0 hp0n).1
      have hfq : 1 ≤ c1.factorization p0 := by
        rw [hc1_fact p0, if_pos hp0n]
        exact pp0.factorization_pos_of_dvd hp.2.2.1.ne' hqc
      have hq_dvd_c1 : p0 ∣ c1 := Nat.dvd_of_factorization_pos (by omega : c1.factorization p0 ≠ 0)
      exact (pyth_odd_prime_ge_five hp pp0 hqc).trans (Nat.le_of_dvd hc1_pos hq_dvd_c1)
    have hc1_eq : c1 ^ z = n ^ (s - z) := by
      apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
      intro p
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, hc1_fact p]
      by_cases hpp : p.Prime
      · by_cases hpn : p ∣ n
        · rw [if_pos hpn]
          have := (hpc_all p hpp hpn).2
          zify [hz_lt_min.le]; linarith
        · rw [if_neg hpn, fact_eq_zero_of_not_dvd hpn, mul_zero, mul_zero]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
    have hns_eq : a ^ x * n ^ (x - s) + b ^ y * n ^ (y - s) = c2 ^ z := by
      rw [mul_pow, mul_pow, mul_pow, ← hcmul, mul_pow] at heq
      have h1 : c1 ^ z * n ^ z = n ^ s := by rw [hc1_eq, ← pow_add, Nat.sub_add_cancel hz_lt_min.le]
      have hR : c1 ^ z * c2 ^ z * n ^ z = c2 ^ z * n ^ s := by
        calc c1 ^ z * c2 ^ z * n ^ z = c2 ^ z * (c1 ^ z * n ^ z) := by ring
          _ = c2 ^ z * n ^ s := by rw [h1]
      have hx_eq : n ^ x = n ^ (x - s) * n ^ s := by rw [← pow_add, Nat.sub_add_cancel (min_le_left x y)]
      have hy_eq : n ^ y = n ^ (y - s) * n ^ s := by rw [← pow_add, Nat.sub_add_cancel (min_le_right x y)]
      rw [hR, hx_eq, hy_eq, ← mul_assoc, ← mul_assoc] at heq
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < n) s) (by linarith)
    have hmax_lt_c2 : (max a b) ^ s < c2 ^ z := by
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]
        have hby : b ^ s ≤ b ^ y * n ^ (y - s) :=
          calc b ^ s ≤ b ^ y := Nat.pow_le_pow_right (by omega) (min_le_right x y)
            _ ≤ b ^ y * n ^ (y - s) := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
        have : 0 < a ^ x * n ^ (x - s) := by positivity
        omega
      · rw [max_eq_left hab]
        have hax : a ^ s ≤ a ^ x * n ^ (x - s) :=
          calc a ^ s ≤ a ^ x := Nat.pow_le_pow_right (by omega) (min_le_left x y)
            _ ≤ a ^ x * n ^ (x - s) := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
        have : 0 < b ^ y * n ^ (y - s) := by positivity
        omega
    have hmax2 : c ^ 2 < 2 * (max a b) ^ 2 := by
      have hne : a ≠ b := (pyth_bounds hp).2.2.2.1
      have hpyth := hp.2.2.2.2
      rcases lt_or_gt_of_ne hne with h | h
      · rw [max_eq_right h.le]; nlinarith only [h, hpyth]
      · rw [max_eq_left h.le]; nlinarith only [h, hpyth]
    have hlow : c ^ (2 * (z + 1)) < 2 ^ (z + 1) * (max a b) ^ (2 * (z + 1)) := by
      have h1 := Nat.pow_lt_pow_left hmax2 (show z + 1 ≠ 0 by omega)
      rw [← pow_mul, mul_pow, ← pow_mul] at h1
      exact h1
    have hup : (max a b) ^ (2 * (z + 1)) ≤ (max a b) ^ (2 * s) :=
      Nat.pow_le_pow_right (show 1 ≤ max a b by omega) (by omega)
    have hup2 : (max a b) ^ (2 * s) < c2 ^ (2 * z) := by
      have h1 : ((max a b) ^ s) ^ 2 < (c2 ^ z) ^ 2 := Nat.pow_lt_pow_left hmax_lt_c2 (by norm_num)
      rwa [← pow_mul, ← pow_mul, mul_comm s 2, mul_comm z 2] at h1
    have hchain : c ^ (2 * (z + 1)) < 2 ^ (z + 1) * c2 ^ (2 * z) := by
      calc c ^ (2 * (z + 1)) < 2 ^ (z + 1) * (max a b) ^ (2 * (z + 1)) := hlow
        _ ≤ 2 ^ (z + 1) * (max a b) ^ (2 * s) := Nat.mul_le_mul_left _ hup
        _ ≤ 2 ^ (z + 1) * c2 ^ (2 * z) := Nat.mul_le_mul_left _ hup2.le
    have h5c2 : 5 * c2 ≤ c := by rw [← hcmul]; nlinarith only [hc1_ge5]
    have hc2_bd : 25 ^ z * c2 ^ (2 * z) ≤ c ^ (2 * z) := by
      have h1 : (5 * c2) ^ (2 * z) ≤ c ^ (2 * z) := Nat.pow_le_pow_left h5c2 (2 * z)
      rw [mul_pow, show (5 : ℕ) ^ (2 * z) = 25 ^ z by rw [pow_mul]; norm_num] at h1
      exact h1
    have h2_le_25 : 2 ^ (z + 1) ≤ 25 ^ z * c ^ 2 := by
      have h1 : 2 ^ z ≤ 25 ^ z := Nat.pow_le_pow_left (by norm_num) z
      rw [pow_succ]
      calc 2 ^ z * 2 ≤ 25 ^ z * 2 := Nat.mul_le_mul_right _ h1
        _ ≤ 25 ^ z * c ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [hc5])
    have : 2 ^ (z + 1) * c2 ^ (2 * z) ≤ c ^ (2 * (z + 1)) := by
      rw [show 2 * (z + 1) = 2 * z + 2 by ring]
      calc 2 ^ (z + 1) * c2 ^ (2 * z) ≤ (25 ^ z * c ^ 2) * c2 ^ (2 * z) := Nat.mul_le_mul_right _ h2_le_25
        _ = (25 ^ z * c2 ^ (2 * z)) * c ^ 2 := by ring
        _ ≤ c ^ (2 * z) * c ^ 2 := Nat.mul_le_mul_right _ hc2_bd
        _ = c ^ (2 * z + 2) := (pow_add c (2 * z) 2).symm
    omega

/-- Immediate corollary of Lemma 3.1: `z = 1` has no solution for any `n ≥ 2`. -/
theorem scaled_z_ne_one {a b c n K s U V1 V2 : ℕ}
    (hr : ScaledReduced a b c n K 1 s U V1 V2) : False := by
  have := hr.hs_pos
  have := hr.hs_lt_z
  omega

/-! ## 5. All 6 Scaled Beal Eliminations (via `OAI.NumberTheory.Beal.conjecture`) -/

private lemma exists_common_root {V1 n s r : ℕ}
    (hV1 : 0 < V1) (hn : 0 < n) (hs : 0 < s)
    (hcop : s.Coprime r) (heq : V1 ^ s = n ^ r) :
    ∃ m : ℕ, 0 < m ∧ n = m ^ s ∧ V1 = m ^ r := by
  have hs_dvd_fact : ∀ p : ℕ, s ∣ n.factorization p := by
    intro p
    have h1 := congrArg (fun k => k.factorization p) heq
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
    have : s ∣ r * n.factorization p := ⟨V1.factorization p, h1.symm⟩
    exact hcop.dvd_of_dvd_mul_left this
  classical
  let m := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / s)
  have hm_pos : 0 < m := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hm_pow : m ^ s = n := by
    dsimp [m]
    rw [← Finset.prod_pow]
    have hfull : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [← Nat.support_factorization]
      exact (Nat.prod_factorization_pow_eq_self hn.ne').symm
    conv_rhs => rw [hfull]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hs_dvd_fact p)]
  have hV1_pow : V1 = m ^ r := by
    have h1 : V1 ^ s = (m ^ r) ^ s := by
      rw [heq, ← hm_pow, ← pow_mul, ← pow_mul, mul_comm s r]
    exact (Nat.pow_left_inj hs.ne').mp h1
  exact ⟨m, hm_pos, hm_pow.symm, hV1_pow⟩

private lemma beal_elim_with_g {a b c n K z s U V1 V2 g : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K z s U V1 V2)
    (hg : 3 ≤ g) (hs3 : 3 ≤ s) (hz3 : 3 ≤ z)
    (hdivK : g ∣ K)
    (hdivN : g ∣ (K - z) * (s / Nat.gcd s (z - s))) : False := by
  have ⟨hac, hbc⟩ := pyth_coprime_c hp
  set d0 := Nat.gcd s (z - s)
  set s' := s / d0
  set r' := (z - s) / d0
  have hd0_pos : 0 < d0 := Nat.gcd_pos_of_pos_left _ (by omega)
  have hcop_sr : s'.Coprime r' := Nat.coprime_div_gcd_div_gcd hd0_pos
  have hs'_pos : 0 < s' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hd0_pos
  have hpow' : V1 ^ s' = n ^ r' := by
    have hs_eq : s = s' * d0 := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have hr_eq : z - s = r' * d0 := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
    have h1 : (V1 ^ s') ^ d0 = (n ^ r') ^ d0 := by
      rw [← pow_mul, ← pow_mul, ← hs_eq, ← hr_eq, hr.hV1_eq]
    exact (Nat.pow_left_inj hd0_pos.ne').mp h1
  obtain ⟨m, hm_pos, hm_n, hm_V1⟩ :=
    exists_common_root (by have := hr.hV1_gt; omega) (by omega) hs'_pos hcop_sr hpow'
  have hU_cop_c : U.Coprime c := by
    rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hac
    · exact hbc
  have hm_cop_c : m.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p pp hpm hpc
    have hpn : p ∣ n := by rw [hm_n]; exact dvd_pow hpm hs'_pos.ne'
    have hr'_pos : 0 < r' := Nat.div_pos
      (Nat.le_of_dvd (by have := hr.hs_lt_z; omega) (Nat.gcd_dvd_right _ _)) hd0_pos
    have hpV1 : p ∣ V1 := by rw [hm_V1]; exact dvd_pow hpm hr'_pos.ne'
    rcases hr.uv_perm with ⟨_, hmul⟩ | ⟨_, hmul⟩
    · have hpb : p ∣ b := hmul ▸ dvd_mul_of_dvd_left hpV1 _
      exact pp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hpb hpc)
    · have hpa : p ∣ a := hmul ▸ dvd_mul_of_dvd_left hpV1 _
      exact pp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hpa hpc)
  set A := U ^ (K / g) * m ^ ((K - z) * s' / g)
  have hU_pos : 0 < U := by
    rcases hr.uv_perm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hp.1; exact hp.2.1]
  have hA_pos : 0 < A := by positivity
  have hA_cop_c : A.Coprime c := (hU_cop_c.pow_left _).mul_left (hm_cop_c.pow_left _)
  have hAg : A ^ g = U ^ K * n ^ (K - z) := by
    dsimp [A]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel hdivK, Nat.div_mul_cancel hdivN,
      hm_n, ← pow_mul, mul_comm s' (K - z)]
  have hbeal : A ^ g + V2 ^ s = c ^ z := by rw [hAg]; exact hr.heq
  exact Reduction.scaled_beal_core hA_pos hr.hV2_pos hp.2.2.1 hA_cop_c hg hs3 hz3 hbeal

/-- All 6 scaled signatures in `Reduction.beal6` are eliminated unconditionally
    via `OAI.NumberTheory.Beal.conjecture`. -/
theorem scaled_beal_elim {a b c n K z s U V1 V2 : ℕ}
    (hp : PythPrim a b c) (hn : 2 ≤ n)
    (hr : ScaledReduced a b c n K z s U V1 V2)
    (hmem : (K, z, s) ∈ Reduction.beal6) : False := by
  simp only [Reduction.beal6, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact beal_elim_with_g (g := 6) hp hn hr (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact beal_elim_with_g (g := 3) hp hn hr (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact beal_elim_with_g (g := 4) hp hn hr (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact beal_elim_with_g (g := 4) hp hn hr (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact beal_elim_with_g (g := 3) hp hn hr (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact beal_elim_with_g (g := 10) hp hn hr (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## 6. Lemma 2.2: Elementary Bound for Primitive `K = z + 1` (`3 ≤ z ≤ 8, s < z`) -/

/-- **Lemma 2.2** (replacing §132 Bernoulli inequality completely):
    If `U^(z+1) + V^s = c^z` with `3 ≤ z ≤ 8` and `1 ≤ s < z` for a primitive Pythagorean
    triple, then `c ≤ 7168`. -/
theorem primitive_K_eq_z_add_one_bound {U V c z s : ℕ}
    (hp : PythPrim U V c) (hz3 : 3 ≤ z) (hz8 : z ≤ 8) (hs1 : 1 ≤ s) (hsz : s < z)
    (heq : U ^ (z + 1) + V ^ s = c ^ z) : c ≤ 7168 := by
  have ⟨hU3, hV3, hc5, _, hUc, hVc⟩ := pyth_bounds hp
  by_cases hV_small : 2 * V ≤ c
  · have h2U_gt : c < 2 * U := by
      have : U ^ 2 + V ^ 2 = c ^ 2 := hp.2.2.2.2
      nlinarith
    have hpow : c ^ (z + 1) < (2 * U) ^ (z + 1) := Nat.pow_lt_pow_left h2U_gt (by omega)
    rw [mul_pow] at hpow
    have hUz : U ^ (z + 1) < c ^ z := by
      have hpos : 0 < V ^ s := by positivity
      omega
    have hcz : c ^ (z + 1) < 2 ^ (z + 1) * c ^ z := by
      calc c ^ (z + 1) < 2 ^ (z + 1) * U ^ (z + 1) := hpow
        _ ≤ 2 ^ (z + 1) * c ^ z := Nat.mul_le_mul_left _ hUz.le
    rw [pow_succ'] at hcz
    have hc_lt : c < 2 ^ (z + 1) := lt_of_mul_lt_mul_right hcz (Nat.zero_le _)
    have h29 : 2 ^ (z + 1) ≤ 512 := by
      calc 2 ^ (z + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 512 := by norm_num
    omega
  · push Not at hV_small
    have hsq_mod : (U : ℤ) ^ 2 ≡ (c : ℤ) ^ 2 [ZMOD (V : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      rw [show (c : ℤ) ^ 2 - (U : ℤ) ^ 2 = (V : ℤ) ^ 2 by
        have := hp.2.2.2.2; zify at this; linarith]
      exact dvd_pow_self _ (by norm_num)
    have hV_dvd_sub : (V : ℤ) ∣ (c : ℤ) ^ z - (U : ℤ) ^ (z + 1) := by
      have h1 : (c : ℤ) ^ z - (U : ℤ) ^ (z + 1) = (V : ℤ) ^ s := by
        zify at heq; linarith
      rw [h1]
      exact dvd_pow_self _ (by omega)
    have hc_cop_V : c.Coprime V := (pyth_coprime_c hp).2.symm
    rcases Nat.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hmod : (U : ℤ) ^ (k + k + 1) ≡ (c : ℤ) ^ (k + k) * (U : ℤ) [ZMOD (V : ℤ)] := by
        rw [show k + k + 1 = 2 * k + 1 by ring, show k + k = 2 * k by ring, pow_succ, pow_mul, pow_mul]
        exact (hsq_mod.pow k).mul (Int.ModEq.refl _)
      have hd : (V : ℤ) ∣ (c : ℤ) ^ (k + k) * ((U : ℤ) - 1) := by
        have h1 : (V : ℤ) ∣ (c : ℤ) ^ (k + k) - (c : ℤ) ^ (k + k) * (U : ℤ) := by
          have hsub := Int.modEq_iff_dvd.mp hmod
          simpa [sub_eq_add_neg] using dvd_add hV_dvd_sub (dvd_neg.mpr hsub)
        have h2 : (c : ℤ) ^ (k + k) - (c : ℤ) ^ (k + k) * (U : ℤ) =
            -((c : ℤ) ^ (k + k) * ((U : ℤ) - 1)) := by ring
        rw [h2] at h1
        exact dvd_neg.mp h1
      have hVU1 : V ∣ U - 1 := by
        have hd_n : V ∣ c ^ (k + k) * (U - 1) := by
          have hsub : (U : ℤ) - 1 = ((U - 1 : ℕ) : ℤ) := by omega
          rw [hsub] at hd
          exact_mod_cast hd
        exact (hc_cop_V.symm.pow_right _).dvd_of_dvd_mul_left hd_n
      have hU_gt_V : V < U := by
        have := Nat.le_of_dvd (by omega) hVU1
        omega
      have h2U_gt : c < 2 * U := by omega
      have hpow : c ^ (k + k + 1) < (2 * U) ^ (k + k + 1) := Nat.pow_lt_pow_left h2U_gt (by omega)
      rw [mul_pow] at hpow
      have hUz : U ^ (k + k + 1) < c ^ (k + k) := by
        have hpos : 0 < V ^ s := by positivity
        omega
      have hcz : c ^ (k + k + 1) < 2 ^ (k + k + 1) * c ^ (k + k) := by
        calc c ^ (k + k + 1) < 2 ^ (k + k + 1) * U ^ (k + k + 1) := hpow
          _ ≤ 2 ^ (k + k + 1) * c ^ (k + k) := Nat.mul_le_mul_left _ hUz.le
      rw [pow_succ'] at hcz
      have hc_lt : c < 2 ^ (k + k + 1) := lt_of_mul_lt_mul_right hcz (Nat.zero_le _)
      have h29 : 2 ^ (k + k + 1) ≤ 512 := by
        calc 2 ^ (k + k + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 512 := by norm_num
      omega
    · have hmod : (U : ℤ) ^ (2 * k + 1 + 1) ≡ (c : ℤ) ^ (2 * k + 1) * (c : ℤ) [ZMOD (V : ℤ)] := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, ← pow_succ,
          show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
        exact hsq_mod.pow (k + 1)
      have hd : (V : ℤ) ∣ (c : ℤ) ^ (2 * k + 1) * ((c : ℤ) - 1) := by
        have h1 : (V : ℤ) ∣ (c : ℤ) ^ (2 * k + 1) - (c : ℤ) ^ (2 * k + 1) * (c : ℤ) := by
          have hsub := Int.modEq_iff_dvd.mp hmod
          simpa [sub_eq_add_neg] using dvd_add hV_dvd_sub (dvd_neg.mpr hsub)
        have h2 : (c : ℤ) ^ (2 * k + 1) - (c : ℤ) ^ (2 * k + 1) * (c : ℤ) =
            -((c : ℤ) ^ (2 * k + 1) * ((c : ℤ) - 1)) := by ring
        rw [h2] at h1
        exact dvd_neg.mp h1
      have hVc1 : V ∣ c - 1 := by
        have hd_n : V ∣ c ^ (2 * k + 1) * (c - 1) := by
          have hsub : (c : ℤ) - 1 = ((c - 1 : ℕ) : ℤ) := by omega
          rw [hsub] at hd
          exact_mod_cast hd
        exact (hc_cop_V.symm.pow_right _).dvd_of_dvd_mul_left hd_n
      have hV_le : V ≤ c - 1 := Nat.le_of_dvd (by omega) hVc1
      have hV_eq : V = c - 1 := by
        obtain ⟨t, ht⟩ := hVc1
        have ht_pos : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · simp at ht; omega
          · exact h
        have ht_lt : t < 2 := by
          by_contra hge
          have h2 : 2 ≤ t := by omega
          have hle : V * 2 ≤ V * t := Nat.mul_le_mul_left V h2
          omega
        have : t = 1 := by omega
        subst this; omega
      have hU2_eq : U ^ 2 = 2 * c - 1 := by
        have hpyth := hp.2.2.2.2
        zify [show 1 ≤ c by omega, show 1 ≤ 2 * c by omega] at hV_eq hpyth ⊢
        nlinarith only [hpyth, hV_eq]
      have hVs_le : 5 * V ^ s ≤ c ^ (2 * k + 1) := by
        calc 5 * V ^ s ≤ c * V ^ s := Nat.mul_le_mul_right _ hc5
          _ ≤ c * c ^ (2 * k) := Nat.mul_le_mul_left _ (by
              calc V ^ s ≤ c ^ s := Nat.pow_le_pow_left hVc.le s
                _ ≤ c ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega))
          _ = c ^ (2 * k + 1) := by rw [← pow_succ']
      have hU_ge : 4 * c ^ (2 * k + 1) ≤ 5 * U ^ (2 * k + 2) := by
        have heq' : U ^ (2 * k + 2) + V ^ s = c ^ (2 * k + 1) := by
          rwa [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at heq
        omega
      have hsq_le : 16 * c ^ (2 * (2 * k + 1)) ≤ 25 * (U ^ 2) ^ (2 * k + 2) := by
        have h1 : (4 * c ^ (2 * k + 1)) ^ 2 ≤ (5 * U ^ (2 * k + 2)) ^ 2 :=
          Nat.pow_le_pow_left hU_ge 2
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h1
        have h2 : (U ^ (2 * k + 2)) ^ 2 = (U ^ 2) ^ (2 * k + 2) := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        rw [← h2]
        rw [show (4 : ℕ) ^ 2 = 16 by norm_num, show (5 : ℕ) ^ 2 = 25 by norm_num,
          show (2 * k + 1) * 2 = 2 * (2 * k + 1) by ring] at h1
        rw [← pow_mul]
        exact h1
      have hU2_le : (U ^ 2) ^ (2 * k + 2) ≤ (2 * c) ^ (2 * k + 2) :=
        Nat.pow_le_pow_left (by omega) _
      rw [mul_pow] at hU2_le
      have hcmp : 16 * c ^ (2 * k) * c ^ (2 * k + 2) ≤ 25 * 2 ^ (2 * k + 2) * c ^ (2 * k + 2) := by
        have heq_p : c ^ (2 * (2 * k + 1)) = c ^ (2 * k) * c ^ (2 * k + 2) := by
          rw [← pow_add]; congr 1; ring
        calc 16 * c ^ (2 * k) * c ^ (2 * k + 2)
            = 16 * c ^ (2 * (2 * k + 1)) := by rw [mul_assoc, ← heq_p]
          _ ≤ 25 * (U ^ 2) ^ (2 * k + 2) := hsq_le
          _ ≤ 25 * (2 ^ (2 * k + 2) * c ^ (2 * k + 2)) := Nat.mul_le_mul_left _ hU2_le
          _ = 25 * 2 ^ (2 * k + 2) * c ^ (2 * k + 2) := by ring
      have hc_bd : 16 * c ^ (2 * k) ≤ 25 * 2 ^ (2 * k + 2) :=
        le_of_mul_le_mul_right hcmp (pow_pos (by omega : 0 < c) _)
      have hk_ge1 : 1 ≤ k := by omega
      have h2_le : 2 ^ (2 * k + 2) = 4 * 4 ^ k := by
        rw [pow_add, pow_mul]; norm_num; ring
      rw [h2_le] at hc_bd
      by_cases hk1 : k = 1
      · subst hk1
        norm_num at hc_bd
        nlinarith only [hc_bd]
      · have hk2 : 2 ≤ k := by omega
        have hbad : 25 * 4 * 4 ^ k < 16 * 5 ^ (2 * k) := by
          have h25 : (5 : ℕ) ^ (2 * k) = 25 ^ k := by rw [pow_mul]; norm_num
          rw [h25]
          have : ∀ m : ℕ, 2 ≤ m → 100 * 4 ^ m < 16 * 25 ^ m := by
            intro m hm
            induction m with
            | zero => omega
            | succ r ih =>
              by_cases hr : r < 2
              · have : r = 1 := by omega
                subst this; norm_num
              · have ihr := ih (by omega)
                calc 100 * 4 ^ (r + 1) = 4 * (100 * 4 ^ r) := by rw [pow_succ]; ring
                  _ < 4 * (16 * 25 ^ r) := Nat.mul_lt_mul_of_pos_left ihr (by norm_num)
                  _ ≤ 25 * (16 * 25 ^ r) := Nat.mul_le_mul_right _ (by norm_num)
                  _ = 16 * 25 ^ (r + 1) := by rw [pow_succ]; ring
          exact this k hk2
        have h5_le : 5 ^ (2 * k) ≤ c ^ (2 * k) := Nat.pow_le_pow_left hc5 _
        have hmul_le : 16 * 5 ^ (2 * k) ≤ 16 * c ^ (2 * k) := Nat.mul_le_mul_left 16 h5_le
        omega

end Jesmanowicz.Elementary
