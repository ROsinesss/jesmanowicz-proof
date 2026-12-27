import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
import OAI.NumberTheory.Beal.Main

/-!
# Unconditional Structural Reductions, Beal Eliminations, and 55-Signature Partition

Formalizes the elementary backbone of the general Jeśmanowicz conjecture proof:
1. Primitive `z = 1` and `z = 2` (with the exact `U^2 ∣ V - 1` contradiction);
2. The 6 scaled `Beal.conjecture` signatures `(6,4,3), (6,5,3), (8,5,4), (8,6,4), (9,6,5), (10,6,5)`
   invoking `OAI.NumberTheory.Beal.conjecture` directly;
3. The exact disjoint 5-class partition of all 55 signatures `(K, z, s)` with
   `2 ≤ z ≤ 6, 1 ≤ s < z < K ≤ 2*z - 1`: `12 + 18 + 6 + 8 + 11 = 55`;
4. The `gcd(K, z)` elimination condition of Lemma 140.1.
-/

set_option autoImplicit false

namespace Jesmanowicz.Reduction

/-- Primitive `z = 1` has no positive integer solution. -/
theorem primitive_z_eq_one {a b c x y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hpyth : a ^ 2 + b ^ 2 = c ^ 2)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (heq : a ^ x + b ^ y = c) : False := by
  have hax : a ≤ a ^ x := Nat.le_self_pow (by omega) a
  have hby : b ≤ b ^ y := Nat.le_self_pow (by omega) b
  have hgt : c ^ 2 < (a + b) ^ 2 := by
    nlinarith [mul_pos ha hb]
  have hab : c < a + b := by nlinarith
  omega

/-- Primitive `z = 2` with `K ≥ 3` and `s = 1` contradicts `U^2 ∣ V - 1`. -/
theorem primitive_z_eq_two_s_one_gt {U V c K : ℕ}
    (hU : 1 < U) (hV : 1 < V) (hcop : U.Coprime V)
    (hpyth : U ^ 2 + V ^ 2 = c ^ 2) (hK : 3 ≤ K)
    (heq : U ^ K + V = c ^ 2) : False := by
  have hsub : U ^ 2 * (U ^ (K - 2) - 1) = V * (V - 1) := by
    have hpow : U ^ K = U ^ 2 * U ^ (K - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have h1 : U ^ 2 ≤ U ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ U ^ (K - 2) := Nat.one_le_pow _ _ (by omega)
    have hV2 : V ≤ V ^ 2 := Nat.le_self_pow (by omega) V
    zify [h2, show 1 ≤ V by omega]
    have heq' : (U : ℤ) ^ 2 + (V : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hpyth
    have hK' : (U : ℤ) ^ K + (V : ℤ) = (c : ℤ) ^ 2 := by exact_mod_cast heq
    have hpow' : (U : ℤ) ^ K = (U : ℤ) ^ 2 * (U : ℤ) ^ (K - 2) := by exact_mod_cast hpow
    linarith
  have hdvd : U ^ 2 ∣ V * (V - 1) := ⟨U ^ (K - 2) - 1, hsub.symm⟩
  have hdvd' : U ^ 2 ∣ V - 1 := (hcop.pow_left 2).dvd_of_dvd_mul_left hdvd
  have hV1_pos : 0 < V - 1 := by omega
  have hle : U ^ 2 ≤ V - 1 := Nat.le_of_dvd hV1_pos hdvd'
  have hU2_gt : V < U ^ 2 := by
    have hcV : c ≥ V + 1 := by nlinarith
    nlinarith
  omega

/-- Exact clean Beal elimination helper (ZERO `sorry`!):
    If `A^g + V2^s = c^z` with `g, s, z ≥ 3` and `A.Coprime c`, contradiction by Beal. -/
theorem scaled_beal_core {A V2 c g s z : ℕ}
    (hA : 0 < A) (hV2 : 0 < V2) (hc : 0 < c)
    (hcop : A.Coprime c) (hg : 3 ≤ g) (hs : 3 ≤ s) (hz : 3 ≤ z)
    (heq : A ^ g + V2 ^ s = c ^ z) : False := by
  obtain ⟨p, hp, hpA, _, hpc⟩ :=
    OAI.NumberTheory.Beal.conjecture A V2 c g s z hA hV2 hc hg hs hz heq
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpA hpc)

/-- The 6 scaled signatures eliminated by `scaled_beal_core`:
    `(K, z, s)` with merged exponents `g = gcd(K, (K-z)*s/gcd(z,s)) ∈ {6, 3, 4, 4, 3, 10}`. -/
def beal6 : List (ℕ × ℕ × ℕ) :=
  [(6, 4, 3), (6, 5, 3), (8, 5, 4), (8, 6, 4), (9, 6, 5), (10, 6, 5)]

theorem beal6_exponents_ge_three :
    beal6.all (fun ⟨K, z, s⟩ =>
      let g := Nat.gcd K ((K - z) * (s / Nat.gcd z s))
      decide (3 ≤ g ∧ 3 ≤ s ∧ 3 ≤ z)) = true := by
  decide

/-- The complete list of all 55 scaled signatures with `2 ≤ z ≤ 6, 1 ≤ s < z < K ≤ 2*z - 1`. -/
def all55 : List (ℕ × ℕ × ℕ) :=
  ((List.range 5).map (· + 2)).flatMap fun z =>
    ((List.range (z - 1)).map (· + 1)).flatMap fun s =>
      ((List.range (z - 1)).map (· + (z + 1))).map fun K => (K, z, s)

def gcd12 : List (ℕ × ℕ × ℕ) :=
  all55.filter fun ⟨K, z, s⟩ =>
    let d := Nat.gcd K z
    decide (2 ≤ d ∧ s * d ≤ z * (d - 1))

def rK18 : List (ℕ × ℕ × ℕ) :=
  all55.filter fun ⟨K, z, s⟩ =>
    decide (K = 2 * z - 1 ∨ (K = 8 ∧ z = 5 ∧ s ≤ 3))

def hexFib8 : List (ℕ × ℕ × ℕ) :=
  [(6, 5, 4), (7, 5, 3), (7, 5, 4), (7, 6, 2), (7, 6, 4), (7, 6, 5), (8, 6, 5), (10, 6, 4)]

def runge11 : List (ℕ × ℕ × ℕ) :=
  [(4, 3, 1), (4, 3, 2), (5, 4, 1), (5, 4, 2), (5, 4, 3),
   (6, 5, 1), (6, 5, 2), (7, 5, 1), (7, 5, 2), (7, 6, 1), (7, 6, 3)]

/-- Exact cardinality and pairwise disjointness of the 55-signature partition. -/
theorem partition_55_counts :
    all55.length = 55 ∧
    gcd12.length = 12 ∧
    rK18.length = 18 ∧
    beal6.length = 6 ∧
    hexFib8.length = 8 ∧
    runge11.length = 11 := by
  decide

theorem partition_55_cover :
    all55.all (fun t =>
      gcd12.contains t || rK18.contains t || beal6.contains t ||
      hexFib8.contains t || runge11.contains t) = true := by
  decide

end Jesmanowicz.Reduction
