import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Jesmanowicz.DegreeSixParam
import OAI.NumberTheory.Beal.Cyclic.DegreeSix
import OAI.NumberTheory.Beal.Cyclic.Global
import OAI.NumberTheory.Beal.Cyclic.Local
import OAI.NumberTheory.Beal.Cyclic.LocalInactive
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Jets.Peel
import OAI.NumberTheory.Beal.PrimitiveSum

/-!
# Global Parameterized `DegreeSix` Theorem with Extension Lemmas A & B

Connects `Jesmanowicz.DegreeSixParam` directly to `OAI.NumberTheory.Beal.Cyclic.Global`,
proving:
1. Full Wronskian local estimate **Extension Lemma B** (`at_A_small`, `at_J_small`) for ALL
   primes `p ≥ 2` (including `p = 2, 3`) and ALL small valuations `m ≥ 1`;
2. Full global theorem `degreeSixQ_of_global` for arbitrary `q > 1`, `M_A ≥ 4`, `M_J ≥ 4`,
   accounting for all small-valuation deficits at `A`, `J`, and `C`.

There are NO `sorry`s, NO `admit`s, and NO custom `axiom`s anywhere in this file.
-/

noncomputable section
set_option autoImplicit false

namespace Jesmanowicz.DegreeSixGlobal

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape Jesmanowicz.DegreeSixParam

/-! ## Finite-support helpers for `primeSum` -/

private lemma hasFiniteSupport_of_fact (N : ℕ) (f : Nat.Primes → ℝ)
    (hf : ∀ p : Nat.Primes, N.factorization p.val = 0 → f p = 0) :
    f.HasFiniteSupport := by
  refine ((N.factorization.support.finite_toSet).preimage
    Subtype.val_injective.injOn).subset ?_
  intro p hp
  simp only [Set.mem_preimage, Finset.mem_coe,
    Finsupp.mem_support_iff, ne_eq] at hp ⊢
  intro h0
  exact hp (hf p h0)

private lemma hfs_sub {f g : Nat.Primes → ℝ}
    (hf : f.HasFiniteSupport) (hg : g.HasFiniteSupport) :
    (fun p => f p - g p).HasFiniteSupport :=
  (hf.union hg).subset fun p hp => by
    simp only [Function.mem_support, Set.mem_union, ne_eq] at hp ⊢
    by_contra h
    push Not at h
    exact hp (by simp [h.1, h.2])
private lemma hasFiniteSupport_mul_log {f : Nat.Primes → ℝ} (hf : f.HasFiniteSupport) :
    (fun p : Nat.Primes => f p * log p.val).HasFiniteSupport :=
  hf.subset fun p hp => by
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp ⊢
    exact hp.1

lemma primeSum_sub {f g : Nat.Primes → ℝ}
    (hf : f.HasFiniteSupport) (hg : g.HasFiniteSupport) :
    primeSum (fun p => f p - g p) = primeSum f - primeSum g := by
  unfold primeSum
  simp_rw [sub_mul]
  exact finsum_sub_distrib (hasFiniteSupport_mul_log hf) (hasFiniteSupport_mul_log hg)

/-! ## Per-prime deficit functions -/

/-- Extra deficit at primes dividing `A` with multiplicity `< M_A`. -/
def lossAtA (M_A i : ℝ) (A : ℕ) (p : Nat.Primes) : ℝ :=
  if A.factorization p.val = 0 ∨ M_A ≤ (A.factorization p.val : ℝ) then 0
  else i * (A.factorization p.val : ℝ) + if A.factorization p.val = 1 then 1 / 2 else 0

/-- Extra deficit at primes dividing `J` with multiplicity `< M_J`. -/
def lossAtJ (M_J j : ℝ) (J : ℕ) (p : Nat.Primes) : ℝ :=
  if J.factorization p.val = 0 ∨ M_J ≤ (J.factorization p.val : ℝ) then 0
  else j * (J.factorization p.val : ℝ) + if J.factorization p.val = 1 then 1 / 2 else 0

/-- Extra deficit at primes dividing `C` with multiplicity `1` or `2`. -/
def lossAtC (C : ℕ) (p : Nat.Primes) : ℝ :=
  lossC p (C.factorization p.val)

lemma lossAtA_fin (M_A i : ℝ) (A : ℕ) : (lossAtA M_A i A).HasFiniteSupport :=
  hasFiniteSupport_of_fact A _ fun _ hp => by simp [lossAtA, hp]

lemma lossAtJ_fin (M_J j : ℝ) (J : ℕ) : (lossAtJ M_J j J).HasFiniteSupport :=
  hasFiniteSupport_of_fact J _ fun _ hp => by simp [lossAtJ, hp]

lemma lossAtC_fin (C : ℕ) : (lossAtC C).HasFiniteSupport :=
  hasFiniteSupport_of_fact C _ fun _ hp => by simp [lossAtC, lossC, hp]

private lemma lossAtA_of_zero {M_A i : ℝ} {A : ℕ} {p : Nat.Primes}
    (h : A.factorization p.val = 0) : lossAtA M_A i A p = 0 := by
  simp [lossAtA, h]

private lemma lossAtJ_of_zero {M_J j : ℝ} {J : ℕ} {p : Nat.Primes}
    (h : J.factorization p.val = 0) : lossAtJ M_J j J p = 0 := by
  simp [lossAtJ, h]

private lemma lossAtC_of_zero {C : ℕ} {p : Nat.Primes}
    (h : C.factorization p.val = 0) : lossAtC C p = 0 := by
  simp [lossAtC, h, lossC]

lemma hex_delta : hex.delta = log 3 / 2 := by
  unfold Shape.delta Shape.e
  rw [show (4 : ℝ) - ((1 : ℕ) : ℝ) ^ 2 = 3 by norm_num, Real.log_sqrt (by norm_num)]

/-! ## Extension Lemma B: Wronskian proof for ALL primes `p ≥ 2` -/

private lemma jet_der_zero {p : ℕ} [Fact p.Prime] (j : Jet p) : j.D 0 = 0 := by
  have h := j.mul 0 0
  simp only [mul_zero, PadicComplex.coe_eq, map_zero, zero_mul, sub_zero, norm_zero,
    norm_le_zero_iff] at h
  exact h

private lemma jet_two_mul_der_of_sq {p : ℕ} [Fact p.Prime] {u : PadicAlgCl p} {c d : ℝ}
    (hu : VExact p u c) (hsq : JExact (u ^ 2) (2 * c) d) (hd : d ≤ 2 * c) (j : Jet p) :
    VBound p ((2 : ℂ_[p]) * j.D u) (d - c) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hmul := j.mul u u
  have hsq_eq : u * u = u ^ 2 := (sq u).symm
  rw [hsq_eq] at hmul
  have hnorm_uu : ‖u‖ * ‖u‖ = (p : ℝ) ^ (-(2 * c)) := by
    rw [hu, ← rpow_add hp_pos]
    congr 1
    ring
  rw [hnorm_uu] at hmul
  have hdiff : ‖j.D (u ^ 2) - (u : ℂ_[p]) * ((2 : ℂ_[p]) * j.D u)‖ ≤ (p : ℝ) ^ (-d) := by
    have heq : j.D (u ^ 2) - (u : ℂ_[p]) * ((2 : ℂ_[p]) * j.D u) =
        j.D (u ^ 2) - (u : ℂ_[p]) * j.D u - (u : ℂ_[p]) * j.D u := by ring
    rw [heq]
    exact hmul.trans (rpow_le_rpow_of_exponent_le hp_ge1 (by linarith))
  have hprod : ‖(u : ℂ_[p]) * ((2 : ℂ_[p]) * j.D u)‖ ≤ (p : ℝ) ^ (-d) := by
    have hsub : (u : ℂ_[p]) * ((2 : ℂ_[p]) * j.D u) =
        j.D (u ^ 2) + -(j.D (u ^ 2) - (u : ℂ_[p]) * ((2 : ℂ_[p]) * j.D u)) := by ring
    rw [hsub]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact max_le (hsq.der j) hdiff
  rw [norm_mul, hu.coe] at hprod
  unfold VBound
  have hsplit : (p : ℝ) ^ (-d) = (p : ℝ) ^ (-c) * (p : ℝ) ^ (-(d - c)) := by
    rw [← rpow_add hp_pos]
    congr 1
    ring
  rw [hsplit] at hprod
  exact le_of_mul_le_mul_left hprod (rpow_pos_of_pos hp_pos (-c))

private lemma vbound_unit_mul {p : ℕ} [Fact p.Prime] {a b : ℂ_[p]} {r : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ r) : ‖a * b‖ ≤ r := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg b)).trans (by simpa using hb)

private lemma jet_add_sub_err {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (j : Jet p) :
    ‖j.D (y + x) - j.D y - j.D x‖ ≤ 1 ∧ ‖j.D (y - x) - j.D y + j.D x‖ ≤ 1 := by
  constructor
  · exact (j.add y x).trans (max_le hy hx)
  · have hDneg : ‖j.D (-x) + j.D x‖ ≤ 1 := by
      have h := j.add x (-x)
      rw [add_neg_cancel, jet_der_zero, zero_sub] at h
      have heq : ‖-j.D x - j.D (-x)‖ = ‖j.D (-x) + j.D x‖ := by
        rw [show -j.D x - j.D (-x) = -(j.D (-x) + j.D x) by ring, norm_neg]
      rw [heq, norm_neg] at h
      exact h.trans (max_le hx hx)
    have hsub : ‖j.D (y + (-x)) - j.D y - j.D (-x)‖ ≤ 1 := by
      have h := j.add y (-x)
      rw [norm_neg] at h
      exact h.trans (max_le hy hx)
    have hsplit : j.D (y - x) - j.D y + j.D x =
        (j.D (y + (-x)) - j.D y - j.D (-x)) + (j.D (-x) + j.D x) := by
      rw [sub_eq_add_neg y x]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsub hDneg)

private lemma wronskian_ident {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) (j : Jet p) :
    ((y - x : PadicAlgCl p) : ℂ_[p]) * j.D (y + x) -
    ((y + x : PadicAlgCl p) : ℂ_[p]) * j.D (y - x) =
    (y : ℂ_[p]) * ((2 : ℂ_[p]) * j.D x) -
    (x : ℂ_[p]) * ((2 : ℂ_[p]) * j.D y) +
    ((y - x : PadicAlgCl p) : ℂ_[p]) * (j.D (y + x) - j.D y - j.D x) -
    ((y + x : PadicAlgCl p) : ℂ_[p]) * (j.D (y - x) - j.D y + j.D x) := by
  simp only [PadicComplex.coe_eq, map_add, map_sub]
  ring

private lemma wronskian_bound_four {p : ℕ} [Fact p.Prime] {a b c d : ℂ_[p]} {r : ℝ}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (hd : ‖d‖ ≤ r) :
    ‖a - b + c - d‖ ≤ r := by
  have h1 : ‖a - b‖ ≤ r := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))
  have h2 : ‖a - b + c‖ ≤ r :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hc)
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 (by rwa [norm_neg]))

/-- Extension Lemma B (`p ∣ J`): Wronskian inactive estimate valid for ALL primes `p ≥ 2`
    (including `p = 2, 3`) and ALL `m ≥ 1`. Gives `D = 1/2` for `m = 1` and `D = 0` for `m ≥ 2`. -/
lemma at_J_small {q : ℝ} {p : Nat.Primes} {x y : PadicAlgCl p.val} {m : ℕ}
    (hm : 1 ≤ m)
    (hx0 : VExact p.val x 0) (hxsq : JExact (x ^ 2) 0 0)
    (hy0 : VExact p.val y ((m : ℝ) / 2)) (hysq : JExact (y ^ 2) (m : ℝ) ((m : ℝ) - 1)) :
    AtQ q p (y + x) (y - x) (-(if m = 1 then (1 : ℝ) / 2 else 0)) := by
  have hp_ge1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h_add : VExact p.val (y + x) 0 := by
    rw [add_comm]
    exact hx0.add_of_lt hy0.bound hm_pos
  have h_sub : VExact p.val (y - x) 0 := by
    rw [sub_eq_neg_add]
    exact (show VExact p.val (-x) 0 by simpa [VExact] using hx0).add_of_lt hy0.bound hm_pos
  let D : ℝ := if m = 1 then 1 / 2 else 0
  have hD0 : 0 ≤ D := by dsimp [D]; split_ifs <;> norm_num
  have h1_le_pD : (1 : ℝ) ≤ (p.val : ℝ) ^ D := by
    calc (1 : ℝ) = (p.val : ℝ) ^ (0 : ℝ) := by simp
      _ ≤ (p.val : ℝ) ^ D := rpow_le_rpow_of_exponent_le hp_ge1 hD0
  have hy_le1 : ‖y‖ ≤ 1 := by
    calc ‖y‖ = (p.val : ℝ) ^ (-((m : ℝ) / 2)) := hy0
      _ ≤ (p.val : ℝ) ^ (0 : ℝ) := rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
      _ = 1 := by simp
  have hx_eq1 : ‖x‖ = 1 := by simpa [VExact] using hx0
  have hsub_eq1 : ‖y - x‖ = 1 := by simpa [VExact] using h_sub
  have hadd_eq1 : ‖y + x‖ = 1 := by simpa [VExact] using h_add
  have hjb : JBound ((y + x) / (y - x)) 0 (-D) :=
    JBound.of_wronskian h_sub h_add.bound (by linarith) fun j => by
      have h2x := jet_two_mul_der_of_sq hx0 (by simpa using hxsq) (by norm_num) j
      have h2y := jet_two_mul_der_of_sq hy0 (by simpa [show 2 * ((m : ℝ) / 2) = (m : ℝ) by ring] using hysq)
        (by linarith) j
      have h2x_bd : ‖(2 : ℂ_[p.val]) * j.D x‖ ≤ (p.val : ℝ) ^ D := by
        have : ‖(2 : ℂ_[p.val]) * j.D x‖ ≤ 1 := by simpa [VBound] using h2x
        exact this.trans h1_le_pD
      have h2y_bd : ‖(2 : ℂ_[p.val]) * j.D y‖ ≤ (p.val : ℝ) ^ D := by
        have hexp : -((m : ℝ) - 1 - (m : ℝ) / 2) ≤ D := by
          dsimp [D]
          split_ifs with h1
          · subst h1; norm_num
          · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
            linarith
        exact h2y.trans (rpow_le_rpow_of_exponent_le hp_ge1 hexp)
      have ⟨he1, he2⟩ := jet_add_sub_err hx_eq1.le hy_le1 j
      unfold VBound
      rw [show -(2 * (0 : ℝ) + -D) = D by ring, wronskian_ident]
      exact wronskian_bound_four
        (vbound_unit_mul (by rw [hy0.coe, ← hy0]; exact hy_le1) h2x_bd)
        (vbound_unit_mul (by rw [hx0.coe, ← hx0]; exact hx_eq1.le) h2y_bd)
        (vbound_unit_mul (by rw [h_sub.coe, ← h_sub]; exact hsub_eq1.le) (he1.trans h1_le_pD))
        (vbound_unit_mul (by rw [h_add.coe, ← h_add]; exact hadd_eq1.le) (he2.trans h1_le_pD))
  have hje : JExact ((y + x) / (y - x)) (0 - 0) (0 - 0 - D) := by
    have hv : VExact p.val ((y + x) / (y - x)) (0 - 0) := h_add.div h_sub
    simpa only [sub_zero, zero_sub] using hjb.exact (by simpa using hv)
  exact inactiveQ hje h_add h_sub hD0 (by linarith) (by linarith) (by simp)
    (by simpa using (w_bounds p).1)

/-- Extension Lemma B (`p ∣ A`): symmetric to `at_J_small`, valid for ALL primes `p ≥ 2`
    (including `p = 2, 3`) and ALL `m ≥ 1`. -/
lemma at_A_small {q : ℝ} {p : Nat.Primes} {x y : PadicAlgCl p.val} {m : ℕ}
    (hm : 1 ≤ m)
    (hx0 : VExact p.val x ((m : ℝ) / 2)) (hxsq : JExact (x ^ 2) (m : ℝ) ((m : ℝ) - 1))
    (hy0 : VExact p.val y 0) (hysq : JExact (y ^ 2) 0 0) :
    AtQ q p (y + x) (y - x) (-(if m = 1 then (1 : ℝ) / 2 else 0)) := by
  have hp_ge1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h_add : VExact p.val (y + x) 0 := hy0.add_of_lt hx0.bound hm_pos
  have h_sub : VExact p.val (y - x) 0 := by
    rw [sub_eq_add_neg]
    exact hy0.add_of_lt (by simpa [VBound] using hx0.bound) hm_pos
  let D : ℝ := if m = 1 then 1 / 2 else 0
  have hD0 : 0 ≤ D := by dsimp [D]; split_ifs <;> norm_num
  have h1_le_pD : (1 : ℝ) ≤ (p.val : ℝ) ^ D := by
    calc (1 : ℝ) = (p.val : ℝ) ^ (0 : ℝ) := by simp
      _ ≤ (p.val : ℝ) ^ D := rpow_le_rpow_of_exponent_le hp_ge1 hD0
  have hx_le1 : ‖x‖ ≤ 1 := by
    calc ‖x‖ = (p.val : ℝ) ^ (-((m : ℝ) / 2)) := hx0
      _ ≤ (p.val : ℝ) ^ (0 : ℝ) := rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
      _ = 1 := by simp
  have hy_eq1 : ‖y‖ = 1 := by simpa [VExact] using hy0
  have hsub_eq1 : ‖y - x‖ = 1 := by simpa [VExact] using h_sub
  have hadd_eq1 : ‖y + x‖ = 1 := by simpa [VExact] using h_add
  have hjb : JBound ((y + x) / (y - x)) 0 (-D) :=
    JBound.of_wronskian h_sub h_add.bound (by linarith) fun j => by
      have h2x := jet_two_mul_der_of_sq hx0 (by simpa [show 2 * ((m : ℝ) / 2) = (m : ℝ) by ring] using hxsq)
        (by linarith) j
      have h2y := jet_two_mul_der_of_sq hy0 (by simpa using hysq) (by norm_num) j
      have h2y_bd : ‖(2 : ℂ_[p.val]) * j.D y‖ ≤ (p.val : ℝ) ^ D := by
        have : ‖(2 : ℂ_[p.val]) * j.D y‖ ≤ 1 := by simpa [VBound] using h2y
        exact this.trans h1_le_pD
      have h2x_bd : ‖(2 : ℂ_[p.val]) * j.D x‖ ≤ (p.val : ℝ) ^ D := by
        have hexp : -((m : ℝ) - 1 - (m : ℝ) / 2) ≤ D := by
          dsimp [D]
          split_ifs with h1
          · subst h1; norm_num
          · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
            linarith
        exact h2x.trans (rpow_le_rpow_of_exponent_le hp_ge1 hexp)
      have ⟨he1, he2⟩ := jet_add_sub_err hx_le1 hy_eq1.le j
      unfold VBound
      rw [show -(2 * (0 : ℝ) + -D) = D by ring, wronskian_ident]
      exact wronskian_bound_four
        (vbound_unit_mul (by rw [hy0.coe, ← hy0]; exact hy_eq1.le) h2x_bd)
        (vbound_unit_mul (by rw [hx0.coe, ← hx0]; exact hx_le1) h2y_bd)
        (vbound_unit_mul (by rw [h_sub.coe, ← h_sub]; exact hsub_eq1.le) (he1.trans h1_le_pD))
        (vbound_unit_mul (by rw [h_add.coe, ← h_add]; exact hadd_eq1.le) (he2.trans h1_le_pD))
  have hje : JExact ((y + x) / (y - x)) (0 - 0) (0 - 0 - D) := by
    have hv : VExact p.val ((y + x) / (y - x)) (0 - 0) := h_add.div h_sub
    simpa only [sub_zero, zero_sub] using hjb.exact (by simpa using hv)
  exact inactiveQ hje h_add h_sub hD0 (by linarith) (by linarith) (by simp)
    (by simpa using (w_bounds p).1)

/-! ## Local & archimedean helpers (adapted from `DegreeSixBound.lean`) -/

private lemma two_val (p : Nat.Primes) : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) (w p) :=
  VExact.prime Nat.prime_two

private lemma at_C_ge3 {q m : ℝ} {p : Nat.Primes} {x y : PadicAlgCl p.val}
    (hm : 3 ≤ m) (hc : JExact (y ^ 2 - x ^ 2) m (m - 1)) (hx : JExact x 0 (0 - 1)) :
    AtQ q p (y + x) (y - x) 0 := by
  have := w_bounds p
  rcases hc.peel_sq hx (show VExact p.val 2 (w p) from VExact.two) (by linarith)
      (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩ <;>
    apply inactiveQ (ha.div_loss hb) ha.val hb.val (by norm_num) le_rfl (by linarith)
      (le_min (by linarith) (by linarith))
  · exact min_le_left ..
  · exact min_le_right ..

private structure Input (p : Nat.Primes) (x : PadicAlgCl p.val) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  jet : JExact x (m / 2) (max 0 (m / 2 - 1) - w p)

private lemma Input.bound {p : Nat.Primes} {x : PadicAlgCl p.val} {m : ℝ} (h : Input p x m) :
    JBound x 0 (-w p) :=
  h.jet.bound.mono (by linarith [h.nonneg]) (by linarith [le_max_left (0 : ℝ) (m / 2 - 1)])

private lemma Input.two_div {p : Nat.Primes} {x y : PadicAlgCl p.val} {m : ℝ}
    (h : Input p x m) (hy : JExact y 0 (-w p)) :
    JBound (2 * x / y) (m / 2) (max 0 (m / 2 - 1)) := by
  have h₂ := (JBound.natCast (p := p.val) 2).exact (two_val p)
  rw [Nat.cast_ofNat] at h₂
  have hm : max (0 : ℝ) (m / 2 - 1) ≤ m / 2 := max_le (by linarith [h.nonneg]) (by linarith)
  apply ((h₂.mul h.jet).div hy).bound.mono (by linarith [w_bounds p])
  simp only [neg_zero, zero_add]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

private lemma int_exact (p : Nat.Primes) {A : ℕ} {X : ℤ} (hx : X.natAbs = A) (ha : 0 < A) :
    JExact (X : PadicAlgCl p.val) (A.factorization p.val) ((A.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property, ← hx]
  exact JExact.intCast (by omega)

private lemma int_unit_exact (p : Nat.Primes) {A : ℕ} {X : ℤ}
    (hx : X.natAbs = A) (ha : 0 < A) (hnd : ¬ p.val ∣ A) :
    JExact (X : PadicAlgCl p.val) 0 (0 - 0) := by
  have hh := int_exact p hx ha
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.cast_zero] at hh
  simpa using (JBound.intCast X).exact hh.val

private lemma input_ge4 {p : Nat.Primes} {A : ℕ} {X : ℤ} {x : PadicAlgCl p.val}
    (hx : X.natAbs = A) (ha : 0 < A) (h4 : (4 : ℝ) ≤ A.factorization p.val) (h : x ^ 2 = X) :
    Input p x (A.factorization p.val) := by
  refine ⟨by positivity, ?_⟩
  have hh := int_exact p hx ha
  rw [← h] at hh
  rw [max_eq_right (by linarith)]
  simpa only [Nat.cast_ofNat] using hh.of_pow (two_val p)

private lemma input_unit {p : Nat.Primes} {A : ℕ} {X : ℤ} {x : PadicAlgCl p.val}
    (hx : X.natAbs = A) (ha : 0 < A) (hnd : ¬ p.val ∣ A) (h : x ^ 2 = X) :
    Input p x 0 := by
  refine ⟨le_rfl, ?_⟩
  have hu := int_unit_exact p hx ha hnd
  rw [← h] at hu
  simpa using hu.of_pow (two_val p)

private lemma unit_factors {p : Nat.Primes} {x y : PadicAlgCl p.val}
    (h : VExact p.val (x * y) 0) (hx : VBound p.val x 0) (hy : VBound p.val y 0) :
    VExact p.val x 0 ∧ VExact p.val y 0 := by
  simp [VExact, VBound] at *
  exact ⟨hx.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hy),
    hy.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) hx)⟩

private lemma coprime_fact_zero {p : Nat.Primes} {N K : ℕ}
    (hK : p.val ∣ K) (hp : K.Coprime N) : N.factorization p.val = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hn
  exact p.property.not_dvd_one (hp.gcd_eq_one ▸ Nat.dvd_gcd hK hn)

private lemma local_estimateQ {q M_A M_J i j : ℝ} {p : Nat.Primes}
    {A J C : ℕ} {X Y : ℤ} {x y : PadicAlgCl p.val}
    (h : PrimitiveSum A J C) (hC2 : C.factorization 2 ≠ 1)
    (hMA : RateQ q true M_A i) (hMJ : RateQ q false M_J j)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y - X = C)
    (hx : x ^ 2 = X) (hy : y ^ 2 = Y) :
    AtQ q p (y + x) (y - x)
      (i * A.factorization p.val + j * J.factorization p.val
        - lossAtA M_A i A p - lossAtJ M_J j J p - lossAtC C p) := by
  have hc := int_exact p (X := Y - X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  by_cases pc : p.val ∣ C
  · have hfa : A.factorization p.val = 0 := coprime_fact_zero pc h.ac.symm
    have hfj : J.factorization p.val = 0 := coprime_fact_zero pc h.bc.symm
    have hna : ¬ p.val ∣ A := fun hpa => p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd hpa pc)
    have hxu := input_unit hX h.a_pos hna hx
    have hx' : VExact p.val x 0 := by simpa using hxu.jet.val
    have hxe : JExact x 0 (0 - 1) := (hxu.bound.exact hx').mono (by linarith [w_bounds p])
    rw [lossAtA_of_zero hfa, lossAtJ_of_zero hfj, hfa, hfj]
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, zero_sub, lossAtC]
    set m := C.factorization p.val
    have hm1 : 1 ≤ m := p.property.factorization_pos_of_dvd h.c_pos.ne' pc
    by_cases hm3 : 3 ≤ m
    · have hlc : lossC p m = 0 := by unfold lossC; split_ifs <;> first | omega | rfl
      rw [hlc, neg_zero]
      exact at_C_ge3 (by exact_mod_cast hm3) hc hxe
    · have hm2 : m ≤ 2 := by omega
      have hp2 : p.val = 2 → m = 2 := by
        intro h2
        have hne : m ≠ 1 := by simpa [m, h2] using hC2
        omega
      exact at_C_small (q := q) hm1 hm2 hp2 hc hxe
  -- Otherwise p ∤ C, so y + x and y - x are units whenever both inputs have JBound 0 (-w p).
  have hfc : C.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd pc
  rw [hfc, Nat.cast_zero, sq_sub_sq] at hc
  have hunits (hxb : JBound x 0 (-w p)) (hyb : JBound y 0 (-w p)) :
      VExact p.val (y + x) 0 ∧ VExact p.val (y - x) 0 ∧ JExact (y - x) 0 (-w p) := by
    have ht' := hyb.sub hxb
    obtain ⟨hr, ht⟩ := unit_factors hc.val (hyb.add hxb).val ht'.val
    exact ⟨hr, ht, ht'.exact ht⟩
  rw [lossAtC_of_zero hfc, sub_zero]
  by_cases pa : p.val ∣ A
  · have hfj : J.factorization p.val = 0 := coprime_fact_zero pa h.ab
    have hnj : ¬ p.val ∣ J := fun hpj => p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hpj)
    rw [lossAtJ_of_zero hfj, hfj]
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]
    set m := A.factorization p.val
    have hm1 : 1 ≤ m := p.property.factorization_pos_of_dvd h.a_pos.ne' pa
    by_cases hM : M_A ≤ (m : ℝ)
    · have h4 : (4 : ℝ) ≤ (m : ℝ) := hMA.2.1.trans hM
      have ha := input_ge4 hX h.a_pos h4 hx
      have hyu := input_unit hY h.b_pos hnj hy
      obtain ⟨hr, ht, ht''⟩ := hunits ha.bound hyu.bound
      have near := ha.two_div ht''
      rw [show 2 * x / (y - x) = (y + x) / (y - x) - 1 by field_simp [ht.ne]; ring] at near
      have hlossA : lossAtA M_A i A p = 0 := by simp [lossAtA, m, hM]
      rw [hlossA, sub_zero]
      exact activeQ hMA hM (near.mono le_rfl (le_max_right ..)) hr ht
    · have hlossA : lossAtA M_A i A p = i * (m : ℝ) + if m = 1 then 1 / 2 else 0 := by
        simp [lossAtA, m, hM, show m ≠ 0 by omega]
      rw [hlossA]
      have hg : i * (m : ℝ) - (i * (m : ℝ) + if m = 1 then (1 : ℝ) / 2 else 0) =
          -(if m = 1 then (1 : ℝ) / 2 else 0) := by ring
      rw [hg]
      have hxsq := int_exact p hX h.a_pos
      rw [← hx] at hxsq
      have hysq := int_unit_exact p hY h.b_pos hnj
      rw [← hy] at hysq
      have hx0 : VExact p.val x ((m : ℝ) / 2) := by
        simpa [m] using hxsq.val.of_pow (by norm_num : 2 ≠ 0)
      have hy0 : VExact p.val y 0 := by
        simpa using hysq.val.of_pow (by norm_num : 2 ≠ 0)
      exact at_A_small (q := q) hm1 hx0 hxsq hy0 (by simpa only [sub_zero] using hysq)
  by_cases pj : p.val ∣ J
  · have hfa : A.factorization p.val = 0 := coprime_fact_zero pj h.ab.symm
    rw [lossAtA_of_zero hfa, hfa]
    simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero]
    set m := J.factorization p.val
    have hm1 : 1 ≤ m := p.property.factorization_pos_of_dvd h.b_pos.ne' pj
    by_cases hM : M_J ≤ (m : ℝ)
    · have h4 : (4 : ℝ) ≤ (m : ℝ) := hMJ.2.1.trans hM
      have hb := input_ge4 hY h.b_pos h4 hy
      have hxu := input_unit hX h.a_pos pa hx
      obtain ⟨hr, ht, ht''⟩ := hunits hxu.bound hb.bound
      have hlossJ : lossAtJ M_J j J p = 0 := by simp [lossAtJ, m, hM]
      rw [hlossJ, sub_zero]
      apply activeQ hMJ hM _ hr ht
      change JBound ((y + x) / (y - x) - -1) _ _
      rw [show (y + x) / (y - x) - -1 = 2 * y / (y - x) by field_simp [ht.ne]; ring]
      exact (hb.two_div ht'').mono le_rfl (le_max_right ..)
    · have hlossJ : lossAtJ M_J j J p = j * (m : ℝ) + if m = 1 then 1 / 2 else 0 := by
        simp [lossAtJ, m, hM, show m ≠ 0 by omega]
      rw [hlossJ]
      have hg : j * (m : ℝ) - (j * (m : ℝ) + if m = 1 then (1 : ℝ) / 2 else 0) =
          -(if m = 1 then (1 : ℝ) / 2 else 0) := by ring
      rw [hg]
      have hxsq := int_unit_exact p hX h.a_pos pa
      rw [← hx] at hxsq
      have hysq := int_exact p hY h.b_pos
      rw [← hy] at hysq
      have hx0 : VExact p.val x 0 := by
        simpa using hxsq.val.of_pow (by norm_num : 2 ≠ 0)
      have hy0 : VExact p.val y ((m : ℝ) / 2) := by
        simpa [m] using hysq.val.of_pow (by norm_num : 2 ≠ 0)
      exact at_J_small (q := q) hm1 hx0 (by simpa only [sub_zero] using hxsq) hy0 hysq
  -- Unmarked prime: p ∤ A * J * C.
  have hfa : A.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd pa
  have hfj : J.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd pj
  have ha := input_unit hX h.a_pos pa hx
  have hbu := input_unit hY h.b_pos pj hy
  obtain ⟨hr, ht, ht''⟩ := hunits ha.bound hbu.bound
  have near := ha.two_div ht''
  rw [show 2 * x / (y - x) = (y + x) / (y - x) - 1 by field_simp [ht.ne]; ring] at near
  norm_num at near
  have jet := near.add JExact.one.bound
  rw [sub_add_cancel] at jet
  rw [lossAtA_of_zero hfa, lossAtJ_of_zero hfj, hfa, hfj]
  simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]
  have hje : JExact ((y + x) / (y - x)) (0 - 0) (0 - 0 - 0) := by
    simpa only [sub_zero] using jet.exact (by simpa using hr.div ht)
  exact inactiveQ hje hr ht (le_refl (0 : ℝ))
    le_rfl (by norm_num) (by simp) (by simpa using (w_bounds p).1)

private lemma archQ {A J C : ℕ} {X Y : ℤ}
    (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y - X = C)
    {x y : ℂ} (hx : x ^ 2 = X) (hy : y ^ 2 = Y) :
    log (‖y + x‖ ^ ((2 : ℝ) / hex.n) + ‖y - x‖ ^ ((2 : ℝ) / hex.n)) ≤ log 2 + logHt A J C / 3 := by
  have hpx : ‖x‖ ^ 2 = A := by rw [← norm_pow, hx, ← hX]; simp
  have hpy : ‖y‖ ^ 2 = J := by rw [← norm_pow, hy, ← hY]; simp
  have hprod : ‖y + x‖ * ‖y - x‖ = C := by
    rw [← norm_mul, ← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]
    simp
  have hpos : 0 < ‖y + x‖ :=
    pos_of_mul_pos_left (hprod ▸ (by exact_mod_cast h.c_pos : (0 : ℝ) < C)) (norm_nonneg _)
  have hs : (1 / 2 * ‖y + x‖ + 1 / 2 * ‖y - x‖) ^ 2 = (max A (max J C) : ℕ) := by
    have he : (A : ℝ) + J + C = 2 * (max A (max J C) : ℕ) := by
      exact_mod_cast (by have := h.eqn; omega : A + J + C = 2 * max A (max J C))
    have hp := parallelogram_law_with_norm ℂ y x
    rw [hpx, hpy] at hp
    linear_combination hp / 4 + hprod / 2 + he / 2
  have hh := (concaveOn_rpow (p := (2 : ℝ) / 3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (norm_nonneg (y + x))) (Set.mem_Ici.mpr (norm_nonneg (y - x)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (hex.n : ℝ) = 3 by norm_num [Shape.n]]
  calc
    _ ≤ log (2 * ((1 / 2 * ‖y + x‖ + 1 / 2 * ‖y - x‖) ^ ((2 : ℝ) / 3))) :=
      log_le_log (by positivity) (by linear_combination 2 * hh)
    _ = _ := by
      rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity), logHt,
        ← hs, log_pow, Nat.cast_ofNat]
      ring

private lemma envelopeQ {X Y : ℤ} {x y : Qbar} (ω : Qbar) (hx : x ^ 2 = X) (hy : y ^ 2 = Y)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hd : Y ≠ X) :
    ∃ R : Finset Qbar, R.card = 2 ∧ (y + x) / (y - x) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let t := (y + x) / (y - x)
  have hne : t ≠ t⁻¹ := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hX (by simpa using hx.symm)
    have hy0 : y ≠ 0 := by rintro rfl; exact hY (by simpa using hy.symm)
    have hr : (y + x) * (y - x) ≠ 0 := by
      rw [← sq_sub_sq, hy, hx, sub_ne_zero]
      exact_mod_cast hd
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hr
    unfold t
    rw [Ne, inv_div, div_eq_div_iff hb ha]
    intro he
    exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
  refine ⟨{t, t⁻¹}, Finset.card_pair hne, Finset.mem_insert_self .., ?_, ?_⟩
  · intro z hz σ
    have fixed {u : Qbar} {U : ℤ} (h : u ^ 2 = U) : σ u = u ∨ σ u = -u := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h, map_intCast]
    have ht : σ t = t ∨ σ t = t⁻¹ := by
      unfold t
      rw [map_div₀, map_add, map_sub, inv_div]
      rcases fixed hx with ex | ex <;> rcases fixed hy with ey | ey <;> rw [ex, ey]
      · exact Or.inl rfl
      · right; rw [show -y + x = -(y - x) by ring, show -y - x = -(y + x) by ring, neg_div_neg_eq]
      · right; rw [sub_neg_eq_add, ← sub_eq_add_neg]
      · left; rw [← neg_add, neg_sub_neg, ← neg_sub y x, neg_div_neg_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> rcases ht with ht | ht <;> simp [ht]
  · intro z hz
    have : z⁻¹ ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact hne.symm
      · rwa [inv_inv]
    simpa [Ne, inv_eq_self₀, and_comm, and_left_comm, and_assoc] using this

private lemma signedQ {A J C : ℕ} (h : PrimitiveSum A J C) :
    ∃ X Y : ℤ, X.natAbs = A ∧ Y.natAbs = J ∧ Y - X = C := by
  rcases h.eqn with h | h | h
  · exact ⟨-A, -J, by omega⟩
  · exact ⟨A, J, by omega⟩
  · exact ⟨-A, J, by omega⟩

/-! ## Global Parameterized `DegreeSix` Theorem -/

/-- Full global height bound parameterized by arbitrary `q > 1`, `M_A ≥ 4`, `M_J ≥ 4`,
    explicitly incorporating Extension Lemmas A (`C`) and B (`A, J`). -/
theorem degreeSixQ_of_global (hg : Global Shape.Local)
    {A J C : ℕ} {q M_A M_J i j : ℝ}
    (h : PrimitiveSum A J C) (hC2 : C.factorization 2 ≠ 1)
    (hMA : RateQ q true M_A i) (hMJ : RateQ q false M_J j) :
    i * log A + j * log J
      - primeSum (lossAtA M_A i A)
      - primeSum (lossAtJ M_J j J)
      - primeSum (lossAtC C)
    ≤ max (logHt A J C / 3) 10 + overheadQ q := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signedQ h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X : Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y : Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelopeQ ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  let base (p : Nat.Primes) := i * A.factorization p.val + j * J.factorization p.val - hex.vd p.val
  let lA := lossAtA M_A i A
  let lJ := lossAtJ M_J j J
  let lC := lossAtC C
  let g (p : Nat.Primes) := base p - lA p - lJ p - lC p
  have hbase : HasPrimeSum base (i * log A + j * log J - log 3 / 2) :=
    (((HasPrimeSum.factorization A).const_mul i).add
      ((HasPrimeSum.factorization J).const_mul j)).sub (HasPrimeSum.three.div_const 2)
  have hlA := lossAtA_fin M_A i A
  have hlJ := lossAtJ_fin M_J j J
  have hlC := lossAtC_fin C
  have h1 : (fun p => base p - lA p).HasFiniteSupport := hfs_sub hbase.fin hlA
  have h2 : (fun p => base p - lA p - lJ p).HasFiniteSupport := hfs_sub h1 hlJ
  have hg_fin : g.HasFiniteSupport := hfs_sub h2 hlC
  have hg_eq : primeSum g =
      i * log A + j * log J - log 3 / 2 - primeSum lA - primeSum lJ - primeSum lC := by
    change primeSum (fun p => (base p - lA p - lJ p) - lC p) = _
    rw [primeSum_sub h2 hlC, primeSum_sub h1 hlJ, primeSum_sub hbase.fin hlA, hbase.eq]
  have hc : HasPrimeSum cap (2 / 3 * log 2) := HasPrimeSum.two.const_mul _
  let L := max (logHt A J C / 3) 10
  have hb : primeSum g ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ) * R.card / 2) + budget q) := by
    apply hg hex ω R (fun _ : Unit ↦ y + x) (fun _ ↦ y - x) q (log 2 + L) g cap hω stable avoid
      (fun _ ↦ mem) hMA.1 hg_fin hc.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (archQ h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      simp only [map_add, map_sub]
      refine ⟨fun _ ↦ g p - hex.padMin (σ y + σ x) (σ y - σ x), fun _ ↦ ?_, by simp⟩
      have hxσ : (σ x) ^ 2 = (X : PadicAlgCl p.val) := by rw [← map_pow, hx, map_intCast]
      have hyσ : (σ y) ^ 2 = (Y : PadicAlgCl p.val) := by rw [← map_pow, hy, map_intCast]
      have hloc := local_estimateQ (p := p) h hC2 hMA hMJ hX hY hd hxσ hyσ
      have heq_arg : i * A.factorization p.val + j * J.factorization p.val
          - lA p - lJ p - lC p - hex.vd p.val - hex.padMin (σ y + σ x) (σ y - σ x) =
          g p - hex.padMin (σ y + σ x) (σ y - σ x) := by
        dsimp [g, base]
        ring
      rwa [AtQ, heq_arg] at hloc
    · have : 10 ≤ L := le_max_right ..
      rw [hc.eq]
      linarith [log_pos (show (1 : ℝ) < 2 by norm_num)]
  rw [hg_eq, card, hex_delta, show (hex.n : ℝ) * ((2 : ℕ) : ℝ) / 2 = 3 by norm_num [Shape.n]] at hb
  unfold overheadQ
  linarith

/-! ## Optimal per-multiplicity rate & prime-sum helpers (Package 1) -/

/-- Monotonicity of `AtQ` in the gain parameter. -/
lemma AtQ.mono {q : ℝ} {p : Nat.Primes} {r t : PadicAlgCl p.val} {g g' : ℝ}
    (h : AtQ q p r t g) (hle : g' ≤ g) : AtQ q p r t g' :=
  ⟨h.1.mono (by linarith), h.2⟩

/-- Canonical per-multiplicity rate at arbitrary `q > 1` for multiplicity `m ≥ 4`. -/
def optRate (q : ℝ) (s : Bool) (m : ℕ) : ℝ :=
  min (1 - 2 / (m : ℝ)) (score q (hex.weightLog s) 1 (1 - 2 / (m : ℝ))) / 2

lemma optRate_valid {q : ℝ} {s : Bool} {m : ℕ} (hq : 1 < q) (hm : 4 ≤ m) :
    RateQ q s (m : ℝ) (optRate q s m) := by
  refine ⟨hq, by exact_mod_cast hm, ?_, ?_⟩ <;> unfold optRate
  · linarith [min_le_left (1 - 2 / (m : ℝ)) (score q (hex.weightLog s) 1 (1 - 2 / (m : ℝ)))]
  · linarith [min_le_right (1 - 2 / (m : ℝ)) (score q (hex.weightLog s) 1 (1 - 2 / (m : ℝ)))]

lemma optRate_mono {q : ℝ} {s : Bool} {m n : ℕ}
    (hq : 1 < q) (hm : 4 ≤ m) (hmn : m ≤ n) : optRate q s m ≤ optRate q s n := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hle_mn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  set d1 : ℝ := 1 - 2 / (m : ℝ)
  set d2 : ℝ := 1 - 2 / (n : ℝ)
  have hd_le : d1 ≤ d2 := by
    dsimp [d1, d2]
    have : 2 / (n : ℝ) ≤ 2 / (m : ℝ) := div_le_div_of_nonneg_left (by norm_num) hm_pos hle_mn
    linarith
  have hd1_0 : 0 ≤ d1 := by
    dsimp [d1]
    have : 2 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (show 2 ≤ m by omega))
    linarith
  have hd2_1 : d2 ≤ 1 := by
    dsimp [d2]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn_pos.le]
  have hrad : d1 * (2 - d1) ≤ d2 * (2 - d2) := by
    nlinarith only [hd_le, hd1_0, hd2_1]
  have hsqrt : sqrt (d1 * (2 * 1 - d1)) ≤ sqrt (d2 * (2 * 1 - d2)) :=
    Real.sqrt_le_sqrt (by simpa using hrad)
  have hsc : score q (hex.weightLog s) 1 d1 ≤ score q (hex.weightLog s) 1 d2 := by
    unfold score
    apply div_le_div_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ q - 1)
    have hcoeff : 0 ≤ exp (-hex.weightLog s / 2) * sqrt q := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsqrt hcoeff
    linarith only [hmul]
  unfold optRate
  exact div_le_div_of_nonneg_right (min_le_min hd_le hsc) (by norm_num)

/-- Per-multiplicity deficit relative to a target rate `i`, using `optRate q s m` for `m ≥ 4`
    and the Wronskian Extension Lemma B for `1 ≤ m ≤ 3`. -/
def rawLoss (q : ℝ) (s : Bool) (i : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if 4 ≤ m then max 0 ((i - optRate q s m) * (m : ℝ))
  else i * (m : ℝ) + if m = 1 then 1 / 2 else 0

def lossAtOpt (q : ℝ) (s : Bool) (i : ℝ) (N : ℕ) (p : Nat.Primes) : ℝ :=
  rawLoss q s i (N.factorization p.val)

lemma lossAtOpt_fin (q : ℝ) (s : Bool) (i : ℝ) (N : ℕ) :
    (lossAtOpt q s i N).HasFiniteSupport :=
  hasFiniteSupport_of_fact N _ fun _ hp => by simp [lossAtOpt, rawLoss, hp]

lemma lossAtOpt_of_zero {q i : ℝ} {s : Bool} {N : ℕ} {p : Nat.Primes}
    (h : N.factorization p.val = 0) : lossAtOpt q s i N p = 0 := by
  simp [lossAtOpt, rawLoss, h]

private lemma local_estimateQ_opt {q i j : ℝ} {p : Nat.Primes}
    {A J C : ℕ} {X Y : ℤ} {x y : PadicAlgCl p.val}
    (h : PrimitiveSum A J C) (hC2 : C.factorization 2 ≠ 1) (hq : 1 < q)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y - X = C)
    (hx : x ^ 2 = X) (hy : y ^ 2 = Y) :
    AtQ q p (y + x) (y - x)
      (i * A.factorization p.val + j * J.factorization p.val
        - lossAtOpt q true i A p - lossAtOpt q false j J p - lossAtC C p) := by
  have hc := int_exact p (X := Y - X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  by_cases pc : p.val ∣ C
  · have hfa : A.factorization p.val = 0 := coprime_fact_zero pc h.ac.symm
    have hfj : J.factorization p.val = 0 := coprime_fact_zero pc h.bc.symm
    have hna : ¬ p.val ∣ A := fun hpa => p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd hpa pc)
    have hxu := input_unit hX h.a_pos hna hx
    have hx' : VExact p.val x 0 := by simpa using hxu.jet.val
    have hxe : JExact x 0 (0 - 1) := (hxu.bound.exact hx').mono (by linarith [w_bounds p])
    rw [lossAtOpt_of_zero hfa, lossAtOpt_of_zero hfj, hfa, hfj]
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, zero_sub, lossAtC]
    set m := C.factorization p.val
    have hm1 : 1 ≤ m := p.property.factorization_pos_of_dvd h.c_pos.ne' pc
    by_cases hm3 : 3 ≤ m
    · have hlc : lossC p m = 0 := by unfold lossC; split_ifs <;> first | omega | rfl
      rw [hlc, neg_zero]
      exact at_C_ge3 (by exact_mod_cast hm3) hc hxe
    · have hm2 : m ≤ 2 := by omega
      have hp2 : p.val = 2 → m = 2 := by
        intro h2
        have hne : m ≠ 1 := by simpa [m, h2] using hC2
        omega
      exact at_C_small (q := q) hm1 hm2 hp2 hc hxe
  have hfc : C.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd pc
  rw [hfc, Nat.cast_zero, sq_sub_sq] at hc
  have hunits (hxb : JBound x 0 (-w p)) (hyb : JBound y 0 (-w p)) :
      VExact p.val (y + x) 0 ∧ VExact p.val (y - x) 0 ∧ JExact (y - x) 0 (-w p) := by
    have ht' := hyb.sub hxb
    obtain ⟨hr, ht⟩ := unit_factors hc.val (hyb.add hxb).val ht'.val
    exact ⟨hr, ht, ht'.exact ht⟩
  rw [lossAtC_of_zero hfc, sub_zero]
  by_cases pa : p.val ∣ A
  · have hfj : J.factorization p.val = 0 := coprime_fact_zero pa h.ab
    have hnj : ¬ p.val ∣ J := fun hpj => p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hpj)
    rw [lossAtOpt_of_zero hfj, hfj]
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]
    set m := A.factorization p.val
    have hm1 : 1 ≤ m := p.property.factorization_pos_of_dvd h.a_pos.ne' pa
    by_cases hm4 : 4 ≤ m
    · have ha := input_ge4 hX h.a_pos (by exact_mod_cast hm4) hx
      have hyu := input_unit hY h.b_pos hnj hy
      obtain ⟨hr, ht, ht''⟩ := hunits ha.bound hyu.bound
      have near := ha.two_div ht''
      rw [show 2 * x / (y - x) = (y + x) / (y - x) - 1 by field_simp [ht.ne]; ring] at near
      have hact := activeQ (optRate_valid hq (s := true) hm4) le_rfl
        (near.mono le_rfl (le_max_right ..)) hr ht
      have hlossA : lossAtOpt q true i A p = max 0 ((i - optRate q true m) * (m : ℝ)) := by
        simp [lossAtOpt, rawLoss, m, hm4, show m ≠ 0 by omega]
      rw [hlossA]
      refine AtQ.mono hact ?_
      have hmax : (i - optRate q true m) * (m : ℝ) ≤ max 0 ((i - optRate q true m) * (m : ℝ)) :=
        le_max_right _ _
      linarith
    · have hlossA : lossAtOpt q true i A p = i * (m : ℝ) + if m = 1 then 1 / 2 else 0 := by
        simp [lossAtOpt, rawLoss, m, hm4, show m ≠ 0 by omega]
      rw [hlossA]
      have hg : i * (m : ℝ) - (i * (m : ℝ) + if m = 1 then (1 : ℝ) / 2 else 0) =
          -(if m = 1 then (1 : ℝ) / 2 else 0) := by ring
      rw [hg]
      have hxsq := int_exact p hX h.a_pos
      rw [← hx] at hxsq
      have hysq := int_unit_exact p hY h.b_pos hnj
      rw [← hy] at hysq
      have hx0 : VExact p.val x ((m : ℝ) / 2) := by
        simpa [m] using hxsq.val.of_pow (by norm_num : 2 ≠ 0)
      have hy0 : VExact p.val y 0 := by
        simpa using hysq.val.of_pow (by norm_num : 2 ≠ 0)
      exact at_A_small (q := q) hm1 hx0 hxsq hy0 (by simpa only [sub_zero] using hysq)
  by_cases pj : p.val ∣ J
  · have hfa : A.factorization p.val = 0 := coprime_fact_zero pj h.ab.symm
    rw [lossAtOpt_of_zero hfa, hfa]
    simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero]
    set m := J.factorization p.val
    have hm1 : 1 ≤ m := p.property.factorization_pos_of_dvd h.b_pos.ne' pj
    by_cases hm4 : 4 ≤ m
    · have hb := input_ge4 hY h.b_pos (by exact_mod_cast hm4) hy
      have hxu := input_unit hX h.a_pos pa hx
      obtain ⟨hr, ht, ht''⟩ := hunits hxu.bound hb.bound
      have near : JBound ((y + x) / (y - x) - ε false) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
        change JBound ((y + x) / (y - x) - -1) _ _
        rw [show (y + x) / (y - x) - -1 = 2 * y / (y - x) by field_simp [ht.ne]; ring]
        exact (hb.two_div ht'').mono le_rfl (le_max_right ..)
      have hact := activeQ (optRate_valid hq (s := false) hm4) le_rfl near hr ht
      have hlossJ : lossAtOpt q false j J p = max 0 ((j - optRate q false m) * (m : ℝ)) := by
        simp [lossAtOpt, rawLoss, m, hm4, show m ≠ 0 by omega]
      rw [hlossJ]
      refine AtQ.mono hact ?_
      have hmax : (j - optRate q false m) * (m : ℝ) ≤ max 0 ((j - optRate q false m) * (m : ℝ)) :=
        le_max_right _ _
      linarith
    · have hlossJ : lossAtOpt q false j J p = j * (m : ℝ) + if m = 1 then 1 / 2 else 0 := by
        simp [lossAtOpt, rawLoss, m, hm4, show m ≠ 0 by omega]
      rw [hlossJ]
      have hg : j * (m : ℝ) - (j * (m : ℝ) + if m = 1 then (1 : ℝ) / 2 else 0) =
          -(if m = 1 then (1 : ℝ) / 2 else 0) := by ring
      rw [hg]
      have hxsq := int_unit_exact p hX h.a_pos pa
      rw [← hx] at hxsq
      have hysq := int_exact p hY h.b_pos
      rw [← hy] at hysq
      have hx0 : VExact p.val x 0 := by
        simpa using hxsq.val.of_pow (by norm_num : 2 ≠ 0)
      have hy0 : VExact p.val y ((m : ℝ) / 2) := by
        simpa [m] using hysq.val.of_pow (by norm_num : 2 ≠ 0)
      exact at_J_small (q := q) hm1 hx0 (by simpa only [sub_zero] using hxsq) hy0 hysq
  have hfa : A.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd pa
  have hfj : J.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd pj
  have ha := input_unit hX h.a_pos pa hx
  have hbu := input_unit hY h.b_pos pj hy
  obtain ⟨hr, ht, ht''⟩ := hunits ha.bound hbu.bound
  have near := ha.two_div ht''
  rw [show 2 * x / (y - x) = (y + x) / (y - x) - 1 by field_simp [ht.ne]; ring] at near
  norm_num at near
  have jet := near.add JExact.one.bound
  rw [sub_add_cancel] at jet
  rw [lossAtOpt_of_zero hfa, lossAtOpt_of_zero hfj, hfa, hfj]
  simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]
  have hje : JExact ((y + x) / (y - x)) (0 - 0) (0 - 0 - 0) := by
    simpa only [sub_zero] using jet.exact (by simpa using hr.div ht)
  exact inactiveQ hje hr ht (le_refl (0 : ℝ))
    le_rfl (by norm_num) (by simp) (by simpa using (w_bounds p).1)

/-- Optimal per-multiplicity global height inequality for arbitrary `q > 1` and arbitrary `i, j : ℝ`. -/
theorem degreeSixQ_of_global_opt (hg : Global Shape.Local)
    {A J C : ℕ} {q i j : ℝ}
    (h : PrimitiveSum A J C) (hC2 : C.factorization 2 ≠ 1) (hq : 1 < q) :
    i * log A + j * log J
      - primeSum (lossAtOpt q true i A)
      - primeSum (lossAtOpt q false j J)
      - primeSum (lossAtC C)
    ≤ max (logHt A J C / 3) 10 + overheadQ q := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signedQ h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X : Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y : Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelopeQ ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  let base (p : Nat.Primes) := i * A.factorization p.val + j * J.factorization p.val - hex.vd p.val
  let lA := lossAtOpt q true i A
  let lJ := lossAtOpt q false j J
  let lC := lossAtC C
  let g (p : Nat.Primes) := base p - lA p - lJ p - lC p
  have hbase : HasPrimeSum base (i * log A + j * log J - log 3 / 2) :=
    (((HasPrimeSum.factorization A).const_mul i).add
      ((HasPrimeSum.factorization J).const_mul j)).sub (HasPrimeSum.three.div_const 2)
  have hlA := lossAtOpt_fin q true i A
  have hlJ := lossAtOpt_fin q false j J
  have hlC := lossAtC_fin C
  have h1 : (fun p => base p - lA p).HasFiniteSupport := hfs_sub hbase.fin hlA
  have h2 : (fun p => base p - lA p - lJ p).HasFiniteSupport := hfs_sub h1 hlJ
  have hg_fin : g.HasFiniteSupport := hfs_sub h2 hlC
  have hg_eq : primeSum g =
      i * log A + j * log J - log 3 / 2 - primeSum lA - primeSum lJ - primeSum lC := by
    change primeSum (fun p => (base p - lA p - lJ p) - lC p) = _
    rw [primeSum_sub h2 hlC, primeSum_sub h1 hlJ, primeSum_sub hbase.fin hlA, hbase.eq]
  have hc : HasPrimeSum cap (2 / 3 * log 2) := HasPrimeSum.two.const_mul _
  let L := max (logHt A J C / 3) 10
  have hb : primeSum g ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ) * R.card / 2) + budget q) := by
    apply hg hex ω R (fun _ : Unit ↦ y + x) (fun _ ↦ y - x) q (log 2 + L) g cap hω stable avoid
      (fun _ ↦ mem) hq hg_fin hc.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (archQ h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      simp only [map_add, map_sub]
      refine ⟨fun _ ↦ g p - hex.padMin (σ y + σ x) (σ y - σ x), fun _ ↦ ?_, by simp⟩
      have hxσ : (σ x) ^ 2 = (X : PadicAlgCl p.val) := by rw [← map_pow, hx, map_intCast]
      have hyσ : (σ y) ^ 2 = (Y : PadicAlgCl p.val) := by rw [← map_pow, hy, map_intCast]
      have hloc := local_estimateQ_opt (i := i) (j := j) (p := p) h hC2 hq hX hY hd hxσ hyσ
      have heq_arg : i * A.factorization p.val + j * J.factorization p.val
          - lA p - lJ p - lC p - hex.vd p.val - hex.padMin (σ y + σ x) (σ y - σ x) =
          g p - hex.padMin (σ y + σ x) (σ y - σ x) := by
        dsimp [g, base]
        ring
      rwa [AtQ, heq_arg] at hloc
    · have : 10 ≤ L := le_max_right ..
      rw [hc.eq]
      linarith [log_pos (show (1 : ℝ) < 2 by norm_num)]
  rw [hg_eq, card, hex_delta, show (hex.n : ℝ) * ((2 : ℕ) : ℝ) / 2 = 3 by norm_num [Shape.n]] at hb
  unfold overheadQ
  linarith

/-! ## Prime-sum comparison helpers -/

lemma primeSum_le_of_pointwise {f g : Nat.Primes → ℝ}
    (hf : f.HasFiniteSupport) (hg : g.HasFiniteSupport)
    (hle : ∀ p : Nat.Primes, f p ≤ g p) : primeSum f ≤ primeSum g := by
  classical
  let S : Finset Nat.Primes := hf.toFinset ∪ hg.toFinset
  have h1 : primeSum f = ∑ p ∈ S, f p * log p.val := by
    unfold primeSum
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hf.mem_toFinset.mpr hp.1))
  have h2 : primeSum g = ∑ p ∈ S, g p * log p.val := by
    unfold primeSum
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hg.mem_toFinset.mpr hp.1))
  rw [h1, h2]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (hle p) (log_nonneg (by exact_mod_cast p.property.one_lt.le))

lemma primeSum_le_mul_log {f : Nat.Primes → ℝ} {N : ℕ} {α : ℝ}
    (hf : f.HasFiniteSupport)
    (hle : ∀ p : Nat.Primes, f p ≤ α * (N.factorization p.val : ℝ)) :
    primeSum f ≤ α * log N := by
  have hg := (HasPrimeSum.factorization N).const_mul α
  calc primeSum f ≤ primeSum (fun p => α * (N.factorization p.val : ℝ)) :=
        primeSum_le_of_pointwise hf hg.fin hle
    _ = α * log N := hg.eq

lemma lossAtOpt_zero_of_full {q i : ℝ} {s : Bool} {M N : ℕ}
    (hq : 1 < q) (hM : 4 ≤ M) (hfull : Full M N) (hi : i ≤ optRate q s M) :
    primeSum (lossAtOpt q s i N) = 0 := by
  have hzero : ∀ p : Nat.Primes, lossAtOpt q s i N p = 0 := by
    intro p
    by_cases hd : p.val ∣ N
    · have hm : M ≤ N.factorization p.val := hfull p.val p.property hd
      have hm4 : 4 ≤ N.factorization p.val := hM.trans hm
      have hr : i ≤ optRate q s (N.factorization p.val) :=
        hi.trans (optRate_mono hq hM hm)
      have hnp : (i - optRate q s (N.factorization p.val)) * (N.factorization p.val : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      simp [lossAtOpt, rawLoss, hm4, show N.factorization p.val ≠ 0 by omega, max_eq_left hnp]
    · exact lossAtOpt_of_zero (Nat.factorization_eq_zero_of_not_dvd hd)
  unfold primeSum
  simp [hzero]

lemma primeSum_lossAtC_pow_one (V : ℕ) :
    primeSum (lossAtC V) ≤ (2 / 3) * log V := by
  refine primeSum_le_mul_log (lossAtC_fin V) fun p => ?_
  unfold lossAtC lossC
  set m := V.factorization p.val
  split_ifs with h1 h2
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · positivity

lemma primeSum_lossAtC_pow_two (V : ℕ) :
    primeSum (lossAtC (V ^ 2)) ≤ (1 / 3) * log V := by
  refine primeSum_le_mul_log (lossAtC_fin (V ^ 2)) fun p => ?_
  unfold lossAtC lossC
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  set k := V.factorization p.val
  split_ifs with h1 h2
  · omega
  · have : k = 1 := by omega
    rw [this]; norm_num
  · positivity

lemma primeSum_lossAtC_pow_ge_three {V s : ℕ} (hs : 3 ≤ s) :
    primeSum (lossAtC (V ^ s)) = 0 := by
  have hzero : ∀ p : Nat.Primes, lossAtC (V ^ s) p = 0 := by
    intro p
    unfold lossAtC lossC
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hk : V.factorization p.val = 0
    · simp [hk]
    · have hge3 : 3 ≤ s * V.factorization p.val := by
        have hk1 : 1 ≤ V.factorization p.val := by omega
        calc 3 ≤ s * 1 := by omega
          _ ≤ s * V.factorization p.val := Nat.mul_le_mul_left s hk1
      split_ifs <;> first | omega | rfl
  unfold primeSum
  simp [hzero]

end Jesmanowicz.DegreeSixGlobal
