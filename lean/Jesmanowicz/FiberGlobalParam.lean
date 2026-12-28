import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Jesmanowicz.FiberParam
import OAI.NumberTheory.Beal.Cyclic.FiberGlobal
import OAI.NumberTheory.Beal.Cyclic.FiberLocal
import OAI.NumberTheory.Beal.Cyclic.Global
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.PrimitiveSum

/-!
# Global Parameterized `Fiber.four` / `Fiber.six` Theorem

Generalizes `OAI.NumberTheory.Beal.Cyclic.FiberLocal`, `FiberGlobal`, and `Rational.on_PrimSum`
from the fixed constants `F.q` (`15/8, 21/8, 31/8`) to arbitrary `q > 1` with `ValidQ F q M j`
and `expenseQ F q count`, explicitly preserving `F.minM ≤ M` (`4 ≤ M` for `Fiber.four`,
`3 ≤ M` for `Fiber.six`).

There are NO `sorry`s, NO `admit`s, and NO custom `axiom`s anywhere in this file.
-/

noncomputable section
set_option autoImplicit false

namespace Jesmanowicz.FiberGlobalParam

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Fiber
open Jesmanowicz.FiberParam

/-! ## Finite-support helpers -/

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

private lemma primeSum_sub {f g : Nat.Primes → ℝ}
    (hf : f.HasFiniteSupport) (hg : g.HasFiniteSupport) :
    primeSum (fun p => f p - g p) = primeSum f - primeSum g := by
  unfold primeSum
  simp_rw [sub_mul]
  exact finsum_sub_distrib (hasFiniteSupport_mul_log hf) (hasFiniteSupport_mul_log hg)

/-! ## Parameterized `FiberLocal` (arbitrary `q > 1`) -/

private def uQ (F : Fiber) (p : ℕ) : ℝ :=
  if F = three then 0 else if p = 2 then 1 else 0

private def offsetQ (F : Fiber) (p : ℕ) : ℝ :=
  uQ F p + F.s.wild p + F.s.vd p

@[mk_iff]
private structure SafeQ (F : Fiber) (p : ℕ) : Prop where
  u_nonneg : 0 ≤ uQ F p
  base : F.s.vd p ≤ F.loss p
  cost : F.s.wild p + uQ F p ≤ F.s.vd p + F.loss p
  vf : ∀ b, F.s.vf p b ≤ F.s.vd p
  off0 : 0 ≤ offsetQ F p
  off1 : offsetQ F p ≤ F.minM - 1
  compensate : F.cap * offsetQ F p ≤ F.loss p + F.s.vf p true + F.s.vf p F.same

private lemma safeQ (F : Fiber) (p : ℕ) : SafeQ F p := by
  rw [safeQ_iff]
  cases F <;>
    simp [uQ, offsetQ, loss, s, same, minM, cap, vf, vd, wild, Shape.n]
  all_goals split_ifs <;> first | omega | norm_num

private lemma inactiveQ {F : Fiber} {p : Nat.Primes} {q x y tax : ℝ}
    {X Y r : PadicAlgCl p.val}
    (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ F.k = X / Y) :
    F.s.Local p q r (-tax - F.loss p.val) := by
  have S := safeQ F p.val
  have hk : VExact p.val (F.k : PadicAlgCl p.val) (uQ F p.val) := by
    unfold Fiber.k uQ
    split
    · rw [Nat.cast_one]; exact .one
    · rw [Nat.cast_ofNat]; exact .two
  have vx := hx.nonneg
  have vy := hy.nonneg
  have vd := F.d_pos
  have hp : JExact (r ^ F.k) (x - y) (x - y - (tax + (x + y) / F.d)) := by
    rw [hr]
    exact JExact.div_loss (hx.rebate.mono (by gcongr; linarith))
      (hy.rebate.mono (by gcongr; linarith))
  have h := hp.of_pow hk
  rw [sub_sub _ (tax + _) _] at h
  have vu := S.u_nonneg
  refine .inactive h (by positivity) (le_min ?_ ?_)
  · linarith only [nn, S.base]
  · have abs_eq : |x - y| = x + y := by
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith only [cop, min_eq_left h]
      · rw [abs_of_nonneg (by linarith)]
        linarith only [cop, min_eq_right h]
    rw [abs_div, abs_eq, abs_of_nonneg (Nat.cast_nonneg _), div_div, Fiber.d]
    linarith only [S.cost]

private lemma validQ_min_three {F : Fiber} {q M j : ℝ} (h : ValidQ F q M j) : 3 ≤ M :=
  le_trans (by unfold Fiber.minM; split <;> norm_num) h.lower

private lemma active_scaleQ {F : Fiber} {q M j t : ℝ} (h : ValidQ F q M j) (ht : M ≤ t)
    (p : Nat.Primes) :
    ∃ g : Bool → ℝ,
      (∀ (b : Bool) (r : PadicAlgCl p.val),
        JExact (r - ε b) (t - uQ F p.val) (t - uQ F p.val - 1) →
        F.s.Local p q r (g b)) ∧
      2 * (j * t - F.loss p.val) ≤ g true + g F.same := by
  have S := safeQ F p.val
  let D := (M - 1) / M
  let O := offsetQ F p.val
  let z := t - O / D
  have hm := validQ_min_three h
  have pm : 0 < M := by linarith only [hm]
  have pd : 0 < D := div_pos (by linarith only [hm]) pm
  have leD : D ≤ 1 := (div_le_one pm).mpr (by linarith)
  have md : M * D = M - 1 := mul_div_cancel₀ _ pm.ne'
  have off : O ≤ M - 1 := S.off1.trans (by gcongr; exact h.lower)
  have pz : 0 ≤ z := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ pd]
    exact off.trans (by rw [← md]; gcongr)
  have od : O / D * D = O := div_mul_cancel₀ _ pd.ne'
  refine ⟨fun b => 2 * F.s.vf p.val b + z * unitGainQ F q M b, ?_, ?_⟩
  · intro b r hr
    have dep : t - O ≤ F.s.depth p.val b (t - uQ F p.val) := by
      unfold O offsetQ depth
      linarith only [S.vf b]
    refine Local.scaled b z D (unitGainQ F q M b) hr.bound ?_ pz pd.le leD ?_ ?_ le_rfl le_rfl
    · unfold O offsetQ at off
      linarith only [off, ht]
    · exact le_trans (sub_le_sub_left (le_div_self S.off0 pd leD) t) dep
    · unfold z
      linarith only [dep, od, md,
        mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr leD)]
  · have e : O / D * j ≤ F.cap * O := calc
      _ ≤ O / D * (F.cap * D) :=
        mul_le_mul_of_nonneg_left h.capped (div_nonneg S.off0 pd.le)
      _ = _ := by rw [mul_left_comm, od]
    have e' := e.trans S.compensate
    have tame := mul_le_mul_of_nonneg_left h.tame pz
    unfold z at *
    linarith only [tame, e']

private lemma gainQ {F : Fiber} {p : Nat.Primes} {q M j g : ℝ}
    {X Y r : PadicAlgCl p.val}
    (h : ValidQ F q M j) (inp : F.Input M j X Y g) (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p q r a ∧ F.s.Local p q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  obtain @⟨t, x, y, tax, hx, hy, cop, ht, hm, nn, le⟩ := inp
  rcases hm with h0 | hm
  · refine ⟨_, _, inactiveQ hx hy cop nn hr,
      inactiveQ hx hy cop nn ((F.mate_pow r).trans hr), ?_⟩
    rw [h0] at le
    linarith only [le]
  have ht3 := (validQ_min_three h).trans hm
  have vy : y = 0 := by
    by_cases eq : x = y
    · rwa [eq, min_self] at cop
    · have e := hx.one.val.sub_of_ne hy.one.val eq
      rw [cop] at e
      linarith only [ht3, ht.val.unique e]
  have close : JExact (r ^ F.k - 1) t (t - 1) := by
    have c := ht.div_loss hy.one
    rw [sub_div, div_self hy.one.val.ne, vy, sub_zero] at c
    rwa [hr]
  obtain ⟨G, good, total⟩ := active_scaleQ h hm p
  have enough : 2 * (g - F.loss p.val) ≤ G true + G F.same :=
    (show _ ≤ 2 * (j * t - F.loss p.val) from by linarith only [le, nn]).trans total
  unfold Fiber.k at close
  unfold uQ at good
  unfold Fiber.same at enough
  unfold Fiber.mate
  by_cases eq : F = three
  · simp only [ite_eq_left eq, pow_one] at close
    simp only [ite_eq_left eq, sub_zero] at good
    rw [decide_eq_true eq] at enough
    rw [ite_eq_left eq]
    exact ⟨_, _, good true r close, good true r close, enough⟩
  · rw [ite_eq_right eq] at close good ⊢
    rw [decide_eq_false eq] at enough
    let v := VExact.two (p := p.val)
    rcases close.peel_sq_one v (by linarith only [ht3, v.two_le])
        (by linarith only [ht3, v.two_le]) with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨_, _, good true r e,
        good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩
    · rw [add_comm (G true)] at enough
      exact ⟨_, _, good false r (by simpa [ε] using e),
        good true (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩

/-! ## Parameterized `FiberGlobal` (arbitrary `q > 1`) -/

private lemma sum_lossQ (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

private def OKQ (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

private lemma OKQ.inv {r : Qbar} (h : OKQ r) : OKQ r⁻¹ := by
  simp [OKQ, inv_eq_iff_eq_inv] at *
  exact h

private lemma avoidsQ {F : Fiber} {ι : Type} {X Y : ι → Qbar} (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : OKQ r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold Fiber.k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)

private lemma envelopeQ {F : Fiber} {ι : Type} [Fintype ι] {X Y : ι → Qbar}
    (fam : F.Family X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, OKQ r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : OKQ r := by
    obtain ⟨i, eq⟩ := (mem r).mp hr
    exact avoidsQ fam i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i, h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h | ⟨r, h, rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i, eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.map σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h | ⟨r, h, rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩

private lemma arch_powQ (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2 : ℝ) / F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), Fiber.d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

private structure RootsQ (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i) ^ F.k = X
  hb : ∀ i, (b i) ^ F.k = Y
  mate : a false / b false = F.mate (a true / b true)

private lemma rootsQ (F : Fiber) (X Y : Qbar) : Nonempty (RootsQ F X Y) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_ | _) <;> simp [mate_pow, ha]
  · unfold Fiber.mate; split <;> simp [neg_div]

private lemma localPairQ {F : Fiber} {q M j g : ℝ} (h : ValidQ F q M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : RootsQ F X Y)
    (inp : F.Input M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i)) ^ F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i)) ^ F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a, b, ha, hb, ge⟩ :=
    gainQ h inp (show (σ (rt.a true) / σ (rt.b true)) ^ F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold Fiber.mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

/-- Global parameterized `Fiber` bound for arbitrary `q > 1`. -/
theorem fiberQ_bound {F : Fiber} {ι : Type} [Fintype ι] [Nonempty ι]
    {X Y : ι → Qbar} {q M j A : ℝ} {g : Nat.Primes → ℝ}
    (global : Global Shape.Local) (h : ValidQ F q M j) (fam : F.Family X Y)
    (hg_fin : g.HasFiniteSupport)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.Input M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    primeSum g ≤ A + expenseQ F q (Fintype.card ι) := by
  let t (i : ι) := (rootsQ F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w, hw⟩ := F.s.exists_root Qbar
  obtain ⟨R, mem, card, avoid, stable⟩ := envelopeQ fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, RootsQ.ha, RootsQ.hb]
  have hloss := sum_lossQ F
  have hnet_fin : (fun p : Nat.Primes => g p - F.loss p.val).HasFiniteSupport :=
    hfs_sub hg_fin hloss.fin
  have hnet_eq : primeSum (fun p => g p - F.loss p.val) = primeSum g - F.totalLoss := by
    rw [primeSum_sub hg_fin hloss.fin, hloss.eq]
  rw [expenseQ, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← hnet_eq]
  refine (global F.s w R a b q A _ _ hw stable avoid ab h.one_lt_q
    hnet_fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_powQ, arch_powQ, ← map_pow, ← map_pow, RootsQ.ha, RootsQ.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u, inp, ge⟩ := atFinite p σ
    choose f loc total using fun i => localPairQ h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_, ab Classical.ofNonempty⟩
    gcongr
    rw [Fiber.d, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * F.k : ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]

/-! ## Exact per-prime tax and `PrimitiveSum` theorem -/

/-- Per-prime tax `max(0, 1 - v_p(N)/F.d)` for `p ∣ N` (and `0` otherwise). -/
def fiberTax (F : Fiber) (N : ℕ) (p : Nat.Primes) : ℝ :=
  if N.factorization p.val = 0 then 0
  else max 0 (1 - (N.factorization p.val : ℝ) / F.d)

lemma fiberTax_nonneg (F : Fiber) (N : ℕ) (p : Nat.Primes) : 0 ≤ fiberTax F N p := by
  unfold fiberTax
  split_ifs
  · exact le_rfl
  · exact le_max_left ..

lemma fiberTax_fin (F : Fiber) (N : ℕ) : (fiberTax F N).HasFiniteSupport :=
  hasFiniteSupport_of_fact N _ fun _ hp => by simp [fiberTax, hp]

private lemma pays_int_tax {F : Fiber} {U : ℕ} {X : ℤ} (p : Nat.Primes)
    (pos : 0 < U) (absEq : X.natAbs = U) :
    F.Pays (X : PadicAlgCl p.val) (U.factorization p.val) (fiberTax F U p) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (U.factorization p.val)
      ((U.factorization p.val : ℝ) - 1) := by
    rw [Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨Nat.cast_nonneg _, one, ?_⟩
  by_cases h0 : U.factorization p.val = 0
  · simpa [h0, fiberTax] using (JBound.intCast X).exact one.val
  · have hle : 1 ≤ fiberTax F U p + (U.factorization p.val : ℝ) / F.d := by
      simp only [fiberTax, h0, ↓reduceIte]
      linarith [le_max_right (0 : ℝ) (1 - (U.factorization p.val : ℝ) / F.d)]
    exact one.mono (sub_le_sub_left hle _)

private lemma ν_minQ {T U V : ℕ} (p : Nat.Primes) (h : PrimitiveSum T U V) :
    min (U.factorization p.val : ℝ) (V.factorization p.val : ℝ) = 0 := by
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd h.b_pos.ne' h.c_pos.ne', h.bc.gcd_eq_one]
  simp

private lemma ν_orderQ {T m : ℕ} (p : Nat.Primes) (full : Full m T) :
    (T.factorization p.val : ℝ) = 0 ∨ (m : ℝ) ≤ (T.factorization p.val : ℝ) := by
  by_cases hd : p.val ∣ T
  · exact .inr (Nat.cast_le.mpr (full _ p.property hd))
  · left; simp [Nat.factorization_eq_zero_of_not_dvd hd]

private lemma signedQ {T U V m : ℕ} (h : PrimitiveSum T U V) (full : Full m T) (hm : 2 ≤ m) :
    ∃ X Y : ℤ, X.natAbs = U ∧ Y.natAbs = V ∧ X - Y = T ∧ X ≠ -Y := by
  have ne : U ≠ V := by
    rintro rfl
    have u : U = 1 := by simpa using h.bc
    have t : T = 2 := by have := h.eqn; have := h.a_pos; omega
    rw [t] at full
    have lo := hm.trans (full 2 Nat.prime_two (dvd_refl _))
    simp [Nat.prime_two.factorization] at lo
  rcases h.eqn with e | e | e
  · exact ⟨U, -(V : ℤ), by omega⟩
  · exact ⟨U, V, by omega⟩
  · exact ⟨-(U : ℤ), -(V : ℤ), by omega⟩

/-- Main parameterized `Fiber` inequality on any primitive sum `T, U, V` with `m`-full `T`
    (`F.minM ≤ m`: `4 ≤ m` for `Fiber.four`, `3 ≤ m` for `Fiber.six`) and arbitrary `q > 1`. -/
theorem fiberQ_on_PrimSum (global : Global Shape.Local)
    {F : Fiber} {T U V m : ℕ} {q j A : ℝ}
    (h : PrimitiveSum T U V) (fT : Full m T) (good : ValidQ F q m j)
    (big : 9 ≤ A) (top : log ((U : ℝ) ^ (2 / F.d) + (V : ℝ) ^ (2 / F.d)) ≤ A) :
    j * log T - primeSum (fiberTax F U) - primeSum (fiberTax F V) ≤ A + expenseQ F q 1 := by
  have m3 : 3 ≤ m := by exact_mod_cast validQ_min_three good
  obtain ⟨X, Y, absX, absY, diff, opp⟩ := signedQ h fT (by omega)
  have fam : F.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have x : (X : Qbar) ≠ 0 := by exact_mod_cast show X ≠ 0 from by have := h.b_pos; omega
    have y : (Y : Qbar) ≠ 0 := by exact_mod_cast show Y ≠ 0 from by have := h.c_pos; omega
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast show X ≠ Y from by have := h.a_pos; omega
    exact ⟨fun _ => x, fun _ => y, fun _ => xy, fun _ _ => by exact_mod_cast opp, by simp⟩
  let gT (p : Nat.Primes) := j * (T.factorization p.val : ℝ)
  let tU := fiberTax F U
  let tV := fiberTax F V
  let g (p : Nat.Primes) := gT p - tU p - tV p
  have hgT : HasPrimeSum gT (j * log T) := (HasPrimeSum.factorization T).const_mul j
  have htU := fiberTax_fin F U
  have htV := fiberTax_fin F V
  have h1 : (fun p => gT p - tU p).HasFiniteSupport := hfs_sub hgT.fin htU
  have hg_fin : g.HasFiniteSupport := hfs_sub h1 htV
  have hg_eq : primeSum g = j * log T - primeSum tU - primeSum tV := by
    change primeSum (fun p => (gT p - tU p) - tV p) = _
    rw [primeSum_sub h1 htV, primeSum_sub hgT.fin htU, hgT.eq]
  rw [← hg_eq, ← Fintype.card_unit]
  refine fiberQ_bound global good fam hg_fin big ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY]
    exact top
  · intro p σ
    rw [map_intCast, map_intCast]
    have htaxU : 0 ≤ tU p := fiberTax_nonneg F U p
    have htaxV : 0 ≤ tV p := fiberTax_nonneg F V p
    have hpU : F.Pays (X : PadicAlgCl p.val) (U.factorization p.val) (tU p + tV p) :=
      (pays_int_tax p h.b_pos absX).mono (by linarith only [htaxV])
    have hpV : F.Pays (Y : PadicAlgCl p.val) (V.factorization p.val) (tU p + tV p) :=
      (pays_int_tax p h.c_pos absY).mono (by linarith only [htaxU])
    have inp : F.Input m j (X : PadicAlgCl p.val) Y (g p) := by
      refine .mk hpU hpV (ν_minQ p h) ?_ (ν_orderQ p fT) (by linarith only [htaxU, htaxV]) ?_
      · rw [← Int.cast_sub, diff, Int.cast_natCast, Nat.factorization_def _ p.property]
        exact .natCast h.a_pos.ne'
      · dsimp [g, gT]; linarith only []
    exact ⟨fun _ => g p, fun _ => inp, by simp⟩

end Jesmanowicz.FiberGlobalParam
