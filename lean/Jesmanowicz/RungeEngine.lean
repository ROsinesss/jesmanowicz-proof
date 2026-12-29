import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Jesmanowicz.Elementary

/-!
# Zero-Analysis Finite-Polynomial Runge Engine (Plan B, Package 2)

A 100% elementary, self-contained formalization of the finite-polynomial Runge
method over `ℚ` and `ℝ` (ZERO `ℂ`, ZERO `deriv`, ZERO `Summable`, ZERO `tsum`).

For any integer Pythagorean triple `(X, Y, W_hyp)` with `X ≥ 3` and
`X^K + Y^s = W_hyp^z` (`2 ≤ z`, `1 ≤ s < z < K < 2z`), setting
`t = X^(-1/z)`, `D = W_hyp - Y`, and `v = 2 * D * t^(2z - K)`:
1. `v ∈ [3/4, 5/4]` satisfies `G(t, v) = 0`;
2. `verifyRungeCert cert = true` verifies in exact `ℚ` arithmetic that finite
   polynomial witnesses `v_N, w_N, d_N` satisfy `G(t, v_N) = O(t^(N+1))` and
   `w_N * v_N - (1 + t^a v_N^2 / 4) = O(t^(N+1))`, and that two integer
   polynomials `P1, P2 ∈ ℤ[W_hyp, X, D]` vanish up to weight `W` and satisfy
   conditions (C3) and (C4a)–(C4b) on `[0, t0]`;
3. `runge_cert_elim` concludes `X < cert.X0` using ONLY elementary real algebra
   and standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

There are NO `sorry`s, NO `admit`s, and NO custom `axiom`s anywhere in this file.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Jesmanowicz.RungeEngine

/-! ## 1. Exact `ℚ` Horner polynomials and interval evaluation -/

/-- Executable rational absolute value. -/
def qAbs (q : ℚ) : ℚ := if 0 ≤ q then q else -q

lemma qAbs_cast (q : ℚ) : ((qAbs q : ℚ) : ℝ) = |(q : ℝ)| := by
  unfold qAbs
  by_cases h : 0 ≤ q
  · rw [ite_eq_left h, abs_of_nonneg (by exact_mod_cast h)]
  · rw [ite_eq_right h, Rat.cast_neg, abs_of_neg (by
      have : q < 0 := lt_of_not_ge h
      exact_mod_cast this)]

lemma qAbs_nonneg (q : ℚ) : 0 ≤ qAbs q := by
  unfold qAbs
  by_cases h : 0 ≤ q
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; linarith

/-- Horner evaluation of a `List ℚ` polynomial in `ℝ`. -/
def evalPoly : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) + t * evalPoly cs t

/-- Horner upper bound on `|evalPoly p t|` for `|t| ≤ t0`. -/
def evalAbsQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, t0 => qAbs c + t0 * evalAbsQ cs t0

lemma evalAbsQ_nonneg : ∀ (p : List ℚ) {t0 : ℚ}, 0 ≤ t0 → 0 ≤ evalAbsQ p t0
  | [], _, _ => le_rfl
  | c :: cs, _, ht0 => add_nonneg (qAbs_nonneg c) (mul_nonneg ht0 (evalAbsQ_nonneg cs ht0))

lemma abs_evalPoly_le : ∀ (p : List ℚ) {t : ℝ} {t0 : ℚ},
    0 ≤ t → t ≤ (t0 : ℝ) → |evalPoly p t| ≤ ((evalAbsQ p t0 : ℚ) : ℝ)
  | [], _, _, _, _ => by simp [evalPoly, evalAbsQ]
  | c :: cs, t, t0, ht0, hle => by
    have ih := abs_evalPoly_le cs ht0 hle
    have ht0R_nn : (0 : ℝ) ≤ (t0 : ℝ) := ht0.trans hle
    have ht0_nn : 0 ≤ evalAbsQ cs t0 := evalAbsQ_nonneg cs (by exact_mod_cast ht0R_nn)
    calc |evalPoly (c :: cs) t|
        = |(c : ℝ) + t * evalPoly cs t| := rfl
      _ ≤ |(c : ℝ)| + |t * evalPoly cs t| := abs_add_le _ _
      _ = |(c : ℝ)| + t * |evalPoly cs t| := by rw [abs_mul, abs_of_nonneg ht0]
      _ ≤ |(c : ℝ)| + (t0 : ℝ) * ((evalAbsQ cs t0 : ℚ) : ℝ) :=
          add_le_add le_rfl (mul_le_mul hle ih (abs_nonneg _) ht0R_nn)
      _ = ((evalAbsQ (c :: cs) t0 : ℚ) : ℝ) := by
          simp [evalAbsQ, qAbs_cast]

/-- Coefficient-wise polynomial addition. -/
def polyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

lemma evalPoly_add : ∀ (p q : List ℚ) (t : ℝ),
    evalPoly (polyAdd p q) t = evalPoly p t + evalPoly q t
  | [], q, _ => by simp [polyAdd, evalPoly]
  | a :: as, [], _ => by simp [polyAdd, evalPoly]
  | a :: as, b :: bs, t => by
    simp only [polyAdd, evalPoly, evalPoly_add as bs t, Rat.cast_add]
    ring

/-- Polynomial negation. -/
def polyNeg : List ℚ → List ℚ
  | [] => []
  | a :: as => (-a) :: polyNeg as

lemma evalPoly_neg : ∀ (p : List ℚ) (t : ℝ),
    evalPoly (polyNeg p) t = -evalPoly p t
  | [], _ => by simp [polyNeg, evalPoly]
  | a :: as, t => by
    simp only [polyNeg, evalPoly, evalPoly_neg as t, Rat.cast_neg]
    ring

/-- Polynomial subtraction. -/
def polySub (p q : List ℚ) : List ℚ := polyAdd p (polyNeg q)

lemma evalPoly_sub (p q : List ℚ) (t : ℝ) :
    evalPoly (polySub p q) t = evalPoly p t - evalPoly q t := by
  simp [polySub, evalPoly_add, evalPoly_neg, sub_eq_add_neg]

/-- Scalar multiplication of a polynomial. -/
def polyScale (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: as => (c * a) :: polyScale c as

lemma evalPoly_scale (c : ℚ) : ∀ (p : List ℚ) (t : ℝ),
    evalPoly (polyScale c p) t = (c : ℝ) * evalPoly p t
  | [], _ => by simp [polyScale, evalPoly]
  | a :: as, t => by
    simp only [polyScale, evalPoly, evalPoly_scale c as t, Rat.cast_mul]
    ring

/-- Shift polynomial by multiplying by `X^n`. -/
def polyShift : ℕ → List ℚ → List ℚ
  | 0, p => p
  | n + 1, p => 0 :: polyShift n p

lemma evalPoly_shift : ∀ (n : ℕ) (p : List ℚ) (t : ℝ),
    evalPoly (polyShift n p) t = t ^ n * evalPoly p t
  | 0, p, t => by simp [polyShift]
  | n + 1, p, t => by
    simp only [polyShift, evalPoly, evalPoly_shift n p t, Rat.cast_zero, zero_add]
    rw [pow_succ']
    ring

/-- Polynomial multiplication. -/
def polyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

lemma evalPoly_mul : ∀ (p q : List ℚ) (t : ℝ),
    evalPoly (polyMul p q) t = evalPoly p t * evalPoly q t
  | [], _, _ => by simp [polyMul, evalPoly]
  | a :: as, q, t => by
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, Rat.cast_zero, zero_add,
      evalPoly_mul as q t]
    ring

/-- Polynomial exponentiation. -/
def polyPow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

lemma evalPoly_pow (p : List ℚ) : ∀ (n : ℕ) (t : ℝ),
    evalPoly (polyPow p n) t = (evalPoly p t) ^ n
  | 0, _ => by simp [polyPow, evalPoly]
  | n + 1, t => by
    simp only [polyPow, evalPoly_mul, evalPoly_pow p n t, pow_succ']

/-- Check that the first `n` coefficients of `p` are zero. -/
def isZeroPrefix : ℕ → List ℚ → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, a :: as => (a == 0) && isZeroPrefix n as

/-- Drop the first `n` coefficients. -/
def dropPoly : ℕ → List ℚ → List ℚ
  | 0, p => p
  | _ + 1, [] => []
  | n + 1, _ :: as => dropPoly n as

private lemma dropPoly_nil : ∀ n, dropPoly n [] = []
  | 0 => rfl
  | _ + 1 => rfl

/-- Take the first `n` coefficients. -/
def takePoly : ℕ → List ℚ → List ℚ
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: as => a :: takePoly n as

lemma evalPoly_of_isZeroPrefix : ∀ (n : ℕ) (p : List ℚ) (t : ℝ),
    isZeroPrefix n p = true → evalPoly p t = t ^ n * evalPoly (dropPoly n p) t
  | 0, _, _, _ => by simp [dropPoly]
  | n + 1, [], _, _ => by simp [dropPoly, evalPoly]
  | n + 1, a :: as, t, h => by
    simp only [isZeroPrefix, Bool.and_eq_true, beq_iff_eq] at h
    have ih := evalPoly_of_isZeroPrefix n as t h.2
    simp only [evalPoly, dropPoly, h.1, Rat.cast_zero, zero_add, ih, pow_succ']
    ring

lemma evalPoly_take_add_drop : ∀ (n : ℕ) (p : List ℚ) (t : ℝ),
    evalPoly p t = evalPoly (takePoly n p) t + t ^ n * evalPoly (dropPoly n p) t
  | 0, _, _ => by simp [takePoly, dropPoly, evalPoly]
  | n + 1, [], _ => by simp [takePoly, dropPoly, evalPoly]
  | n + 1, a :: as, t => by
    have ih := evalPoly_take_add_drop n as t
    simp only [evalPoly, takePoly, dropPoly, ih, pow_succ']
    ring

/-- Get the `n`-th coefficient (0 if out of bounds). -/
def getCoeff : List ℚ → ℕ → ℚ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => getCoeff as n

lemma evalPoly_split_at : ∀ (n : ℕ) (p : List ℚ) (t : ℝ),
    isZeroPrefix n p = true →
    evalPoly p t = t ^ n * (((getCoeff p n : ℚ) : ℝ) + t * evalPoly (dropPoly (n + 1) p) t)
  | 0, [], _, _ => by simp [getCoeff, dropPoly, evalPoly]
  | 0, a :: as, _, _ => by simp [getCoeff, dropPoly, evalPoly]
  | n + 1, [], _, _ => by simp [getCoeff, dropPoly, evalPoly]
  | n + 1, a :: as, t, h => by
    simp only [isZeroPrefix, Bool.and_eq_true, beq_iff_eq] at h
    have ih := evalPoly_split_at n as t h.2
    simp only [evalPoly, getCoeff, dropPoly, h.1, Rat.cast_zero, zero_add, ih, pow_succ']
    ring

/-- Horner interval evaluation over `[a, b]` with `0 ≤ a ≤ b`. -/
def evalIvQ : List ℚ → ℚ → ℚ → ℚ × ℚ
  | [], _, _ => (0, 0)
  | c :: cs, a, b =>
    let (lo, hi) := evalIvQ cs a b
    let tlo := if 0 ≤ lo then a * lo else b * lo
    let thi := if 0 ≤ hi then b * hi else a * hi
    (c + tlo, c + thi)

lemma evalIvQ_sound : ∀ (p : List ℚ) {a b : ℚ} {t : ℝ},
    0 ≤ a → (a : ℝ) ≤ t → t ≤ (b : ℝ) →
    ((evalIvQ p a b).1 : ℝ) ≤ evalPoly p t ∧ evalPoly p t ≤ ((evalIvQ p a b).2 : ℝ)
  | [], _, _, _, _, _, _ => by simp [evalIvQ, evalPoly]
  | c :: cs, a, b, t, ha, hat, htb => by
    have ⟨hlo, hhi⟩ := evalIvQ_sound cs ha hat htb
    have ht0 : 0 ≤ t := (by exact_mod_cast ha : (0 : ℝ) ≤ (a : ℝ)).trans hat
    have hmul_lo : ((if 0 ≤ (evalIvQ cs a b).1 then a * (evalIvQ cs a b).1 else b * (evalIvQ cs a b).1 : ℚ) : ℝ)
        ≤ t * evalPoly cs t := by
      by_cases hs : 0 ≤ (evalIvQ cs a b).1
      · rw [ite_eq_left hs]
        have hsR : (0 : ℝ) ≤ ((evalIvQ cs a b).1 : ℝ) := by exact_mod_cast hs
        push_cast
        exact mul_le_mul hat hlo hsR ht0
      · rw [ite_eq_right hs]
        have hltR : ((evalIvQ cs a b).1 : ℝ) ≤ 0 := by
          have : (evalIvQ cs a b).1 < 0 := lt_of_not_ge hs
          exact_mod_cast this.le
        push_cast
        calc (b : ℝ) * ((evalIvQ cs a b).1 : ℝ)
            ≤ t * ((evalIvQ cs a b).1 : ℝ) := mul_le_mul_of_nonpos_right htb hltR
          _ ≤ t * evalPoly cs t := mul_le_mul_of_nonneg_left hlo ht0
    have hmul_hi : t * evalPoly cs t ≤
        ((if 0 ≤ (evalIvQ cs a b).2 then b * (evalIvQ cs a b).2 else a * (evalIvQ cs a b).2 : ℚ) : ℝ) := by
      by_cases hs : 0 ≤ (evalIvQ cs a b).2
      · rw [ite_eq_left hs]
        have hsR : (0 : ℝ) ≤ ((evalIvQ cs a b).2 : ℝ) := by exact_mod_cast hs
        push_cast
        by_cases he : 0 ≤ evalPoly cs t
        · exact mul_le_mul htb hhi he (ht0.trans htb)
        · calc t * evalPoly cs t
              ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_not_ge he)
            _ ≤ (b : ℝ) * ((evalIvQ cs a b).2 : ℝ) := mul_nonneg (ht0.trans htb) hsR
      · rw [ite_eq_right hs]
        have hltR : ((evalIvQ cs a b).2 : ℝ) ≤ 0 := by
          have : (evalIvQ cs a b).2 < 0 := lt_of_not_ge hs
          exact_mod_cast this.le
        push_cast
        calc t * evalPoly cs t
            ≤ t * ((evalIvQ cs a b).2 : ℝ) := mul_le_mul_of_nonneg_left hhi ht0
          _ ≤ (a : ℝ) * ((evalIvQ cs a b).2 : ℝ) := mul_le_mul_of_nonpos_right hat hltR
    simp only [evalIvQ, evalPoly]
    constructor <;> (push_cast; linarith)

/-! ## 2. Elementary `ℝ` power-difference bounds (ZERO `deriv`) -/

lemma abs_pow_sub_pow_le {M x y : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    ∀ k : ℕ, |x ^ k - y ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |x - y|
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := abs_pow_sub_pow_le hM hx hy (k + 1)
    have hsplit : x ^ (k + 2) - y ^ (k + 2) =
        x * (x ^ (k + 1) - y ^ (k + 1)) + (x - y) * y ^ (k + 1) := by ring
    have h1 : |x * (x ^ (k + 1) - y ^ (k + 1))| ≤
        M * (((k + 1 : ℕ) : ℝ) * M ^ k * |x - y|) := by
      rw [abs_mul]
      exact mul_le_mul hx ih (abs_nonneg _) hM
    have hy_pow : |y ^ (k + 1)| ≤ M ^ (k + 1) := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg y) hy (k + 1)
    have h2 : |(x - y) * y ^ (k + 1)| ≤ |x - y| * M ^ (k + 1) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hy_pow (abs_nonneg _)
    calc |x ^ (k + 2) - y ^ (k + 2)|
        ≤ |x * (x ^ (k + 1) - y ^ (k + 1))| + |(x - y) * y ^ (k + 1)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k * |x - y|) + |x - y| * M ^ (k + 1) := add_le_add h1 h2
      _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * |x - y| := by
          push_cast; ring

lemma pow_sub_pow_ge_mul_of_le {m x y : ℝ} (hm : 0 ≤ m) (hx : m ≤ x) (hxy : x ≤ y) :
    ∀ k : ℕ, (k : ℝ) * m ^ (k - 1) * (y - x) ≤ y ^ k - x ^ k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := pow_sub_pow_ge_mul_of_le hm hx hxy (k + 1)
    have hy : m ≤ y := hx.trans hxy
    have hx_pow : m ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ hm hx (k + 1)
    have hsplit : y ^ (k + 2) - x ^ (k + 2) =
        y * (y ^ (k + 1) - x ^ (k + 1)) + (y - x) * x ^ (k + 1) := by ring
    have hdiff_nn : 0 ≤ y ^ (k + 1) - x ^ (k + 1) := sub_nonneg.mpr (pow_le_pow_left₀ (hm.trans hx) hxy _)
    have h1 : m * (((k + 1 : ℕ) : ℝ) * m ^ k * (y - x)) ≤ y * (y ^ (k + 1) - x ^ (k + 1)) :=
      mul_le_mul hy ih (mul_nonneg (by positivity) (sub_nonneg.mpr hxy)) (hm.trans hy)
    have h2 : (y - x) * m ^ (k + 1) ≤ (y - x) * x ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hx_pow (sub_nonneg.mpr hxy)
    calc ((k + 2 : ℕ) : ℝ) * m ^ (k + 1) * (y - x)
        = m * (((k + 1 : ℕ) : ℝ) * m ^ k * (y - x)) + (y - x) * m ^ (k + 1) := by
          push_cast; ring
      _ ≤ y * (y ^ (k + 1) - x ^ (k + 1)) + (y - x) * x ^ (k + 1) := add_le_add h1 h2
      _ = y ^ (k + 2) - x ^ (k + 2) := hsplit.symm

lemma pow_sub_pow_ge_mul {m x y : ℝ} (hm : 0 ≤ m) (hx : m ≤ x) (hy : m ≤ y) (k : ℕ) :
    (k : ℝ) * m ^ (k - 1) * |x - y| ≤ |x ^ k - y ^ k| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_sub_comm (x ^ k) (y ^ k),
      abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hm.trans hx) hxy k))]
    exact pow_sub_pow_ge_mul_of_le hm hx hxy k
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hm.trans hy) hyx k))]
    exact pow_sub_pow_ge_mul_of_le hm hy hyx k

/-! ## 3. Exact `ℚ` witness computation and certificate checker -/

private def arrMulTrunc (A B : Array ℚ) (L : ℕ) : Array ℚ := Id.run do
  let mut res := Array.replicate L (0 : ℚ)
  for i in [:min A.size L] do
    let a := A[i]!
    if a != 0 then
      let lim := min B.size (L - i)
      for j in [:lim] do
        let b := B[j]!
        if b != 0 then
          res := res.set! (i + j) (res[i + j]! + a * b)
  return res

private def arrPowTrunc (A : Array ℚ) (e L : ℕ) : Array ℚ := Id.run do
  let mut res := (Array.replicate L (0 : ℚ)).set! 0 1
  let mut base := A
  let mut exp := e
  for _ in [:e + 1] do
    if exp > 0 then
      if exp % 2 == 1 then
        res := arrMulTrunc res base L
      exp := exp / 2
      if exp > 0 then
        base := arrMulTrunc base base L
  return res

private def arrShiftTrunc (A : Array ℚ) (sh L : ℕ) : Array ℚ := Id.run do
  let mut res := Array.replicate L (0 : ℚ)
  if sh < L then
    let lim := min A.size (L - sh)
    for i in [:lim] do
      res := res.set! (i + sh) A[i]!
  return res

private def arrAdd (A B : Array ℚ) (sgn : ℚ) (L : ℕ) : Array ℚ := Id.run do
  let mut res := Array.replicate L (0 : ℚ)
  for i in [:L] do
    let a := if i < A.size then A[i]! else 0
    let b := if i < B.size then B[i]! else 0
    res := res.set! i (a + sgn * b)
  return res

private def computeVArr (K z s L : ℕ) : Array ℚ := Id.run do
  let aExp := 2 * (K - z)
  let bExp := K * (z - s)
  let mut v : Array ℚ := #[1]
  let mut cur : ℕ := 1
  let mut done : Bool := false
  for _ in [:L] do
    if !done && cur < L then
      let nxt := min L (2 * cur)
      let mut vp := Array.replicate nxt (0 : ℚ)
      for i in [:v.size] do
        vp := vp.set! i v[i]!
      let v2 := arrMulTrunc vp vp nxt
      let tv2 := (arrShiftTrunc v2 aExp nxt).map (· * (1 / 4 : ℚ))
      let one := (Array.replicate nxt (0 : ℚ)).set! 0 1
      let t1 := arrPowTrunc (arrAdd one tv2 1 nxt) z nxt
      let t2 := arrPowTrunc vp z nxt
      let t3 :=
        if bExp < nxt then
          arrMulTrunc (arrShiftTrunc (arrPowTrunc vp (z - s) nxt) bExp nxt)
            (arrPowTrunc (arrAdd one tv2 (-1) nxt) s nxt) nxt
        else Array.replicate nxt (0 : ℚ)
      let G := arrAdd (arrAdd t1 t2 (-1) nxt) t3 (-1) nxt
      let dp := nxt - cur
      let vd := vp.extract 0 dp
      let tv2d := (arrShiftTrunc (arrMulTrunc vd vd dp) aExp dp).map (· * (1 / 4 : ℚ))
      let oned := (Array.replicate dp (0 : ℚ)).set! 0 1
      let gv1 := arrMulTrunc (arrPowTrunc (arrAdd oned tv2d 1 dp) (z - 1) dp)
        (arrShiftTrunc (vd.map (· * ((z : ℚ) / 2))) aExp dp) dp
      let gv2 := (arrPowTrunc vd (z - 1) dp).map (· * (z : ℚ))
      let mut Gv := arrAdd gv1 gv2 (-1) dp
      if bExp < dp then
        let g3a := arrShiftTrunc
          (arrMulTrunc ((arrPowTrunc vd (z - s - 1) dp).map (· * ((z - s : ℕ) : ℚ)))
            (arrPowTrunc (arrAdd oned tv2d (-1) dp) s dp) dp) bExp dp
        let g3b := arrShiftTrunc
          (arrMulTrunc ((arrPowTrunc vd (z - s + 1) dp).map (· * ((s : ℚ) / 2)))
            (arrPowTrunc (arrAdd oned tv2d (-1) dp) (s - 1) dp) dp) (bExp + aExp) dp
        Gv := arrAdd Gv (arrAdd g3a g3b (-1) dp) (-1) dp
      let g0 := Gv[0]!
      if g0 == 0 then
        done := true
      else
        let inv0 := 1 / g0
        let mut delta := Array.replicate dp (0 : ℚ)
        for k in [:dp] do
          let mut val := G[cur + k]!
          for j in [1:k + 1] do
            let gj := Gv[j]!
            if gj != 0 then
              val := val - gj * delta[k - j]!
          delta := delta.set! k (val * inv0)
        let mut vn := Array.replicate nxt (0 : ℚ)
        for i in [:cur] do
          vn := vn.set! i vp[i]!
        for k in [:dp] do
          vn := vn.set! (cur + k) (vp[cur + k]! - delta[k]!)
        v := vn
        cur := nxt
  return v

/-- Witness polynomial `v_N(t)` computed by Newton iteration over `ℚ`.
    No lemmas are needed about this function: `verifyRungeCert` explicitly verifies
    every required identity on the returned polynomial! -/
def computeVSeries (K z s L : ℕ) : List ℚ :=
  (computeVArr K z s L).toList

/-- Witness polynomial `w_N(t)` satisfying `w_N * v_N ≡ 1 + t^a * v_N^2 / 4 (mod t^L)`. -/
def computeWSeries (v : List ℚ) (aExp L : ℕ) : List ℚ := Id.run do
  let va := v.toArray
  let v2 := arrMulTrunc va va L
  let mut num := (Array.replicate L (0 : ℚ)).set! 0 1
  if aExp < L then
    for k in [:L - aExp] do
      num := num.set! (k + aExp) (num[k + aExp]! + v2[k]! * (1 / 4 : ℚ))
  let v0 := va[0]!
  if v0 == 0 then return []
  let inv0 := 1 / v0
  let mut w := Array.replicate L (0 : ℚ)
  for k in [:L] do
    let mut s := num[k]!
    let lim := min (k + 1) va.size
    for j in [1:lim] do
      let vj := va[j]!
      if vj != 0 then
        s := s - vj * w[k - j]!
    w := w.set! k (s * inv0)
  return w.toList

/-- A compact exact-`ℚ` finite-polynomial Runge certificate.
    Each term in `p1Terms`/`p2Terms` is `(coef, ma, mb, mc)` with `ma = 0 ∨ mc = 0`. -/
structure RungeCert where
  K : ℕ
  z : ℕ
  s : ℕ
  W : ℕ
  R : ℕ
  X0 : ℕ
  r1 : ℕ
  t0 : ℚ
  t1 : ℚ
  ivs : List (ℚ × ℚ)
  p1Terms : List (ℤ × ℕ × ℕ × ℕ)
  p2Terms : List (ℤ × ℕ × ℕ × ℕ)

/-- Evaluate a sparse polynomial `P(W_hyp, X, D)` in `ℤ`. -/
def evalTermsInt : List (ℤ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℤ
  | [], _, _, _ => 0
  | (coef, ma, mb, mc) :: ts, W_hyp, X, D =>
    coef * (W_hyp : ℤ) ^ ma * (X : ℤ) ^ mb * (D : ℤ) ^ mc + evalTermsInt ts W_hyp X D

/-- Check that every term satisfies `K*ma + z*mb + step_d*mc ≤ W` and `ma = 0 ∨ mc = 0`. -/
def checkTermsValid (W K z stepD : ℕ) : List (ℤ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, ma, mb, mc) :: ts =>
    decide (K * ma + z * mb + stepD * mc ≤ W ∧ (ma = 0 ∨ mc = 0)) &&
    checkTermsValid W K z stepD ts

/-- Build `Q_P(t) = ∑ coef * t^(W - (K*ma + z*mb + stepD*mc)) * w_cs^ma * d_cs^mc`. -/
def buildQPoly (W K z stepD : ℕ) (wCs dCs : List ℚ) : List (ℤ × ℕ × ℕ × ℕ) → List ℚ
  | [] => []
  | (coef, ma, mb, mc) :: ts =>
    let eWt := K * ma + z * mb + stepD * mc
    let base := if 0 < ma then polyPow wCs ma else polyPow dCs mc
    polyAdd (polyShift (W - eWt) (polyScale (coef : ℚ) base))
      (buildQPoly W K z stepD wCs dCs ts)

/-- Build the Lipschitz error multiplier `LP_err` for `|Q_P(t, w_sol, d_sol) - Q_P(t, w_N, d_N)|`. -/
def buildLPErr (W K z stepD : ℕ) (t0 wBd dBd ew ed : ℚ) : List (ℤ × ℕ × ℕ × ℕ) → ℚ
  | [] => 0
  | (coef, ma, mb, mc) :: ts =>
    let eWt := K * ma + z * mb + stepD * mc
    let termErr :=
      if 0 < ma then qAbs (coef : ℚ) * t0 ^ (W - eWt) * (ma : ℚ) * wBd ^ (ma - 1) * ew
      else if 0 < mc then qAbs (coef : ℚ) * t0 ^ (W - eWt) * (mc : ℚ) * dBd ^ (mc - 1) * ed
      else 0
    termErr + buildLPErr W K z stepD t0 wBd dBd ew ed ts

/-- Check that `ivs` contiguously covers `[cur, t0]` and every subinterval excludes `0`
    in either `c1 ± B1 * b^R` or `c2 ± B2 * b^R`. -/
def checkIvsCover' (c1 c2 : List ℚ) (B1 B2 : ℚ) (R : ℕ) (t0 : ℚ) : ℚ → List (ℚ × ℚ) → Bool
  | cur, [] => decide (t0 ≤ cur)
  | cur, (a, b) :: rest =>
    let (lo1, hi1) := evalIvQ c1 a b
    let (lo2, hi2) := evalIvQ c2 a b
    let e1 := B1 * b ^ R
    let e2 := B2 * b ^ R
    let excl1 := decide (0 < lo1 - e1 ∨ hi1 + e1 < 0)
    let excl2 := decide (0 < lo2 - e2 ∨ hi2 + e2 < 0)
    decide (0 ≤ a ∧ a ≤ cur ∧ a ≤ b ∧ b ≤ t0) && (excl1 || excl2) &&
    checkIvsCover' c1 c2 B1 B2 R t0 b rest

/-- Exact `ℚ` verifier for a `RungeCert` (uses fixed `dv = 1/4`, `N = W + R`, `L = N + 1`). -/
def verifyRungeCert (cert : RungeCert) : Bool :=
  let K := cert.K
  let z := cert.z
  let s := cert.s
  let W := cert.W
  let R := cert.R
  let t0 := cert.t0
  let t1 := cert.t1
  if decide (2 ≤ z ∧ 1 ≤ s ∧ s < z ∧ z < K ∧ K < 2 * z ∧ 1 ≤ W ∧ 1 ≤ R ∧ 1 ≤ cert.X0 ∧
      1 ≤ cert.r1 ∧ cert.r1 ≤ R ∧ 0 < t1 ∧ t1 ≤ t0 ∧ t0 < 1) then
    let aExp := 2 * (K - z)
    let bExp := K * (z - s)
    let stepD := 2 * z - K
    let N := W + R
    let L := N + 1
    let dv : ℚ := 1 / 4
    let vMax : ℚ := 5 / 4
    let vMin : ℚ := 3 / 4
    let qBd : ℚ := (1 / 4 : ℚ) * t0 ^ aExp * vMax ^ 2
    let hParam := decide ((cert.X0 : ℚ) * t0 ^ z ≥ 1 ∧
      qBd ≤ dv ∧
      vMin ^ z + t0 ^ bExp * vMin ^ (z - s) ≤ 1)
    let vCs := computeVSeries K z s L
    let wCs := computeWSeries vCs aExp L
    let dCs := polyScale (1 / 2 : ℚ) vCs
    let hV0 := match vCs with
      | c0 :: cs => decide (c0 = 1) && decide (evalAbsQ cs t0 * t0 ≤ dv)
      | [] => false
    let tv2Poly := polyShift aExp (polyScale (1 / 4 : ℚ) (polyMul vCs vCs))
    let gRes := polySub (polySub (polyPow (polyAdd [1] tv2Poly) z) (polyPow vCs z))
      (polyMul (polyShift bExp (polyPow vCs (z - s))) (polyPow (polySub [1] tv2Poly) s))
    let wRes := polySub (polyAdd [1] tv2Poly) (polyMul wCs vCs)
    let hZero := isZeroPrefix (N + 1) gRes && isZeroPrefix (N + 1) wRes
    let epsG := evalAbsQ (dropPoly (N + 1) gRes) t0
    let dE1 : ℚ := (z : ℚ) * (1 + qBd) ^ (z - 1) * ((1 / 2 : ℚ) * t0 ^ aExp * vMax)
    let dE2 : ℚ := t0 ^ bExp * (
      ((z - s : ℕ) : ℚ) * vMax ^ (z - s - 1) * (1 + qBd) ^ s +
      vMax ^ (z - s) * (s : ℚ) * (1 + qBd) ^ (s - 1) * ((1 / 2 : ℚ) * t0 ^ aExp * vMax))
    let cLip : ℚ := (z : ℚ) * vMin ^ (z - 1) - (dE1 + dE2)
    let ev := if 0 < cLip then epsG / cLip else 0
    let wTail := evalAbsQ (dropPoly (N + 1) wRes) t0
    let wNBd := evalAbsQ wCs t0
    let wBd := max ((1 + qBd) / vMin) wNBd
    let dBd := max (vMax / 2) (evalAbsQ dCs t0)
    let ew := (wTail + ((1 / 2 : ℚ) * t0 ^ aExp * vMax + wNBd) * ev) / vMin
    let ed := ev / 2
    let Q1 := buildQPoly W K z stepD wCs dCs cert.p1Terms
    let Q2 := buildQPoly W K z stepD wCs dCs cert.p2Terms
    let hTerms := checkTermsValid W K z stepD cert.p1Terms &&
      checkTermsValid W K z stepD cert.p2Terms &&
      isZeroPrefix (W + 1) Q1 && isZeroPrefix (W + 1) Q2
    let c1Poly := takePoly R (dropPoly (W + 1) Q1)
    let c2Poly := takePoly R (dropPoly (W + 1) Q2)
    let B1 := evalAbsQ (dropPoly (W + R + 1) Q1) t0 + buildLPErr W K z stepD t0 wBd dBd ew ed cert.p1Terms
    let B2 := evalAbsQ (dropPoly (W + R + 1) Q2) t0 + buildLPErr W K z stepD t0 wBd dBd ew ed cert.p2Terms
    let hC3 := decide (0 < cLip ∧ t0 * evalAbsQ c1Poly t0 + B1 * t0 ^ (R + 1) < 1 ∧
      t0 * evalAbsQ c2Poly t0 + B2 * t0 ^ (R + 1) < 1)
    let r1_0 := cert.r1 - 1
    let leadQ := getCoeff c1Poly r1_0
    let rest1 := dropPoly (r1_0 + 1) c1Poly
    let hC4a := isZeroPrefix r1_0 c1Poly &&
      decide (t1 * evalAbsQ rest1 t1 + B1 * t1 ^ (R - r1_0) < qAbs leadQ)
    let hC4b := checkIvsCover' c1Poly c2Poly B1 B2 R t0 t1 cert.ivs
    hParam && hV0 && hZero && hTerms && hC3 && hC4a && hC4b
  else false

/-! ## 4. Soundness proof of `verifyRungeCert` -/

private lemma checkIvsCover'_sound_lt (c1 c2 : List ℚ) (B1 B2 : ℚ) (R : ℕ) (t0 : ℚ)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) :
    ∀ (ivs : List (ℚ × ℚ)) (cur : ℚ) {t : ℝ},
      checkIvsCover' c1 c2 B1 B2 R t0 cur ivs = true →
      (cur : ℝ) < t → t ≤ (t0 : ℝ) →
      |evalPoly c1 t| ≤ (B1 : ℝ) * t ^ R →
      |evalPoly c2 t| ≤ (B2 : ℝ) * t ^ R → False
  | [], cur, t, h, hcur, htb, _, _ => by
    simp only [checkIvsCover', decide_eq_true_eq] at h
    have : (t0 : ℝ) ≤ (cur : ℝ) := by exact_mod_cast h
    linarith
  | (a, b) :: rest, cur, t, h, hcur, htb, h1, h2 => by
    simp only [checkIvsCover', Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha0, hacur, hab, hb0⟩, hexcl⟩, hrest⟩ := h
    by_cases htb' : t ≤ (b : ℝ)
    · have hat : (a : ℝ) ≤ t := (by exact_mod_cast hacur : (a : ℝ) ≤ (cur : ℝ)).trans hcur.le
      have hpow_le : t ^ R ≤ (b : ℝ) ^ R :=
        pow_le_pow_left₀ ((by exact_mod_cast ha0 : (0 : ℝ) ≤ a).trans hat) htb' R
      rcases hexcl with hx1 | hx2
      · have ⟨hlo, hhi⟩ := evalIvQ_sound c1 ha0 hat htb'
        have hbd := abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left hpow_le (by exact_mod_cast hB1)))
        rcases hx1 with hpos | hneg
        · have : (0 : ℝ) < ((evalIvQ c1 a b).1 : ℝ) - (B1 : ℝ) * (b : ℝ) ^ R := by exact_mod_cast hpos
          linarith
        · have : ((evalIvQ c1 a b).2 : ℝ) + (B1 : ℝ) * (b : ℝ) ^ R < 0 := by exact_mod_cast hneg
          linarith
      · have ⟨hlo, hhi⟩ := evalIvQ_sound c2 ha0 hat htb'
        have hbd := abs_le.mp (h2.trans (mul_le_mul_of_nonneg_left hpow_le (by exact_mod_cast hB2)))
        rcases hx2 with hpos | hneg
        · have : (0 : ℝ) < ((evalIvQ c2 a b).1 : ℝ) - (B2 : ℝ) * (b : ℝ) ^ R := by exact_mod_cast hpos
          linarith
        · have : ((evalIvQ c2 a b).2 : ℝ) + (B2 : ℝ) * (b : ℝ) ^ R < 0 := by exact_mod_cast hneg
          linarith
    · push Not at htb'
      exact checkIvsCover'_sound_lt c1 c2 B1 B2 R t0 hB1 hB2 rest b hrest htb' htb h1 h2

private lemma buildLPErr_nonneg (W K z stepD : ℕ) {t0 wBd dBd ew ed : ℚ}
    (ht0 : 0 ≤ t0) (hw : 0 ≤ wBd) (hd : 0 ≤ dBd) (hew : 0 ≤ ew) (hed : 0 ≤ ed) :
    ∀ terms : List (ℤ × ℕ × ℕ × ℕ), 0 ≤ buildLPErr W K z stepD t0 wBd dBd ew ed terms
  | [] => le_rfl
  | (coef, ma, mb, mc) :: ts => by
    have ih := buildLPErr_nonneg W K z stepD ht0 hw hd hew hed ts
    simp only [buildLPErr]
    apply add_nonneg _ ih
    by_cases hma : 0 < ma
    · rw [ite_eq_left hma]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (qAbs_nonneg _) (pow_nonneg ht0 _))
        (by exact_mod_cast Nat.zero_le ma)) (pow_nonneg hw _)) hew
    · rw [ite_eq_right hma]
      by_cases hmc : 0 < mc
      · rw [ite_eq_left hmc]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (qAbs_nonneg _) (pow_nonneg ht0 _))
          (by exact_mod_cast Nat.zero_le mc)) (pow_nonneg hd _)) hed
      · rw [ite_eq_right hmc]

private lemma evalTermsInt_approx (W K z stepD N : ℕ)
    (wCs dCs : List ℚ) {t wSol dSol : ℝ} {t0 wBd dBd ew ed : ℚ}
    {W_hyp X D : ℕ}
    (ht_pos : 0 < t) (ht_le : t ≤ (t0 : ℝ)) (ht0_le1 : (t0 : ℝ) ≤ 1)
    (hX_eq : (X : ℝ) * t ^ z = 1)
    (hW_eq : (W_hyp : ℝ) * t ^ K = wSol)
    (hD_eq : (D : ℝ) * t ^ stepD = dSol)
    (hw_bd : |wSol| ≤ (wBd : ℝ)) (hwN_bd : |evalPoly wCs t| ≤ (wBd : ℝ))
    (hd_bd : |dSol| ≤ (dBd : ℝ)) (hdN_bd : |evalPoly dCs t| ≤ (dBd : ℝ))
    (hw_err : |wSol - evalPoly wCs t| ≤ (ew : ℝ) * t ^ (N + 1))
    (hd_err : |dSol - evalPoly dCs t| ≤ (ed : ℝ) * t ^ (N + 1))
    (hwBd_nn : 0 ≤ wBd) (hdBd_nn : 0 ≤ dBd) :
    ∀ terms : List (ℤ × ℕ × ℕ × ℕ),
      checkTermsValid W K z stepD terms = true →
      |t ^ W * (evalTermsInt terms W_hyp X D : ℝ) -
        evalPoly (buildQPoly W K z stepD wCs dCs terms) t| ≤
      ((buildLPErr W K z stepD t0 wBd dBd ew ed terms : ℚ) : ℝ) * t ^ (N + 1)
  | [], _ => by simp [evalTermsInt, buildQPoly, buildLPErr, evalPoly]
  | (coef, ma, mb, mc) :: ts, hvalid => by
    simp only [checkTermsValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨heWt, hdisj⟩, hts⟩ := hvalid
    have ih := evalTermsInt_approx W K z stepD N wCs dCs ht_pos ht_le ht0_le1
      hX_eq hW_eq hD_eq hw_bd hwN_bd hd_bd hdN_bd hw_err hd_err hwBd_nn hdBd_nn ts hts
    set eWt := K * ma + z * mb + stepD * mc
    have ht_pow_le : t ^ (W - eWt) ≤ (t0 : ℝ) ^ (W - eWt) :=
      pow_le_pow_left₀ ht_pos.le ht_le (W - eWt)
    have hsplit_t : t ^ W = t ^ (W - eWt) * (t ^ K) ^ ma * (t ^ z) ^ mb * (t ^ stepD) ^ mc := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      dsimp [eWt]; omega
    have hterm_eq : t ^ W * ((coef : ℝ) * (W_hyp : ℝ) ^ ma * (X : ℝ) ^ mb * (D : ℝ) ^ mc) =
        (coef : ℝ) * t ^ (W - eWt) * wSol ^ ma * dSol ^ mc := by
      calc t ^ W * ((coef : ℝ) * (W_hyp : ℝ) ^ ma * (X : ℝ) ^ mb * (D : ℝ) ^ mc)
          = (coef : ℝ) * t ^ (W - eWt) * ((W_hyp : ℝ) * t ^ K) ^ ma *
              ((X : ℝ) * t ^ z) ^ mb * ((D : ℝ) * t ^ stepD) ^ mc := by
            rw [hsplit_t, mul_pow, mul_pow, mul_pow]; ring
        _ = (coef : ℝ) * t ^ (W - eWt) * wSol ^ ma * dSol ^ mc := by
            rw [hW_eq, hX_eq, hD_eq, one_pow, mul_one]
    have hhead : |t ^ W * ((coef : ℝ) * (W_hyp : ℝ) ^ ma * (X : ℝ) ^ mb * (D : ℝ) ^ mc) -
        evalPoly (polyShift (W - eWt) (polyScale (coef : ℚ)
          (if 0 < ma then polyPow wCs ma else polyPow dCs mc))) t| ≤
        ((if 0 < ma then qAbs (coef : ℚ) * t0 ^ (W - eWt) * (ma : ℚ) * wBd ^ (ma - 1) * ew
          else if 0 < mc then qAbs (coef : ℚ) * t0 ^ (W - eWt) * (mc : ℚ) * dBd ^ (mc - 1) * ed
          else 0 : ℚ) : ℝ) * t ^ (N + 1) := by
      rw [hterm_eq, evalPoly_shift, evalPoly_scale, Rat.cast_intCast]
      have ht_pow : t ^ (W - eWt) ≤ (t0 : ℝ) ^ (W - eWt) :=
        pow_le_pow_left₀ ht_pos.le ht_le_t0 _
      have hmul1 : |(coef : ℝ)| * t ^ (W - eWt) ≤ |(coef : ℝ)| * (t0 : ℝ) ^ (W - eWt) :=
        mul_le_mul_of_nonneg_left ht_pow (abs_nonneg _)
      by_cases hma : 0 < ma
      · have hmc0 : mc = 0 := hdisj.resolve_left (by omega)
        subst hmc0
        rw [ite_eq_left hma, ite_eq_left hma, evalPoly_pow]
        simp only [pow_zero, mul_one]
        have hdiff : |(coef : ℝ) * t ^ (W - eWt) * wSol ^ ma -
            t ^ (W - eWt) * ((coef : ℝ) * (evalPoly wCs t) ^ ma)| =
            |(coef : ℝ)| * t ^ (W - eWt) * |wSol ^ ma - (evalPoly wCs t) ^ ma| := by
          have : (coef : ℝ) * t ^ (W - eWt) * wSol ^ ma -
              t ^ (W - eWt) * ((coef : ℝ) * (evalPoly wCs t) ^ ma) =
              (coef : ℝ) * t ^ (W - eWt) * (wSol ^ ma - (evalPoly wCs t) ^ ma) := by ring
          rw [this, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le _)]
        rw [hdiff]
        have hpow := (abs_pow_sub_pow_le (by exact_mod_cast hwBd_nn) hw_bd hwN_bd ma).trans
          (mul_le_mul_of_nonneg_left hw_err (by positivity))
        calc |(coef : ℝ)| * t ^ (W - eWt) * |wSol ^ ma - (evalPoly wCs t) ^ ma|
            ≤ |(coef : ℝ)| * (t0 : ℝ) ^ (W - eWt) *
                ((ma : ℝ) * (wBd : ℝ) ^ (ma - 1) * ((ew : ℝ) * t ^ (N + 1))) :=
              mul_le_mul hmul1 hpow (abs_nonneg _)
                (mul_nonneg (abs_nonneg _) (pow_nonneg (ht_pos.le.trans ht_le_t0) _))
          _ = ((qAbs (coef : ℚ) * t0 ^ (W - eWt) * (ma : ℚ) * wBd ^ (ma - 1) * ew : ℚ) : ℝ) *
                t ^ (N + 1) := by
              simp [qAbs_cast]; ring
      · have hma0 : ma = 0 := by omega
        subst hma0
        rw [ite_eq_right hma, ite_eq_right hma, evalPoly_pow]
        simp only [pow_zero, mul_one]
        by_cases hmc : 0 < mc
        · rw [ite_eq_left hmc]
          have hdiff : |(coef : ℝ) * t ^ (W - eWt) * dSol ^ mc -
              t ^ (W - eWt) * ((coef : ℝ) * (evalPoly dCs t) ^ mc)| =
              |(coef : ℝ)| * t ^ (W - eWt) * |dSol ^ mc - (evalPoly dCs t) ^ mc| := by
            have : (coef : ℝ) * t ^ (W - eWt) * dSol ^ mc -
                t ^ (W - eWt) * ((coef : ℝ) * (evalPoly dCs t) ^ mc) =
                (coef : ℝ) * t ^ (W - eWt) * (dSol ^ mc - (evalPoly dCs t) ^ mc) := by ring
            rw [this, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le _)]
          rw [hdiff]
          have hpow := (abs_pow_sub_pow_le (by exact_mod_cast hdBd_nn) hd_bd hdN_bd mc).trans
            (mul_le_mul_of_nonneg_left hd_err (by positivity))
          calc |(coef : ℝ)| * t ^ (W - eWt) * |dSol ^ mc - (evalPoly dCs t) ^ mc|
              ≤ |(coef : ℝ)| * (t0 : ℝ) ^ (W - eWt) *
                  ((mc : ℝ) * (dBd : ℝ) ^ (mc - 1) * ((ed : ℝ) * t ^ (N + 1))) :=
                mul_le_mul hmul1 hpow (abs_nonneg _)
                  (mul_nonneg (abs_nonneg _) (pow_nonneg (ht_pos.le.trans ht_le_t0) _))
            _ = ((qAbs (coef : ℚ) * t0 ^ (W - eWt) * (mc : ℚ) * dBd ^ (mc - 1) * ed : ℚ) : ℝ) *
                  t ^ (N + 1) := by
                simp [qAbs_cast]; ring
        · have hmc0 : mc = 0 := by omega
          subst hmc0
          rw [ite_eq_right hmc]
          simp [mul_comm]
    simp only [evalTermsInt, buildQPoly, buildLPErr, evalPoly_add, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast]
    have hrearr :
        t ^ W * ((coef : ℝ) * (W_hyp : ℝ) ^ ma * (X : ℝ) ^ mb * (D : ℝ) ^ mc +
            (evalTermsInt ts W_hyp X D : ℝ)) -
          (evalPoly (polyShift (W - eWt) (polyScale (coef : ℚ)
              (if 0 < ma then polyPow wCs ma else polyPow dCs mc))) t +
            evalPoly (buildQPoly W K z stepD wCs dCs ts) t) =
        (t ^ W * ((coef : ℝ) * (W_hyp : ℝ) ^ ma * (X : ℝ) ^ mb * (D : ℝ) ^ mc) -
          evalPoly (polyShift (W - eWt) (polyScale (coef : ℚ)
            (if 0 < ma then polyPow wCs ma else polyPow dCs mc))) t) +
        (t ^ W * (evalTermsInt ts W_hyp X D : ℝ) -
          evalPoly (buildQPoly W K z stepD wCs dCs ts) t) := by ring
    rw [hrearr]
    calc _ ≤ |t ^ W * ((coef : ℝ) * (W_hyp : ℝ) ^ ma * (X : ℝ) ^ mb * (D : ℝ) ^ mc) -
                evalPoly (polyShift (W - eWt) (polyScale (coef : ℚ)
                  (if 0 < ma then polyPow wCs ma else polyPow dCs mc))) t| +
              |t ^ W * (evalTermsInt ts W_hyp X D : ℝ) -
                evalPoly (buildQPoly W K z stepD wCs dCs ts) t| := abs_add_le _ _
      _ ≤ _ := by push_cast; linarith

/-- **Main Runge Soundness Theorem (100% elementary, zero `ℂ`/`deriv`/`Summable`)**:
    Any verified `RungeCert` proves `X < cert.X0` for all positive integer Pythagorean
    triples `(X, Y, W_hyp)` with `X ≥ 3` satisfying `X^K + Y^s = W_hyp^z`. -/
theorem runge_cert_elim (cert : RungeCert)
    (hver : verifyRungeCert cert = true)
    {X Y W_hyp : ℕ} (hX : 3 ≤ X) (hY : 0 < Y) (hW : 0 < W_hyp)
    (hpyth : X ^ 2 + Y ^ 2 = W_hyp ^ 2)
    (heq : X ^ cert.K + Y ^ cert.s = W_hyp ^ cert.z) :
    X < cert.X0 := by
  by_contra hge
  push Not at hge
  -- Unpack `verifyRungeCert cert = true`
  unfold verifyRungeCert at hver
  by_cases hpre : 2 ≤ cert.z ∧ 1 ≤ cert.s ∧ cert.s < cert.z ∧ cert.z < cert.K ∧
      cert.K < 2 * cert.z ∧ 1 ≤ cert.W ∧ 1 ≤ cert.R ∧ 1 ≤ cert.X0 ∧
      1 ≤ cert.r1 ∧ cert.r1 ≤ cert.R ∧ 0 < cert.t1 ∧ cert.t1 ≤ cert.t0 ∧ cert.t0 < 1
  · rw [ite_eq_left (by simp [hpre])] at hver
    obtain ⟨hz2, hs1, hsz, hKz, hK2z, hW1, hR1, hX01, hr1_1, hr1_R, ht1_pos, ht1_le_t0, ht0_lt1⟩ := hpre
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
    obtain ⟨⟨⟨⟨⟨⟨hParam, hV0⟩, hZero⟩, hTerms⟩, hC3⟩, hC4a⟩, hC4b⟩ := hver
    obtain ⟨hX0t0, hqBd_le, hvMin_le⟩ := hParam
    obtain ⟨hZeroG, hZeroW⟩ := hZero
    obtain ⟨⟨⟨hT1v, hT2v⟩, hQ1z⟩, hQ2z⟩ := hTerms
    obtain ⟨hcLip_pos, hC3_1, hC3_2⟩ := hC3
    obtain ⟨hC4a_z, hC4a_ineq⟩ := hC4a
    simp only [ite_eq_left hcLip_pos] at hC3_1 hC3_2 hC4a_ineq hC4b
    -- Name local parameters
    let K := cert.K
    let z := cert.z
    let s := cert.s
    let W := cert.W
    let R := cert.R
    let t0 := cert.t0
    let t1 := cert.t1
    let aExp := 2 * (K - z)
    let bExp := K * (z - s)
    let stepD := 2 * z - K
    let N := W + R
    let L := N + 1
    let vCs := computeVSeries K z s L
    let wCs := computeWSeries vCs aExp L
    let dCs := polyScale (1 / 2 : ℚ) vCs
    let qBd : ℚ := (1 / 4 : ℚ) * t0 ^ aExp * (5 / 4 : ℚ) ^ 2
    let tv2Poly := polyShift aExp (polyScale (1 / 4 : ℚ) (polyMul vCs vCs))
    let gRes := polySub (polySub (polyPow (polyAdd [1] tv2Poly) z) (polyPow vCs z))
      (polyMul (polyShift bExp (polyPow vCs (z - s))) (polyPow (polySub [1] tv2Poly) s))
    let wRes := polySub (polyAdd [1] tv2Poly) (polyMul wCs vCs)
    let epsG := evalAbsQ (dropPoly (N + 1) gRes) t0
    let dE1 : ℚ := (z : ℚ) * (1 + qBd) ^ (z - 1) * ((1 / 2 : ℚ) * t0 ^ aExp * (5 / 4 : ℚ))
    let dE2 : ℚ := t0 ^ bExp * (
      ((z - s : ℕ) : ℚ) * (5 / 4 : ℚ) ^ (z - s - 1) * (1 + qBd) ^ s +
      (5 / 4 : ℚ) ^ (z - s) * (s : ℚ) * (1 + qBd) ^ (s - 1) * ((1 / 2 : ℚ) * t0 ^ aExp * (5 / 4 : ℚ)))
    let cLip : ℚ := (z : ℚ) * (3 / 4 : ℚ) ^ (z - 1) - (dE1 + dE2)
    let ev : ℚ := epsG / cLip
    let wTail := evalAbsQ (dropPoly (N + 1) wRes) t0
    let wNBd := evalAbsQ wCs t0
    let wBd := max ((1 + qBd) / (3 / 4 : ℚ)) wNBd
    let dBd := max ((5 / 4 : ℚ) / 2) (evalAbsQ dCs t0)
    let ew : ℚ := (wTail + ((1 / 2 : ℚ) * t0 ^ aExp * (5 / 4 : ℚ) + wNBd) * ev) / (3 / 4 : ℚ)
    let ed : ℚ := ev / 2
    let Q1 := buildQPoly W K z stepD wCs dCs cert.p1Terms
    let Q2 := buildQPoly W K z stepD wCs dCs cert.p2Terms
    let c1Poly := takePoly R (dropPoly (W + 1) Q1)
    let c2Poly := takePoly R (dropPoly (W + 1) Q2)
    let B1 := evalAbsQ (dropPoly (W + R + 1) Q1) t0 +
      buildLPErr W K z stepD t0 wBd dBd ew ed cert.p1Terms
    let B2 := evalAbsQ (dropPoly (W + R + 1) Q2) t0 +
      buildLPErr W K z stepD t0 wBd dBd ew ed cert.p2Terms
    have hX0t0' : 1 ≤ (cert.X0 : ℚ) * t0 ^ z := hX0t0
    have hqBd_le' : qBd ≤ 1 / 4 := hqBd_le
    have hvMin_le' : (3 / 4 : ℚ) ^ z + t0 ^ bExp * (3 / 4 : ℚ) ^ (z - s) ≤ 1 := hvMin_le
    have hV0' : (match vCs with
      | c0 :: cs => decide (c0 = 1) && decide (evalAbsQ cs t0 * t0 ≤ 1 / 4)
      | [] => false) = true := hV0
    have hZeroG' : isZeroPrefix (N + 1) gRes = true := hZeroG
    have hZeroW' : isZeroPrefix (N + 1) wRes = true := hZeroW
    have hQ1z' : isZeroPrefix (W + 1) Q1 = true := hQ1z
    have hQ2z' : isZeroPrefix (W + 1) Q2 = true := hQ2z
    have hcLip_pos' : 0 < cLip := hcLip_pos
    have hC3_1' : t0 * evalAbsQ c1Poly t0 + B1 * t0 ^ (R + 1) < 1 := hC3_1
    have hC3_2' : t0 * evalAbsQ c2Poly t0 + B2 * t0 ^ (R + 1) < 1 := hC3_2
    have hC4a_z' : isZeroPrefix (cert.r1 - 1) c1Poly = true := hC4a_z
    have hC4a_ineq' : t1 * evalAbsQ (dropPoly (cert.r1 - 1 + 1) c1Poly) t1 +
      B1 * t1 ^ (R - (cert.r1 - 1)) < qAbs (getCoeff c1Poly (cert.r1 - 1)) := hC4a_ineq
    have hC4b' : checkIvsCover' c1Poly c2Poly B1 B2 R t0 t1 cert.ivs = true := hC4b
    clear hX0t0 hqBd_le hvMin_le hV0 hZeroG hZeroW hQ1z hQ2z hcLip_pos hC3_1 hC3_2 hC4a_z hC4a_ineq hC4b
    -- Step 1: Define `t = (X : ℝ)^(-1/z)` and prove `0 < t ≤ t0 < 1`
    have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have ht0_pos : 0 < t0 := lt_of_lt_of_le ht1_pos ht1_le_t0
    have ht0_posR : (0 : ℝ) < (t0 : ℝ) := by exact_mod_cast ht0_pos
    have ht0_lt1R : (t0 : ℝ) < 1 := by exact_mod_cast ht0_lt1
    have ht0_nn : 0 ≤ t0 := ht0_pos.le
    let t : ℝ := ((X : ℝ) ^ ((z : ℝ)⁻¹))⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (Real.rpow_pos_of_pos hX_posR _)
    have htz : t ^ z = (X : ℝ)⁻¹ := by
      dsimp [t]
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX_posR.le,
        inv_mul_cancel₀ (by exact_mod_cast (show z ≠ 0 by omega)), Real.rpow_one]
    have hXt_eq : (X : ℝ) * t ^ z = 1 := by
      rw [htz, mul_inv_cancel₀ hX_posR.ne']
    have ht_le_t0 : t ≤ (t0 : ℝ) := by
      by_contra hgt; push Not at hgt
      have hpow : (t0 : ℝ) ^ z < t ^ z := pow_lt_pow_left₀ hgt ht0_posR.le (by omega)
      have hX_le : (X : ℝ)⁻¹ ≤ (cert.X0 : ℝ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast (show 0 < cert.X0 by omega)) (by exact_mod_cast hge)
      have hX0_le : (cert.X0 : ℝ)⁻¹ ≤ (t0 : ℝ) ^ z := by
        have h1 : (1 : ℝ) ≤ (cert.X0 : ℝ) * (t0 : ℝ) ^ z := by exact_mod_cast hX0t0'
        rw [inv_le_iff_one_le_mul₀ (by exact_mod_cast (show 0 < cert.X0 by omega))]
        rwa [mul_comm]
      linarith
    -- Step 2: Set `D = W_hyp - Y`, `v = 2 * D * t^stepD`, verify exact algebraic identities
    have hY_lt_W : Y < W_hyp := by
      by_contra hle; push Not at hle
      have := Nat.pow_le_pow_left hle 2
      nlinarith only [hpyth, this, hX]
    let D : ℕ := W_hyp - Y
    have hD_pos : 0 < D := by omega
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hD_add_Y : (D : ℝ) + (Y : ℝ) = (W_hyp : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hY_lt_W.le)
    have hpythR : (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 = (W_hyp : ℝ) ^ 2 := by exact_mod_cast hpyth
    have heqR : (X : ℝ) ^ K + (Y : ℝ) ^ s = (W_hyp : ℝ) ^ z := by exact_mod_cast heq
    have h2DW : 2 * (D : ℝ) * (W_hyp : ℝ) = (X : ℝ) ^ 2 + (D : ℝ) ^ 2 := by nlinarith only [hD_add_Y, hpythR]
    have h2DY : 2 * (D : ℝ) * (Y : ℝ) = (X : ℝ) ^ 2 - (D : ℝ) ^ 2 := by nlinarith only [hD_add_Y, hpythR]
    have hD_lt_X : (D : ℝ) < (X : ℝ) := by
      have hY_posR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
      nlinarith only [h2DY, hD_posR, hY_posR, hX_posR]
    let v : ℝ := 2 * (D : ℝ) * t ^ stepD
    have hv_pos : 0 < v := by positivity
    let dSol : ℝ := v / 2
    have hD_eq : (D : ℝ) * t ^ stepD = dSol := by dsimp [dSol, v]; ring
    let tv2 : ℝ := (1 / 4 : ℝ) * t ^ aExp * v ^ 2
    have htv2_eq : tv2 = ((D : ℝ) / (X : ℝ)) ^ 2 := by
      dsimp [tv2, v]
      have hpow : t ^ aExp * (t ^ stepD) ^ 2 = (t ^ z) ^ 2 := by
        rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; dsimp [aExp, stepD]; omega
      calc (1 / 4 : ℝ) * t ^ aExp * (2 * (D : ℝ) * t ^ stepD) ^ 2
          = (D : ℝ) ^ 2 * (t ^ aExp * (t ^ stepD) ^ 2) := by ring
        _ = (D : ℝ) ^ 2 * (t ^ z) ^ 2 := by rw [hpow]
        _ = ((D : ℝ) / (X : ℝ)) ^ 2 := by rw [htz]; ring
    have htv2_pos : 0 < tv2 := by rw [htv2_eq]; positivity
    have htv2_lt1 : tv2 < 1 := by
      rw [htv2_eq]
      have : (D : ℝ) / (X : ℝ) < 1 := (div_lt_one hX_posR).mpr hD_lt_X
      nlinarith only [this, div_nonneg hD_posR.le hX_posR.le]
    let wSol : ℝ := (1 + tv2) / v
    have hW_eq : (W_hyp : ℝ) * t ^ K = wSol := by
      have ht_split : t ^ K * t ^ stepD = (t ^ z) ^ 2 := by
        rw [← pow_add, ← pow_mul]; congr 1; dsimp [stepD]; omega
      have hmul : ((W_hyp : ℝ) * t ^ K) * v = 1 + tv2 := by
        dsimp [v]
        calc (W_hyp : ℝ) * t ^ K * (2 * (D : ℝ) * t ^ stepD)
            = (2 * (D : ℝ) * (W_hyp : ℝ)) * (t ^ K * t ^ stepD) := by ring
          _ = ((X : ℝ) ^ 2 + (D : ℝ) ^ 2) * (t ^ z) ^ 2 := by rw [h2DW, ht_split]
          _ = ((X : ℝ) * t ^ z) ^ 2 + ((D : ℝ) * t ^ z) ^ 2 := by ring
          _ = 1 + tv2 := by
              rw [hXt_eq, one_pow, htv2_eq, htz]; ring
      exact eq_div_of_mul_eq hv_pos.ne' hmul
    have hY_eq : (Y : ℝ) * t ^ K = (1 - tv2) / v := by
      have ht_split : t ^ K * t ^ stepD = (t ^ z) ^ 2 := by
        rw [← pow_add, ← pow_mul]; congr 1; dsimp [stepD]; omega
      have hmul : ((Y : ℝ) * t ^ K) * v = 1 - tv2 := by
        dsimp [v]
        calc (Y : ℝ) * t ^ K * (2 * (D : ℝ) * t ^ stepD)
            = (2 * (D : ℝ) * (Y : ℝ)) * (t ^ K * t ^ stepD) := by ring
          _ = ((X : ℝ) ^ 2 - (D : ℝ) ^ 2) * (t ^ z) ^ 2 := by rw [h2DY, ht_split]
          _ = ((X : ℝ) * t ^ z) ^ 2 - ((D : ℝ) * t ^ z) ^ 2 := by ring
          _ = 1 - tv2 := by
              rw [hXt_eq, one_pow, htv2_eq, htz]; ring
      exact eq_div_of_mul_eq hv_pos.ne' hmul
    have hGv_zero : (1 + tv2) ^ z - v ^ z - t ^ bExp * v ^ (z - s) * (1 - tv2) ^ s = 0 := by
      have h1 : (W_hyp : ℝ) ^ z * t ^ (K * z) = ((1 + tv2) / v) ^ z := by
        rw [pow_mul, ← mul_pow, hW_eq]
      have h2 : (Y : ℝ) ^ s * t ^ (K * z) = t ^ bExp * ((1 - tv2) / v) ^ s := by
        have hsplit : K * z = bExp + K * s := by
          dsimp [bExp]; rw [← Nat.mul_add, Nat.sub_add_cancel hsz.le]
        rw [hsplit, pow_add, mul_comm (t ^ bExp), ← mul_assoc, pow_mul, ← mul_pow, hY_eq, mul_comm]
      have h3 : (X : ℝ) ^ K * t ^ (K * z) = 1 := by
        rw [mul_comm K z, pow_mul, ← mul_pow, hXt_eq, one_pow]
      have hmul : ((1 + tv2) / v) ^ z - t ^ bExp * ((1 - tv2) / v) ^ s = 1 := by
        have := congrArg (· * t ^ (K * z)) heqR
        rw [add_mul, h3, h2, h1] at this
        linarith
      have hvs : v ^ z = v ^ (z - s) * v ^ s := by rw [← pow_add, Nat.sub_add_cancel hsz.le]
      have hvz_ne : v ^ z ≠ 0 := (pow_pos hv_pos z).ne'
      have hvs_ne : v ^ s ≠ 0 := (pow_pos hv_pos s).ne'
      have hterm : ((1 - tv2) / v) ^ s * v ^ z = v ^ (z - s) * (1 - tv2) ^ s := by
        rw [div_pow, hvs, div_mul_eq_mul_div, mul_comm (v ^ (z - s)), ← mul_assoc,
          mul_div_cancel_right₀ _ hvs_ne]
        ring
      have hfinal := congrArg (· * v ^ z) hmul
      rw [sub_mul, one_mul, div_pow, div_mul_cancel₀ _ hvz_ne, mul_assoc, hterm] at hfinal
      linarith
    -- Step 3: Localize `3/4 ≤ v ≤ 5/4`
    have hv_le_54 : v ≤ 5 / 4 := by
      have hvz_lt : v ^ z < (1 + tv2) ^ z := by
        have : 0 < t ^ bExp * v ^ (z - s) * (1 - tv2) ^ s := by
          have : 0 < 1 - tv2 := by linarith
          positivity
        linarith
      have hv_lt : v < 1 + tv2 := lt_of_pow_lt_pow_left₀ z (by linarith) hvz_lt
      have htv2_lt : tv2 < 1 / 4 := by
        by_contra hge4; push Not at hge4
        have hta_le : t ^ aExp ≤ (t0 : ℝ) ^ aExp := pow_le_pow_left₀ ht_pos.le ht_le_t0 aExp
        have hq : (qBd : ℝ) ≤ 1 / 4 := by
          have h := Rat.cast_le (K := ℝ).mpr hqBd_le'
          push_cast at h; exact h
        dsimp [qBd] at hq
        push_cast at hq
        have ht0a_le : (t0 : ℝ) ^ aExp ≤ 16 / 25 := by linarith
        have hq' : (1 / 4 : ℝ) * t ^ aExp * (1 + tv2) ^ 2 ≤ (4 / 25 : ℝ) * (1 + tv2) ^ 2 := by
          nlinarith only [hta_le, ht0a_le, sq_nonneg (1 + tv2)]
        have hv2_lt : v ^ 2 < (1 + tv2) ^ 2 := pow_lt_pow_left₀ hv_lt hv_pos.le (by norm_num)
        have hlt_quad : tv2 < (4 / 25 : ℝ) * (1 + tv2) ^ 2 := by
          dsimp [tv2]
          calc (1 / 4 : ℝ) * t ^ aExp * v ^ 2
              < (1 / 4 : ℝ) * t ^ aExp * (1 + tv2) ^ 2 :=
                mul_lt_mul_of_pos_left hv2_lt (by positivity)
            _ ≤ (4 / 25 : ℝ) * (1 + tv2) ^ 2 := hq'
        -- 25*tv2 < 4*(1+tv2)^2  <=>  0 < 4*tv2^2 - 17*tv2 + 4 = (4*tv2 - 1)*(tv2 - 4)
        -- Since tv2 < 1 < 4, tv2 - 4 < 0, hence 4*tv2 - 1 < 0, contradicting hge4.
        nlinarith only [hlt_quad, htv2_lt1, hge4]
      linarith
    have hv_ge_34 : 3 / 4 ≤ v := by
      by_contra hlt; push Not at hlt
      have h1 : (1 : ℝ) ≤ (1 + tv2) ^ z := one_le_pow₀ (by linarith)
      have h2 : v ^ z < (3 / 4 : ℝ) ^ z := pow_lt_pow_left₀ hlt hv_pos.le (by omega)
      have h3 : t ^ bExp * v ^ (z - s) * (1 - tv2) ^ s ≤
          (t0 : ℝ) ^ bExp * (3 / 4 : ℝ) ^ (z - s) := by
        have hta : t ^ bExp ≤ (t0 : ℝ) ^ bExp := pow_le_pow_left₀ ht_pos.le ht_le_t0 bExp
        have hvs : v ^ (z - s) ≤ (3 / 4 : ℝ) ^ (z - s) := pow_le_pow_left₀ hv_pos.le hlt.le _
        have h1m : (1 - tv2) ^ s ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        calc t ^ bExp * v ^ (z - s) * (1 - tv2) ^ s
            ≤ t ^ bExp * v ^ (z - s) * 1 := by gcongr
          _ = t ^ bExp * v ^ (z - s) := mul_one _
          _ ≤ (t0 : ℝ) ^ bExp * (3 / 4 : ℝ) ^ (z - s) := by gcongr
      have h4 : (3 / 4 : ℝ) ^ z + (t0 : ℝ) ^ bExp * (3 / 4 : ℝ) ^ (z - s) ≤ 1 := by
        have h := Rat.cast_le (K := ℝ).mpr hvMin_le'
        push_cast at h; exact h
      linarith
    have hqBd_pos : 0 ≤ qBd := by dsimp [qBd]; positivity
    have hqBd_leR : (qBd : ℝ) ≤ 1 / 4 := by
      have h := Rat.cast_le (K := ℝ).mpr hqBd_le'
      push_cast at h; exact h
    have htv2_le_qBd : tv2 ≤ (qBd : ℝ) := by
      dsimp [tv2, qBd]
      push_cast
      have hta : t ^ aExp ≤ (t0 : ℝ) ^ aExp := pow_le_pow_left₀ ht_pos.le ht_le_t0 aExp
      have hv2 : v ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hv_pos.le hv_le_54 2
      gcongr
    -- Step 4: Bounds on `v_N = evalPoly vCs t` and `|v - v_N| ≤ ev * t^(N+1)`
    have hvN_bounds : 3 / 4 ≤ evalPoly vCs t ∧ evalPoly vCs t ≤ 5 / 4 := by
      cases hv_eq : vCs with
      | nil => simp [hv_eq] at hV0'
      | cons c0 cs =>
        simp only [hv_eq, Bool.and_eq_true, decide_eq_true_eq] at hV0'
        have habs : |evalPoly cs t| ≤ ((evalAbsQ cs t0 : ℚ) : ℝ) :=
          abs_evalPoly_le cs ht_pos.le ht_le_t0
        have htail_bd : t * |evalPoly cs t| ≤ 1 / 4 := by
          calc t * |evalPoly cs t|
              ≤ (t0 : ℝ) * ((evalAbsQ cs t0 : ℚ) : ℝ) :=
                mul_le_mul ht_le_t0 habs (abs_nonneg _) ht0_posR.le
            _ = ((evalAbsQ cs t0 * t0 : ℚ) : ℝ) := by push_cast; ring
            _ ≤ 1 / 4 := by
                have h := Rat.cast_le (K := ℝ).mpr hV0'.2
                push_cast at h; exact h
        have hev : evalPoly (c0 :: cs) t = 1 + t * evalPoly cs t := by
          simp [evalPoly, hV0'.1]
        have habs' := abs_le.mp (show |t * evalPoly cs t| ≤ 1 / 4 by
          rwa [abs_mul, abs_of_nonneg ht_pos.le])
        constructor <;> linarith
    set vN := evalPoly vCs t
    set qN : ℝ := (1 / 4 : ℝ) * t ^ aExp * vN ^ 2
    have hqN_nn : 0 ≤ qN := by positivity
    have hqN_le : qN ≤ (qBd : ℝ) := by
      dsimp [qN, qBd]; push_cast
      have hta : t ^ aExp ≤ (t0 : ℝ) ^ aExp := pow_le_pow_left₀ ht_pos.le ht_le_t0 aExp
      have hv2 : vN ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hvN_bounds.2 2
      gcongr
    have hG_res_eval : evalPoly gRes t =
        (1 + qN) ^ z - vN ^ z - t ^ bExp * vN ^ (z - s) * (1 - qN) ^ s := by
      dsimp [gRes, tv2Poly, qN, vN]
      simp [evalPoly_sub, evalPoly_mul, evalPoly_pow, evalPoly_add, evalPoly_shift,
        evalPoly_scale, evalPoly, sq]
      ring
    have hG_res_bd : |evalPoly gRes t| ≤ (epsG : ℝ) * t ^ (N + 1) := by
      rw [evalPoly_of_isZeroPrefix (N + 1) gRes t hZeroG', abs_mul,
        abs_of_nonneg (pow_nonneg ht_pos.le _)]
      have htail := abs_evalPoly_le (dropPoly (N + 1) gRes) ht_pos.le ht_le_t0
      calc t ^ (N + 1) * |evalPoly (dropPoly (N + 1) gRes) t|
          ≤ t ^ (N + 1) * (epsG : ℝ) := mul_le_mul_of_nonneg_left htail (pow_nonneg ht_pos.le _)
        _ = (epsG : ℝ) * t ^ (N + 1) := mul_comm _ _
    have hq_diff : |tv2 - qN| ≤ (1 / 2 : ℝ) * (t0 : ℝ) ^ aExp * (5 / 4 : ℝ) * |v - vN| := by
      have heq_q : tv2 - qN = (1 / 4 : ℝ) * t ^ aExp * (v + vN) * (v - vN) := by
        dsimp [tv2, qN]; ring
      rw [heq_q, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4),
        abs_of_nonneg (pow_nonneg ht_pos.le _),
        abs_of_nonneg (by linarith : 0 ≤ v + vN)]
      have hta : t ^ aExp ≤ (t0 : ℝ) ^ aExp := pow_le_pow_left₀ ht_pos.le ht_le_t0 aExp
      calc (1 / 4 : ℝ) * t ^ aExp * (v + vN) * |v - vN|
          ≤ (1 / 4 : ℝ) * (t0 : ℝ) ^ aExp * (2 * (5 / 4 : ℝ)) * |v - vN| := by
            have hvv : v + vN ≤ 2 * (5 / 4 : ℝ) := by linarith
            have hvv_nn : 0 ≤ v + vN := by linarith
            gcongr
        _ = (1 / 2 : ℝ) * (t0 : ℝ) ^ aExp * (5 / 4 : ℝ) * |v - vN| := by ring
    have hE1_diff : |(1 + tv2) ^ z - (1 + qN) ^ z| ≤ (dE1 : ℝ) * |v - vN| := by
      have h1 := abs_pow_sub_pow_le (M := 1 + (qBd : ℝ)) (x := 1 + tv2) (y := 1 + qN) (by positivity)
        (by rw [abs_of_nonneg (by linarith)]; linarith)
        (by rw [abs_of_nonneg (by linarith)]; linarith) z
      rw [show (1 + tv2) - (1 + qN) = tv2 - qN by ring] at h1
      calc |(1 + tv2) ^ z - (1 + qN) ^ z|
          ≤ (z : ℝ) * (1 + (qBd : ℝ)) ^ (z - 1) * |tv2 - qN| := h1
        _ ≤ (z : ℝ) * (1 + (qBd : ℝ)) ^ (z - 1) *
              ((1 / 2 : ℝ) * (t0 : ℝ) ^ aExp * (5 / 4 : ℝ) * |v - vN|) := by gcongr
        _ = (dE1 : ℝ) * |v - vN| := by dsimp [dE1]; push_cast; ring
    have hE2_diff : |t ^ bExp * v ^ (z - s) * (1 - tv2) ^ s -
        t ^ bExp * vN ^ (z - s) * (1 - qN) ^ s| ≤ (dE2 : ℝ) * |v - vN| := by
      have hsplit : t ^ bExp * v ^ (z - s) * (1 - tv2) ^ s -
          t ^ bExp * vN ^ (z - s) * (1 - qN) ^ s =
          t ^ bExp * ((v ^ (z - s) - vN ^ (z - s)) * (1 - tv2) ^ s +
            vN ^ (z - s) * ((1 - tv2) ^ s - (1 - qN) ^ s)) := by ring
      rw [hsplit, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le _)]
      have hpa := abs_pow_sub_pow_le (M := (5 / 4 : ℝ)) (x := v) (y := vN) (by norm_num)
        (by rw [abs_of_nonneg hv_pos.le]; exact hv_le_54)
        (by rw [abs_of_nonneg (by linarith)]; exact hvN_bounds.2) (z - s)
      have hpb := abs_pow_sub_pow_le (M := 1 + (qBd : ℝ)) (x := 1 - tv2) (y := 1 - qN) (by positivity)
        (by rw [abs_of_nonneg (by linarith)]; linarith)
        (by rw [abs_of_nonneg (by linarith)]; linarith) s
      rw [show (1 - tv2) - (1 - qN) = -(tv2 - qN) by ring, abs_neg] at hpb
      have h1m_bd : |(1 - tv2) ^ s| ≤ (1 + (qBd : ℝ)) ^ s := by
        rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_pow_left₀ (by linarith) (by linarith) s
      have hvN_bd : |vN ^ (z - s)| ≤ (5 / 4 : ℝ) ^ (z - s) := by
        rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
        exact pow_le_pow_left₀ (by linarith) hvN_bounds.2 _
      have hta : t ^ bExp ≤ (t0 : ℝ) ^ bExp := pow_le_pow_left₀ ht_pos.le ht_le_t0 bExp
      have hsum_bd : |(v ^ (z - s) - vN ^ (z - s)) * (1 - tv2) ^ s +
          vN ^ (z - s) * ((1 - tv2) ^ s - (1 - qN) ^ s)| ≤
          (((z - s : ℕ) : ℝ) * (5 / 4 : ℝ) ^ (z - s - 1) * (1 + (qBd : ℝ)) ^ s +
            (5 / 4 : ℝ) ^ (z - s) * (s : ℝ) * (1 + (qBd : ℝ)) ^ (s - 1) *
              ((1 / 2 : ℝ) * (t0 : ℝ) ^ aExp * (5 / 4 : ℝ))) * |v - vN| := by
        calc _ ≤ |(v ^ (z - s) - vN ^ (z - s)) * (1 - tv2) ^ s| +
                  |vN ^ (z - s) * ((1 - tv2) ^ s - (1 - qN) ^ s)| := abs_add_le _ _
          _ = |v ^ (z - s) - vN ^ (z - s)| * |(1 - tv2) ^ s| +
                |vN ^ (z - s)| * |(1 - tv2) ^ s - (1 - qN) ^ s| := by rw [abs_mul, abs_mul]
          _ ≤ (((z - s : ℕ) : ℝ) * (5 / 4 : ℝ) ^ (z - s - 1) * |v - vN|) * (1 + (qBd : ℝ)) ^ s +
                (5 / 4 : ℝ) ^ (z - s) * ((s : ℝ) * (1 + (qBd : ℝ)) ^ (s - 1) *
                  ((1 / 2 : ℝ) * (t0 : ℝ) ^ aExp * (5 / 4 : ℝ) * |v - vN|)) := by
              apply add_le_add
              · exact mul_le_mul hpa h1m_bd (abs_nonneg _) (by positivity)
              · exact mul_le_mul hvN_bd (hpb.trans (mul_le_mul_of_nonneg_left hq_diff (by positivity)))
                  (abs_nonneg _) (by positivity)
          _ = _ := by ring
      calc t ^ bExp * _
          ≤ (t0 : ℝ) ^ bExp * _ := mul_le_mul hta hsum_bd (abs_nonneg _) (pow_nonneg ht0_posR.le _)
        _ = (dE2 : ℝ) * |v - vN| := by dsimp [dE2]; push_cast; ring
    have hvz_diff : v ^ z - vN ^ z =
        ((1 + tv2) ^ z - (1 + qN) ^ z) -
        (t ^ bExp * v ^ (z - s) * (1 - tv2) ^ s - t ^ bExp * vN ^ (z - s) * (1 - qN) ^ s) +
        evalPoly gRes t := by
      rw [hG_res_eval]; linarith
    have hv_err : |v - vN| ≤ (ev : ℝ) * t ^ (N + 1) := by
      have hlo := pow_sub_pow_ge_mul (m := (3 / 4 : ℝ)) (by norm_num) hv_ge_34 hvN_bounds.1 z
      have hhi : |v ^ z - vN ^ z| ≤ ((dE1 : ℝ) + (dE2 : ℝ)) * |v - vN| + (epsG : ℝ) * t ^ (N + 1) := by
        rw [hvz_diff]
        calc _ ≤ |((1 + tv2) ^ z - (1 + qN) ^ z) -
                  (t ^ bExp * v ^ (z - s) * (1 - tv2) ^ s -
                    t ^ bExp * vN ^ (z - s) * (1 - qN) ^ s)| + |evalPoly gRes t| := abs_add_le _ _
          _ ≤ (|(1 + tv2) ^ z - (1 + qN) ^ z| +
                |t ^ bExp * v ^ (z - s) * (1 - tv2) ^ s -
                  t ^ bExp * vN ^ (z - s) * (1 - qN) ^ s|) + |evalPoly gRes t| :=
                add_le_add (abs_sub _ _) le_rfl
          _ ≤ ((dE1 : ℝ) * |v - vN| + (dE2 : ℝ) * |v - vN|) + (epsG : ℝ) * t ^ (N + 1) := by
                gcongr
          _ = ((dE1 : ℝ) + (dE2 : ℝ)) * |v - vN| + (epsG : ℝ) * t ^ (N + 1) := by ring
      have hcLip_posR : (0 : ℝ) < (cLip : ℝ) := by exact_mod_cast hcLip_pos'
      have hineq : (cLip : ℝ) * |v - vN| ≤ (epsG : ℝ) * t ^ (N + 1) := by
        have hc_eq : (cLip : ℝ) = (z : ℝ) * (3 / 4 : ℝ) ^ (z - 1) - ((dE1 : ℝ) + (dE2 : ℝ)) := by
          dsimp [cLip]; push_cast; ring
        have hc_mul : (cLip : ℝ) * |v - vN| =
            (z : ℝ) * (3 / 4 : ℝ) ^ (z - 1) * |v - vN| - ((dE1 : ℝ) + (dE2 : ℝ)) * |v - vN| := by
          rw [hc_eq]; ring
        linarith
      have hdiv : |v - vN| ≤ ((epsG : ℝ) * t ^ (N + 1)) / (cLip : ℝ) :=
        (le_div_iff₀ hcLip_posR).mpr (by linarith)
      calc |v - vN| ≤ ((epsG : ℝ) * t ^ (N + 1)) / (cLip : ℝ) := hdiv
        _ = (ev : ℝ) * t ^ (N + 1) := by dsimp [ev]; push_cast; ring
    -- Step 5: Bounds on `|wSol - wN|` and `|dSol - dN|`
    have hev_nn : 0 ≤ ev := div_nonneg (evalAbsQ_nonneg _ ht0_nn) hcLip_pos'.le
    have hw_res_eval : evalPoly wRes t = (1 + qN) - evalPoly wCs t * vN := by
      dsimp [wRes, tv2Poly, qN, vN]
      simp [evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_shift, evalPoly_scale, evalPoly, sq]
      ring
    have hw_res_bd : |evalPoly wRes t| ≤ (wTail : ℝ) * t ^ (N + 1) := by
      rw [evalPoly_of_isZeroPrefix (N + 1) wRes t hZeroW', abs_mul,
        abs_of_nonneg (pow_nonneg ht_pos.le _)]
      have htail := abs_evalPoly_le (dropPoly (N + 1) wRes) ht_pos.le ht_le_t0
      calc t ^ (N + 1) * |evalPoly (dropPoly (N + 1) wRes) t|
          ≤ t ^ (N + 1) * (wTail : ℝ) := mul_le_mul_of_nonneg_left htail (pow_nonneg ht_pos.le _)
        _ = (wTail : ℝ) * t ^ (N + 1) := mul_comm _ _
    have hwN_le : |evalPoly wCs t| ≤ (wNBd : ℝ) := abs_evalPoly_le wCs ht_pos.le ht_le_t0
    have hw_err : |wSol - evalPoly wCs t| ≤ (ew : ℝ) * t ^ (N + 1) := by
      have hid : v * (wSol - evalPoly wCs t) = evalPoly wRes t + (tv2 - qN) - evalPoly wCs t * (v - vN) := by
        rw [hw_res_eval]
        have hwv : v * wSol = 1 + tv2 := mul_div_cancel₀ _ hv_pos.ne'
        linarith
      have h34 : (3 / 4 : ℝ) * |wSol - evalPoly wCs t| ≤
          ((wTail : ℝ) + ((1 / 2 : ℝ) * (t0 : ℝ) ^ aExp * (5 / 4 : ℝ) + (wNBd : ℝ)) * (ev : ℝ)) *
          t ^ (N + 1) := by
        calc (3 / 4 : ℝ) * |wSol - evalPoly wCs t|
            ≤ v * |wSol - evalPoly wCs t| := by gcongr
          _ = |v * (wSol - evalPoly wCs t)| := by rw [abs_mul, abs_of_nonneg hv_pos.le]
          _ = |evalPoly wRes t + (tv2 - qN) - evalPoly wCs t * (v - vN)| := by rw [hid]
          _ ≤ |evalPoly wRes t + (tv2 - qN)| + |evalPoly wCs t * (v - vN)| := abs_sub _ _
          _ ≤ (|evalPoly wRes t| + |tv2 - qN|) + |evalPoly wCs t| * |v - vN| := by
                rw [abs_mul]; exact add_le_add (abs_add_le _ _) le_rfl
          _ ≤ (wTail : ℝ) * t ^ (N + 1) +
                ((1 / 2 : ℝ) * (t0 : ℝ) ^ aExp * (5 / 4 : ℝ) * ((ev : ℝ) * t ^ (N + 1))) +
                (wNBd : ℝ) * ((ev : ℝ) * t ^ (N + 1)) := by
                have hq' := hq_diff.trans (mul_le_mul_of_nonneg_left hv_err (by positivity))
                have hwn := mul_le_mul hwN_le hv_err (abs_nonneg _) (by
                  have : 0 ≤ wNBd := evalAbsQ_nonneg _ ht0_nn
                  exact_mod_cast this)
                linarith
          _ = _ := by ring
      have hdiv : |wSol - evalPoly wCs t| ≤
          (((wTail : ℝ) + ((1 / 2 : ℝ) * (t0 : ℝ) ^ aExp * (5 / 4 : ℝ) + (wNBd : ℝ)) * (ev : ℝ)) *
            t ^ (N + 1)) / (3 / 4 : ℝ) := (le_div_iff₀ (by norm_num)).mpr (by linarith)
      calc _ ≤ _ := hdiv
        _ = (ew : ℝ) * t ^ (N + 1) := by dsimp [ew]; push_cast; ring
    have hd_err : |dSol - evalPoly dCs t| ≤ (ed : ℝ) * t ^ (N + 1) := by
      have heq_d : dSol - evalPoly dCs t = (1 / 2 : ℝ) * (v - vN) := by
        dsimp [dSol, dCs, vN]; rw [evalPoly_scale]; push_cast; ring
      rw [heq_d, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |v - vN|
          ≤ (1 / 2 : ℝ) * ((ev : ℝ) * t ^ (N + 1)) := mul_le_mul_of_nonneg_left hv_err (by norm_num)
        _ = (ed : ℝ) * t ^ (N + 1) := by dsimp [ed]; push_cast; ring
    have hw_bd_all : |wSol| ≤ (wBd : ℝ) ∧ |evalPoly wCs t| ≤ (wBd : ℝ) := by
      constructor
      · rw [abs_of_nonneg (div_nonneg (by linarith) hv_pos.le)]
        calc (1 + tv2) / v ≤ (1 + (qBd : ℝ)) / (3 / 4 : ℝ) := by gcongr
          _ ≤ (wBd : ℝ) := by
              have h := Rat.cast_le (K := ℝ).mpr (le_max_left ((1 + qBd) / (3 / 4 : ℚ)) wNBd)
              push_cast at h; exact h
      · exact hwN_le.trans (by exact_mod_cast le_max_right ((1 + qBd) / (3 / 4 : ℚ)) wNBd)
    have hd_bd_all : |dSol| ≤ (dBd : ℝ) ∧ |evalPoly dCs t| ≤ (dBd : ℝ) := by
      constructor
      · rw [abs_of_nonneg (by dsimp [dSol]; linarith)]
        calc dSol ≤ (5 / 4 : ℝ) / 2 := by dsimp [dSol]; linarith
          _ ≤ (dBd : ℝ) := by
              have h := Rat.cast_le (K := ℝ).mpr (le_max_left ((5 / 4 : ℚ) / 2) (evalAbsQ dCs t0))
              push_cast at h; exact h
      · exact (abs_evalPoly_le dCs ht_pos.le ht_le_t0).trans
          (by exact_mod_cast le_max_right ((5 / 4 : ℚ) / 2) (evalAbsQ dCs t0))
    have hwBd_nn : 0 ≤ wBd := le_trans (by positivity) (le_max_left _ _)
    have hdBd_nn : 0 ≤ dBd := le_trans (by norm_num) (le_max_left _ _)
    have hew_nn : 0 ≤ ew := by
      dsimp [ew]
      apply div_nonneg _ (by norm_num)
      exact add_nonneg (evalAbsQ_nonneg _ ht0_nn)
        (mul_nonneg (add_nonneg (by positivity) (evalAbsQ_nonneg _ ht0_nn)) hev_nn)
    have hed_nn : 0 ≤ ed := by dsimp [ed]; linarith
    -- Step 6: Integrality squeeze (C3) for both `P1` and `P2`
    have hkill : ∀ (terms : List (ℤ × ℕ × ℕ × ℕ)),
        checkTermsValid W K z stepD terms = true →
        isZeroPrefix (W + 1) (buildQPoly W K z stepD wCs dCs terms) = true →
        let Q := buildQPoly W K z stepD wCs dCs terms
        let cPoly := takePoly R (dropPoly (W + 1) Q)
        let B := evalAbsQ (dropPoly (W + R + 1) Q) t0 +
          buildLPErr W K z stepD t0 wBd dBd ew ed terms
        t0 * evalAbsQ cPoly t0 + B * t0 ^ (R + 1) < 1 →
        |evalPoly cPoly t| ≤ (B : ℝ) * t ^ R := by
      intro terms htv hQz Q cPoly B hC3_ok
      have happrox := evalTermsInt_approx W K z stepD N wCs dCs ht_pos ht_le_t0 ht0_lt1R.le
        hXt_eq hW_eq hD_eq hw_bd_all.1 hw_bd_all.2 hd_bd_all.1 hd_bd_all.2
        hw_err hd_err hwBd_nn hdBd_nn terms htv
      have hQ_decomp : evalPoly Q t =
          t ^ (W + 1) * evalPoly cPoly t + t ^ (W + R + 1) * evalPoly (dropPoly (W + R + 1) Q) t := by
        have h1 := evalPoly_of_isZeroPrefix (W + 1) Q t hQz
        have h2 := evalPoly_take_add_drop R (dropPoly (W + 1) Q) t
        have hdrop : dropPoly R (dropPoly (W + 1) Q) = dropPoly (W + R + 1) Q := by
          have haux : ∀ m : ℕ, ∀ P : List ℚ, dropPoly R (dropPoly m P) = dropPoly (m + R) P := by
            intro m
            induction m with
            | zero => intro P; simp [dropPoly]
            | succ m ih =>
              intro P
              cases P with
              | nil => simp [dropPoly, dropPoly_nil]
              | cons _ as =>
                rw [show m + 1 + R = m + R + 1 by omega]
                simpa [dropPoly] using ih as
          rw [haux (W + 1) Q, show W + 1 + R = W + R + 1 by omega]
        rw [h1, h2, mul_add, hdrop, ← mul_assoc, ← pow_add, show W + 1 + R = W + R + 1 by omega]
      have htail_bd : |evalPoly (dropPoly (W + R + 1) Q) t| ≤
          ((evalAbsQ (dropPoly (W + R + 1) Q) t0 : ℚ) : ℝ) :=
        abs_evalPoly_le _ ht_pos.le ht_le_t0
      have hdiff_W : |t ^ W * (evalTermsInt terms W_hyp X D : ℝ) - t ^ (W + 1) * evalPoly cPoly t| ≤
          (B : ℝ) * t ^ (W + R + 1) := by
        have hrew : t ^ W * (evalTermsInt terms W_hyp X D : ℝ) - t ^ (W + 1) * evalPoly cPoly t =
            (t ^ W * (evalTermsInt terms W_hyp X D : ℝ) - evalPoly Q t) +
            t ^ (W + R + 1) * evalPoly (dropPoly (W + R + 1) Q) t := by linarith
        rw [hrew]
        calc _ ≤ |t ^ W * (evalTermsInt terms W_hyp X D : ℝ) - evalPoly Q t| +
                  |t ^ (W + R + 1) * evalPoly (dropPoly (W + R + 1) Q) t| := abs_add_le _ _
          _ ≤ ((buildLPErr W K z stepD t0 wBd dBd ew ed terms : ℚ) : ℝ) * t ^ (N + 1) +
                t ^ (W + R + 1) * ((evalAbsQ (dropPoly (W + R + 1) Q) t0 : ℚ) : ℝ) := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le _)]
              exact add_le_add happrox (mul_le_mul_of_nonneg_left htail_bd (pow_nonneg ht_pos.le _))
          _ = (B : ℝ) * t ^ (W + R + 1) := by
              have : N + 1 = W + R + 1 := rfl
              rw [this]; dsimp [B]; push_cast; ring
      have hdiff : |(evalTermsInt terms W_hyp X D : ℝ) - t * evalPoly cPoly t| ≤
          (B : ℝ) * t ^ (R + 1) := by
        have hposW : 0 < t ^ W := pow_pos ht_pos W
        have h1 : t ^ W * |(evalTermsInt terms W_hyp X D : ℝ) - t * evalPoly cPoly t| ≤
            t ^ W * ((B : ℝ) * t ^ (R + 1)) := by
          calc t ^ W * |(evalTermsInt terms W_hyp X D : ℝ) - t * evalPoly cPoly t|
              = |t ^ W| * |(evalTermsInt terms W_hyp X D : ℝ) - t * evalPoly cPoly t| := by
                rw [abs_of_nonneg hposW.le]
            _ = |t ^ W * ((evalTermsInt terms W_hyp X D : ℝ) - t * evalPoly cPoly t)| := by
                rw [← abs_mul]
            _ = |t ^ W * (evalTermsInt terms W_hyp X D : ℝ) - t ^ (W + 1) * evalPoly cPoly t| := by
                congr 1; rw [pow_succ]; ring
            _ ≤ (B : ℝ) * t ^ (W + R + 1) := hdiff_W
            _ = t ^ W * ((B : ℝ) * t ^ (R + 1)) := by
                rw [show W + R + 1 = W + (R + 1) by omega, pow_add]; ring
        exact le_of_mul_le_mul_left h1 hposW
      have hB_nn : 0 ≤ B := add_nonneg (evalAbsQ_nonneg _ ht0_nn)
        (buildLPErr_nonneg W K z stepD ht0_nn hwBd_nn hdBd_nn hew_nn hed_nn terms)
      have hPint_lt1 : |(evalTermsInt terms W_hyp X D : ℝ)| < 1 := by
        have hc_bd := abs_evalPoly_le cPoly ht_pos.le ht_le_t0
        have hc_nn : (0 : ℝ) ≤ ((evalAbsQ cPoly t0 : ℚ) : ℝ) :=
          Rat.cast_nonneg.mpr (evalAbsQ_nonneg cPoly ht0_nn)
        have hB_bd : (B : ℝ) * t ^ (R + 1) ≤ (B : ℝ) * (t0 : ℝ) ^ (R + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le_t0 _) (by exact_mod_cast hB_nn)
        calc |(evalTermsInt terms W_hyp X D : ℝ)|
            ≤ |(evalTermsInt terms W_hyp X D : ℝ) - t * evalPoly cPoly t| + |t * evalPoly cPoly t| := by
              have := abs_add_le ((evalTermsInt terms W_hyp X D : ℝ) - t * evalPoly cPoly t)
                (t * evalPoly cPoly t)
              simpa using this
          _ ≤ (B : ℝ) * t ^ (R + 1) + t * ((evalAbsQ cPoly t0 : ℚ) : ℝ) := by
              rw [abs_mul, abs_of_nonneg ht_pos.le]; gcongr
          _ ≤ (B : ℝ) * (t0 : ℝ) ^ (R + 1) + (t0 : ℝ) * ((evalAbsQ cPoly t0 : ℚ) : ℝ) := by
              gcongr
          _ < 1 := by
              have : ((t0 * evalAbsQ cPoly t0 + B * t0 ^ (R + 1) : ℚ) : ℝ) < 1 := by
                exact_mod_cast hC3_ok
              push_cast at this; linarith
      have hPint_zero : evalTermsInt terms W_hyp X D = 0 := by
        have hltZ : |evalTermsInt terms W_hyp X D| < 1 := by exact_mod_cast hPint_lt1
        rw [abs_lt] at hltZ
        omega
      rw [hPint_zero, Int.cast_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg ht_pos.le] at hdiff
      have h1 : t * |evalPoly cPoly t| ≤ t * ((B : ℝ) * t ^ R) := by
        calc t * |evalPoly cPoly t| ≤ (B : ℝ) * t ^ (R + 1) := hdiff
          _ = t * ((B : ℝ) * t ^ R) := by rw [pow_succ']; ring
      exact le_of_mul_le_mul_left h1 ht_pos
    have hP1_bd := hkill cert.p1Terms hT1v hQ1z' hC3_1'
    have hP2_bd := hkill cert.p2Terms hT2v hQ2z' hC3_2'
    have hB1_nn : 0 ≤ B1 := add_nonneg (evalAbsQ_nonneg _ ht0_nn)
      (buildLPErr_nonneg W K z stepD ht0_nn hwBd_nn hdBd_nn hew_nn hed_nn cert.p1Terms)
    have hB2_nn : 0 ≤ B2 := add_nonneg (evalAbsQ_nonneg _ ht0_nn)
      (buildLPErr_nonneg W K z stepD ht0_nn hwBd_nn hdBd_nn hew_nn hed_nn cert.p2Terms)
    -- Step 7: (C4a) rules out `(0, t1]`
    have ht1_lt_t : (t1 : ℝ) < t := by
      by_contra hle; push Not at hle
      let r1_0 := cert.r1 - 1
      let leadQ := getCoeff c1Poly r1_0
      let rest1 := dropPoly (r1_0 + 1) c1Poly
      have hsplit := evalPoly_split_at r1_0 c1Poly t hC4a_z'
      have hrest_bd' : t * |evalPoly rest1 t| ≤ (t1 : ℝ) * ((evalAbsQ rest1 t1 : ℚ) : ℝ) := by
        have ht1_nn : 0 ≤ t1 := ht1_pos.le
        have hr_le : |evalPoly rest1 t| ≤ ((evalAbsQ rest1 t1 : ℚ) : ℝ) :=
          abs_evalPoly_le rest1 ht_pos.le hle
        exact mul_le_mul hle hr_le (abs_nonneg _) (by exact_mod_cast ht1_nn)
      have hlow : |(leadQ : ℝ)| - t * |evalPoly rest1 t| ≤ |(leadQ : ℝ) + t * evalPoly rest1 t| := by
        have := abs_sub_abs_le_abs_sub (leadQ : ℝ) (-(t * evalPoly rest1 t))
        simpa [abs_mul, abs_of_nonneg ht_pos.le] using this
      have hstrict : (B1 : ℝ) * t ^ (R - r1_0) < |(leadQ : ℝ) + t * evalPoly rest1 t| := by
        have h1 : (B1 : ℝ) * t ^ (R - r1_0) ≤ (B1 : ℝ) * (t1 : ℝ) ^ (R - r1_0) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le hle _) (by exact_mod_cast hB1_nn)
        have h2 : (t1 : ℝ) * ((evalAbsQ rest1 t1 : ℚ) : ℝ) + (B1 : ℝ) * (t1 : ℝ) ^ (R - r1_0) <
            |(leadQ : ℝ)| := by
          have : ((t1 * evalAbsQ rest1 t1 + B1 * t1 ^ (R - r1_0) : ℚ) : ℝ) < ((qAbs leadQ : ℚ) : ℝ) := by
            exact_mod_cast hC4a_ineq'
          push_cast at this
          rwa [qAbs_cast] at this
        linarith
      have hpos_r : 0 < t ^ r1_0 := pow_pos ht_pos r1_0
      have hmul : (B1 : ℝ) * t ^ R < |evalPoly c1Poly t| := by
        rw [hsplit, abs_mul, abs_of_nonneg hpos_r.le]
        calc (B1 : ℝ) * t ^ R
            = (B1 : ℝ) * (t ^ r1_0 * t ^ (R - r1_0)) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ = t ^ r1_0 * ((B1 : ℝ) * t ^ (R - r1_0)) := by ring
          _ < t ^ r1_0 * |(leadQ : ℝ) + t * evalPoly rest1 t| :=
              mul_lt_mul_of_pos_left hstrict hpos_r
      linarith
    -- Step 8: (C4b) rules out `(t1, t0]`
    exact checkIvsCover'_sound_lt c1Poly c2Poly B1 B2 R t0 hB1_nn hB2_nn cert.ivs t1 hC4b'
      ht1_lt_t ht_le_t0 hP1_bd hP2_bd
  · rw [ite_eq_right (by simpa using hpre)] at hver
    exact absurd hver Bool.false_ne_true

end Jesmanowicz.RungeEngine
