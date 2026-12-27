import OAI.NumberTheory.Beal.Cyclic.FiberGlobal
import OAI.NumberTheory.Beal.Cyclic.FiberLocal
import OAI.NumberTheory.Beal.Cyclic.Global
import OAI.NumberTheory.Beal.Cyclic.Score

/-!
# Parameterized `Fiber.four` / `Fiber.six` for Arbitrary `q > 1`

Directly generalizes `FiberLocal.lean` and `FiberGlobal.lean` by replacing the fixed
constant `F.q` (`21/8` for `four`, `31/8` for `six`) with an arbitrary parameter `q > 1`.
As audited in `FiberLocal.lean`, the only lemma using `F.q` directly is `one_lt_q : 1 < F.q`
and `Valid.tame`; `Safe` and `compensate` are completely independent of `q`.

Explicitly preserves `F.minM ≤ M`:
- `Fiber.four`: `4 ≤ M`;
- `Fiber.six`:  `3 ≤ M`.
-/

noncomputable section
set_option autoImplicit false

namespace Jesmanowicz.FiberParam

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.Fiber

/-- Parameterized unit gain at arbitrary `q > 1`. -/
def unitGainQ (F : Fiber) (q M : ℝ) (short : Bool) : ℝ :=
  score q (F.s.weightLog short) 1 ((M - 1) / M)

/-- Parameterized validity criterion preserving `F.minM ≤ M` verbatim
    (`4 ≤ M` for `Fiber.four`, `3 ≤ M` for `Fiber.six`). -/
structure ValidQ (F : Fiber) (q M j : ℝ) : Prop where
  one_lt_q : 1 < q
  lower : F.minM ≤ M
  capped : j ≤ F.cap * ((M - 1) / M)
  tame : 2 * j ≤ unitGainQ F q M true + unitGainQ F q M F.same

/-- Parameterized expense term at arbitrary `q > 1`. -/
def expenseQ (F : Fiber) (q : ℝ) (count : ℕ) : ℝ :=
  F.s.delta + max 0 (log (F.d * count) + budget q) + F.totalLoss

/-- Specialization check: for `F = Fiber.four`, `ValidQ` enforces `4 ≤ M`. -/
lemma four_minM {q M j : ℝ} (h : ValidQ Fiber.four q M j) : 4 ≤ M := by
  simpa [Fiber.minM] using h.lower

/-- Specialization check: for `F = Fiber.six`, `ValidQ` enforces `3 ≤ M`. -/
lemma six_minM {q M j : ℝ} (h : ValidQ Fiber.six q M j) : 3 ≤ M := by
  simpa [Fiber.minM] using h.lower

/-- Exact default `q` values recover `Fiber.Valid` and `Fiber.expense` verbatim. -/
lemma valid_of_default {F : Fiber} {M j : ℝ} (h : F.Valid M j) : ValidQ F F.q M j :=
  ⟨F.one_lt_q, h.lower, h.capped, h.tame⟩

lemma expense_eq_default (F : Fiber) (count : ℕ) :
    expenseQ F F.q count = F.expense count := rfl

end Jesmanowicz.FiberParam
