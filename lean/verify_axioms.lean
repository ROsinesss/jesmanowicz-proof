import Jesmanowicz.Main

/-!
# Type & Axiom Verification Script (Plan B, Package 2 — Unconditional!)

Run inside the upstream `openai/math/lean` workspace after `lake build Jesmanowicz.Main`:
```sh
lake env lean verify_axioms.lean
```
Expected axioms for `Jesmanowicz.jesmanowicz_general`:
ONLY `[propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.trustCompiler]`
(ZERO `sorryAx`, ZERO custom axioms, ZERO hypotheses!).
-/

#check @Jesmanowicz.jesmanowicz_general
#print axioms Jesmanowicz.jesmanowicz_general

#check @Jesmanowicz.globalHeight
#print axioms Jesmanowicz.globalHeight

#check @Jesmanowicz.RungeEngine.runge_cert_elim
#print axioms Jesmanowicz.RungeEngine.runge_cert_elim

#check @Jesmanowicz.RungeCerts.prim_small13_X_bound
#print axioms Jesmanowicz.RungeCerts.prim_small13_X_bound

#check @Jesmanowicz.RungeCerts.scaled_runge11_X_bound
#print axioms Jesmanowicz.RungeCerts.scaled_runge11_X_bound

#check @Jesmanowicz.FiniteScan.prim_bounded_elim
#print axioms Jesmanowicz.FiniteScan.prim_bounded_elim

#check @Jesmanowicz.FiniteScan.prim_char0_13_elim
#print axioms Jesmanowicz.FiniteScan.prim_char0_13_elim

#check @Jesmanowicz.FiniteScan.scaled_bounded_elim
#print axioms Jesmanowicz.FiniteScan.scaled_bounded_elim

#check @Jesmanowicz.FiniteScan.scaled_runge_11_elim
#print axioms Jesmanowicz.FiniteScan.scaled_runge_11_elim

#check @Jesmanowicz.Reduction.partition_55_counts
#print axioms Jesmanowicz.Reduction.partition_55_counts

#check @Jesmanowicz.Reduction.partition_55_cover
#print axioms Jesmanowicz.Reduction.partition_55_cover
