import Jesmanowicz.Main

/-!
# Type & Axiom Verification Script

Run inside the upstream `openai/math/lean` workspace after `lake build Jesmanowicz.Main`:
```sh
lake env lean verify_axioms.lean
```
Expected axioms for every theorem: only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — no `sorryAx`, no custom axioms.
-/

#check @Jesmanowicz.jesmanowicz_general
#print axioms Jesmanowicz.jesmanowicz_general

#check @Jesmanowicz.DegreeSixParam.activeQ
#print axioms Jesmanowicz.DegreeSixParam.activeQ

#check @Jesmanowicz.DegreeSixParam.at_C_small
#print axioms Jesmanowicz.DegreeSixParam.at_C_small

#check @Jesmanowicz.FiberParam.four_minM
#print axioms Jesmanowicz.FiberParam.four_minM

#check @Jesmanowicz.Reduction.scaled_beal_core
#print axioms Jesmanowicz.Reduction.scaled_beal_core

#check @Jesmanowicz.Reduction.partition_55_counts
#print axioms Jesmanowicz.Reduction.partition_55_counts

#check @Jesmanowicz.Reduction.partition_55_cover
#print axioms Jesmanowicz.Reduction.partition_55_cover
