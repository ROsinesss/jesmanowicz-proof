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

#check @Jesmanowicz.globalHeight
#print axioms Jesmanowicz.globalHeight

#check @Jesmanowicz.DegreeSixParam.activeQ
#print axioms Jesmanowicz.DegreeSixParam.activeQ

#check @Jesmanowicz.DegreeSixParam.at_C_small
#print axioms Jesmanowicz.DegreeSixParam.at_C_small

#check @Jesmanowicz.DegreeSixGlobal.at_J_small
#print axioms Jesmanowicz.DegreeSixGlobal.at_J_small

#check @Jesmanowicz.DegreeSixGlobal.degreeSixQ_of_global
#print axioms Jesmanowicz.DegreeSixGlobal.degreeSixQ_of_global

#check @Jesmanowicz.FiberParam.four_minM
#print axioms Jesmanowicz.FiberParam.four_minM

#check @Jesmanowicz.FiberGlobalParam.fiberQ_on_PrimSum
#print axioms Jesmanowicz.FiberGlobalParam.fiberQ_on_PrimSum

#check @Jesmanowicz.Reduction.scaled_beal_core
#print axioms Jesmanowicz.Reduction.scaled_beal_core

#check @Jesmanowicz.Reduction.partition_55_counts
#print axioms Jesmanowicz.Reduction.partition_55_counts

#check @Jesmanowicz.Reduction.partition_55_cover
#print axioms Jesmanowicz.Reduction.partition_55_cover

#check @Jesmanowicz.Elementary.primitive_z_le_two
#print axioms Jesmanowicz.Elementary.primitive_z_le_two

#check @Jesmanowicz.Elementary.scaled_reduction
#print axioms Jesmanowicz.Elementary.scaled_reduction

#check @Jesmanowicz.Elementary.scaled_beal_elim
#print axioms Jesmanowicz.Elementary.scaled_beal_elim

#check @Jesmanowicz.Elementary.primitive_K_eq_z_add_one_bound
#print axioms Jesmanowicz.Elementary.primitive_K_eq_z_add_one_bound
