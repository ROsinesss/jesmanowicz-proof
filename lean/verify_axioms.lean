import Jesmanowicz.Main

/-!
# Type & Axiom Verification Script (Plan B, Package 1)

Run inside the upstream `openai/math/lean` workspace after `lake build Jesmanowicz.Main`:
```sh
lake env lean verify_axioms.lean
```
Expected axioms for every theorem: ONLY standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — NO `sorryAx`, NO `Lean.ofReduceBool`,
NO custom axioms.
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

#check @Jesmanowicz.DegreeSixGlobal.degreeSixQ_of_global_opt
#print axioms Jesmanowicz.DegreeSixGlobal.degreeSixQ_of_global_opt

#check @Jesmanowicz.FiberParam.four_minM
#print axioms Jesmanowicz.FiberParam.four_minM

#check @Jesmanowicz.FiberGlobalParam.fiberQ_on_PrimSum
#print axioms Jesmanowicz.FiberGlobalParam.fiberQ_on_PrimSum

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

#check @Jesmanowicz.PrimitiveElementary.primitive_sec53_c_le_7168
#print axioms Jesmanowicz.PrimitiveElementary.primitive_sec53_c_le_7168

#check @Jesmanowicz.PrimitiveElementary.primitive_K_eq_2z_sub_1_elim_3_to_8
#print axioms Jesmanowicz.PrimitiveElementary.primitive_K_eq_2z_sub_1_elim_3_to_8

#check @Jesmanowicz.ScaledElementary.scaled_gcd12_elim
#print axioms Jesmanowicz.ScaledElementary.scaled_gcd12_elim

#check @Jesmanowicz.ScaledElementary.scaled_rK18_elim
#print axioms Jesmanowicz.ScaledElementary.scaled_rK18_elim

#check @Jesmanowicz.HexFiberAnalytic.primitive_z_ge_19_elim
#print axioms Jesmanowicz.HexFiberAnalytic.primitive_z_ge_19_elim

#check @Jesmanowicz.HexFiberAnalytic.primitive_z_ge_18_s_ge_2_elim
#print axioms Jesmanowicz.HexFiberAnalytic.primitive_z_ge_18_s_ge_2_elim

#check @Jesmanowicz.HexFiberAnalytic.scaled_z_ge_18_elim
#print axioms Jesmanowicz.HexFiberAnalytic.scaled_z_ge_18_elim

#check @Jesmanowicz.HexFiberAnalytic.scaled_z7_s1_elim
#print axioms Jesmanowicz.HexFiberAnalytic.scaled_z7_s1_elim

#check @Jesmanowicz.HexFiberAnalytic.scaled_hexFib8_bounds
#print axioms Jesmanowicz.HexFiberAnalytic.scaled_hexFib8_bounds
