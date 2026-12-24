import LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen
/-! which modules of the project the main theorems of the module use (statement and proof) -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let ns := `LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen
  let mut seen : Std.HashSet Name := {}
  let mut st := [ns ++ `bases_below_phi_omega,ns ++ `fixed_rule_below_phi_omega,ns ++ `succ_rule_below_phi_omega,ns ++ `fs_fVeb_zero,ns ++ `fs_phi_omega,ns ++ `core_entries_phi_omega,ns ++ `phi_omega_lt_coreBound]
  let mut ms : Std.HashMap Name Nat := {}
  while !st.isEmpty do
    let n := st.head!; st := st.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if m.getRoot == `Mathlib || m.getRoot == `Init || m.getRoot == `Lean || m.getRoot == `Std || m.getRoot == `Batteries then continue
    ms := ms.insert m ((ms.getD m 0)+1)
    if let some c := env.find? n then for u in c.getUsedConstantsAsSet do st := u :: st
  logInfo m!"{ms.size} modules: {ms.toList.map fun (m,k) => (m.getString!,k)}"
