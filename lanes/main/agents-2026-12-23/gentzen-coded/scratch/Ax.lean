import LogicUnity.CrossRepo.RoadWeakBaseGtzHilSen
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilStd
open Lean Elab Command LogicUnity.CrossRepo.WeakBase.Gtz.Hil
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ax : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (env.header.moduleNames[i.toNat]!.toString.splitOn "RoadWeakBaseGtzHil").length > 1 then
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"{toString n} declarations, axioms: {toString ax.toList}"
#check @hf_iff
#check @tr_ins
#check @ins_nxt
#check @oc_tr
#check @ex_ind
#check @idn_fm
#check @hder_ax
#check @hder_mp
#check @hder_gen
#check @hder_cases
#check @hder_k13
#check @hder_hf
#check @ax_dv
#check @hder_der
#check @hder_bot
#check @tru_paSent
#check @pat_pa_prv
#check @eps_pa_prv
#check @nd_pa_prv
#check @paSent_nat
#check @k18_prv
#check @tr_inj
#check @rc_inst
#check @ro_next
#check @pa_hder
#check @rF_surj
#check @rF_inj
#check @hder_pa
#check @pa_iff
#print axioms hder_der
#print axioms eps_pa_prv
#print axioms nd_pa_prv
#print axioms pa_iff
