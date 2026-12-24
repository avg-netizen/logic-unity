import LogicUnity.CrossRepo.RoadWeakBaseCltLaw
import LogicUnity.CrossRepo.RoadWeakBaseCltAx
import LogicUnity.CrossRepo.RoadWeakBaseCltReal
import LogicUnity.CrossRepo.RoadWeakBaseCltDat
import LogicUnity.CrossRepo.RoadWeakBaseCltHull
import LogicUnity.CrossRepo.RoadWeakBaseCltOcc
import LogicUnity.CrossRepo.RoadWeakBaseCltRec
import LogicUnity.CrossRepo.RoadWeakBaseCltCmp
import LogicUnity.CrossRepo.RoadWeakBaseCltMin
import LogicUnity.CrossRepo.RoadWeakBaseCltTrue
import LogicUnity.CrossRepo.RoadWeakBaseCltOrd
import LogicUnity.CrossRepo.RoadWeakBaseCltGood
open Lean in
run_meta do
  let env ← getEnv
  let mods : List Name := [`LogicUnity.CrossRepo.RoadWeakBaseCltLaw, `LogicUnity.CrossRepo.RoadWeakBaseCltAx, `LogicUnity.CrossRepo.RoadWeakBaseCltReal, `LogicUnity.CrossRepo.RoadWeakBaseCltDat, `LogicUnity.CrossRepo.RoadWeakBaseCltHull, `LogicUnity.CrossRepo.RoadWeakBaseCltOcc, `LogicUnity.CrossRepo.RoadWeakBaseCltRec, `LogicUnity.CrossRepo.RoadWeakBaseCltCmp, `LogicUnity.CrossRepo.RoadWeakBaseCltMin, `LogicUnity.CrossRepo.RoadWeakBaseCltTrue, `LogicUnity.CrossRepo.RoadWeakBaseCltOrd, `LogicUnity.CrossRepo.RoadWeakBaseCltGood]
  let mut n : Nat := 0
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in (env.header.moduleData[i.toNat]!).constNames do
      let ax ← Lean.collectAxioms c
      n := n + 1
      for a in ax do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do logError m!"{c}: {a}"
  logInfo m!"{n} declarations; an error is shown for any other axiom than propext, Classical.choice, Quot.sound"
set_option pp.funBinderTypes true
open LogicUnity.CrossRepo.WeakBase
#check @clt_real
#check @axm_of_closed
#check @ax_of_closed
#check @closed_of_ax
#check @axD_iff
#check @copD_iff
#check @cop_closed
#check @copD_closed
#check @sig_axD
#check @hull
#check @uniq_names
#check @iso_names
#check @rep_names
#check @sdN_ex
#check @occ_names
#check @rec_names
#check @shift_uniq
#check @shf_uniq
#check @leaD_ex
#check @least_of_good
#check @good_iff_least
#check @can_ex
#check @can_least
#check @can_uniq
#check @can_fun
#check @can_ren
#check @lea_first
#check @cmpS_mem
#check @cmp_names
#check @cmp_wo
#check @agree_names
#check @bsig2_iff
#check @min_iff
#check @pw_wo
#check @names_wo
#check @ca_of_wo
#check @wo_iff
#check @no_least_all
#check @Std.ax_dp
#check @Std.dp_ax
#check @Std.copD_true
#check @Std.leaD_true
#check @Std.sdN_true
#check @Std.shf_true
#check @Std.cmp_true
#check @Std.bsig2_std
#check @Std.wo_true
#check @Std.good_true
#check @Std.keeps_true
#print RS
#print Axm
#print Agree
#print relT
#print datR
#print Fm
#print AxD
#print CopD
#print Sdp
#print SdN
#print Inc
#print Shf
#print KeepsD
#print LeaD
#print Low
#print Can
#print CmpS
#print GoodO
#print BSig2
#print MinCop
#print SigmaCA
#print WO
#print NoDescent
#print NmD
#print NmL
#print Std.Dp
#print Std.fsR
#print Std.Cod
#print Std.Tp
