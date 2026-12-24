import LogicUnity.CrossRepo.RoadWeakBaseOccCmp
import LogicUnity.CrossRepo.RoadWeakBaseOccSen
import LogicUnity.CrossRepo.RoadWeakBaseSenClo
import LogicUnity.CrossRepo.RoadWeakBaseSenNam
import LogicUnity.CrossRepo.RoadWeakBaseNamStd
import LogicUnity.CrossRepo.RoadWeakBaseReaSen
import LogicUnity.CrossRepo.RoadWeakBaseClrSen
import LogicUnity.CrossRepo.RoadWeakBaseMifSen
import LogicUnity.CrossRepo.RoadWeakBaseDrvRca
import LogicUnity.CrossRepo.RoadWeakBaseHndSen
import LogicUnity.CrossRepo.RoadWeakBaseHndNam
import LogicUnity.CrossRepo.RoadWeakBaseHndPla
import LogicUnity.CrossRepo.RoadWeakBaseHndAca
import LogicUnity.CrossRepo.RoadWeakBaseOmcSen
import LogicUnity.CrossRepo.RoadWeakBaseOmcRec
import LogicUnity.CrossRepo.RoadWeakBaseOmcMin
import LogicUnity.CrossRepo.RoadWeakBaseOmcBel
import LogicUnity.CrossRepo.RoadWeakBaseRebLow
import LogicUnity.CrossRepo.RoadWeakBaseRebSen
/-! written by `mkpage.py`: the names on the page `lanes/main/weak-base/EXPOSITION.md` -/
open LogicUnity.CrossRepo
#check @WeakBase.Mif.every_prv
#print axioms WeakBase.Mif.every_prv
#check @WeakBase.Syn.level_prv
#print axioms WeakBase.Syn.level_prv
#check @WeakBase.rep_names
#print axioms WeakBase.rep_names
#check @WeakBase.uniq_names
#print axioms WeakBase.uniq_names
#check @WeakBase.occ_names
#print axioms WeakBase.occ_names
#check @WeakBase.leaD_ex
#print axioms WeakBase.leaD_ex
#check @WeakBase.cmp_names
#print axioms WeakBase.cmp_names
#check @WeakBase.agree_names
#print axioms WeakBase.agree_names
#check @WeakBase.rec_names
#print axioms WeakBase.rec_names
#check @WeakBase.Syn.full_prv
#print axioms WeakBase.Syn.full_prv
#check @WeakBase.good_iff_least
#print axioms WeakBase.good_iff_least
#check @WeakBase.Clr.rest_prv
#print axioms WeakBase.Clr.rest_prv
#check @WeakBase.Clr.seed_least
#print axioms WeakBase.Clr.seed_least
#check @WeakBase.Clr.min_ex
#print axioms WeakBase.Clr.min_ex
#check @WeakBase.Clr.ord_zero
#print axioms WeakBase.Clr.ord_zero
#check @WeakBase.Clr.ord_succ
#print axioms WeakBase.Clr.ord_succ
#check @WeakBase.Clr.ord_lim
#print axioms WeakBase.Clr.ord_lim
#check @WeakBase.Mif.finX_prv
#print axioms WeakBase.Mif.finX_prv
#check @WeakBase.Mif.min_list
#print axioms WeakBase.Mif.min_list
#check @WeakBase.Syn.wo_prv_aca
#print axioms WeakBase.Syn.wo_prv_aca
#check @WeakBase.Syn.bs2_coll
#print axioms WeakBase.Syn.bs2_coll
#check @WeakBase.wo_iff
#print axioms WeakBase.wo_iff
#check @WeakBase.Syn.wo_prv
#print axioms WeakBase.Syn.wo_prv
#check @WeakBase.ca_iff_clos
#print axioms WeakBase.ca_iff_clos
#check @WeakBase.More.ca_iff_closD
#print axioms WeakBase.More.ca_iff_closD
#check @WeakBase.Syn.clos_prv
#print axioms WeakBase.Syn.clos_prv
#check @WeakBase.min_iff
#print axioms WeakBase.min_iff
#check @WeakBase.Syn.min_prv
#print axioms WeakBase.Syn.min_prv
#check @WeakBase.Clr.any_iff
#print axioms WeakBase.Clr.any_iff
#check @WeakBase.Clr.any_prv
#print axioms WeakBase.Clr.any_prv
#check @WeakBase.Std.closedB_true
#print axioms WeakBase.Std.closedB_true
#check @WeakBase.Std.copB_true
#print axioms WeakBase.Std.copB_true
#check @WeakBase.least_sup
#print axioms WeakBase.least_sup
#check @WeakBase.Syn.supB_prv
#print axioms WeakBase.Syn.supB_prv
#check @WeakBase.ca_iff_mul
#print axioms WeakBase.ca_iff_mul
#check @WeakBase.Syn.mul_prv
#print axioms WeakBase.Syn.mul_prv
#check @WeakBase.lea_iff
#print axioms WeakBase.lea_iff
#check @WeakBase.Syn.lea_prv
#print axioms WeakBase.Syn.lea_prv
#check @WeakBase.cmp_iff
#print axioms WeakBase.cmp_iff
#check @WeakBase.Syn.cmp_prv
#print axioms WeakBase.Syn.cmp_prv
#check @WeakBase.occ_iff
#print axioms WeakBase.occ_iff
#check @WeakBase.Syn.occB_prv
#print axioms WeakBase.Syn.occB_prv
#check @WeakBase.cmpP_iff
#print axioms WeakBase.cmpP_iff
#check @WeakBase.Syn.cmpP_prv
#print axioms WeakBase.Syn.cmpP_prv
#check @WeakBase.Hnd.minB_iff
#print axioms WeakBase.Hnd.minB_iff
#check @WeakBase.Hnd.minB_prv
#print axioms WeakBase.Hnd.minB_prv
#check @WeakBase.Hnd.leaFB_iff
#print axioms WeakBase.Hnd.leaFB_iff
#check @WeakBase.Hnd.leaF_prv
#print axioms WeakBase.Hnd.leaF_prv
#check @WeakBase.Hnd.pw_iff
#print axioms WeakBase.Hnd.pw_iff
#check @WeakBase.Hnd.pw_prv
#print axioms WeakBase.Hnd.pw_prv
#check @WeakBase.Omc.sup_ex
#print axioms WeakBase.Omc.sup_ex
#check @WeakBase.Omc.supM_prv
#print axioms WeakBase.Omc.supM_prv
#check @WeakBase.Omc.all_mul
#print axioms WeakBase.Omc.all_mul
#check @WeakBase.Omc.leaM_prv
#print axioms WeakBase.Omc.leaM_prv
#check @WeakBase.Omc.cmpPM_prv
#print axioms WeakBase.Omc.cmpPM_prv
#check @WeakBase.Omc.occM_prv
#print axioms WeakBase.Omc.occM_prv
#check @WeakBase.Omc.minM_iff
#print axioms WeakBase.Omc.minM_iff
#check @WeakBase.Omc.minM_prv
#print axioms WeakBase.Omc.minM_prv
#check @WeakBase.Omc.rec_mul
#print axioms WeakBase.Omc.rec_mul
#check @WeakBase.Omc.rec_add
#print axioms WeakBase.Omc.rec_add
#check @WeakBase.Omc.recM_prv
#print axioms WeakBase.Omc.recM_prv
#check @WeakBase.Omc.recB_prv
#print axioms WeakBase.Omc.recB_prv
#check @WeakBase.Hnd.all_fix
#print axioms WeakBase.Hnd.all_fix
#check @WeakBase.Hnd.min0_iff
#print axioms WeakBase.Hnd.min0_iff
#check @WeakBase.Hnd.minB_fix
#print axioms WeakBase.Hnd.minB_fix
#check @WeakBase.Omc.cmp_all
#print axioms WeakBase.Omc.cmp_all
#check @WeakBase.Res.res_iff
#print axioms WeakBase.Res.res_iff
#check @WeakBase.Res.resM_iff
#print axioms WeakBase.Res.resM_iff
#check @WeakBase.Syn.res_prv
#print axioms WeakBase.Syn.res_prv
#check @WeakBase.Syn.resM_prv
#print axioms WeakBase.Syn.resM_prv
#check @WeakBase.Rea.rea_iff
#print axioms WeakBase.Rea.rea_iff
#check @WeakBase.Rea.reaM_iff
#print axioms WeakBase.Rea.reaM_iff
#check @WeakBase.Syn.rea_prv
#print axioms WeakBase.Syn.rea_prv
#check @WeakBase.Syn.reaM_prv
#print axioms WeakBase.Syn.reaM_prv
#check @WeakBase.Reb.reb_iff
#print axioms WeakBase.Reb.reb_iff
#check @WeakBase.Syn.reb_prv
#print axioms WeakBase.Syn.reb_prv
