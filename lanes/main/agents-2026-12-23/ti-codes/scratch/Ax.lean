import LogicUnity.CrossRepo.RoadWeakBaseRasHilSen
import LogicUnity.CrossRepo.RoadWeakBaseRasUni
open LogicUnity.CrossRepo.WeakBase
#print axioms Ras.nd_tc_prv
#print axioms Ras.gf_tc_prv
#print axioms Ras.sat_chi
#print axioms Ras.sat_unique
#print axioms Ras.sat_iff_lt
#print axioms Ras.cx_lt
#print axioms Ras.cLt_sh
#print axioms Ras.Hil.nd_uc_prv
#print axioms Ras.Hil.gf_uc_prv
#print axioms Ras.Hil.tc_uc_prv
#print axioms Ras.Hil.ucSent_nat
#print axioms Ras.Hil.hder_cx
#print axioms Ras.Hil.ti1_prv
#check @Ras.Hil.nd_uc_prv
#check @Ras.nd_tc_prv
#check @Ras.sat_unique
#eval Ras.pgs.length
#eval Ras.cla.length
