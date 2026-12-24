import LogicUnity.CrossRepo.RoadWeakBaseCltTrue
import LogicUnity.CrossRepo.RoadWeakBaseCltGood
import LogicUnity.CrossRepo.RoadWeakBaseCltOrd
import LogicUnity.CrossRepo.RoadWeakBaseCltMin
import LogicUnity.CrossRepo.RoadWeakBaseOmega
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Std
set_option pp.fieldNotation false
set_option format.width 220
#check @ax_dp
#check @dp_ax
#check @copD_true
#check @leaD_true
#check @sdN_true
#check @shf_true
#check @keeps_true
#check @cmp_true
#check @wo_true
#check @good_true
#check @bsig2_std
#check @rec_ex
#check @sort_ex
#check @exists_seq
#check @ca_iff_ranges
#print axioms cmp_true
#print axioms ax_dp
#print axioms keeps_true
