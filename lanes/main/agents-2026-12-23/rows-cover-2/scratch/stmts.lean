import LogicUnity.CrossRepo.RoadMixedRowsProg
open LogicUnity.CrossRepo.MixedRows LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
example (u v : QiCode) (h : RCov u.val v.val) : ¬ before v u := not_before h
example (f : ℕ → QiCode) : ∃ i j, i < j ∧ RCov (f i).val (f j).val := rcov_wqo f
example (U V : Pat) : RCov U V ↔ ∃ f, IsMap (read U) (read V) f := Iff.rfl
#print IsMap
#check @read_code
#check @rcov_iff
#check @rcovB_iff
#check @le_of_rcov
#check @rcov_antisymm
#check @no_descent
#check @RCov.trans
#print axioms not_before
#print axioms rcov_wqo
#print axioms read_code
#print axioms rcovB_iff
