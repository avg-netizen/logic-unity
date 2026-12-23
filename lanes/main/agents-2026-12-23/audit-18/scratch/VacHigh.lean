import LogicUnity.CrossRepo.RoadCrossRootOpsHighOrd
/-! Audit 18: small checks of the definitions `VStep`, `Dl`, `RelA`. Not a library module. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open Shape (LiftEmb VStep)
/-- The exception occurs: a map against the order by rows. -/
example : LiftEmb topU topV ∧ Dl topV topU ∧ VStep topU topV := ⟨noV_needed.2.2.2,by
  obtain ⟨p,q,⟨x,y,r,s,l,_⟩,_⟩ := noV_needed
  exact rank_dl p q r s l,noV_step⟩
/-- The order alone, without any map of rows, is decidable, monotone, and a well-quasi-order on the chain cones. -/
theorem order_alone (P : ℕ → Pat) (hP : ∀ i, InCh (P i)) : ∃ i j, i < j ∧ ¬ Dl (P j) (P i) := by
  obtain ⟨i,j,l,w⟩ := reach_wqo fun i => ⟨P i,hP i⟩
  refine ⟨i,j,l,fun D => ?_⟩
  obtain ⟨w',ne⟩ := (dl_iff (hP i) (hP j)).mp D
  exact D.asymm (hP j) (hP i) (reach_dl (hP j) w ne.symm)
theorem order_mono {P Q : Pat} {x z : Ordinal.{0}} (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (H : ¬ Dl Q P) : x ≤ z := by
  by_contra! c; exact H (rank_dl hP hQ r r' c)
/-- From `C` on `LiftEmb` holds between different tapes of the chain bases: a beginning of a tape. -/
example : LiftEmb (Shape.tape Shape.rootKd 9) (Shape.tape Shape.rootKd 13) := ⟨id,by decide +kernel⟩
#print axioms order_alone
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
