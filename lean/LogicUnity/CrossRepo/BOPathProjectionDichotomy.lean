import LogicUnity.CrossRepo.BOPathProjectionTower

/-!
# Only two possible suprema of ranked valid tapes

The larger value is equivalent to the existence of a single ranked
tape whose first M outputs have cofinal ranks among stable inputs.
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}

theorem right_room (v : Valid P) (k : Stable P) (r : HasRankRaw P a) (l : b<ε₀) :
    a+b<stableSup :=
  ((isNormal_add_right _).strictMono l).trans_le (extend_stable v k r)

theorem below_stable (v : Valid P) (k : Stable P) (r : HasRankRaw P a) : a<stableSup := by
  simpa using right_room v k r (b:=0) (cap_lt 0)

theorem below_all (v : Valid P) (r : HasRankRaw P a) : a<allRankSup := by
  have l : (0:O)<ε₀ := cap_lt 0
  exact (lt_add_of_pos_right a l).trans_le (extend_all v r)

theorem stable_extension (e : x<stableSup) (l : b<ε₀) : x+b<stableSup := by
  obtain ⟨p,t⟩ := Ordinal.lt_iSup_iff.mp e
  exact (add_le_add t.le le_rfl).trans_lt
    (right_room p.property.1 p.property.2.1 (value_rank p.property.2.2) l)

theorem all_spectrum :
    (∃ P,Valid P ∧ HasRankRaw P a) ↔ a<allRankSup := by
  constructor
  · rintro ⟨P,v,r⟩
    exact below_all v r
  intro h
  obtain ⟨p,e⟩ := Ordinal.lt_iSup_iff.mp h
  obtain ⟨Q,t,y⟩ := realize_of_le_rank p.property.2.choose_spec e.le
  exact ⟨_,valid_path p.property.1 t,y⟩

theorem stable_spectrum :
    (∃ P,Valid P ∧ Stable P ∧ HasRankRaw P a) ↔ a<stableSup := by
  constructor
  · rintro ⟨P,v,k,r⟩
    exact below_stable v k r
  intro h
  obtain ⟨p,e⟩ := Ordinal.lt_iSup_iff.mp h
  obtain ⟨Q,t,y⟩ := realize_of_le_rank (value_rank p.property.2.2) e.le
  exact ⟨_,valid_path p.property.1 t,stable_path p.property.1 p.property.2.1 t,y⟩

def Cofinal (P : Pat) : Prop :=
  ∀ x<stableSup,∃ Q b,FirstMExit P Q ∧ HasRankRaw Q b ∧ x<b

theorem reaches_cut (v : Valid P) (r : HasRankRaw P a) : stableSup≤a ↔ Cofinal P := by
  constructor
  · intro k x l
    by_contra no
    have t : CoversExits P x := fun Q e b h=>le_of_not_gt fun m=>no ⟨Q,b,e,h,m⟩
    exact (k.trans (shadow_add v r t)).not_gt (stable_extension l (shadow_lt v))
  · intro t
    by_contra! h
    obtain ⟨Q,b,e,d,k⟩ := t _ h
    obtain ⟨x,u,f⟩ := rank_below_reaches r (literal_exit e)
    exact k.not_ge ((hasRankRaw_unique d f).trans_le u)

theorem dichotomy : allRankSup=stableSup ∨ allRankSup=stableSup+ε₀ := by
  rcases stable_below.eq_or_lt with e|h
  · exact .inl e.symm
  obtain ⟨P,v,r⟩ := all_spectrum.mpr h
  exact .inr (le_antisymm upper (extend_all v r))

theorem larger : allRankSup=stableSup+ε₀ ↔ ∃ P,Valid P ∧ Ranked P ∧ Cofinal P := by
  constructor
  · intro e
    have l : stableSup<allRankSup := by rw [e]; exact lt_add_of_pos_right _ (show (0:O)<ε₀ from cap_lt 0)
    obtain ⟨P,v,r⟩ := all_spectrum.mpr l
    exact ⟨P,v,⟨_,r⟩,(reaches_cut v r).mp le_rfl⟩
  · rintro ⟨P,v,⟨a,r⟩,t⟩
    exact le_antisymm upper ((add_le_add ((reaches_cut v r).mpr t) le_rfl).trans (extend_all v r))

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.right_room
#print axioms LogicUnity.CrossRepo.BOPath.Projection.below_stable
#print axioms LogicUnity.CrossRepo.BOPath.Projection.below_all
#print axioms LogicUnity.CrossRepo.BOPath.Projection.stable_extension
#print axioms LogicUnity.CrossRepo.BOPath.Projection.all_spectrum
#print axioms LogicUnity.CrossRepo.BOPath.Projection.stable_spectrum
#print axioms LogicUnity.CrossRepo.BOPath.Projection.reaches_cut
#print axioms LogicUnity.CrossRepo.BOPath.Projection.dichotomy
#print axioms LogicUnity.CrossRepo.BOPath.Projection.larger
