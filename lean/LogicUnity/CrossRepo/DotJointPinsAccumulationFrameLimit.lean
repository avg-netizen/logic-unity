import LogicUnity.CrossRepo.DotJointPinsAccumulationFrameInactive
import LogicUnity.CrossRepo.JointPinsClosureLocalCofinal
import LogicUnity.CrossRepo.JointPinsClosureClusterAdvance

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFrameLimit

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le)
open DotJointPinsAccumulationPlainFrame

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a h : Ω}

/-- A same-horizon chain cannot disappear into its horizon. Its accumulation
point retains every earlier plain row and has no proper incoming pin. This
describes the actual limit case that a transfinite argument would need. -/
theorem frame_limit (da : d < a) (gd : o < d) (ah : a ≤ h)
    (C : ∀ z < a, ∃ r, z < r ∧ r < a ∧
      IsGreatest {v | Reach r v} h ∧ AnyMotion (o) d r ∧
      PlainAnchor d r t δ ∧ PlainPrior d r t δ) :
    a < h ∧ IsGreatest {v | Reach a v} h ∧ ReachCofinal a a ∧
      AnyMotion (o) d a ∧ PlainPrior d a t δ ∧ ¬IncomingPin d a := by
  have CF : ReachCofinal a h := fun z hz => by
    obtain ⟨r, Z, A, T, _⟩ := C z hz
    exact ⟨r,Z,A,T.1⟩
  have CA : ReachCofinal a a := fun z hz => by
    obtain ⟨r, Z, A, T⟩ := CF z hz
    exact ⟨r,Z,A,T.lower A.le ah⟩
  obtain ⟨r, _, ra, T, _⟩ := C d da
  have Rra : Reach r a := (show Reach r h from T.1).lower ra.le ah
  have Top : IsGreatest {v | Reach a v} h :=
    ⟨CF.closed hreg da ah, fun _ R => T.2 (reach_trans Rra R)⟩
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
  have M : AnyMotion (o) d a := ⟨k,motion_at_sup hreg gd da K (fun z hz => by
    obtain ⟨v,Z,A,Q,Mv,_⟩ := C z hz
    exact ⟨v,Z,(show Reach v h from Q.1).lower A.le ah,Mv⟩)⟩
  refine ⟨CA.below_max hreg ra Rra T,Top,CA,M,?_,?_⟩
  · intro b db ba R
    obtain ⟨v,B,A,TopV,_,_,Pr⟩ := C b ba
    exact Pr _ db B (R.lower B.le A.le)
  · rintro ⟨b,P⟩
    obtain ⟨v,B,A,TopV,_,An,_⟩ := C b P.lt
    exact An.no_incoming ⟨_,P.trim hreg B ((show Reach v h from TopV.1).lower A.le ah)⟩

/-- Earlier frame rows give the full floor below the limit, without any
assumption that the accumulation point itself has an ordinary row. -/
theorem frame_limit_floor (U : QuietObstruction q d t δ)
    (da : d < a) (ah : a ≤ h)
    (C : ∀ z < a, ∃ r, z < r ∧ r < a ∧
      IsGreatest {v | Reach r v} h ∧ AnyMotion (o) d r ∧
      PlainAnchor d r t δ ∧ PlainPrior d r t δ)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (R : Reach a (y i)) (yt : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d) :
    a ≤ x i ∧ ∀ m ≤ n, x m < a → x m = y m := by
  have gd : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨_,_,CA,M,Pr,N⟩ := frame_limit hreg da gd ah C
  exact cofinal_origin_floor hreg CA U M (PlainPrior.source_rows hreg Pr) e V si R yt Md
    (fun _ P => (N ⟨_,P⟩).elim)

#print axioms frame_limit
#print axioms frame_limit_floor
end LogicUnity.CrossRepo.DotJointPinsAccumulationFrameLimit
