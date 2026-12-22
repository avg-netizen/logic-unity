import LogicUnity.CrossRepo.ImageCoreCrossingSignedLimit

/-!
# The first reappearance of a triple after a failed roof
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

/-- The roof z is the first place strictly after a failed test
p where the triple is again true. -/
structure ReturnAt (a b p z : Ω) : Prop where
  before : b < p
  above : p < z
  holds : Fact [a,b,z] 1
  gap : ∀ x, p ≤ x → x < z → ¬Fact [a,b,x] 1

theorem first_return (bp : b < p) (py : p ≤ y)
    (n : ¬Fact [a,b,p] 1) (h : Fact [a,b,y] 1) :
    ∃ z ≤ y, ReturnAt a b p z := by
  let U := {z | p ≤ z ∧ Fact [a,b,z] 1}
  have i : y ∈ U := ⟨py,h⟩
  let z := wellFounded_lt.min U ⟨_,i⟩
  have k : z ∈ U := wellFounded_lt.min_mem U _
  exact ⟨z,wellFounded_lt.min_le i,bp,k.1.lt_of_ne (fun e => n (e.symm ▸ k.2)),k.2,
    fun _ l m v => wellFounded_lt.not_lt_min U (show _ ∈ U from ⟨l,v⟩) m⟩

omit [WellFoundedLT Ω] in
private theorem lt_guard (e : p ⋖ z) (v : q < z) : q ≤ p :=
  le_of_not_gt (e.2 · v)

theorem ReturnAt.limit (u : ReturnAt a b p z) (q) : ¬q ⋖ z := by
  intro e
  have pq := lt_guard e u.above
  exact u.gap q pq e.1 (shorten_one u.holds e (u.before.trans_le pq))

theorem ReturnAt.inactive (u : ReturnAt a b p z) : ¬Active z := by
  intro t
  obtain ⟨y,i,j,v⟩ := (t.returns (xs:=[a,b]) u.holds).recurs.above u.above
  exact u.gap _ j.le i v

theorem triple_local_cap (u : Fact [a,b,z] 1) (bp : b < p) (pz : p ≤ z)
    (at' : a < t) (k : Local t p z) : Fact [a,b,p] 1 := by
  obtain ⟨ab,bz⟩ := triple_shape u
  apply (triple_iff ab bp).mpr
  intro F j lim
  obtain ⟨f,h,e,w⟩ := (triple_iff ab bz).mp u F j (fun _ i => (lim _ i).trans_le pz)
  have r (y) (i : y ∈ F.image f) : y < z := by
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp i
    exact w _ m
  obtain ⟨g,v,q⟩ := k _ r
  have m (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨g ∘ f,posCopy_comp le_rfl h m (posCopy_mono_param at'.le v),
    v.2.1 _ (m _ j) (e.trans_lt at') |>.trans e,fun _ i => q _ (m _ i)⟩

theorem ReturnAt.blocks (u : ReturnAt a b p z) (at' : a < t) (qz : q < z) :
    ¬Local t q z := by
  intro k
  have w := max_lt u.above qz
  exact u.gap _ (le_max_left ..) w
    (triple_local_cap u.holds (u.before.trans_le (le_max_left ..)) w.le at'
      (k.mono le_rfl (le_max_right ..) le_rfl))

theorem ReturnAt.stops (u : ReturnAt a b p z) (at' : a < t) (tz : t < z) :
    ¬ Reach t z := fun h => u.blocks at' tz h.2

theorem ReturnAt.crossing (u : ReturnAt a b p z) (h : Fact zs l) (m : l+2 ≤ zs.length)
    (n : ∃ x ∈ zs, x < z) (i : y ∈ zs.dropLast) (k : z ≤ y) :
    ∃ x ≤ a, zs.head? = some x := by
  obtain ⟨x,_,v,g,j,_⟩ := crossing_drop h m n i k
  exact ⟨_,le_of_not_gt (fun e => u.stops e v g),j⟩

theorem ReturnAt.losses (u : ReturnAt a b p z) (qz : q < z) :
    ∃ t, q < t ∧ t < z ∧ UnitLoss reg (stepUp reg a) t := by
  have j := cov_step reg q
  have r := (le_of_not_gt (j.2 qz)).lt_of_ne (fun e => u.limit _ (e ▸ j))
  obtain ⟨t,m,k,w⟩ := ImageCoreCrestNextLoss.exists_unitLoss_of_not_local reg
    (u.blocks (cov_step reg a).1 r)
  exact ⟨_,j.1.trans_le m,k,w⟩

theorem ReturnAt.loss (u : ReturnAt a b p z) :
    UnitLoss reg (stepUp reg b) z := by
  intro k
  have ab := (triple_shape u.holds).1
  obtain ⟨w,i,j,v⟩ := u.losses reg u.above
  obtain ⟨A,m,t,g⟩ := v.guard reg
  let H := insert z (insert a (insert b A))
  have sub : A ⊆ H := fun _ e => by simp [H,e]
  have bz := u.before.trans u.above
  have lim (x) (l : x ∈ H) : x < stepUp reg z := by
    apply lt_of_le_of_lt _ (cov_step reg z).1
    simp only [H,Finset.mem_insert] at l
    rcases l with rfl|rfl|rfl|l
    exacts [le_rfl,(ab.trans bz).le,bz.le,(m _ l).trans j.le]
  obtain ⟨f,h,e⟩ := k H lim
  have l := (cov_step reg b).1
  have r := h.2.2 [a,b,z] 1 (by simp [H]) u.holds
  simp only [List.map_cons,List.map_nil,h.2.1 _ (by simp [H]) (ab.trans l),
    h.2.1 _ (by simp [H]) l] at r
  have w' := g f (posCopy_mono_param (le_of_not_gt ((cov_step reg a).2 (ab.trans l)))
    (posCopy_mono_subset h sub))
  exact u.gap _ (i.le.trans (w'.trans (h.1 _ (sub t) _ (by simp [H]) j).le))
    (e _ (by simp [H])) r

#print axioms ReturnAt.loss
#print axioms first_return
#print axioms ReturnAt.limit
#print axioms ReturnAt.inactive
#print axioms triple_local_cap
#print axioms ReturnAt.blocks
#print axioms ReturnAt.stops
#print axioms ReturnAt.crossing
#print axioms ReturnAt.losses

end LogicUnity.CrossRepo.ImageCoreCofinalLift
