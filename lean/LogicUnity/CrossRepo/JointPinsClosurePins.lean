import LogicUnity.CrossRepo.JointPinsClosureCut

/-!
# Moving a whole interval lacking minimum coordinates

A single unpinned point can be sent strictly down on any finite
positive test. If every point of an interval is unpinned, well-founded
induction sends the entire tested part of that interval below its left
endpoint. Additional positive tests and finitely many lower bounds on
pinned coordinates survive the induction.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {F : Finset Ω}

theorem pin_test (H : PinnedBelowBelow a p) :
    ∃ A : Finset Ω, p ∈ A ∧ (∀ r ∈ A, r < a) ∧
      ∀ F : Finset Ω, A ⊆ F → ∀ f : Ω → Ω, PosCopy a d F f → p ≤ f p := by
  classical
  obtain ⟨k,D,i,⟨w,v,rfl,t⟩,m⟩ := H
  let A := Finset.univ.image w
  have h (j) : w j ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨A,h _,?_,?_⟩
  · intro r j
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp j
    exact (v.1.monotone (Fin.le_last u)).trans_lt t
  intro F u f R
  exact m _ (v.map (fun j => u (h j)) R.mono R.keep) (R.bound _ (u (h _)))

include hreg in
theorem shrink_unpinned (H : ¬PinnedBelowBelow a p) (j : p ∈ F)
    (l : ∀ r ∈ F, r < a) :
    ∃ f, PosCopy a (o) F f ∧ f p < p := by
  obtain ⟨k,w,D,b,e,v⟩ := diagram (show F.Nonempty from ⟨p,j⟩)
  obtain ⟨i,rfl⟩ : ∃ i, w i = p := by
    change p ∈ Set.range w
    rwa [b]
  have g : w (Fin.last k) < a := l _ (by
    change w _ ∈ (F : Set Ω)
    rw [←b]
    exact Set.mem_range_self _)
  have h : ¬ ∀ y, Realizes D y → y (Fin.last k) < a → w i ≤ y i :=
    fun r => H ⟨k,D,i,⟨w,e,rfl,g⟩,r⟩
  push Not at h
  obtain ⟨y,R,t,u⟩ := h
  obtain ⟨f,h,V⟩ := v _ R
  exact ⟨f,V _ _ t (fun z _ r => (no_bottom hreg z r).elim),(h _).trans_lt u⟩

def Vacant (a b c : Ω) := ∀ r, b ≤ r → r < c → ¬PinnedBelowBelow a r

def PinNet (a b : Ω) := ∀ z < b, ∃ r, z ≤ r ∧ r < b ∧ PinnedBelowBelow a r

include hreg in
theorem squeeze (V : Vacant a b c) (j : p ∈ F) (v : p < c) (l : ∀ r ∈ F, r < a) :
    ∃ f, PosCopy a (o) F f ∧ f p < b := by
  classical
  induction p using WellFoundedLT.induction generalizing F with
  | ind p ih =>
    rcases lt_or_ge p b with h|h
    · exact ⟨id,⟨fun _ _ _ _ r => r,fun _ _ _ => rfl,l,fun _ _ _ e _ => e⟩,h⟩
    obtain ⟨f,G,d⟩ := shrink_unpinned hreg (V p h v) j l
    obtain ⟨g,H,r⟩ := ih _ d (Finset.mem_image_of_mem f j) (d.trans v) (by
      intro y u
      obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp u
      exact G.bound _ m)
    exact ⟨g ∘ f,G.comp H,r⟩

include hreg in
theorem squeeze_with_pins (V : Vacant a b c) (j : p ∈ F)
    (v : p < c) (l : ∀ r ∈ F, r < a) (A : Finset Ω)
    (P : ∀ z ∈ A, PinnedBelowBelow a z) :
    ∃ f, PosCopy a (o) F f ∧ f p < b ∧ ∀ z ∈ A, z ≤ f z := by
  classical
  choose U _ L K using fun z : {x // x ∈ A} => pin_test (d:=(o)) (P _ z.property)
  let W := A.attach.biUnion U
  obtain ⟨f,G,q⟩ := squeeze hreg V (Finset.mem_union_left W j) v (by
    intro r m
    rcases Finset.mem_union.mp m with m|m
    · exact l _ m
    obtain ⟨z,_,u⟩ := Finset.mem_biUnion.mp m
    exact L z r u)
  refine ⟨f,G.restrict Finset.subset_union_left,q,?_⟩
  intro z m
  refine K ⟨z,m⟩ _ ?_ f G
  exact fun _ r => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨⟨z,m⟩,Finset.mem_attach _ _,r⟩)

include hreg in
theorem pinned_successor (P : PinnedBelowBelow a b) (j : b ⋖ c) (l : c < a) :
    PinnedBelowBelow a c := by
  classical
  by_contra n
  obtain ⟨W,m,L,K⟩ := pin_test (d:=(o)) P
  obtain ⟨f,R,u⟩ := shrink_unpinned hreg n (Finset.mem_insert_self c W) (by
    intro z v
    exact (Finset.mem_insert.mp v).elim (fun r => r.trans_lt l) (L _))
  have i := Finset.subset_insert c W
  exact j.2 ((K _ i f R).trans_lt (R.mono _ (i m) _ (Finset.mem_insert_self _ _) j.lt)) u

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.squeeze_with_pins
#print axioms LogicUnity.CrossRepo.JointPinsClosure.pinned_successor
