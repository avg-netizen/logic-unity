import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorExact
import LogicUnity.CrossRepo.DotJointPinsReachLimitFirstActualRemote

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitImageSpectrum
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorExact
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b w : Ω} {n i : ℕ} {x y : ℕ → Ω}

def CompressingImage (a w : Ω) (n : ℕ) (x y : ℕ → Ω) (F : Finset Ω) (K : Ω → Prop) :=
  ∃ G f, Response n x y E E G f ∧ F ⊆ G ∧ a ≤ f w ∧ K (f w) ∧
    ∀ z ∈ F, z < w → f z < a

def UniformImage (a w : Ω) (n : ℕ) (x y : ℕ → Ω) (K : Ω → Prop) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) → CompressingImage a w n x y F K

theorem CompressingImage.restrict {F G : Finset Ω} {K L : Ω → Prop}
    (H : CompressingImage a w n x y G K) (FG : F ⊆ G) (KL : ∀ z, K z → L z) :
    CompressingImage a w n x y F L := by
  obtain ⟨H,f,R,I,A,B,C⟩ := H
  exact ⟨H,f,R,FG.trans I,A,KL _ B,fun _ m => C _ (FG m)⟩

/-- The first marked point has a least *uniform* upper image
bound, tested against every finite support. At that bound
there is either a single exact image with all requested lower
points compressed, or genuine cofinal approach from below. -/
theorem first_marked_image_spectrum
    (s : i < n) (AW : a < w) (WY : w ≤ y i) (Hroof : y i < y n)
    (Mark : Marked (Response n x y E E) (y n) a w)
    (First : ∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) :
    ∃ b, a ≤ b ∧ b ≤ x i ∧ UniformImage a w n x y (· ≤ b) ∧
      ((∀ c < b, ¬UniformImage a w n x y (· ≤ c)) ∧
      (UniformImage a w n x y (· = b) ∨
        (¬Step b ∧ ∀ c < b, UniformImage a w n x y (fun z => c < z ∧ z < b)))) := by
  classical
  obtain ⟨T,TL,TT⟩ := Mark
  have Wroof := WY.trans_lt Hroof
  have U : UniformImage a w n x y (· ≤ x i) := by
    intro F FL
    let A := insert a (F.filter (· < w))
    have AN := Finset.insert_nonempty a (F.filter (· < w))
    let z := A.max' AN
    have az : a ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
    have Z : z < w := (Finset.mem_insert.mp (A.max'_mem AN)).elim
      (fun E => E.trans_lt AW) (fun m => (Finset.mem_filter.mp m).2)
    have Bad := First _ az Z
    unfold Marked at Bad
    push Not at Bad
    let G₀ := {z,w,y i} ∪ (F ∪ T)
    have GoodLow (p) (m : p ∈ G₀) : p < y n := by
      simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl)|m|m
      exacts [Z.trans Wroof,Wroof,Hroof,FL _ m,TL _ m]
    obtain ⟨G,f,R,I,N⟩ := Bad G₀ GoodLow
    have S : F ⊆ G := fun _ m => I (by simp [G₀,m])
    have ZG : z ∈ G := I (by simp [G₀])
    have WG : w ∈ G := I (by simp [G₀])
    have YG : y i ∈ G := I (by simp [G₀])
    have W := TT _ _ R (fun _ m => I (by simp [G₀,m]))
    have FY := R.pin _ s.le YG
    refine ⟨G,f,R,S,W,?_ ,?_⟩
    · exact ((WY.eq_or_lt.elim (fun E => (congrArg f E).le)
        (fun E => (R.mono _ WG _ YG E).le)).trans_eq FY)
    intro p m P
    have L := A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,P⟩))
    exact L.eq_or_lt.elim (fun E => (congrArg f E).trans_lt N)
      (fun E => (R.mono _ (S m) _ ZG E).trans N)
  let B := {b | UniformImage a w n x y (· ≤ b)}
  obtain ⟨b,H,Min⟩ := (@wellFounded_lt Ω _ _).has_min B ⟨_,U⟩
  have BA : a ≤ b := by
    obtain ⟨G,f,R,I,A,L,C⟩ := H ∅ (by simp)
    exact A.trans L
  refine ⟨b,BA,le_of_not_gt (Min _ U),H,fun c L C => Min _ C L,?_⟩
  by_cases Exact : UniformImage a w n x y (· = b)
  · exact .inl Exact
  right
  have LT : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) → ∀ c < b,
      CompressingImage a w n x y F (fun z => c < z ∧ z < b) := by
    intro F FL c C
    have Up : ¬UniformImage a w n x y (· ≤ c) := fun H => Min _ H C
    unfold UniformImage at Up Exact
    push Not at Up Exact
    obtain ⟨A,AL,AT⟩ := Up
    obtain ⟨E,EL,ET⟩ := Exact
    obtain ⟨G,f,R,I,W,U,M⟩ := H (F ∪ (A ∪ E)) (by
      intro z m
      simp only [Finset.mem_union] at m
      rcases m with m|m|m
      exacts [FL _ m,AL _ m,EL _ m])
    have N₁ : c < f w := by
      by_contra! N
      exact AT (CompressingImage.restrict (F:=A) (G:=F ∪ (A ∪ E))
        (K:=(· ≤ c)) ⟨G,f,R,I,W,N,M⟩ (fun _ m => by simp [m]) (fun _ h => h))
    have N₂ : f w < b := U.lt_of_ne fun N =>
      ET (CompressingImage.restrict (F:=E) (G:=F ∪ (A ∪ E))
        (K:=(· = b)) ⟨G,f,R,I,W,N,M⟩ (fun _ m => by simp [m]) (fun _ h => h))
    exact CompressingImage.restrict (G:=F ∪ (A ∪ E)) ⟨G,f,R,I,W,⟨N₁,N₂⟩,M⟩
      Finset.subset_union_left (fun _ h => h)
  refine ⟨?_,fun c C F FL => LT F FL _ C⟩
  rintro ⟨c,C⟩
  obtain ⟨G,f,R,I,W,⟨L,H⟩,M⟩ := LT ∅ (by simp) _ C.lt
  exact C.2 L H

/-- At the bottom endpoint of the spectrum, an exact
compression automatically gives the requested exact drop. -/
theorem uniform_bottom_image_supplies_exact_drop (AW : a < w) (R : w < y n)
    (H : UniformImage a w n x y (· = a)) :
    ExactDrop a w n x y := by
  classical
  intro F L
  obtain ⟨G,f,X,I,_,W,C⟩ := H (insert a F) (by
    intro z m
    exact (Finset.mem_insert.mp m).elim (fun E => E.trans_lt (AW.trans R)) (L _))
  exact ⟨G,f,X,(Finset.subset_insert _ _).trans I,C _ (Finset.mem_insert_self _ _) AW,W⟩

#print axioms first_marked_image_spectrum
#print axioms uniform_bottom_image_supplies_exact_drop
end LogicUnity.CrossRepo.DotJointPinsReachLimitImageSpectrum
