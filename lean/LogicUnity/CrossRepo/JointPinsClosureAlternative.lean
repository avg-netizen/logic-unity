import LogicUnity.CrossRepo.JointPinsClosureForced

/-!
# Exact alternative for a moving interval

If the output is not forced past the right endpoint then, in every
finite test up through stage one, the whole marked interval can be
sent to any prescribed left neighbourhood of its left endpoint.
The new roof can simultaneously be required to exceed any prescribed
earlier bound. This alternative applies whenever the output reflects
one mark, or stage one is recurrent.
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


def SlidesBelow (z a b q : Ω) : Prop :=
  ∀ d < b, ∀ r < a, ∀ F : Finset Ω, (∀ u ∈ F, u ≤ a) →
    ∃ f, PosCopy a z F f ∧ f q < b ∧ r < f a ∧ f a < a ∧
      ∀ w ∈ F, b ≤ w → d < f w

theorem slides_of_not_forced (I : OpenInterval S b c) (j : q < c)
    (K : ¬Forced (o) S c q) : SlidesBelow (o) S b q := by
  classical
  intro d h r h' F L
  obtain ⟨v,y,l,P⟩ := I.left _ h
  obtain ⟨A,m,B,V⟩ := pin_test (d:=(o)) P
  obtain ⟨u,_,T,g,i,w⟩ := limitOfTops_stageOne hreg r h'
  obtain ⟨D,k,N,U⟩ := Level.test T (z:=(o)) (S)
  let G := insert (S) (insert q (F ∪ (A ∪ D)))
  have z : S ∈ G := by simp [G]
  have x : q ∈ G := by simp [G]
  have sub : F ⊆ G := fun _ l => by simp [G,l]
  have a : A ⊆ G := fun _ l => by simp [G,l]
  have e : D ⊆ G := fun _ l => by simp [G,l]
  have b' : ∀ s ∈ G, s ≤ S := by
    intro s J
    simp only [G,Finset.mem_insert,Finset.mem_union] at J
    rcases J with rfl|rfl|J|J|J
    exacts [le_rfl,(j.trans I.hi).le,L _ J,(B _ J).le,(N _ J).trans (i.trans w).le]
  have H : ¬ ∀ f, PosCopy S (o) G f → c ≤ f q := fun W => K ⟨G,x,z,b',W⟩
  push Not at H
  obtain ⟨f,R,fq⟩ := H
  obtain ⟨h,Y,t⟩ := squeeze hreg I.void (Finset.mem_image_of_mem _ x) fq (by
    intro s J
    obtain ⟨s,j,rfl⟩ := Finset.mem_image.mp J
    exact R.bound _ j)
  have Q := R.comp Y
  have s := (g.trans (U G e _ Q)).trans_lt (Q.mono _ (e k) _ z (i.trans w))
  exact ⟨_,Q.restrict sub,t,s,Q.bound _ z,fun _ j' u =>
    (y.trans (V _ a _ Q)).trans_lt (Q.mono _ (a m) _ (sub j') (l.trans_le u))⟩

theorem slide_iff (I : OpenInterval S b c) (M : Motion (o) S p q) (k : q < c) :
    SlidesBelow (o) S b q ↔ ¬Forced (o) S c p := by
  constructor
  · rintro H h
    obtain ⟨F,m,_,B,L⟩ := h.right M.1.le M.hi.le
    obtain ⟨f,V,v,_⟩ := H _ (I.positive hreg) _ M.hi F B
    exact (v.trans I.width).not_ge (L _ V)
  exact fun H => slides_of_not_forced hreg I k (fun G => H (G.motion hreg M I.right))

theorem local_high (H : SlidesBelow (o) S b q) (M : Motion (o) S p q) (j : b ≤ p)
    (h : d < b) (g : a < S) :
    ∃ x y t, d < x ∧ x < y ∧ y < b ∧ a < t ∧ t < S ∧ Motion (o) t x y := by
  classical
  let F := ({o,p,q,S} : Finset Ω)
  obtain ⟨f,V,B,u,v,K⟩ := H _ h _ g F (by
    intro w l
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at l
    rcases l with rfl|rfl|rfl|rfl
    exacts [(M.lo.trans (M.1.trans M.hi)).le,(M.1.trans M.hi).le,M.hi.le,le_rfl])
  have T := M.map V (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
  exact ⟨_,_,_,K _ (by simp [F]) j,T.1,B,u,v,T.1,E_lower_param (botElem_le hreg _) T.2⟩

theorem recurrent_local (R : Recurrent S) (I : OpenInterval S b c) (M : Motion (o) S p q)
    (j : b ≤ p) (k : q < c) (h : d < b) (g : a < S) :
    ∃ x y t, d < x ∧ x < y ∧ y < b ∧ a < t ∧ t < S ∧ Motion (o) t x y :=
  local_high hreg ((slide_iff hreg I M k).mpr
    (fun f => f.not_recurrent hreg (M.1.trans k) (M.1.trans M.hi) R)) M j h g

theorem gap_alternative (gap : S < C) :
    ∃ b c p q, b ≤ p ∧ q < c ∧ OpenInterval S b c ∧ Motion (o) S p q ∧
      (∀ r < p, ∀ v, ¬ Motion (o) S r v) ∧
      ((SlidesBelow (o) S b q ∧ ∀ d < b, ∀ a < S,
        ∃ x y t, d < x ∧ x < y ∧ y < b ∧ a < t ∧ t < S ∧ Motion (o) t x y) ∨
        (Forced (o) S c p ∧ ¬Recurrent S ∧ leastFailParam hreg gap ≤ p ∧
          ∀ r ∈ Set.Ico p c, ¬ OneMark S r)) := by
  obtain ⟨p,q,_,_,_,_,M,_,Y⟩ := gap_at_stage hreg gap
  obtain ⟨b,c,j,k,I⟩ := open_interval hreg M
  refine ⟨_,_,_,_,j,k,I,M,Y,?_⟩
  by_cases H : Forced (o) S c p
  · have G := H.no_mark hreg (M.1.trans k) (M.1.trans M.hi)
    refine .inr ⟨H,H.not_recurrent hreg (M.1.trans k) (M.1.trans M.hi),?_,?_⟩
    · exact le_of_not_gt fun h =>
        G (JointPinsOneMarkFixedParamBridge.oneMark_of_lt_leastFailParam hreg gap h)
    intro r r'
    have d := r'.2.trans I.hi
    exact (H.right r'.1 d.le).no_mark hreg r'.2 d
  have D := (slide_iff hreg I M k).mpr H
  exact .inl ⟨D,fun _ h _ g => local_high hreg D M j h g⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.slide_iff
#print axioms LogicUnity.CrossRepo.JointPinsClosure.recurrent_local
#print axioms LogicUnity.CrossRepo.JointPinsClosure.gap_alternative
