import LogicUnity.CrossRepo.JointPinsClosureInnerSteps

/-!
# A motion continuing past its input forces two earlier activations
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}

variable {j k : Ω}

include hreg in
theorem lower_activation (M : Motion a u b c) (Z : c ⋖ d) (g : d < u)
    (N : Motion a t j k) (h : b ≤ t) (l : t ≤ c) :
    ∃ s x y, Motion a s x y ∧ s ≤ b ∧ (t < c → s < b) ∧ Age a s c := by
  classical
  let F : Finset Ω := {a,b,c,d,j,k,t}
  obtain ⟨f,H⟩ := M.2.respond F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans M.hi),M.1.trans M.hi,M.hi,g,
      (N.1.trans N.hi).trans_le (l.trans M.hi.le),N.hi.trans_le (l.trans M.hi.le),
      l.trans_lt M.hi])
  have Q : PosCopy u a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : b ∈ F := by simp [F]
  have C' : c ∈ F := by simp [F]
  have T : t ∈ F := by simp [F]
  have G := (M.trim Z).map Q X Y C' (by simp [F])
  have R := N.map Q X (by simp [F]) (by simp [F]) T
  have fa : f a = a := H.pin 0 (by decide) X
  have B : f c = b := H.pin 1 (by decide) C'
  rw [fa,B] at G
  rw [fa] at R
  have L : t < c → f t < b := fun h => (Q.mono _ T _ C' h).trans_eq B
  have U := l.eq_or_lt.elim (fun z => ((congrArg f z).trans B).le) (fun z => (L z).le)
  refine ⟨_,_,_,R,U,L,?_⟩
  have W := h.eq_or_lt.elim (fun z => (congrArg f z).le)
    (fun z => (Q.mono _ Y _ T z).le)
  exact age_part hreg (E.comp (age_motion G) (age_motion M)) W (U.trans M.1.le) le_rfl

include hreg in
theorem InnerSteps.immediate (D : InnerSteps a v) (M : Motion a u b c)
    (l : c < v) : c ⋖ u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨M.hi,?_⟩
  intro s k h
  obtain ⟨z,w⟩ := exists_covBy_of_noMaxOrder c
  have p := (le_of_not_gt (w.2 k)).trans_lt h
  let F : Finset Ω := {a,b,c,z}
  obtain ⟨f,H⟩ := M.2.respond F (by
    intro y m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans M.hi),M.1.trans M.hi,M.hi,p])
  have Q : PosCopy u a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have A : a ∈ F := by simp [F]
  have C' : c ∈ F := by simp [F]
  have G := (M.trim w).map Q A (by simp [F]) C' (by simp [F])
  have X : f a = a := H.pin 0 (by decide) A
  have Y : f c = b := H.pin 1 (by decide) C'
  rw [X,Y] at G
  obtain ⟨b',W⟩ := exists_covBy_of_noMaxOrder b
  have V := le_of_not_gt (W.2 M.1)
  obtain ⟨t,x,y,R,r,_,U⟩ := lower_activation hreg M w p (G.trim W) W.le V
  have E := r.eq_or_lt.resolve_right fun h => D _ _ _ _ _ R h M.1 l U
  subst t
  obtain ⟨_,_,_,T,_,J,L⟩ := lower_activation hreg M w p R le_rfl M.1.le
  exact D _ _ _ _ _ T (J M.1) M.1 l L

include hreg in
theorem InnerSteps.no_over (D : InnerSteps a v) (L : PrefixLevel a v) :
    NoOver a v := by
  classical
  intro u x y M k h
  rcases (L.blocks (age_motion M) k).eq_or_lt with e|e
  · subst y
    obtain ⟨A,H,T⟩ := L
    let F := insert v A
    obtain ⟨f,Q⟩ := M.2.respond F (by
      intro z m
      exact (Finset.mem_insert.mp m).elim (fun e => e.trans_lt h) (fun m => (H _ m).trans_lt h))
    have P : PosCopy u a F f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
    have J := T F (Finset.subset_insert _ _) _ _ _ P (by
      intro z m g
      rcases g.eq_or_lt with rfl|g
      exacts [Q.pin 0 (by decide) m,P.fix _ m g])
    exact M.1.not_ge (J.trans_eq (show f v = x from Q.pin 1 (by decide) (by change v ∈ F; simp [F])))
  exact (D.immediate hreg M e).2 e h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.lower_activation
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerSteps.immediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerSteps.no_over
