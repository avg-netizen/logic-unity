import LogicUnity.CrossRepo.JointPinsClosureRelativeTop

/-!
# Reflection strictly before an earlier moving roof

A later moving input reflects earlier descents into prior restart
thresholds. If those thresholds allow motions at their endpoint
only, every earlier roof still has an interior with no motions.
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


variable {w u v z' : Ω}

theorem ProperBand.interior_earlier (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages InteriorFree q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (l : b < r) (g : a < b)
    (W : b ⋖ w) : InteriorFree a w := by
  classical
  intro s x y D h
  have v := le_of_not_gt (W.2 l)
  have t' := h.trans_le v
  let F : Finset Ω := {a,b,w,x,y,s}
  obtain ⟨_,N'⟩ := N
  obtain ⟨A,R,f,J,_,T,z,h',_,L,H,_,_,S'⟩ := B.reflect hreg U K M N' (g.trans l) k F (by
    intro s m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [(g.trans l).le,l.le,v,(D.1.trans (D.hi.trans t')).le,(D.hi.trans t').le,t'.le])
  have X : a ∈ F := by simp [F]
  have B' : b ∈ F := by simp [F]
  have Z : w ∈ F := by simp [F]
  have Q : s ∈ F := by simp [F]
  obtain ⟨_,V⟩ := V
  have W' := S' _ _ (V.trim W) v B' Z
  have fa := (H.mono _ X _ Z (g.trans W.lt)).le.trans W'
  have E := h'.eq_or_lt.resolve_right fun g => z.not_ge
    (J.restart.start.blocks (L.param g) fa)
  have D' := D.map H X (by simp [F]) (by simp [F]) Q
  rw [←E] at D'
  exact T _ _ _ D' ((H.mono _ Q _ Z h).trans_le W')

theorem InteriorFree.transport (N : InteriorFree a w) (A : Age a w v) :
    InteriorFree a v := by
  classical
  intro s x y M k
  let F : Finset Ω := {a,x,y,s}
  obtain ⟨f,H⟩ := A.respond F (by
    intro u h
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans (M.hi.trans k)),M.1.trans (M.hi.trans k),
      M.hi.trans k,k])
  have Q : PosCopy w a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : s ∈ F := by simp [F]
  have D := M.map Q X (by simp [F]) (by simp [F]) Y
  have E : f a = a := H.pin 0 (by decide) X
  rw [E] at D
  exact N _ _ _ D (Q.bound _ Y)

theorem ProperBand.interior_cofinal (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages InteriorFree q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b)
    (R : a < u) (X : u ≤ c)
    (Z : ∀ z < u, ∃ w, z < w ∧ w < u ∧ AnyMotion (o) d w) :
    MotionFree a u ∧ AnyMotion (o) d u := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have V : MotionFree a u := by
    intro s x y D h
    obtain ⟨w,g,l,Q⟩ := Z _ (D.hi.trans_le h)
    obtain ⟨r,j,v,H⟩ := Z _ l
    obtain ⟨z,Y⟩ := exists_covBy_of_noMaxOrder w
    obtain ⟨p,P⟩ := exists_covBy_of_noMaxOrder y
    exact B.interior_earlier hreg U K M H (v.le.trans X) Q j
      (D.lo.trans (D.1.trans g)) Y _ _ _ (D.trim P) ((le_of_not_gt (P.2 g)).trans_lt Y.lt)
  have Q := B.free_quiet hreg U K M L N V R.le X
    (fun z k => by obtain ⟨w,g,h,_⟩ := Z z k; exact ⟨_,g,h⟩)
  have A := U.limit.flat (X.trans B.high) U.base.bound Q
  exact ⟨V,A.motion hreg ((U.limit.reach hreg U.lt.le).2.lower
    (M.1.trans R).le (X.trans B.high)) M.lo le_rfl (M.1.trans R) Z⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.interior_earlier
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.interior_cofinal
