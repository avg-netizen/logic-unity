import LogicUnity.CrossRepo.JointPinsClosureRecurrentActions

/-!
# A later motion reflects the entire interval below a limit input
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
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

theorem ProperBand.reflect_limit (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages RecurrentActions q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d u) (g : a < u) (L : ¬Step u)
    (R : AnyMotion (o) d v) (h : u < v) (k : v ≤ c)
    (low : ∀ z ∈ F, z ≤ u) :
    ∃ s f, PosCopy s (o) F f ∧ OpenActions (f a) (f u) := by
  classical
  obtain ⟨w,V⟩ := N
  obtain ⟨l,Q⟩ := R
  have H := U.immediate hreg V
  have W := le_of_not_gt (H.2 h)
  have T := (next_iff H).mpr (mover_recurrent hreg U V ((h.le.trans k).trans B.high) L)
  let G := insert a (insert u (insert w F))
  have A : a ∈ G := by simp [G]
  have Y : u ∈ G := by simp [G]
  have Z : w ∈ G := by simp [G]
  obtain ⟨b,r,f,J,_,P,D,C',_,I,E,_,_,S'⟩ :=
    B.reflect hreg U K M Q (g.trans h) k G (by
      intro z m
      simp only [G,Finset.mem_insert] at m
      rcases m with rfl|rfl|rfl|m
      exacts [(g.trans h).le,h.le,W,(low _ m).trans h.le])
  have z := E.mono _ Y _ Z H.lt
  have s := z.le.trans (S' _ _ V W Y Z)
  have p' := C'.eq_or_lt.resolve_right fun l =>
    D.not_ge (J.restart.start.blocks (I.param l) ((E.mono _ A _ Y g).le.trans s))
  have X : Reach (f u) (f w) := E.keep _ _ _ T (fun _ _ => ⟨Y,Z⟩)
  rw [p'] at P
  exact ⟨_,_,E.restrict (fun _ m => by simp [G,m]),P _ s _ z X⟩

theorem ProperBand.open_before (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages RecurrentActions q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d u) (g : a < u) (L : ¬Step u)
    (R : AnyMotion (o) d v) (h : u < v) (k : v ≤ c) : OpenActions a u := by
  classical
  constructor
  · intro s x y Q t'
    refine ⟨Q.hi,?_⟩
    intro z i j
    let F : Finset Ω := {a,x,y,z,s,u}
    obtain ⟨_,f,H,D⟩ := B.reflect_limit hreg U K M N g L R h k (F:=F) (by
      intro z m
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl
      exacts [g.le,(Q.1.trans (Q.hi.trans t')).le,(Q.hi.trans t').le,
        (j.trans t').le,t'.le,le_rfl])
    have B : y ∈ F := by simp [F]
    have Z : z ∈ F := by simp [F]
    have I : s ∈ F := by simp [F]
    have V := Q.map H (by simp [F]) (by simp [F]) B I
    exact (D.immediate _ _ _ V (H.mono _ I _ (by simp [F]) t')).2
      (H.mono _ B _ Z i) (H.mono _ Z _ I j)
  intro s x y z Q i j E
  let F : Finset Ω := {a,x,y,z,s,u}
  obtain ⟨_,f,H,D⟩ := B.reflect_limit hreg U K M N g L R h k (F:=F) (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [g.le,(Q.1.trans (Q.hi.trans (i.trans j))).le,(Q.hi.trans (i.trans j)).le,
      j.le,(i.trans j).le,le_rfl])
  have B : y ∈ F := by simp [F]
  have Z : z ∈ F := by simp [F]
  have I : s ∈ F := by simp [F]
  have V := Q.map H (by simp [F]) (by simp [F]) B I
  exact D.stop _ _ _ _ V (H.mono _ I _ Z i) (H.mono _ Z _ (by simp [F]) j)
    (H.keep _ _ _ E (fun _ _ => ⟨B,Z⟩))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.reflect_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.open_before
