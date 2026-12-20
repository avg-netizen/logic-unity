import LogicUnity.CrossRepo.JointPinsClosureUniqueGuard

/-!
# Passing the unique-input guard back to the lower member of a pair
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

theorem ProperBand.promote_unique (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : UniqueInputs hreg d a c)
    (M : Motion (o) p d a) (N : Motion (o) r d b) (L : LayerEnd a b)
    (e : E n x y) (V : y n < δ) (k : y n ≤ c) (h : i < n) (g : a ≤ x i)
    (l : x i ≤ j) (t' : j < y n) (J : ¬AnyMotion (o) d j)
    (R : Marked (Response n x y E E) (y n) d d) (H : FixThrough d n x y) :
    FixThrough a n x y := by
  have Y := (e.shape.right _ _ h le_rfl).le.trans k
  rcases lt_or_ge (x i) b with w|w
  · exact B.finite_promote hreg U e V h ((L.all _ w).resolve_left g.not_gt) Y R
  have m := (w.trans l).lt_of_ne fun z => J ⟨_,z ▸ N⟩
  have j' := t'.le.trans k
  by_cases S' : SeparatedInputs hreg d a j
  · have G : InputGuard d a b r j := by
      refine B.guard hreg M N L.lt (m.le.trans j') ⟨∅,by simp,?_⟩
      intro F _ s f H _ _ y V fa l R
      exact S' V y fa l R
    exact B.guarded_promote hreg U G.anchor N.hi.le e V
      ((le_of_not_gt ((U.immediate hreg N).2 m)).trans_lt t') h g
      (.inl ⟨w.trans (e.shape.le _ h.le),l⟩) Y H
  unfold SeparatedInputs at S'
  push Not at S'
  obtain ⟨u,v,⟨l,P⟩,s,z,h',R',_⟩ := S'
  have T := B.pair_guard hreg M K P z h' (s.trans j') R'
  have p' := s.lt_of_ne fun e => J ⟨_,e ▸ P⟩
  exact B.guarded_promote hreg U T.anchor P.hi.le e V
    ((le_of_not_gt ((U.immediate hreg P).2 p')).trans_lt t') h g (.inr k) Y H

theorem ProperBand.pre_guard (B : ProperBand (o) d a p c t δ)
    (K : InputGuard d a v r c)
    (L : a < u) (h : u ≤ v) (k : v ≤ c) (t' : v ≤ r) :
    InputGuard d a u r c := by
  classical
  obtain ⟨A,P,T⟩ := K
  let G := {d,a,u,v} ∪ A
  refine ⟨G,?_,?_⟩
  · intro z m
    simp only [G,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [(B.first.lt.trans L).le.trans (h.trans t'),L.le.trans (h.trans t'),h.trans t',t',P _ m]
  intro F I s f H m
  have X : d ∈ F := I (by simp [G])
  have Y : a ∈ F := I (by simp [G])
  have U : u ∈ F := I (by simp [G])
  have V : v ∈ F := I (by simp [G])
  have Q (g : a < f a) := by
    have y := (H.mono _ Y _ U L).le.trans m
    have R : Reach (f a) (f v) :=
      H.keep _ _ _ (Reach.lower B.top.1 (L.le.trans h) k) (fun _ _ => ⟨Y,V⟩)
    have Z := B.top.2 (JointPinsCoreHardWalls.reach_trans (Reach.lower B.top.1 g.le y) R)
    exact T _ (fun _ i => I (by simp [G,i])) _ _ H Z
  exact ⟨fun e => le_of_not_gt fun g => g.not_ge ((Q g).1 e),
    fun e => (Q (e.symm.trans_lt (H.mono _ X _ Y B.first.lt))).2 e⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.promote_unique
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.pre_guard
