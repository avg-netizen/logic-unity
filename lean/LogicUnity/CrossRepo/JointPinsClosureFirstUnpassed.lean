import LogicUnity.CrossRepo.JointPinsClosurePassage

/-!
# The first common start which cannot be passed

The allowed thresholds may be specified by any binary predicate.
Ordinary restarts at the current point always count. The first
uncovered point has genuine regions cofinal below it, and all
earlier outputs are fixed at and above the point.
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

variable {P : Ω → Ω → Prop}

include hreg in
theorem PriorPassages.cover (A : PriorPassages P q d t δ)
    (T : Region q t δ) (k : d < t) (u : q ≤ a) (g : a < d) :
    ∃ z b r w, q ≤ z ∧ z ≤ a ∧ Passage z b r t δ ∧
      RestartChild b r w t t δ ∧ Region w t δ ∧ a < w ∧ w < d := by
  obtain ⟨z,l,⟨h,R⟩,J⟩ := greatest_start hreg T.top.1 u (g.trans k).le
  obtain ⟨b,r,w,V,_,N,W,p⟩ := A z l (h.trans_lt g) R
  refine ⟨z,b,r,w,l,h,V,N,W,lt_of_not_ge ?_,p⟩
  intro f
  exact (V.le.trans_lt N.low).not_ge
    (J (show w ∈ {y | y ≤ a ∧ Reach y t} from ⟨f,W.top.1⟩))

include hreg in
theorem PriorPassages.limit (A : PriorPassages P q d t δ)
    (T : Region q t δ) (k : d < t) (l : q < d) : RegionLimit q d t δ := by
  refine ⟨l,?_⟩
  intro z h
  obtain ⟨_,_,_,w,_,_,_,_,V,i,j⟩ := A.cover hreg T k (le_max_left q z) (max_lt l h)
  exact ⟨w,(le_max_right _ _).trans_lt i,j,(le_max_left _ _).trans i.le,V⟩

include hreg in
theorem PriorPassages.quiet (A : PriorPassages P q d t δ)
    (T : Region q t δ) (k : d < t) (e : E n x y) (u : d ≤ y n)
    (v : y n < δ) (j : i < n) (l : q ≤ x i) (m : x i < d) : x i = y i := by
  obtain ⟨z,b,r,w,_,s,J,N,_,f,p⟩ := A.cover hreg T k l m
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro H
  have W := T.proper _ _ _ e v _ j l (m.trans k).le
  have G := J.over e (N.past.trans (p.trans_le u)) v j s H W
  obtain ⟨b',g,_,r',_,V⟩ := N.net _ f
  have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) H
  exact H.ne (V _ _ _ M.2 (r'.trans (p.trans_le u)) v 1 (by decide) G g)

include hreg in
theorem MinimalMixed.first_unpassed (K : MinimalMixed t δ) (T : Region q t δ)
    (P : Ω → Ω → Prop) (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, QuietObstruction q d t δ ∧ d < x i ∧
      PriorPassages P q d t δ ∧ ¬Passable P d t δ := by
  classical
  let B := {d | d = x i ∨ q < d ∧ d < x i ∧ Reach d t ∧ ¬Passable P d t δ}
  have top : x i ∈ B := Or.inl rfl
  obtain ⟨d,D,M⟩ := (@wellFounded_lt Ω _ _).has_min B ⟨_,top⟩
  have f := le_of_not_gt (M _ top)
  have k := f.trans_lt (l.trans_le u)
  have G : q < d := D.elim (fun w => g.trans_eq w.symm) And.left
  have A : PriorPassages P q d t δ := by
    intro z s p R
    have J := p.trans_le f
    have H : Passable P z t δ := by
      rcases s.eq_or_lt with rfl|s
      · exact ⟨_,_,.refl T.restart,.inl rfl⟩
      exact Classical.byContradiction fun N => M _ (Or.inr ⟨s,J,R,N⟩) p
    obtain ⟨a,r,H,Q⟩ := H
    obtain ⟨w,N,V,m⟩ := H.advance hreg K e h v j J.le l u
    refine ⟨a,r,w,H,Q,N,V,?_⟩
    rcases D with b|⟨_,_,L,X⟩
    · exact m.trans_eq b.symm
    exact H.before hreg N V L p (fun _ W => X ⟨_,_,.refl W,.inl rfl⟩)
  have L := A.limit hreg T k G
  obtain ⟨s,_⟩ := K.local_lower hreg T e h v j g l u
  have Z := L.no_finite hreg k T.bound e j f l s (h.trans_le (e.shape.le _ le_rfl))
  have b := f.lt_of_ne (fun r => Z (NearLayer.of_le r.ge))
  have V := (D.resolve_left b.ne).2.2.2
  refine ⟨d,⟨⟨T,L,k,?_⟩,K,fun J => l.ne (J _ _ _ e h v i j b (l.le.trans u)),
    fun _ W => V ⟨_,_,.refl W,.inl rfl⟩,fun H => Z (H.down (l.le.trans u))⟩,b,A,V⟩
  exact fun _ _ _ e l v _ j g z => A.quiet hreg T k e l v j g z

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.first_unpassed
