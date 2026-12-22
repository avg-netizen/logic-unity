import LogicUnity.CrossRepo.JointPinsClosureSpineTail

/-!
# The finite stop replaces full guards in the compression step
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

variable (U : QuietObstruction q d t δ) (D : GuardTail d j t δ)
include U D hreg

/-- With a first marked point w above the limit, every finite diagram
through w can be lowered below j on its strict part while fixing d. -/
theorem GuardTail.compress (T' : SpineStop d j) (e : E n x y) (V : y n < δ) (s : i < n)
    (h : j < w) (b : w ≤ y i) (v : y i ≤ t) (R₀ : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z)
    (L : ∀ z ∈ F, z ≤ w) :
    ∃ f, PosCopy (x n) d F f ∧ f d = d ∧ j ≤ f w ∧ f w ≤ x i ∧
      ∀ z ∈ F, z < w → f z < j := by
  classical
  let A := insert j (F.filter (· < w))
  have m := Finset.insert_nonempty j (F.filter (· < w))
  let z := A.max' m
  have g : j ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have k : z < w := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt h) (fun i => (Finset.mem_filter.mp i).2)
  have t' := D.low.trans h
  obtain ⟨r,B,nz,p,K,A',H,R⟩ := QuietObstruction.earlier_test hreg U e V s
    (t'.le.trans b) v F
  obtain ⟨C',X,T⟩ := M
  obtain ⟨W,Q,J⟩ := Y
  have E' := N _ g k
  unfold Marked at E'
  push Not at E'
  let G := {o,r,d,j,z,w} ∪ F
  obtain ⟨L₀,L₁,L₂⟩ := T'
  let G' := insert (y i) (G ∪ (A' ∪ (C' ∪ (W ∪ L₀))))
  have l (u) (i : u ∈ G) : u ≤ w := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl|rfl|rfl|rfl)|i
    exacts [botElem_le hreg _,p.le.trans t'.le,t'.le,h.le,k.le,le_rfl,L _ i]
  have y' := e.shape.right _ _ s le_rfl
  obtain ⟨I,f,P,H',Z⟩ := E' G' (by
    intro u a
    simp only [G',Finset.mem_union,Finset.mem_insert] at a
    rcases a with rfl|a|a|a|a|a
    exacts [y',(l _ a).trans_lt (b.trans_lt y'),H _ a,X _ a,Q _ a,(L₁ _ a).trans (h.trans (b.trans_lt y'))])
  have Y' : y i ∈ I := H' (Finset.mem_insert_self _ _)
  have I' : G ⊆ I := fun _ m => H' (by simp [G',m])
  have A₁ : d ∈ G := by simp [G]
  have W₁ : w ∈ G := by simp [G]
  have B' : F ⊆ G := fun _ m => by simp [G,m]
  have fR := R _ _ P (fun _ a => H' (by simp [G',a]))
  have fD := T _ _ P (fun _ a => H' (by simp [G',a]))
  have fW := J _ _ P (fun _ a => H' (by simp [G',a]))
  have U' := P.pin _ s.le Y'
  have fL (a) (m : a ∈ G) : f a ≤ x i :=
    ((l _ m).trans b).eq_or_lt.elim (fun q => (congrArg f q).le.trans U'.le)
      (fun q => (P.mono _ (I' m) _ Y' q).le.trans U'.le)
  have fK := (P.mono _ (I' A₁) _ (I' (by simp [G])) (D.low.trans_le g)).trans Z
  have E : PosCopy (x n) (x 0) I f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have S' (a) (m : a ∈ G) (u : a < d) : a ≤ r := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ u).elim,(D.low.not_gt u).elim,
      ((D.low.trans_le g).not_gt u).elim,(t'.not_gt u).elim,K _ m u]
  have H₁ : Reach (f d) (f w) := E.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower t'.le (b.trans v)) (fun _ _ => ⟨I' A₁,I' W₁⟩)
  have low (a) (m : a ∈ L₀) : f a < j :=
    (P.mono _ (H' (by simp [G',m])) _ (I' (by simp [G])) ((L₁ _ m).trans_le g)).trans Z
  have eq := (L₂ (fun _ m => H' (by simp [G',m])) E low fK (H₁.lower fK.le fW)).antisymm fD
  have C₁ := B.reset_before hreg nz (E.restrict I') (by simp [G]) fR
    (fun _ m => (l _ m).trans (b.trans v))
    (fun _ m => (fL _ m).trans ((e.shape.le _ s.le).trans v)) S'
  have f' : restoreThrough r f w = f w := if_neg (p.trans t').not_ge
  have P' : PosCopy (x n) d F (restoreThrough r f) :=
    ⟨(C₁.restrict B').mono,fun _ m h => if_pos (S' _ (B' m) h),
      (C₁.restrict B').bound,(C₁.restrict B').keep⟩
  refine ⟨_,P',(show restoreThrough r f d = f d from if_neg p.not_ge).trans eq,
    fW.trans_eq f'.symm,f'.le.trans (fL _ W₁),?_⟩
  intro a m v
  rcases lt_or_ge a d with h'|h'
  · exact (P'.fix _ m h').trans_lt (h'.trans D.low)
  have w' := show a ≤ z from A.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,v⟩))
  refine (show restoreThrough r f a = f a from if_neg (p.trans_le h').not_ge).trans_lt ?_
  exact w'.eq_or_lt.elim (fun e => (congrArg f e).trans_lt Z)
    (fun g => (P.mono _ (I' (B' m)) _ (I' (by simp [G])) g).trans Z)

theorem GuardTail.rise (T' : SpineStop d j) (e : E n x y) (V : y n < δ) (s : i < n)
    (h : j < w) (b : w ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z)
    (K : w ⋖ k) : Motion d k j w := by
  classical
  refine ⟨h,unfold_E.mpr ⟨trip_shape D.low h.le K.lt,?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := K.le_of_lt (low _ m)
  obtain ⟨f,P,H,X,A,T⟩ := D.compress hreg U T' e V s h b v R M Y N L
  have O : OrderOn F (Function.update f w j) := by
    intro a m z n g
    have p := g.trans_le (L _ n)
    rw [Function.update_of_ne p.ne]
    rcases (L _ n).eq_or_lt with rfl|r
    · rw [Function.update_self]
      exact T _ m p
    rw [Function.update_of_ne r.ne]
    exact P.mono _ m _ n g
  refine ⟨Function.update f w j,O,?_,?_,?_,?_⟩
  · intro z m t
    exact (Function.update_of_ne (t.trans (D.low.trans h)).ne _ _).trans (P.fix _ m t)
  · intro i r m
    interval_cases i
    · exact (Function.update_of_ne (D.low.trans h).ne _ _).trans H
    · exact Function.update_self ..
    exact (lt_irrefl k (low _ m)).elim
  · intro z m
    change Function.update f w j z < k
    rcases (L _ m).eq_or_lt with rfl|g
    · rw [Function.update_self]
      exact h.trans K.lt
    rw [Function.update_of_ne g.ne]
    exact (T _ m g).trans (h.trans K.lt)
  intro n' x' y' E a
  have W : Reach (Function.update f w j w) (f w) := by
    rw [Function.update_self]
    exact R.lower X (A.trans (e.shape.le _ s.le))
  apply (top_iff O L a W).mp
  rw [Function.update_idem,Function.update_eq_self]
  exact P.keep _ _ _ E a

#print axioms GuardTail.compress
#print axioms GuardTail.rise

end LogicUnity.CrossRepo.JointPinsClosure
