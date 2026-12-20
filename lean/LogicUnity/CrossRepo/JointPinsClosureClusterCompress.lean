import LogicUnity.CrossRepo.JointPinsClosureClusterNormalize

/-!
# Compressing below the first marked point while fixing the earlier base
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
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
include U D hreg

/-- With a first marked point w above the limit, every finite diagram
through w can be lowered below j on its strict part while fixing d. -/
theorem GuardLimit.compress (e : E n x y) (V : y n < δ) (s : i < n)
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
  let G' := insert (y i) (G ∪ (A' ∪ (C' ∪ W)))
  have l (u) (i : u ∈ G) : u ≤ w := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl|rfl|rfl|rfl)|i
    exacts [botElem_le hreg _,p.le.trans t'.le,t'.le,h.le,k.le,le_rfl,L _ i]
  have y' := e.shape.right _ _ s le_rfl
  obtain ⟨I,f,P,H',Z⟩ := E' G' (by
    intro u a
    simp only [G',Finset.mem_union,Finset.mem_insert] at a
    rcases a with rfl|a|a|a|a
    exacts [y',(l _ a).trans_lt (b.trans_lt y'),H _ a,X _ a,Q _ a])
  have Y' : y i ∈ I := H' (Finset.mem_insert_self _ _)
  have I' : G ⊆ I := fun _ m => H' (by simp [G',m])
  have A₁ : d ∈ G := by simp [G]
  have W₁ : w ∈ G := by simp [G]
  have O : o ∈ G := by simp [G]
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
  have C₁ := D.normalize hreg U (E.restrict I') O A₁ R₀ v
    (fun _ m => (l _ m).trans b)
    (fun _ m => (fL _ m).trans (e.shape.le _ s.le))
    B nz p (by simp [G]) S' fR W₁ h.le fD fK fW
  have f' : restoreThrough d f w = f w := if_neg t'.not_ge
  refine ⟨_,C₁.restrict B',if_pos le_rfl,fW.trans_eq f'.symm,
    f'.le.trans (fL _ W₁),?_⟩
  intro a m v
  rcases le_or_gt a d with r|r
  · exact (show restoreThrough d f a = a from if_pos r).trans_lt (r.trans_lt D.low)
  have w' := show a ≤ z from A.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,v⟩))
  refine (show restoreThrough d f a = f a from if_neg r.not_ge).trans_lt ?_
  exact w'.eq_or_lt.elim (fun e => (congrArg f e).trans_lt Z)
    (fun g => (P.mono _ (I' (B' m)) _ (I' (by simp [G])) g).trans Z)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.compress
