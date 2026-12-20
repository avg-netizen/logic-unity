import LogicUnity.CrossRepo.JointPinsClosureQuietBoundary

/-!
# Testing the first nonquiet common roof

One proper movement and the reach to the maximum suffice
to prevent a decrease of the first nonquiet common point.
A high mover cannot have its input on or above this point
and its output below.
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


variable {r δ w : Ω} {i : ℕ}

theorem nonquiet_iff : ¬QuietRoof q w ↔ ∃ b c, q ≤ b ∧ Motion (o) w b c := by
  constructor
  · intro H
    unfold QuietRoof at H
    push Not at H
    obtain ⟨n,x,y,e,Y,i,j,g,k⟩ := H
    subst w
    exact ⟨x i,y i,g,descend hreg e (JointPinsCoreHardWalls.reach_refl _)
      j (e.shape.right _ _ j le_rfl) ((e.shape.le _ j.le).lt_of_ne k)⟩
  rintro ⟨b,c,g,H⟩ Q
  exact H.1.ne (Q _ _ _ H.2 rfl 1 (by decide) g)

include hreg in
theorem Region.pass_quiet (T : Region q t δ)
    (e : E n x y) (v : y n < δ) (j : i < n) (g : q ≤ y i) (l : y i ≤ t)
    (Q : QuietRoof q (x i)) : QuietRoof q (y i) := by
  classical
  by_contra Z
  obtain ⟨b,c,k,M⟩ := (nonquiet_iff hreg).mp Z
  let F := ({o,q,b,c,y i} : Finset Ω)
  have B : b ∈ F := by simp [F]
  have X : q ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  obtain ⟨f,H,D⟩ := T.fixed _ _ _ e v i j g l F (by
    intro z m
    have w := e.shape.right _ _ j le_rfl
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [(botElem_le hreg _).trans_lt w,g.trans_lt w,
      (M.1.trans M.hi).trans w,M.hi.trans w,w])
  have P : PosCopy (x n) q F f := ⟨H.mono,fun _ m l => D _ m l.le,H.bound,H.keep⟩
  have U := M.map P (by simp [F]) B (by simp [F]) Y
  rw [H.pin _ j.le Y] at U
  have W : q ≤ f b := (D _ X le_rfl).ge.trans (k.eq_or_lt.elim
    (fun r => (congrArg f r).le) (fun r => (P.mono _ X _ B r).le))
  exact U.1.ne (Q _ _ _ U.2 rfl 1 (by decide) W)

include hreg in
theorem QuietBoundary.test (D : QuietBoundary q a w t) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ w) ∧ ∀ F, A ⊆ F → ∀ r f,
      PosCopy r q F f → f q = q → Reach (f w) t → w ≤ f w := by
  classical
  obtain ⟨b,c,k,M⟩ := (nonquiet_iff hreg).mp D.moves
  let A := ({o,q,b,c,w} : Finset Ω)
  have v := M.1.trans M.hi
  refine ⟨A,?_,?_⟩
  · intro z m
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|m
    exacts [botElem_le hreg _,k.trans v.le,v.le,M.hi.le,m.le]
  intro F I r f P Q R
  have B : b ∈ F := I (by simp [A])
  have X : q ∈ F := I (by simp [A])
  have N := M.map P (I (by simp [A])) B (I (by simp [A])) (I (by simp [A]))
  have V : q ≤ f b := Q.ge.trans (k.eq_or_lt.elim
    (fun r => (congrArg f r).le) (fun r => (P.mono _ X _ B r).le))
  by_contra! h
  have L := D.quiet.lower hreg (R.lower (D.clear _ R h) (D.left.shape.le 0 le_rfl))
  exact N.1.ne (L _ _ _ N.2 rfl 1 (by decide) V)

include hreg in
theorem QuietBoundary.separate (D : QuietBoundary q a w t)
    (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (j : i < n)
    (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    y i < w ∨ w < x i := by
  classical
  refine or_iff_not_imp_left.mpr ?_
  intro N
  obtain ⟨A,L,H⟩ := D.test hreg
  let F := insert w (insert t (insert (y i) A))
  have b := D.right.shape.le 0 le_rfl
  have W : w ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  obtain ⟨f,P,fq,fy,ft,_⟩ := K.local_copy hreg T e h v j g l u F (by
    intro z m
    simp only [F,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [b,le_rfl,u,(L _ m).trans b])
  have R : Reach (f w) (f t) := P.keep _ _ _ D.right (fun _ _ => ⟨W,by simp [F]⟩)
  rw [ft] at R
  have J := H _ (fun _ m => by simp [F,m]) _ f P fq R
  rcases (le_of_not_gt N).eq_or_lt with rfl|k
  · exact (l.not_ge (J.trans_eq fy)).elim
  exact J.trans_lt ((P.mono _ W _ Y k).trans_eq fy)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.pass_quiet
#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietBoundary.separate
