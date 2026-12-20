import LogicUnity.CrossRepo.JointPinsClosureNonmovingTest

/-!
# Quiet roofs among the common starts

A quiet roof passes to every smaller start reaching it. At
a mixed interval each quiet common start is strictly below
every high moved output. To obtain strictness, use the
response twice on the motion at the maximum.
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

include hreg in
theorem QuietRoof.lower (Q : QuietRoof q t) (R : Reach a t) : QuietRoof q a := by
  classical
  intro n x y e Y i j g
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro l
  have M := descend hreg e (show Reach a (y n) from Y.symm ▸
    JointPinsCoreHardWalls.reach_refl a) j ((e.shape.right _ _ j le_rfl).trans_eq Y) l
  let F := ({o,x i,y i,a} : Finset Ω)
  have G : On F 2 (triple (o) (x i) a) (triple (o) (y i) a) := by
    intro j h
    interval_cases j <;> simp [F,triple,cons]
  have O : OrderOn F id := fun _ _ _ _ h => h
  have L (z) (m : z ∈ F) : z ≤ a := by
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|m
    exacts [botElem_le hreg _,(M.1.trans M.hi).le,M.hi.le,m.le]
  have E' := (top_iff O L G (show Reach (id a) t from R)).mpr M.2
  have B : Function.update id a t (x i) = x i := Function.update_of_ne (l.trans M.hi).ne _ _
  have C' : Function.update id a t (y i) = y i := Function.update_of_ne M.hi.ne _ _
  have V := Q _ _ _ E' (Function.update_self ..) 1 (by decide) (g.trans B.ge)
  exact l.ne (B.symm.trans (V.trans C'))

include hreg in
theorem QuietRoof.ceiling (Q : QuietRoof q a) (R : Reach a t)
    (M : Motion q t b c) : a ≤ c := by
  by_contra! h
  have N := descend hreg M.2 R (i:=1) (by decide) h M.1
  exact M.1.ne (Q _ _ _ N.2 rfl 1 (by decide) M.lo.le)

include hreg in
theorem MinimalMixed.above_quiet (K : MinimalMixed t δ)
    (T : Region q t δ) (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t)
    (Q : QuietRoof q a) (R : Reach a t) : a < x i := by
  classical
  obtain ⟨_,M⟩ := K.local_lower hreg T e h v j g l u
  let F := ({q,x i,y i,t} : Finset Ω)
  have X : x i ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  obtain ⟨f,G,fq,fy,ft,_⟩ := K.local_copy hreg T e h v j g l u F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|m
    exacts [T.lt.le,l.le.trans u,u,m.le])
  have N := M.map G (by simp [F]) X Y (by simp [F])
  rw [fq,ft,fy] at N
  let A := insert (f (x i)) F
  have D : F ⊆ A := Finset.subset_insert _ _
  obtain ⟨k,P,kq,ky,kt,_⟩ := K.local_copy hreg T e h v j g l u A (by
    intro z m
    simp only [A,F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|m
    exacts [N.1.le.trans (l.le.trans u),T.lt.le,l.le.trans u,u,m.le])
  have V := N.map P (by simp [A,F]) (Finset.mem_insert_self _ _) (D X) (by simp [A,F])
  rw [kq,kt] at V
  exact (Q.ceiling hreg R V).trans_lt ((P.mono _ (D X) _ (D Y) l).trans_eq ky)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietRoof.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.above_quiet
