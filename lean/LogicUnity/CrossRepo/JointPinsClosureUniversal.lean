import LogicUnity.CrossRepo.JointPinsClosureSplitCut

/-!
# Rows at an immediate moving input with a low fixed prefix

A motion to the boundary has an immediate roof. Copies of it
can be required to fix an arbitrary finite set below the boundary.
Raising the final tested point by reach then gives every target
compatible with the original low prefix and the terminal bound.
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



variable {i : ℕ}

variable {δ : Ω}

theorem TowerBoundary.immediate (U : TowerBoundary q d t δ)
    (N : Motion (o) a d b) : b ⋖ a := by
  have W := row_system hreg N.2 (i:=1) (by decide) N.lo
    (JointPinsCoreHardWalls.reach_refl d)
  refine ((W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_left ?_).1
  intro M
  exact N.1.ne (marked_finite N.2 M (i:=1) (by decide) (FiniteLayer.base _))

theorem TowerBoundary.universal (U : TowerBoundary q d t δ)
    (sh : Shape n x y) (N : Motion (o) (y n) d (y i)) (v : y n ≤ t)
    (j : i < n) (g : d ≤ x i) (k : x 0 ≤ d)
    (prior : ∀ s < n, s ≠ i → x s = y s ∧ y s < d) :
    E n x y := by
  classical
  have w := U.immediate hreg N
  have u := N.hi.le.trans v
  have J := (U.limit.reach hreg U.lt.le).2.lower g ((sh.le _ j.le).trans u)
  refine unfold_E.mpr ⟨sh,?_⟩
  intro F low
  let B := insert q (F.filter (· < d))
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have h : B.max' m < d := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun r => r.trans_lt U.limit.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨r,t',l,_,T⟩ := U.limit.2 _ h
  let G := insert (y i) F
  have Y : y i ∈ G := Finset.mem_insert_self _ _
  have Z : F ⊆ G := Finset.subset_insert _ _
  obtain ⟨f,H,A⟩ := T.fixed _ _ _ N.2 (v.trans_lt U.base.bound)
    1 (by decide) (l.trans N.1).le u G (by
      intro z p
      change z < y n
      rcases Finset.mem_insert.mp p with rfl|p
      exacts [N.hi,low _ p])
  have R : PosCopy (y n) (o) G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have E := R.restrict Z
  have P := show f (y i) = d from H.pin 1 (by decide) Y
  have K (z) (m : z ∈ F) (e : z < d) : Function.update f (y i) (x i) z = z :=
    (Function.update_of_ne (e.trans N.1).ne _ _).trans
      (A _ (Z m) ((B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,e⟩))).trans t'.le))
  have L (z) (m : z ∈ F) := w.le_of_lt (low _ m)
  have O : OrderOn F f := E.mono
  refine ⟨Function.update f (y i) (x i),O.top L (P.le.trans g),fun _ m v => K _ m (v.trans_le k),?_,?_,?_⟩
  · intro s h z
    have h' := h.lt_of_ne fun r => (low _ z).ne (congrArg y r)
    by_cases p : s = i
    · subst s
      exact Function.update_self ..
    obtain ⟨a,b⟩ := prior _ h' p
    exact (K _ z b).trans a.symm
  · intro z m
    rcases (L _ m).eq_or_lt with e|e
    · rw [e,Function.update_self]
      exact sh.left _ _ j le_rfl
    rw [Function.update_of_ne e.ne]
    exact ((H.mono _ (Z m) _ Y e).trans_eq P).trans_le
      (g.trans (sh.left _ _ j le_rfl).le)
  intro m a b e s
  exact (top_iff O L s (show Reach (f (y i)) (x i) from P.symm ▸ J)).mpr
    (E.keep _ _ _ e s)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TowerBoundary.immediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TowerBoundary.universal
