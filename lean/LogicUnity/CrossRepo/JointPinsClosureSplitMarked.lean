import LogicUnity.CrossRepo.JointPinsClosureSplitAbove

/-!
# Preservation when the lower endpoint is marked

Lower pairs are fixed at a marked row. If the terminal
pair crosses the cut, the common reach transports it.
If a proper pair lies in the interval, the smaller
restoration handles the suffix.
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



variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ}

theorem SplitCopy.last (P : SplitCopy (o) d b t a F f)
    (B : SplitCut (o) d b t) (U : TowerBoundary q d t S)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (low : ∀ i < n, y i < d) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have W := P.copy.keep _ _ _ e m
  have J (z) (p : z ∈ F) (h : z < d) : f z = restoreThrough b f z :=
    (P.copy.fix _ p h).trans (show restoreThrough b f z = z from if_pos (h.trans B.low).le).symm
  have L (z) (h : b < z) : f z = restoreThrough b f z :=
    (show restoreThrough b f z = f z from if_neg h.not_ge).symm
  have G (t : f (x n) = restoreThrough b f (x n)) :
      E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
    refine W.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    exacts [t,J _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (low _ j)),L _ k,
      J _ (m _ j.le).2 (low _ j)]
  rcases lt_or_ge (x n) d with r|r
  · exact G (J _ (m _ le_rfl).1 r)
  rcases lt_or_ge b (x n) with x'|x'
  · exact G (L _ x')
  have V := P.raised.trans_lt (P.copy.mono _ P.cut _ (m _ le_rfl).2 k)
  have R := (U.limit.reach hreg U.lt.le).2.lower
    (B.low.trans V).le (P.dst _ (m _ le_rfl).2)
  rcases Nat.eq_zero_or_pos n with rfl|p
  · have A : Reach (x 0) (y 0) :=
      e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
    have t := r.eq_or_lt.resolve_right fun l => k.not_ge (B.strong.level.blocks (A.param l) x')
    exact G ((congrArg f t.symm).trans (P.fixed.trans (t.trans
      (show restoreThrough b f (x 0) = x 0 from if_pos x').symm)))
  have v : d ≤ (f ∘ x) n := r.eq_or_lt.elim
    (fun z => P.fixed.ge.trans_eq (congrArg f z))
    (fun z => P.fixed.ge.trans (P.copy.mono _ P.start _ (m _ le_rfl).1 z).le)
  have l (i) (j : i < n) : (f ∘ y) i < d :=
    (P.copy.fix _ (m _ j.le).2 (low _ j)).trans_lt (low _ j)
  have D := shorten_terminal W p R v l r (x'.trans V.le) le_rfl
  refine E.congr D ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [restoreThrough,x']
  · rw [Function.update_of_ne j.ne]
    exact J _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (low _ j))
  · rw [Function.update_self]
    exact L _ k
  rw [Function.update_of_ne j.ne]
  exact J _ (m _ j.le).2 (low _ j)

theorem SplitCopy.marked (P : SplitCopy (o) d b t a F f)
    (B : SplitCut (o) d b t) (U : TowerBoundary q d t S)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (j : i < n) (g : d ≤ y i)
    (M : Marked (Response n x y E E) (y n) d d)
    (I : ∀ c < a, SplitRestore (o) d b t c) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have u := P.src _ (m _ le_rfl).2
  have v := u.trans_lt U.base.bound
  have X := U.limit.floor e v j g (P.src _ (m _ j.le).2)
  have z := X.trans_lt (e.shape.left _ _ j le_rfl)
  have h : b < x n := lt_of_not_ge fun l =>
    k.not_ge ((B.strong.pin e k M le_rfl z.le l).ge.trans l)
  have D (s) (l : s < n) (k' : x s ≤ b) : x s = y s := by
    rcases lt_or_ge (y s) d with p|p
    · have s' : s < i := by
        by_contra! r
        rcases r.eq_or_lt with rfl|r
        exacts [p.not_ge g,p.not_ge (g.trans (e.shape.right _ _ r l.le).le)]
      exact U.limit.prior e v j g (P.src _ (m _ j.le).2) s' p
    exact B.strong.pin e k M l.le (U.limit.floor e v l p (P.src _ (m _ l.le).2)) k'
  by_cases A : ∃ s < n, d ≤ y s ∧ y s ≤ b
  · obtain ⟨s,l,p,q⟩ := A
    have Z := (e.shape.le _ l.le).trans q
    have L0 : x 0 ≤ b := (Nat.zero_le s).eq_or_lt.elim
      (fun t => (congrArg x t).le.trans Z)
      (fun t => (e.shape.left _ _ t l.le).le.trans Z)
    exact P.above hreg B e m (B.through hreg U e k u l p q) h L0 D I
  have W := P.copy.keep _ _ _ e m
  have J (z) (p : z ∈ F) (l : z ≤ b → z < d) : f z = restoreThrough b f z := by
    by_cases k : z ≤ b
    · exact (P.copy.fix _ p (l k)).trans (show restoreThrough b f z = z from if_pos k).symm
    exact (show restoreThrough b f z = f z from if_neg k).symm
  refine W.congr ?_ ?_
  · intro s l
    apply J _ (m _ l).1
    intro p
    have l' := l.lt_of_ne fun h' => h.not_ge (h' ▸ p)
    exact lt_of_not_ge fun t => A ⟨s,l',D _ l' p ▸ t,(D _ l' p).ge.trans p⟩
  intro s l
  apply J _ (m _ l).2
  intro p
  exact lt_of_not_ge fun t => A ⟨s,l.lt_of_ne fun j => k.not_ge (j ▸ p),t,p⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SplitCopy.last
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SplitCopy.marked
