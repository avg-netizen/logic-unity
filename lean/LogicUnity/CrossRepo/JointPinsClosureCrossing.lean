import LogicUnity.CrossRepo.JointPinsClosureRelativeAge

/-!
# Terminal rows at a relative level

Escaping a relative level inside a reach has the same consequence
as escaping the reach itself. All preceding pins lie strictly
below the base, and terminal source restoration remains valid.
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


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem FixThrough.age (A : FixThrough q n x y) (e : E n x y) (k : q < x n) :
    Age q (x n) (y n) := by
  have l := e.shape.le _ le_rfl
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact ‹q < x n›
  · intro i j d h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact k.trans_le l
  · intro i j
    interval_cases i
    exacts [le_rfl,l]
  intro F low
  obtain ⟨f,H,K⟩ := A F low
  refine ⟨f,H.mono,fun _ m h => K _ m (show _ < q from h).le,?_,H.bound,H.keep⟩
  intro i j d
  interval_cases i
  exacts [K _ d le_rfl,(lt_irrefl (y n) (low _ d)).elim]

theorem Region.map_reach (T : Region q t c) (H : PosCopy a b F f)
    (Q : q ∈ F) (fq : f q = q) (m : d ∈ F) (j : q ≤ d) (u : d ≤ t) :
    Reach q (f d) := by
  have R : Reach (f q) (f d) :=
    H.keep _ _ _ (Reach.lower T.top.1 j u) (fun _ _ => ⟨Q,m⟩)
  rwa [fq] at R

theorem Region.cross (T : Region q t c) {A : Finset Ω} (J : Exterior q t c A) (K : PrefixLevel q a) (v : a ≤ t)
    (e : E n x y) (b : y n < c) (g : q < x n) (l : x n ≤ a)
    (u : a < y n) : Outside q A n x y := by
  classical
  rcases lt_or_ge t (y n) with z|z
  · exact J.2 _ _ _ e b g (l.trans v) z
  have pos : 0 < n := by
    by_contra! j
    obtain rfl := Nat.eq_zero_of_le_zero j
    have R : Reach (x 0) (y 0) :=
      e.congr (by intro i k; interval_cases i; rfl) (by intro i k; interval_cases i; rfl)
    exact u.not_ge (K.blocks (R.param g) l)
  have h (i) (j : i < n) : y i < q := by
    by_contra! k
    have A := T.fixed _ _ _ e b i j k ((e.shape.right _ _ j le_rfl).le.trans z)
    exact u.not_ge (K.blocks (A.age e g) l)
  refine ⟨pos,h,?_⟩
  intro F v f _ M H Q fq bound
  have W := H.keep _ _ _ e M
  have R := T.map_reach H Q fq (M _ le_rfl).2 ((g.le.trans l).trans u.le) z
  have Y := fq.ge.trans_lt (H.mono _ Q _ (M _ le_rfl).1 g)
  have Z (i) (j : i < n) : (f ∘ y) i < q :=
    (H.fix _ (M _ j.le).2 (h _ j)).trans_lt (h _ j)
  have D := shorten_terminal W pos R Y.le Z g.le bound le_rfl
  refine E.congr D ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp
  · simp [j.ne,H.fix _ (M _ j.le).1 ((e.shape.le _ j.le).trans_lt (h _ j))]
  · simp
  simp [j.ne,H.fix _ (M _ j.le).2 (h _ j)]

theorem Region.pin (T : Region q t c) (K : PrefixLevel q a) (v : a ≤ t)
    (e : E n x y) (b : y n < c) (j : i < n)
    (g : q < x i) (l : x i ≤ a) : y i ≤ a :=
  K.blocks (T.aligned.age e b j g (T.proper _ _ _ e b _ j g.le (l.trans v))) l

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.cross
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.pin
