import LogicUnity.CrossRepo.RealizeObserverQuotient

/-!
# Fixed-point experiments after a list of actual applications

Two expressions are tested after the same nonempty list of left
applications. For a filter on the lists any fixed finite collection
of tests can be required simultaneously on a large set.
-/

namespace LogicUnity.CrossRepo.RealizeObservers

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)


open Filter

def attach : List LTerm → Code → Code
  | [],a => a
  | t::ts,a => .app (RealizeQiComparison.pure t) (attach ts a)

def run (t : Stack) := attach (letters t)

theorem run_mul (t q : Stack) (a : Code) : run (t*q) a = run t (run q a) := by
  have h (xs ys : List LTerm) : attach (xs ++ ys) a = attach xs (attach ys a) := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [List.cons_append,attach,ih,attach]
  exact h (letters t) (letters q)

theorem code_pure (t : LTerm) : codePoint (RealizeQiComparison.pure t) = word t := by
  induction t with
  | gen => rfl
  | dot a b e f => rw [RealizeQiComparison.pure,codePoint,e,f,app_word]

theorem run_at (t : Stack) (a : Code) :
    codePoint (run t a) = app (profile t) (codePoint a) := by
  have h (xs : List LTerm) : codePoint (attach xs a) = app (combine xs) (codePoint a) := by
    induction xs with
    | nil => rw [attach,combine,top_app]
    | cons _ _ ih => rw [attach,codePoint,code_pure,ih,combine,comp_app]
  exact h (letters t)

def Experiments (C : ComposeLaws E) (j : E.A) (F : Filter Stack) (a b : Code) : Prop :=
  ∀ (h : Context) (y : Y), ∀ᶠ t in F,
    D.onMap E (eval C j (h.plug (run t a))) y = y ↔
    D.onMap E (eval C j (h.plug (run t b))) y = y

include L in
theorem tests_filter (F : Filter Stack) (a b : Code) :
    Experiments D C j F a b ↔
      ∀ n, ∀ᶠ t in F, residue n (run t a) = residue n (run t b) := by
  let H := RealizeHull.levels E j
  constructor
  · intro r n
    cases n with
    | zero =>
      refine Eventually.of_forall fun t => ?_
      have p := bounds 0 (run t a)
      have q := bounds 0 (run t b)
      simp only [pow_zero] at p q
      omega
    | succ n =>
      let P := fun k t =>
        D.onMap E (W (after (run t a) k)) (mark D j n) = mark D j n ↔
        D.onMap E (W (after (run t b) k)) (mark D j n) = mark D j n
      have u : ∀ᶠ t in F, ∀ k ∈ Set.Iio (2^(n+1)), P k t := by
        rw [eventually_all_finite (Set.finite_Iio _)]
        intro k _
        simpa only [P,plug_probe] using r (probe k) (mark D j n)
      filter_upwards [u] with t g
      have q := g (delay (n+1) (run t a)) (delay_lt _ _)
      unfold P at q
      rw [measure D j L H,measure D j L H,gauge_at,success,detects] at q
      exact q.mp rfl
  intro r h y
  filter_upwards [r (gauge D j y)] with t e
  rw [measure D j L H,measure D j L H,h.preserves e]

variable (P : Ultrafilter Stack)

theorem stable (n : ℕ) :
    ∀ᶠ t in (P : Filter Stack), (profile t).val n = (lim P profile).val n :=
  (read_lim _ _ _ _).mp rfl

theorem under_filter (a b : Code) :
    (∀ n, ∀ᶠ t in (P : Filter Stack), residue n (run t a) = residue n (run t b)) ↔
      Kernel (lim P profile) a b := by
  have test (t : Stack) (n : ℕ) (z : (profile t).val n = (lim P profile).val n) (a : Code) :
      residue n (run t a) = (app (lim P profile) (codePoint a)).val n := by
    rw [←read_point,run_at,app_at,app_at,z]
  constructor
  · intro d
    apply RealizeLaverLimit.ext
    intro n
    obtain ⟨t,e,u⟩ := ((stable P n).and (d n)).exists
    rw [←test t n e,←test t n e,u]
  intro d n
  filter_upwards [stable P n] with t e
  rw [test t n e,test t n e,d]

include L in
theorem observation (a b : Code) :
    Experiments D C j P a b ↔ Kernel (lim P profile) a b := by
  rw [tests_filter D j L,under_filter]

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.run_mul
#print axioms LogicUnity.CrossRepo.RealizeObservers.run_at
#print axioms LogicUnity.CrossRepo.RealizeObservers.tests_filter
#print axioms LogicUnity.CrossRepo.RealizeObservers.stable
#print axioms LogicUnity.CrossRepo.RealizeObservers.under_filter
#print axioms LogicUnity.CrossRepo.RealizeObservers.observation
