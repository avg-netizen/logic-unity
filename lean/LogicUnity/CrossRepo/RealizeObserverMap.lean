import LogicUnity.CrossRepo.RealizeObserverIdem

/-!
# Transport of the ultrafilter witnesses themselves

Apply a word to each letter of a list by its compiler factorization.
This preserves concatenation exactly, so the actual ultrafilter travels
with the comparison. Composition agrees already on the syntax of lists.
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


open RealizeQiFactors (factors nest)
open Filter
attribute [local instance] Ultrafilter.semigroup

def actList (c : Code) : Stack →ₙ* Stack := FreeSemigroup.map (nest (factors c))

def liftList (c : Code) (P : Ultrafilter Stack) := P.map (actList c)

theorem combine_code (c : Code) : combine (factors c) = codePoint c := by
  apply RealizeLaverLimit.ext
  intro i
  rw [combine_compiler,read_point]

theorem on_profile (c : Code) (t : Stack) :
    profile (actList c t) = app (codePoint c) (profile t) := by
  induction t using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [actList,FreeSemigroup.map_of]
    have e (a : LTerm) : profile (FreeSemigroup.of a) = word a :=
      comp_top _
    rw [e,e,combine_nest,combine_code]
  | ih2 x y hx hy =>
    rw [map_mul,profile_mul,hx,hy,profile_mul,app_comp]

theorem nested (xs ys : List LTerm) (a : LTerm) :
    nest (xs ++ ys) a = nest xs (nest ys a) := by
  induction xs with
  | nil => rfl
  | cons _ _ h => rw [List.cons_append,nest,h,nest]

theorem list_comp (b c : Code) (t : Stack) :
    actList (.comp b c) t = actList b (actList c t) := by
  induction t using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [actList,actList,actList,FreeSemigroup.map_of,FreeSemigroup.map_of,
      FreeSemigroup.map_of,factors,nested]
  | ih2 _ _ l r => rw [map_mul,map_mul,map_mul,l,r]

theorem lift_comp (b c : Code) (P : Ultrafilter Stack) :
    liftList (.comp b c) P = liftList b (liftList c P) := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro p
  change (∀ᶠ t in (P : Filter Stack), p (actList (.comp b c) t)) ↔
    ∀ᶠ t in (P : Filter Stack), p (actList b (actList c t))
  simp only [list_comp]

theorem lift_mul (c : Code) (P Q : Ultrafilter Stack) :
    liftList c (P*Q) = liftList c P * liftList c Q := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro p
  change (∀ᶠ t in (P : Filter Stack), ∀ᶠ u in (Q : Filter Stack), p (actList c (t*u))) ↔
    ∀ᶠ t in (P : Filter Stack), ∀ᶠ u in (Q : Filter Stack), p (actList c t * actList c u)
  simp only [map_mul]

theorem lift_idempotent (c : Code) {P : Ultrafilter Stack} (h : FreeIdem P) :
    FreeIdem (liftList c P) := by
  have e : liftList c P * liftList c P = liftList c P := by rw [←lift_mul,h.2]
  exact ⟨stack_free e,e⟩

theorem lift_profile (c : Code) (P : Ultrafilter Stack) :
    lim (liftList c P) profile = app (codePoint c) (lim P profile) := by
  apply RealizeLaverLimit.ext
  intro n
  rw [read_lim]
  change ∀ᶠ t in (P : Filter Stack), (profile (actList c t)).val n = _
  filter_upwards [stable P n] with t l
  rw [on_profile,app_at,app_at,l]

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.combine_code
#print axioms LogicUnity.CrossRepo.RealizeObservers.on_profile
#print axioms LogicUnity.CrossRepo.RealizeObservers.list_comp
#print axioms LogicUnity.CrossRepo.RealizeObservers.lift_comp
#print axioms LogicUnity.CrossRepo.RealizeObservers.lift_mul
#print axioms LogicUnity.CrossRepo.RealizeObservers.lift_idempotent
#print axioms LogicUnity.CrossRepo.RealizeObservers.lift_profile
