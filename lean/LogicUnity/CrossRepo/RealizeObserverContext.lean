import LogicUnity.CrossRepo.RealizeObserverFixed

/-!
# The largest congruence preserving old fixed-point tests

Contexts can use both operations on either side. To separate two
expressions it suffices to use repeated application to the generator.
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


inductive Context where
  | hole
  | appLeft (h : Context) (w : Code)
  | appRight (w : Code) (h : Context)
  | compLeft (h : Context) (w : Code)
  | compRight (w : Code) (h : Context)

def Context.plug : Context → Code → Code
  | .hole, a => a
  | .appLeft h w, a => .app (h.plug a) w
  | .appRight w h, a => .app w (h.plug a)
  | .compLeft h w, a => .comp (h.plug a) w
  | .compRight w h, a => .comp w (h.plug a)

theorem Context.preserves (h : Context) (e : residue n a = residue n b) :
    residue n (h.plug a) = residue n (h.plug b) := by
  induction h <;> simp only [plug,residue, *]

def probe : ℕ → Context
  | 0 => .hole
  | k+1 => .appLeft (probe k) .gen

theorem plug_probe (k : ℕ) (a : Code) : (probe k).plug a = after a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [probe,Context.plug,ih,after]

variable (V : Set (IterUlt U))

def Agree (C : ComposeLaws E) (j : E.A) (a b : Code) : Prop :=
  ∀ x ∈ V, (x,x) ∈ old D C j a ↔ (x,x) ∈ old D C j b

def Contextual (C : ComposeLaws E) (j : E.A) (a b : Code) : Prop :=
  ∀ h : Context, Agree D V C j (h.plug a) (h.plug b)

def Match (a b : Code) := ∀ x ∈ V, residue (depth H x) a = residue (depth H x) b

omit [WellFoundedLT Ω] in
theorem congruent {a b c d : Code} (l : Match H V a b) (r : Match H V c d) :
    Match H V (.app a c) (.app b d) ∧ Match H V (.comp a c) (.comp b d) := by
  constructor <;> intro x t <;> rw [residue,residue,l x t,r x t]

include L H

theorem all_contexts (a b : Code) : Contextual D V C j a b ↔ Match H V a b := by
  constructor
  · intro h x t
    refine (read_from_point D j L H a b x).mp ?_
    intro k _
    simpa only [plug_probe] using h (probe k) x t
  intro e h x t
  rw [measured D j L H,measured D j L H,h.preserves (e x t)]

theorem one_sided (a b : Code) :
    Contextual D V C j a b ↔ ∀ k, Agree D V C j (after a k) (after b k) := by
  refine ⟨fun h k => by simpa only [plug_probe] using h (probe k), fun h => ?_⟩
  exact (all_contexts D j L H V a b).mpr fun x t =>
    (read_from_point D j L H a b x).mp fun k _ => h k x t

theorem largest {R : Code → Code → Prop}
    (step : ∀ a b, R a b → R (.app a .gen) (.app b .gen))
    (ok : ∀ a b, R a b → Agree D V C j a b) (h : R a b) :
    Contextual D V C j a b := by
  rw [one_sided D j L H]
  intro k
  apply ok
  induction k with
  | zero => exact h
  | succ k ih => exact step _ _ ih

theorem both {a b c d : Code} (l : Contextual D V C j a b) (r : Contextual D V C j c d) :
    Contextual D V C j (.app a c) (.app b d) ∧ Contextual D V C j (.comp a c) (.comp b d) := by
  simp only [all_contexts D j L H] at l r ⊢
  exact congruent H V l r

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.Context.preserves
#print axioms LogicUnity.CrossRepo.RealizeObservers.congruent
#print axioms LogicUnity.CrossRepo.RealizeObservers.all_contexts
#print axioms LogicUnity.CrossRepo.RealizeObservers.one_sided
#print axioms LogicUnity.CrossRepo.RealizeObservers.largest
#print axioms LogicUnity.CrossRepo.RealizeObservers.both
