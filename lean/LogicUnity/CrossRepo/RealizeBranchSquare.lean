import LogicUnity.CrossRepo.RealizeBranchLiteral

/-!
# Completion is a natural transformation of actual finite iterations

Each vertical map is the elementary lift of the raw bump. Both the
bonding squares and the comparisons with the two limits commute.
-/

namespace LogicUnity.CrossRepo.RealizeBranches

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic
open MixedIter (uniform Power prefixIso prefix_seed prefix_elementary liftIndex
  lift_comp lift_seed lift_range emb_el)

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
    {P Q : Pat} {T : Deck}

variable {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} {j : E.A}
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

structure Change (f g b : ℕ → ℕ) : Prop where
  before : StrictMono f
  after : StrictMono g
  move : StrictMono b
  fits : ∀ n, b (f n + 1) = g n + 1

namespace Change
variable {f g b : ℕ → ℕ} (a : Change f g b)

def atIndex (n : ℕ) : Ix f n ↪o Ix g n :=
  OrderEmbedding.ofStrictMono
    (fun k => ⟨b k.val, Nat.lt_succ_of_le ((a.move.monotone
      (Nat.le_of_lt_succ k.isLt)).trans_eq (a.fits n))⟩) (fun _ _ e => a.move e)

noncomputable def up (U : NormalMeasure Ω) (n : ℕ) : Stage U f n ↪o Stage U g n :=
  liftIndex U (a.atIndex n)

theorem up_el (U : NormalMeasure Ω) (n : ℕ) : Elementary (a.up U n) :=
  emb_el (uniform U (Ix f n)) (uniform U (Ix g n)) (a.atIndex n).strictMono (fun _ => rfl)

omit [WellFoundedLT Ω] in
theorem to_limit (U : NormalMeasure Ω) (n : ℕ) (x : Stage U f n) :
    leg U g n (a.up U n x) = shift U b a.move (leg U f n x) := by
  apply (prefixIso U).injective
  rw [leg_eq,MixedIter.prefix_shift,leg_eq]
  change liftIndex U (slotsIn g n) (liftIndex U (a.atIndex n) x) = _
  rw [←lift_comp,←lift_comp]
  rfl

omit [WellFoundedLT Ω] in
theorem natural (U : NormalMeasure Ω) (n : ℕ) (x : Stage U f n) :
    bond U a.after n (a.up U n x) = a.up U (n+1) (bond U a.before n x) := by
  apply (leg U g (n+1)).injective
  exact (compatible U a.after n _).trans ((a.to_limit U n _).trans
    ((congrArg (shift U b a.move) (compatible U a.before n x).symm).trans
      (a.to_limit U (n+1) _).symm))

omit [WellFoundedLT Ω] in
theorem forced (U : NormalMeasure Ω) (G : IterUlt U → IterUlt U) :
    (∀ n x, G (leg U f n x) = leg U g n (a.up U n x)) ↔ G = shift U b a.move := by
  constructor
  · intro h
    funext x
    obtain ⟨n,y,rfl⟩ := full U a.before x
    exact (h n y).trans (a.to_limit U n y)
  · rintro rfl
    exact fun n x => (a.to_limit U n x).symm

theorem compare {p q : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
    (k : Charts f p u) (l : Charts g q v) (e : q ∘ b = p) (n : ℕ) (x : Stage U f n) :
    l.finite D n (a.up U n x) = k.finite D n x := by
  rw [←l.triangle,←k.triangle,a.to_limit]
  exact congrFun ((D.factor k.mono l.mono a.move).mpr e) _

end Change

namespace Lower
variable {a i : ℕ} (h : Lower P a i)
local notation "X" => attach P a
local notation "Z" => fullcomp (attach P a) (i+1)
local notation "B" => bump (i+1) (cost (attach P a) i)
local notation "T'" => RealizeQiTrace.complete (attach P a) T i

include h
theorem sizes (n : ℕ) : width (Z) n = width (X) n + cost (X) i := by
  rw [width,h.pattern_swap]
  exact h.live.length h.original.1 h.original.2 (h.before_all n)

theorem change : Change (width (X)) (width (Z)) B := by
  refine ⟨grows h.original.1 h.original.2,grows h.valid_after.1 h.valid_after.2,bump_increasing _ _,?_⟩
  intro n
  have e := h.before_all n
  rw [h.sizes,bump,if_pos (by omega)]
  omega

theorem same_names (s : AtLimit C j (X) T) :
    named C j (Z) T' ∘ B = named C j (X) T := by
  funext k
  simp only [Function.comp_apply,named,h.point_swap s,filled_bump]

theorem limit_square (s : AtLimit C j (X) T) :
    D.includeOld (h.after s).mono ∘ shift U _ h.change.move = D.includeOld s.mono ∧
    ∀ x, D.includeOld (h.after s).mono x ∈ Set.range (D.includeOld s.mono) ↔
      Avoids x (i+1) (cost (X) i) :=
  D.insert_full s.mono (h.after s).mono (fun k => congrFun (h.same_names s) k)

theorem finite_square (s : AtLimit C j (X) T) (n : ℕ) (x : Stage U (width (X)) n) :
    (h.after s).charts.finite D n (h.change.up U n x) = s.charts.finite D n x :=
  h.change.compare D s.charts (h.after s).charts (h.same_names s) n x

end Lower

end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.Change.up_el
#print axioms LogicUnity.CrossRepo.RealizeBranches.Change.to_limit
#print axioms LogicUnity.CrossRepo.RealizeBranches.Change.natural
#print axioms LogicUnity.CrossRepo.RealizeBranches.Change.forced
#print axioms LogicUnity.CrossRepo.RealizeBranches.Change.compare
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.change
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.same_names
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.limit_square
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.finite_square
