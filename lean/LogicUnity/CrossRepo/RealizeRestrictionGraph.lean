import LogicUnity.CrossRepo.RealizeRestrictionLookup

/-!
# The entire old graph from a finite record

Rename just the coordinates of a least name. The renaming need not
extend to a globally increasing map. This formula is a semantic graph
description. The finite test takes the support as input.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ} {r t : Record}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

def Record.covers (r : Record) (A : Finset ℕ) := ∀ i ∈ A, r.atSlot i ≠ none

def Record.address (r : Record) (i : ℕ) := (r.atSlot i).getD 0

def Record.allows (r : Record) (xs : List ℕ) : Bool :=
  xs.all fun i => (r.atSlot i).isSome

theorem allows_iff (r : Record) (xs : List ℕ) :
    r.allows xs = true ↔ r.covers xs.toFinset := by
  simp only [Record.allows,Record.covers,List.all_eq_true,List.mem_toFinset]
  exact forall₂_congr fun i _ => by cases r.atSlot i <;> simp

noncomputable def rename (σ : ℕ → ℕ) (x : IterUlt U) : IterUlt U :=
  let S := uniform U ℕ
  (prefixIso U).symm (MixedIter.mk S ((MixedIter.name S (prefixIso U x)).comp σ))

omit [WellFoundedLT Ω] in
theorem shift_rename {p q σ : ℕ → ℕ} (m : StrictMono p) (l : StrictMono q)
    (x : IterUlt U) (h : ∀ i ∈ slots x, p (σ i) = q i) :
    shift U p m (rename σ x) = shift U q l x := by
  let S := uniform U ℕ
  let g := MixedIter.name S (prefixIso U x)
  apply (prefixIso U).injective
  rw [prefix_shift,prefix_shift,rename,OrderIso.apply_symm_apply]
  conv_rhs => rw [←MixedIter.mk_name S (prefixIso U x)]
  change MixedIter.mk S ((g.comp σ).comp p) = MixedIter.mk S (g.comp q)
  exact (MixedIter.mk_eq S).mpr (MixedIter.ae_of_forall S fun z =>
    g.sup _ _ fun i b => congrArg z (h i b))

include L

theorem domain (c : check n a = some r) (x : IterUlt U) :
    D.onMap E (eval C j a) (D.observe E j x) ∈ Set.range (D.observe E j) ↔
      r.covers (slots x) := by
  rw [D.domain,Record.covers]
  exact forall₂_congr fun i _ => by
    rw [Option.ne_none_iff_exists']
    exact exists_congr fun k => eq_comm.trans (checked j L c i k).symm

theorem graph (c : check n a = some r) (x y : IterUlt U) :
    D.onMap E (eval C j a) (D.observe E j x) = D.observe E j y ↔
      r.covers (slots x) ∧ rename r.address x = y := by
  have w (h : r.covers (slots x)) :
      D.onMap E (eval C j a) (D.observe E j x) = D.observe E j (rename r.address x) := by
    have t : ∀ i ∈ slots x, κ (r.address i) = E.act (eval C j a) (κ i) := by
      intro i e
      obtain ⟨k,u⟩ := Option.ne_none_iff_exists'.mp (h i e)
      rw [Record.address,u]
      exact ((checked j L c i k).mp u).symm
    unfold Representation.onMap Representation.observe Representation.includeOld
    rw [Function.comp_apply,D.commute,←shift_comp,Function.comp_apply]
    exact congrArg D.into (shift_rename _ _ x t).symm
  constructor
  · intro g
    have h := (domain D j L c x).mp ⟨_,g.symm⟩
    exact ⟨h,(D.model E j).incl.mono.injective ((w h).symm.trans g)⟩
  rintro ⟨h,rfl⟩
  exact w h

theorem uses (c : accepts n a = true) (x : IterUlt U) :
    D.onMap E (eval C j a) (D.observe E j x) ∈ Set.range (D.observe E j) ↔
      ∀ i ∈ slots x, i ∉ holes n a := by
  rw [D.domain]
  simp only [mem_holes j L c,not_not]

theorem total (c : accepts n a = true) :
    (∀ x, D.onMap E (eval C j a) (D.observe E j x) ∈ Set.range (D.observe E j)) ↔
      holes n a = [] := by
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i
    exact (uses D j L c _).mp (h (s i)) i (by rw [slots_seed];simp)
  intro h x
  rw [uses D j L c,h]
  simp

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.allows_iff
#print axioms LogicUnity.CrossRepo.RealizeRestriction.shift_rename
#print axioms LogicUnity.CrossRepo.RealizeRestriction.domain
#print axioms LogicUnity.CrossRepo.RealizeRestriction.graph
#print axioms LogicUnity.CrossRepo.RealizeRestriction.uses
#print axioms LogicUnity.CrossRepo.RealizeRestriction.total
