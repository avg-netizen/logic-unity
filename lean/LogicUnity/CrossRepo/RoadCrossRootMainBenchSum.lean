import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatProg

/-!
# Order and addition of one measure as a level

The level `sums r h`: a pattern is a number of points with finitely many signed facts x a < x b, x a + x b = x c, "x a is
closed", x a = 1 (`MainMeasPat.Dat`, `pat`); the worlds are the linear orders I in `Type`; the points are those of the
iterate `(plus r h).Iter I`; a copy is a tuple with these facts. As embeddings we take the shifts, the maps between
iterates that come from an increasing map of the index orders.

* `sums_not_least`, `sums_not_least_neg`: along no index order does every pattern that occurs have a least copy: once with
  two positive facts, once with all facts about three points. So `Compare`, `Agree` and `Passes` fail.
* `sums_occ`: which patterns occur is decidable along every index order, and the same patterns occur along all infinite ones.
* `sums_front`: along ω a program lists the minimal copies.
* `sums_common`: two index orders embed in one.

`Recover` fails: `sums_not_recover` in `BenchSumRec`. The known theorem on recovery with sums (`MainMeasSum.recover_plus`) asks that a map keeps the maps
x ↦ x·ω^(ω^j) as well, and these are not facts of the patterns here.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat

set_option autoImplicit false

universe u

/-- The index orders. -/
structure Idx where
  I : Type
  [ord : LinearOrder I]

attribute [instance] Idx.ord

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **Patterns with order and sums.** -/
noncomputable def sums : Level where
  Pat := Dat
  size D := D.1
  size_comp := Computable.fst
  World := Idx
  Pt w := (plus r h).Iter w.I
  Copy D _ x := Copy r h (pat D) x
  Emb _ _ g := ∃ σ, ∃ hσ : StrictMono σ, g = (plus r h).ext hσ

/-! ### The first score fails -/

/-- Four points y, x, u, v with y < x and u + v = x. -/
def posCode : Dat := (4, [((.lt 0 1 : Ft 4), true), (.sum 2 3 1, true)].map fun f => (code f.1, f.2))

theorem posCode_copy (w : Idx) (x : Fin 4 → (plus r h).Iter w.I) :
    (sums r h).Copy posCode w x ↔ Copy r h [((.lt 0 1 : Ft 4), true), (.sum 2 3 1, true)] x := by
  have e := pat_code [((.lt 0 1 : Ft 4), true), (.sum 2 3 1, true)]
  exact iff_of_eq (congrArg (fun P => Copy r h P x) e)

theorem posCode_occurs (w : Idx) : (sums r h).Occurs posCode w := by
  refine ⟨fun a : Fin 4 => nt r h (![0, 1, 0, 1] a), (posCode_copy r h w _).mpr fun f hf => ?_⟩
  refine (holds_nt r h _ f.1).trans ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact iff_of_true (by decide : (![0, 1, 0, 1] : Fin 4 → ℕ) 0 < (![0, 1, 0, 1] : Fin 4 → ℕ) 1) rfl
  · exact iff_of_true (by decide : (![0, 1, 0, 1] : Fin 4 → ℕ) 2 + (![0, 1, 0, 1] : Fin 4 → ℕ) 3 = (![0, 1, 0, 1] : Fin 4 → ℕ) 1) rfl

theorem posCode_no_least (w : Idx) : ¬ ∃ c, (sums r h).LeastCopy posCode w c := by
  rintro ⟨x, c, l⟩
  exact positive_no_least r h ⟨x, (posCode_copy r h w x).mp c, fun y hy => l y ((posCode_copy r h w y).mpr hy)⟩

/-- **Along no index order do patterns with order and sums have least copies**, not even positive ones. -/
theorem sums_not_least (w : Idx) : ¬ (sums r h).Least w := fun H => posCode_no_least r h w (H posCode (posCode_occurs r h w))

theorem sums_not_compare (w : Idx) : ¬ (sums r h).Compare w := fun H => sums_not_least r h w H.least

theorem sums_not_agree (w w' : Idx) : ¬ (sums r h).Agree w w' := fun H =>
  have ⟨c, _, _, _, hc, _⟩ := H posCode posCode (posCode_occurs r h w) (posCode_occurs r h w') (posCode_occurs r h w)
    (posCode_occurs r h w')
  posCode_no_least r h w ⟨c, hc⟩

theorem sums_not_passes : ¬ (sums r h).Passes := fun H => sums_not_least r h ⟨ℕ⟩ (H.2.1 _)

/-- All facts about three points. -/
def allThree : List (Ft 3) :=
  (List.finRange 3).flatMap fun a => .closed a :: .one a :: (List.finRange 3).flatMap fun b => .lt a b ::
    (List.finRange 3).map fun c => .sum a b c

/-- The pattern of `three`: each fact about three points is asserted or denied. -/
def threeCode : Dat := (3, (allThree.map fun f => (f, three f)).map fun f => (code f.1, f.2))

theorem threeCode_copy (w : Idx) (x : Fin 3 → (plus r h).Iter w.I) : (sums r h).Copy threeCode w x ↔ IsThree r h x := by
  have e := pat_code (allThree.map fun f => (f, three f))
  refine (iff_of_eq (congrArg (fun P => Copy r h P x) e)).trans ?_
  constructor
  · intro H f
    refine H (f, three f) (List.mem_map.mpr ⟨f, ?_, rfl⟩)
    rcases f with ⟨a, b⟩ | ⟨a, b, c⟩ | a | a <;> simp [allThree]
  · intro H f hf
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hf
    exact H g

/-- A pattern that decides every fact about its points can occur and have no least copy. -/
theorem sums_not_least_neg (w : Idx) : (sums r h).Occurs threeCode w ∧ ¬ ∃ c, (sums r h).LeastCopy threeCode w c := by
  refine ⟨⟨_, (threeCode_copy r h w _).mpr (three_237 r h)⟩, ?_⟩
  rintro ⟨x, c, l⟩
  exact three_no_least r h ⟨x, (threeCode_copy r h w x).mp c, fun y hy => l y ((threeCode_copy r h w y).mpr hy)⟩

/-! ### Which patterns occur -/

/-- **Which patterns occur is decidable, along every index order.** -/
theorem sums_occ (w : Idx) : (sums r h).Occ w := by
  obtain ⟨I, o⟩ := w
  rcases finite_or_infinite I with f | i
  · have := Fintype.ofFinite I
    let e : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
    obtain ⟨_, k⟩ := occursFin_primrec.comp (Primrec.const (Fintype.card I)) Primrec.id
    refine computablePred_of k.to_comp fun D => decide_eq_true_iff.trans ((occursFin_iff r h _ D).trans ?_)
    constructor
    · rintro ⟨x, H⟩
      exact ⟨_, copy_same r h (same_ext r h e.strictMono x) H⟩
    · rintro ⟨x, H⟩
      exact ⟨_, copy_same r h (same_ext r h e.symm.strictMono x) H⟩
  · obtain ⟨_, k⟩ := occurs_primrec
    exact computablePred_of k.to_comp fun D => decide_eq_true_iff.trans (occurs_iff_infinite r h D)

/-- Along all infinite index orders the same patterns occur. -/
theorem sums_occurs_eq (w w' : Idx) [Infinite w.I] [Infinite w'.I] (D : Dat) :
    (sums r h).Occurs D w ↔ (sums r h).Occurs D w' :=
  (occurs_iff_infinite r h (J := w.I) D).symm.trans (occurs_iff_infinite r h (J := w'.I) D)

/-! ### The second score along ω -/

theorem isMin_iff {n : ℕ} (P : List (Ft n × Bool)) (x : Fin n → (plus r h).Iter ℕ) :
    IsMin r h (Copy r h P) x ↔ Minimal (Copy r h P) x :=
  ⟨fun m => ⟨m.1, fun _ hy l => (m.2 _ hy l).ge⟩, fun m => ⟨m.prop, fun _ hy l => le_antisymm l (m.le_of_le hy l)⟩⟩

theorem below_minimal {n : ℕ} (P : List (Ft n × Bool)) {d : Fin n → (plus r h).Iter ℕ} (hd : Copy r h P d) :
    ∃ c ≤ d, Minimal (Copy r h P) c := by
  have : WellFoundedLT ((plus r h).Iter ℕ) := (plus r h).wellFounded (plus_common r h)
  exact exists_minimal_le_of_wellFoundedLT (α := Fin n → (plus r h).Iter ℕ) (Copy r h P) d hd

/-- **The second score holds along ω.** The names of the points are the lists of `Tm ℕ`. -/
theorem sums_front : (sums r h).Front ⟨ℕ⟩ := by
  have nm {D : Dat} {v : List (Tm ℕ)} (hv : v ∈ minCopies D) :
      Level.Names (L := sums r h) (w := ⟨ℕ⟩) (fun L => some (pt r h L)) v (pts r h D.1 v) := by
    have l : v.length = D.1 := (mem_words.mp (List.mem_filter.mp hv).1).1
    refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_ofFn, pts, nmA]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  refine ⟨Tm ℕ, inferInstance, fun L => some (pt r h L), fun p => !cmp p.2 p.1, minCopies,
    Primrec.not.to_comp.comp (cmp_pr.comp Primrec.snd Primrec.fst).to_comp, minCopies_primrec.to_comp, ?_,
    fun D => ⟨fun v hv => ?_, fun d hd => ?_⟩⟩
  · rintro a b x y ha hb
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    rw [Bool.not_eq_true', ← Bool.not_eq_true, cmp_iff r h]
    exact not_lt
  · exact ⟨_, (isMin_iff r h _ _).mp ((minCopies_iff r h D _).mpr ⟨v, hv, rfl⟩), nm hv⟩
  · obtain ⟨c, l, m⟩ := below_minimal r h (pat D) hd
    obtain ⟨v, hv, rfl⟩ := (minCopies_iff r h D c).mp ((isMin_iff r h _ _).mpr m)
    exact ⟨_, l, m, v, hv, nm hv⟩

/-! ### Embeddings -/

/-- Shifts carry copies to copies: one half of `Recover`. The other half fails (`sums_not_recover` in `BenchSumRec`). -/
theorem sums_carries {w w' : Idx} {g : (plus r h).Iter w.I → (plus r h).Iter w'.I} (hg : (sums r h).Emb w w' g) :
    (sums r h).Carries w w' g := by
  obtain ⟨σ, hσ, rfl⟩ := hg
  exact fun D x H => copy_same r h (same_ext r h hσ x) H

/-- Two index orders embed in one, their sum. -/
theorem sums_common : (sums r h).Common := fun w w' =>
  ⟨⟨w.I ⊕ₗ w'.I⟩, _, _, ⟨fun i => toLex (.inl i), fun _ _ l => Sum.Lex.inl_lt_inl_iff.mpr l, rfl⟩,
    ⟨fun i => toLex (.inr i), fun _ _ l => Sum.Lex.inr_lt_inr_iff.mpr l, rfl⟩⟩

end

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.sums_not_least
#print axioms LogicUnity.CrossRepo.MainBench.sums_not_least_neg
#print axioms LogicUnity.CrossRepo.MainBench.sums_not_passes
#print axioms LogicUnity.CrossRepo.MainBench.sums_occ
#print axioms LogicUnity.CrossRepo.MainBench.sums_front
#print axioms LogicUnity.CrossRepo.MainBench.sums_common
#print axioms LogicUnity.CrossRepo.MainBench.sums_carries
