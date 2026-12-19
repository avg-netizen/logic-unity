import LogicUnity.CrossRepo.RealizeSlotApplication

/-!
# Finite arity and the action on the limit

Stage n is the initial segment below seed n. Its elements have representatives
on n slots. The transition maps are inclusions. The stages can be infinite.
-/
namespace LogicUnity.CrossRepo.RealizeSlotLimit

open RealizeSlotApplication SubtleOmega TriplesMeasureSeeds CompletionLos ImageMover
open AlgebraGappedShift SubtleReflection

universe u
variable {Ω : Type u} [LinearOrder Ω] (M : NormalMeasure Ω)
variable {f g r : Slot} {a c n : ℕ}

abbrev Stage (n : ℕ) := Set.Iio (seed (M := M) n)

def includeStage {m n : ℕ} (h : m ≤ n) (x : Stage M m) : Stage M n :=
  ⟨x.1,lt_of_lt_of_le x.2 ((seed_strictMono M).monotone h)⟩

theorem exhaustive (x : IterUlt M) : ∃ n, x < seed (M := M) n := by
  refine Quotient.inductionOn x (fun a => ?_)
  exact ⟨a.arity, arity_le_lt_seed M a.fn⟩

/-- Universal property for compatible functions on the arity filtration. -/
theorem direct_limit {Y : Type*} (F : ∀ n, Stage M n → Y)
    (compat : ∀ m n (h : m ≤ n) x, F n (includeStage M h x) = F m x) :
    ∃! G : IterUlt M → Y, ∀ n (x : Stage M n), G x.val = F n x := by
  choose k hk using exhaustive M
  let G (x : IterUlt M) := F (k x) ⟨x,hk x⟩
  have E : ∀ n (x : Stage M n), G x.val = F n x := by
    intro n x
    rcases le_total (k x.val) n with l|l
    · exact (compat _ _ l ⟨x.val,hk x.val⟩).symm
    · exact compat _ _ l x
  refine ⟨G,E,?_⟩
  intro H Hs
  funext x
  exact Hs (k x) ⟨x,hk x⟩

/-- On the n-slot stage, the first n slot images determine the map.
In particular the padding arity, f n in PreUlt.shift, is immaterial. -/
theorem same_stage (hf : StrictMono f) (hg : StrictMono g) (e : ∀ i < n, f i = g i)
    (x : IterUlt M) (hx : x < seed (M := M) n) :
    shift M f hf x = shift M g hg x := by
  obtain ⟨t,rfl⟩ := exists_arity_le_of_lt_seed M hx
  apply Quotient.sound
  let p : PreUlt Ω := ⟨n,t⟩
  change PreUlt.equiv M (p.shift f hf) (p.shift g hg)
  let N := max (f n) (g n)
  rw [PreUlt.equiv_iff_at M _ _ (show f n ≤ N from le_max_left _ _)
    (show g n ≤ N from le_max_right _ _)]
  refine prodMem_mono M ?_ (prodMem_univ M N)
  intro xs _
  change t (fun i : Fin n => xs ⟨f i, (hf i.2).trans_le (le_max_left _ _)⟩) =
    t (fun i : Fin n => xs ⟨g i, (hg i.2).trans_le (le_max_right _ _)⟩)
  congr 1
  funext i
  exact congrArg xs (Fin.ext (e _ i.2))

theorem stage_iff (hf : StrictMono f) (hg : StrictMono g) :
    (∀ x : Stage M n, shift M f hf x = shift M g hg x) ↔ ∀ i < n, f i = g i := by
  refine ⟨?_,fun e x => same_stage M hf hg e _ x.2⟩
  intro H i hi
  have eq := H ⟨seed i,seed_strictMono M hi⟩
  simpa only [shift_seed,(seed_strictMono M).injective.eq_iff] using eq

theorem app_stage {v w : Slot} (hf : StrictMono f) (hv : StrictMono v)
    (hg : Critical g c) (hw : Critical w c)
    (e : f c = v c) (d : f (g c) = v (w c)) (same : ∀ i < n, g i = w i)
    (x : Stage M n) :
    shift M (app f g c) (app_critical hf hg).1 x =
      shift M (app v w c) (app_critical hv hw).1 x :=
  same_stage M _ _ (app_prefix e d same) _ x.2

/-- The partial equation holds on the whole ultrapower exactly when it
holds on slot numbers. Failure is already visible on a seed. -/
theorem intertwines_iff (hf : StrictMono f) (hg : Critical g c) :
    Intertwines f g c ↔ ∀ x : IterUlt M,
      shift M (app f g c) (app_critical hf hg).1 (shift M f hf x) =
      shift M f hf (shift M g hg.1 x) := by
  constructor
  · intro h x
    rw [← shift_comp,← shift_comp]
    have eq : app f g c ∘ f = f ∘ g := funext h
    congr 1
  · intro h n
    have eq := h (seed n)
    simp only [shift_seed] at eq
    exact (seed_strictMono M).injective eq

/-- Every finite approximation can use its own increasing continuation. -/
theorem unique_from_prefixes (hf : StrictMono f) (F : ℕ → Slot)
    (inc : ∀ n, StrictMono (F n)) (agree : ∀ n i, i < n → F n i = f i) :
    ∃! H : IterUlt M → IterUlt M,
      ∀ n (x : Stage M n), H x.val = shift M (F n) (inc n) x.val := by
  have E : ∀ n (x : Stage M n), shift M f hf x.val = shift M (F n) (inc n) x.val :=
    fun n x => (same_stage M _ _ (agree n) _ x.2).symm
  refine ⟨shift M f hf,E,?_⟩
  intro G e
  funext x
  obtain ⟨n,l⟩ := exhaustive M x
  exact (e n ⟨x,l⟩).trans (E n ⟨x,l⟩).symm

variable [WellFoundedLT Ω]

theorem app_mover (hf : StrictMono f) (hg : Critical g c) :
    MoverI (shift M (app f g c) (app_critical hf hg).1) (seed (M := M) (f c)) :=
  shift_moverI M _ _ (app_critical hf hg).2.1 (app_critical hf hg).2.2

/-- Transport a genuine image answer across the intertwining square. -/
theorem image_square (hf : StrictMono f) (hg : Critical g c) (eq : Intertwines f g c)
    (z : IterUlt M) (xs us : List (IterUlt M)) (l : ℕ) :
    let A := shift M f hf
    let B := shift M g hg.1
    let D := shift M (app f g c) (app_critical hf hg).1
    (Answer (BelowR SubtleOmega.Fact (A z)) (xs.map A) l (us.map A) ((us.map A).map D) ∧
      SubtleOmega.Fact (fList (xs.map A) (us.map A) ((us.map A).map D) l) (l + us.length)) ↔
    (Answer (BelowR SubtleOmega.Fact z) xs l us (us.map B) ∧
      SubtleOmega.Fact (fList xs us (us.map B) l) (l + us.length)) := by
  intro A B D
  have comm : D ∘ A = A ∘ B := funext ((intertwines_iff M hf hg).mp eq)
  have e : (us.map A).map D = (us.map B).map A := by rw [List.map_map,comm,List.map_map]
  rw [e]
  exact shift_answer hf z xs us (us.map B) l

end LogicUnity.CrossRepo.RealizeSlotLimit

#print axioms LogicUnity.CrossRepo.RealizeSlotLimit.direct_limit
#print axioms LogicUnity.CrossRepo.RealizeSlotLimit.stage_iff
#print axioms LogicUnity.CrossRepo.RealizeSlotLimit.app_stage
#print axioms LogicUnity.CrossRepo.RealizeSlotLimit.unique_from_prefixes
#print axioms LogicUnity.CrossRepo.RealizeSlotLimit.intertwines_iff
#print axioms LogicUnity.CrossRepo.RealizeSlotLimit.app_mover
#print axioms LogicUnity.CrossRepo.RealizeSlotLimit.image_square
