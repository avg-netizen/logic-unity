import LogicUnity.CrossRepo.RoadCrossRootMainBenchOcc
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOccTab

/-!
# The list of the minimal charts is computable under total F

`front H P` (`RealizeTapeFront`) contains exactly the minimal charts of P. Its bound comes from searches that end because of
total F; the proof H enters nowhere else.

* `front_computable`: `front H` is `Computable`.
* `charts_front_level`: so the level `charts K E` has the second score (`Front`) for every decidable K, under total F.
* `valid_front`: in particular all valid tapes; there the first score fails (`valid_not_least`).
* `mixed_front`: in particular the Mixed tapes with base ε. Whether they have the first score is the open `MixedLeast`.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeTapePointwise RoadmapFront
open AppDyadicCritical (Leveled)
open RoadCrossRoot.Comp
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse (InLanguage)
open BOPath.Above.Product (epsStep)

set_option autoImplicit false

/-! ### Finite searches -/

/-- The increasing sublists of length n. -/
def subs : List ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | [], _+1 => []
  | a :: l, n+1 => subs l (n+1) ++ (subs l n).map (a :: ·)

theorem subs_eq : ∀ (l : List ℕ) (n : ℕ), l.sublistsLen n = subs l n
  | l, 0 => by rw [List.sublistsLen_zero]; cases l <;> rfl
  | [], n+1 => by rw [List.sublistsLen_succ_nil]; rfl
  | a :: l, n+1 => by rw [List.sublistsLen_succ_cons, subs_eq l (n+1), subs_eq l n]; rfl

@[rcomp] theorem c_subs : Computable fun p : List ℕ × ℕ => subs p.1 p.2 := by comp_rec fun p => p.1.length

/-- `pool` in this form. -/
def poolC (P : Pat) (n : ℕ) : List (List ℕ) := (subs (List.range (n+1)) (P.length+2)).filter fun xs => chk P xs

theorem pool_eq (P : Pat) (n : ℕ) : pool P n = poolC P n := by
  rw [pool, poolC, subs_eq]
  exact List.filter_congr fun xs _ => chk_eq P xs

@[rcomp] theorem c_poolC : Computable fun p : Pat × ℕ => poolC p.1 p.2 := by comp

/-- Some chart with entries at most n begins with xs. -/
def ext (P : Pat) (xs : List ℕ) (n : ℕ) : Bool := (poolC P n).any fun ys => decide (ys.take xs.length = xs)

theorem ext_iff (P : Pat) (xs : List ℕ) (n : ℕ) : ext P xs n = true ↔ possible P xs n := by
  simp only [ext, possible, pool_eq, List.any_eq_true, decide_eq_true_eq]
  exact exists_congr fun ys => and_congr_right fun _ => by rw [List.prefix_iff_eq_take, eq_comm]

@[rcomp] theorem c_ext : Computable fun p : Pat × List ℕ × ℕ => ext p.1 p.2.1 p.2.2 := by comp

/-! ### The bound: searches that end under total F -/

section
variable (H : Leveled)

/-- The answer of the search for a bound n. -/
def extO (P : Pat) (xs : List ℕ) (n : ℕ) : Option ℕ := if ext P xs n = true then some n else none

@[rcomp] theorem c_extO : Computable fun p : Pat × List ℕ × ℕ => extO p.1 p.2.1 p.2.2 := by comp

theorem extO_some {P : Pat} {xs : List ℕ} {n : ℕ} (e : ext P xs n = true) : extO P xs n = some n := if_pos e
theorem extO_none {P : Pat} {xs : List ℕ} {n : ℕ} (e : ¬ ext P xs n = true) : extO P xs n = none := if_neg e

/-- `cost` where the partial chart is good. -/
def costO (p : Pat × List ℕ) : Option ℕ := if localCheck p.1 p.2 = true then some (cost H p.1 p.2) else none

theorem cost_find {P : Pat} {xs : List ℕ} (e : localCheck P xs = true) :
    ext P xs (cost H P xs) = true ∧ ∀ m < cost H P xs, ¬ ext P xs m = true := by
  have c : cost H P xs = Nat.find (found H P ((localCheck_iff ..).mp e)) := dif_pos e
  rw [c]
  exact ⟨(ext_iff ..).mpr (Nat.find_spec (found H P ((localCheck_iff ..).mp e))), fun m hm h =>
    Nat.find_min (found H P ((localCheck_iff ..).mp e)) hm ((ext_iff ..).mp h)⟩

theorem costO_yes (p : Pat × List ℕ) (e : localCheck p.1 p.2 = true) :
    ∃ n, extO p.1 p.2 n = costO H p ∧ (costO H p).isSome = true ∧ ∀ m < n, (extO p.1 p.2 m).isSome = false := by
  obtain ⟨h1, h2⟩ := cost_find H (P := p.1) (xs := p.2) e
  have g : costO H p = some (cost H p.1 p.2) := if_pos e
  refine ⟨cost H p.1 p.2, ?_, ?_, fun m hm => ?_⟩
  · rw [g, extO_some h1]
  · rw [g]; rfl
  · rw [extO_none (h2 m hm)]; rfl

theorem costO_no (p : Pat × List ℕ) (e : localCheck p.1 p.2 = false) : costO H p = none :=
  if_neg (by rw [e]; exact Bool.false_ne_true)

theorem costO_eq (p : Pat × List ℕ) : (costO H p).getD 0 = cost H p.1 p.2 := by
  by_cases e : localCheck p.1 p.2 = true
  · rw [costO, if_pos e]; rfl
  · rw [costO, if_neg e, cost, dif_neg e]; rfl

theorem extO_flat : Computable fun x : (Pat × List ℕ) × ℕ => extO x.1.1 x.1.2 x.2 := by comp

section
attribute [local irreducible] extO costO localCheck cost

theorem costO_computable : Computable (costO H) :=
  search_comp (p := fun p n => extO p.1 p.2 n) (b := fun p => localCheck p.1 p.2) (g := costO H) extO_flat local_computable
    (costO_yes H) (costO_no H)

@[rcomp] theorem cost_computable : Computable fun p : Pat × List ℕ => cost H p.1 p.2 :=
  (Primrec.option_getD.to_comp.comp (costO_computable H) (Computable.const 0)).of_eq (costO_eq H)

end

/-- The largest cost of a partial chart of length i with entries at most b. -/
def most (P : Pat) (i b : ℕ) : ℕ := ((subs (List.range (b+1)) i).map fun xs => cost H P xs).foldr max 0

theorem most_computable : Computable fun p : Pat × ℕ × ℕ => most H p.1 p.2.1 p.2.2 := by comp

theorem budget_succ (P : Pat) (i : ℕ) : budget H P (i+1) = most H P i (budget H P i) := by
  rw [budget, most, subs_eq]

@[rcomp] theorem budget_computable : Computable fun p : Pat × ℕ => budget H p.1 p.2 := by
  have s : Computable₂ fun (p : Pat × ℕ) (x : ℕ × ℕ) => most H p.1 x.1 x.2 :=
    ((most_computable H).comp (Computable.pair (Computable.fst.comp .fst) .snd)).to₂
  have k := Computable.nat_rec (f := fun p : Pat × ℕ => p.2) (g := fun _ => 0) .snd (.const 0) s
  refine k.of_eq fun p => ?_
  obtain ⟨P, i⟩ := p
  induction i with
  | zero => rfl
  | succ i ih => exact (congrArg (most H P i) ih).trans (budget_succ H P i).symm

/-- **The list of the minimal charts is a computable function of the tape**, under total F. -/
theorem front_computable : Computable (front H) := by
  have b : Computable fun P : Pat => poolC P (budget H P (P.length+2)) := by comp
  have f : Computable fun L : List (List ℕ) => L.filter fun x => decide (∀ y ∈ L, (∀ j ∈ List.range y.length, at0 y j ≤ at0 x j) → y = x) := by comp
  refine (f.comp b).of_eq fun P => ?_
  have e : read = at0 := by funext xs i; exact at0_eq xs i
  rw [front, pool_eq]
  refine List.filter_congr fun x _ => ?_
  simp only [below, e]

/-! ### The second score -/

include H

/-- **Total F: the charts of the valid tapes with a decidable K have the second score.** -/
theorem charts_front_level (K : Pat → Prop) (E : (ℕ → ℕ) → Prop) (hK : ComputablePred K) : (charts K E).Front () := by
  obtain ⟨d, k⟩ := hK
  have F : Computable fun P : Pat => cond (decide (K P)) (front H P) [] := Computable.cond k (front_computable H) (.const [])
  have lt : Computable fun n : ℕ × ℕ => decide (n.1 ≤ n.2) := by comp
  refine ⟨ℕ, inferInstance, fun n : ℕ => some n, fun n => decide (n.1 ≤ n.2), fun P => cond (decide (K P)) (front H P) [], lt, F, ?_, fun P => ?_⟩
  · rintro a b x y ⟨⟩ ⟨⟩
    exact decide_eq_true_iff
  · by_cases h : K P
    · have q := charts_front K E H h
      have n (c : Fin (P.length+2) → ℕ) : Level.Names (L := charts K E) (w := ()) (fun n : ℕ => some n) (List.ofFn c) c := rfl
      simp only [h, decide_true, cond_true]
      refine ⟨fun v hv => ?_, fun d hd => ?_⟩
      · obtain ⟨c, rfl⟩ := exists_tuple ((exact_front H).mp hv).1
        exact ⟨c, (q.1 c).mpr hv, n c⟩
      · obtain ⟨c, l, m⟩ := q.2 d hd
        exact ⟨c, l, m, _, (q.1 c).mp m, n c⟩
    · simp only [h, decide_false, cond_false]
      exact ⟨fun v hv => absurd hv List.not_mem_nil, fun d hd => absurd hd.1 h⟩

/-- **All valid tapes, under total F**: occurrence is decidable, there are tapes without a least chart, and the list of the
minimal charts is computable. -/
theorem valid_front (E : (ℕ → ℕ) → Prop) :
    (charts Valid E).Occ () ∧ ¬ (charts Valid E).Least () ∧ (charts Valid E).Front () :=
  ⟨charts_occ _ E H valid_computable, valid_not_least E H, charts_front_level H _ E valid_computable⟩

/-- **The Mixed tapes with base ε, under total F**: the list of the minimal charts is computable. -/
theorem mixed_front (E : (ℕ → ℕ) → Prop) : (charts (InLanguage epsStep) E).Front () := charts_front_level H _ E mixedOcc

end

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.front_computable
#print axioms LogicUnity.CrossRepo.MainBench.charts_front_level
#print axioms LogicUnity.CrossRepo.MainBench.valid_front
#print axioms LogicUnity.CrossRepo.MainBench.mixed_front
