import LogicUnity.CrossRepo.RoadWeakBaseInduct

/-!
# WEAK BASE: the frame of the finite proof in every model of RCA₀

The chain "tree principle ⇒ covering principle ⇒ the order of the codes has no descending sequence" uses three facts about the concrete objects: a map from codes to trees, transitivity of the order (L1), and
"covering excludes descent" (L2). Everything else is proved here **in every model of RCA₀**, nonstandard ones included, for abstract sets:

* `descends`: along a descending sequence of the model each later term is below each earlier one. Induction on the distance, for a formula with one unbounded quantifier.
* `break_of_good`: if the i-th and the j-th term are a good pair, i < j, then the sequence fails to descend at some n in [i, j). Nothing is assumed about the relation `cov`.
* `no_descent`: the arrow for sequences. Δ⁰₁ comprehension forms the sequence of trees (`IsFun.comp`), Σ⁰₁ induction is used in `descends`.

Not here: the concrete codes, their trees, L1 and L2 inside a model. Those are the hypotheses `H`, `tr`, `clash` of `no_descent`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

/-- The order whose graph is the set `L`. -/
def Less (L : Set 𝔐.N) (x y : 𝔐.N) : Prop := pair x y ∈ L

/-- **A descending sequence descends over each distance.** `i + d < j` is the part of the sequence that is known to descend. -/
theorem descends {D L F : Set 𝔐.N} (l : L ∈ 𝔐.sets) (tr : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → Less L x y → Less L y z → Less L x z) (f : IsFun F) (dom : ∀ n, f.val n ∈ D) {i j : 𝔐.N}
    (desc : ∀ n, i ≤ n → n < j → Less L (f.val (n + 1)) (f.val n)) (d : 𝔐.N) : i + d < j → Less L (f.val (i + d + 1)) (f.val i) := by
  have mf := f.mem
  have key : ∃ y, i + d < j → pair (i + d + 1) y ∈ F ∧ pair y (f.val i) ∈ L := by
    refine induction (fun d => ∃ y, i + d < j → pair (i + d + 1) y ∈ F ∧ pair y (f.val i) ∈ L)
      (Sig1.mk (R := fun v y => i + v 0 < j → pair (i + v 0 + 1) y ∈ F ∧ pair y (f.val i) ∈ L) ?_) ?_ ?_ d
    · exact .imp (by bounded) (.and (.mem mf (.pair (by bounded) (.var _))) (.mem l (.pair (.var _) (.const _))))
    · refine ⟨f.val (i + 0 + 1), fun h => ⟨f.pair_val _, ?_⟩⟩
      rw [RCA0.add_zero] at h ⊢; exact desc i le_rfl h
    · rintro d ⟨y, hy⟩
      refine ⟨f.val (i + (d + 1) + 1), fun h => ⟨f.pair_val _, ?_⟩⟩
      have h' : i + d + 1 < j := by rwa [add_assoc]
      obtain ⟨p, q⟩ := hy (lt_trans ((lt_succ_le _ _).mpr le_rfl) h')
      rw [← f.val_eq.mpr p] at q
      rw [← add_assoc]
      exact tr _ _ _ (dom _) (dom _) (dom _) (desc _ (by rw [add_assoc]; exact le_self_add) h') q
  obtain ⟨y, hy⟩ := key
  intro h
  obtain ⟨p, q⟩ := hy h
  rwa [← f.val_eq.mpr p] at q

/-- **A good pair stops the descent**: the finite content of the reduction, for one sequence of the model. -/
theorem break_of_good {D L F : Set 𝔐.N} (l : L ∈ 𝔐.sets) (tr : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → Less L x y → Less L y z → Less L x z) {cov : 𝔐.N → 𝔐.N → Prop}
    (clash : ∀ x y, x ∈ D → y ∈ D → cov x y → ¬ Less L y x) (f : IsFun F) (dom : ∀ n, f.val n ∈ D) {i j : 𝔐.N} (h : i < j) (g : cov (f.val i) (f.val j)) :
    ∃ n, i ≤ n ∧ n < j ∧ ¬ Less L (f.val (n + 1)) (f.val n) := by
  by_contra c
  obtain ⟨d, rfl⟩ := (lt_iff i j).mp h
  exact clash _ _ (dom _) (dom _) g (descends l tr f dom (fun n p q => by_contra fun k => c ⟨n, p, q, k⟩) d ((lt_succ_le _ _).mpr le_rfl))

/-- "Every sequence of the model with values in `T` has a good pair for `E`": the sequence form of "E is a well-quasi-order on T". -/
def GoodPairs (T : Set 𝔐.N) (E : 𝔐.N → 𝔐.N → Prop) : Prop := ∀ G : Set 𝔐.N, ∀ g : IsFun G, (∀ n, g.val n ∈ T) → ∃ i j, i < j ∧ E (g.val i) (g.val j)

/-- "No sequence of the model with values in `D` descends in the order `L`." -/
def NoDescent (D L : Set 𝔐.N) : Prop := ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, f.val n ∈ D) ∧ ∀ n, Less L (f.val (n + 1)) (f.val n)

/-- Good pairs go back along a function of the model. -/
theorem GoodPairs.pullback {T D H : Set 𝔐.N} {E : 𝔐.N → 𝔐.N → Prop} (w : GoodPairs T E) (h : IsFun H) (into : ∀ x, x ∈ D → h.val x ∈ T) : GoodPairs D fun x y => E (h.val x) (h.val y) := by
  intro F f dom
  obtain ⟨g, e⟩ := f.comp h
  obtain ⟨i, j, l, k⟩ := w _ g fun n => e n ▸ into _ (dom n)
  exact ⟨i, j, l, by rwa [e, e] at k⟩

/-- **The frame of the chain, in every model of RCA₀.** `T`, `E`: trees and their embedding; `D`, `L`: codes and their order; `H`: the map from codes to trees. If the order is transitive (L1) and an embedding
of the trees excludes descent (L2), then good pairs for trees give: no sequence of codes descends. -/
theorem no_descent {T D L H : Set 𝔐.N} {E : 𝔐.N → 𝔐.N → Prop} (l : L ∈ 𝔐.sets) (h : IsFun H) (into : ∀ x, x ∈ D → h.val x ∈ T)
    (tr : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → Less L x y → Less L y z → Less L x z) (clash : ∀ x y, x ∈ D → y ∈ D → E (h.val x) (h.val y) → ¬ Less L y x) (w : GoodPairs T E) : NoDescent D L := by
  rintro ⟨F, f, dom, desc⟩
  obtain ⟨i, j, k, g⟩ := w.pullback h into F f dom
  obtain ⟨n, -, -, c⟩ := break_of_good (cov := fun x y => E (h.val x) (h.val y)) l tr clash f dom k g
  exact c (desc n)

/-- Check of the definition: in the model ℕ with all sets, `NoDescent` is the usual statement about sequences of numbers. -/
theorem noDescent_standard (D L : Set ℕ) : NoDescent (𝔐 := standard) D L ↔ ¬ ∃ a : ℕ → ℕ, (∀ n, a n ∈ D) ∧ ∀ n, (a (n + 1) + a n) * (a (n + 1) + a n) + a (n + 1) ∈ L := by
  refine not_congr ⟨fun ⟨F, f, d, k⟩ => ⟨f.val, d, k⟩, fun ⟨a, d, k⟩ => ?_⟩
  have f : IsFun (𝔐 := standard) {p | ∃ x : standard.N, p = pair x (a x)} :=
    ⟨Set.mem_univ _, fun x => ⟨a x, x, rfl⟩, by rintro x y z ⟨x', p⟩ ⟨x'', q⟩; obtain ⟨rfl, rfl⟩ := pair_inj p; obtain ⟨rfl, rfl⟩ := pair_inj q; rfl⟩
  have e (n : ℕ) : f.val n = a n := f.val_eq.mpr ⟨n, rfl⟩
  exact ⟨_, f, fun n => (e n).symm ▸ d n, fun (n : ℕ) => by
    have h (x y : ℕ) (p : x = a (n + 1)) (q : y = a n) : (x + y) * (x + y) + x ∈ L := p ▸ q ▸ k n
    exact h _ _ (e (n + 1 : ℕ)) (e n)⟩

end LogicUnity.CrossRepo.WeakBase
