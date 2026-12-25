import LogicUnity.CrossRepo.RoadWeakBaseFinRec

/-!
# WEAK BASE: thinning a sequence with arithmetical comprehension

In a model of RCA₀ with Σ⁰₁ comprehension (`SigmaCA`, that is ACA₀):
* `rise`: an unbounded set of the model has a strictly increasing enumeration of some of its elements (RCA₀ only).
* **`thin`**: if R is transitive and every strictly increasing sequence in D has a pair i < j with R (κ i) (κ j), then an unbounded part of D has R a b for all a < b.
* `often`: a function of the model with values below B takes one value at unboundedly many places.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Kpi
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open LogicUnity.CrossRepo.WeakBase RCA0

set_option autoImplicit false

/-- D has an element above each number. -/
def Unb (D : 𝔐.N → Prop) : Prop := ∀ b, ∃ a, b < a ∧ D a
/-- The sequence κ of the model rises strictly. -/
def Rise (κ : 𝔐.N → 𝔐.N) : Prop := Fn (fun v : Fin 1 → 𝔐.N => κ (v 0)) ∧ ∀ i j, i < j → κ i < κ j

theorem fun_fn {F : Set 𝔐.N} (f : IsFun F) : Fn fun v : Fin 1 → 𝔐.N => f.val (v 0) := ⟨(IsFun.graph f (.var 1) (.var 0)).of_iff fun _ => eq_comm⟩
theorem fn_fun {g : 𝔐.N → 𝔐.N} (h : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) : ∃ F, ∃ f : IsFun F, ∀ i, f.val i = g i := by
  have m : relSet (fun x y => y = g x) ∈ 𝔐.sets := relSet_mem (by rdd [h.app1])
  exact ⟨_, ⟨m, fun x => ⟨g x, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩, fun i => (IsFun.val_eq _).mpr (mem_relSet.mpr rfl)⟩

/-- Steps that are related for a transitive relation: all pairs are related. -/
theorem all_pairs {κ : 𝔐.N → 𝔐.N} (hκ : Fn fun v : Fin 1 → 𝔐.N => κ (v 0)) {R : 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1))
    (tr : ∀ i j k, R (κ i) (κ j) → R (κ j) (κ k) → R (κ i) (κ k)) (s : ∀ i, R (κ i) (κ (i + 1))) {i j : 𝔐.N} (l : i < j) : R (κ i) (κ j) := by
  obtain ⟨d, rfl⟩ := (lt_iff _ _).mp l
  refine strong1 (R := fun d => R (κ i) (κ (i + d + 1))) (by rdd [hR.ap2, hκ.app1]) (fun d ih => ?_) d
  rcases zero_or_succ d with rfl | ⟨e, rfl⟩
  · rw [_root_.add_zero]; exact s i
  · rw [← add_assoc]; exact tr _ _ _ (ih e (lt_succ_self e)) (s _)

theorem rise_of_step {κ : 𝔐.N → 𝔐.N} (hκ : Fn fun v : Fin 1 → 𝔐.N => κ (v 0)) (s : ∀ i, κ i < κ (i + 1)) : Rise κ :=
  ⟨hκ, fun _ _ l => all_pairs hκ (R := fun x y => x < y) (.lt (.var 0) (.var 1)) (fun _ _ _ => lt_trans) s l⟩
theorem Rise.above {κ : 𝔐.N → 𝔐.N} (h : Rise κ) (i : 𝔐.N) : i ≤ κ i := by
  have hκ := h.1
  refine strong1 (R := fun i => i ≤ κ i) (by rdd [hκ.app1]) (fun i ih => ?_) i
  rcases zero_or_succ i with rfl | ⟨e, rfl⟩
  · exact zero_le
  · exact (succ_le _ _).mpr ((ih e (lt_succ_self e)).trans_lt (h.2 _ _ (lt_succ_self e)))

theorem rise {D : 𝔐.N → Prop} (hD : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D (v 0)) (u : Unb D) : ∃ κ, Rise κ ∧ ∀ i, D (κ i) := by
  obtain ⟨a, -, ha⟩ := u 0
  obtain ⟨F, f, -, h⟩ := rec_ex (R := fun _ y y' => y < y') (.lt (.var 1) (.var 2)) hD ha fun _ y _ => by
    obtain ⟨y', l, d⟩ := u y; exact ⟨y', d, l⟩
  exact ⟨f.val, rise_of_step (fun_fn f) fun i => (h i).2, fun i => (h i).1⟩

/-- **Thinning.** Two uses of arithmetical comprehension: the places without a later partner, and the range of the new sequence. -/
theorem thin (A : SigmaCA 𝔐) {D : 𝔐.N → Prop} (hD : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => D (v 0)) (u : Unb D) {R : 𝔐.N → 𝔐.N → Prop} (hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1))
    (tr : ∀ a b c, D a → D b → D c → R a b → R b c → R a c) (g : ∀ κ, Rise κ → (∀ i, D (κ i)) → ∃ i j, i < j ∧ R (κ i) (κ j)) :
    ∃ D' : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => D' (v 0)) ∧ Unb D' ∧ (∀ a, D' a → D a) ∧ ∀ a b, D' a → D' b → a < b → R a b := by
  let W (a : 𝔐.N) : Prop := D a ∧ ∀ b, D b → a < b → ¬ R a b
  have hW : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => W (v 0) :=
    (hD.ap1 (.var 0)).and (all_sig0 A (R := fun v b => D b → v 0 < b → ¬ R (v 0) b) (by rdd [hD.ap1, hR.ap2]))
  have nW : ¬ Unb W := fun uW => by
    obtain ⟨κ, r, h⟩ := rise hW uW
    obtain ⟨i, j, l, k⟩ := g κ r fun i => (h i).1
    exact (h i).2 _ (h j).1 (r.2 _ _ l) k
  obtain ⟨b, hb⟩ : ∃ b, ∀ a, b < a → ¬ W a := by simpa only [Unb, not_forall, not_exists, not_and] using nW
  obtain ⟨a, la, ha⟩ := u b
  obtain ⟨F, f, -, h⟩ := rec_ex (R := fun _ y y' => y < y' ∧ R y y') (P := fun y => D y ∧ b < y) (by rdd [hR.ap2]) (by rdd [hD.ap1]) ⟨ha, la⟩ fun _ y hy => by
    by_contra c
    refine hb y hy.2 ⟨hy.1, fun b' d l r => c ⟨b', ⟨d, hy.2.trans l⟩, l, r⟩⟩
  have r := rise_of_step (fun_fn f) fun i => (h i).2.1
  have p {i j : 𝔐.N} (l : i < j) : R (f.val i) (f.val j) := all_pairs (fun_fn f) hR (fun i j k => tr _ _ _ (h i).1.1 (h j).1.1 (h k).1.1) (fun i => (h i).2.2) l
  refine ⟨fun x => ∃ i, f.val i = x, ex_sig0 A (R := fun v i => f.val i = v 0) (by rdd [(fun_fn f).app1]), fun b => ⟨_, (r.above (b + 1)).trans_lt' (lt_succ_self b), _, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (h i).1.1
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ l
    rcases lt_trichotomy i j with k | rfl | k
    exacts [p k, absurd l (lt_irrefl _), absurd (r.2 _ _ k) l.asymm]

/-- **A function with values below B takes one of them unboundedly often.** -/
theorem often (A : SigmaCA 𝔐) {c : 𝔐.N → 𝔐.N} (hc : Fn fun v : Fin 1 → 𝔐.N => c (v 0)) {B : 𝔐.N} (l : ∀ i, c i < B) : ∃ x, x < B ∧ Unb fun i => c i = x := by
  by_contra H
  have H' (x : 𝔐.N) (lx : x < B) : ∃ b, ∀ i, b < i → c i ≠ x := by
    by_contra k; exact H ⟨x, lx, fun b => by by_contra m; exact k ⟨b, fun i h e => m ⟨i, h, e⟩⟩⟩
  obtain ⟨b, hb⟩ := bounding (R := fun x b => ∀ i, b < i → c i ≠ x) (Sig0.sig1 (all_sig0 A (R := fun v i => v 0 < i → c i ≠ v 1) (by rdd [hc.app1]))) B H'
  obtain ⟨y, ly, hy⟩ := hb _ (l b)
  exact hy b ly rfl

end LogicUnity.CrossRepo.WeakBase.Kpi
