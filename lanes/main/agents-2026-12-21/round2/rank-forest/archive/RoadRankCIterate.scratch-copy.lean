import LogicUnity.CrossRepo.RoadRankCSix

/-!
# The forest law as one hierarchy indexed by ordinals

* `iter α`: the `α`-th iterate of the diagonal on `largeOn`, for every ordinal `α`, with no
  fundamental sequences: `iter 0 = largeOn`, and for `α > 0` the function `iter α G`
  enumerates the ordinals fixed by every `(iter β)^[n] G`, `β < α`.
* `fn_iter`: **over a supported base the function of a forest `x` is `iter x.o`.**
* `forest_onto`: the forest values are exactly the ordinals below `ε₀`.
* `top_iter`: the limit of the law is `iter ε₀`.
* `lower`: the first value of `iter ε₀ ε` above `C` is at most `narrowSup 6`.
-/

namespace LogicUnity.CrossRepo.RoadRankC
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open BOPath.Projection (stableSup)
open Order (IsNormal)
open RoadRankA RoadRankB
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {G : O → O} {z : O} {n k m : ℕ} {x y : F} {α β : O}

/-! ### The hierarchy -/

/-- The `α`-th iterate of the diagonal. -/
noncomputable def iter (α : O) : (O → O) → O → O :=
  if α = 0 then largeOn
  else fun G => derivFamily fun p : Set.Iio α × ℕ => (iter p.1.1)^[p.2] G
termination_by α
decreasing_by exact p.1.2

theorem iter_zero : iter 0 = largeOn := by rw [iter, if_pos rfl]

theorem iter_pos (h : α ≠ 0) (G : O → O) :
    iter α G = derivFamily fun p : Set.Iio α × ℕ => (iter p.1.1)^[p.2] G := by
  rw [iter, if_neg h]

/-! ### Forests exhaust the ordinals below their value -/

theorem below_forest_aux : ∀ α : O, ∀ x : F, x.o = α → ∀ β < α, ∃ w : F, w.o = β := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro x e β l
    match x, e with
    | .nil, e =>
      rw [← e] at l
      exact absurd l (not_lt_of_ge zero_le)
    | .snoc i .nil, e =>
      rw [← e, o_succ] at l
      rcases (Order.lt_add_one_iff.mp l).lt_or_eq with l' | l'
      · exact ih i.o (by rw [← e, o_succ]; exact lt_add_one _) i rfl β l'
      · exact ⟨i, l'.symm⟩
    | .snoc i (.snoc c d), e =>
      obtain ⟨f1, _, f3⟩ := cut_facts (.snoc c d) (by simp) i
      rw [← e, ← f3] at l
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp l
      exact ih _ (by rw [← e]; exact f1 n) _ rfl β hn

theorem below_forest (x : F) (l : β < x.o) : ∃ w : F, w.o = β :=
  below_forest_aux x.o x rfl β l

theorem path_iterate (k : ℕ) : (path k).o = (fun a : O => ω ^ a)^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path_o, Function.iterate_succ_apply', ih]

/-- **The forest values are exactly the ordinals below `ε₀`.** -/
theorem forest_onto : β < ε₀ ↔ ∃ w : F, w.o = β := by
  constructor
  · intro l
    obtain ⟨k, hk⟩ := lt_epsilon_zero.mp l
    rw [← path_iterate] at hk
    exact below_forest _ hk
  · rintro ⟨w, rfl⟩
    obtain ⟨k, hk⟩ := below_path w
    rw [path_iterate] at hk
    exact lt_epsilon_zero.mpr ⟨k, hk⟩

/-! ### The function of a forest is the iterate at its value -/

theorem iterate_normal (w : F) (g : Jumps T G) (n : ℕ) : IsNormal ((fn w)^[n] G) :=
  ((forest_sound w).support g n).normal

/-- The values of a nonempty forest are the ordinals fixed by all iterates of all smaller
forests. -/
theorem fixed_iff (x : F) (hx : x ≠ .nil) (g : Jumps T G) {a : O} :
    a ∈ Set.range (fn x G) ↔ ∀ w : F, w.o < x.o → ∀ n : ℕ, (fn w)^[n] G a = a := by
  constructor
  · intro h w l n
    have s := fn_anti (x := .snoc w .nil) (by rw [o_succ]; exact Order.add_one_le_of_lt l) g h
    rw [fn_succ] at s
    exact (mem_range_derivFamily (f := fun n : ℕ => (fn w)^[n] G)
      (fun n => iterate_normal w g n)).mp s n
  · intro h
    match x, hx with
    | .nil, hx => exact absurd rfl hx
    | .snoc i .nil, _ =>
      rw [fn_succ]
      exact (mem_range_derivFamily (f := fun n : ℕ => (fn i)^[n] G)
        (fun n => iterate_normal i g n)).mpr fun n => h i (by rw [o_succ]; exact lt_add_one _) n
    | .snoc i (.snoc c d), _ =>
      rw [fn_lim]
      exact (mem_range_derivFamily (f := fun n : ℕ => fn (cut n (.snoc i (.snoc c d))) G)
        (fun n => fn_normal _ g)).mpr fun n => h _ ((cut_facts _ (by simp) i).1 n) 1

theorem fn_iter_aux : ∀ α : O, ∀ x : F, x.o = α → ∀ {T : ℕ → Pat} {G : O → O}, Jumps T G →
    fn x G = iter α G := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro x e T G g
    by_cases h0 : α = 0
    · subst h0
      rw [o_eq_zero x e, fn_nil, iter_zero]
    · have key : ∀ (w : F), w.o < α → ∀ n : ℕ, (iter w.o)^[n] G = (fn w)^[n] G := by
        intro w l n
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihn]
          exact (ih w.o l w rfl ((forest_sound w).support g n)).symm
      have pick : ∀ p : Set.Iio α × ℕ, ∃ w : F, w.o < α ∧
          (iter p.1.1)^[p.2] G = (fn w)^[p.2] G := by
        intro p
        obtain ⟨w, hw⟩ := below_forest x (β := p.1.1) (by rw [e]; exact p.1.2)
        have l : w.o < α := by rw [hw]; exact p.1.2
        have k := key w l p.2
        rw [hw] at k
        exact ⟨w, l, k⟩
      have nor : ∀ p : Set.Iio α × ℕ, IsNormal ((iter p.1.1)^[p.2] G) := by
        intro p
        obtain ⟨w, _, k⟩ := pick p
        rw [k]
        exact iterate_normal w g p.2
      have xn : x ≠ .nil := by
        rintro rfl
        exact h0 e.symm
      refine (StrictMono.range_inj (fn_normal x g).strictMono ?_).mp ?_
      · rw [iter_pos h0]
        exact (isNormal_derivFamily _).strictMono
      · ext a
        rw [fixed_iff x xn g, iter_pos h0]
        refine Iff.trans ?_ (mem_range_derivFamily nor).symm
        constructor
        · intro h p
          obtain ⟨w, l, k⟩ := pick p
          rw [k]
          exact h w (by rw [e]; exact l) p.2
        · intro h w l n
          rw [← key w (by rw [← e]; exact l) n]
          exact h (⟨⟨w.o, by rw [← e]; exact l⟩, n⟩)

/-- **The function of a forest is the iterate of the diagonal at its value.** -/
theorem fn_iter (x : F) (g : Jumps T G) : fn x G = iter x.o G := fn_iter_aux x.o x rfl g

theorem iter_iterate (w : F) (g : Jumps T G) (n : ℕ) : (iter w.o)^[n] G = (fn w)^[n] G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (fn_iter w ((forest_sound w).support g n)).symm

theorem eps_ne : (ε₀ : O) ≠ 0 := (lt_of_le_of_lt zero_le (omega0_lt_epsilon 0)).ne'

/-- **The limit of the law is the `ε₀`-th iterate.** -/
theorem top_iter (g : Jumps T G) : top G = iter ε₀ G := by
  have pick : ∀ p : Set.Iio (ε₀ : O) × ℕ, ∃ w : F,
      (iter p.1.1)^[p.2] G = (fn w)^[p.2] G := by
    intro p
    obtain ⟨w, hw⟩ := forest_onto.mp p.1.2
    have k := iter_iterate w g p.2
    rw [hw] at k
    exact ⟨w, k⟩
  have nor : ∀ p : Set.Iio (ε₀ : O) × ℕ, IsNormal ((iter p.1.1)^[p.2] G) := by
    intro p
    obtain ⟨w, k⟩ := pick p
    rw [k]
    exact iterate_normal w g p.2
  have nt : IsNormal (top G) := isNormal_derivFamily _
  refine (StrictMono.range_inj nt.strictMono ?_).mp ?_
  · rw [iter_pos eps_ne]
    exact (isNormal_derivFamily _).strictMono
  · ext a
    rw [iter_pos eps_ne]
    refine (top_mem g).trans (Iff.trans ?_ (mem_range_derivFamily nor).symm)
    constructor
    · intro h p
      obtain ⟨w, k⟩ := pick p
      rw [k]
      exact (fixed_iff (.snoc w .nil) (by simp) g).mp ⟨a, h _⟩ w
        (by rw [o_succ]; exact lt_add_one _) p.2
    · intro h x
      have := h (⟨⟨x.o, forest_onto.mpr ⟨x, rfl⟩⟩, 1⟩)
      rw [fn_iter x g]
      exact this

/-- **Row length 6.**  At the epsilon base: every `iter α ε`, `α < ε₀`, has its first value
above `C` among the ranks of the valid stable tapes with rows of length at most 6, these
values are strictly increasing in `α`, and their supremum is the first value of `iter ε₀ ε`
above `C`, which is therefore at most `narrowSup 6 ≤ U`. -/
theorem lower :
    (∀ α < ε₀, nextOf (iter α fun a : O => ε_ a) coreBound ∈ narrowRanks 6) ∧
    (∀ α β : O, α < β → β < ε₀ → nextOf (iter α fun a : O => ε_ a) coreBound <
      nextOf (iter β fun a : O => ε_ a) coreBound) ∧
    (∀ α < ε₀, nextOf (iter α fun a : O => ε_ a) coreBound <
      nextOf (iter ε₀ fun a : O => ε_ a) coreBound) ∧
    nextOf (iter ε₀ fun a : O => ε_ a) coreBound ≤ narrowSup 6 ∧
    narrowSup 6 ≤ stableSup := by
  have g := epsilon_jump
  refine ⟨fun α l => ?_, fun α β l lb => ?_, fun α l => ?_, ?_, narrow_le 6⟩
  · obtain ⟨w, rfl⟩ := forest_onto.mp l
    rw [← fn_iter w g]
    exact forest_tape w g thin_eps
  · obtain ⟨w, rfl⟩ := forest_onto.mp lb
    obtain ⟨v, rfl⟩ := forest_onto.mp (l.trans lb)
    rw [← fn_iter w g, ← fn_iter v g]
    exact rank_strict l g _
  · obtain ⟨w, rfl⟩ := forest_onto.mp l
    rw [← fn_iter w g, ← top_iter g]
    exact forest_lt_top w g _
  · rw [← top_iter g]
    exact top_le_narrow g thin_eps

end LogicUnity.CrossRepo.RoadRankC

#print axioms LogicUnity.CrossRepo.RoadRankC.forest_onto
#print axioms LogicUnity.CrossRepo.RoadRankC.fixed_iff
#print axioms LogicUnity.CrossRepo.RoadRankC.fn_iter
#print axioms LogicUnity.CrossRepo.RoadRankC.top_iter
#print axioms LogicUnity.CrossRepo.RoadRankC.lower
