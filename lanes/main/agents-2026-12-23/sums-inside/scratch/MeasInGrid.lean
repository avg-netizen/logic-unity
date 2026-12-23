import MeasInSum

/-!
# Names of indecomposable elements

`SGrid P nx`: a linear order with "points" P and a next element nx x, also for x = ⊥, such that the next element of an element below a point is below this
point. Names are pairs (j, a): the a-th next element of the j-th point; for j = 0 of ⊥. `sgrid_greedy`: they name greedy copies of words
over the colour "point?"; `sgrid_le`: they are compared lexicographically.

`Sys`: an ordered sum in which the indecomposable elements form such an order. `sys_occ`, `sys_least`: decomposed patterns occur iff there are
enough points, and their least copies are finite sums of named elements; the names depend on the pattern only. `sys_agree`: so the values of names are
ordered in the same way in all systems. `least_good`: least copies of words exist only along good index orders.
-/

namespace LogicUnity.CrossRepo.MainMeasIn
open Set
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasExp (Fx Built Full)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v b

/-- Points and next elements. -/
structure SGrid {O : Type b} [LinearOrder O] (P : O → Prop) (nx : WithBot O → O) : Prop where
  n1 : ∀ x, x < nx x
  n2 : ∀ (x : WithBot O) (y : O), x < y → nx x ≤ y
  n3 : ∀ (x : WithBot O) (y : O), P y → x < y → nx x < y

/-- The next name: true is a point. -/
def stepI (s : ℕ × ℕ) (c : Bool) : Option (ℕ × ℕ) := some (bif c then (s.1+1, 0) else (s.1, s.2+1))
/-- Lexicographic order. -/
def leI (q : (ℕ × ℕ) × (ℕ × ℕ)) : Bool := decide (q.1.1 < q.2.1 ∨ q.1.1 = q.2.1 ∧ q.1.2 ≤ q.2.2)

/-- The value of the name (j, a). -/
noncomputable def valI {O : Type b} [LinearOrder O] {I : Type u} [LinearOrder I] (nx : WithBot O → O) (pt : I → O) (s : ℕ × ℕ) : WithBot O := scN nx s.2 (ptN pt s.1)

section Names
variable {O : Type b} [LinearOrder O] {P : O → Prop} {nx : WithBot O → O} (G : SGrid P nx)
variable {I : Type u} [LinearOrder I] {pt : I → O} (hp : StrictMono pt) (hP : ∀ y, P y ↔ ∃ i, y = pt i) (g : Good I)

include G in
theorem SGrid.lt {y : O} (hy : P y) (n : ℕ) {x : WithBot O} (l : x < y) : scN nx n x < y := by
  induction n with
  | zero => exact l
  | succ n ih => rw [scN_succ]; exact WithBot.coe_lt_coe.mpr (G.n3 _ _ hy ih)

open Classical in
include G hp hP g in
theorem sgrid_greedy : Greedy (fun x : O => decide (P x)) stepI (fun s => Has I s.1) (valI nx pt) := by
  have pv (s : ℕ × ℕ) : ptN pt s.1 ≤ valI nx pt s := scN_le G.n1 _ _
  constructor
  · rintro ⟨j, a⟩ c s' hs h1 h2
    cases c <;> simp only [stepI, cond_true, cond_false, Option.some.injEq] at h1 <;> subst h1
    · refine ⟨nx (valI nx pt (j, a)), scN_succ _ _, G.n1 _, decide_eq_false fun h => lt_irrefl _ (G.n3 _ _ h (G.n1 _)), fun x l _ => G.n2 _ _ l⟩
    · obtain ⟨i, hi⟩ := g j h2
      have pi : P (pt i) := (hP _).mpr ⟨i, rfl⟩
      refine ⟨pt i, ptN_eq hi, G.lt pi _ (ptN_lt hp g hi hs), decide_eq_true pi, fun x l k => ?_⟩
      obtain ⟨i', rfl⟩ := (hP x).mp (of_decide_eq_true k)
      obtain ⟨i2, h3, h4, -⟩ := ptN_next hp g hs ((pv _).trans_lt l)
      rw [hi.unique h3]; exact hp.monotone h4
  · rintro ⟨j, a⟩ c hs h x l k
    cases c
    · exact h _ rfl hs
    · obtain ⟨i', rfl⟩ := (hP x).mp (of_decide_eq_true k)
      obtain ⟨-, -, -, h3⟩ := ptN_next hp g hs ((pv _).trans_lt l)
      exact h _ rfl h3

include G hp hP g in
theorem sgrid_le (s t : ℕ × ℕ) (hs : Has I s.1) (ht : Has I t.1) : leI (s, t) = true ↔ valI nx pt s ≤ valI nx pt t := by
  have key (s t : ℕ × ℕ) (ht : Has I t.1) (h : s.1 < t.1 ∨ s.1 = t.1 ∧ s.2 < t.2) : valI nx pt s < valI nx pt t := by
    obtain ⟨j, a⟩ := s
    obtain ⟨j', a'⟩ := t
    rcases h with h | ⟨h0, h⟩
    · obtain ⟨i, hi, l⟩ := ptN_mono hp g h ht
      have pi : P (pt i) := (hP _).mpr ⟨i, rfl⟩
      exact (G.lt pi _ (ptN_lt hp g hi (ht.mono (le_of_lt h)))).trans_le (l.trans (scN_le G.n1 _ _))
    · obtain rfl : j = j' := h0
      exact scN_mono G.n1 _ h
  rw [leI, decide_eq_true_iff]
  constructor
  · intro h
    by_cases e : s = t
    · rw [e]
    · refine (key s t ht ?_).le
      obtain ⟨j, a⟩ := s; obtain ⟨j', a'⟩ := t
      simp only [Prod.mk.injEq] at h e ⊢; omega
  · intro h
    by_contra k
    refine absurd h (not_le.mpr (key t s hs ?_))
    obtain ⟨j, a⟩ := s; obtain ⟨j', a'⟩ := t
    simp only at k ⊢; omega
end Names

/-- Every word has a name; its first part counts the points; the name of a nonempty word is not the first one. -/
theorem runI_some (w : List Bool) (s : ℕ × ℕ) : ∃ s', run stepI s w = some s' ∧ s'.1 = s.1 + w.count true ∧ (w ≠ [] → s ≠ s') := by
  have key : ∀ (w : List Bool) (s : ℕ × ℕ), ∃ s', run stepI s w = some s' ∧ s'.1 = s.1 + w.count true ∧ (w ≠ [] → s.1 < s'.1 ∨ s.1 = s'.1 ∧ s.2 < s'.2) := by
    intro w
    induction w with
    | nil => exact fun s => ⟨s, rfl, by simp, fun h => (h rfl).elim⟩
    | cons c w ih =>
      intro s
      rw [run_cons]
      cases c
      · obtain ⟨s', h1, h2, h3⟩ := ih (s.1, s.2+1)
        refine ⟨s', h1, by simpa using h2, fun _ => ?_⟩
        by_cases e : w = []
        · subst e; rw [run_nil] at h1; obtain rfl := Option.some.inj h1; simp
        · have := h3 e; simp only at this; omega
      · obtain ⟨s', h1, h2, -⟩ := ih (s.1+1, 0)
        refine ⟨s', h1, by simp at h2 ⊢; omega, fun _ => .inl ?_⟩
        simp only at h2; omega
  obtain ⟨s', h1, h2, h3⟩ := key w s
  exact ⟨s', h1, h2, fun h e => by have := h3 h; subst e; omega⟩

/-! ### Systems -/

/-- An ordered sum with points along I, in which the indecomposable elements in Γ have next elements. -/
structure Sys {O : Type b} [LinearOrder O] (S : Sums O) (Q Γ : O → Prop) {I : Type u} [LinearOrder I] (nx : WithBot (indW S Q Γ).O → (indW S Q Γ).O)
    (pt : I → (indW S Q Γ).O) : Prop where
  grid : SGrid (fun x : (indW S Q Γ).O => Q x.1) nx
  mono : StrictMono pt
  pts : ∀ y : (indW S Q Γ).O, Q y.1 ↔ ∃ i, y = pt i

namespace Sys
variable {O : Type b} [LinearOrder O] {S : Sums O} {Q Γ : O → Prop} {I : Type u} [LinearOrder I] {nx : WithBot (indW S Q Γ).O → (indW S Q Γ).O} {pt : I → (indW S Q Γ).O}
  (Y : Sys S Q Γ nx pt)
include Y

theorem greedy (g : Good I) : Greedy (indW S Q Γ).col stepI (fun s => Has I s.1) (valI nx pt) := sgrid_greedy Y.grid Y.mono Y.pts g

theorem col_pt (i : I) : (indW S Q Γ).col (pt i) = true := by classical exact (@decide_eq_true_iff _ (Classical.dec _)).mpr ((Y.pts _).mpr ⟨i, rfl⟩)
theorem pt_col {x : (indW S Q Γ).O} (h : (indW S Q Γ).col x = true) : ∃ i, x = pt i := (Y.pts x).mp ((@decide_eq_true_iff _ (Classical.dec _)).mp h)

/-- Along a good order a word occurs iff there are enough points. -/
theorem word_occ (g : Good I) (w : List Bool) : (words Bool).Occurs w (indW S Q Γ) ↔ Has I (w.count true) := by
  rw [greedy_occ (Y.greedy g) (s := (0, 0)) has_zero rfl]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨s', h1, h2, -⟩ := runI_some w (0, 0)
    have := h w.length s' (by rwa [List.take_length])
    rwa [h2, Nat.zero_add] at this
  · intro h
    refine ⟨by obtain ⟨s', h1, -⟩ := runI_some w (0, 0); rw [h1]; rfl, fun n s' hs => ?_⟩
    obtain ⟨t, h1, h2, -⟩ := runI_some (w.take n) (0, 0)
    obtain rfl := Option.some.inj (h1.symm.trans hs)
    rw [h2, Nat.zero_add]
    exact h.mono ((List.take_sublist n w).count_le true)

/-- In every case a word that occurs needs points. -/
theorem word_has {w : List Bool} (h : (words Bool).Occurs w (indW S Q Γ)) : Has I (w.count true) := by
  obtain ⟨d, h1, h2⟩ := occ_sub (List.filter_sublist (p := fun c : Bool => c) (l := w)) h
  rw [show w.count true = (w.filter fun c => c).length by rw [List.count_eq_length_filter]; congr 1; exact List.filter_congr fun x _ => by cases x <;> rfl]
  let q : List Bool := w.filter fun c => c
  have m (k : Fin q.length) : q.get k = true := (List.mem_filter.mp (List.get_mem q k)).2
  have pt' (k : Fin ((words.{b} Bool).size q)) : ∃ i, d k = pt i := Y.pt_col ((h2 k).trans (m k))
  choose f hf using pt'
  refine ⟨f, fun a b l => ?_⟩
  have := h1 l
  rw [hf a, hf b] at this
  exact Y.mono.lt_iff_lt.mp this

/-- The value of a name as an element; names other than (0, 0) have one. -/
noncomputable def el (_ : Sys S Q Γ nx pt) (s : ℕ × ℕ) : O := (WithBot.unbotD (nx ⊥) (valI nx pt s)).1

omit Y in
/-- The names of the places of a word. -/
def nmI (w : List Bool) (i : Fin w.length) : ℕ × ℕ := (run stepI (0, 0) (w.take (i.val+1))).getD (0, 0)

theorem val_ne (s : ℕ × ℕ) (hs : Has I s.1) (g : Good I) (ne : s ≠ (0, 0)) : ∃ y : (indW S Q Γ).O, valI nx pt s = y ∧ Y.el s = y.1 := by
  have : valI nx pt s ≠ ⊥ := fun h => by
    have := (sgrid_le Y.grid Y.mono Y.pts g s (0, 0) hs has_zero).mpr (h.le.trans bot_le)
    rw [leI, decide_eq_true_iff] at this
    obtain ⟨j, a⟩ := s; simp only [ne_eq, Prod.mk.injEq] at this ne; omega
  obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp this
  exact ⟨y, hy.symm, by rw [el, ← hy]; rfl⟩

/-- The names without points have the same meaning along every order. -/
theorem el_zero (a : ℕ) : ∃ y : (indW S Q Γ).O, valI nx pt (0, a+1) = y ∧ Y.el (0, a+1) = y.1 := by
  have e : valI nx pt (0, a+1) = nx (scN nx a ⊥) := scN_succ a ⊥
  exact ⟨_, e, by rw [el, e]; rfl⟩

/-- **A word without points has a least copy along every order**, with the first names. -/
theorem word_low {w : List Bool} (h : w.count true = 0) : ∃ d : Fin w.length → (indW S Q Γ).O,
    (words Bool).LeastCopy w (indW S Q Γ) d ∧ ∀ i, Has I (nmI w i).1 ∧ nmI w i ≠ (0, 0) ∧ (d i).1 = Y.el (nmI w i) := by
  have f (i : Fin w.length) : w.get i = false := by
    have := List.count_eq_zero.mp h
    cases e : w.get i
    · rfl
    · exact absurd (e ▸ List.get_mem w i) this
  choose y hy ey using Y.el_zero
  have run0 (l : List Bool) : ∀ s : ℕ × ℕ, true ∉ l → run stepI s l = some (s.1, s.2 + l.length) := by
    induction l with
    | nil => exact fun s _ => rfl
    | cons c l ih =>
      intro s hl
      obtain ⟨h1, h2⟩ := not_or.mp (fun h => hl (List.mem_cons.mpr h))
      obtain rfl : c = false := by cases c <;> simp at h1 ⊢
      rw [run_cons]
      change run stepI (s.1, s.2+1) l = _
      rw [ih _ h2]; simp only [List.length_cons]; congr 2; omega
  have nm (i : Fin w.length) : nmI w i = (0, i.1+1) := by
    have hi : i.1 < w.length := i.2
    rw [nmI, run0 _ _ fun h' => List.count_eq_zero.mp h (List.mem_of_mem_take h'), List.length_take, Nat.min_eq_left (by omega)]
    simp
  have G := Y.grid
  have mono (a b : ℕ) (l : a < b) : y a < y b := by
    have := scN_mono G.n1 ⊥ (show a+1 < b+1 by omega)
    have e (a) : scN nx (a+1) ⊥ = y a := hy a
    simp only [e] at this
    exact WithBot.coe_lt_coe.mp this
  have np (a : ℕ) : (indW S Q Γ).col (y a) = false := by
    refine Bool.eq_false_iff.mpr fun k => ?_
    have k : Q (y a).1 := (@decide_eq_true_iff _ (Classical.dec _)).mp k
    have e : (y a : WithBot (indW S Q Γ).O) = nx (scN nx a ⊥) := (hy a).symm.trans (scN_succ a ⊥)
    have e := WithBot.coe_injective e
    rw [e] at k
    exact lt_irrefl _ (G.n3 _ _ k (G.n1 _))
  refine ⟨fun i => y i.1, ⟨⟨fun a b l => mono _ _ l, fun i => (np _).trans (f i).symm⟩, fun d' hd' => ?_⟩, fun i => by rw [nm]; exact ⟨has_zero, by simp, (ey _).symm⟩⟩
  have key (n : ℕ) : ∀ hn : n < w.length, y n ≤ d' ⟨n, hn⟩ := by
    induction n with
    | zero =>
      intro hn
      have e : y 0 = nx ⊥ := WithBot.coe_injective (hy 0).symm
      rw [e]; exact G.n2 _ _ (WithBot.bot_lt_coe _)
    | succ n ih =>
      intro hn
      have e : y (n+1) = nx (y n) := by
        refine WithBot.coe_injective ((hy (n+1)).symm.trans ((scN_succ (n+1) ⊥).trans ?_))
        rw [← hy n]; rfl
      rw [e]
      refine G.n2 _ _ (WithBot.coe_lt_coe.mpr ((ih (by omega)).trans_lt (hd'.1 ?_)))
      exact show n < n+1 by omega
  exact fun i => key i.1 i.2

/-- **The least copy of a word, with names.** -/
theorem word_least (g : Good I) {w : List Bool} (h : (words Bool).Occurs w (indW S Q Γ)) : ∃ d : Fin w.length → (indW S Q Γ).O,
    (words Bool).LeastCopy w (indW S Q Γ) d ∧ ∀ i, Has I (nmI w i).1 ∧ nmI w i ≠ (0, 0) ∧ (d i).1 = Y.el (nmI w i) := by
  obtain ⟨d, hd, k⟩ := greedy_least (Y.greedy g) (s := (0, 0)) has_zero rfl h
  refine ⟨d, hd, fun i => ?_⟩
  obtain ⟨s', h1, h2, h3⟩ := k i
  obtain ⟨t, h4, -, h5⟩ := runI_some (w.take (i.val+1)) (0, 0)
  obtain rfl := Option.some.inj (h1.symm.trans h4)
  have e : nmI w i = s' := by
    have : run stepI (0, 0) (w.take (i.val+1)) = some s' := h1
    rw [nmI, this]; rfl
  have ne : s' ≠ (0, 0) := fun e' => h5 (fun e2 => by
    have := congrArg List.length e2
    have hi : i.val < w.length := i.2
    rw [List.length_take, List.length_nil] at this; omega) e'.symm
  rw [e]
  refine ⟨h2, ne, ?_⟩
  obtain ⟨y, h6, h7⟩ := Y.val_ne s' h2 g ne
  rw [h7, ← WithBot.coe_injective (h3.symm.trans h6)]
end Sys

/-! ### Decomposed patterns in systems -/

/-- A least copy of a pattern. -/
def LCop {O : Type b} [LinearOrder O] {n : ℕ} (S : Sums O) (Q Γ : O → Prop) (P : List (Fx n × Bool)) (x : Fin n → O) : Prop :=
  ACop S Q Γ P x ∧ ∀ y, ACop S Q Γ P y → x ≤ y

theorem LCop.unique {O : Type b} [LinearOrder O] {n : ℕ} {S : Sums O} {Q Γ : O → Prop} {P : List (Fx n × Bool)} {x y : Fin n → O} (h : LCop S Q Γ P x) (h' : LCop S Q Γ P y) : x = y :=
  le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

/-- **Occurrence and least copies.** A pattern with a copy somewhere has a number m of points and a list of names N a for each of its variables a. It
occurs in a system along a good order I iff I has m elements, and then the sums of the values of the names in N a are its least copy. If the pattern has no
positive fact about points, then m = 0, and I need not be good. -/
theorem sys_least {n : ℕ} {P : List (Fx n × Bool)} (D : Deco P) {O₀ : Type b} [LinearOrder O₀] {S₀ : Sums O₀} {Q₀ G₀ : O₀ → Prop} {x₀ : Fin n → O₀} (h₀ : ACop S₀ Q₀ G₀ P x₀) :
    ∃ (m : ℕ) (N : Fin n → List (ℕ × ℕ)), (∀ a, ∀ s ∈ N a, s ≠ (0, 0) ∧ s.1 ≤ m) ∧ ((∀ a, (.base (.closed a), true) ∉ P) → m = 0) ∧ ∀ {O : Type b} [LinearOrder O] {S : Sums O} {Q Γ : O → Prop} {I : Type u} [LinearOrder I]
      {nx : WithBot (indW S Q Γ).O → (indW S Q Γ).O} {pt : I → (indW S Q Γ).O} (Y : Sys S Q Γ nx pt),
        ((∃ y, ACop S Q Γ P y) → Has I m) ∧ (Good I ∨ m = 0 → Has I m → LCop S Q Γ P (fun a => S.isum ((N a).map Y.el))) := by
  obtain ⟨w, N, k0, k⟩ := deco_main D h₀
  refine ⟨w.count true, fun a => (N a).map (Sys.nmI w), fun a s hs => ?_, fun h => List.count_eq_zero.mpr fun h' => ?_, fun {O} _ {S Q Γ I} _ {nx pt} Y => ⟨fun h => Y.word_has ((k S Q Γ).1.mp h), fun g h => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    obtain ⟨t, h4, h6, h5⟩ := runI_some (w.take (i.val+1)) (0, 0)
    have e : Sys.nmI w i = t := by rw [Sys.nmI, h4]; rfl
    rw [e]
    refine ⟨fun e' => h5 (fun e2 => ?_) e'.symm, ?_⟩
    · have := congrArg List.length e2
      have hi : i.val < w.length := i.2
      rw [List.length_take, List.length_nil] at this; omega
    · rw [h6, Nat.zero_add]; exact (List.take_sublist _ w).count_le true
  · obtain ⟨i, hi⟩ := List.get_of_mem h'
    obtain ⟨a, ha⟩ := k0 i hi
    exact h a ha
  · obtain ⟨d, h1, h2⟩ : ∃ d : Fin w.length → (indW S Q Γ).O, (words Bool).LeastCopy w (indW S Q Γ) d ∧
        ∀ i, Has I (Sys.nmI w i).1 ∧ Sys.nmI w i ≠ (0, 0) ∧ (d i).1 = Y.el (Sys.nmI w i) := by
      rcases g with g | g
      · exact Y.word_least g ((Y.word_occ g w).mpr h)
      · exact Y.word_low g
    obtain ⟨k1, k2⟩ := (k S Q Γ).2 d h1
    have e (a) : (N a).map (fun i => (d i).1) = ((N a).map (Sys.nmI w)).map Y.el := by
      rw [List.map_map]; exact List.map_congr_left fun i _ => (h2 i).2.2
    simp only [← e]
    exact ⟨k1, k2⟩

section Two
variable {O : Type b} [LinearOrder O] {S : Sums O} {Q Γ : O → Prop} {I : Type u} [LinearOrder I] {nx : WithBot (indW S Q Γ).O → (indW S Q Γ).O} {pt : I → (indW S Q Γ).O}
  (Y : Sys S Q Γ nx pt)
variable {O' : Type b} [LinearOrder O'] {S' : Sums O'} {Q' Γ' : O' → Prop} {I' : Type u} [LinearOrder I'] {nx' : WithBot (indW S' Q' Γ').O → (indW S' Q' Γ').O} {pt' : I' → (indW S' Q' Γ').O}
  (Y' : Sys S' Q' Γ' nx' pt')

include Y in
theorem Sys.el_ind (s : ℕ × ℕ) : S.Ind (Y.el s) := (WithBot.unbotD (nx ⊥) (valI nx pt s)).2.1

include Y in
theorem Sys.el_lt (g : Good I) {s t : ℕ × ℕ} (hs : Has I s.1) (ht : Has I t.1) (ns : s ≠ (0, 0)) (nt : t ≠ (0, 0)) : Y.el s < Y.el t ↔ ¬ leI (t, s) = true := by
  obtain ⟨y, h1, h2⟩ := Y.val_ne s hs g ns
  obtain ⟨y', h3, h4⟩ := Y.val_ne t ht g nt
  rw [sgrid_le Y.grid Y.mono Y.pts g t s ht hs, h1, h3, h2, h4, not_le, WithBot.coe_lt_coe]
  exact Iff.rfl

include Y Y' in
/-- **The values of names are ordered in the same way in all systems.** -/
theorem sys_agree (g : Good I) (g' : Good I') {n k : ℕ} {P : List (Fx n × Bool)} {R : List (Fx k × Bool)} (D : Deco P) (D' : Deco R)
    {x : Fin n → O} {y : Fin k → O} (hx : LCop S Q Γ P x) (hy : LCop S Q Γ R y) {x' : Fin n → O'} {y' : Fin k → O'} (hx' : LCop S' Q' Γ' P x') (hy' : LCop S' Q' Γ' R y')
    (i : Fin n) (j : Fin k) : x i ≤ y j ↔ x' i ≤ y' j := by
  obtain ⟨m, N, a1, -, a2⟩ := sys_least.{u} D hx.1
  obtain ⟨m', M, b1, -, b2⟩ := sys_least.{u} D' hy.1
  have h1 := (a2 Y).1 ⟨x, hx.1⟩
  have h2 := (b2 Y).1 ⟨y, hy.1⟩
  have h3 := (a2 Y').1 ⟨x', hx'.1⟩
  have h4 := (b2 Y').1 ⟨y', hy'.1⟩
  rw [hx.unique ((a2 Y).2 (.inl g) h1), hy.unique ((b2 Y).2 (.inl g) h2), hx'.unique ((a2 Y').2 (.inl g') h3), hy'.unique ((b2 Y').2 (.inl g') h4)]
  let T (s : ℕ × ℕ) : Prop := s ≠ (0, 0) ∧ Has I s.1 ∧ Has I' s.1
  rw [← not_lt, ← not_lt]
  refine not_congr (isum_lt_iff S S' (P := T) (fun s _ => Y.el_ind s) (fun s _ => Y'.el_ind s) (fun s t hs ht => ?_) (fun s hs => ?_) fun s hs => ?_)
  · rw [Y.el_lt g hs.2.1 ht.2.1 hs.1 ht.1, Y'.el_lt g' hs.2.2 ht.2.2 hs.1 ht.1]
  · exact ⟨(b1 j s hs).1, h2.mono (b1 j s hs).2, h4.mono (b1 j s hs).2⟩
  · exact ⟨(a1 i s hs).1, h1.mono (a1 i s hs).2, h3.mono (a1 i s hs).2⟩
end Two

/-! ### Least copies exist only along good orders -/

/-- If the word of j + 1 points has a least copy for every j < |I|, then I is good. -/
theorem least_good {W : CW.{b} Bool} {I : Type u} [LinearOrder I] {pt : I → W.O} (hp : StrictMono pt) (hc : ∀ x, W.col x = true ↔ ∃ i, x = pt i)
    (h : ∀ j, (words Bool).Occurs (List.replicate (j+1) true) W → ∃ d, (words Bool).LeastCopy (List.replicate (j+1) true) W d) : Good I := by
  intro j hj
  let p : List Bool := List.replicate (j+1) true
  have len : p.length = j + 1 := List.length_replicate ..
  have pg (i : Fin p.length) : p.get i = true := by simp [p]
  have cp (i : I) : W.col (pt i) = true := (hc _).mpr ⟨i, rfl⟩
  obtain ⟨f, hf⟩ := hj
  have o : (words Bool).Occurs p W := ⟨fun i => pt (f (i.cast len)), fun a b l => hp (hf l), fun i => (cp _).trans (pg i).symm⟩
  obtain ⟨(d : Fin p.length → W.O), hd⟩ := h j o
  have mk (k : Fin p.length) : ∃ i, d k = pt i := (hc _).mp ((hd.1.2 k).trans (pg k))
  choose e he using mk
  have em : StrictMono e := fun a b l => by
    have := hd.1.1 l; rw [he a, he b] at this; exact hp.lt_iff_lt.mp this
  have hj' : j < p.length := by omega
  -- below the last point there are only the others
  have low (x : I) (hx : x < e ⟨j, hj'⟩) : ∃ k, k < (⟨j, hj'⟩ : Fin p.length) ∧ e k = x := by
    by_contra q; push Not at q
    have key (n : ℕ) : ∀ hn : n < p.length, e ⟨n, hn⟩ < x := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        rcases lt_trichotomy (e ⟨n, hn⟩) x with l | l | l
        · exact l
        · by_cases hnj : n = j
          · subst hnj; exact absurd l hx.ne'
          · exact (q ⟨n, hn⟩ (show n < j by omega) l).elim
        · refine (least_gap (w := W) (p := p) hd ⟨n, hn⟩ (x := pt x) ?_ (fun k lk => ?_) ((cp x).trans (pg _).symm)).elim
          · rw [he]; exact hp l
          · rw [he]; exact hp (ih k.1 lk k.2)
    exact lt_asymm (key j hj') hx
  have im : Iio (e ⟨j, hj'⟩) = e '' Iio (⟨j, hj'⟩ : Fin p.length) := by
    ext x
    exact ⟨fun hx => (low x hx).imp fun k h => ⟨h.1, h.2⟩, by rintro ⟨k, hk, rfl⟩; exact em hk⟩
  refine ⟨e ⟨j, hj'⟩, by rw [im]; exact (Set.toFinite _).image _, ?_⟩
  rw [im, Set.ncard_image_of_injective _ em.injective, ← Finset.coe_Iio, Set.ncard_coe_finset, Fin.card_Iio]
end LogicUnity.CrossRepo.MainMeasIn
#print axioms LogicUnity.CrossRepo.MainMeasIn.sys_agree
#print axioms LogicUnity.CrossRepo.MainMeasIn.least_good
