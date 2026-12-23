import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatTab
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumRec

/-!
# Patterns of points with order and sums

`Ft n`: the facts about n points that count: x a < x b, x a + x b = x c, x a is closed, x a = 1. `holds`: a fact is true of a
tuple of points of an iterate. `Same`: two tuples have the same true facts.

`exists_table`: every tuple of points is given by one table. `same_tab`: two tables have the same facts if the automaton ends in the
same state and the exponents of the points of shape 1 are of the same kind.
-/

namespace LogicUnity.CrossRepo.MainMeasPat
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nf_idem nlt ren norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- The facts about n points. -/
inductive Ft (n : ℕ)
  | lt (a b : Fin n)
  | sum (a b c : Fin n)
  | closed (a : Fin n)
  | one (a : Fin n)
  deriving DecidableEq

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The fact is true of the points x. -/
def holds (x : Fin n → (plus r h).Iter I) : Ft n → Prop
  | .lt a b => x a < x b
  | .sum a b c => iadd r h (x a) (x b) = x c
  | .closed a => Closed r h (x a)
  | .one a => x a = pt r h [(none, [])]

/-- The names given by a table. -/
def nmT (T : List (Nm I × (Fin n → ℕ))) (a : Fin n) : Tm I := T.flatMap fun x => List.replicate (x.2 a) x.1

/-- The points given by a table. -/
noncomputable def ptT (T : List (Nm I × (Fin n → ℕ))) (a : Fin n) : (plus r h).Iter I := pt r h (nmT T a)

/-- A good table: exponents in normal form and decreasing. -/
def Tab (T : List (Nm I × (Fin n → ℕ))) : Prop := (∀ x ∈ T, nf x.1 = x.1) ∧ T.Pairwise fun x y => nlt y.1 x.1 = true

theorem sm_append {A : Type w} (φ : A → Ordinal.{u}) : ∀ L L' : List A, sm φ (L ++ L') = sm φ L + sm φ L'
  | [], _ => (zero_add _).symm
  | a :: L, L' => by rw [List.cons_append, sm, sm, sm_append φ L L', add_assoc]

theorem sm_replicate {A : Type w} (φ : A → Ordinal.{u}) (a : A) (k : ℕ) : sm φ (List.replicate k a) = ω ^ φ a * k := by
  induction k with
  | zero => simp [sm]
  | succ k ih => rw [List.replicate_succ, sm, ih, Nat.add_comm k 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

theorem sm_nmT (φ : Nm I → Ordinal.{u}) (a : Fin n) : ∀ T : List (Nm I × (Fin n → ℕ)), sm φ (nmT T a) = vl φ T a
  | [] => rfl
  | x :: T => by
    have : nmT (x :: T) a = List.replicate (x.2 a) x.1 ++ nmT T a := List.flatMap_cons
    rw [this, sm_append, sm_replicate, sm_nmT φ a T, vl]

theorem mem_nmT {T : List (Nm I × (Fin n → ℕ))} {a : Fin n} {t : Nm I} (ht : t ∈ nmT T a) :
    ∃ x ∈ T, x.1 = t ∧ x.2 a ≠ 0 := by
  obtain ⟨x, hx, m⟩ := List.mem_flatMap.mp ht
  exact ⟨x, hx, (List.eq_of_mem_replicate m).symm, fun z => by rw [z] at m; exact absurd m List.not_mem_nil⟩

/-! ### Reading at one sample -/

theorem Fine.mono {h : ℵ₀ < θ} {F F' : Finset I} {s : I → Pt θ} (g : Fine h F s) (sub : F' ⊆ F) : Fine h F' s :=
  ⟨fun i hi => g.1 i (sub hi), fun i hi j hj => g.2 i (sub hi) j (sub hj)⟩

theorem supp_sub {F : Finset I} {L : Tm I} (H : ∀ t ∈ L, Over F t) : supp L ⊆ F := fun i hi => by
  rw [supp, List.mem_toFinset, List.mem_filterMap] at hi
  obtain ⟨t, ht, e⟩ := hi
  exact H t ht i e

theorem lt_at {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {L L' : Tm I} (H : ∀ t ∈ L, Over F t) (H' : ∀ t ∈ L', Over F t) :
    pt r h L < pt r h L' ↔ ev s L < ev s L' := by
  rw [← cmp_iff, cmp_fine h (Fine.mono g (Finset.union_subset (supp_sub H) (supp_sub H')))]

theorem eq_at {F : Finset I} {s : I → Pt θ} (g : Fine h F s) {L L' : Tm I} (H : ∀ t ∈ L, Over F t) (H' : ∀ t ∈ L', Over F t) :
    pt r h L = pt r h L' ↔ ev s L = ev s L' := by
  have a := lt_at r h g H H'
  have b := lt_at r h g H' H
  constructor
  · intro e
    rw [e] at a b
    exact le_antisymm (not_lt.mp fun c => lt_irrefl _ (b.mpr c)) (not_lt.mp fun c => lt_irrefl _ (a.mpr c))
  · intro e
    rw [e] at a b
    exact le_antisymm (not_lt.mp fun c => lt_irrefl _ (b.mp c)) (not_lt.mp fun c => lt_irrefl _ (a.mp c))

/-- The indices of a table. -/
def suppT (T : List (Nm I × (Fin n → ℕ))) : Finset I := supp (T.map Prod.fst)

theorem over_T {T : List (Nm I × (Fin n → ℕ))} {F : Finset I} (sub : suppT T ⊆ F) {x : Nm I × (Fin n → ℕ)} (hx : x ∈ T) :
    Over F x.1 := fun i hi => sub (over_supp (T.map Prod.fst) (List.mem_map_of_mem hx) i hi)

theorem over_nmT {T : List (Nm I × (Fin n → ℕ))} {F : Finset I} (sub : suppT T ⊆ F) (a : Fin n) :
    ∀ t ∈ nmT T a, Over F t := fun _ ht => by
  obtain ⟨x, hx, rfl, -⟩ := mem_nmT ht
  exact over_T sub hx

theorem Tab.dec {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) {F : Finset I} (sub : suppT T ⊆ F) {s : I → Pt θ} (g : Fine h F s) :
    Dec (ex s) T := by
  refine List.Pairwise.imp_of_mem (fun {x y} hx hy l => ?_) t.2
  exact (ex_right h g _ _ (over_T sub hy) (over_T sub hx)).mp l

theorem ev_nmT {T : List (Nm I × (Fin n → ℕ))} {F : Finset I} (sub : suppT T ⊆ F) {s : I → Pt θ} (g : Fine h F s) (a : Fin n) :
    ev s (nmT T a) = vl (ex s) T a := by rw [ev_sm h g (over_nmT sub a), sm_nmT]

/-! ### Facts in terms of the automaton -/

theorem tab_lt {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a b : Fin n) :
    ptT r h T a < ptT r h T b ↔ run (.inl (a, b)) 0 T = 1 := by
  obtain ⟨s, g⟩ := fine_nonempty r h (suppT T)
  have sub := Finset.Subset.refl (suppT T)
  rw [ptT, ptT, lt_at r h g (over_nmT sub a) (over_nmT sub b), ev_nmT h sub g, ev_nmT h sub g, lt_run a b (t.dec h sub g)]
  split_ifs <;> simp_all

theorem tab_sum {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a b c : Fin n) :
    iadd r h (ptT r h T a) (ptT r h T b) = ptT r h T c ↔ run (.inr (.inl (a, b, c))) 0 T ≠ 2 := by
  obtain ⟨s, g⟩ := fine_nonempty r h (suppT T)
  have sub := Finset.Subset.refl (suppT T)
  rw [ptT, ptT, ptT, iadd_pt, eq_at r h g (fun x hx => (List.mem_append.mp hx).elim (over_nmT sub a x) (over_nmT sub b x))
    (over_nmT sub c), ev_append, ev_nmT h sub g, ev_nmT h sub g, ev_nmT h sub g, (sum_run a b c (t.dec h sub g)).1]

theorem tab_zero {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a : Fin n) :
    ptT r h T a = pt r h [] ↔ run (.inr (.inr a)) 0 T = 0 := by
  obtain ⟨s, g⟩ := fine_nonempty r h (suppT T)
  have sub := Finset.Subset.refl (suppT T)
  rw [ptT, eq_at r h g (over_nmT sub a) (fun _ hx => absurd hx List.not_mem_nil), ev_nmT h sub g, (size_run a (t.dec h sub g)).1]
  rfl

theorem tab_base {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a : Fin n) (o : Option I) :
    ptT r h T a = pt r h [(o, [])] ↔ run (.inr (.inr a)) 0 T = 1 ∧ ∀ x ∈ T, x.2 a ≠ 0 → x.1 = (o, []) := by
  let F := suppT T ∪ supp [((o, []) : Nm I)]
  obtain ⟨s, g⟩ := fine_nonempty r h F
  have sub : suppT T ⊆ F := Finset.subset_union_left
  have ho : ∀ t ∈ [((o, []) : Nm I)], Over F t := fun t ht i hi => Finset.mem_union_right _ (over_supp _ ht i hi)
  have hn : nf ((o, []) : Nm I) = (o, []) := rfl
  obtain ⟨s0, s1, s2⟩ := size_run (φ := ex s) a (t.dec h sub g)
  have e1 : ev s [((o, []) : Nm I)] = ω ^ ex s (o, []) := by rw [ev_sm h g ho]; exact add_zero _
  rw [ptT, eq_at r h g (over_nmT sub a) ho, ev_nmT h sub g, e1]
  have le := run_le (.inr (.inr a)) T 0 (by omega)
  constructor
  · intro e
    have h1 : run (.inr (.inr a)) 0 T = 1 := by
      have n0 : run (.inr (.inr a)) 0 T ≠ 0 := fun z => (pw_pos _).ne' (e.symm.trans (s0.mp z))
      have n2 : run (.inr (.inr a)) 0 T ≠ 2 := fun z => s2 z _ e
      omega
    obtain ⟨x, hx, -, un, vx⟩ := s1 h1
    refine ⟨h1, fun y hy h2 => ?_⟩
    rw [un y hy h2]
    have := (opow_right_inj one_lt_omega0).mp (vx.symm.trans e)
    have := ex_inj h g (over_T sub hx) (ho _ List.mem_cons_self) (by rw [t.1 x hx, hn]; exact this)
    rwa [t.1 x hx, hn] at this
  · rintro ⟨h1, H⟩
    obtain ⟨x, hx, h2, -, vx⟩ := s1 h1
    rw [vx, H x hx h2]

/-- The kind of an exponent: 0 for the exponent 0, 1 for a seed, 2 for others. -/
def kind (t : Nm I) : ℕ := if t.2 = [] then (if t.1 = none then 0 else 1) else 2

theorem kind_ne {t : Nm I} : kind t ≠ 2 ↔ ∃ o, t = (o, []) := by
  obtain ⟨o, l⟩ := t
  unfold kind
  constructor
  · intro e
    by_cases hl : l = []
    · exact ⟨o, by rw [hl]⟩
    · simp [hl] at e
  · rintro ⟨o', e⟩
    rw [Prod.mk.injEq] at e
    simp only [e.2, if_true]
    split <;> omega

theorem kind_zero {t : Nm I} : kind t = 0 ↔ t = (none, []) := by
  obtain ⟨o, l⟩ := t
  unfold kind
  by_cases hl : l = [] <;> by_cases ho : o = none <;> simp [hl, ho]

theorem tab_closed {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a : Fin n) :
    Closed r h (ptT r h T a) ↔ run (.inr (.inr a)) 0 T = 0 ∨
      (run (.inr (.inr a)) 0 T = 1 ∧ ∀ x ∈ T, x.2 a ≠ 0 → kind x.1 ≠ 2) := by
  constructor
  · intro c
    rcases closed_cases r h c with e | ⟨o, e⟩
    · exact .inl ((tab_zero r h t a).mp e)
    · obtain ⟨h1, H⟩ := (tab_base r h t a o).mp e
      exact .inr ⟨h1, fun x hx h2 => kind_ne.mpr ⟨o, H x hx h2⟩⟩
  · rintro (e | ⟨h1, H⟩)
    · rw [(tab_zero r h t a).mpr e]; exact closed_zero r h
    · obtain ⟨s, g⟩ := fine_nonempty r h (suppT T)
      obtain ⟨x, hx, h2, un, -⟩ := (size_run (φ := ex s) a (t.dec h (Finset.Subset.refl _) g)).2.1 h1
      obtain ⟨o, e⟩ := kind_ne.mp (H x hx h2)
      rw [(tab_base r h t a o).mpr ⟨h1, fun y hy h3 => by rw [un y hy h3, e]⟩]
      exact closed_base r h o

theorem tab_one {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (a : Fin n) :
    ptT r h T a = pt r h [(none, [])] ↔ run (.inr (.inr a)) 0 T = 1 ∧ ∀ x ∈ T, x.2 a ≠ 0 → kind x.1 = 0 := by
  simp only [tab_base r h t a none, kind_zero]

end

/-! ### Same facts -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J] {n : ℕ}

/-- Two tuples have the same facts. -/
def Same (x : Fin n → (plus r h).Iter I) (y : Fin n → (plus r' h').Iter J) : Prop := ∀ f, holds r h x f ↔ holds r' h' y f

/-- **Tables with the same final state and the same kinds have the same facts.** -/
theorem same_tab {T : List (Nm I × (Fin n → ℕ))} {T' : List (Nm J × (Fin n → ℕ))} (t : Tab T) (t' : Tab T')
    (H : ∀ p, run p 0 T = run p 0 T')
    (K : ∀ a, run (.inr (.inr a)) 0 T = 1 → ∀ x ∈ T, ∀ y ∈ T', x.2 a ≠ 0 → y.2 a ≠ 0 → kind x.1 = kind y.1) :
    Same r h r' h' (ptT r h T) (ptT r' h' T') := by
  have key (P : ℕ → Prop) (a : Fin n) : (run (.inr (.inr a)) 0 T = 1 ∧ ∀ x ∈ T, x.2 a ≠ 0 → P (kind x.1)) ↔
      (run (.inr (.inr a)) 0 T' = 1 ∧ ∀ x ∈ T', x.2 a ≠ 0 → P (kind x.1)) := by
    rw [← H]
    refine and_congr_right fun h1 => ?_
    obtain ⟨s, g⟩ := fine_nonempty r h (suppT T)
    obtain ⟨x, hx, h2, un, -⟩ := (size_run (φ := ex s) a (t.dec h (Finset.Subset.refl _) g)).2.1 h1
    obtain ⟨s', g'⟩ := fine_nonempty r' h' (suppT T')
    obtain ⟨x', hx', h2', un', -⟩ := (size_run (φ := ex s') a (t'.dec h' (Finset.Subset.refl _) g')).2.1 (H _ ▸ h1)
    have e := K a h1 x hx x' hx' h2 h2'
    constructor
    · intro m y hy h3; rw [un' y hy h3, ← e]; exact m x hx h2
    · intro m y hy h3; rw [un y hy h3, e]; exact m x' hx' h2'
  rintro (⟨a, b⟩ | ⟨a, b, c⟩ | a | a)
  · change ptT r h T a < ptT r h T b ↔ ptT r' h' T' a < ptT r' h' T' b
    rw [tab_lt r h t, tab_lt r' h' t', H]
  · change iadd r h _ _ = _ ↔ iadd r' h' _ _ = _
    rw [tab_sum r h t, tab_sum r' h' t', H]
  · change Closed r h _ ↔ Closed r' h' _
    rw [tab_closed r h t, tab_closed r' h' t', key (· ≠ 2) a, H]
  · change _ = _ ↔ _ = _
    rw [tab_one r h t, tab_one r' h' t', key (· = 0) a]

end

/-! ### Every tuple has a table -/

section
variable {A : Type v} [BEq A] [LawfulBEq A]

theorem front (ψ : A → Ordinal.{u}) (e : A) : ∀ N : List A, N.Pairwise (fun x y => ψ y ≤ ψ x) → (∀ x ∈ N, x = e ∨ ψ x < ψ e) →
    ∃ N', N = List.replicate (N.count e) e ++ N' ∧ (∀ x ∈ N', ψ x < ψ e) ∧ N'.Sublist N
  | [], _, _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, List.Sublist.refl _⟩
  | x :: N, d, H => by
    rcases H x List.mem_cons_self with rfl | l
    · obtain ⟨N', e1, h1, h2⟩ := front ψ x N (List.pairwise_cons.mp d).2 fun y hy => H y (List.mem_cons_of_mem _ hy)
      refine ⟨N', ?_, h1, h2.cons x⟩
      rw [List.count_cons_self, List.replicate_succ, List.cons_append, ← e1]
    · have all : ∀ y ∈ x :: N, ψ y < ψ e := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        exacts [l, ((List.pairwise_cons.mp d).1 y hy).trans_lt l]
      refine ⟨x :: N, ?_, all, List.Sublist.refl _⟩
      rw [List.count_eq_zero.mpr fun m => lt_irrefl _ (all e m)]
      rfl

theorem rebuild (ψ : A → Ordinal.{u}) : ∀ E : List A, E.Pairwise (fun x y => ψ y < ψ x) → ∀ N : List A,
    N.Pairwise (fun x y => ψ y ≤ ψ x) → (∀ x ∈ N, x ∈ E) → E.flatMap (fun e => List.replicate (N.count e) e) = N
  | [], _, N, _, H => (List.eq_nil_iff_forall_not_mem.mpr fun x hx => absurd (H x hx) List.not_mem_nil).symm
  | e :: E, d, N, dN, H => by
    have d := List.pairwise_cons.mp d
    obtain ⟨N', e1, h1, h2⟩ := front ψ e N dN fun x hx => (List.mem_cons.mp (H x hx)).imp id (d.1 x)
    have ih := rebuild ψ E d.2 N' (dN.sublist h2) fun x hx => (List.mem_cons.mp (H x (h2.subset hx))).resolve_left
      fun c => lt_irrefl _ (c ▸ h1 x hx)
    rw [List.flatMap_cons]
    conv_rhs => rw [e1, ← ih]
    congr 1
    refine List.flatMap_congr fun x hx => ?_
    have ne : e ≠ x := fun c => lt_irrefl _ (c ▸ d.1 x hx)
    conv_lhs => rw [e1, List.count_append, List.count_replicate]
    simp [ne]

end

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- **Every tuple of points is given by a table.** -/
theorem exists_table (x : Fin n → (plus r h).Iter I) : ∃ T : List (Nm I × (Fin n → ℕ)), Tab T ∧ x = ptT r h T := by
  classical
  choose L hL using fun a => all_named r h (x a)
  let N : Fin n → Tm I := fun a => nrm (L a)
  have hN (a) := (nrm_iff _).mp (nrm_idem (L a))
  let S : Finset (Nm I) := Finset.univ.biUnion fun a => (N a).toFinset
  have hS {a : Fin n} {t : Nm I} (ht : t ∈ N a) : t ∈ S := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, List.mem_toFinset.mpr ht⟩
  have nS {t : Nm I} (ht : t ∈ S) : nf t = t := by
    obtain ⟨a, -, ht⟩ := Finset.mem_biUnion.mp ht
    exact (hN a).1 t (List.mem_toFinset.mp ht)
  let F := supp S.toList
  have oF {t : Nm I} (ht : t ∈ S) : Over F t := over_supp _ (Finset.mem_toList.mpr ht)
  obtain ⟨s, g⟩ := fine_nonempty r h F
  let O : Finset Ordinal.{u} := S.image (ex s)
  let l := O.sort (· ≥ ·)
  have ch : ∀ o ∈ O, ∃ t ∈ S, ex s t = o := fun o ho => Finset.mem_image.mp ho
  let back : Ordinal.{u} → Nm I := fun o => if ho : o ∈ O then (ch o ho).choose else (none, [])
  have b1 {o} (ho : o ∈ O) : back o ∈ S ∧ ex s (back o) = o := by
    simp only [back, ho, dif_pos]; exact (ch o ho).choose_spec
  have b2 {t} (ht : t ∈ S) : back (ex s t) = t := by
    obtain ⟨h1, h2⟩ := b1 (Finset.mem_image_of_mem (ex s) ht)
    have := ex_inj h g (oF h1) (oF ht) (by rw [nS h1, nS ht]; exact h2)
    rwa [nS h1, nS ht] at this
  let E := l.map back
  have hl {o} : o ∈ l ↔ o ∈ O := Finset.mem_sort _
  have dl : l.Pairwise (· > ·) := (Finset.sortedGT_sort O).pairwise
  have dE : E.Pairwise fun x y => ex s y < ex s x := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy l' => ?_) dl)
    rw [(b1 (hl.mp hx)).2, (b1 (hl.mp hy)).2]; exact l'
  have mE {t} (ht : t ∈ E) : t ∈ S := by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ht
    exact (b1 (hl.mp ho)).1
  let T : List (Nm I × (Fin n → ℕ)) := E.map fun e => (e, fun a => (N a).count e)
  refine ⟨T, ⟨fun x hx => ?_, ?_⟩, funext fun a => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact nS (mE he)
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy l' => ?_) dE)
    exact (ex_right h g _ _ (oF (mE hy)) (oF (mE hx))).mpr l'
  · have e1 : nmT T a = N a := by
      have := rebuild (ex s) E dE (N a) (List.Pairwise.imp_of_mem (fun {x y} hx hy l' =>
        ((ex_right h g).false (oF (hS hx)) (oF (hS hy))).mp l') (hN a).2) fun t ht =>
          List.mem_map.mpr ⟨ex s t, hl.mpr (Finset.mem_image_of_mem _ (hS ht)), b2 (hS ht)⟩
      unfold nmT
      rw [List.flatMap_map]
      exact this
    rw [ptT, e1, ← hL a]
    exact (pt_eq_iff r h _ _).mpr (nrm_idem _).symm

end

end LogicUnity.CrossRepo.MainMeasPat
