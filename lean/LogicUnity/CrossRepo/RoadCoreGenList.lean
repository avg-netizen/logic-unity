import LogicUnity.CrossRepo.RoadCoreGenInit
import LogicUnity.CrossRepo.RoadFreeExtMain

/-!
# Ordinals as sums of lists of indecomposables

The points of `RoadFree.Str` are non-increasing lists over a linear order of indecomposables. Here the order is that of the ordinals: `nf x` is the
list of the terms of `x`, `lift φ` the extension by sums of a map `φ` of the indecomposables. `strOf S H` is the structure of the relations `S` on the
indecomposables of a set `H`.
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore
open RoadFree (Pt Str Laws Tm Rea Ref1 Ref2 Refl2 Bel Cop ev il ir single_lt_single map_lt_on map_le_on pt_single single_le_cons lt_single)

variable {S T : Rows} {H : Set O} {X Y Z : Finset O} {a b x y : O} {h φ : O → O} {l l' : List O} {n : ℕ}

abbrev IS : Set O := {x | Ind x}

/-! ### Sums of lists -/

lemma sum_lt_ind (ha : Ind a) : ∀ l : List O, (∀ e ∈ l, e < a) → l.sum < a
  | [], _ => by simpa using pos_iff_ne_zero.2 ha.1
  | e :: l, hl => by
    rw [List.sum_cons]
    exact ha.2 (hl e (by simp)) (sum_lt_ind ha l fun t ht => hl t (by simp [ht]))

lemma le_sum {e : O} : ∀ l : List O, e ∈ l → e ≤ l.sum
  | [], h => by simp at h
  | d :: l, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_self_add
    · exact (le_sum l h).trans le_add_self

lemma pt_cons {E : Set O} {e : O} : Pt E (e :: l) ↔ e ∈ E ∧ (∀ t ∈ l, t ≤ e) ∧ Pt E l := by
  constructor
  · intro h
    have := List.pairwise_cons.1 h.2
    exact ⟨h.1 e (by simp), this.1, fun t ht => h.1 t (by simp [ht]), this.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t ht => ?_, List.pairwise_cons.2 ⟨h2, h3.2⟩⟩
    rcases List.mem_cons.1 ht with rfl | ht
    exacts [h1, h3.1 t ht]

lemma sum_lt_sum : ∀ {l l' : List O}, Pt IS l → Pt IS l' → l < l' → l.sum < l'.sum
  | l, [], _, _, h => absurd h (List.not_lt_nil _)
  | [], b :: l', _, h2, _ => by
    rw [List.sum_cons]; exact (pos_iff_ne_zero.2 (pt_cons.1 h2).1.1).trans_le le_self_add
  | a :: l, b :: l', h1, h2, h => by
    have p1 := pt_cons.1 h1
    have p2 := pt_cons.1 h2
    rcases List.cons_lt_cons_iff.1 h with h | ⟨rfl, h'⟩
    · refine (sum_lt_ind p2.1 (a :: l) fun e he => ?_).trans_le (by rw [List.sum_cons]; exact le_self_add)
      rcases List.mem_cons.1 he with rfl | he
      exacts [h, (p1.2.1 e he).trans_lt h]
    · rw [List.sum_cons, List.sum_cons]
      exact add_lt_add_right (sum_lt_sum p1.2.2 p2.2.2 h') _

lemma sum_lt_iff (h1 : Pt IS l) (h2 : Pt IS l') : l.sum < l'.sum ↔ l < l' := by
  refine ⟨fun h => ?_, sum_lt_sum h1 h2⟩
  by_contra no
  rcases (not_lt.1 no).eq_or_lt with rfl | h'
  · exact h.false
  · exact h.not_gt (sum_lt_sum h2 h1 h')

lemma sum_inj (h1 : Pt IS l) (h2 : Pt IS l') (e : l.sum = l'.sum) : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  · exact absurd e (sum_lt_sum h1 h2 h).ne
  · exact h
  · exact absurd e (sum_lt_sum h2 h1 h).ne'

/-- The list of a sum; the same terms are left out for every `φ`. -/
lemma add_list {D : Set O} (hD : ∀ e ∈ D, Ind e) : ∀ l l' : List O, Pt D l → Pt D l' → ∃ k, Pt D (k ++ l') ∧ (∀ e ∈ k, e ∈ l) ∧
    ∀ φ : O → O, (∀ e ∈ D, Ind (φ e)) → (∀ e ∈ D, ∀ d ∈ D, e < d → φ e < φ d) → ((k ++ l').map φ).sum = (l.map φ).sum + (l'.map φ).sum
  | [], l', _, h2 => ⟨[], by simpa using h2, by simp, by simp⟩
  | a :: l, l', h1, h2 => by
    have p := pt_cons.1 h1
    obtain ⟨k, k1, k2, k3⟩ := add_list hD l l' p.2.2 h2
    rcases e : k ++ l' with _ | ⟨b, t⟩
    · refine ⟨[a], ?_, by simp, fun φ i m => ?_⟩
      · obtain rfl : l' = [] := (List.append_eq_nil_iff.1 e).2
        simpa using pt_single.2 p.1
      · have := k3 φ i m
        obtain rfl : l' = [] := (List.append_eq_nil_iff.1 e).2
        rw [e] at this
        simp only [List.map_nil, List.sum_nil, add_zero] at this
        simp [← this]
    · rw [e] at k1 k3
      have q := pt_cons.1 k1
      by_cases ab : a < b
      · refine ⟨k, by rw [e]; exact k1, fun t ht => by simp [k2 t ht], fun φ i m => ?_⟩
        have := k3 φ i m
        rw [List.map_cons, List.sum_cons (a := φ a), add_assoc, ← this, e, List.map_cons, List.sum_cons, ← add_assoc,
          (i b q.1).absorb (m a p.1 b q.1 ab)]
      · refine ⟨a :: k, ?_, ?_, fun φ i m => ?_⟩
        · rw [List.cons_append, e]
          refine pt_cons.2 ⟨p.1, fun t ht => ?_, k1⟩
          rcases List.mem_cons.1 ht with rfl | ht
          · exact not_lt.1 ab
          · exact (q.2.1 t ht).trans (not_lt.1 ab)
        · intro t ht
          rcases List.mem_cons.1 ht with rfl | ht
          · simp
          · simp [k2 t ht]
        · rw [List.cons_append, List.map_cons, List.sum_cons, e, k3 φ i m, List.map_cons, List.sum_cons, add_assoc]

/-! ### The list of the terms -/

lemma exists_nf {Z : Set O} (hZ : AddClosed Z) : ∀ x ∈ Z, ∃ l, Pt {e | e ∈ Z ∧ Ind e} l ∧ l.sum = x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx
    by_cases h0 : x = 0
    · exact ⟨[], by simp [Pt], by simp [h0]⟩
    by_cases hi : Ind x
    · exact ⟨[x], pt_single.2 ⟨hx, hi⟩, by simp⟩
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := hZ x hx (split h0 hi)
    obtain ⟨l, h1, h2⟩ := ih a l1 ha
    obtain ⟨l', h3, h4⟩ := ih b l2 hb
    obtain ⟨k, k1, -, k3⟩ := add_list (fun e he => he.2) l l' h1 h3
    have := k3 id (fun e he => he.2) fun _ _ _ _ h => h
    simp only [List.map_id] at this
    exact ⟨_, k1, by rw [this, h2, h4, e]⟩

lemma closed_univ : AddClosed (Set.univ : Set O) := fun _ _ ⟨a, b, h⟩ => ⟨a, trivial, b, trivial, h⟩

/-- The list of the terms of `x`. -/
noncomputable def nf (x : O) : List O := (exists_nf closed_univ x trivial).choose

lemma nf_pt (x : O) : Pt IS (nf x) := (exists_nf closed_univ x trivial).choose_spec.1.mono fun _ h => h.2
lemma nf_sum (x : O) : (nf x).sum = x := (exists_nf closed_univ x trivial).choose_spec.2
lemma nf_eq (h : Pt IS l) : nf l.sum = l := sum_inj (nf_pt _) h (nf_sum _)
lemma nf_ind (h : Ind x) : nf x = [x] := by
  have := nf_eq (pt_single.2 (show x ∈ IS from h)); simpa using this
lemma nf_zero : nf 0 = [] := by
  have := nf_eq (l := []) (by simp [Pt]); simpa using this
lemma nf_lt_iff : nf x < nf y ↔ x < y := by rw [← sum_lt_iff (nf_pt x) (nf_pt y), nf_sum, nf_sum]
lemma nf_le {e : O} (he : e ∈ nf x) : e ≤ x := (le_sum _ he).trans_eq (nf_sum x)

lemma nf_mem {Z : Set O} (hZ : AddClosed Z) (hx : x ∈ Z) : ∀ e ∈ nf x, e ∈ Z := by
  obtain ⟨l, h1, h2⟩ := exists_nf hZ x hx
  have := nf_eq (h1.mono fun _ h => h.2)
  rw [h2] at this; rw [this]
  exact fun e he => (h1.1 e he).1

lemma nf_add (x y : O) : ∃ k, nf (x + y) = k ++ nf y ∧ ∀ e ∈ k, e ∈ nf x := by
  obtain ⟨k, k1, k2, k3⟩ := add_list (fun e he => he) (nf x) (nf y) (nf_pt x) (nf_pt y)
  have := k3 id (fun e he => he) fun _ _ _ _ h => h
  simp only [List.map_id, nf_sum] at this
  exact ⟨k, by rw [← this]; exact nf_eq k1, k2⟩

/-! ### Extension by sums -/

/-- The extension of `φ` by sums. -/
noncomputable def lift (φ : O → O) (x : O) : O := ((nf x).map φ).sum

lemma lift_ind (h : Ind x) : lift φ x = φ x := by simp [lift, nf_ind h]

lemma lift_congr {ψ : O → O} (h : ∀ e ∈ nf x, φ e = ψ e) : lift φ x = lift ψ x := by
  unfold lift; rw [List.map_congr_left h]

/-- `φ` maps the indecomposables in `D` to indecomposables and keeps the order. -/
def Good₁ (D : Set O) (φ : O → O) : Prop := (∀ e ∈ D, Ind e ∧ Ind (φ e)) ∧ ∀ e ∈ D, ∀ d ∈ D, e < d → φ e < φ d

lemma lift_add {D : Set O} (g : Good₁ D φ) (hx : ∀ e ∈ nf x, e ∈ D) (hy : ∀ e ∈ nf y, e ∈ D) : lift φ (x + y) = lift φ x + lift φ y := by
  have hD : ∀ e ∈ D, Ind e := fun e he => (g.1 e he).1
  obtain ⟨k, k1, k2, k3⟩ := add_list hD (nf x) (nf y) ⟨hx, (nf_pt x).2⟩ ⟨hy, (nf_pt y).2⟩
  have e1 := k3 id hD fun _ _ _ _ h => h
  simp only [List.map_id, nf_sum] at e1
  have e2 := nf_eq (k1.mono hD)
  rw [e1] at e2
  unfold lift
  rw [e2, k3 φ (fun e he => (g.1 e he).2) g.2]

lemma lift_lt {D : Set O} (g : Good₁ D φ) (hx : ∀ e ∈ nf x, e ∈ D) (hy : ∀ e ∈ nf y, e ∈ D) (l : x < y) : lift φ x < lift φ y := by
  have m : ∀ {z}, (∀ e ∈ nf z, e ∈ D) → Pt IS ((nf z).map φ) := fun {z} hz =>
    Pt.map (E := D) (E' := IS) ⟨hz, (nf_pt z).2⟩ g.2 fun e he => (g.1 e he).2
  exact sum_lt_sum (m hx) (m hy) (map_lt_on g.2 hx hy (nf_lt_iff.2 l))

lemma nf_lift {D : Set O} (g : Good₁ D φ) (hx : ∀ e ∈ nf x, e ∈ D) : nf (lift φ x) = (nf x).map φ :=
  nf_eq (Pt.map (E := D) (E' := IS) ⟨hx, (nf_pt x).2⟩ g.2 fun e he => (g.1 e he).2)

/-- The extension by sums is a covering, as far as order and sums go. -/
lemma lift_acov (hZ : AddClosed (Z : Set O)) (g : Good₁ {e | e ∈ Z ∧ Ind e} φ) : ACov S 0 Z (lift φ) := by
  have m : ∀ x ∈ Z, ∀ e ∈ nf x, e ∈ {e | e ∈ Z ∧ Ind e} := fun x hx e he => ⟨nf_mem hZ hx e he, (nf_pt x).1 e he⟩
  refine ⟨fun x hx y hy l => lift_lt g (m x hx) (m y hy) l, fun _ => by simp [lift, nf_zero], ?_, ?_, fun _ _ _ _ k k1 k2 => by omega⟩
  · rintro x hx y hy z _ rfl
    exact (lift_add g (m x hx) (m y hy)).symm
  · intro x hx i
    rw [lift_ind i]; exact (g.1 x ⟨hx, i⟩).2

lemma good_of_acov (c : ACov S n Z h) : Good₁ {e | e ∈ Z ∧ Ind e} h :=
  ⟨fun e he => ⟨he.2, c.ind e he.1 he.2⟩, fun e he d hd => c.mono e he.1 d hd.1⟩

/-- A covering is the extension of its values on the indecomposables. -/
lemma acov_lift (hZ : AddClosed (Z : Set O)) (c : ACov S n Z h) : ∀ x ∈ Z, h x = lift h x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx
    by_cases h0 : x = 0
    · subst h0; rw [c.zero hx]; simp [lift, nf_zero]
    by_cases hi : Ind x
    · rw [lift_ind hi]
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := hZ x hx (split h0 hi)
    have m : ∀ x ∈ Z, ∀ e ∈ nf x, e ∈ {e | e ∈ Z ∧ Ind e} := fun x hx e he => ⟨nf_mem hZ hx e he, (nf_pt x).1 e he⟩
    rw [← c.add a ha b hb x hx e, ← e, lift_add (good_of_acov c) (m a ha) (m b hb), ← ih a l1 ha, ← ih b l2 hb]

/-! ### Finite closed sets from lists -/

/-- The terms of a list and the sums of its ends. -/
noncomputable def cls : List O → Finset O
  | [] => {0}
  | a :: l => insert (a + l.sum) (insert a (cls l))

lemma sum_mem_cls : ∀ l : List O, l.sum ∈ cls l
  | [] => by simp [cls]
  | a :: l => by simp [cls]

lemma mem_cls {e : O} : ∀ {l : List O}, e ∈ l → e ∈ cls l
  | [], h => by simp at h
  | a :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [cls]
    · simp [cls, mem_cls h]

lemma cls_closed : ∀ {l : List O}, Pt IS l → AddClosed (cls l : Set O)
  | [], _ => by
    intro x hx d
    obtain ⟨a, _, ha, -⟩ := d
    rw [show x = 0 by simpa [cls] using hx] at ha
    exact absurd ha not_lt_zero
  | a :: l, h => by
    have p := pt_cons.1 h
    intro x hx d
    have hx := Finset.mem_coe.1 hx
    rw [cls, Finset.mem_insert, Finset.mem_insert] at hx
    have old : x ∈ cls l → ∃ c ∈ (cls (a :: l) : Set O), ∃ d ∈ (cls (a :: l) : Set O), c < x ∧ d < x ∧ c + d = x := fun hx => by
      obtain ⟨c, hc, e, he, r⟩ := cls_closed p.2.2 x hx d
      exact ⟨c, by simpa [cls] using .inr (.inr hc), e, by simpa [cls] using .inr (.inr he), r⟩
    have ia : ¬ ∃ c d, c < a ∧ d < a ∧ c + d = a := fun ⟨c, d, h1, h2, h3⟩ => Ind.not_split p.1 h1 h2 h3
    rcases hx with rfl | rfl | hx
    · rcases (le_self_add : a ≤ a + l.sum).lt_or_eq with l1 | e
      · rcases (le_add_self : l.sum ≤ a + l.sum).lt_or_eq with l2 | e
        · exact ⟨a, by simp [cls], l.sum, by simpa [cls] using .inr (.inr (sum_mem_cls l)), l1, l2, rfl⟩
        · exact old (e ▸ sum_mem_cls l)
      · rw [← e] at d; exact (ia d).elim
    · exact (ia d).elim
    · exact old hx

/-- Each point of `cls l` has its terms in `l` and is at most `l.sum`. -/
lemma cls_nf : ∀ {l : List O}, Pt IS l → ∀ x ∈ cls l, (∀ e ∈ nf x, e ∈ l) ∧ x ≤ l.sum
  | [], _, x, hx => by
    rw [show x = 0 by simpa [cls] using hx]; simp [nf_zero]
  | a :: l, h, x, hx => by
    have p := pt_cons.1 h
    rw [cls, Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · have := nf_eq h
      rw [List.sum_cons] at this
      exact ⟨by rw [this]; exact fun e he => he, by simp⟩
    · rw [nf_ind p.1]; exact ⟨by simp, by simp⟩
    · have := cls_nf p.2.2 x hx
      exact ⟨fun e he => by simp [this.1 e he], this.2.trans (by rw [List.sum_cons]; exact le_add_self)⟩

lemma biUnion_closed {κ : Type*} {s : Finset κ} {f : κ → Finset O} (hf : ∀ i ∈ s, AddClosed (f i : Set O)) : AddClosed (s.biUnion f : Set O) := by
  intro x hx d
  obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
  obtain ⟨a, ha, b, hb, r⟩ := hf i hi x hx d
  exact ⟨a, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, ha⟩), b, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, hb⟩), r⟩

/-! ### The structure on a set of ordinals -/

/-- The relations `S` on the indecomposables of `H`, with sums as targets. -/
def strOf (S : Rows) (H : Set O) : Str O where
  E := {x | x ∈ H ∧ Ind x}
  R1 x l := (x ∈ H ∧ Ind x) ∧ Pt {x | x ∈ H ∧ Ind x} l ∧ [x] < l ∧ S 1 x l.sum
  R2 x y := (x ∈ H ∧ Ind x) ∧ (y ∈ H ∧ Ind y) ∧ x < y ∧ S 2 x y
  G := ∅

lemma single_lt_sum (hx : Ind x) (hl : Pt IS l) : [x] < l ↔ x < l.sum := by
  rw [← sum_lt_iff (pt_single.2 (show x ∈ IS from hx)) hl]; simp

theorem strOf_laws (hS : presents (· ≤ 2) true S) (H : Set O) : Laws (strOf S H) := by
  have pi : ∀ {l}, Pt {x | x ∈ H ∧ Ind x} l → Pt IS l := fun h => h.mono fun _ h => h.2
  have hS1 : ∀ {x y}, S 2 x y → S 1 x y := presented_row_down hS (by norm_num) (by norm_num) one_le_two
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l t ⟨h1, h2, h3, h4⟩ hl hx hlt
    refine ⟨h1, hl, hx, rowOne_between hS (by norm_num) ((single_lt_sum h1.2 (pi hl)).1 hx).le ?_ h4⟩
    rcases hlt.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (sum_lt_sum (pi hl) (pi h2) hlt).le
  · rintro x y ⟨h1, h2, h3, h4⟩
    exact ⟨h1, pt_single.2 h2, single_lt_single.2 h3, by simpa using hS1 h4⟩
  · rintro x y l ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩
    exact ⟨h1, h6, h3.trans h7, presented_row_trans hS (by norm_num) (by simpa using h4) h8⟩
  · rintro x y z ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩
    exact ⟨h1, h6, h3.trans h7, presented_row_trans hS le_rfl h4 h8⟩
  · rintro x y z ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩ hxy
    exact ⟨h1, h5, hxy, row_respects_previous hS (by norm_num) (by norm_num) hxy.le h4 (by simpa using h8)⟩

/-! ### Sets of ordinals with all terms in a set of indecomposables -/

/-- The sums over `I`. -/
def SumsOf (I : Set O) : Set O := {x | ∀ e ∈ nf x, e ∈ I}

lemma tail_lt : ∀ {a : O} {l : List O}, Pt IS (a :: l) → l < a :: l
  | _, [], _ => List.nil_lt_cons _ _
  | a, b :: l, h => by
    have p := pt_cons.1 h
    rcases (p.2.1 b (by simp)).lt_or_eq with h | h
    · exact List.cons_lt_cons_iff.2 (.inl h)
    · exact List.cons_lt_cons_iff.2 (.inr ⟨h, tail_lt p.2.2⟩)

theorem sums_cl {I : Set O} (hI : ∀ e ∈ I, Ind e) : Cl (SumsOf I) := by
  refine ⟨by simp [SumsOf, nf_zero], fun x hx y hy e he => ?_, fun x hx d hd e he => ?_, fun x hx x0 xi => ?_⟩
  · obtain ⟨k, k1, k2⟩ := nf_add x y
    rw [k1] at he
    exact (List.mem_append.1 he).elim (fun h => hx e (k2 e h)) (hy e)
  · obtain ⟨k, k1, k2⟩ := nf_add x d
    exact hd e (by rw [k1]; exact List.mem_append_right _ he)
  · have e := nf_sum x
    have p := nf_pt x
    rcases q : nf x with _ | ⟨a, l⟩
    · rw [q] at e; exact absurd (by simpa using e.symm) x0
    rw [q] at e p
    have p := pt_cons.1 p
    rw [List.sum_cons] at e
    have hx' : ∀ e ∈ a :: l, e ∈ I := fun e he => hx e (by rw [q]; exact he)
    refine ⟨a, by intro e he; rw [nf_ind p.1] at he; exact hx' e (by simp_all), l.sum,
      by intro e he; rw [nf_eq p.2.2] at he; exact hx' e (by simp [he]), ?_, ?_, e⟩
    · refine lt_of_le_of_ne (by rw [← e]; exact le_self_add) ?_
      rintro rfl; exact xi p.1
    · have := tail_lt (pt_cons.2 p)
      have := sum_lt_sum p.2.2 (pt_cons.2 p) this
      rwa [List.sum_cons, e] at this

lemma Cl.closed (c : Cl H) : AddClosed H := fun x hx ⟨p, q, l1, l2, e⟩ => by
  have x0 : x ≠ 0 := by rintro rfl; exact not_lt_zero l1
  obtain ⟨p', hp, q', hq, r⟩ := c.spl x hx x0 fun i => Ind.not_split i l1 l2 e
  exact ⟨p', hp, q', hq, r⟩

lemma Cl.sum (c : Cl H) : ∀ l : List O, (∀ e ∈ l, e ∈ H) → l.sum ∈ H
  | [], _ => by simpa using c.zero
  | a :: l, h => by
    rw [List.sum_cons]; exact c.add _ (h a (by simp)) _ (c.sum l fun e he => h e (by simp [he]))

/-- A reflecting set is the set of the sums of its indecomposables. -/
lemma Cl.eq_sums (c : Cl H) : H = SumsOf {x | x ∈ H ∧ Ind x} := by
  ext x
  refine ⟨fun hx e he => ⟨nf_mem c.closed hx e he, (nf_pt x).1 e he⟩, fun hx => ?_⟩
  rw [← nf_sum x]; exact c.sum _ fun e he => (hx e he).1

#print axioms sums_cl
#print axioms acov_lift

end LogicUnity.CrossRepo.RoadCoreGen
