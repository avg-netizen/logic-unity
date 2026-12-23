import LogicUnity.CrossRepo.RoadCrossRootMainBenchMove
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumComp

/-!
# Patterns with movers whose least copy is forced

A pattern with movers (`MainMeasMov.Data`) has in general no least copy (`one_mover`). Here is a condition under which it has one.

`Gaps D e`: e is a list of exponents, one for each gap between neighbouring seeds. The gap before seed i+1 has the exponent 0, or it has an exponent one
larger than an earlier gap t, and the pattern shows why it must be so large: one mover moves a seed b ≤ t to the seed i and fixes the seed i+1. The seeds with
the gaps ω^(e i), beginning at 0, satisfy the inequalities of the movers.
`Closed D`: there is such a list. This is a finite condition (`Closed` looks at finitely many lists).

* `gap_ge`: in every copy the gap before seed i+1 is at least ω^(e i).
* `closed_least`: along every index order that carries a copy of a closed pattern the seeds `pl e i` are a copy, and it is the least one.
* `end_iff`: along which orders it is a copy.
-/

namespace LogicUnity.CrossRepo.MainMeasBoth
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm put ltG Right Down sm_put down_put ltG_iff pw_pos pw_absorb sm_lt)
open LogicUnity.CrossRepo.MainMeasMov

set_option autoImplicit false

universe u

/-! ### Sums of powers -/

/-- The comparison of numbers. -/
def nl (a b : ℕ) : Bool := decide (a < b)

/-- Terms before a larger one are dropped. -/
def lnorm (l : List ℕ) : List ℕ := l.foldr (put nl) []

/-- The comparison of the sums of powers with the exponents l and l'. -/
def leB (l l' : List ℕ) : Bool := !ltG nl (lnorm l') (lnorm l)

theorem right_nl {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) : Right nl φ fun _ => True := fun a b _ _ => by
  simp only [nl, decide_eq_true_eq, hφ.lt_iff_lt]

theorem lnorm_spec {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) (l : List ℕ) : sm φ (lnorm l) = sm φ l ∧ Down nl (lnorm l) := by
  induction l with
  | nil => exact ⟨rfl, List.Pairwise.nil⟩
  | cons a l ih =>
    have e : lnorm (a :: l) = put nl a (lnorm l) := rfl
    rw [e, sm_put (right_nl hφ) trivial fun _ _ => trivial, ih.1]
    exact ⟨rfl, down_put (right_nl hφ) trivial (fun _ _ => trivial) ih.2⟩

/-- **The comparison does not depend on the exponents**, only on their order. -/
theorem leB_iff {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) (l l' : List ℕ) : leB l l' = true ↔ sm φ l ≤ sm φ l' := by
  have := ltG_iff (right_nl hφ) (fun _ _ => trivial) (fun _ _ => trivial) (lnorm_spec hφ l').2 (lnorm_spec hφ l).2
  rw [(lnorm_spec hφ l').1, (lnorm_spec hφ l).1] at this
  rw [leB, ← not_lt, ← this]
  simp

theorem sm_app (φ : ℕ → Ordinal.{u}) : ∀ l l' : List ℕ, sm φ (l ++ l') = sm φ l + sm φ l'
  | [], _ => (zero_add _).symm
  | a :: l, l' => by rw [List.cons_append, sm, sm, sm_app φ l l', add_assoc]

theorem cast_strict : StrictMono (Nat.cast : ℕ → Ordinal.{u}) := Nat.strictMono_cast

/-! ### Gaps -/

/-- The gaps from i to j. -/
def seg (e : List ℕ) (i j : ℕ) : List ℕ := (e.take j).drop i

theorem take_seg (e : List ℕ) {i j : ℕ} (h : i ≤ j) : e.take j = e.take i ++ seg e i j := by
  have := List.take_append_drop i (e.take j)
  rw [List.take_take, min_eq_left h] at this
  exact this.symm

theorem seg_succ (e : List ℕ) {i j : ℕ} (h : i ≤ j) (hj : j < e.length) : seg e i (j+1) = seg e i j ++ [e.getD j 0] := by
  have h1 := take_seg e (h.trans (Nat.le_succ j))
  rw [List.take_succ_eq_append_getElem hj, take_seg e h, List.append_assoc, List.append_cancel_left_eq] at h1
  rw [← h1, List.getD_eq_getElem _ _ hj]

theorem seg_self (e : List ℕ) (i : ℕ) : seg e i i = [] := by simp [seg]

theorem mem_seg {e : List ℕ} {i j : ℕ} (hj : j ≤ e.length) {x : ℕ} : x ∈ seg e i j ↔ ∃ t, i ≤ t ∧ t < j ∧ e.getD t 0 = x := by
  induction j with
  | zero => simp [seg]
  | succ j ih =>
    by_cases h : i ≤ j
    · rw [seg_succ e h (by omega), List.mem_append, ih (by omega), List.mem_singleton]
      constructor
      · rintro (⟨t, h1, h2, h3⟩ | rfl)
        exacts [⟨t, h1, by omega, h3⟩, ⟨j, h, by omega, rfl⟩]
      · rintro ⟨t, h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
        exacts [.inl ⟨t, h1, h2, h3⟩, .inr h3.symm]
    · have : seg e i (j+1) = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [this]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨t, h1, h2, -⟩
      omega

/-- The place of seed i, if the exponents are read by φ. -/
noncomputable def plc (φ : ℕ → Ordinal.{u}) (e : List ℕ) (i : ℕ) : Ordinal.{u} := sm φ (e.take i)

/-- The place of seed i. -/
noncomputable abbrev pl (e : List ℕ) (i : ℕ) : Ordinal.{u} := plc Nat.cast e i

section
variable (φ : ℕ → Ordinal.{u}) (e : List ℕ)

theorem plc_seg {i j : ℕ} (h : i ≤ j) : plc φ e j = plc φ e i + sm φ (seg e i j) := by
  rw [plc, take_seg e h, sm_app]; rfl

theorem plc_sub {i j : ℕ} (h : i ≤ j) : plc φ e j - plc φ e i = sm φ (seg e i j) := by
  rw [plc_seg φ e h, Ordinal.add_sub_cancel]

theorem plc_succ {i : ℕ} (hi : i < e.length) : plc φ e (i+1) = plc φ e i + ω ^ φ (e.getD i 0) := by
  rw [plc_seg φ e (Nat.le_succ i), seg_succ e le_rfl hi, seg_self]
  simp [sm]

theorem plc_mono : Monotone (plc φ e) := fun i j h => by rw [plc_seg φ e h]; exact le_self_add

theorem plc_lt {i j : ℕ} (h : i < j) (hj : j ≤ e.length) : plc φ e i < plc φ e j := by
  refine lt_of_lt_of_le ?_ (plc_mono φ e (Nat.succ_le_of_lt h))
  rw [Nat.succ_eq_add_one, plc_succ φ e (by omega)]
  exact lt_add_of_pos_right _ (pw_pos _)

theorem plc_zero : plc φ e 0 = 0 := rfl
end

theorem pl_dl (e : List ℕ) (i : ℕ) : pl.{u} e i < ω ^ (ω : Ordinal.{u}) :=
  sm_lt (right_nl cast_strict) fun a _ => natCast_lt_omega0 a

/-! ### The condition -/

/-- e gives the gaps that the pattern forces, and the seeds with these gaps satisfy the inequalities. -/
def Gaps (D : Data) (e : List ℕ) : Prop :=
  e.length = D.1 - 1 ∧
  (∀ i < D.1 - 1, e.getD i 0 = 0 ∨ ∃ l ∈ D.2, (i+1, i+1) ∈ l ∧ ∃ t < i, e.getD i 0 = e.getD t 0 + 1 ∧ ∃ b < i, b ≤ t ∧ (b, i) ∈ l) ∧
  All D fun p q => p.1 < D.1 → p.2 < D.1 → q.1 < D.1 → q.2 < D.1 →
    p.1 ≤ p.2 ∧ (p.1 ≤ q.1 → leB (e.take p.2 ++ seg e p.1 q.1) (e.take q.2) = true)

/-- **Closed patterns with movers.** -/
def Closed (D : Data) : Prop := ∃ e ∈ box D.1 (D.1 - 1), Gaps D e

theorem Gaps.le {D : Data} {e : List ℕ} (g : Gaps D e) : ∀ i < D.1 - 1, e.getD i 0 ≤ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases g.2.1 i hi with z | ⟨l, -, -, t, ht, h, -⟩
    · omega
    · have := ih t ht (by omega)
      omega

theorem Gaps.closed {D : Data} {e : List ℕ} (g : Gaps D e) : Closed D := by
  refine ⟨e, mem_box.mpr ⟨g.1, fun x hx => ?_⟩, g⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := g.le i (by rw [← g.1]; exact hi)
  rw [List.getD_eq_getElem _ _ hi] at this
  have := g.1
  omega

/-- The condition in terms of places, with any increasing reading of the exponents. -/
theorem Gaps.pairs {D : Data} {e : List ℕ} (g : Gaps D e) {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) {a : {l // l ∈ D.2}} {i j i' j' : Fin D.1}
    (h : rel D a i j) (h' : rel D a i' j') : i ≤ j ∧ (i ≤ i' → plc φ e j + (plc φ e i' - plc φ e i) ≤ plc φ e j') := by
  obtain ⟨h1, h2⟩ := g.2.2 a.1 a.2 _ h _ h' i.2 j.2 i'.2 j'.2
  refine ⟨h1, fun l => ?_⟩
  have := (leB_iff hφ _ _).mp (h2 l)
  rwa [sm_app, ← plc_sub φ e (show (i : ℕ) ≤ i' from l)] at this

/-! ### The least copy -/

section
variable {α : Ordinal.{u}} {D : Data} {e : List ℕ} (g : Gaps D e) {τ : Fin D.1 → Iio α} (hτ : StrictMono τ) (E : Ext (rel D) τ)
include g hτ E

/-- **The pattern forces its gaps.** -/
theorem gap_ge : ∀ (i : ℕ) (hi : i + 1 < D.1),
    (τ ⟨i, by omega⟩ : Ordinal.{u}) + ω ^ (e.getD i 0 : Ordinal.{u}) ≤ τ ⟨i+1, hi⟩ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases g.2.1 i (by omega) with z | ⟨l, hl, h1, t, ht, h2, b, hb, bt, h3⟩
    · rw [z, Nat.cast_zero, opow_zero, ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (hτ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
    · have key := ((ext_iff hτ).mp E ⟨l, hl⟩ ⟨b, by omega⟩ ⟨i, by omega⟩ h3).2.2 ⟨i+1, hi⟩ ⟨i+1, hi⟩ h1 (Fin.mk_le_mk.mpr (by omega))
      have le : (τ ⟨b, by omega⟩ : Ordinal.{u}) ≤ τ ⟨i, by omega⟩ := hτ.monotone (Fin.mk_le_mk.mpr hb.le)
      have le' : (τ ⟨b, by omega⟩ : Ordinal.{u}) ≤ τ ⟨i+1, hi⟩ := hτ.monotone (Fin.mk_le_mk.mpr (by omega))
      have st : (τ ⟨b, by omega⟩ : Ordinal.{u}) + ω ^ (e.getD t 0 : Ordinal.{u}) ≤ τ ⟨i, by omega⟩ := by
        refine le_trans (add_le_add_left ?_ _) ((ih t ht (by omega)).trans ?_)
        · exact hτ.monotone (Fin.mk_le_mk.mpr bt)
        · exact hτ.monotone (Fin.mk_le_mk.mpr (by omega))
      refine le_trans (add_le_add_right ?_ _) key
      have c : ω ^ (e.getD t 0 : Ordinal.{u}) + ((τ ⟨i+1, hi⟩ : Ordinal.{u}) - τ ⟨b, by omega⟩) ≤ τ ⟨i+1, hi⟩ - τ ⟨b, by omega⟩ := by
        rw [← add_le_add_iff_left (τ ⟨b, by omega⟩ : Ordinal.{u}), ← add_assoc, Ordinal.add_sub_cancel_of_le le']
        exact (add_le_add_left st _).trans key
      have := add_le_right_iff_mul_omega0_le.mp c
      rwa [h2, Nat.cast_add, Nat.cast_one, opow_add, opow_one]

theorem seg_ge {i : ℕ} : ∀ {j : ℕ} (h : i ≤ j) (hj : j < D.1),
    (τ ⟨i, by omega⟩ : Ordinal.{u}) + sm Nat.cast (seg e i j) ≤ τ ⟨j, hj⟩ := by
  intro j h
  induction j, h using Nat.le_induction with
  | base => intro _; rw [seg_self, sm, add_zero]
  | succ j h ih =>
    intro hj
    rw [seg_succ e h (by have := g.1; omega), sm_app, ← add_assoc]
    refine le_trans (add_le_add_left (ih (by omega)) _) ?_
    have := gap_ge g hτ E j hj
    simpa [sm] using this

theorem pl_le (i : Fin D.1) : pl e i ≤ τ i := by
  have := seg_ge g hτ E (Nat.zero_le i.val) i.2
  exact (le_add_self : _ ≤ _ + _).trans this

/-- **A closed pattern has a least copy along every index order that carries a copy**, and its places do not depend on the order. -/
theorem closed_least : ∃ b : ∀ i : Fin D.1, pl e i < α, StrictMono (fun i : Fin D.1 => (⟨pl e i, b i⟩ : Iio α)) ∧
    Ext (rel D) (fun i : Fin D.1 => (⟨pl e i, b i⟩ : Iio α)) ∧ ∀ i : Fin D.1, (⟨pl e i, b i⟩ : Iio α) ≤ τ i := by
  have b : ∀ i : Fin D.1, pl e i < α := fun i => (pl_le g hτ E i).trans_lt (τ i).2
  have st : StrictMono fun i : Fin D.1 => (⟨pl e i, b i⟩ : Iio α) := fun i j l =>
    plc_lt _ e l (by have := g.1; omega)
  refine ⟨b, st, (ext_iff st).mpr fun a i j h => ?_, fun i => pl_le g hτ E i⟩
  have ij := (g.pairs cast_strict.{u} h h).1
  refine ⟨ij, ?_, fun i' j' h' l => (g.pairs cast_strict h h').2 l⟩
  have T := ((ext_iff hτ).mp E a i j h).2.1
  have s := seg_ge g hτ E (show i.val ≤ j.val from ij) j.2
  have c : sm Nat.cast (seg e i j) + (α - τ i) ≤ α - τ i := by
    rw [← add_le_add_iff_left (τ i : Ordinal.{u}), ← add_assoc, Ordinal.add_sub_cancel_of_le (τ i).2.le]
    exact (add_le_add_left s _).trans T
  have c := add_le_right_iff_mul_omega0_le.mp c
  have c : sm Nat.cast (seg e i j) + (α - pl e i) ≤ α - pl e i := by
    refine add_le_right_iff_mul_omega0_le.mpr (c.trans ?_)
    rw [Ordinal.sub_le]
    refine le_trans (Ordinal.add_sub_cancel_of_le (b i).le).ge (add_le_add_left (pl_le g hτ E i) _)
  change plc _ e j + (α - pl e i) ≤ α
  rw [plc_seg _ e (show i.val ≤ j.val from ij), add_assoc]
  exact (add_le_add_right c _).trans (Ordinal.add_sub_cancel_of_le (b i).le).le

end

/-! ### Along which orders -/

/-- **The end condition**, term by term. -/
theorem end_iff {α : Ordinal.{u}} {e : List ℕ} {i j : ℕ} (h : i ≤ j) (hj : j ≤ e.length) (b : pl e i < α) :
    pl e j + (α - pl e i) ≤ α ↔ ∀ t, i ≤ t → t < j → pl e i + ω ^ ((e.getD t 0 + 1 : ℕ) : Ordinal.{u}) ≤ α := by
  have e1 := Ordinal.add_sub_cancel_of_le b.le
  have c : pl e j + (α - pl e i) ≤ α ↔ sm Nat.cast (seg e i j) + (α - pl e i) ≤ α - pl e i := by
    conv_rhs => rw [← add_le_add_iff_left (pl e i), e1, ← add_assoc]
    rw [pl, plc_seg _ e h]
  have d (k : ℕ) : pl e i + ω ^ ((k + 1 : ℕ) : Ordinal.{u}) ≤ α ↔ ω ^ ((k + 1 : ℕ) : Ordinal.{u}) ≤ α - pl e i := by
    conv_rhs => rw [← add_le_add_iff_left (pl e i), e1]
  rw [c]
  simp only [d]
  constructor
  · intro H t h1 h2
    have m : ω ^ (e.getD t 0 : Ordinal.{u}) ≤ sm Nat.cast (seg e i j) := by
      have : ∀ l : List ℕ, ∀ x ∈ l, ω ^ (x : Ordinal.{u}) ≤ sm Nat.cast l := by
        intro l
        induction l with
        | nil => simp
        | cons y l ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          exacts [le_self_add, (ih x hx).trans le_add_self]
      exact this _ _ ((mem_seg hj).mpr ⟨t, h1, h2, rfl⟩)
    have := add_le_right_iff_mul_omega0_le.mp ((add_le_add_left m _).trans H)
    rwa [Nat.cast_add, Nat.cast_one, opow_add, opow_one]
  · intro H
    have : ∀ l : List ℕ, (∀ x ∈ l, ω ^ ((x + 1 : ℕ) : Ordinal.{u}) ≤ α - pl e i) → sm Nat.cast l + (α - pl e i) = α - pl e i := by
      intro l
      induction l with
      | nil => intro _; exact zero_add _
      | cons y l ih =>
        intro K
        rw [sm, add_assoc, ih fun x hx => K x (List.mem_cons_of_mem _ hx)]
        refine pw_absorb ((opow_lt_opow_iff_right one_lt_omega0).mpr ?_) (K y List.mem_cons_self)
        exact Nat.cast_lt.mpr (Nat.lt_succ_self y)
    refine (this _ fun x hx => ?_).le
    obtain ⟨t, h1, h2, rfl⟩ := (mem_seg hj).mp hx
    exact H t h1 h2

/-- **Along which index orders a closed pattern occurs.** -/
theorem closed_along {α : Ordinal.{u}} {D : Data} {e : List ℕ} (g : Gaps D e) : Along α (rel D) ↔
    (∀ i : Fin D.1, pl e i < α) ∧ ∀ a i j, rel D a i j → ∀ t, i.val ≤ t → t < j.val →
      pl e i + ω ^ ((e.getD t 0 + 1 : ℕ) : Ordinal.{u}) ≤ α := by
  have len := g.1
  constructor
  · rintro ⟨τ, hτ, E⟩
    obtain ⟨b, st, E', -⟩ := closed_least g hτ E
    refine ⟨b, fun a i j h => ?_⟩
    obtain ⟨h1, h2, -⟩ := (ext_iff st).mp E' a i j h
    exact (end_iff h1 (by omega) (b i)).mp h2
  · rintro ⟨b, H⟩
    have st : StrictMono fun i : Fin D.1 => (⟨pl e i, b i⟩ : Iio α) := fun i j l => plc_lt _ e l (by omega)
    refine ⟨_, st, (ext_iff st).mpr fun a i j h => ?_⟩
    have ij := (g.pairs cast_strict.{u} h h).1
    exact ⟨ij, (end_iff ij (by omega) (b i)).mpr (H a i j h), fun i' j' h' l => (g.pairs cast_strict h h').2 l⟩

/-- A closed pattern occurs along ω^ω and above. -/
theorem closed_high {α : Ordinal.{u}} (h : ω ^ (ω : Ordinal.{u}) ≤ α) {D : Data} (c : Closed D) : Along α (rel D) := by
  obtain ⟨e, -, g⟩ := c
  refine (closed_along g).mpr ⟨fun i => (pl_dl e i).trans_le h, fun a i j _ t _ _ => le_trans (le_of_lt ?_) h⟩
  exact isPrincipal_add_omega0_opow _ (pl_dl e i) ((opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _))

end LogicUnity.CrossRepo.MainMeasBoth
