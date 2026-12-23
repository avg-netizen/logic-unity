import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinGap

/-!
# The club filter decides the relations of order, addition and multiplication

`Su E`: the pairs of finite sums Σ ω^a, Σ ω^a' with (a, a') in the relation E on ordinals. If E keeps the order, so does `Su E` (`Su.op`); it is closed under sums, and
under products if E is closed under sums (`Su.mul`). So a finite map between ordinals that keeps the order acts on the ordinals ω^(ω^f₁ + …) + … , and it keeps order,
sums and products of these.
* `Eqv k s s'`: the tuples s, s' are related by such a map with gaps that are similar for ω^k.
* `mulDecided`: the relations on θ that respect `Eqv k` for some k are a family that the club filter decides. It contains the order and the graphs of addition and of
  multiplication (`mul_mem`), so all that is definable from them in first-order logic.
* `times r h`: the structure with the club filter as its measure. No large cardinal is needed.
-/

namespace LogicUnity.CrossRepo.MainMeasFin
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (sn sn_comp Measured Decided club mem_club club_neBot Common)
open LogicUnity.CrossRepo.MainMeasSum (opow_lt club_fix sn_last sn_cast)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false

universe u

/-! ### Finite sums of powers -/

/-- Pairs of ordinals. -/
abbrev P2 := Ordinal.{u} × Ordinal.{u}

/-- The sum of the powers. -/
noncomputable def sm (φ : P2.{u} → Ordinal.{u}) (l : List P2.{u}) : Ordinal.{u} := (l.map fun q => ω ^ φ q).sum

theorem sm_nil (φ : P2.{u} → Ordinal.{u}) : sm φ [] = 0 := rfl
theorem sm_cons (φ : P2.{u} → Ordinal.{u}) (a : P2.{u}) (l : List P2.{u}) : sm φ (a :: l) = ω ^ φ a + sm φ l := rfl
theorem sm_append (φ : P2.{u} → Ordinal.{u}) (l m : List P2.{u}) : sm φ (l ++ m) = sm φ l + sm φ m := by
  unfold sm; rw [List.map_append, List.sum_append]

theorem sm_lt {φ : P2.{u} → Ordinal.{u}} {c : Ordinal.{u}} {l : List P2.{u}} (H : ∀ q ∈ l, φ q < c) : sm φ l < ω ^ c := by
  induction l with
  | nil => exact opow_pos _ omega0_pos
  | cons a l ih =>
    exact isPrincipal_add_omega0_opow c ((opow_lt_opow_iff_right one_lt_omega0).mpr (H a List.mem_cons_self))
      (ih fun q hq => H q (List.mem_cons_of_mem _ hq))

/-- The relation keeps the order. -/
def Op (E : Set P2.{u}) : Prop := ∀ y ∈ E, ∀ z ∈ E, y.1 < z.1 ↔ y.2 < z.2

/-- The pairs of sums. -/
def Su (E : Set P2.{u}) : Set P2.{u} := {p | ∃ l : List P2.{u}, (∀ q ∈ l, q ∈ E) ∧ p = (sm Prod.fst l, sm Prod.snd l)}

variable {E F : Set P2.{u}}

theorem Op.eq (H : Op E) {y z : P2.{u}} (hy : y ∈ E) (hz : z ∈ E) : y.1 = z.1 ↔ y.2 = z.2 := by
  rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, H y hy z hz, H z hz y hy]

theorem Op.le (H : Op E) {y z : P2.{u}} (hy : y ∈ E) (hz : z ∈ E) : y.1 ≤ z.1 ↔ y.2 ≤ z.2 := by
  rw [← not_lt, ← not_lt, H z hz y hy]

theorem Su.mono (s : E ⊆ F) : Su E ⊆ Su F := fun _ ⟨l, h, e⟩ => ⟨l, fun q hq => s (h q hq), e⟩

theorem Su.zero : ((0, 0) : P2.{u}) ∈ Su E := ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩

theorem Su.pow {q : P2.{u}} (h : q ∈ E) : ((ω ^ q.1, ω ^ q.2) : P2.{u}) ∈ Su E :=
  ⟨[q], fun p hp => by rw [List.mem_singleton.mp hp]; exact h, by simp only [sm_cons, sm_nil, add_zero]⟩

theorem Su.add {p q : P2.{u}} (hp : p ∈ Su E) (hq : q ∈ Su E) : ((p.1 + q.1, p.2 + q.2) : P2.{u}) ∈ Su E := by
  obtain ⟨l, hl, rfl⟩ := hp
  obtain ⟨m, hm, rfl⟩ := hq
  refine ⟨l ++ m, fun q hq => ?_, by rw [sm_append, sm_append]⟩
  rcases List.mem_append.mp hq with h | h
  exacts [hl q h, hm q h]

/-- **The sum in decreasing order.** -/
theorem Op.sort (H : Op E) : ∀ {l : List P2.{u}}, (∀ q ∈ l, q ∈ E) →
    ∃ m : List P2.{u}, (∀ q ∈ m, q ∈ E) ∧ m.Pairwise (fun y z => z.1 ≤ y.1) ∧ sm Prod.fst m = sm Prod.fst l ∧ sm Prod.snd m = sm Prod.snd l
  | [], _ => ⟨[], fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, rfl, rfl⟩
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    obtain ⟨m, h1, h2, e1, e2⟩ := H.sort (l := l) fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [sm_cons, sm_cons, ← e1, ← e2]
    cases m with
    | nil => exact ⟨[a], fun q hq => by rw [List.mem_singleton.mp hq]; exact ha, List.pairwise_singleton _ _, rfl, rfl⟩
    | cons b m =>
      have hb := h1 b List.mem_cons_self
      rcases lt_or_ge a.1 b.1 with c | c
      · have c' := (H a ha b hb).mp c
        have ab {x y r : Ordinal.{u}} (l : x < y) : ω ^ x + (ω ^ y + r) = ω ^ y + r := by
          rw [← add_assoc, (isPrincipal_add_omega0_opow y).add_eq_right_of_le ((opow_lt_opow_iff_right one_lt_omega0).mpr l) le_rfl]
        exact ⟨b :: m, h1, h2, by rw [sm_cons, ab c], by rw [sm_cons, ab c']⟩
      · refine ⟨a :: b :: m, fun q hq => ?_, List.pairwise_cons.mpr ⟨fun q hq => ?_, h2⟩, rfl, rfl⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          exacts [ha, h1 q hq]
        · rcases List.mem_cons.mp hq with rfl | hq
          exacts [c, ((List.pairwise_cons.mp h2).1 q hq).trans c]

theorem sm_cons_lt {φ : P2.{u} → Ordinal.{u}} {a b : P2.{u}} {l m : List P2.{u}} (h : ∀ q ∈ l, φ q ≤ φ a) (c : φ a < φ b) :
    sm φ (a :: l) < sm φ (b :: m) := by
  refine (sm_lt fun q hq => ?_).trans_le (le_self_add : ω ^ φ b ≤ _)
  rcases List.mem_cons.mp hq with rfl | hq
  exacts [c, (h q hq).trans_lt c]

/-- **Order of sums.** -/
theorem Op.sorted_lt (H : Op E) : ∀ {l m : List P2.{u}}, (∀ q ∈ l, q ∈ E) → (∀ q ∈ m, q ∈ E) → l.Pairwise (fun y z => z.1 ≤ y.1) →
    m.Pairwise (fun y z => z.1 ≤ y.1) → (sm Prod.fst l < sm Prod.fst m ↔ sm Prod.snd l < sm Prod.snd m)
  | [], [], _, _, _, _ => by simp only [sm_nil]
  | [], b :: m, _, _, _, _ => by
    have p (φ : P2.{u} → Ordinal.{u}) : sm φ [] < sm φ (b :: m) := (opow_pos _ omega0_pos).trans_le (le_self_add : ω ^ φ b ≤ _)
    exact iff_of_true (p _) (p _)
  | a :: l, [], _, _, _, _ => by simp only [sm_nil, not_lt_zero]
  | a :: l, b :: m, hl, hm, sl, s' => by
    have ha := hl a List.mem_cons_self
    have hb := hm b List.mem_cons_self
    obtain ⟨s1, s2⟩ := List.pairwise_cons.mp sl
    obtain ⟨t1, t2⟩ := List.pairwise_cons.mp s'
    have s1' : ∀ q ∈ l, q.2 ≤ a.2 := fun q hq => (H.le (hl q (List.mem_cons_of_mem _ hq)) ha).mp (s1 q hq)
    have t1' : ∀ q ∈ m, q.2 ≤ b.2 := fun q hq => (H.le (hm q (List.mem_cons_of_mem _ hq)) hb).mp (t1 q hq)
    rcases lt_trichotomy a.1 b.1 with c | c | c
    · exact iff_of_true (sm_cons_lt s1 c) (sm_cons_lt s1' ((H a ha b hb).mp c))
    · have c' := (H.eq ha hb).mp c
      rw [sm_cons, sm_cons, sm_cons, sm_cons, c, c', add_lt_add_iff_left, add_lt_add_iff_left]
      exact H.sorted_lt (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (fun q hq => hm q (List.mem_cons_of_mem _ hq)) s2 t2
    · exact iff_of_false (lt_asymm (sm_cons_lt t1 c)) (lt_asymm (sm_cons_lt t1' ((H b hb a ha).mp c)))

theorem Su.op (H : Op E) : Op (Su E) := by
  rintro _ ⟨l, hl, rfl⟩ _ ⟨m, hm, rfl⟩
  obtain ⟨l', h1, s1, e1, e2⟩ := H.sort hl
  obtain ⟨m', h2, s2, f1, f2⟩ := H.sort hm
  simp only
  rw [← e1, ← e2, ← f1, ← f2]
  exact H.sorted_lt h1 h2 s1 s2

/-- **A power goes to a power.** -/
theorem Su.pow_inv (H : Op E) {e y : Ordinal.{u}} (h : ((ω ^ e, y) : P2.{u}) ∈ Su E) : ∃ e', (e, e') ∈ E ∧ y = ω ^ e' := by
  obtain ⟨l, hl, e0⟩ := h
  obtain ⟨m, h1, s, e1, e2⟩ := H.sort hl
  have a1 : ω ^ e = sm Prod.fst m := (congrArg Prod.fst e0).trans e1.symm
  have a2 : y = sm Prod.snd m := (congrArg Prod.snd e0).trans e2.symm
  cases m with
  | nil => exact absurd a1 (opow_pos _ omega0_pos).ne'
  | cons a m =>
    have c : ¬ a.1 < e := fun c => by
      refine absurd a1 (ne_of_gt (sm_lt fun q hq => ?_))
      rcases List.mem_cons.mp hq with rfl | hq
      exacts [c, ((List.pairwise_cons.mp s).1 q hq).trans_lt c]
    have c' : a.1 ≤ e := (opow_le_opow_iff_right one_lt_omega0).mp (a1 ▸ (le_self_add : ω ^ a.1 ≤ _))
    have ea : a.1 = e := le_antisymm c' (not_lt.mp c)
    have z : sm Prod.fst m = 0 := by
      rw [sm_cons, ea] at a1
      exact (add_left_cancel ((add_zero _).trans a1)).symm
    cases m with
    | nil => exact ⟨a.2, by rw [← ea]; exact h1 a List.mem_cons_self, by rw [a2, sm_cons, sm_nil, add_zero]⟩
    | cons b m => exact absurd (Ordinal.add_eq_zero_iff.mp z).1 (opow_pos _ omega0_pos).ne'

/-- **Fixed sums** are sums over fixed members. -/
theorem Su.fixed (H : Op E) {y : Ordinal.{u}} (h : ((y, y) : P2.{u}) ∈ Su E) : ((y, y) : P2.{u}) ∈ Su {q | q ∈ E ∧ q.1 = q.2} := by
  obtain ⟨l, hl, e0⟩ := h
  obtain ⟨m, h1, s, e1, e2⟩ := H.sort hl
  have key : ∀ m : List P2.{u}, (∀ q ∈ m, q ∈ E) → m.Pairwise (fun y z => z.1 ≤ y.1) → sm Prod.fst m = sm Prod.snd m → ∀ q ∈ m, q.1 = q.2 := by
    intro m
    induction m with
    | nil => intro _ _ _ q hq; exact absurd hq List.not_mem_nil
    | cons a m ih =>
      intro hm s e
      obtain ⟨s1, s2⟩ := List.pairwise_cons.mp s
      have ha := hm a List.mem_cons_self
      have big (φ : P2.{u} → Ordinal.{u}) : ω ^ φ a ≤ sm φ (a :: m) := le_self_add
      have small (φ : P2.{u} → Ordinal.{u}) (H1 : ∀ q ∈ m, φ q ≤ φ a) (c : Ordinal.{u}) (hc : φ a < c) : sm φ (a :: m) < ω ^ c :=
        sm_lt fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          exacts [hc, (H1 q hq).trans_lt hc]
      have s1' : ∀ q ∈ m, q.2 ≤ a.2 := fun q hq => (H.le (hm q (List.mem_cons_of_mem _ hq)) ha).mp (s1 q hq)
      have ea : a.1 = a.2 := by
        rcases lt_trichotomy a.1 a.2 with c | c | c
        · exact absurd e (((small Prod.fst s1 _ c).trans_le (big Prod.snd)).ne)
        · exact c
        · exact absurd e.symm (((small Prod.snd s1' _ c).trans_le (big Prod.fst)).ne)
      rw [sm_cons, sm_cons, ea] at e
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      exacts [ea, ih (fun q hq => hm q (List.mem_cons_of_mem _ hq)) s2 (add_left_cancel e) q hq]
  have a1 : y = sm Prod.fst m := (congrArg Prod.fst e0).trans e1.symm
  have a2 : y = sm Prod.snd m := (congrArg Prod.snd e0).trans e2.symm
  exact ⟨m, fun q hq => ⟨h1 q hq, key m h1 s (a1.symm.trans a2) q hq⟩, Prod.ext a1 a2⟩

/-! ### Products -/

theorem nat_mul_pow {n : ℕ} (hn : n ≠ 0) {b : Ordinal.{u}} (hb : b ≠ 0) : (n : Ordinal.{u}) * ω ^ b = ω ^ b := by
  have e : b = 1 + (b - 1) := (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hb))).symm
  rw [e, opow_add, opow_one, ← mul_assoc, natCast_mul_omega0 (Nat.pos_of_ne_zero hn)]

/-- A factor ω^b with b > 0 sees only the leading exponent. -/
theorem lead_mul {a b x : Ordinal.{u}} (hb : b ≠ 0) (l : ω ^ a ≤ x) (l' : x < ω ^ (a + 1)) : x * ω ^ b = ω ^ (a + b) := by
  rw [opow_add, opow_one] at l'
  obtain ⟨c, hc, l2⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp l'
  obtain ⟨n, rfl⟩ := lt_omega0.mp hc
  have n0 : n ≠ 0 := by rintro rfl; rw [Nat.cast_zero, mul_zero] at l2; exact not_lt_zero l2
  refine le_antisymm ?_ ?_
  · calc x * ω ^ b ≤ ω ^ a * n * ω ^ b := mul_le_mul_left l2.le _
      _ = ω ^ (a + b) := by rw [mul_assoc, nat_mul_pow n0 hb, opow_add]
  · rw [opow_add]; exact mul_le_mul_left l _

/-- **Products**, if the exponents are closed under sums. -/
theorem Su.mul (H : Op E) (h0 : ((0, 0) : P2.{u}) ∈ E) (ad : ∀ p ∈ E, ∀ q ∈ E, ((p.1 + q.1, p.2 + q.2) : P2.{u}) ∈ E) {p q : P2.{u}}
    (hp : p ∈ Su E) (hq : q ∈ Su E) : ((p.1 * q.1, p.2 * q.2) : P2.{u}) ∈ Su E := by
  have one : ∀ b ∈ E, ((p.1 * ω ^ b.1, p.2 * ω ^ b.2) : P2.{u}) ∈ Su E := by
    intro b hb
    by_cases z : b.1 = 0
    · have z' : b.2 = 0 := (H.eq hb h0).mp z
      rw [z, z', opow_zero, mul_one, mul_one]; exact hp
    · have z' : b.2 ≠ 0 := fun x => z ((H.eq hb h0).mpr x)
      obtain ⟨l, hl, rfl⟩ := hp
      obtain ⟨m, h1, s, e1, e2⟩ := H.sort hl
      simp only
      rw [← e1, ← e2]
      cases m with
      | nil => rw [sm_nil, sm_nil, zero_mul, zero_mul]; exact Su.zero
      | cons a m =>
        have ha := h1 a List.mem_cons_self
        obtain ⟨s1, s2⟩ := List.pairwise_cons.mp s
        have s1' : ∀ q ∈ m, q.2 ≤ a.2 := fun q hq => (H.le (h1 q (List.mem_cons_of_mem _ hq)) ha).mp (s1 q hq)
        have lead (φ : P2.{u} → Ordinal.{u}) (H1 : ∀ q ∈ m, φ q ≤ φ a) {b : Ordinal.{u}} (hb : b ≠ 0) : sm φ (a :: m) * ω ^ b = ω ^ (φ a + b) :=
          lead_mul hb le_self_add (sm_lt fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq
            exacts [Order.lt_add_one_iff.mpr le_rfl, Order.lt_add_one_iff.mpr (H1 q hq)])
        rw [lead _ s1 z, lead _ s1' z']
        exact Su.pow (ad a ha b hb)
  obtain ⟨l, hl, rfl⟩ := hq
  simp only
  induction l with
  | nil => rw [sm_nil, sm_nil, mul_zero, mul_zero]; exact Su.zero
  | cons b l ih =>
    rw [sm_cons, sm_cons, mul_add, mul_add]
    exact Su.add (one b (hl b List.mem_cons_self)) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-! ### Every ordinal is a finite sum of powers -/

/-- The finitely many exponents of x. If they have partners, x has one. -/
theorem parts (x : Ordinal.{u}) : ∃ A : List Ordinal.{u}, (∀ a ∈ A, a ≤ x) ∧ ∀ E : Set P2.{u}, (∀ a ∈ A, ∃ a', (a, a') ∈ E) → ∃ x', (x, x') ∈ Su E := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases z : x = 0
    · exact ⟨[], fun _ h => absurd h List.not_mem_nil, fun E _ => ⟨0, by rw [z]; exact Su.zero⟩⟩
    · have p : 0 < ω ^ Ordinal.log ω x := opow_pos _ omega0_pos
      have le := opow_log_le_self ω z
      have l1 : x % ω ^ Ordinal.log ω x < x := (Ordinal.mod_lt _ p.ne').trans_le le
      obtain ⟨A, h1, h2⟩ := ih _ l1
      obtain ⟨n, hn⟩ := lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
      refine ⟨Ordinal.log ω x :: A, fun a ha => ?_, fun E hE => ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact (right_le_opow _ one_lt_omega0).trans le
        · exact (h1 a ha).trans l1.le
      · obtain ⟨a', ha'⟩ := hE _ List.mem_cons_self
        obtain ⟨r', hr'⟩ := h2 E fun a ha => hE a (List.mem_cons_of_mem _ ha)
        have mult : ∀ n : ℕ, ((ω ^ Ordinal.log ω x * n, ω ^ a' * n) : P2.{u}) ∈ Su E := by
          intro n
          induction n with
          | zero => rw [Nat.cast_zero, mul_zero, mul_zero]; exact Su.zero
          | succ n ih => rw [Nat.cast_add, Nat.cast_one, mul_add, mul_add, mul_one, mul_one]; exact Su.add ih (Su.pow ha')
        have := Su.add (mult n) hr'
        simp only at this
        rw [← hn, Ordinal.div_add_mod] at this
        exact ⟨_, this⟩

/-- The same for exponents of exponents. -/
theorem parts2 (x : Ordinal.{u}) : ∃ A : List Ordinal.{u}, (∀ a ∈ A, a ≤ x) ∧
    ∀ E : Set P2.{u}, (∀ a ∈ A, ∃ a', (a, a') ∈ E) → ∃ x', (x, x') ∈ Su (Su E) := by
  obtain ⟨A, h1, h2⟩ := parts x
  choose B hB using fun a : Ordinal.{u} => parts a
  refine ⟨A.flatMap B, fun b hb => ?_, fun E hE => h2 _ fun a ha => (hB a).2 E fun b hb => hE b (List.mem_flatMap.mpr ⟨a, ha, hb⟩)⟩
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
  exact ((hB a).1 b hb).trans (h1 a ha)

theorem Su.lt {θ : Cardinal.{u}} (h : ℵ₀ < θ) (H : ∀ q ∈ E, q.2 < θ.ord) : ∀ q ∈ Su E, q.2 < θ.ord := by
  rintro _ ⟨l, hl, rfl⟩
  simp only
  induction l with
  | nil => exact (isSuccLimit_ord h.le).bot_lt
  | cons a l ih => exact isPrincipal_add_ord h.le (opow_lt h (H a (hl a List.mem_cons_self))) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-! ### The equivalence -/

variable {θ : Cardinal.{u}} {n m : ℕ}

/-- The members of a list. -/
abbrev St (Z : List P2.{u}) : Set P2.{u} := {z | z ∈ Z}

/-- **The tuples s, s' look the same** for k blocks of moves. -/
def Eqv (k : ℕ) (s s' : Fin n → Pt θ) : Prop :=
  ∃ Z : List P2.{u}, Near (k : Ordinal.{u}) Z ∧ (∀ z ∈ Z, z.1 < θ.ord ∧ z.2 < θ.ord) ∧ ∀ i, (((s i : Ordinal.{u}), (s' i : Ordinal.{u})) : P2.{u}) ∈ Su (Su (St Z))

theorem Near.op {μ : Ordinal.{u}} {Z : List P2.{u}} (H : Near μ Z) : Op (St Z) := fun _ hy _ hz => H.lt hy hz

theorem Su.swap {p : P2.{u}} (h : p ∈ Su E) (s : ∀ q ∈ E, q.swap ∈ F) : p.swap ∈ Su F := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨l.map Prod.swap, fun q hq => ?_, ?_⟩
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact s q' (hl q' hq')
  · simp only [sm, List.map_map, Function.comp_def, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]

theorem Eqv.symm {k : ℕ} {s s' : Fin n → Pt θ} : Eqv k s s' → Eqv k s' s := fun ⟨Z, h1, h2, h3⟩ => by
  refine ⟨Z.map Prod.swap, h1.swap, fun z hz => ?_, fun i => ?_⟩
  · obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    exact (h2 z' hz').symm
  · exact Su.swap (h3 i) fun q hq => Su.swap hq fun p hp => List.mem_map_of_mem hp

theorem Eqv.mono {k l : ℕ} (hl : l ≤ k) {s s' : Fin n → Pt θ} : Eqv k s s' → Eqv l s s' := fun ⟨Z, h1, h2, h3⟩ =>
  ⟨Z, h1.mono (Nat.cast_le.mpr hl), h2, h3⟩

/-- **One more point.** -/
theorem Eqv.step (h : ℵ₀ < θ) {k : ℕ} {s s' : Fin n → Pt θ} (H : Eqv (k+1) s s') (x : Pt θ) : ∃ x', Eqv k (sn s x) (sn s' x') := by
  obtain ⟨Z, h1, h2, h3⟩ := H
  obtain ⟨A, a1, a2⟩ := parts2 (x : Ordinal.{u})
  rw [Nat.cast_add, Nat.cast_one] at h1
  have hA : ∀ a ∈ A, a < θ.ord := fun a ha => (a1 a ha).trans_lt x.2
  obtain ⟨Z', b1, b2, b3, b4, b5⟩ := h1.block (isPrincipal_add_ord h.le) (fun z hz => (h2 z hz).2) A hA
  obtain ⟨x', hx'⟩ := a2 (St Z') b3
  refine ⟨⟨x', Su.lt h (Su.lt h b4) _ hx'⟩, Z', b1, fun z hz => ⟨?_, b4 z hz⟩, fun i => ?_⟩
  · rcases b5 z hz with c | c
    exacts [(h2 z c).1, hA _ c]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [sn_last, sn_last]; exact hx'
    · rw [sn_cast, sn_cast]; exact Su.mono (Su.mono b2) (h3 i)

theorem fix_big {x : Ordinal.{u}} (e : ω ^ x = x) : ω ≤ x := by
  have h0 : x ≠ 0 := by rintro rfl; rw [opow_zero] at e; exact one_ne_zero e
  conv_rhs => rw [← e]
  conv_lhs => rw [← opow_one ω]
  exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0))

/-- Two large points of the club look the same over similar tuples. -/
theorem Eqv.last {k : ℕ} {Z : List P2.{u}} (h1 : Near (k : Ordinal.{u}) Z) (h2 : ∀ z ∈ Z, z.1 < θ.ord ∧ z.2 < θ.ord) {s s' : Fin n → Pt θ}
    (h3 : ∀ i, (((s i : Ordinal.{u}), (s' i : Ordinal.{u})) : P2.{u}) ∈ Su (Su (St Z))) {x x' : Pt θ} (e : ω ^ (x : Ordinal.{u}) = x)
    (e' : ω ^ (x' : Ordinal.{u}) = x') (l : ∀ z ∈ Z, z.1 < x) (l' : ∀ z ∈ Z, z.2 < x') : Eqv k (sn s x) (sn s' x') := by
  refine ⟨(↑x, ↑x') :: Z, h1.last e e' ((natCast_lt_omega0 k).trans_le (fix_big e)) ((natCast_lt_omega0 k).trans_le (fix_big e')) l l', fun z hz => ?_, fun i => ?_⟩
  · rcases List.mem_cons.mp hz with rfl | hz
    exacts [⟨x.2, x'.2⟩, h2 z hz]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [sn_last, sn_last]
      have a : ((↑x, ↑x') : P2.{u}) ∈ St ((↑x, ↑x') :: Z) := List.mem_cons_self
      have := Su.pow (Su.pow a)
      simpa only [e, e'] using this
    · rw [sn_cast, sn_cast]; exact Su.mono (Su.mono fun z hz => List.mem_cons_of_mem _ hz) (h3 i)

/-- Almost all points are ε-numbers beyond the members of a list. -/
theorem most (r : θ.IsRegular) (h : ℵ₀ < θ) (Z : List P2.{u}) (hZ : ∀ z ∈ Z, z.1 < θ.ord ∧ z.2 < θ.ord) :
    {x : Pt θ | ω ^ (x : Ordinal.{u}) = x ∧ ∀ z ∈ Z, z.1 < x ∧ z.2 < x} ∈ club r h := by
  have tail (a : Pt θ) : ∀ᶠ x : Pt θ in club r h, a < x := mem_club.mpr ⟨_, SubtleOmega.isClub_tail h a, subset_rfl⟩
  refine Filter.inter_mem (mem_club.mpr ⟨_, club_fix r h, subset_rfl⟩) ?_
  induction Z with
  | nil => exact Filter.mem_of_superset Filter.univ_mem fun x _ z hz => absurd hz List.not_mem_nil
  | cons a Z ih =>
    have ha := hZ a List.mem_cons_self
    refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem (tail ⟨_, ha.1⟩) (tail ⟨_, ha.2⟩)) (ih fun z hz => hZ z (List.mem_cons_of_mem _ hz)))
      fun x hx z hz => ?_
    rcases List.mem_cons.mp hz with rfl | hz
    exacts [hx.1, hx.2 z hz]

/-- A tuple is related to itself by a finite identity. -/
theorem idt (h : ℵ₀ < θ) (k : ℕ) (s : Fin n → Pt θ) : ∃ Z : List P2.{u}, Near (k : Ordinal.{u}) Z ∧ (∀ z ∈ Z, z.1 < θ.ord ∧ z.2 < θ.ord) ∧
    ∀ i, (((s i : Ordinal.{u}), (s i : Ordinal.{u})) : P2.{u}) ∈ Su (Su (St Z)) := by
  choose A a1 a2 using fun i => parts2 (s i : Ordinal.{u})
  let B : List Ordinal.{u} := 0 :: (List.finRange n).flatMap A
  have hB : ∀ b ∈ B, b < θ.ord := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (isSuccLimit_ord h.le).bot_lt
    · obtain ⟨i, -, hb⟩ := List.mem_flatMap.mp hb
      exact (a1 i b hb).trans_lt (s i).2
  have mem {z : P2.{u}} (hz : z ∈ B.map fun b => ((b, b) : P2.{u})) : z.1 = z.2 ∧ z.1 ∈ B := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    exact ⟨rfl, hb⟩
  have dg {p : P2.{u}} {E : Set P2.{u}} (H : ∀ q ∈ E, q.1 = q.2) (hp : p ∈ Su E) : p.1 = p.2 := by
    obtain ⟨l, hl, rfl⟩ := hp
    simp only [sm]
    exact congrArg List.sum (List.map_congr_left fun q hq => by rw [H q (hl q hq)])
  refine ⟨B.map fun b => (b, b), ⟨List.mem_map.mpr ⟨0, List.mem_cons_self, rfl⟩, fun y hy z hz c => ?_⟩, fun z hz => ?_, fun i => ?_⟩
  · obtain ⟨g, e⟩ := exists_add_of_le c
    exact ⟨g, g, e, by rw [← (mem hz).1, ← (mem hy).1, e], Sim.refl _ _⟩
  · have := hB _ (mem hz).2
    exact ⟨this, (mem hz).1 ▸ this⟩
  · obtain ⟨x', hx'⟩ := a2 i (St (B.map fun b => (b, b))) fun a ha =>
      ⟨a, List.mem_map.mpr ⟨a, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ha⟩), rfl⟩⟩
    have e := dg (fun p hp => dg (fun q hq => (mem hq).1) hp) hx'
    simp only at e
    rw [← e] at hx'
    exact hx'

/-- The relations that respect the equivalence for some k. -/
def mulRel (θ : Cardinal.{u}) (n : ℕ) : Set (Set (Fin n → Pt θ)) := {R | ∃ k, ∀ s s' : Fin n → Pt θ, Eqv k s s' → s ∈ R → s' ∈ R}

theorem Eqv.op {k : ℕ} {s s' : Fin n → Pt θ} (H : Eqv k s s') : ∃ E : Set P2.{u}, Op E ∧ ((0, 0) : P2.{u}) ∈ E ∧
    (∀ p ∈ E, ∀ q ∈ E, ((p.1 + q.1, p.2 + q.2) : P2.{u}) ∈ E) ∧ ∀ i, (((s i : Ordinal.{u}), (s' i : Ordinal.{u})) : P2.{u}) ∈ Su E := by
  obtain ⟨Z, h1, -, h3⟩ := H
  exact ⟨Su (St Z), Su.op h1.op, Su.zero, fun p hp q hq => Su.add hp hq, h3⟩

/-- **The club filter decides the relations definable from order, addition and multiplication.** -/
def mulDecided (r : θ.IsRegular) (h : ℵ₀ < θ) : Decided r h where
  rel := mulRel θ
  lt i j := ⟨0, fun s s' H (l : s i < s j) => by
    obtain ⟨E, o, -, -, e⟩ := H.op
    exact (Su.op o _ (e i) _ (e j)).mp l⟩
  compl := by
    rintro n R ⟨k, hR⟩
    exact ⟨k, fun s s' e m m' => m (hR s' s e.symm m')⟩
  inter := by
    rintro n R S ⟨k, hR⟩ ⟨l, hS⟩
    exact ⟨max k l, fun s s' e m => ⟨hR s s' (e.mono (le_max_left _ _)) m.1, hS s s' (e.mono (le_max_right _ _)) m.2⟩⟩
  vars := by
    rintro n m R σ ⟨k, hR⟩
    exact ⟨k, fun s s' ⟨Z, h1, h2, h3⟩ => hR _ _ ⟨Z, h1, h2, fun i => h3 (σ i)⟩⟩
  ex := by
    rintro n R ⟨k, hR⟩
    refine ⟨k+1, ?_⟩
    rintro s s' e ⟨x, hx⟩
    obtain ⟨y, e⟩ := e.step h x
    exact ⟨y, hR _ _ e hx⟩
  decide := by
    rintro n R ⟨k, hR⟩ s
    have := club_neBot r h
    obtain ⟨Z, h1, h2, h3⟩ := idt h k s
    have g := most r h Z h2
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem g
    by_cases m : sn s x ∈ R
    · exact .inl (Filter.mem_of_superset g fun y hy => hR _ _ (Eqv.last h1 h2 h3 hx.1 hy.1 (fun z hz => (hx.2 z hz).1) fun z hz => (hy.2 z hz).2) m)
    · exact .inr (Filter.mem_of_superset g fun y hy hm =>
        m (hR _ _ (Eqv.last h1 h2 h3 hy.1 hx.1 (fun z hz => (hy.2 z hz).1) fun z hz => (hx.2 z hz).2) hm))
  amen := by
    rintro n R ⟨k, hR⟩
    refine ⟨k, fun s s' ⟨Z, h1, h2, h3⟩ m => ?_⟩
    have := club_neBot r h
    obtain ⟨x, hx, hm⟩ := Filter.nonempty_of_mem (Filter.inter_mem (most r h Z h2) m)
    exact Filter.mem_of_superset (most r h Z h2) fun y hy =>
      hR _ _ (Eqv.last h1 h2 h3 hx.1 hy.1 (fun z hz => (hx.2 z hz).1) fun z hz => (hy.2 z hz).2) hm

variable (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **The ordinals below θ with order, addition and multiplication, and the club filter.** -/
def times : Measured (Pt θ) := (mulDecided r h).measured

theorem times_choice : (times r h).Choice := (mulDecided r h).measured_choice

theorem times_common : Common (times r h).D := (mulDecided r h).measured_common

/-- The graph of addition is a relation of the structure. -/
theorem times_add (i j l : Fin n) : {s : Fin n → Pt θ | (s i : Ordinal.{u}) + s j = s l} ∈ (times r h).rel n :=
  ⟨0, fun s s' H (e : (s i : Ordinal.{u}) + s j = s l) => by
    obtain ⟨E, o, -, -, k⟩ := H.op
    exact ((Su.op o).eq (Su.add (k i) (k j)) (k l)).mp e⟩

/-- **The graph of multiplication is a relation of the structure.** -/
theorem times_mul (i j l : Fin n) : {s : Fin n → Pt θ | (s i : Ordinal.{u}) * s j = s l} ∈ (times r h).rel n :=
  ⟨0, fun s s' H (e : (s i : Ordinal.{u}) * s j = s l) => by
    obtain ⟨E, o, z, a, k⟩ := H.op
    exact ((Su.op o).eq (Su.mul o z a (k i) (k j)) (k l)).mp e⟩

end LogicUnity.CrossRepo.MainMeasFin
