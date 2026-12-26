import Mathlib

/-!
# When does a copying rule have the size of a collapse?

One nesting, for any well-ordered set `Q` of values of contents. `Coll Q G`: each `q` has finitely many parts `G q`, which are ordinals; `q` is normal if its
parts lie below its collapse `ω ^ c q`; `c` counts the normal elements below `q`. This is the usual condition "G q < ψ q". Such a `c` always exists (`ex_coll`).

A rule on rows of points `w`, each with contents of some kind `W`, with values in `Q`. The last point of a row is changed according to the type of its contents:
* `zero`: the point falls away;
* `succ w'`: any number of copies with the contents `w'`;
* `lim f`: the contents become some `f n`;
* `dia D`: the last leaf looks for the point itself. The contents become `D []`, `D [D []]`, `D [D [D []]]`, …, where `D y` is `w` with the row `y` in the place of
  the leaf.

`Cd`: the conditions on the type of one content: values fall, and nothing normal is left out; for `dia`: a normal element below `w` with all parts below `y` is at
most `D y`.

* `cof`: so the iteration reaches all normal elements below `w`.
* `rank_eq`: **if all contents satisfy them, each row has the rank `ω ^ c q₁ + … + ω ^ c q_k`**; `rank_point`: one point has the rank `ω ^ t`, `t` the order type
  of the normal elements below its value.
* `c_lt`: if only countably many `q` have their parts in a given countable set, all `c q` are countable.
-/

namespace LogicUnity.CrossRepo.RoadFootDiag
open Ordinal

/-- The collapse of an order with parts `G`. -/
structure Coll (Q : Type) [LinearOrder Q] (G : Q → Set Ordinal.{0}) where
  fin : ∀ q, (G q).Finite
  N : Set Q
  c : Q → Ordinal.{0}
  lt : ∀ {p q}, p ∈ N → p < q → c p < c q
  onto : ∀ {q a}, a < c q → ∃ p ∈ N, p < q ∧ c p = a
  norm : ∀ q, q ∈ N ↔ ∀ g ∈ G q, g < ω ^ c q
theorem ex_coll {Q : Type} [LinearOrder Q] [WellFoundedLT Q] (G : Q → Set Ordinal.{0}) (fin : ∀ q, (G q).Finite) : Nonempty (Coll Q G) := by
  classical
  let F : ∀ q : Q, (∀ p, p < q → Ordinal.{0}) → Ordinal.{0} := fun q ih =>
    ⨆ p : {p // p < q}, if ∀ g ∈ G p.1, g < ω ^ ih p.1 p.2 then Order.succ (ih p.1 p.2) else 0
  let c : Q → Ordinal.{0} := (wellFounded_lt (α := Q)).fix F
  have eq : ∀ q, c q = ⨆ p : {p // p < q}, if ∀ g ∈ G p.1, g < ω ^ c p.1 then Order.succ (c p.1) else 0 := fun q => (wellFounded_lt (α := Q)).fix_eq F q
  refine ⟨⟨fin, {q | ∀ g ∈ G q, g < ω ^ c q}, c, fun {p q} hp h => ?_, fun {q a} h => ?_, fun _ => Iff.rfl⟩⟩
  · rw [eq q]
    refine Order.succ_le_iff.1 (le_trans ?_ (Ordinal.le_iSup _ ⟨p, h⟩))
    rw [if_pos (show ∀ g ∈ G p, g < ω ^ c p from hp)]
  · induction q using WellFoundedLT.induction with
    | _ q ih =>
      rw [eq q] at h
      obtain ⟨⟨p, hp⟩, l⟩ := (Ordinal.lt_iSup_iff).1 h
      split_ifs at l with n
      · rcases (Order.lt_succ_iff.1 l).lt_or_eq with l | rfl
        · obtain ⟨r, a, b, c⟩ := ih p hp l; exact ⟨r, a, b.trans hp, c⟩
        · exact ⟨p, n, hp, rfl⟩
      · exact absurd l not_lt_zero

inductive Ty (W : Type) | zero | succ (w : W) | lim (f : ℕ → W) | dia (D : List W → W)
variable {W : Type}
/-- The rows put in the place of a leaf that looks for its own point: empty, `[D []]`, `[D [D []]]`, … -/
def ys (D : List W → W) : ℕ → List W | 0 => [] | k + 1 => [D (ys D k)]

variable {Q : Type} [LinearOrder Q] {G : Q → Set Ordinal.{0}}
/-- The value of a row, the last point first. -/
noncomputable def g (C : Coll Q G) (val : W → Q) : List W → Ordinal.{0} | [] => 0 | w :: P => g C val P + ω ^ C.c (val w)

theorem g_rep (C : Coll Q G) (val : W → Q) (w' P) (n : ℕ) : g C val (List.replicate n w' ++ P) = g C val P + ω ^ C.c (val w') * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, g, ih, Nat.cast_succ, mul_add, mul_one, add_assoc]
theorem g_one (C : Coll Q G) (val : W → Q) (w) : g C val [w] = ω ^ C.c (val w) := by simp [g]

/-- The conditions for a leaf that looks for its own point. -/
structure Dia (C : Coll Q G) (val : W → Q) (Nw : W → Prop) (w : W) (D : List W → W) : Prop where
  nil : val (D []) ∈ C.N
  lt : ∀ y, val (D y) < val w
  mono : ∀ y y', g C val y < g C val y' → val (D y) < val (D y')
  parts : ∀ y, ∀ x ∈ G (val (D y)), x ≤ g C val y ∨ x ∈ G (val (D []))
  all : ∀ y, ∀ p ∈ C.N, p < val w → (∀ x ∈ G p, x < g C val y) → p ≤ val (D y)
  nw : ∀ y, (∀ u ∈ y, Nw u) → val (D y) ∈ C.N → Nw (D y)
/-- **The conditions**, for contents `w` of the given type. `Nw`: the contents that may occur. -/
def Cd (C : Coll Q G) (val : W → Q) (Nw : W → Prop) (w : W) : Ty W → Prop
  | .zero => ∀ p ∈ C.N, ¬ p < val w
  | .succ w' => Nw w' ∧ val w' < val w ∧ ∀ p ∈ C.N, p < val w → p ≤ val w'
  | .lim f => (∀ n, Nw (f n) ∧ val (f n) < val w) ∧ ∀ p ∈ C.N, p < val w → ∃ n, p < val (f n)
  | .dia D => Dia C val Nw w D
/-- What the last point becomes. -/
def sq (P : List W) : Ty W → ℕ → List W
  | .zero, _ => P | .succ w', n => List.replicate n w' ++ P | .lim f, n => f n :: P | .dia D, n => D (ys D n) :: P

variable {C : Coll Q G} {val : W → Q} {Nw : W → Prop} (hN : ∀ w, Nw w → val w ∈ C.N)
theorem pos (a : Ordinal.{0}) : 0 < ω ^ a := opow_pos _ omega0_pos
theorem pw_lt {a b : Ordinal.{0}} : ω ^ a < ω ^ b ↔ a < b := opow_lt_opow_iff_right one_lt_omega0
theorem pw_le {a b : Ordinal.{0}} (h : a ≤ b) : ω ^ a ≤ ω ^ b := opow_le_opow_right omega0_pos h
theorem pw_mul {a b : Ordinal.{0}} (h : a < b) (n : ℕ) : ω ^ a * n < ω ^ b := by
  refine lt_of_lt_of_le ?_ (pw_le (Order.succ_le_of_lt h))
  rw [opow_succ]; exact mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (pos a)
theorem c_mono {p q} (h : p ≤ q) : C.c p ≤ C.c q := by
  by_contra l
  obtain ⟨r, hr, l1, l2⟩ := C.onto (not_le.1 l)
  exact absurd (C.lt hr (l1.trans_le h)) (by rw [l2]; exact lt_irrefl _)
/-- An element below a normal one is normal, if its parts are bounded by parts of all normal elements between. -/
theorem normal_of {q q'} (hq : q ∈ C.N) (h : q' ≤ q) (h1 : ∀ x ∈ G q', x = 0 ∨ ∃ x' ∈ G q, x ≤ x')
    (h2 : ∀ z ∈ C.N, q' ≤ z → z < q → ∀ x ∈ G q', x = 0 ∨ ∃ x' ∈ G z, x ≤ x') : q' ∈ C.N := (C.norm q').2 fun x hx => by
  rcases (c_mono h).eq_or_lt with e | l
  · rcases h1 x hx with rfl | ⟨x', a, b⟩
    · exact pos _
    rw [e]; exact b.trans_lt ((C.norm q).1 hq x' a)
  · obtain ⟨z, hz, l1, e⟩ := C.onto l
    have : q' ≤ z := not_lt.1 fun k => absurd (C.lt hz k) (by rw [e]; exact lt_irrefl _)
    rcases h2 z hz this l1 x hx with rfl | ⟨x', a, b⟩
    · exact pos _
    rw [← e]; exact b.trans_lt ((C.norm z).1 hz x' a)

section dia
variable {w : W} {D : List W → W} (R : Dia C val Nw w D)
include R
/-- Along the iteration all contents are normal, and they rise. -/
theorem ys_ok (k : ℕ) : val (D (ys D k)) ∈ C.N ∧ g C val (ys D k) < g C val (ys D (k + 1)) := by
  induction k with
  | zero => exact ⟨R.nil, by rw [ys, ys, g_one]; exact pos _⟩
  | succ k ih =>
    obtain ⟨n, l⟩ := ih
    have up := R.mono _ _ l
    have low : val (D []) ≤ val (D (ys D (k + 1))) := (R.mono [] _ (l.trans_le' (zero_le (a := g C val (ys D k))) : (0 : Ordinal) < _)).le
    have : val (D (ys D (k + 1))) ∈ C.N := (C.norm _).2 fun x hx => by
      rcases R.parts _ x hx with h | h
      · refine h.trans_lt ?_
        rw [ys, g_one]; exact pw_lt.2 (C.lt n up)
      · exact ((C.norm _).1 R.nil x h).trans_le (pw_le (c_mono low))
    refine ⟨this, ?_⟩
    rw [ys, ys, g_one, g_one]; exact pw_lt.2 (C.lt n up)
theorem ys_nw (k : ℕ) : Nw (D (ys D k)) := by
  induction k with
  | zero => exact R.nw [] (by simp) R.nil
  | succ k ih => exact R.nw _ (fun u hu => by rw [List.mem_singleton.1 hu]; exact ih) (ys_ok R _).1
theorem ys_up (k : ℕ) : val (D (ys D k)) < val (D (ys D (k + 1))) := R.mono _ _ (ys_ok R k).2
theorem g_ys_mono : StrictMono fun k => g C val (ys D k) := strictMono_nat_of_lt_succ fun k => (ys_ok R k).2
/-- **The iteration reaches every normal element below.** -/
theorem cof {p} (hp : p ∈ C.N) (h : p < val w) : ∃ k, p ≤ val (D (ys D k)) := by
  induction o : C.c p using WellFoundedLT.induction generalizing p with
  | _ o ih =>
    subst o
    have small : ∀ x ∈ G p, ∃ k, x < g C val (ys D k) := fun x hx => by
      have l := (C.norm p).1 hp x hx
      rcases eq_or_ne (C.c p) 0 with c0 | c0
      · rw [c0, opow_zero] at l
        exact ⟨1, (Order.lt_one_iff.1 l) ▸ (by rw [ys, ys, g_one]; exact pos _)⟩
      · obtain ⟨a, ha, n, l⟩ := (lt_omega0_opow c0).1 l
        obtain ⟨p', hp', l1, rfl⟩ := C.onto ha
        obtain ⟨k, hk⟩ := ih _ ha hp' (l1.trans h) rfl
        refine ⟨k + 2, l.trans ?_⟩
        rw [ys, g_one]
        exact pw_mul ((c_mono hk).trans_lt (C.lt (ys_ok R k).1 (ys_up R k))) n
    have : ∃ k, ∀ x ∈ G p, x < g C val (ys D k) := by
      choose! f hf using small
      obtain ⟨b, hb⟩ := ((C.fin p).image f).bddAbove
      exact ⟨b, fun x hx => (hf x hx).trans_le ((g_ys_mono R).monotone (hb ⟨x, hx, rfl⟩))⟩
    obtain ⟨k, hk⟩ := this
    exact ⟨k, R.all _ p hp h hk⟩
end dia

/-! ## The last point of a row -/
include hN
theorem sq_ok {w t P} (_ : Nw w) (h : Cd C val Nw w t) (n) :
    (∀ u ∈ sq P t n, u ∈ P ∨ Nw u ∧ val u < val w) ∧ g C val (sq P t n) < g C val (w :: P) := by
  have up : ∀ {w'}, Nw w' → val w' < val w → g C val (w' :: P) < g C val (w :: P) := fun a b =>
    add_lt_add_right (pw_lt.2 (C.lt (hN _ a) b)) _
  have cs : ∀ {w'}, Nw w' → val w' < val w → ∀ u ∈ w' :: P, u ∈ P ∨ Nw u ∧ val u < val w := fun a b u hu =>
    (List.mem_cons.1 hu).elim (fun e => .inr (e ▸ ⟨a, b⟩)) .inl
  cases t with
  | zero => exact ⟨fun _ => .inl, lt_add_of_pos_right _ (pos _)⟩
  | succ w' =>
    obtain ⟨a, b, _⟩ := h
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases List.mem_append.1 hu with h | h
      · rw [List.eq_of_mem_replicate h]; exact .inr ⟨a, b⟩
      · exact .inl h
    · rw [sq, g_rep, g]; exact add_lt_add_right (pw_mul (C.lt (hN _ a) b) n) _
  | lim f => exact ⟨cs (h.1 n).1 (h.1 n).2, up (h.1 n).1 (h.1 n).2⟩
  | dia D => exact ⟨cs (ys_nw h n) (h.lt _), up (ys_nw h n) (h.lt _)⟩
omit hN in
/-- Nothing below is left out. -/
theorem sq_co {w t P} (h : Cd C val Nw w t) {a} (ha : a < g C val (w :: P)) : a ≤ g C val P ∨ ∃ n, a < g C val (sq P t n) := by
  rcases le_or_gt a (g C val P) with l | l
  · exact .inl l
  obtain ⟨b, rfl⟩ : ∃ b, a = g C val P + b := ⟨a - g C val P, (Ordinal.add_sub_cancel_of_le l.le).symm⟩
  have hb : b < ω ^ C.c (val w) := (add_lt_add_iff_left _).1 ha
  rcases eq_or_ne (C.c (val w)) 0 with c0 | c0
  · rw [c0, opow_zero] at hb
    exact .inl (by rw [Order.lt_one_iff.1 hb, add_zero])
  obtain ⟨d, hd, n, l'⟩ := (lt_omega0_opow c0).1 hb
  obtain ⟨p, hp, l1, rfl⟩ := C.onto hd
  have go : ∀ {q}, p < q → g C val P + b < g C val P + ω ^ C.c q := fun l2 => add_lt_add_right (l'.trans (pw_mul (C.lt hp l2) n)) _
  right
  cases t with
  | zero => exact absurd l1 (h p hp)
  | succ w' =>
    refine ⟨n, ?_⟩
    rw [sq, g_rep]
    exact add_lt_add_right (l'.trans_le (mul_le_mul_left (pw_le (c_mono (h.2.2 p hp l1))) _)) _
  | lim f => obtain ⟨n, q⟩ := h.2 p hp l1; exact ⟨n, go q⟩
  | dia D => obtain ⟨k, q⟩ := cof h hp l1; exact ⟨k + 1, go (q.trans_lt (ys_up h k))⟩
omit hN

/-! ## The rule on rows -/
/-- One call, at the last point of a row (the last point first); `ty w t`: the contents `w` have the type `t`. -/
inductive Call (ty : W → Ty W → Prop) : List W → List W → Prop
  | drop (w P) : Call ty (w :: P) P
  | go (w t P) (h : ty w t) (n : ℕ) : Call ty (w :: P) (sq P t n)
variable {ty : W → Ty W → Prop} (hc : ∀ w, Nw w → ∀ t, ty w t → Cd C val Nw w t) (ht : ∀ w, Nw w → ∃ t, ty w t)
include hN hc
theorem falls {P P'} (h : Call ty P P') (hn : ∀ w ∈ P, Nw w) : (∀ w ∈ P', Nw w) ∧ g C val P' < g C val P := by
  cases h with
  | drop w => exact ⟨fun x h => hn x (List.mem_cons_of_mem _ h), lt_add_of_pos_right _ (pos _)⟩
  | go w t P h n =>
    have hw := hn w List.mem_cons_self
    obtain ⟨a, b⟩ := sq_ok (P := P) hN hw (hc w hw t h) n
    exact ⟨fun u hu => (a u hu).elim (fun h => hn u (List.mem_cons_of_mem _ h)) And.left, b⟩
/-- All runs end. -/
theorem ends {P} (hn : ∀ w ∈ P, Nw w) : Acc (fun v w => Call ty w v) P := by
  induction o : g C val P using WellFoundedLT.induction generalizing P with
  | _ o ih => subst o; exact ⟨_, fun v s => ih _ (falls hN hc s hn).2 (falls hN hc s hn).1 rfl⟩
include ht
/-- **The rank of a row.** -/
theorem rank_eq {P} (hn : ∀ w ∈ P, Nw w) (a : Acc (fun v w => Call ty w v) P) : a.rank = g C val P := by
  induction a with
  | intro P a ih =>
    refine le_antisymm ?_ (le_of_forall_lt fun b hb => ?_)
    · rw [Acc.rank_eq]
      exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (by rw [ih v s (falls hN hc s hn).1]; exact (falls hN hc s hn).2)
    · have : ∃ P', Call ty P P' ∧ b ≤ g C val P' := by
        cases P with
        | nil => exact absurd hb not_lt_zero
        | cons w P =>
          have hw := hn w List.mem_cons_self
          obtain ⟨t, h⟩ := ht w hw
          rcases sq_co (hc w hw t h) hb with l | ⟨n, l⟩
          exacts [⟨P, .drop w P, l⟩, ⟨_, .go w t P h n, l.le⟩]
      obtain ⟨P', s, l⟩ := this
      have := Acc.rank_lt_of_rel (r := fun v w => Call ty w v) (Acc.intro P a) s
      rw [ih P' s (falls hN hc s hn).1] at this
      exact l.trans_lt this
omit hN hc ht
theorem type_c (C : Coll Q G) (q : Q) : ∃ _ : WellFoundedLT {p : Q // p ∈ C.N ∧ p < q}, typeLT {p : Q // p ∈ C.N ∧ p < q} = C.c q := by
  have h : WellFoundedLT {p : Q // p ∈ C.N ∧ p < q} := ⟨Subrelation.wf (fun {a b} (l : a.1 < b.1) => C.lt a.2.1 l) (InvImage.wf (fun p : {p : Q // p ∈ C.N ∧ p < q} => C.c p.1) Ordinal.lt_wf)⟩
  refine ⟨h, ?_⟩
  let f : ((· < ·) : {p : Q // p ∈ C.N ∧ p < q} → _ → Prop) ≃r ((· < ·) : Set.Iio (C.c q) → _ → Prop) :=
    RelIso.ofSurjective (RelEmbedding.ofMonotone (fun p => ⟨C.c p.1, C.lt p.2.1 p.2.2⟩) fun a b l => C.lt a.2.1 l) fun ⟨a, ha⟩ => by
      obtain ⟨p, h1, h2, h3⟩ := C.onto ha
      exact ⟨⟨p, h1, h2⟩, Subtype.ext h3⟩
  rw [RelIso.ordinalType_congr (f.trans Ordinal.ToType.mk.toRelIsoLT), Ordinal.type_toType]
include hN hc ht
/-- **One point: ω to the order type of the normal elements below its value.** -/
theorem rank_point {w} (hw : Nw w) (a : Acc (fun v w => Call ty w v) [w]) :
    haveI := (type_c C (val w)).1
    a.rank = ω ^ typeLT {p : Q // p ∈ C.N ∧ p < val w} := by
  rw [rank_eq hN hc ht (fun x h => by rw [List.mem_singleton.1 h]; exact hw) a, g_one, (type_c C (val w)).2]
omit hN hc ht

/-! ## Countable -/
theorem g_snoc (C : Coll Q G) (val : W → Q) (P w) : g C val (P ++ [w]) = ω ^ C.c (val w) + g C val P := by
  induction P with
  | nil => simp [g]
  | cons u P ih => rw [List.cons_append, g, ih, g, add_assoc]
/-- Each ordinal below `ω ^ c q` is the value of a row of normal elements below `q`. -/
theorem ex_row (C : Coll Q G) {q} : ∀ {x}, x < ω ^ C.c q → ∃ l : List Q, (∀ p ∈ l, p ∈ C.N ∧ C.c p < C.c q) ∧ g C id l = x := by
  intro x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    intro h
    rcases eq_or_ne x 0 with rfl | x0
    · exact ⟨[], by simp, rfl⟩
    have e1 : log ω x < C.c q := (lt_opow_iff_log_lt one_lt_omega0 x0).1 h
    obtain ⟨p, hp, _, e⟩ := C.onto e1
    have l1 : ω ^ log ω x ≤ x := opow_log_le_self _ x0
    have l2 : x < ω ^ log ω x * ω := by rw [← opow_succ]; exact lt_opow_succ_log_self one_lt_omega0 x
    have e2 : ω ^ log ω x + (x - ω ^ log ω x) = x := Ordinal.add_sub_cancel_of_le l1
    have l3 : x - ω ^ log ω x < x := by
      refine lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun c => ?_
      rw [c] at e2
      exact absurd (add_eq_right_iff_mul_omega0_le.1 e2) (not_le.2 l2)
    obtain ⟨l, h1, h2⟩ := ih _ l3 (l3.trans h)
    refine ⟨l ++ [p], fun r hr => ?_, by rw [g_snoc, h2, id, e, e2]⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact h1 r hr
    · rw [List.mem_singleton.1 hr]; exact ⟨hp, by rw [e]; exact e1⟩
theorem n_ct (C : Coll Q G) (ct : ∀ S : Set Ordinal.{0}, S.Countable → {q | G q ⊆ S}.Countable) : C.N.Countable := by
  let H : Set Q → Set Ordinal.{0} := fun A => {x | ∃ l : List Q, (∀ p ∈ l, p ∈ A) ∧ g C id l = x}
  let A : ℕ → Set Q := fun n => Nat.rec ∅ (fun _ A => {q | G q ⊆ H A}) n
  have Hm : ∀ {A B}, A ⊆ B → H A ⊆ H B := fun h x ⟨l, a, b⟩ => ⟨l, fun p hp => h (a p hp), b⟩
  have Am : Monotone A := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih => exact fun q hq => hq.trans (Hm ih)
  have Ac : ∀ n, (A n).Countable := fun n => by
    induction n with
    | zero => exact Set.countable_empty
    | succ n ih =>
      refine ct _ ?_
      haveI := ih.to_subtype
      refine (Set.countable_range fun l : List (A n) => g C id (l.map Subtype.val)).mono ?_
      rintro x ⟨l, a, rfl⟩
      exact ⟨l.attachWith _ a, by simp⟩
  refine (Set.countable_iUnion Ac).mono fun p hp => ?_
  induction o : C.c p using WellFoundedLT.induction generalizing p with
  | _ o ih =>
    subst o
    have fl : ∀ (l : List Q), (∀ r ∈ l, ∃ n, r ∈ A n) → ∃ n, ∀ r ∈ l, r ∈ A n := fun l => by
      induction l with
      | nil => exact fun _ => ⟨0, by simp⟩
      | cons r l ih =>
        intro h
        obtain ⟨n, hn⟩ := h r (by simp)
        obtain ⟨k, hk⟩ := ih fun r hr => h r (by simp [hr])
        refine ⟨max n k, fun s hs => ?_⟩
        rcases List.mem_cons.1 hs with rfl | hs
        exacts [Am (le_max_left _ _) hn, Am (le_max_right _ _) (hk s hs)]
    have : ∀ x ∈ G p, ∃ n, x ∈ H (A n) := fun x hx => by
      obtain ⟨l, h1, h2⟩ := ex_row C ((C.norm p).1 hp x hx)
      obtain ⟨n, hn⟩ := fl l fun r hr => Set.mem_iUnion.1 (ih _ (h1 r hr).2 r (h1 r hr).1 rfl)
      exact ⟨n, l, hn, h2⟩
    choose! f hf using this
    obtain ⟨b, hb⟩ := ((C.fin p).image f).bddAbove
    exact Set.mem_iUnion.2 ⟨b + 1, fun x hx => Hm (Am (hb ⟨x, hx, rfl⟩)) (hf x hx)⟩
theorem c_lt (C : Coll Q G) (ct : ∀ S : Set Ordinal.{0}, S.Countable → {q | G q ⊆ S}.Countable) (q : Q) : C.c q < ω_ 1 := by
  haveI := (n_ct C ct).to_subtype
  haveI := (type_c C q).1
  rw [← (type_c C q).2, Cardinal.lt_omega_iff_card_lt, card_type]
  haveI : Countable {p : Q // p ∈ C.N ∧ p < q} := Function.Injective.countable (f := fun p => (⟨p.1, p.2.1⟩ : C.N)) fun a b h => Subtype.ext (by simpa using h)
  exact (Cardinal.mk_le_aleph0_iff.2 this).trans_lt Cardinal.aleph0_lt_aleph_one
end LogicUnity.CrossRepo.RoadFootDiag
