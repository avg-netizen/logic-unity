import LogicUnity.CrossRepo.RoadWeakBaseRcmMain

/-!
# WEAK BASE, covering by the rows, part 9: the relation, a map of row positions, in every model of RCA₀

* `Slot`: the seven pointers; `Ptr s T x p`: p is the row to which the pointer s of the node row x leads. Node rows: the pieces, the kid rows, the link rows (`Ln`).
* `ptr_uq`: **no row is reached by two pointers.** So there is a parent row `par T p`; `itp T w n`: n steps up from w.
* **`CM T T' f`**: the map f on the node rows below the root of T keeps the kind, sends the root to a row at or below the root, sends each pointer row of i to a row at or below the row to which the same
  pointer of f(i) leads, and does not lower the difference of the levels.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {i j k l m n o p q r t e h x x' y z a b c d v w T T' : 𝔐.N}

/-! ### Node rows and pointers -/

/-- A link row: its first entry is 0; if it names a kid row, then a row before it with the same name is the first row of the content of the kid. -/
def Ln (T x : 𝔐.N) : Prop := Sh T x = 0 ∧ (Sh T (Nm T x) = 1 → cK2 T (Nm T x) x)
theorem sig_Ln : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Ln (v 0) (v 1) := by unfold Ln cK2; rdd [fn_Sh.app2, fn_Nm.app2, fn_Fe.app2]
def Nd (T x : 𝔐.N) : Prop := Pc T x ∨ Kd T x ∨ Ln T x
inductive Slot | p1 | p2 | nx | k1 | k2 | l1 | l2 deriving DecidableEq
/-- The rows that have the pointer s. -/
def Own : Slot → 𝔐.N → 𝔐.N → Prop
  | .p1, T, x | .p2, T, x => Pc T x
  | .nx, T, x => Pc T x ∨ Kd T x
  | .k1, T, x | .k2, T, x => Kd T x
  | .l1, T, x | .l2, T, x => Ln T x
def Pt : Slot → 𝔐.N → 𝔐.N → 𝔐.N → Prop
  | .p1 => P1 | .p2 => P2 | .nx => Nx | .k1 => K1 | .k2 => K2 | .l1 => L1 | .l2 => L2
/-- **The pointer s of the node row x leads to p.** -/
def Ptr (s : Slot) (T x p : 𝔐.N) : Prop := Own s T x ∧ Pt s T x p
theorem sig_Own (s : Slot) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Own s (v 0) (v 1) := by
  cases s
  exacts [sig_Pc, sig_Pc, sig_Pc.or sig_Kd, sig_Kd, sig_Kd, sig_Ln, sig_Ln]
theorem sig_Pt (s : Slot) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Pt s (v 0) (v 1) (v 2) := by
  cases s
  exacts [sig_P1, sig_P2, sig_Nx, sig_K1, sig_K2, sig_L1, sig_L2]
theorem sig_Ptr (s : Slot) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Ptr s (v 0) (v 1) (v 2) := by unfold Ptr; rdd [(sig_Own s).ap2, (sig_Pt s).ap3]
theorem slot_all {P : Slot → Prop} : (∀ s, P s) ↔ P .p1 ∧ P .p2 ∧ P .nx ∧ P .k1 ∧ P .k2 ∧ P .l1 ∧ P .l2 :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _, h _, h _⟩, fun ⟨a, b, c, d, e, f, g⟩ s => by cases s <;> assumption⟩
theorem sig_all {n : ℕ} {Q : Slot → (Fin n → 𝔐.N) → Prop} (h : ∀ s, Sig0 𝔐 (Q s)) : Sig0 𝔐 fun v => ∀ s, Q s v :=
  ((h .p1).and ((h .p2).and ((h .nx).and ((h .k1).and ((h .k2).and ((h .l1).and (h .l2))))))).of_iff fun _ => slot_all
theorem sig_exs {n : ℕ} {Q : Slot → (Fin n → 𝔐.N) → Prop} (h : ∀ s, Sig0 𝔐 (Q s)) : Sig0 𝔐 fun v => ∃ s, Q s v :=
  (sig_all fun s => (h s).not).not.of_iff fun _ => by push Not; rfl

/-- The kinds exclude each other. -/
theorem kinds : (Pc T x → ¬ Kd T x ∧ ¬ Ln T x) ∧ (Kd T x → ¬ Ln T x) :=
  ⟨fun h => ⟨h.2, fun k => one_ne (h.1.1.symm.trans k.1)⟩, fun h k => one_ne (h.1.1.symm.trans k.1)⟩
theorem Nd.lt (h : Nd T x) : x < slo T ∧ x ≠ 0 := by
  have e : Sh T x ≠ nu 4 := by
    rcases h with h | h | h
    · rw [h.1.1]; exact nu4_ne.2.1.symm
    · rw [h.1.1]; exact nu4_ne.2.1.symm
    · exact n01 h.1
  exact ⟨Reg.sh_lt e, (lt_of_lt_of_le (nu_lt (i := 0) (by decide)) (ge4 e)).ne'⟩
theorem Own.nd {s : Slot} (h : Own s T x) : Nd T x := by
  cases s
  exacts [.inl h, .inl h, h.elim .inl fun h => .inr (.inl h), .inr (.inl h), .inr (.inl h), .inr (.inr h), .inr (.inr h)]
/-- The kind of the row to which a pointer leads. -/
def Tg : Slot → 𝔐.N → 𝔐.N → Prop
  | .p1, T, x | .p2, T, x | .k1, T, x => Pc T x
  | .nx, T, x => Kd T x
  | .k2, T, x | .l1, T, x | .l2, T, x => Ln T x
theorem Ptr.tg {s : Slot} (h : Ptr s T x p) : Tg s T p := by
  obtain ⟨o, h⟩ := h
  cases s
  · exact h.1.2.1
  · exact h.1.1
  · exact h.2
  · exact h.1.1
  · exact ⟨h.1.1, fun _ => by rw [h.1.2.1]; exact h.1⟩
  · exact ⟨h.1.1, fun e => absurd (e.symm.trans (by rw [h.1.2]; exact o.1)) one_ne⟩
  · refine ⟨h.1.2.1, fun e => ?_⟩
    have e' := h.1.2.2
    rw [e'] at e ⊢
    obtain ⟨-, -, z, l, c⟩ := o.2 e
    exact ⟨h.1.2.1, e', z, l.trans h.1.1, c⟩
theorem Tg.nd {s : Slot} (h : Tg s T x) : Nd T x := by
  cases s
  exacts [.inl h, .inl h, .inr (.inl h), .inl h, .inr (.inr h), .inr (.inr h), .inr (.inr h)]
theorem Ptr.nd {s : Slot} (h : Ptr s T x p) : Nd T p := h.tg.nd
theorem Lst.uq {C : 𝔐.N → Prop} (a : Lst T C p) (b : Lst T C q) (l : p < slo T) (l' : q < slo T) : p = q := le_antisymm (b.2 p l a.1) (a.2 q l' b.1)
theorem Fst.uq {C : 𝔐.N → Prop} (a : Fst T C p) (b : Fst T C q) (l : p < slo T) (l' : q < slo T) : p = q := le_antisymm (a.2 q l' b.1) (b.2 p l a.1)
/-- A pointer leads to one row. -/
theorem ptr_fn {s : Slot} (h : Ptr s T x p) (h' : Ptr s T x q) : p = q := by
  have l := h.nd.lt.1; have l' := h'.nd.lt.1
  obtain ⟨-, h⟩ := h; obtain ⟨-, h'⟩ := h'
  cases s
  exacts [Lst.uq h h' l l', Lst.uq h h' l l', Fst.uq h.1 h'.1 l l', Lst.uq h h' l l', Fst.uq h h' l l', Fst.uq h h' l l', Fst.uq h h' l l']
/-- **No row is reached by two pointers.** -/
theorem ptr_uq {s s' : Slot} (h : Ptr s T x p) (h' : Ptr s' T x' p) : s = s' ∧ x = x' := by
  have t := h.tg; have t' := h'.tg
  have pl := h.nd.lt.1
  have lx := h.1.nd.lt.1; have lx' := h'.1.nd.lt.1
  -- pieces
  have pp {x x'} (o : Pc T x) (h : P1 T x p) (o' : Pc T x') (h' : P1 T x' p) (lx : x < slo T) : ¬ x < x' := fun l =>
    absurd (h'.2 x lx ⟨l, o, by rw [← h.1.2.2, h'.1.2.2]⟩) (not_le.mpr h.1.1)
  have p12 {x x'} (o : Pc T x) (h : P1 T x p) (h' : P2 T x' p) (lx : x < slo T) : False :=
    absurd (h'.2 x lx ⟨o, by rw [← h.1.2.2]; exact h'.1.2⟩) (not_le.mpr h.1.1)
  have p1k {x x'} (o : Pc T x) (h : P1 T x p) (h' : K1 T x' p) (lx : x < slo T) : False :=
    absurd (h'.2 x lx ⟨o, by rw [← h.1.2.2]; exact h'.1.2⟩) (not_le.mpr h.1.1)
  have p2k {x x'} (h : P2 T x p) (o' : Kd T x') (h' : K1 T x' p) : False := by
    have := h.1.2.1; rw [h'.1.2.1, o'.1.1] at this; exact two_ne.2 this.symm
  -- kid rows
  have nn {x x'} (h : Nx T x p) (h' : Nx T x' p) (o' : Pc T x' ∨ Kd T x') (lx' : x' < slo T) : ¬ x < x' := fun l =>
    absurd (h.1.2 x' lx' ⟨l, o'.elim (fun o => o.1) fun o => o.1, by rw [← h'.1.1.2.2, h.1.1.2.2]⟩) (not_le.mpr h'.1.1.1)
  -- link rows
  have l22 {x x'} (h : L2 T x p) (o' : Ln T x') (h' : L2 T x' p) (lx' : x' < slo T) : ¬ x < x' := fun l =>
    absurd (h.2 x' lx' ⟨l, o'.1, by rw [← h'.1.2.2, h.1.2.2]⟩) (not_le.mpr h'.1.1)
  have k1' {x x'} (o : Kd T x) (h : K2 T x p) (o' : Ln T x') (h' : L1 T x' p) : False := by
    have := o.1.1; rw [← h.1.2.1, h'.1.2, o'.1] at this; exact one_ne this.symm
  have k2' {x x'} (o : Kd T x) (h : K2 T x p) (o' : Ln T x') (h' : L2 T x' p) (lx' : x' < slo T) : False := by
    have e : Nm T x' = x := by rw [← h'.1.2.2, h.1.2.1]
    have := o'.2 (by rw [e]; exact o.1.1)
    rw [e] at this
    exact absurd (h.2 x' lx' this) (not_le.mpr h'.1.1)
  have l12 {x x'} (h : L1 T x p) (o' : Ln T x') (h' : L2 T x' p) (lx' : x' < slo T) : False :=
    absurd (h.2 x' lx' ⟨o'.1, by rw [← h'.1.2.2, h.1.2]⟩) (not_le.mpr h'.1.1)
  have K := kinds (T := T) (x := p)
  obtain ⟨o, h⟩ := h; obtain ⟨o', h'⟩ := h'
  cases s <;> cases s'
  case p1.p1 => exact ⟨rfl, le_antisymm (not_lt.mp (pp o' h' o h lx')) (not_lt.mp (pp o h o' h' lx))⟩
  case p1.p2 => exact (p12 o h h' lx).elim
  case p1.k1 => exact (p1k o h h' lx).elim
  case p2.p1 => exact (p12 o' h' h lx').elim
  case p2.p2 => exact ⟨rfl, h.1.2.2.symm.trans h'.1.2.2⟩
  case p2.k1 => exact (p2k h o' h').elim
  case k1.p1 => exact (p1k o' h' h lx').elim
  case k1.p2 => exact (p2k h' o h).elim
  case k1.k1 => exact ⟨rfl, h.1.2.1.symm.trans h'.1.2.1⟩
  case nx.nx => exact ⟨rfl, le_antisymm (not_lt.mp (nn h' h o lx)) (not_lt.mp (nn h h' o' lx'))⟩
  case k2.k2 => exact ⟨rfl, h.1.2.1.symm.trans h'.1.2.1⟩
  case k2.l1 => exact (k1' o h o' h').elim
  case k2.l2 => exact (k2' o h o' h' lx').elim
  case l1.k2 => exact (k1' o' h' o h).elim
  case l1.l1 => exact ⟨rfl, h.1.2.symm.trans h'.1.2⟩
  case l1.l2 => exact (l12 h o' h' lx').elim
  case l2.k2 => exact (k2' o' h' o h lx).elim
  case l2.l1 => exact (l12 h' o h lx).elim
  case l2.l2 => exact ⟨rfl, le_antisymm (not_lt.mp (l22 h' o h lx)) (not_lt.mp (l22 h o' h' lx'))⟩
  all_goals exfalso
  all_goals first | exact (K.1 t).1 t' | exact (K.1 t).2 t' | exact (K.1 t').1 t | exact (K.1 t').2 t | exact K.2 t t' | exact K.2 t' t

/-! ### The parent -/

open Classical in
/-- The first x < B with the property P, or 0. -/
noncomputable def fsn (B : 𝔐.N) (P : 𝔐.N → Prop) : 𝔐.N := pd (fir B fun x => if P x then x + 1 else 0)
theorem fsn_spec {B : 𝔐.N} {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (h : ∃ x, x < B ∧ P x) : fsn B P < B ∧ P (fsn B P) := by
  classical
  have hg : Fn fun v : Fin 1 → 𝔐.N => if P (v 0) then v 0 + 1 else 0 := .ite hP (by rdd) (.const _)
  rcases fir_spec (g := fun x => if P x then x + 1 else 0) hg B with ⟨i, l, e, ne, -⟩ | ⟨-, e⟩
  · beta_reduce at e
    have hi : P i := by by_contra c; rw [if_neg c] at e; exact ne e.symm
    rw [if_pos hi] at e
    have : fsn B P = i := by rw [fsn]; convert pd_succ i; exact e.symm
    rw [this]; exact ⟨l, hi⟩
  · obtain ⟨x, l, hx⟩ := h
    have := e x l
    beta_reduce at this
    rw [if_pos hx] at this; exact absurd this (succ_ne_zero _)
theorem Fn.fsn {n : ℕ} {B : (Fin n → 𝔐.N) → 𝔐.N} (hB : Fn B) {P : (Fin n → 𝔐.N) → 𝔐.N → Prop} (hP : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => P (fun i => w i.succ) (w 0)) : Fn fun v => fsn (B v) (P v) := by
  classical
  have := Fn.fir hB (g := fun v x => if P v x then x + 1 else 0) (.ite hP (by rdd) (.const _))
  unfold Rcm.fsn
  convert this.pd using 3
/-- **The parent row of p**: the row that has a pointer to p; 0 if there is none. -/
noncomputable def par (T p : 𝔐.N) : 𝔐.N := fsn (slo T) fun x => ∃ s, Ptr s T x p
theorem fn_par : Fn fun v : Fin 2 → 𝔐.N => par (v 0) (v 1) := by
  unfold par
  exact Fn.fsn (P := fun v x => ∃ s, Ptr s (v 0) x (v 1)) (by rdd [fn_slo.app1]) (sig_exs fun s => (sig_Ptr s).ap3 (.var 1) (.var 0) (.var 2))
attribute [local irreducible] par
theorem ptr_par {s : Slot} (h : Ptr s T x p) : par T p = x := by
  rw [par]
  obtain ⟨-, s', h'⟩ := fsn_spec (𝔐 := 𝔐) (B := slo T) (P := fun x => ∃ s, Ptr s T x p) (sig_exs fun s => (sig_Ptr s).ap3 (.const _) (.var 0) (.const _)) ⟨x, h.1.nd.lt.1, s, h⟩
  exact (ptr_uq h' h).2
theorem par_ptr (h : par T p ≠ 0) : ∃ s, Ptr s T (par T p) p := by
  by_contra c
  apply h
  classical
  have hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => ∃ s, Ptr s T (v 0) p := sig_exs fun s => (sig_Ptr s).ap3 (.const _) (.var 0) (.const _)
  have hg : Fn fun v : Fin 1 → 𝔐.N => if ∃ s, Ptr s T (v 0) p then v 0 + 1 else 0 := .ite hP (by rdd) (.const _)
  rcases fir_spec (g := fun x => if ∃ s, Ptr s T x p then x + 1 else 0) hg (slo T) with ⟨i, l, e, ne, -⟩ | ⟨e, -⟩
  · by_cases hi : ∃ s, Ptr s T i p
    · obtain ⟨s, hs⟩ := hi
      exact absurd ⟨s, by rw [ptr_par hs]; exact hs⟩ c
    · beta_reduce at e; rw [if_neg hi] at e; exact absurd e.symm ne
  · rw [par, fsn]
    convert pd_zero (𝔐 := 𝔐) using 2
theorem par_zero (T : 𝔐.N) : par T 0 = 0 := by
  by_contra c
  obtain ⟨s, h⟩ := par_ptr c
  exact h.nd.lt.2 rfl

theorem itp_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) ∧ ∀ T w n, F T w n = if n = 0 then w else par T (F T w (pd n)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_call (𝔐 := 𝔐) (μ := fun x => snd x) (s := fun x => pair (fst x) (pd (snd x))) (h := fun x y => if snd x = 0 then snd (fst x) else par (fst (fst x)) y)
    (by rdd) (by tdd) (by tdd [fn_par.app2])
  refine ⟨fun T w n => F (pair (pair T w) n), by rdd [hF.app1], fun T w n => ?_⟩
  obtain ⟨y, h, val⟩ := e (pair (pair T w) n)
  simp only [fst_pair, snd_pair] at h val
  beta_reduce
  rw [h]; split_ifs with c
  · rfl
  · rw [val (pd_lt c)]
/-- n steps up from w. -/
noncomputable def itp (T w n : 𝔐.N) : 𝔐.N := itp_ex.choose T w n
theorem fn_itp : Fn fun v : Fin 3 → 𝔐.N => itp (v 0) (v 1) (v 2) := itp_ex.choose_spec.1
@[simp] theorem itp_zero (T w : 𝔐.N) : itp T w 0 = w := (itp_ex.choose_spec.2 T w 0).trans (if_pos rfl)
theorem itp_succ (T w n : 𝔐.N) : itp T w (n + 1) = par T (itp T w n) := by have := itp_ex.choose_spec.2 T w (n + 1); rwa [if_neg (succ_ne_zero _), pd_succ] at this
theorem itp_par (T w n : 𝔐.N) : itp T w (n + 1) = itp T (par T w) n := by
  refine strong1 (R := fun n => itp T w (n + 1) = itp T (par T w) n) (by rdd [fn_itp.app3, fn_par.app2]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [itp_succ, itp_zero, itp_zero]
  · rw [itp_succ, ih n (lt_succ_self n), itp_succ]
theorem itp_null (T n : 𝔐.N) : itp T 0 n = 0 := by
  refine strong1 (R := fun n => itp T 0 n = 0) (by rdd [fn_itp.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [itp_zero]
  · rw [itp_succ, ih n (lt_succ_self n), par_zero]
/-- w is y, or it is reached from y by pointers. -/
def Blw (T y w : 𝔐.N) : Prop := ∃ n, itp T w n = y
theorem Blw.refl (T y : 𝔐.N) : Blw T y y := ⟨0, itp_zero _ _⟩
theorem Blw.step {s : Slot} (h : Ptr s T y p) (k : Blw T p w) : Blw T y w := by
  obtain ⟨n, e⟩ := k; exact ⟨n + 1, by rw [itp_succ, e, ptr_par h]⟩

/-! ### The relation -/

/-- The root of the rows T: the last piece that names the first row. -/
def Rot (T r : 𝔐.N) : Prop := r < slo T ∧ Lst T (cR T) r
/-- i is a node row at the root or below it. -/
def Dn (T i : 𝔐.N) : Prop := ∃ r, Rot T r ∧ Blw T r i
/-- The same kind. -/
def SK (T i T' x : 𝔐.N) : Prop := Pc T i ∧ Pc T' x ∨ Kd T i ∧ Kd T' x ∨ Ln T i ∧ Ln T' x
theorem sig_SK : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => SK (v 0) (v 1) (v 2) (v 3) := by unfold SK; rdd [sig_Pc.ap2, sig_Kd.ap2, sig_Ln.ap2]
/-- The level of p minus that of i is at most the level of w minus that of x, if p is a piece or a kid row. -/
def Lvc (T i p T' x w : 𝔐.N) : Prop := Sh T p = 1 → ∀ l, l < slo T → ∀ m, m < slo T → ∀ l', l' < slo T' → ∀ m', m' < slo T' → Lv T i l → Lv T p m → Lv T' x l' → Lv T' w m' → m + l' ≤ m' + l
theorem sig_Lvc : Sig0 𝔐 fun v : Fin 6 → 𝔐.N => Lvc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by unfold Lvc; rdd [fn_Sh.app2, fn_slo.app1, sig_Lv.ap3]
/-- **f is a covering map from the node rows of T to those of T'.** -/
structure CM (T T' : 𝔐.N) (f : 𝔐.N → 𝔐.N) : Prop where
  rt : ∀ r, Rot T r → ∃ r', Rot T' r' ∧ Blw T' r' (f r) ∧ ∀ l m, Lv T r l → Lv T' (f r) m → l ≤ m
  kd : ∀ i, Dn T i → SK T i T' (f i)
  st : ∀ s i p, Dn T i → Ptr s T i p → ∃ q, Ptr s T' (f i) q ∧ Blw T' q (f p) ∧ Lvc T i p T' (f i) (f p)
end

end LogicUnity.CrossRepo.WeakBase.Rcm
