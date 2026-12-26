import LogicUnity.CrossRepo.RoadFootOnesUp

/-!
# Values for lists of bounds: rows with their parts, in Buchholz's notation

For `RoadFootAll`. A value `Vl` is a sum of terms of levels ≤ l together with the list of all terms that ever stood in it (sums swallow). `dG j y` is the
collapse of y to level j, D_j (M + ω^y), M the greatest argument of a part of level ≥ j. `Fa q z x y`: x < y, and each part of x is no greater than a part
of y or of z, or has a level ≥ q and lies below the collapse of y. `Fa.d`: then the collapse falls. `gc q a V`: a grade a and the collapse of V to level q in one
term of level q + 1.
-/

namespace LogicUnity.CrossRepo.RoadFootAllTerms
open RnDilatorIteratedCollapse (CNF cnf_lt_iff)
open RoadFootBuchholz RoadFootBuchholz.Bz Ordinal
open RoadFootZerosUp (ma le_ma ma_or dn dn_spec H H_spec H_mono om om_lt gi_pos gi_pl lt_of_arg arg_of_lt arg_le pl_mono)
open RoadFootOnesUp (om_gi)

class Tp {X : Type} [LinearOrder X] {l : ℕ} (B : Bz (l + 1) X) : Prop where
  le : ∀ x, B.lv x ≤ l + 1
variable {X : Type} [LinearOrder X] [WellFoundedLT X] {l : ℕ} (B : Bz (l + 1) X) [hB : Tp B]

/-- Lists of terms closed under subterms, as far as arguments count. -/
structure Nf (p : List X) : Prop where
  lev : ∀ y ∈ p, B.lv y ≤ l
  nf : ∀ y ∈ p, ∀ j ≤ B.lv y, ∀ σ, Gi B.lv B.arg j (B.arg y) σ → ∃ y' ∈ p, j ≤ B.lv y' ∧ σ ≤ B.arg y'
structure Vl where
  v : CNF X
  p : List X
  ok : Nf B p
  sub : ∀ y ∈ v.1, y ∈ p
structure En where
  x : X
  p : List X
  ok : Nf B p
  mem : x ∈ p
noncomputable def o1 : X := dn B hB.le 0 nl
theorem o1_spec : B.lv (o1 B) = 0 ∧ B.arg (o1 B) = nl := dn_spec B hB.le (B.ex 0 (Nat.zero_le _) _ fun _ g => absurd (gi_pos B g) (lt_irrefl _))
/-- e lies below a term of the list of the same level. -/
def Cv (p : List X) (e : X) : Prop := (∃ e' ∈ p, B.lv e = B.lv e' ∧ e ≤ e') ∨ e ≤ o1 B
variable {B}
omit [WellFoundedLT X] hB in
theorem lv_mono {x y : X} (h : x ≤ y) : B.lv x ≤ B.lv y := by
  rcases h.lt_or_eq with h | rfl
  · rcases (B.lt_iff _ _).1 h with h | h <;> omega
  · exact le_rfl
omit [WellFoundedLT X] hB in
theorem lt_lv {x y : X} (h : B.lv x < B.lv y) : x < y := (B.lt_iff _ _).2 (.inl h)
omit [WellFoundedLT X] hB in
theorem le_of_arg {x y : X} (e : B.lv x = B.lv y) (h : B.arg x ≤ B.arg y) : x ≤ y := not_lt.1 fun q => (arg_of_lt e.symm q).not_ge h
theorem Cv.of {p e} (h : e ∈ p) : Cv B p e := .inl ⟨e, h, rfl, le_rfl⟩
theorem Cv.sub {p p' e} (h : Cv B p e) (s : ∀ y ∈ p, y ∈ p') : Cv B p' e := h.imp_left fun ⟨e', a, b⟩ => ⟨e', s _ a, b⟩
theorem Cv.trans {p p' e} (h : Cv B p e) (s : ∀ y ∈ p, B.lv y = B.lv e → Cv B p' y) : Cv B p' e := by
  rcases h with ⟨e', a, b, c⟩ | h
  · rcases s e' a b.symm with ⟨e2, a2, b2, c2⟩ | h
    · exact .inl ⟨e2, a2, b.trans b2, c.trans c2⟩
    · exact .inr (c.trans h)
  · exact .inr h
theorem o1_arg {e : X} (h : e ≤ o1 B) : B.lv e = 0 ∧ B.arg e = nl := by
  have h0 : B.lv e = 0 := by have := lv_mono (B := B) h; rw [(o1_spec B).1] at this; omega
  exact ⟨h0, le_antisymm ((o1_spec B).2 ▸ arg_le (h0.trans (o1_spec B).1.symm) h) (nl_le _)⟩
omit [WellFoundedLT X] hB in
theorem ma_anti {j k} (h : j ≤ k) (p : List X) : ma B k p ≤ ma B j p := by
  rcases ma_or B k p with e | ⟨y, h1, h2, e⟩
  · rw [e]; exact nl_le _
  · rw [e]; exact le_ma B h1 (h.trans h2)
omit [WellFoundedLT X] hB in
theorem ma_lt {j} {p : List X} {τ : CNF X} (h0 : nl < τ) (h : ∀ y ∈ p, j ≤ B.lv y → B.arg y < τ) : ma B j p < τ := by
  rcases ma_or B j p with e | ⟨y, h1, h2, e⟩
  · rw [e]; exact h0
  · rw [e]; exact h y h1 h2
omit hB in
theorem pl_sg_le {a b : CNF X} {y : X} (h : a < pl b (sg y)) : pl a (sg y) ≤ pl b (sg y) := by
  rw [← os_mono.lt_iff_lt, os_pl, os_sg] at h
  rw [← os_mono.le_iff_le, os_pl, os_pl, os_sg]
  rcases le_total (os a) (os b) with q | q
  · exact add_le_add_left q _
  · obtain ⟨δ, e⟩ := exists_add_of_le q
    rw [e] at h ⊢
    rw [add_assoc, pw_abs ((add_lt_add_iff_left _).1 h) le_rfl]
omit [WellFoundedLT X] hB in
theorem Nf.app {p p' : List X} (h : Nf B p) (h' : Nf B p') : Nf B (p ++ p') :=
  ⟨fun y hy => (List.mem_append.1 hy).elim (h.lev y) (h'.lev y), fun y hy j hj σ g => (List.mem_append.1 hy).elim
    (fun a => let ⟨y', u, v⟩ := h.nf y a j hj σ g; ⟨y', List.mem_append_left _ u, v⟩) fun a => let ⟨y', u, v⟩ := h'.nf y a j hj σ g; ⟨y', List.mem_append_right _ u, v⟩⟩
omit [WellFoundedLT X] hB in
theorem Nf.gi {p : List X} (h : Nf B p) {v : CNF X} (s : ∀ y ∈ v.1, y ∈ p) {j σ} (g : Gi B.lv B.arg j v σ) : ∃ y' ∈ p, j ≤ B.lv y' ∧ σ ≤ B.arg y' := by
  cases g with
  | mk a b => exact ⟨_, s _ a, b, le_rfl⟩
  | go a b c => exact h.nf _ (s _ a) _ b _ c

/-! ### Entries -/
variable (B) in
/-- x may stand behind M in an argument, M the greatest argument in p. -/
def Okx (p : List X) (x : X) : Prop := ∀ j ≤ l, ∀ σ, Gi B.lv B.arg j (sg x) σ → σ < pl (ma B l p) (sg x) ∨ ∃ y ∈ p, j ≤ B.lv y ∧ σ ≤ B.arg y
section mk
variable {k : ℕ} (hk : k ≤ l) {p : List X} (h : Nf B p) {x : X} (hx : Okx B p x)
include hk h hx
theorem en_gi {j σ} (hj : j ≤ k) (g : Gi B.lv B.arg j (pl (ma B k p) (sg x)) σ) : σ < pl (ma B k p) (sg x) ∨ ∃ y ∈ p, B.lv y < k ∧ j ≤ B.lv y ∧ σ ≤ B.arg y := by
  have dich : (∃ y ∈ p, j ≤ B.lv y ∧ σ ≤ B.arg y) → σ < pl (ma B k p) (sg x) ∨ ∃ y ∈ p, B.lv y < k ∧ j ≤ B.lv y ∧ σ ≤ B.arg y := by
    rintro ⟨y, h1, h2, h3⟩
    rcases lt_or_ge (B.lv y) k with q | q
    · exact .inr ⟨y, h1, q, h2, h3⟩
    · exact .inl ((h3.trans (le_ma B h1 q)).trans_lt (lt_pl _ _))
  rcases gi_pl B g with g | g
  · rcases ma_or B k p with e | ⟨y, h1, h2, e⟩
    · rw [e] at g; exact absurd (gi_pos B g) (lt_irrefl _)
    · rw [e] at g; exact dich (h.nf y h1 j (hj.trans h2) σ g)
  · rcases hx j (hj.trans hk) σ g with g | g
    · exact .inl (g.trans_le (pl_mono (ma_anti hk p)))
    · exact dich g
theorem mk_spec : B.lv (dn B hB.le k (pl (ma B k p) (sg x))) = k ∧ B.arg (dn B hB.le k (pl (ma B k p) (sg x))) = pl (ma B k p) (sg x) :=
  dn_spec B hB.le (B.ex k (hk.trans (Nat.le_succ l)) _ fun _ g => (en_gi hk h hx le_rfl g).resolve_right fun ⟨_, _, h1, h2, _⟩ => absurd h1 (not_lt.2 h2))
noncomputable def mkE : En B where
  x := dn B hB.le k (pl (ma B k p) (sg x))
  p := dn B hB.le k (pl (ma B k p) (sg x)) :: p.filter fun y => B.lv y < k
  mem := List.mem_cons_self
  ok := by
    obtain ⟨h1, h2⟩ := mk_spec hk h hx
    have mem : ∀ y ∈ p, B.lv y < k → y ∈ dn B hB.le k (pl (ma B k p) (sg x)) :: p.filter fun y => B.lv y < k := fun y a b =>
      List.mem_cons_of_mem _ (List.mem_filter.2 ⟨a, by simpa using b⟩)
    refine ⟨fun y hy => ?_, fun y hy j hj σ g => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [h1]; exact hk
      · exact h.lev y (List.mem_filter.1 hy).1
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [h1] at hj; rw [h2] at g
        rcases en_gi hk h hx hj g with q | ⟨y, a, b, c, d⟩
        · exact ⟨_, List.mem_cons_self, by rw [h1]; exact hj, by rw [h2]; exact q.le⟩
        · exact ⟨y, mem y a b, c, d⟩
      · obtain ⟨y', a, b, c⟩ := h.nf y (List.mem_filter.1 hy).1 j hj σ g
        rcases lt_or_ge (B.lv y') k with q | q
        · exact ⟨y', mem y' a q, b, c⟩
        · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
          · rw [h1]; have := (List.mem_filter.1 hy).2; simp only [decide_eq_true_eq] at this; omega
          · rw [h2]; exact (c.trans (le_ma B a q)).trans (lt_pl _ _).le
theorem mk_lv : B.lv (mkE hk h hx).x = k := (mk_spec hk h hx).1
theorem mk_arg : B.arg (mkE hk h hx).x = pl (ma B k p) (sg x) := (mk_spec hk h hx).2
theorem mk_mem {e} : e ∈ (mkE hk h hx).p ↔ e = (mkE hk h hx).x ∨ e ∈ p ∧ B.lv e < k := by
  change e ∈ _ :: _ ↔ _
  rw [List.mem_cons, List.mem_filter, decide_eq_true_iff]; rfl
end mk

theorem Vl.lw (y : Vl B) : RoadFootZerosUp.Lw B y.v := fun e he => y.ok.lev e (y.sub e he)
theorem okH (y : Vl B) : Okx B y.p (H B hB.le y.v) := fun j hj σ g => by
  have e : RoadFootZerosUp.E B hB.le 0 y.v = H B hB.le y.v := if_pos (Nat.zero_le _)
  rw [← e] at g ⊢
  rcases RoadFootZerosUp.E_gi B hB.le y.lw hj g with g | g
  · refine .inl (g _ ?_)
    rcases B.mx_or l y.v with e | g
    · rw [e]; exact nl_le _
    · obtain ⟨y', a, b, c⟩ := y.ok.gi y.sub g
      exact c.trans (le_ma B a b)
  · exact .inr (y.ok.gi y.sub g)
/-- The collapse to level j. -/
noncomputable def dG (j : ℕ) (y : Vl B) : En B := mkE (min_le_right j l) y.ok (okH y)
theorem d_lv {j} (h : j ≤ l) (y : Vl B) : B.lv (dG j y).x = j := (mk_lv _ _ _).trans (min_eq_left h)
theorem d_arg {j} (h : j ≤ l) (y : Vl B) : B.arg (dG j y).x = pl (ma B j y.p) (sg (H B hB.le y.v)) := (mk_arg _ _ _).trans (by rw [min_eq_left h])
theorem d_mem {j} (h : j ≤ l) {y : Vl B} {e} : e ∈ (dG j y).p ↔ e = (dG j y).x ∨ e ∈ y.p ∧ B.lv e < j := by
  have m := min_eq_left h; exact (mk_mem (min_le_right j l) y.ok (okH y) (e := e)).trans (or_congr Iff.rfl (and_congr Iff.rfl (by rw [m])))
theorem o1_lt {j} (h : j ≤ l) (y : Vl B) : o1 B < (dG j y).x := by
  rcases Nat.eq_zero_or_pos j with rfl | p
  · refine lt_of_arg (by rw [(o1_spec B).1, d_lv h]) ?_
    rw [(o1_spec B).2, d_arg h]; exact (nl_le _).trans_lt (lt_pl _ _)
  · exact lt_lv (B := B) (by rw [(o1_spec B).1, d_lv h]; exact p)
/-- A part lies below the collapse to its level. -/
theorem Cv.lt {y : Vl B} {e} (h : Cv B y.p e) (he : B.lv e ≤ l) : e < (dG (B.lv e) y).x := by
  rcases h with ⟨e', a, b, c⟩ | h
  · refine lt_of_arg (d_lv he y).symm ?_
    rw [d_arg he]; exact ((arg_le b c).trans (le_ma B a b.le)).trans_lt (lt_pl _ _)
  · exact h.trans_lt (o1_lt he y)
theorem d_core {j} (hj : j ≤ l) {x y : Vl B} (h : ∀ e ∈ x.p, j ≤ B.lv e → e < (dG (B.lv e) y).x) : ma B j x.p < pl (ma B j y.p) (sg (H B hB.le y.v)) :=
  ma_lt ((nl_le _).trans_lt (lt_pl _ _)) fun e he hl => by
    have q := x.ok.lev e he
    have := arg_of_lt (d_lv q y).symm (h e he hl)
    rw [d_arg q] at this
    exact this.trans_le (pl_mono (ma_anti hl _))
theorem d_lt {j} (hj : j ≤ l) {x y : Vl B} (hv : x.v < y.v) (h : ∀ e ∈ x.p, j ≤ B.lv e → e < (dG (B.lv e) y).x) : (dG j x).x < (dG j y).x := by
  refine lt_of_arg (by rw [d_lv hj, d_lv hj]) ?_
  rw [d_arg hj, d_arg hj]
  exact pl_sg_lt (d_core hj h) (H_mono B hB.le x.lw y.lw hv)
theorem d_le {j} (hj : j ≤ l) {x y : Vl B} (hv : x.v ≤ y.v) (h : ∀ e ∈ x.p, j ≤ B.lv e → e < (dG (B.lv e) y).x) : (dG j x).x ≤ (dG j y).x := by
  rcases hv.lt_or_eq with g | g
  · exact (d_lt hj g h).le
  · refine le_of_arg (B := B) (by rw [d_lv hj, d_lv hj]) ?_
    have := d_core hj h
    rw [d_arg hj, d_arg hj, g]; exact pl_sg_le this

/-! ### Sums -/
noncomputable def A (x : Vl B) (s : En B) : Vl B := ⟨pl x.v (sg s.x), x.p ++ s.p, x.ok.app s.ok, fun y hy => (mem_pl _ hy).elim (fun h => List.mem_append_left _ (x.sub y h))
  fun h => List.mem_append_right _ (by rw [List.mem_singleton.1 h]; exact s.mem)⟩
theorem mem_A {x : Vl B} {s : En B} {e} : e ∈ (A x s).p ↔ e ∈ x.p ∨ e ∈ s.p := List.mem_append
theorem lt_A (x : Vl B) (s) : x.v < (A x s).v := lt_pl _ _
theorem A_lt {x x' : Vl B} {s s' : En B} (h : s.x < s'.x) (k : x.v < (A x' s').v) : (A x s).v < (A x' s').v := pl_sg_lt k h
theorem A_le {x : Vl B} {s s' : En B} (h : s.x ≤ s'.x) : (A x s).v ≤ (A x s').v := by
  rcases h.lt_or_eq with h | h
  · exact (pl_lt.2 (sg_lt h)).le
  · change pl _ _ ≤ pl _ _; rw [h]
theorem Cv.lf {x : Vl B} {s : En B} {e} (h : Cv B x.p e) : Cv B (A x s).p e := h.sub fun _ a => mem_A.2 (.inl a)
theorem Cv.rt {x : Vl B} {s : En B} {e} (h : Cv B s.p e) : Cv B (A x s).p e := h.sub fun _ a => mem_A.2 (.inr a)
noncomputable def oG : En B := ⟨o1 B, [o1 B], ⟨fun y hy => by rw [List.mem_singleton.1 hy, (o1_spec B).1]; exact Nat.zero_le _, fun y hy j _ σ g => by
  rw [List.mem_singleton.1 hy, (o1_spec B).2] at g; exact absurd (gi_pos B g) (lt_irrefl _)⟩, List.mem_cons_self⟩
theorem cv_o {e} (h : Cv B (oG (B := B)).p e) : e ≤ o1 B := by
  rcases h with ⟨e', a, _, b⟩ | h
  · rw [List.mem_singleton.1 a] at b; exact b
  · exact h
theorem Cv.o {p e} (h : Cv B (oG (B := B)).p e) : Cv B p e := .inr (cv_o h)
theorem cv_d {k} {b : Vl B} (hk : k ≤ l) {e} (h : Cv B (dG k b).p e) : (B.lv e = k ∧ e ≤ (dG k b).x) ∨ (B.lv e < k ∧ Cv B b.p e) ∨ e ≤ o1 B := by
  rcases h with ⟨e', a, c, d⟩ | h
  · rcases (d_mem hk).1 a with rfl | ⟨a, u⟩
    · exact .inl ⟨c.trans (d_lv hk b), d⟩
    · exact .inr (.inl ⟨c ▸ u, .inl ⟨e', a, c, d⟩⟩)
  · exact .inr (.inr h)
theorem cv_d1 {k} {b : Vl B} (hk : k ≤ l) {e} (q : B.lv e = k) (h : e ≤ (dG k b).x) : Cv B (dG k b).p e := .inl ⟨_, (dG k b).mem, q.trans (d_lv hk b).symm, h⟩
theorem cv_d2 {k} {b : Vl B} (hk : k ≤ l) {e} (q : B.lv e < k) (h : Cv B b.p e) : Cv B (dG k b).p e := by
  rcases h with ⟨e', a, c, d⟩ | h
  · exact .inl ⟨e', (d_mem hk).2 (.inr ⟨a, c ▸ q⟩), c, d⟩
  · exact .inr h

/-! ### Comparing values -/
def Le (q : ℕ) (x y : Vl B) : Prop := x.v ≤ y.v ∧ ∀ e ∈ x.p, Cv B y.p e ∨ q ≤ B.lv e ∧ e < (dG (B.lv e) y).x
def Fa (q : ℕ) (z : En B) (x y : Vl B) : Prop := x.v < y.v ∧ ∀ e ∈ x.p, Cv B y.p e ∨ Cv B z.p e ∨ q ≤ B.lv e ∧ e < (dG (B.lv e) y).x
def Sf (z s' s : En B) : Prop := s'.x < s.x ∧ ∀ e ∈ s'.p, Cv B s.p e ∨ Cv B z.p e
theorem Le.refl {q} (x : Vl B) : Le q x x := ⟨le_rfl, fun _ h => .inl (.of h)⟩
theorem Le.dm {q j} {x y : Vl B} (h : Le q x y) (hl : j ≤ l) : q ≤ j → (dG j x).x ≤ (dG j y).x := fun _ =>
  d_le hl h.1 fun e he _ => (h.2 e he).elim (fun c => c.lt (x.ok.lev e he)) (·.2)
theorem Le.cv {q} {x y : Vl B} (h : Le q x y) {e} (c : Cv B x.p e) : Cv B y.p e ∨ q ≤ B.lv e ∧ e < (dG (B.lv e) y).x := by
  rcases c with ⟨e', a, b, c⟩ | c
  · rcases h.2 e' a with h | h
    · exact .inl (Cv.trans (.inl ⟨e', List.mem_singleton_self e', b, c⟩ : Cv B [e'] e) fun y hy _ => by rw [List.mem_singleton.1 hy]; exact h)
    · rw [← b] at h; exact .inr ⟨h.1, c.trans_lt h.2⟩
  · exact .inl (.inr c)
theorem Le.trans {q} {x y w : Vl B} (h : Le q x y) (h' : Le q y w) : Le q x w := ⟨h.1.trans h'.1, fun e he => by
  rcases h.2 e he with a | a
  · exact h'.cv a
  · exact .inr ⟨a.1, a.2.trans_le (h'.dm (x.ok.lev e he) a.1)⟩⟩
theorem Le.wk {q q'} {x y : Vl B} (h : Le q x y) (k : q' ≤ q) : Le q' x y := ⟨h.1, fun e he => (h.2 e he).imp_right fun h => ⟨k.trans h.1, h.2⟩⟩
theorem le_A {q} (x : Vl B) (s) : Le q x (A x s) := ⟨(lt_A x s).le, fun _ h => .inl (Cv.of h).lf⟩
theorem Fa.le {q z} {x y w : Vl B} (h : Fa q z x y) (h' : Le q y w) : Fa q z x w := ⟨h.1.trans_le h'.1, fun e he => by
  rcases h.2 e he with a | a | a
  · exact (h'.cv a).imp_right .inr
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨a.1, a.2.trans_le (h'.dm (x.ok.lev e he) a.1)⟩)⟩
theorem Fa.wk {q q' z} {x y : Vl B} (h : Fa q z x y) (k : q' ≤ q) : Fa q' z x y :=
  ⟨h.1, fun e he => (h.2 e he).imp_right (Or.imp_right fun h => ⟨k.trans h.1, h.2⟩)⟩
def Gq (q : ℕ) (z : En B) (y : Vl B) : Prop := ∀ e, Cv B z.p e → Cv B y.p e ∨ q ≤ B.lv e ∧ e < (dG (B.lv e) y).x
theorem Fa.shut {q q' z} {x y : Vl B} (h : Fa q z x y) (g : Gq q' z y) (k : q' ≤ q) : Fa q' oG x y := ⟨h.1, fun e he => by
  rcases h.2 e he with a | a | a
  · exact .inl a
  · exact (g e a).imp_right .inr
  · exact .inr (.inr ⟨k.trans a.1, a.2⟩)⟩
theorem Fa.toLe {q} {x y : Vl B} (h : Fa q oG x y) : Le q x y := ⟨h.1.le, fun e he => (h.2 e he).elim .inl (Or.elim · (fun h => .inl h.o) .inr)⟩
theorem Fa.mk' {q z} {x y : Vl B} {s s' : En B} (h : s'.x < s.x) (k : x.v < (A y s).v)
    (hx : ∀ e ∈ x.p, Cv B (A y s).p e ∨ Cv B z.p e ∨ q ≤ B.lv e ∧ e < (dG (B.lv e) (A y s)).x)
    (hs : ∀ e ∈ s'.p, Cv B (A y s).p e ∨ Cv B z.p e ∨ q ≤ B.lv e ∧ e < (dG (B.lv e) (A y s)).x) : Fa q z (A x s') (A y s) :=
  ⟨A_lt h k, fun e he => (mem_A.1 he).elim (hx e) (hs e)⟩
theorem Sf.fa {q z s' s} (h : Sf z s' s) (y : Vl B) : Fa q z (A y s') (A y s) :=
  .mk' h.1 (lt_A _ _) (fun _ he => .inl (Cv.of he).lf) fun e he => (h.2 e he).elim (fun h => .inl h.rt) fun h => .inr (.inl h)
theorem Sf.fa2 {q z s' s} (h : Sf z s' s) {x y : Vl B} (hx : Fa q z x (A y s)) : Fa q z (A x s') (A y s) :=
  .mk' h.1 hx.1 hx.2 fun e he => (h.2 e he).elim (fun h => .inl h.rt) fun h => .inr (.inl h)
theorem fa_A {q} (M : Vl B) (s) : Fa q oG M (A M s) := ⟨lt_A _ _, fun _ he => .inl (Cv.of he).lf⟩
/-- **The collapse falls.** -/
theorem Fa.d {q z j} {x y : Vl B} (h : Fa q z x y) (hj : j ≤ q) (hq : j ≤ l) (hz : ∀ e, B.lv e ≤ l → j ≤ B.lv e → Cv B z.p e → e < (dG (B.lv e) y).x) :
    Sf z (dG j x) (dG j y) := by
  have f : (dG j x).x < (dG j y).x := d_lt hq h.1 fun e he hl => by
    have q := x.ok.lev e he
    rcases h.2 e he with h | h | h
    · exact h.lt q
    · exact hz e q hl h
    · exact h.2
  refine ⟨f, fun e he => ?_⟩
  rcases (d_mem hq).1 he with rfl | ⟨a, b⟩
  · exact .inl (cv_d1 hq (d_lv hq x) f.le)
  · rcases h.2 e a with h | h | h
    · exact .inl (cv_d2 hq b h)
    · exact .inr h
    · omega

/-! ### Debts -/
def Sz (z : En B) (j : ℕ) : Prop := (∀ b : Vl B, z.x < (dG j b).x) ∧ ∀ e, j ≤ B.lv e → Cv B z.p e → ∀ b : Vl B, B.lv e ≤ l → e < (dG (B.lv e) b).x
theorem sz_o {j} (h : j ≤ l) : Sz (oG (B := B)) j := ⟨fun b => o1_lt h b, fun _ _ he b q => (cv_o he).trans_lt (o1_lt q b)⟩
theorem sz_d {i j} (h : i < j) (hj : j ≤ l) (b : Vl B) : Sz (dG i b) j := by
  refine ⟨fun b' => lt_lv (B := B) (by rw [d_lv (by omega), d_lv hj]; exact h), fun e h1 he b' q => ?_⟩
  rcases cv_d (k := i) (by omega) he with ⟨a, _⟩ | ⟨a, _⟩ | a
  · omega
  · omega
  · exact a.trans_lt (o1_lt q b')
theorem ent {z : En B} {j} (hj : j ≤ l) (hz : Sz z j) {x y : Vl B} (h : Fa l z x y) : Sf z (dG j x) (dG j y) := h.d hj hj fun e a b c => hz.2 e b c y a
theorem Fa.dq {q k} (hk : k ≤ q) (hq : q ≤ l) {x y : Vl B} (f : Fa q oG x y) : Sf oG (dG k x) (dG k y) := f.d hk (hk.trans hq) fun _ q _ h => (cv_o h).trans_lt (o1_lt q y)

/-! ### Seen from level k -/
def Ld (k : ℕ) (x y : Vl B) : Prop := (dG k x).x ≤ (dG k y).x ∧ ∀ e ∈ x.p, B.lv e < k → Cv B y.p e
theorem Ld.refl {k} (x : Vl B) : Ld k x x := ⟨le_rfl, fun _ h _ => .of h⟩
theorem Ld.cv {k} {x y : Vl B} (h : Ld k x y) {e} (c : Cv B x.p e) (q : B.lv e < k) : Cv B y.p e := c.trans fun y hy a => h.2 y hy (a ▸ q)
theorem Ld.trans {k} {x y w : Vl B} (h : Ld k x y) (h' : Ld k y w) : Ld k x w := ⟨h.1.trans h'.1, fun e he q => h'.cv (h.2 e he q) q⟩
theorem Le.ld {k} {x y : Vl B} (h : Le k x y) (hk : k ≤ l) : Ld k x y := ⟨h.dm hk le_rfl, fun e he q => (h.2 e he).resolve_right (by omega)⟩
theorem le_in {k} (hk : k ≤ l) {x W : Vl B} {s' s : En B} (g : Le l (A x s) W) (hs : s'.x ≤ s.x)
    (hp : ∀ e ∈ s'.p, Cv B s.p e ∨ k ≤ B.lv e ∧ e < (dG (B.lv e) W).x) : Le k (A x s') W :=
  ⟨(A_le hs).trans g.1, fun e he => by
    rcases mem_A.1 he with he | he
    · exact (g.cv (Cv.of he).lf).imp_right fun h => ⟨hk.trans h.1, h.2⟩
    · rcases hp e he with h | h
      · exact (g.cv h.rt).imp_right fun h => ⟨hk.trans h.1, h.2⟩
      · exact .inr h⟩
theorem cv_z {q} (hq : q ≤ l) {V Vs : Vl B} (hd : Ld q V Vs) {e} (h : Cv B (dG q V).p e) : Cv B (dG q Vs).p e := by
  rcases cv_d hq h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact cv_d1 hq h1 (h2.trans hd.1)
  · exact cv_d2 hq h1 (hd.cv h2 h1)
  · exact .inr h
theorem gq_ld {i} (hi : i ≤ l) {x w y : Vl B} (h : Fa i oG x w) (g : Ld i w y) : Gq i (dG i x) y := fun e he => by
  rcases cv_d hi he with ⟨a, b⟩ | ⟨a, b⟩ | a
  · refine .inr ⟨a.ge, ?_⟩
    rw [a]; exact (b.trans_lt (h.dq le_rfl hi).1).trans_le g.1
  · exact .inl (g.cv ((h.toLe.cv b).resolve_right (by omega)) a)
  · exact .inl (.inr a)
theorem gq_d' {i} (hi : i ≤ l) {x w y : Vl B} (g : Ld i x w) (h : Fa i oG w y) : Gq i (dG i x) y := fun e he => by
  rcases cv_d hi he with ⟨a, b⟩ | ⟨a, b⟩ | a
  · refine .inr ⟨a.ge, ?_⟩
    rw [a]; exact (b.trans g.1).trans_lt (h.dq le_rfl hi).1
  · exact .inl ((h.toLe.cv (g.cv b a)).resolve_right (by omega))
  · exact .inl (.inr a)
theorem gq_d {i} (hi : i ≤ l) {x y : Vl B} (h : Fa i oG x y) : Gq i (dG i x) y := gq_d' hi (.refl _) h

/-! ### Grades below the top level -/
theorem lwx {x : X} (h : B.lv x ≤ l) : RoadFootZerosUp.Lw B (sg x) := fun y hy => by rw [List.mem_singleton.1 hy]; exact h
theorem om_mono {a a'} (h : a < a') : om B hB.le a < om B hB.le a' := lt_of_le_of_lt (le_pl' _ (sg (o1 B))) (om_lt B hB.le (lwx (by rw [(o1_spec B).1]; exact Nat.zero_le _)) h)
theorem om_spec {k} (hk : k ≤ l) (a) : B.lv (dn B hB.le k (om B hB.le a)) = k ∧ B.arg (dn B hB.le k (om B hB.le a)) = om B hB.le a :=
  dn_spec B hB.le (B.ex k (by omega) _ fun σ g => by
    rw [om_gi g]
    cases a with
    | zero => exact absurd (gi_pos B g) (lt_irrefl _)
    | succ a => exact lt_of_le_of_lt (nl_le _) (om_mono (Nat.lt_succ_self a)))
theorem gc_spec {q} (hq : q < l) (a) (V : Vl B) : B.lv (dn B hB.le (q + 1) (pl (om B hB.le a) (sg (dG q V).x))) = q + 1 ∧
    B.arg (dn B hB.le (q + 1) (pl (om B hB.le a) (sg (dG q V).x))) = pl (om B hB.le a) (sg (dG q V).x) :=
  dn_spec B hB.le (B.ex (q + 1) (by omega) _ fun σ g => by
    rcases gi_pl B g with g | g
    · rw [om_gi g]; exact (nl_le _).trans_lt (lt_pl _ _)
    · have := d_lv hq.le V
      cases g with
      | mk a b => rw [List.mem_singleton.1 a] at b; omega
      | go a b _ => rw [List.mem_singleton.1 a] at b; omega)
/-- The term D_k (Ω · a) alone. -/
noncomputable def ome (k : ℕ) (hk : k ≤ l) (a : ℕ) : En B := ⟨dn B hB.le k (om B hB.le a), [dn B hB.le k (om B hB.le a)], ⟨fun y hy => by
  rw [List.mem_singleton.1 hy, (om_spec hk a).1]; exact hk, fun y hy j hj σ g => by
    rw [List.mem_singleton.1 hy, (om_spec hk a).2] at g
    rw [List.mem_singleton.1 hy] at hj
    exact ⟨_, List.mem_cons_self, hj, by rw [om_gi g]; exact nl_le _⟩⟩, List.mem_cons_self⟩
/-- A child as seen from a closed kind: grade a, and the collapse of the row to level q. -/
noncomputable def gc (q a : ℕ) (V : Vl B) : En B := if hq : q < l then
  ⟨dn B hB.le (q + 1) (pl (om B hB.le a) (sg (dG q V).x)), dn B hB.le (q + 1) (pl (om B hB.le a) (sg (dG q V).x)) :: (dG q V).p, by
    obtain ⟨h1, h2⟩ := gc_spec hq a V
    refine ⟨fun y hy => ?_, fun y hy j hj σ g => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [h1]; exact hq
      · exact (dG q V).ok.lev y hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [h2] at g
        rcases gi_pl B g with g | g
        · exact ⟨_, List.mem_cons_self, hj, by rw [om_gi g]; exact nl_le _⟩
        · obtain ⟨y', a, b⟩ := (dG q V).ok.gi (v := sg (dG q V).x) (fun y hy => by rw [List.mem_singleton.1 hy]; exact (dG q V).mem) g
          exact ⟨y', List.mem_cons_of_mem _ a, b⟩
      · obtain ⟨y', a, b⟩ := (dG q V).ok.nf y hy j hj σ g; exact ⟨y', List.mem_cons_of_mem _ a, b⟩, List.mem_cons_self⟩ else oG
/-- The least contents of a closed kind k. -/
noncomputable def ek (q a : ℕ) : En B := if hq : q < l then ome (q + 1) hq a else oG
section
variable {q : ℕ} (hq : q < l)
include hq
theorem gc_lv (a) (V : Vl B) : B.lv (gc q a V).x = q + 1 := by unfold gc; rw [dif_pos hq]; exact (gc_spec hq a V).1
theorem gc_arg (a) (V : Vl B) : B.arg (gc q a V).x = pl (om B hB.le a) (sg (dG q V).x) := by unfold gc; rw [dif_pos hq]; exact (gc_spec hq a V).2
theorem gc_mem {a} {V : Vl B} {e} : e ∈ (gc q a V).p ↔ e = (gc q a V).x ∨ e ∈ (dG q V).p := by unfold gc; rw [dif_pos hq]; exact List.mem_cons
theorem ek_lv (a) : B.lv (ek (B := B) q a).x = q + 1 := by unfold ek; rw [dif_pos hq]; exact (om_spec hq a).1
theorem ek_arg (a) : B.arg (ek (B := B) q a).x = om B hB.le a := by unfold ek; rw [dif_pos hq]; exact (om_spec hq a).2
theorem ek_mem {a e} : e ∈ (ek (B := B) q a).p ↔ e = (ek (B := B) q a).x := by unfold ek; rw [dif_pos hq]; exact List.mem_singleton
theorem om_d {a a'} (V : Vl B) (h : a < a') : pl (om B hB.le a) (sg (dG q V).x) < om B hB.le a' := om_lt B hB.le (lwx (by rw [d_lv hq.le]; exact hq.le)) h
theorem gc_gc {a a'} (V V' : Vl B) (h : a < a') : (gc q a V).x < (gc q a' V').x := lt_of_arg (by rw [gc_lv hq, gc_lv hq]) (by
  rw [gc_arg hq, gc_arg hq]; exact (om_d hq V h).trans_le (le_pl' _ _))
theorem gc_ek {a a'} (V : Vl B) (h : a < a') : (gc q a V).x < (ek (B := B) q a').x := lt_of_arg (by rw [gc_lv hq, ek_lv hq]) (by rw [gc_arg hq, ek_arg hq]; exact om_d hq V h)
theorem ek_ek {a a'} (h : a < a') : (ek (B := B) q a).x < (ek (B := B) q a').x := lt_of_arg (by rw [ek_lv hq, ek_lv hq]) (by rw [ek_arg hq, ek_arg hq]; exact om_mono h)
theorem ek_gc {a a'} (V : Vl B) (h : a < a') : (ek (B := B) q a).x < (gc q a' V).x := lt_of_arg (by rw [ek_lv hq, gc_lv hq]) (by
  rw [ek_arg hq, gc_arg hq]; exact (om_mono h).trans_le (le_pl' _ _))
theorem Sf.gc {z : En B} {V' V} (h : Sf z (dG q V') (dG q V)) {a a'} (k : a ≤ a') : Sf z (gc q a V') (gc q a' V) := by
  have f : (RoadFootAllTerms.gc q a V').x < (RoadFootAllTerms.gc q a' V).x := by
    rcases k.lt_or_eq with k | rfl
    · exact gc_gc hq _ _ k
    · exact lt_of_arg (by rw [gc_lv hq, gc_lv hq]) (by rw [gc_arg hq, gc_arg hq]; exact pl_lt.2 (sg_lt h.1))
  refine ⟨f, fun e he => ?_⟩
  rcases (gc_mem hq).1 he with rfl | he
  · exact .inl (.inl ⟨_, (gc_mem hq).2 (.inl rfl), by rw [gc_lv hq, gc_lv hq], f.le⟩)
  · exact (h.2 e he).imp_left fun c => c.sub fun y hy => (gc_mem hq).2 (.inr hy)
end
variable (B) in
/-- s lies above all children of grades up to i. -/
def Big (q i : ℕ) (s : X) : Prop := q + 1 ≤ B.lv s ∧ (∀ a ≤ i, ∀ V : Vl B, pl (om B hB.le a) (sg (dG q V).x) < B.arg s) ∧ om B hB.le i < B.arg s
omit [WellFoundedLT X] hB in
theorem lt_of_big {x s : X} {q} (e : B.lv x = q + 1) (h : q + 1 ≤ B.lv s) (h' : B.arg x < B.arg s) : x < s := by
  rcases h.lt_or_eq with r | r
  · exact lt_lv (B := B) (by omega)
  · exact lt_of_arg (e.trans r) h'
theorem big_ek {q} (hq : q < l) {i k} (h : i < k) : Big B q i (ek (B := B) q k).x := by
  refine ⟨(ek_lv hq k).ge, ?_⟩
  rw [ek_arg hq]; exact ⟨fun a h' V => om_d hq V (by omega), om_mono h⟩
theorem big_gc {q} (hq : q < l) (i) (V : Vl B) : Big B q i (gc q (i + 1) V).x := by
  refine ⟨(gc_lv hq _ V).ge, ?_⟩
  rw [gc_arg hq]; exact ⟨fun a h' W => (om_d hq W (by omega)).trans_le (le_pl' _ _), (om_mono (Nat.lt_succ_self i)).trans_le (le_pl' _ _)⟩
theorem big_ome {q} (hq : q < l) {i n} (h : i < n) : Big B q i (ome (B := B) l le_rfl n).x := by
  refine ⟨by rw [show B.lv (ome (B := B) l le_rfl n).x = l from (om_spec le_rfl n).1]; exact hq, ?_⟩
  rw [show B.arg (ome (B := B) l le_rfl n).x = om B hB.le n from (om_spec le_rfl n).2]
  exact ⟨fun a h' V => om_d hq V (by omega), om_mono h⟩
variable (B) in
def nv : Vl B := ⟨nl, [], ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, fun _ h => (nomatch h)⟩

/-! ### Contents of the last kinds -/
open RoadFootOnesUp (Nu gr gr_lt ofs mem_ofs)
variable (B) in
/-- Contents of a kind above the last one with a bound from 2 on: a sum of terms Ω^a · e. -/
structure Vt where
  v : CNF X
  p : List X
  ok : Nf B p
  sub : ∀ y ∈ v.1, ∃ a, ∃ e ∈ p, y = gr B hB.le a e
theorem okT (ν : ℕ → ℕ) (r) {v : CNF X} {p : List X} (ok : Nf B p) (sub : ∀ y ∈ v.1, ∃ a, ∃ e ∈ p, y = gr B hB.le a e) :
    Okx B p (B.tp hB.le (pl (ofs B hB.le ν r) v)) := fun j hj σ g => by
  set x := B.tp hB.le (pl (ofs B hB.le ν r) v) with hx
  have lx : B.lv x = l + 1 := lv_tp B hB.le _
  have ax : B.arg x = pl (ofs B hB.le ν r) v := arg_tp B hB.le _
  have top : B.arg x < sg x := B.arg_lt hB.le _ lx
  have fin : ∀ {σ}, σ < sg x → σ < pl (ma B l p) (sg x) := fun h => h.trans_le (le_pl _ _)
  have hi : ∀ y ∈ (B.arg x).1, B.lv y = l + 1 → B.arg y < sg x := fun y hy h => (B.nf x _ (.mk hy (by omega))).trans top
  have n0 : (nl : CNF X) < sg x := nl_lt_sg _
  cases g with
  | mk a b => rw [List.mem_singleton.1 a]; exact .inl (fin top)
  | go a b c =>
    rw [List.mem_singleton.1 a] at c
    have split : ∀ y ∈ (B.arg x).1, (B.lv y = l + 1 ∧ ∃ a, B.arg y = om B hB.le a) ∨ ∃ a, ∃ e ∈ p, y = gr B hB.le a e := fun y hy => by
      rw [ax] at hy
      rcases mem_pl _ hy with hy | hy
      · obtain ⟨a, rfl⟩ := mem_ofs B hB.le ν hy; exact .inl ⟨lv_tp B hB.le _, a, arg_tp B hB.le _⟩
      · exact .inr (sub y hy)
    cases c with
    | @mk _ y m l' =>
      rcases split y m with ⟨h, _⟩ | ⟨a, e, he, h⟩
      · exact .inl (fin (hi y m h))
      · cases a with
        | zero => subst h; exact .inr ⟨_, he, l', le_rfl⟩
        | succ a => exact .inl (fin (hi y m (by rw [h]; exact lv_tp B hB.le _)))
    | @go _ y _ m l' c =>
      rcases split y m with ⟨h, a, h'⟩ | ⟨a, e, he, h⟩
      · rw [h'] at c; rw [om_gi c]; exact .inl (fin n0)
      · cases a with
        | zero => subst h; exact .inr (ok.nf _ he _ l' _ c)
        | succ a =>
          rw [h, gr, arg_tp] at c
          rcases gi_pl B c with c | c
          · rw [om_gi c]; exact .inl (fin n0)
          · cases c with
            | mk a b => rw [List.mem_singleton.1 a] at b ⊢; exact .inr ⟨_, he, b, le_rfl⟩
            | go a b c => rw [List.mem_singleton.1 a] at b c; exact .inr (ok.nf _ he _ b _ c)
/-- The entry of a point of the r-th of these kinds, with contents E, behind M. The parts of M count. -/
noncomputable def dT (ν : ℕ → ℕ) (r : ℕ) (M : Vl B) (E : Vt B) : En B := mkE le_rfl (M.ok.app E.ok) (okT ν r (M.ok.app E.ok) (v := E.v) fun y hy =>
  let ⟨a, e, h, h'⟩ := E.sub y hy; ⟨a, e, List.mem_append_right _ h, h'⟩)
section dT
variable {ν : ℕ → ℕ} {r r' : ℕ} {M M' : Vl B} {E E' : Vt B}
theorem t_lv : B.lv (dT ν r M E).x = l := mk_lv _ _ _
theorem t_arg : B.arg (dT ν r M E).x = pl (ma B l (M.p ++ E.p)) (sg (B.tp hB.le (pl (ofs B hB.le ν r) E.v))) := mk_arg _ _ _
theorem t_mem {e} : e ∈ (dT ν r M E).p ↔ e = (dT ν r M E).x ∨ (e ∈ M.p ∨ e ∈ E.p) ∧ B.lv e < l := (mk_mem _ _ _).trans (by rw [List.mem_append]; rfl)
theorem t_ge {e} (h : e ∈ M.p ∨ e ∈ E.p) (q : B.lv e = l) : B.arg e < B.arg (dT ν r M E).x := by
  rw [t_arg]; exact (le_ma B (List.mem_append.2 h) q.ge).trans_lt (lt_pl _ _)
theorem t_cv {e} (h : Cv B (M.p ++ E.p) e) (q : B.lv e ≤ l) : Cv B (dT ν r M E).p e := by
  rcases h with ⟨e', a, c, d⟩ | h
  · have a := List.mem_append.1 a
    rcases q.lt_or_eq with q | q
    · exact .inl ⟨e', t_mem.2 (.inr ⟨a, c ▸ q⟩), c, d⟩
    · refine .inl ⟨_, (dT ν r M E).mem, q.trans t_lv.symm, d.trans (lt_of_arg (B := B) ?_ (t_ge a (c.symm.trans q))).le⟩
      rw [← c, q, t_lv]
  · exact .inr h
theorem t_cvlt {e} (h : Cv B (M.p ++ E.p) e) (q : B.lv e = l) : B.arg e < B.arg (dT ν r M E).x := by
  rcases h with ⟨e', a, b, c⟩ | c
  · exact (arg_le b c).trans_lt (t_ge (List.mem_append.1 a) (b.symm.trans q))
  · rw [(o1_arg c).2, t_arg]; exact (nl_le _).trans_lt (lt_pl _ _)
/-- How such entries are compared. -/
theorem t_lt {τ : X} (e : B.lv τ = l) (hp : ∀ e, e ∈ M'.p ∨ e ∈ E'.p → B.lv e = l → B.arg e < B.arg τ) {a : CNF X} {y : X} (ha : B.arg τ = pl a (sg y))
    (l' : B.tp hB.le (pl (ofs B hB.le ν r') E'.v) < y) : (dT ν r' M' E').x < τ := by
  refine lt_of_arg (t_lv.trans e.symm) ?_
  rw [t_arg]
  have : ma B l (M'.p ++ E'.p) < B.arg τ := ma_lt (by rw [ha]; exact (nl_le _).trans_lt (lt_pl _ _)) fun y hy q => hp y (List.mem_append.1 hy) (le_antisymm ((M'.ok.app E'.ok).lev y hy) q)
  rw [ha] at this ⊢
  exact pl_sg_lt this l'
end dT
noncomputable def At (E0 : Vt B) (a : ℕ) (s : En B) : Vt B := ⟨pl E0.v (sg (gr B hB.le a s.x)), E0.p ++ s.p, E0.ok.app s.ok, fun y hy => by
  rcases mem_pl _ hy with h | h
  · obtain ⟨a, e, h1, h2⟩ := E0.sub y h; exact ⟨a, e, List.mem_append_left _ h1, h2⟩
  · exact ⟨a, s.x, List.mem_append_right _ s.mem, List.mem_singleton.1 h⟩⟩
variable (B) in
def nt : Vt B := ⟨nl, [], ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, fun _ h => (nomatch h)⟩
def LeT (x y : Vt B) : Prop := x.v ≤ y.v ∧ ∀ e ∈ x.p, Cv B y.p e
def FaT (z : En B) (x y : Vt B) : Prop := x.v < y.v ∧ ∀ e ∈ x.p, Cv B y.p e ∨ Cv B z.p e
theorem LeT.refl (x : Vt B) : LeT x x := ⟨le_rfl, fun _ h => .of h⟩
theorem LeT.cv {x y : Vt B} (h : LeT x y) {e} (c : Cv B x.p e) : Cv B y.p e := c.trans fun y hy _ => h.2 y hy
theorem LeT.trans {x y w : Vt B} (h : LeT x y) (h' : LeT y w) : LeT x w := ⟨h.1.trans h'.1, fun e he => h'.cv (h.2 e he)⟩
theorem FaT.le {z} {x y w : Vt B} (h : FaT z x y) (h' : LeT y w) : FaT z x w := ⟨h.1.trans_le h'.1, fun e he => (h.2 e he).imp_left h'.cv⟩
theorem mem_At {x : Vt B} {a} {s : En B} {e} : e ∈ (At x a s).p ↔ e ∈ x.p ∨ e ∈ s.p := List.mem_append
theorem le_At (x : Vt B) (a s) : LeT x (At x a s) := ⟨(lt_pl _ _).le, fun _ h => .of (mem_At.2 (.inl h))⟩
theorem fa_At {z} (x : Vt B) (a s) : FaT z x (At x a s) := ⟨lt_pl _ _, fun _ h => .inl (.of (mem_At.2 (.inl h)))⟩
theorem at_fa {z s' s : En B} {x y : Vt B} {a a'} (hs : B.lv s'.x ≤ l) (h : Sf z s' s) (k : a ≤ a') (hx : FaT z x (At y a' s)) : FaT z (At x a s') (At y a' s) :=
  ⟨pl_sg_lt hx.1 (gr_lt B hB.le hs k h.1), fun e he => (mem_At.1 he).elim (hx.2 e) fun he => (h.2 e he).imp_left fun c => c.sub fun _ a => mem_At.2 (.inr a)⟩
/-- Debts have no parts of level l. -/
def Szt (z : En B) : Prop := ∀ e, B.lv e = l → Cv B z.p e → e ≤ o1 B
theorem szt_o : Szt (oG (B := B)) := fun _ _ => cv_o
theorem szt_d {i} (h : i < l) (V : Vl B) : Szt (dG i V) := fun e q he => by
  rcases cv_d h.le he with ⟨a, _⟩ | ⟨a, _⟩ | a
  · omega
  · omega
  · exact a
theorem t_fall {ν : ℕ → ℕ} {r} {z : En B} (hz : Szt z) {E' E : Vt B} (h : FaT z E' E) (M : Vl B) : Sf z (dT ν r M E') (dT ν r M E) := by
  have p : ∀ e, e ∈ M.p ∨ e ∈ E'.p → B.lv e = l → B.arg e < B.arg (dT ν r M E).x := fun e he q => by
    have big : ∀ {e}, B.lv e = l → Cv B (M.p ++ E.p) e → B.arg e < B.arg (dT ν r M E).x := fun {e} q c => by
      rcases c with ⟨e', a, b, c⟩ | c
      · exact (arg_le b c).trans_lt (t_ge (List.mem_append.1 a) (b.symm.trans q))
      · rw [(o1_arg c).2, t_arg]; exact (nl_le _).trans_lt (lt_pl _ _)
    rcases he with he | he
    · exact t_ge (.inl he) q
    · rcases h.2 e he with c | c
      · exact big q (c.sub fun _ a => List.mem_append_right _ a)
      · exact big q (.inr (hz e q c))
  have f := t_lt (ν := ν) (r' := r) (M' := M) (E' := E') t_lv p t_arg ((B.tp_lt hB.le).2 (pl_lt.2 h.1))
  refine ⟨f, fun e he => ?_⟩
  rcases t_mem.1 he with rfl | ⟨he | he, q⟩
  · exact .inl (.inl ⟨_, (dT ν r M E).mem, t_lv.trans t_lv.symm, f.le⟩)
  · exact .inl (.of (t_mem.2 (.inr ⟨.inl he, q⟩)))
  · exact (h.2 e he).imp_left fun c => t_cv (c.sub fun _ a => List.mem_append_right _ a) q.le
end LogicUnity.CrossRepo.RoadFootAllTerms
