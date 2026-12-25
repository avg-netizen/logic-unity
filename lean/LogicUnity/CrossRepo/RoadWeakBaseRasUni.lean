import LogicUnity.CrossRepo.RoadWeakBaseRasCla

/-!
# WEAK BASE: the clauses for the order of the sums determine χ, in every model of RCA₀

* **`sat_iff_lt`**: if a function E of the model satisfies the clauses `cla` of `RoadWeakBaseRasCla`, then E x y = 1 exactly if x and y are sums and x is before y. **`sat_unique`**: E x y = χ(x, y) for all x and all y ≠ 0.
  At y = 0 the clauses speak only of the entries of the table, and E is χ at those that say "x is before y" (`rt_all`); nothing is stated here for the other values at (x, 0).
* `Ok A x e`: the calls that the value of e at x needs are correct. `ok_val`: then the clauses give the value of e at x. The functions are done one after the other, by induction on the sum of the arguments.

This is said of functions of a model, inside the model: E has to be in the model. It is not a statement about provability in S + TI.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ras
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (L L_inj)
open Pg (evl bd mem_sub)
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The calls that the value of e at x needs satisfy A. -/
def Ok (A : ℕ → 𝔐.N → Prop) (x : 𝔐.N) : Pg → Prop
  | .a => True | .n _ => True | .s e => Ok A x e | .p e => Ok A x e | .c e q => Ok A x e ∧ Ok A x q | .h e => Ok A x e | .t e => Ok A x e
  | .l x1 x2 x3 x4 => Ok A x x1 ∧ Ok A x x2 ∧ (evl Fs x x1 < evl Fs x x2 → Ok A x x3) ∧ (¬ evl Fs x x1 < evl Fs x x2 → Ok A x x4) | .f j e => Ok A x e ∧ A j (evl Fs x e)

section
variable {E : 𝔐.N → 𝔐.N → 𝔐.N}
/-- The entry for the function number j at x is the right one. -/
def Rt (E : 𝔐.N → 𝔐.N → 𝔐.N) (j : ℕ) (x : 𝔐.N) : Prop := E (cons (cd (bd j)) x) 0 = Fs j x + (1 + 1)
def s3 (a b c d : 𝔐.N) : ℕ → 𝔐.N | 0 => a | 1 => b | 2 => c | 3 => d | _ => 0
theorem pair_or (n : 𝔐.N) : n = 0 ∨ (∃ a b, n = cons a b) ∨ ∃ k j, n = Ram.np k j + 1 := by
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · exact .inl rfl
  · rcases Ram.np_or n with ⟨a, b, rfl⟩ | ⟨k, j, rfl⟩; exacts [.inr (.inl ⟨a, b, rfl⟩), .inr (.inr ⟨k, j, rfl⟩)]
/-- **If the calls are right, the clauses give the value.** -/
theorem ok_val (hS : Sat E) {x : 𝔐.N} (e : Pg) : e ∈ pgs → Ok (Rt E) x e → E (cons (cd e) x) 0 = evl Fs x e + (1 + 1) := by
  have S {q : Pg} (h : q ∈ pgs) (c) (hc : c ∈ Tt.cl q) (σ : ℕ → 𝔐.N) : Ch' E σ c := hS c (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨q, h, hc⟩))) σ
  induction e with
  | a => intro h _; simpa [Tt.cl, Tt.is, evl, s3] using S h _ (List.mem_singleton.mpr rfl) (s3 x 0 0 0)
  | n k => intro h _; simpa [Tt.cl, Tt.is, evl, s3, val_numT] using S h _ (List.mem_singleton.mpr rfl) (s3 x 0 0 0)
  | s e i =>
    intro h o; have i := i (pgs_sub h (by simp [Pg.sub, mem_sub])) o
    simpa [Tt.is, Tt.no, evl, s3, i] using S h _ (List.mem_singleton.mpr rfl) (s3 x (evl Fs x e) 0 0)
  | p e i =>
    intro h o; have i := i (pgs_sub h (by simp [Pg.sub, mem_sub])) o
    rcases zero_or_succ (evl Fs x e) with k | ⟨n, k⟩
    · simpa [Tt.is, Tt.no, evl, s3, i, k] using S h _ (List.mem_cons_self ..) (s3 x 0 0 0)
    · simpa [Tt.is, Tt.no, evl, s3, i, k] using S h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (s3 x n 0 0)
  | c e q i j =>
    intro h o; have i := i (pgs_sub h (by simp [Pg.sub, mem_sub])) o.1; have j := j (pgs_sub h (by simp [Pg.sub, mem_sub])) o.2
    simpa [Tt.is, Tt.no, evl, s3, i, j] using S h _ (List.mem_singleton.mpr rfl) (s3 x (evl Fs x e) (evl Fs x q) 0)
  | h e i =>
    intro h o; have i := i (pgs_sub h (by simp [Pg.sub, mem_sub])) o
    rcases pair_or (evl Fs x e) with k | ⟨a, b, k⟩ | ⟨a, b, k⟩
    · simpa [Tt.is, Tt.no, evl, s3, i, k, le_antisymm (hd_le (0 : 𝔐.N)) _root_.zero_le] using S h _ (List.mem_cons_self ..) (s3 x 0 0 0)
    · simpa [Tt.is, Tt.no, evl, s3, i, k] using S h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (s3 x a b 0)
    · simpa [Tt.is, Tt.no, evl, s3, i, k, (np_fst a b).1] using S h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (s3 x a b 0)
  | t e i =>
    intro h o; have i := i (pgs_sub h (by simp [Pg.sub, mem_sub])) o
    rcases pair_or (evl Fs x e) with k | ⟨a, b, k⟩ | ⟨a, b, k⟩
    · simpa [Tt.is, Tt.no, evl, s3, i, k, le_antisymm (tl_le (0 : 𝔐.N)) _root_.zero_le] using S h _ (List.mem_cons_self ..) (s3 x 0 0 0)
    · simpa [Tt.is, Tt.no, evl, s3, i, k] using S h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (s3 x a b 0)
    · simpa [Tt.is, Tt.no, evl, s3, i, k, (np_fst a b).2] using S h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (s3 x a b 0)
  | l x1 x2 x3 x4 i1 i2 i3 i4 =>
    intro h o
    have i1 := i1 (pgs_sub h (by simp [Pg.sub, mem_sub])) o.1; have i2 := i2 (pgs_sub h (by simp [Pg.sub, mem_sub])) o.2.1
    by_cases c : evl Fs x x1 < evl Fs x x2
    · have i3 := i3 (pgs_sub h (by simp [Pg.sub, mem_sub])) (o.2.2.1 c)
      obtain ⟨d, k⟩ := (lt_iff _ _).mp c
      simpa [Tt.is, Tt.no, evl, s3, i1, i2, i3, k, lt_succ_add] using S h _ (List.mem_cons_self ..) (s3 x (evl Fs x x1) d (evl Fs x x3))
    · have i4 := i4 (pgs_sub h (by simp [Pg.sub, mem_sub])) (o.2.2.2 c)
      obtain ⟨d, k⟩ := le_iff_exists_add.mp (not_lt.mp c)
      simpa [Tt.is, Tt.no, evl, s3, i1, i2, i4, k] using S h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (s3 x (evl Fs x x2) d (evl Fs x x4))
  | f j e i =>
    intro h o; have i := i (pgs_sub h (by simp [Pg.sub, mem_sub])) o.1
    have r := o.2; unfold Rt at r
    simpa [Tt.is, Tt.no, evl, s3, i, r] using S h _ (List.mem_singleton.mpr rfl) (s3 x (evl Fs x e) (Fs j (evl Fs x e)) 0)
theorem rt_of (hS : Sat E) {j : ℕ} (hj : j < 12) {x : 𝔐.N} (o : Ok (Rt E) x (bd j)) : Rt E j x := by rw [Rt, ok_val hS _ (bd_mem hj) o, ← fs_bd]

/-! ### The parts of the bodies -/

section
open Pg
variable {A : ℕ → 𝔐.N → Prop} {w : 𝔐.N} {e e' x y v : Pg} {j : ℕ}
theorem okn (k : ℕ) : Ok A w (.n k) := trivial
theorem okz (h : Ok A w e) (k : evl Fs w e = 0 → Ok A w x) (l : evl Fs w e ≠ 0 → Ok A w y) : Ok A w (z e x y) := by
  refine ⟨h, trivial, fun c => k ?_, fun c => l ?_⟩
  · rwa [evl, L1, lt1] at c
  · rwa [evl, L1, lt1] at c
theorem okse (h : Ok A w e) (k : Ok A w x) (l : Ok A w y) (m : Ok A w v) : Ok A w (se e x y v) := ⟨h, trivial, fun _ => k, fun _ => ⟨h, trivial, fun _ => l, fun _ => m⟩⟩
theorem oksw (h : Ok A w e) : Ok A w (sw e) := okse h trivial trivial trivial
theorem oke (h : Ok A w e) (h' : Ok A w e') (k : Ok A w x) (l : Ok A w y) : Ok A w (Pg.eq e e' x y) := ⟨h, h', fun _ => l, fun _ => ⟨h', h, fun _ => l, fun _ => k⟩⟩
theorem oka (h : Ok A w x) (k : evl Fs w x ≠ 0 → Ok A w y) : Ok A w (an x y) := okz h (fun _ => trivial) k
theorem okl (h : Ok A w e) (h' : Ok A w e') (k : Ok A w x) (l : Ok A w y) : Ok A w (.l e e' x y) := ⟨h, h', fun _ => k, fun _ => l⟩
theorem okg (h : Ok A w x) (k : Ok A w y) (l : A j (cons (evl Fs w x) (evl Fs w y))) : Ok A w (g j x y) := ⟨⟨h, k⟩, l⟩
end
section
open Pg
variable {u v : 𝔐.N}
theorem cons_big (x y : 𝔐.N) : x + y < cons x y := by
  rcases zero_or_succ (x + y) with h | ⟨n, h⟩
  · rw [h]; exact pos_iff_ne_zero.mpr (cons_ne _ _)
  · refine lt_of_le_of_lt ?_ (lt_succ_self (pair x y))
    refine le_trans ?_ (show (x + y) * (x + y) ≤ pair x y from le_self_add)
    rw [h]; exact le_mul_of_one_le_right _root_.zero_le (by exact le_add_self)
/-- The label of a move and one of its parts. -/
theorem hd_tl_lt {u : 𝔐.N} (h : u ≠ 0) : hd u + tl u < u := by
  rcases pair_or u with k | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · exact absurd k h
  · rw [hd_cons, tl_cons]; exact cons_big a b
  · rw [(np_fst a b).1, (np_fst a b).2, _root_.add_zero]; exact pos_iff_ne_zero.mpr h
theorem z0 : hd (0 : 𝔐.N) = 0 ∧ tl (0 : 𝔐.N) = 0 := ⟨le_antisymm (hd_le 0) _root_.zero_le, le_antisymm (tl_le 0) _root_.zero_le⟩

variable (hE : Fn fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) (hS : Sat E)
include hE in
theorem sig_rt (j : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Rt E j (v 0) := by unfold Rt; tdd [hE.app2, (fn_Fs j).app1]
/-- An expression without calls. -/
macro "nc" : tactic => `(tactic| (simp only [Pg.e1, Pg.e2, Pg.e3, Pg.o, Pg.x, Pg.at', Ok, and_self]))
include hE hS
/-- The comparison of the exponents. -/
theorem rt2 (u v : 𝔐.N) : Rt E 2 (cons u v) := by
  refine ind_sum2 (R := fun u v => Rt E 2 (cons u v)) ((sig_rt hE 2).ap1 (by tdd)) (fun u v ih => ?_) u v
  refine rt_of hS (by norm_num) (okz (by nc) (fun _ => okz (by nc) (fun _ => okn _) fun _ => okn _) fun h => okz (by nc) (fun _ => okn _) fun k => ?_)
  simp only [evl, hd_cons, tl_cons] at h k
  refine okse (okg (by nc) (by nc) ?_) (okn _) (okl (by nc) (by nc) (okn _) (okl (by nc) (by nc) (okn _) (okg (by nc) (by nc) ?_))) (okn _)
  · simp only [evl, hd_cons, tl_cons]; exact ih _ _ (add_lt_add (hd_lt h) (hd_lt k))
  · simp only [evl, hd_cons, tl_cons]; exact ih _ _ (add_lt_add ((tl_le _).trans_lt (tl_lt h)) ((tl_le _).trans_lt (tl_lt k)))
/-- The scans and the comparison of the first terms, if the smaller comparisons are right. -/
theorem rt3 (ih : ∀ x y, x + y < u + v → Rt E 0 (cons x y)) : Rt E 3 (cons u v) := by
  refine rt_of hS (by norm_num) (okz (by nc) (fun _ => okn _) fun h => okz (by nc) (fun _ => okn _) fun _ => okse (okg (by nc) (by nc) ?_) (okn _) (okz (by nc) (fun _ => okz (by nc) (fun _ => okn _) fun _ => okn _) fun _ => okn _) (okn _))
  simp only [Pg.e3, Pg.at', Pg.o, evl, hd_cons, tl_cons] at h ⊢
  have u0 : u ≠ 0 := by rintro rfl; exact h (by rw [z0.2, z0.2, z0.2])
  exact ih _ _ (add_lt_add_left (ato3_lt u0) v)
theorem rt4 (ih : ∀ x y, x + y < u + v → Rt E 0 (cons x y)) (u0 : u ≠ 0) : Rt E 4 (cons u v) := by
  refine rt_of hS (by norm_num) (okse (okg (by nc) (by nc) ?_) (okg (by nc) (by nc) ?_) (okz (by nc) (fun _ => okn _) fun _ => okn _) (okn _)) <;> simp only [Pg.e2, evl, hd_cons, tl_cons]
  · exact ih _ _ (add_lt_add_left (t2_lt u0) v)
  · exact rt3 hE hS ih
theorem rt5 (ih : ∀ x y, x + y < u + v → Rt E 0 (cons x y)) : Rt E 5 (cons u v) := by
  refine rt_of hS (by norm_num) (okz (by nc) (fun _ => okz (by nc) (fun _ => okg (by nc) (by nc) ?_) fun _ => okn _) fun h => okz (by nc) (fun _ => okn _) fun k => okse (okg (by nc) (by nc) ?_) (okn _) (okg (by nc) (by nc) ?_) (okn _))
  · simp only [Pg.x, evl]; exact rt2 hE hS _ _
  · simp only [Pg.o, Pg.at', evl, hd_cons, tl_cons] at h k ⊢
    exact ih _ _ (add_lt_add (ato_lt (by rintro rfl; exact h (by rw [z0.1, z0.1]))) (ato_lt (by rintro rfl; exact k (by rw [z0.1, z0.1]))))
  · simp only [Pg.x, evl]; exact rt2 hE hS _ _
/-- **The comparator on expressions and on sums.** -/
theorem rt01 (u v : 𝔐.N) : Rt E 0 (cons u v) ∧ Rt E 1 (cons u v) := by
  refine ind_sum2 (R := fun u v => Rt E 0 (cons u v) ∧ Rt E 1 (cons u v)) (((sig_rt hE 0).ap1 (by tdd)).and ((sig_rt hE 1).ap1 (by tdd))) (fun u v ih => ?_) u v
  have i {x y} (l : x + y < u + v) : Rt E 0 (cons x y) := (ih x y l).1
  have i' {x y} (l : x + y < v + u) : Rt E 0 (cons x y) := i (by rwa [add_comm u v])
  constructor
  · refine rt_of hS (by norm_num) (okz (by nc) (fun _ => okz (by nc) (fun _ => okn _) fun _ => okn _) fun h => okz (by nc) (fun _ => okn _) fun k => ?_)
    simp only [evl, hd_cons, tl_cons] at h k
    have b1 : Ok (Rt E) (cons u v) (Pg.b1 (.h .a) (.t .a)) := by
      refine okse (okg (by nc) (by nc) ?_) (okg (by nc) (by nc) ?_) (okn _) (okn _) <;> simp only [Pg.e1, evl, hd_cons, tl_cons]
      · exact i (add_lt_add_left (t1_lt h) v)
      · exact rt4 hE hS (fun x y => i) h
    have b2 : Ok (Rt E) (cons u v) (Pg.b1 (.t .a) (.h .a)) := by
      refine okse (okg (by nc) (by nc) ?_) (okg (by nc) (by nc) ?_) (okn _) (okn _) <;> simp only [Pg.e1, evl, hd_cons, tl_cons]
      · exact i' (add_lt_add_left (t1_lt k) u)
      · exact rt4 hE hS (fun x y => i') k
    refine okl (by nc) (by nc) b1 (okl (by nc) (by nc) (oksw b2) (okse (okg (by nc) (by nc) ?_) (okg (by nc) (by nc) ?_) (okse (okg (by nc) (by nc) ?_) (okg (by nc) (by nc) ?_) (okg (by nc) (by nc) ?_) (oksw (okg (by nc) (by nc) ?_))) (oksw (okg (by nc) (by nc) ?_)))) <;>
      simp only [Pg.e1, Pg.e2, Pg.e3, evl, hd_cons, tl_cons]
    · exact i (add_lt_add (t1_lt h) (t1_lt k))
    · exact rt4 hE hS (fun x y => i) h
    · exact i (add_lt_add (t2_lt h) (t2_lt k))
    · exact rt3 hE hS fun x y => i
    · exact (ih _ _ (add_lt_add (t3_lt h) (t3_lt k))).2
    · exact rt3 hE hS fun x y => i'
    · exact rt4 hE hS (fun x y => i') k
  · refine rt_of hS (by norm_num) (okz (by nc) (fun _ => okz (by nc) (fun _ => okn _) fun _ => okn _) fun h => okz (by nc) (fun _ => okn _) fun k => ?_)
    simp only [evl, hd_cons, tl_cons] at h k
    refine okse (okg (by nc) (by nc) ?_) (okn _) (okg (by nc) (by nc) ?_) (okn _) <;> simp only [evl, hd_cons, tl_cons]
    · exact rt5 hE hS fun x y => i
    · exact (ih _ _ (add_lt_add (tl_lt h) (tl_lt k))).2
theorem rt5' (u v : 𝔐.N) : Rt E 5 (cons u v) := rt5 hE hS fun x y _ => (rt01 hE hS x y).1
/-- Normal forms of exponents, sorted lists. -/
theorem rt7 (u v : 𝔐.N) : Rt E 7 (cons u v) :=
  rt_of hS (by norm_num) (okz (by nc) (fun _ => okn _) fun _ => okse (okg (by nc) (by nc) (rt2 hE hS _ _)) (okn _) (okn _) (okn _))
theorem rt6 (x : 𝔐.N) : Rt E 6 x := by
  refine strong1 (R := Rt E 6) (sig_rt hE 6) (fun x ih => ?_) x
  refine rt_of hS (by norm_num) (okz (by nc) (fun _ => okn _) fun h => oke (by nc) (by nc) (oka ⟨by nc, ?_⟩ fun _ => oka ⟨by nc, ?_⟩ fun _ => okg (by nc) (by nc) (rt7 hE hS _ _)) (okn _)) <;> simp only [evl] at h ⊢
  · exact ih _ (hd_lt h)
  · exact ih _ ((tl_le _).trans_lt (tl_lt h))
theorem rt8 (x : 𝔐.N) : Rt E 8 x := by
  refine strong1 (R := Rt E 8) (sig_rt hE 8) (fun x ih => ?_) x
  refine rt_of hS (by norm_num) (okz (by nc) (fun _ => okn _) fun h => oke (by nc) (by nc) (oka ⟨by nc, rt6 hE hS _⟩ fun _ => oka (okz (by nc) (fun _ => okn _) fun _ => okse (okg (by nc) (by nc) (rt5' hE hS _ _)) (okn _) (okn _) (okn _)) fun _ => ⟨by nc, ?_⟩) (okn _))
  simp only [evl] at h ⊢; exact ih _ (tl_lt h)
/-- **Printable expressions and sums.** -/
theorem rt910 (i u : 𝔐.N) : Rt E 9 (cons i u) ∧ Rt E 10 (cons i u) := by
  refine ind_sum2 (R := fun u v => Rt E 9 (cons u v) ∧ Rt E 10 (cons u v)) (((sig_rt hE 9).ap1 (by tdd)).and ((sig_rt hE 10).ap1 (by tdd))) (fun i u ih => ?_) i u
  constructor
  · refine rt_of hS (by norm_num) (okz (by nc) (fun _ => okn _) fun h => ?_)
    simp only [evl, tl_cons] at h
    have l {x : 𝔐.N} (k : x ≤ tl u) : hd u + x < i + u := ((add_le_add_right k _).trans_lt (hd_tl_lt h)).trans_le le_add_self
    refine oke (by nc) (by nc) (okl (by nc) (by nc) (okn _) (oka (okg (by nc) (by nc) ?_) fun _ => oka (okg (by nc) (by nc) ?_) fun _ => oka (okg (by nc) (by nc) ?_) fun _ => ⟨by nc, rt8 hE hS _⟩)) (okn _) <;>
      simp only [Pg.e1, Pg.e2, Pg.e3, evl, tl_cons]
    · exact (ih _ _ (l (hd_le _))).1
    · exact (ih _ _ (l ((hd_le _).trans (tl_le _)))).1
    · exact (ih _ _ (l ((tl_le _).trans (tl_le _)))).2
  · refine rt_of hS (by norm_num) (okz (by nc) (fun _ => okn _) fun h => okz (by nc) (fun _ => okn _) fun _ => oka (okg (by nc) (by nc) ?_) fun _ => okg (by nc) (by nc) ?_) <;> simp only [Pg.at', Pg.o, evl, hd_cons, tl_cons] at h ⊢
    · exact (ih _ _ (add_lt_add_right (ato_lt h) _)).1
    · exact (ih _ _ (add_lt_add_right (tl_lt h) _)).2
theorem rt11 (u v : 𝔐.N) : Rt E 11 (cons u v) :=
  rt_of hS (by norm_num) (oka (okg (by nc) (by nc) (rt910 hE hS _ _).2) fun _ => oka ⟨by nc, rt8 hE hS _⟩ fun _ => oka (okg (by nc) (by nc) (rt910 hE hS _ _).2) fun _ => oka ⟨by nc, rt8 hE hS _⟩ fun _ => okse (okg (by nc) (by nc) (rt01 hE hS _ _).2) (okn _) (okn _) (okn _))
end

/-! ### The order -/

theorem sat_T (hS : Sat E) (hE : Fn fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) (x y : 𝔐.N) : E (cons (cd (bd 11)) (cons x y)) 0 = ind (Vn x ∧ Vn y ∧ vLt x y) + (1 + 1) := by
  have := rt11 hE hS x y; rw [Rt] at this; rw [this]; simp only [Fs, hd_cons, tl_cons]
/-- **A function of the model that satisfies the clauses has the value 1 exactly where x and y are sums and x is before y.** -/
theorem sat_iff_lt (hE : Fn fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) (hS : Sat E) (x y : 𝔐.N) : E x y = 1 ↔ Vn x ∧ Vn y ∧ vLt x y := by
  have T := sat_T hS hE x y
  have a := hS [Tt.ne (Tt.en (bd 11) (Tt.cT (.v 0) (.v 1))) (Tt.up2 (.s .z)), Tt.lt (.v 0) (.v 1)] (List.mem_append.mpr (.inr (by simp))) (s3 x y 0 0)
  have b := hS [Tt.ne (Tt.en (bd 11) (Tt.cT (.v 0) (.v 1))) (Tt.up2 .z), Tt.nl (.v 0) (.v 1)] (List.mem_append.mpr (.inr (by simp))) (s3 x y 0 0)
  simp only [ch_cons, ch_nil, or_false, lh_ne, lh_lt, lh_nl, val_en, val_up, val_co, val_v, val_s, val_z, s3, T, ne_eq, two_inj, _root_.zero_add, ind_one] at a b
  by_cases h : Vn x ∧ Vn y ∧ vLt x y
  · exact iff_of_true (a.resolve_left (not_not.mpr h)) h
  · exact iff_of_false (b.resolve_left (not_not.mpr (by rw [ind, if_neg h, _root_.zero_add]))) h
/-- **The clauses determine χ(x, y) for all x and all y ≠ 0.** -/
theorem sat_unique (hE : Fn fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) (hS : Sat E) (x : 𝔐.N) {y : 𝔐.N} (y0 : y ≠ 0) : E x y = chi x y := by
  by_cases h : Vn x ∧ Vn y ∧ vLt x y
  · rw [(sat_iff_lt hE hS x y).mpr h, chi_one.mpr h]
  obtain ⟨y, rfl⟩ := (zero_or_succ y).resolve_left y0
  have c := hS [Tt.eq (Tt.en (bd 11) (Tt.cT (.v 0) (.s (.v 1)))) (Tt.up2 (.s .z)), Tt.eq (.xc (.v 0) (.s (.v 1))) .z] (List.mem_append.mpr (.inr (by simp))) (s3 x y 0 0)
  simp only [ch_cons, ch_nil, or_false, lh_eq, val_en, val_up, val_co, val_v, val_s, val_z, val_ch, s3, sat_T hS hE, two_inj, _root_.zero_add, ind_one] at c
  rw [c.resolve_left h, chi, if_neg h, if_neg y0]
/-- **The entries of the table**: they are right for the function number 11, at each pair. -/
theorem rt_all (hE : Fn fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) (hS : Sat E) (x y : 𝔐.N) : E (cons (cd (bd 11)) (cons x y)) 0 = chi (cons (cd (bd 11)) (cons x y)) 0 := by rw [sat_T hS hE, chi_lt]
end
end LogicUnity.CrossRepo.WeakBase.Ras
