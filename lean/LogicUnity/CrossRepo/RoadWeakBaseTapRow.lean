import LogicUnity.CrossRepo.RoadWeakBaseFinBound

/-!
# WEAK BASE, finite objects: tapes, renamings, bases, rows and print, in every model of RCA₀ (sections 2 and 3 of the paper proof)

A tape is a list of rows, a row is `cons xs m` with a list xs; each number is a tape.
* `nu k`: the standard number k of the model. `li l`: the list of the elements of l.
* `act p V`: a map acts on the entries of all rows; the four maps are `trel c d` (rel^c_d), `tup o W` (entries ≥ o raised by W), and their inverses `tunr n`, `tdn o W`. The inverses do not raise the code (`tunr_le`, `tdn_le`).
* `Tb k j`: the base T_k(j). `Bl P j k`, `dbl V A j` (⟦V⟧_j^A), `Lb k P Q j` (L(j)).
* `wr`: the rows for a word. `RR k p`: the rows R_k(p), `Rl k K` the list of the rows of the kids. **`prt p`**: print.
All with their clauses, so all these functions are total in RCA₀.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Constants, more arguments -/

/-- The standard number k. -/
def nu : ℕ → 𝔐.N
  | 0 => 0
  | k+1 => nu k + 1
/-- The list of the elements of l. -/
def li : List 𝔐.N → 𝔐.N
  | [] => 0
  | a :: l => cons a (li l)
/-- The row with entries l and second component m. -/
def row (l : List 𝔐.N) (m : 𝔐.N) : 𝔐.N := cons (li l) m

theorem Fn.li : ∀ {k : ℕ} {f : Fin k → (Fin n → 𝔐.N) → 𝔐.N}, (∀ i, Fn (f i)) → Fn fun v => WeakBase.li (List.ofFn fun i => f i v)
  | 0, _, _ => by simp only [List.ofFn_zero, WeakBase.li]; exact .const _
  | k+1, f, h => by simp only [List.ofFn_succ, WeakBase.li]; exact .cons (h 0) (Fn.li fun i => h i.succ)

theorem Fn.app5 {F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (k : Fn fun v : Fin 5 → 𝔐.N => F (v 0) (v 1) (v 2) (v 3) (v 4)) {a b c d e : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) (he : Fn e) :
    Fn fun v => F (a v) (b v) (c v) (d v) (e v) := k.comp (σ := ![a, b, c, d, e]) (by intro i; fin_cases i; exacts [ha, hb, hc, hd, he])

/-- Recursion with one call F (s x), where the size of s x is smaller; the argument s x may be a larger number. -/
theorem rec_call {μ s : 𝔐.N → 𝔐.N} {h : 𝔐.N → 𝔐.N → 𝔐.N} (hμ : Fn fun v : Fin 1 → 𝔐.N => μ (v 0)) (hs : Fn fun v : Fin 1 → 𝔐.N => s (v 0)) (hh : Fn fun v : Fin 2 → 𝔐.N => h (v 0) (v 1)) :
    ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, ∃ y, F x = h x y ∧ (μ (s x) < μ x → y = F (s x)) := by
  obtain ⟨F, hF, e⟩ := rec_size (𝔐 := 𝔐) (μ := μ) (b := fun x => s x + 1) (h := fun x t => h x (ent t (s x))) hμ (by rdd [hs.app1]) (by rdd [hh.app2, hs.app1])
  exact ⟨F, hF, fun x => ⟨_, e x, fun l => ent_low hμ hF (lt_succ_self _) l⟩⟩

/-! ### Maps on the entries -/

open Classical in
/-- The four maps on entries; p = (number of the map, (c, d)). -/
noncomputable def eact (p x : 𝔐.N) : 𝔐.N :=
  if fst p = 0 then (if x < thr then x else if x = thr then thr + (if fst (snd p) ≤ snd (snd p) then fst (snd p) else snd (snd p)) else x + snd (snd p))
  else if fst p = 1 then (if x < fst (snd p) then x else x + snd (snd p))
  else if fst p = 1 + 1 then (if x < thr then x else if x < thr + 1 + snd (snd p) then thr else mns x (snd (snd p)))
  else (if x < fst (snd p) then x else mns x (snd (snd p)))
theorem fn_eact : Fn fun v : Fin 2 → 𝔐.N => eact (v 0) (v 1) := by unfold eact; rdd [fn_mns.app2]

/-- A function on entries gives a function on lists. The clause holds for each number w ≠ 0. -/
theorem mapx_ex {f : 𝔐.N → 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 2 → 𝔐.N => f (v 0) (v 1)) :
    ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ (∀ p, A p 0 = 0) ∧ ∀ p w, w ≠ 0 → A p w = cons (f p (hd w)) (A p (tl w)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p w s => if w = 0 then 0 else cons (f p (hd w)) (ent s (pair p (tl w)))) (by tdd [hf.app2])
  refine ⟨F, hF, fun p => ?_, fun p w h => ?_⟩
  · obtain ⟨s, h, -⟩ := e p 0; rw [h, if_pos rfl]
  · obtain ⟨s, k, val⟩ := e p w
    rw [k, if_neg h, val _ _ (add_lt_add_right (tl_lt h) p)]

theorem ract_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ (∀ p, A p 0 = 0) ∧ ∀ p w, w ≠ 0 → A p w = cons (eact p (hd w)) (A p (tl w)) := mapx_ex fn_eact
/-- The map p on a list of entries. -/
noncomputable def ract (p w : 𝔐.N) : 𝔐.N := ract_ex.choose p w
theorem fn_ract : Fn fun v : Fin 2 → 𝔐.N => ract (v 0) (v 1) := ract_ex.choose_spec.1
@[simp] theorem ract_nil (p : 𝔐.N) : ract p 0 = 0 := ract_ex.choose_spec.2.1 p
@[simp] theorem ract_cons (p a w : 𝔐.N) : ract p (cons a w) = cons (eact p a) (ract p w) := by rw [ract, ract_ex.choose_spec.2.2 _ _ (cons_ne _ _), hd_cons, tl_cons]; rfl

open Classical in
/-- The map p on a row. The number 0 is no row, and stays. -/
noncomputable def rrow (p r : 𝔐.N) : 𝔐.N := if r = 0 then 0 else cons (ract p (hd r)) (tl r)
theorem fn_rrow : Fn fun v : Fin 2 → 𝔐.N => rrow (v 0) (v 1) := by unfold rrow; tdd [fn_ract.app2]
@[simp] theorem rrow_cons (p xs m : 𝔐.N) : rrow p (cons xs m) = cons (ract p xs) m := by rw [rrow, if_neg (cons_ne _ _), hd_cons, tl_cons]
theorem act_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ (∀ p, A p 0 = 0) ∧ ∀ p w, w ≠ 0 → A p w = cons (rrow p (hd w)) (A p (tl w)) := mapx_ex fn_rrow
/-- **The map p on a tape**: it acts on the entries, not on the second components. -/
noncomputable def act (p V : 𝔐.N) : 𝔐.N := act_ex.choose p V
theorem fn_act : Fn fun v : Fin 2 → 𝔐.N => act (v 0) (v 1) := act_ex.choose_spec.1
@[simp] theorem act_nil (p : 𝔐.N) : act p 0 = 0 := act_ex.choose_spec.2.1 p
theorem act_ne (p : 𝔐.N) {V : 𝔐.N} (h : V ≠ 0) : act p V = cons (rrow p (hd V)) (act p (tl V)) := act_ex.choose_spec.2.2 p V h
@[simp] theorem act_cons (p xs m V : 𝔐.N) : act p (cons (cons xs m) V) = cons (cons (ract p xs) m) (act p V) := by rw [act_ne _ (cons_ne _ _), hd_cons, tl_cons, rrow_cons]

/-- rel^c_d; its inverse with the number n = d. -/
noncomputable def trel (c d V : 𝔐.N) : 𝔐.N := act (pair 0 (pair c d)) V
noncomputable def tunr (d V : 𝔐.N) : 𝔐.N := act (pair (1 + 1) (pair 0 d)) V
/-- The entries ≥ o raised by W; the inverse. -/
noncomputable def tup (o W V : 𝔐.N) : 𝔐.N := act (pair 1 (pair o W)) V
noncomputable def tdn (o W V : 𝔐.N) : 𝔐.N := act (pair (1 + 1 + 1) (pair o W)) V
theorem fn_trel : Fn fun v : Fin 3 → 𝔐.N => trel (v 0) (v 1) (v 2) := by unfold trel; rdd [fn_act.app2]
theorem fn_tunr : Fn fun v : Fin 2 → 𝔐.N => tunr (v 0) (v 1) := by unfold tunr; rdd [fn_act.app2]
theorem fn_tup : Fn fun v : Fin 3 → 𝔐.N => tup (v 0) (v 1) (v 2) := by unfold tup; rdd [fn_act.app2]
theorem fn_tdn : Fn fun v : Fin 3 → 𝔐.N => tdn (v 0) (v 1) (v 2) := by unfold tdn; rdd [fn_act.app2]
attribute [local irreducible] trel tunr tup tdn

section
variable (c d o W x V : 𝔐.N)
theorem two_facts : (1 + 1 : 𝔐.N) ≠ 0 ∧ (1 + 1 : 𝔐.N) ≠ 1 ∧ (1 + 1 + 1 : 𝔐.N) ≠ 0 ∧ (1 + 1 + 1 : 𝔐.N) ≠ 1 ∧ (1 + 1 + 1 : 𝔐.N) ≠ 1 + 1 := by
  refine ⟨succ_ne_zero _, two_ne.2, succ_ne_zero _, fun h => ?_, fun h => two_ne.2 (succ_inj _ _ h)⟩
  exact two_ne.1 (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
open Classical in
theorem eact_rel : eact (pair 0 (pair c d)) x = if x < thr then x else if x = thr then thr + min c d else x + d := by
  rw [eact, fst_pair, if_pos rfl, snd_pair, fst_pair, snd_pair, ← min_def]
open Classical in
theorem eact_up : eact (pair 1 (pair o W)) x = if x < o then x else x + W := by
  rw [eact, fst_pair, if_neg one_ne, if_pos rfl, snd_pair, fst_pair, snd_pair]
open Classical in
theorem eact_unr : eact (pair (1 + 1) (pair c d)) x = if x < thr then x else if x < thr + 1 + d then thr else mns x d := by
  obtain ⟨a, b, -⟩ := two_facts (𝔐 := 𝔐)
  rw [eact, fst_pair, if_neg a, if_neg b, if_pos rfl, snd_pair, snd_pair]
open Classical in
theorem eact_dn : eact (pair (1 + 1 + 1) (pair o W)) x = if x < o then x else mns x W := by
  obtain ⟨-, -, a, b, c⟩ := two_facts (𝔐 := 𝔐)
  rw [eact, fst_pair, if_neg a, if_neg b, if_neg c, snd_pair, fst_pair, snd_pair]

theorem mns_le (x y : 𝔐.N) : mns x y ≤ x := by
  rcases le_or_gt y x with h | h
  · conv_rhs => rw [← mns_add h]
    exact le_add_self
  · rw [mns_lt h]; exact _root_.zero_le
theorem act_le {p : 𝔐.N} (h : ∀ x, eact p x ≤ x) : act p V ≤ V := by
  have a (w : 𝔐.N) : ract p w ≤ w := by
    refine strong1 (R := fun w => ract p w ≤ w) (by rdd [fn_ract.app2]) (fun w ih => ?_) w
    by_cases k : w = 0
    · rw [k, ract_nil]
    · rw [show ract p w = _ from ract_ex.choose_spec.2.2 p w k]
      exact (cons_mono (h _) (ih _ (tl_lt k))).trans (cons_hd_tl_le k)
  refine strong1 (R := fun V => act p V ≤ V) (by rdd [fn_act.app2]) (fun V ih => ?_) V
  by_cases k : V = 0
  · rw [k, act_nil]
  · rw [act_ne p k]
    refine (cons_mono ?_ (ih _ (tl_lt k))).trans (cons_hd_tl_le k)
    rw [rrow]
    split_ifs with r
    · exact _root_.zero_le
    · exact (cons_mono (a _) le_rfl).trans (cons_hd_tl_le r)
theorem tunr_le : tunr d V ≤ V := (congrArg (· ≤ V) (tunr.eq_1 d V)).mpr <| act_le _ fun x => by
  rw [eact_unr]; split_ifs with h k
  · exact le_rfl
  · exact not_lt.mp h
  · exact mns_le _ _
theorem tdn_le : tdn o W V ≤ V := (congrArg (· ≤ V) (tdn.eq_1 o W V)).mpr <| act_le _ fun x => by
  rw [eact_dn]; split_ifs with h
  · exact le_rfl
  · exact mns_le _ _
end

/-! ### Fixed rows -/

/-- The row (0,1,2,j,k,k+1; 3). -/
def nod (j k : 𝔐.N) : 𝔐.N := row [0, 1, nu 2, j, k, k + 1] (nu 3)
theorem fn_nod : Fn fun v : Fin 2 → 𝔐.N => nod (v 0) (v 1) := by simp only [nod, row, li]; tdd
attribute [local irreducible] nod
/-- The first three rows of each tape. -/
def stm : 𝔐.N := li [row [0, 1, nu 2] 1, row [0, 1, nu 2, nu 3] 1, row [0, 1, nu 2, nu 3, nu 4] (nu 2)]
/-- The rows F of the seed. -/
def fac : 𝔐.N := li [row [0, 1, nu 2, nu 3, nu 4, nu 5] (nu 3), row [nu 3, nu 4, nu 5, nu 6] 1, row [nu 3, nu 4, nu 5, nu 6, nu 7] (nu 2), row [nu 5, nu 6, nu 7, nu 8] 1, row [0, 1, nu 2, nu 6, nu 8, nu 9] (nu 3)]
/-- The number of the next place after the tape U. -/
noncomputable def slo (U : 𝔐.N) : 𝔐.N := leng U + nu 4
theorem fn_slo : Fn fun v : Fin 1 → 𝔐.N => slo (v 0) := by unfold slo; rdd [fn_leng.app1]
attribute [local irreducible] slo
/-- Bl_P(j,k). -/
noncomputable def Bl (P j k : 𝔐.N) : 𝔐.N :=
  app (li [row [nu 3, nu 4, j, k, k + 1] (nu 2), nod j (k + 1), row [nu 3, nu 4, j, k, k + nu 2, k + nu 3] (nu 3), nod j (k + nu 3)]) (trel (mns k 1) k P)
theorem fn_Bl : Fn fun v : Fin 3 → 𝔐.N => Bl (v 0) (v 1) (v 2) := by simp only [Bl, row, li]; tdd [fn_app.app2, fn_nod.app2, fn_trel.app3, fn_mns.app2]
attribute [local irreducible] Bl
/-- ⟦V⟧_j^A: the tape A at the place j, then V. -/
noncomputable def dbl (V A j : 𝔐.N) : 𝔐.N := app A (trel (mns j (nu 3)) (mns j (nu 4) + leng A) V)
theorem fn_dbl : Fn fun v : Fin 3 → 𝔐.N => dbl (v 0) (v 1) (v 2) := by unfold dbl; rdd [fn_app.app2, fn_trel.app3, fn_mns.app2, fn_leng.app1]
attribute [local irreducible] dbl

/-! ### The bases -/

/-- T₀(j), and T_{k+1}(j) from A = T_k(j). -/
noncomputable def T0 (j : 𝔐.N) : 𝔐.N := tup (nu 5) (mns j (nu 5)) (li [row [nu 3, nu 4, nu 5, nu 6] 1, nod (nu 5) (nu 6)])
noncomputable def Tn (j A : 𝔐.N) : 𝔐.N :=
  app A (app (Bl 0 j (j + leng A)) (li [row [nu 3, nu 4, j, j + leng A + nu 2, j + leng A + nu 4, j + leng A + nu 5] (nu 3), nod j (j + leng A + nu 5)]))
theorem fn_T0 : Fn fun v : Fin 1 → 𝔐.N => T0 (v 0) := by unfold T0; rdd [fn_tup.app3, fn_mns.app2]
theorem fn_Tn : Fn fun v : Fin 2 → 𝔐.N => Tn (v 0) (v 1) := by simp only [Tn, row, li]; tdd [fn_app.app2, fn_nod.app2, fn_Bl.app3, fn_leng.app1]
attribute [local irreducible] T0 Tn
open Classical in
theorem Tb_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ j k, A j k = if k = 0 then T0 j else Tn j (A j (pd k)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun j k s => if k = 0 then T0 j else Tn j (ent s (pair j (pd k)))) (by tdd [fn_T0.app1, fn_Tn.app2])
  refine ⟨F, hF, fun j k => ?_⟩
  obtain ⟨s, h, val⟩ := e j k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) j)]
/-- **The base T_k(j).** -/
noncomputable def Tb (k j : 𝔐.N) : 𝔐.N := Tb_ex.choose j k
theorem fn_Tb : Fn fun v : Fin 2 → 𝔐.N => Tb (v 0) (v 1) := (Tb_ex (𝔐 := 𝔐)).choose_spec.1.app2 (.var 1) (.var 0)
@[simp] theorem Tb_zero (j : 𝔐.N) : Tb 0 j = T0 j := by rw [Tb, Tb_ex.choose_spec.2, if_pos rfl]
@[simp] theorem Tb_succ (k j : 𝔐.N) : Tb (k + 1) j = Tn j (Tb k j) := by rw [Tb, Tb_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl

/-- L(j): the base at j, then Bl_P, then Q at the next place. -/
noncomputable def Lb (k P Q j : 𝔐.N) : 𝔐.N := app (Tb k j) (dbl Q (Bl P j (j + leng (Tb k j))) (j + leng (Tb k j)))
theorem fn_Lb : Fn fun v : Fin 4 → 𝔐.N => Lb (v 0) (v 1) (v 2) (v 3) := by unfold Lb; rdd [fn_app.app2, fn_Tb.app2, fn_dbl.app3, fn_Bl.app3, fn_leng.app1]
attribute [local irreducible] Lb

/-! ### The rows of a word -/

open Classical in
theorem tot_ex : ∃ A : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => A (v 0)) ∧ ∀ l, A l = if l = 0 then 0 else hd l + A (tl l) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun l s => if l = 0 then 0 else hd l + ent s (tl l)) (by tdd)
  refine ⟨F, hF, fun l => ?_⟩
  obtain ⟨s, h, val⟩ := e l
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ (tl_lt h)]
/-- The sum of the entries of a list. -/
noncomputable def tot (l : 𝔐.N) : 𝔐.N := tot_ex.choose l
theorem fn_tot : Fn fun v : Fin 1 → 𝔐.N => tot (v 0) := tot_ex.choose_spec.1
@[simp] theorem tot_nil : tot (0 : 𝔐.N) = 0 := by rw [tot, tot_ex.choose_spec.2, if_pos rfl]
@[simp] theorem tot_cons (a l : 𝔐.N) : tot (cons a l) = a + tot l := by rw [tot, tot_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
/-- The list l with one more entry at its end. -/
noncomputable def snc (l a : 𝔐.N) : 𝔐.N := app l (cons a 0)
theorem fn_snc : Fn fun v : Fin 2 → 𝔐.N => snc (v 0) (v 1) := by unfold snc; tdd [fn_app.app2]
attribute [local irreducible] snc

/-- The data for the rows of a word: L = L(o), the place o, the number d of kids, the list K of the rows of the kids. -/
def dat (L o d K : 𝔐.N) : 𝔐.N := pair (pair L o) (pair d K)
theorem fn_dat : Fn fun v : Fin 4 → 𝔐.N => dat (v 0) (v 1) (v 2) (v 3) := by unfold dat; rdd
attribute [local irreducible] dat
open Classical in
/-- The rows for one letter i, where xs is the list of the numbers of rows of the letters before. -/
noncomputable def pce (c xs i : 𝔐.N) : 𝔐.N :=
  if i < fst (snd c) then tup (snd (fst c)) (tot xs) (dbl (nth (snd (snd c)) i) (fst (fst c)) (snd (fst c)))
  else cons (nod (snd (fst c) + tot (tak xs (mns i (fst (snd c))))) (snd (fst c) + tot xs)) 0
theorem fn_pce : Fn fun v : Fin 3 → 𝔐.N => pce (v 0) (v 1) (v 2) := by unfold pce; tdd [fn_tup.app3, fn_tot.app1, fn_dbl.app3, fn_nth.app2, fn_nod.app2, fn_tak.app2, fn_mns.app2]
attribute [local irreducible] pce
open Classical in
theorem wr_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => A (v 0) (v 1) (v 2)) ∧ ∀ c xs w, A c xs w = if w = 0 then 0 else app (pce c xs (hd w)) (A c (snc xs (leng (pce c xs (hd w)))) (tl w)) := by
  obtain ⟨F, hF, e⟩ := rec_call (𝔐 := 𝔐) (μ := fun x => snd (snd x)) (s := fun x => pair (fst x) (pair (snc (fst (snd x)) (leng (pce (fst x) (fst (snd x)) (hd (snd (snd x)))))) (tl (snd (snd x)))))
    (h := fun x y => if snd (snd x) = 0 then 0 else app (pce (fst x) (fst (snd x)) (hd (snd (snd x)))) y) (by rdd) (by tdd [fn_snc.app2, fn_leng.app1, fn_pce.app3]) (by tdd [fn_app.app2, fn_pce.app3])
  refine ⟨fun c xs w => F (pair c (pair xs w)), by rdd [hF.app1], fun c xs w => ?_⟩
  obtain ⟨y, h, val⟩ := e (pair c (pair xs w))
  simp only [fst_pair, snd_pair] at h val
  beta_reduce
  rw [h]; split_ifs with h
  · rfl
  · rw [val (tl_lt h)]
/-- **The rows for the word w.** -/
noncomputable def wr (c xs w : 𝔐.N) : 𝔐.N := wr_ex.choose c xs w
theorem fn_wr : Fn fun v : Fin 3 → 𝔐.N => wr (v 0) (v 1) (v 2) := wr_ex.choose_spec.1
@[simp] theorem wr_nil (c xs : 𝔐.N) : wr c xs 0 = 0 := by rw [wr, wr_ex.choose_spec.2, if_pos rfl]
@[simp] theorem wr_cons (c xs i w : 𝔐.N) : wr c xs (cons i w) = app (pce c xs i) (wr c (snc xs (leng (pce c xs i))) w) := by rw [wr, wr_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl

/-! ### The rows of a source -/

/-- P, then L(slot P). -/
noncomputable def frs (k P Q : 𝔐.N) : 𝔐.N := app P (Lb k P Q (slo P))
theorem fn_frs : Fn fun v : Fin 3 → 𝔐.N => frs (v 0) (v 1) (v 2) := by unfold frs; rdd [fn_app.app2, fn_Lb.app4, fn_slo.app1]
attribute [local irreducible] frs
/-- The rows of a move, from the rows P, Q of its operands and the list K of the rows of its d kids. -/
noncomputable def mvR (k P Q d K w : 𝔐.N) : 𝔐.N := app (frs k P Q) (wr (dat (Lb k P Q (slo (frs k P Q))) (slo (frs k P Q)) d K) 0 w)
theorem Fn.app6 {F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (k : Fn fun v : Fin 6 → 𝔐.N => F (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) {a b c d e f : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c)
    (hd : Fn d) (he : Fn e) (hf : Fn f) : Fn fun v => F (a v) (b v) (c v) (d v) (e v) (f v) := k.comp (σ := ![a, b, c, d, e, f]) (by intro i; fin_cases i; exacts [ha, hb, hc, hd, he, hf])
theorem fn_mvR : Fn fun v : Fin 6 → 𝔐.N => mvR (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by unfold mvR; rdd [fn_app.app2, fn_frs.app3, fn_wr.app3, fn_dat.app4, fn_Lb.app4, fn_slo.app1]
attribute [local irreducible] mvR

open Classical in
theorem RR_ex : ∃ C L : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧
    (∀ k x, C k x = src x fac (C (k + 1) (tl x)) (mvR k (C k (mp1 x)) (C k (mp2 x)) (leng (mpk x)) (L k (mpk x)) (mpw x))) ∧ ∀ k l, L k l = if l = 0 then 0 else cons (C k (hd l)) (L k (tl l)) := by
  obtain ⟨F, hF, e⟩ := rec_shift (𝔐 := 𝔐) (H := fun k x s => pair
      (src x fac (fst (ent s (pair (k + 1) (tl x)))) (mvR k (fst (ent s (pair k (mp1 x)))) (fst (ent s (pair k (mp2 x)))) (leng (mpk x)) (snd (ent s (pair k (mpk x)))) (mpw x)))
      (if x = 0 then 0 else cons (fst (ent s (pair k (hd x)))) (snd (ent s (pair k (tl x))))))
    (by tdd [Fn.src, Fn.mp1, Fn.mp2, Fn.mpk, Fn.mpw, fn_mvR.app6, fn_leng.app1])
  refine ⟨fun n x => fst (F n x), fun n x => snd (F n x), by rdd [hF.app2], by rdd [hF.app2], fun n x => ?_, fun n l => ?_⟩
  · obtain ⟨s, h, val⟩ := e n x
    beta_reduce
    rw [h, fst_pair]
    refine src_congr (fun h => by rw [val _ _ le_rfl (tl_lt h)]) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [val _ _ le_self_add a, val _ _ le_self_add b, val _ _ le_self_add c]
  · obtain ⟨s, h, val⟩ := e n l
    beta_reduce
    rw [h, snd_pair]
    split_ifs with h
    · rfl
    · rw [val _ _ le_self_add (hd_lt h), val _ _ le_self_add (tl_lt h)]
/-- **The rows R_k(p) of the source p.** -/
noncomputable def RR (k p : 𝔐.N) : 𝔐.N := RR_ex.choose k p
/-- The list of the rows of a list of sources. -/
noncomputable def Rl (k l : 𝔐.N) : 𝔐.N := RR_ex.choose_spec.choose k l
theorem fn_RR : Fn fun v : Fin 2 → 𝔐.N => RR (v 0) (v 1) := RR_ex.choose_spec.choose_spec.1
theorem fn_Rl : Fn fun v : Fin 2 → 𝔐.N => Rl (v 0) (v 1) := RR_ex.choose_spec.choose_spec.2.1
section
variable (k p q K w t a l : 𝔐.N)
@[simp] theorem RR_seed : RR k 0 = fac := by rw [RR, RR_ex.choose_spec.choose_spec.2.2.1, src_seed]
/-- The clause in which the base changes. -/
@[simp] theorem RR_rai : RR k (rai t) = RR (k + 1) t := by rw [RR, RR_ex.choose_spec.choose_spec.2.2.1, src_rai, tl_rai]; rfl
@[simp] theorem RR_mov : RR k (mov p q K w) = mvR k (RR k p) (RR k q) (leng K) (Rl k K) w := by
  rw [RR, RR_ex.choose_spec.choose_spec.2.2.1, src_mov, mp1_mov, mp2_mov, mpk_mov, mpw_mov]; rfl
@[simp] theorem Rl_nil : Rl k 0 = 0 := by rw [Rl, RR_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
@[simp] theorem Rl_cons : Rl k (cons a l) = cons (RR k a) (Rl k l) := by rw [Rl, RR_ex.choose_spec.choose_spec.2.2.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
end

/-- **print p**: the stem, then the rows of the canonical source. -/
noncomputable def prt (p : 𝔐.N) : 𝔐.N := app stm (RR 0 (can p))
theorem fn_prt : Fn fun v : Fin 1 → 𝔐.N => prt (v 0) := by unfold prt; rdd [fn_app.app2, fn_RR.app2, fn_can.app1]
/-- print p depends only on the canonical source of p. This is the only law of print that the paper proof uses, besides the definition of a canonical code. -/
theorem prt_congr {p q : 𝔐.N} (h : can p = can q) : prt p = prt q := by rw [prt, prt, h]

end LogicUnity.CrossRepo.WeakBase
