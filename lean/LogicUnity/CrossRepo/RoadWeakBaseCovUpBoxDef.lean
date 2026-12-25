import LogicUnity.CrossRepo.RoadWeakBaseCovLowWord
import LogicUnity.CrossRepo.RoadWeakBaseCovUpStep
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdVal

/-!
# WEAK BASE, the well-order for the covering, upper side: names with boxes, their values, and the quotients

After `cover-order/PROOF.md`, section 4. In every model of RCA₀. Definitions with their defining clauses; Lemma 5 and Lemma 6 are proved elsewhere.
* Terms are the trees themselves: c = `cc`, n = `atom 0`, g x = `node 3 n n x`, h x y = `node 0 x y n`, f x y z = `node 2 x y z`, k_b x = `Kl x b`. `dp b`: the number rd b.
* `LS`: what is used of the sets of labels: membership, quotient, and that nothing is lost and the values `Cup.v` go down.
* **Names** W are lists of boxes `node j p q r`. A place is 0 (free) or p + 1 (it holds the name p). The boxes: `nc` (c), `nn` (n), `node 3 en en p` (g[p]), `node 0 p q en` (h[p,q]), `node 2 p q r` (f[p,q,r]) with `en` the place that holds {n}; and `kb p L d` (k[p; L, d]) with d = 0 without a bound, d = m + 1 for "rd b < m".
* `fb b`: the number of free places. `mB g b`: the member. `A i W`: the sum of the members of the boxes with i free places. `qv W`: the number q of kind 2. **`V W`**: the value.
* **`Q S t W`**: 0 if t is not in S(W), otherwise W/t, plus 2. `qq S t W` is W/t. The first box that contains t is replaced, the others stay. `Tail`: the same along the list.
* `nN c R`: the name N of PROOF.md, for c = (place of W/x, place of W/tail, rd b + 1).
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d p q r s t u w x y z j L R W : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open Wob (t1_le t2_le t3_le Mb sig_mb mb_nil mb_ne mb_cons mb_le pl fn_pl pl_zero pl_ne pl_succ pl_le fr sig_fr' mu pr fn_pr at')
open NxE.Clo (Kl fn_Kl lP fn_lP L0 lab_rec L0_lab lt_Kl)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The depth of a label -/

theorem dp_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ (∀ P b, F (Kl P b) = F b + 1) ∧ ∀ t, t ≠ Kl (lP t) (t2 t) → F t = 0 :=
  lab_rec (H := fun _ b => b + 1) (by tdd) 0
/-- **rd b.** -/
noncomputable def dp (b : 𝔐.N) : 𝔐.N := dp_ex.choose b
theorem fn_dp : Fn fun v : Fin 1 → 𝔐.N => dp (v 0) := dp_ex.choose_spec.1
@[simp] theorem dp_Kl (P b : 𝔐.N) : dp (Kl P b) = dp b + 1 := dp_ex.choose_spec.2.1 P b
@[simp] theorem dp_L0 : dp (L0 : 𝔐.N) = 0 := dp_ex.choose_spec.2.2 _ L0_lab

/-! ### What is used of the sets of labels -/

/-- **Sets of labels.** The name 0 is the set of all labels; the values are `Cup.v`. -/
structure LS (𝔐 : Model.{0}) [RCA0 𝔐] where
  mem : 𝔐.N → 𝔐.N → Prop
  quo : 𝔐.N → 𝔐.N → 𝔐.N
  ok : 𝔐.N → Prop
  sig_mem : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => mem (v 0) (v 1)
  fn_quo : Fn fun v : Fin 2 → 𝔐.N => quo (v 0) (v 1)
  sig_ok : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => ok (v 0)
  ok_zero : ok 0
  mem_zero : ∀ b, NxE.Clo.Lb b → mem b 0
  ok_quo : ∀ b L, NxE.Clo.Lb b → ok L → mem b L → ok (quo b L)
  /-- The quotient L/b loses no label that is not above b. -/
  quo_mem : ∀ b a L, NxE.Clo.Lb b → NxE.Clo.Lb a → ok L → mem b L → mem a L → ¬ Emb b a → mem a (quo b L)
  val_lt : ∀ b L, NxE.Clo.Lb b → ok L → mem b L → cE (v (quo b L)) (v L) = .lt
  v_low : ∀ L, ok L → cE (gE 0) (v L) = .lt
  val_ell : ∀ L, ok L → L ≠ 0 → cE (v L) Cml.ell = .lt

/-! ### Boxes -/

/-- The box c. -/
def nc : 𝔐.N := node (sc 4) 1 1 1
/-- The box n. -/
def nn : 𝔐.N := node (sc 5) 1 1 1
/-- The place that holds the name {n}. -/
def en : 𝔐.N := cons nn 0 + 1
/-- g[∗], h[∗,∗], f[∗,∗,∗]. -/
def bg : 𝔐.N := node (1 + 1 + 1) en en 0
def bh : 𝔐.N := node 0 0 0 en
def bf : 𝔐.N := node (1 + 1) 0 0 0
/-- **k[p; L, d].** -/
def kb (p L d : 𝔐.N) : 𝔐.N := node 1 p L d
/-- **The name W₀ of all terms.** -/
def top : 𝔐.N := cons nc (cons nn (cons bg (cons bh (cons bf (cons (kb 0 0 0) 0)))))
theorem fn_kb : Fn fun v : Fin 3 → 𝔐.N => kb (v 0) (v 1) (v 2) := by unfold kb; tdd
/-- W has the boxes f[∗,∗,∗], h[∗,∗] and n. -/
def K2 (W : 𝔐.N) : Prop := Mb bf W ∧ Mb bh W ∧ Mb nn W
theorem sig_k2 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => K2 (v 0) := by unfold K2; exact (sig_mb.ap2 (.const _) (.var 0)).and ((sig_mb.ap2 (.const _) (.var 0)).and (sig_mb.ap2 (.const _) (.var 0)))

/-! ### The values -/

open Classical in
/-- The number of free places. -/
noncomputable def fb (b : 𝔐.N) : ℕ := if lb b = 1 then (if t1 b = 0 then 1 else 0) else fr b
theorem sig_fb (i : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => fb (v 0) = i := by
  have a : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => lb (v 0) = 1 := by tdd
  have b : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => t1 (v 0) = 0 := by tdd
  have o (k : ℕ) := Wob.sig_out (𝔐 := 𝔐) (n := 1) (k = i)
  refine Sig0.of_iff ((a.and ((b.and (o 1)).or (b.not.and (o 0)))).or (a.not.and (sig_fr' (i := i) (.var 0)))) fun v => ?_
  by_cases h : lb (v 0) = 1 <;> by_cases k : t1 (v 0) = 0 <;> simp [fb, h, k]
theorem sig_fb' {n i : ℕ} {f : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn f) : Sig0 𝔐 fun v => fb (f v) = i := Sig0.ap1 (P := fun b => fb b = i) (sig_fb i) h
theorem fb_lt (b : 𝔐.N) : fb b < 4 := by unfold fb; split_ifs <;> first | omega | exact Wob.fr_le b
open Classical in
/-- The sum in a member. -/
noncomputable def mS (g : 𝔐.N → 𝔐.N) (b : 𝔐.N) : 𝔐.N := if lb b = 1 then Wob.ad g (t1 b) (Wob.ins (at' (v (t2 b))) (Wob.ins (at' (nu (t3 b))) 0)) else mu g b
/-- **The member of a box.** -/
noncomputable def mB (g : 𝔐.N → 𝔐.N) (b : 𝔐.N) : 𝔐.N := gE (mS g b)
open Classical in
theorem kL_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ W, F W = if W = 0 then 0 else if lb (hd W) = 1 ∧ t1 (hd W) = 0 then t2 (hd W) + 1 else F (tl W) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then 0 else if lb (hd W) = 1 ∧ t1 (hd W) = 0 then t2 (hd W) + 1 else ent s (tl W)) (by tdd)
  refine ⟨F, hF, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]; by_cases W0 : W = 0
  · rw [if_pos W0, if_pos W0]
  · rw [val _ (tl_lt W0)]
/-- L + 1 for the first box k[∗; L, d] of W; 0 if there is none. -/
noncomputable def kL (W : 𝔐.N) : 𝔐.N := kL_ex.choose W
theorem fn_kL : Fn fun v : Fin 1 → 𝔐.N => kL (v 0) := kL_ex.choose_spec.1
theorem kL_nil : kL (0 : 𝔐.N) = 0 := by rw [kL, kL_ex.choose_spec.2, if_pos rfl]
open Classical in
theorem kL_cons (b R : 𝔐.N) : kL (cons b R) = if lb b = 1 ∧ t1 b = 0 then t2 b + 1 else kL R := by rw [kL, kL_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
open Classical in
/-- **The number q of kind 2**: with L the set of the free box k: ℓ for L = E without g[∗]; G([v L]) without g[∗]; G([v L, seed]) with it. -/
noncomputable def qv (W : 𝔐.N) : 𝔐.N :=
  if kL W = 0 then 0 else if Mb bg W then gE (Wob.ins (at' (v (pd (kL W)))) (cons (at' 0) 0)) else if pd (kL W) = 0 then Cml.ell else gE (cons (at' (v (pd (kL W)))) 0)
theorem fn_gE : Fn fun x : Fin 1 → 𝔐.N => gE (x 0) := by unfold gE; rdd [Fn.mv]
theorem fn_at : Fn fun x : Fin 1 → 𝔐.N => at' (x 0) := by unfold at'; tdd
theorem fn_qv : Fn fun x : Fin 1 → 𝔐.N => qv (x 0) := by
  classical
  have k : Fn fun x : Fin 1 → 𝔐.N => kL (x 0) := fn_kL
  have p : Fn fun x : Fin 1 → 𝔐.N => pd (kL (x 0)) := by tdd [k]
  have w := fn_v.app1 p
  have this : Fn fun x : Fin 1 → 𝔐.N => cons (at' (x 0)) 0 := by unfold at'; tdd
  refine .ite (by tdd [k]) (.const _) (.ite (sig_mb.ap2 (.const _) (.var 0)) (fn_gE.app1 (Wob.fn_ins.app2 (fn_at.app1 w) (.const _))) (.ite (by tdd [p]) (.const _) (fn_gE.app1 (Fn.app1 (F := fun y => cons (at' y) 0) this w))))
open Classical in
/-- The value from the table. -/
noncomputable def Vt (W c : 𝔐.N) : 𝔐.N := if pr 3 c = 0 then mv 0 (gE (pr 2 c)) (gE (pr 1 c)) (pr 0 c) else if pr 2 c = 0 then mv 1 0 (gE (pr 1 c)) (pr 0 c) else mv (1 + 1) 0 (qv W) (pr 0 c)
theorem fn_Vt : Fn fun v : Fin 2 → 𝔐.N => Vt (v 0) (v 1) := by unfold Vt; rdd [Fn.mv, (fn_pr _).app1, fn_gE.app1, fn_qv.app1]
open Classical in
/-- One more box. -/
noncomputable def upd (g : 𝔐.N → 𝔐.N) (b c : 𝔐.N) (i : ℕ) : 𝔐.N := if fb b = i then Wob.ins (at' (mB g b)) (pr i c) else pr i c
open Classical in
theorem tb_ex : ∃ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ ∀ W, T W = if W = 0 then pair (cons (at' 0) 0) (pair 0 (pair 0 0)) else
    pair (upd (fun p => Vt p (T p)) (hd W) (T (tl W)) 0) (pair (upd (fun p => Vt p (T p)) (hd W) (T (tl W)) 1) (pair (upd (fun p => Vt p (T p)) (hd W) (T (tl W)) 2) (upd (fun p => Vt p (T p)) (hd W) (T (tl W)) 3))) := by
  obtain ⟨T, hT, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then pair (cons (at' 0) 0) (pair 0 (pair 0 0)) else
    pair (upd (fun p => Vt p (ent s p)) (hd W) (ent s (tl W)) 0) (pair (upd (fun p => Vt p (ent s p)) (hd W) (ent s (tl W)) 1) (pair (upd (fun p => Vt p (ent s p)) (hd W) (ent s (tl W)) 2) (upd (fun p => Vt p (ent s p)) (hd W) (ent s (tl W)) 3))))
    (by simp only [upd, mB, mS, mu, Wob.ad]; tdd [sig_fb', Wob.fn_ins.app2, (fn_pr _).app1, fn_Vt.app2, fn_gE.app1, fn_at.app1, fn_v.app1, fn_nu.app1])
  refine ⟨T, hT, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]
  split_ifs with W0
  · rfl
  have c {a b : 𝔐.N} (l : a ≤ hd W) : Wob.ad (fun p => Vt p (ent s p)) a b = Wob.ad (fun p => Vt p (T p)) a b := by
    unfold Wob.ad; split_ifs with a0
    · rfl
    · beta_reduce; rw [val _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))]
  have m : mB (fun p => Vt p (ent s p)) (hd W) = mB (fun p => Vt p (T p)) (hd W) := by simp only [mB, mS, mu, c (t1_le _), c (t2_le _), c (t3_le _)]
  simp only [upd, m, val _ (tl_lt W0)]
noncomputable def tb (W : 𝔐.N) : 𝔐.N := tb_ex.choose W
theorem fn_tb : Fn fun v : Fin 1 → 𝔐.N => tb (v 0) := tb_ex.choose_spec.1
/-- **The sum of the members of the boxes with i free places**, for i = 0 with the seed. -/
noncomputable def A (i : ℕ) (W : 𝔐.N) : 𝔐.N := pr i (tb W)
theorem fn_A (i : ℕ) : Fn fun v : Fin 1 → 𝔐.N => A i (v 0) := (fn_pr i).app1 fn_tb
/-- **The value of a name.** -/
noncomputable def V (W : 𝔐.N) : 𝔐.N := Vt W (tb W)
theorem fn_V : Fn fun v : Fin 1 → 𝔐.N => V (v 0) := fn_Vt.app2 (.var 0) fn_tb
open Classical in
theorem V_def (W : 𝔐.N) : V W = if A 3 W = 0 then mv 0 (gE (A 2 W)) (gE (A 1 W)) (A 0 W) else if A 2 W = 0 then mv 1 0 (gE (A 1 W)) (A 0 W) else mv (1 + 1) 0 (qv W) (A 0 W) := rfl
theorem VF0 (h : A 3 W = 0) : V W = mv 0 (gE (A 2 W)) (gE (A 1 W)) (A 0 W) := by rw [V_def, if_pos h]
theorem VF1 (h : A 3 W ≠ 0) (k : A 2 W = 0) : V W = mv 1 0 (gE (A 1 W)) (A 0 W) := by rw [V_def, if_neg h, if_pos k]
theorem VF2 (h : A 3 W ≠ 0) (k : A 2 W ≠ 0) : V W = mv (1 + 1) 0 (qv W) (A 0 W) := by rw [V_def, if_neg h, if_neg k]
theorem A_nil : A 0 (0 : 𝔐.N) = cons (at' 0) 0 ∧ A 1 (0 : 𝔐.N) = 0 ∧ A 2 (0 : 𝔐.N) = 0 ∧ A 3 (0 : 𝔐.N) = 0 := by
  have : tb (0 : 𝔐.N) = _ := tb_ex.choose_spec.2 0
  rw [if_pos rfl] at this
  simp [A, this, pr]
open Classical in
theorem A_ne (h : W ≠ 0) {i : ℕ} (l : i < 4) : A i W = if fb (hd W) = i then Wob.ins (at' (mB V (hd W))) (A i (tl W)) else A i (tl W) := by
  have e : tb W = _ := tb_ex.choose_spec.2 W
  rw [if_neg h] at e
  have : A i W = upd V (hd W) (tb (tl W)) i := by
    rw [A, e]; rcases i with _ | _ | _ | _ | i <;> first | omega | (simp only [pr, fst_pair, snd_pair]; rfl)
  rw [this]; rfl
open Classical in
theorem A_cons {i : ℕ} (l : i < 4) : A i (cons b r) = if fb b = i then Wob.ins (at' (mB V b)) (A i r) else A i r := by rw [A_ne (cons_ne _ _) l, hd_cons, tl_cons]

/-! ### The quotients by c and n, and the name N -/

open Classical in
/-- W/c is {n} or empty. -/
noncomputable def qC (W : 𝔐.N) : 𝔐.N := if Mb nn W then cons nn 0 else 0
open Classical in
theorem qN_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ W, F W = if W = 0 then 0 else if hd W = nc ∨ lb (hd W) = 1 + 1 then cons (hd W) (F (tl W)) else F (tl W) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then 0 else if hd W = nc ∨ lb (hd W) = 1 + 1 then cons (hd W) (ent s (tl W)) else ent s (tl W)) (by tdd)
  refine ⟨F, hF, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]; by_cases W0 : W = 0
  · rw [if_pos W0, if_pos W0]
  · rw [val _ (tl_lt W0)]
/-- **W/n**: the boxes c and f of W. -/
noncomputable def qN (W : 𝔐.N) : 𝔐.N := qN_ex.choose W
theorem fn_qN : Fn fun v : Fin 1 → 𝔐.N => qN (v 0) := qN_ex.choose_spec.1
theorem qN_nil : qN (0 : 𝔐.N) = 0 := by rw [qN, qN_ex.choose_spec.2, if_pos rfl]
open Classical in
theorem qN_cons (b R : 𝔐.N) : qN (cons b R) = if b = nc ∨ lb b = 1 + 1 then cons b (qN R) else qN R := by rw [qN, qN_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
open Classical in
/-- One box of N. -/
noncomputable def nS1 (c b f : 𝔐.N) : 𝔐.N :=
  if b = bh then cons (node 0 (fst c) 0 en) (cons (node 0 0 (fst (snd c)) en) f) else
  if lb b = 1 ∧ t1 b = 0 then cons (kb 0 (t2 b) (snd (snd c))) (cons (kb (fst c) 0 0) f) else cons b f
theorem nN_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ c R, R = 0 ∧ F c R = 0 ∨ R ≠ 0 ∧ F c R = nS1 c (hd R) (F c (tl R)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun c R s => if R = 0 then 0 else nS1 c (hd R) (ent s (pair c (tl R)))) (by unfold nS1; tdd [fn_kb.app3])
  refine ⟨F, hF, fun c R => ?_⟩
  obtain ⟨s, h, val⟩ := e c R
  by_cases R0 : R = 0
  · exact .inl ⟨R0, by rw [h, if_pos R0]⟩
  · exact .inr ⟨R0, by rw [h, if_neg R0, val _ _ (add_lt_add_right (tl_lt R0) c)]⟩
/-- **The name N** for R = W and c = (place of W/x, place of W/tail, rd b + 1): h[∗,∗] is replaced by h[W/x,∗], h[∗,W/tail], and k[∗;L,∞] by k[∗;L,rd b], k[W/x;E,∞]. -/
noncomputable def nN (c R : 𝔐.N) : 𝔐.N := nN_ex.choose c R
theorem fn_nN : Fn fun v : Fin 2 → 𝔐.N => nN (v 0) (v 1) := nN_ex.choose_spec.1
theorem nN_nil (c : 𝔐.N) : nN c 0 = 0 := ((nN_ex.choose_spec.2 c 0).resolve_right fun h => h.1 rfl).2
theorem nN_cons (c b R : 𝔐.N) : nN c (cons b R) = nS1 c b (nN c R) := by
  have := ((nN_ex.choose_spec.2 c (cons b R)).resolve_left fun h => cons_ne _ _ h.1).2
  rwa [hd_cons, tl_cons] at this

/-! ### Membership and quotient -/

section
variable (S : LS 𝔐) (q : 𝔐.N → 𝔐.N → 𝔐.N)
/-- The box b of W contains t. -/
def ht (t W b : 𝔐.N) : Prop := lb b = lb t ∧ (lb t = 1 ∧ q (lP t) (pl W (t1 b)) ≠ 0 ∧ S.mem (t2 t) (t2 b) ∧ Bl (dp (t2 t)) (t3 b) ∨
  ¬ lb t = 1 ∧ q (t1 t) (pl W (t1 b)) ≠ 0 ∧ q (t2 t) (pl W (t2 b)) ≠ 0 ∧ q (t3 t) (pl W (t3 b)) ≠ 0)
/-- The boxes with one place p changed to p/x. -/
noncomputable def u1 (t W b : 𝔐.N) : 𝔐.N := node (lb b) (pd (q (t1 t) (pl W (t1 b)))) (t2 b) (t3 b)
noncomputable def u2 (t W b : 𝔐.N) : 𝔐.N := node (lb b) (t1 b) (pd (q (t2 t) (pl W (t2 b)))) (t3 b)
noncomputable def u3 (t W b : 𝔐.N) : 𝔐.N := node (lb b) (t1 b) (t2 b) (pd (q (t3 t) (pl W (t3 b))))
open Classical in
/-- The place of N, for t = k_b x. -/
noncomputable def pN (t W : 𝔐.N) : 𝔐.N := if t2 t = L0 then pd (q (lP t) W) else nN (pair (pd (q (lP t) W)) (pair (pd (q (t2 (t1 t)) W)) (dp (t2 t) + 1))) W + 1
open Classical in
/-- **The new boxes in front of r.** -/
noncomputable def nx (t W b r : 𝔐.N) : 𝔐.N :=
  if lb t = 1 then
    if K2 W ∧ t1 b = 0 then cons (kb 0 (S.quo (t2 t) (t2 b)) (t3 b)) (cons (kb (pN q t W) 0 0) r)
    else cons (kb (t1 b) (S.quo (t2 t) (t2 b)) (t3 b)) (cons (kb (t1 b) (t2 b) (dp (t2 t) + 1)) (cons (kb (pd (q (lP t) (pl W (t1 b)))) (t2 b) (t3 b)) r))
  else if lb t = 1 + 1 + 1 then cons (u3 q t W b) r
  else if lb t = 0 then cons (u1 q t W b) (cons (u2 q t W b) r)
  else cons (u1 q t W b) (cons (u2 q t W b) (cons (u3 q t W b) r))
open Classical in
/-- One step along the list. -/
noncomputable def stp (t W R f : 𝔐.N) : 𝔐.N :=
  if R = 0 then 0 else if ht S q t W (hd R) then nx S q t W (hd R) (tl R) + 1 else if f = 0 then 0 else cons (hd R) (pd f) + 1
open Classical in
/-- The quotient plus 2, from the walk along the list. -/
noncomputable def fin (t W f : 𝔐.N) : 𝔐.N :=
  if t = cc then (if Mb nc W then qC W + 1 + 1 else 0) else if t = atom 0 then (if Mb nn W then qN W + 1 + 1 else 0) else if f = 0 then 0 else f + 1
end
variable (S : LS 𝔐)
theorem fn_fin : Fn fun v : Fin 3 → 𝔐.N => fin (v 0) (v 1) (v 2) := by
  classical
  have a (c : 𝔐.N) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Mb c (v 1) := sig_mb.ap2 (.const _) (.var 1)
  have b : Fn fun v : Fin 3 → 𝔐.N => qC (v 1) := .ite (a _) (.const _) (.const _)
  have c : Fn fun v : Fin 3 → 𝔐.N => qN (v 1) := fn_qN.app1 (.var 1)
  refine .ite (by tdd) (.ite (a _) (by tdd [b]) (.const _)) (.ite (by tdd) (.ite (a _) (by tdd [c]) (.const _)) (by tdd))
theorem rp_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧
    ∀ c R, F c R = stp S (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (F c (tl R)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun c R w => stp S (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (ent w (pair c (tl R))))
    (by simp only [stp, ht, nx, u1, u2, u3, pN, Bl]; tdd [fn_pl.app2, S.sig_mem.ap2, S.fn_quo.app2, fn_dp.app1, fn_lP.app1, fn_nN.app2, fn_kb.app3, sig_k2.ap1])
  refine ⟨F, hF, fun c R => ?_⟩
  obtain ⟨w, h, val⟩ := e c R
  rw [h]
  by_cases R0 : R = 0
  · rw [stp, stp, if_pos R0, if_pos R0]
  · rw [val _ _ (add_lt_add_right (tl_lt R0) c)]
noncomputable def rp (c R : 𝔐.N) : 𝔐.N := (rp_ex S).choose c R
theorem fn_rp : Fn fun v : Fin 2 → 𝔐.N => rp S (v 0) (v 1) := (rp_ex S).choose_spec.1
theorem rp_def (c R : 𝔐.N) : rp S c R = stp S (fun a b => ent (snd (snd c)) (pair a b)) (fst c) (fst (snd c)) R (rp S c (tl R)) := (rp_ex S).choose_spec.2 c R
theorem lP_lt (t0 : t ≠ 0) : lP t < t := by
  unfold lP; split_ifs
  · exact t1_lt t0
  · exact (t1_le _).trans_lt (t1_lt t0)
theorem stp_congr {q q' : 𝔐.N → 𝔐.N → 𝔐.N} (t0 : t ≠ 0) (h : ∀ a b, a < t → b ≤ W → q a b = q' a b) (l : R ≤ W) (f : 𝔐.N) : stp S q t W R f = stp S q' t W R f := by
  by_cases R0 : R = 0
  · rw [stp, stp, if_pos R0, if_pos R0]
  have k : hd R ≤ W := (hd_le R).trans l
  have e1 := h _ _ (t1_lt t0) (pl_le ((t1_le _).trans k)); have e2 := h _ _ (t2_lt t0) (pl_le ((t2_le _).trans k)); have e3 := h _ _ (t3_lt t0) (pl_le ((t3_le _).trans k))
  have e4 := h _ _ (lP_lt t0) (pl_le ((t1_le _).trans k)); have e5 := h _ _ (lP_lt t0) (le_refl W); have e6 := h _ _ ((t2_le _).trans_lt (t1_lt t0)) (le_refl W)
  have hh : ht S q t W (hd R) = ht S q' t W (hd R) := by unfold ht; rw [e1, e2, e3, e4]
  have hp : pN q t W = pN q' t W := by unfold pN; rw [e5, e6]
  have hn : nx S q t W (hd R) (tl R) = nx S q' t W (hd R) (tl R) := by unfold nx u1 u2 u3; rw [e1, e2, e3, e4, hp]
  by_cases g : ht S q t W (hd R)
  · rw [stp, stp, if_neg R0, if_neg R0, if_pos g, if_pos (hh ▸ g), hn]
  · rw [stp, stp, if_neg R0, if_neg R0, if_neg g, if_neg (show ¬ ht S q' t W (hd R) from hh ▸ g)]

theorem Q_ex : ∃ Q : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1)) ∧ ∀ t W, t ≠ 0 → ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧
    Q t W = fin t W (F W) ∧ ∀ R, R ≤ W → F R = stp S Q t W R (F (tl R)) := by
  obtain ⟨Q, hQ, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t W w => fin t W (rp S (pair t (pair W w)) W)) (fn_fin.app3 (.var 0) (.var 1) ((fn_rp S).app2 (.pair (.var 0) (.pair (.var 1) (.var 2))) (.var 1)))
  refine ⟨Q, hQ, fun t W t0 => ?_⟩
  obtain ⟨w, h, val⟩ := e t W
  refine ⟨rp S (pair t (pair W w)), (fn_rp S).app2 (.const _) (.var 0), h, fun R l => ?_⟩
  rw [rp_def]; simp only [fst_pair, snd_pair]
  exact stp_congr S t0 (fun a b ha hb => val _ _ (add_lt_add_of_lt_of_le ha hb)) l _
/-- **Membership and quotient.** -/
noncomputable def Q (t W : 𝔐.N) : 𝔐.N := (Q_ex S).choose t W
theorem fn_Q : Fn fun v : Fin 2 → 𝔐.N => Q S (v 0) (v 1) := (Q_ex S).choose_spec.1
/-- **The quotient W/t.** -/
noncomputable def qq (t W : 𝔐.N) : 𝔐.N := pd (pd (Q S t W))
theorem fn_qq : Fn fun v : Fin 2 → 𝔐.N => qq S (v 0) (v 1) := by unfold qq; tdd [(fn_Q S).app2]
/-- F is the quotient along the tails of W, for t not c and not n. -/
structure Tail (F : 𝔐.N → 𝔐.N) (t W : 𝔐.N) : Prop where
  fn : Fn fun v : Fin 1 → 𝔐.N => F (v 0)
  mem : Q S t W ≠ 0 ↔ F W ≠ 0
  quo : qq S t W = pd (F W)
  nil : F 0 = 0
  hit : ∀ R, R ≤ W → R ≠ 0 → ht S (Q S) t W (hd R) → F R = nx S (Q S) t W (hd R) (tl R) + 1
  miss : ∀ R, R ≤ W → R ≠ 0 → ¬ ht S (Q S) t W (hd R) → F R ≠ 0 → F (tl R) ≠ 0 ∧ F R = cons (hd R) (pd (F (tl R))) + 1
  go : ∀ R, R ≤ W → R ≠ 0 → F (tl R) ≠ 0 → F R ≠ 0
theorem tail_ex (t0 : t ≠ 0) (tc : t ≠ cc) (tn : t ≠ atom 0) (W : 𝔐.N) : ∃ F, Tail S F t W := by
  obtain ⟨F, hF, e, c⟩ := (Q_ex S).choose_spec.2 t W t0
  change Q S t W = _ at e
  change ∀ R, R ≤ W → F R = stp S (Q S) t W R (F (tl R)) at c
  rw [fin, if_neg tc, if_neg tn] at e
  refine ⟨F, hF, ?_, ?_, ?_, fun R l R0 h => ?_, fun R l R0 h k => ?_, fun R l R0 h => ?_⟩
  · rw [e]; split_ifs with h
    · simp [h]
    · simp [h]
  · rw [qq, e]; split_ifs with h
    · rw [h, pd_zero, pd_zero]
    · rw [pd_succ]
  · rw [c 0 _root_.zero_le, stp, if_pos rfl]
  · rw [c R l, stp, if_neg R0, if_pos h]
  · rw [c R l, stp, if_neg R0, if_neg h] at k ⊢
    split_ifs with g
    · rw [if_pos g] at k; exact absurd rfl k
    · exact ⟨g, rfl⟩
  · rw [c R l, stp, if_neg R0, if_neg h]; split_ifs <;> exact succ_ne_zero _
theorem Q_cc (W : 𝔐.N) : Q S cc W ≠ 0 ↔ Mb nc W := by
  obtain ⟨F, -, e, -⟩ := (Q_ex S).choose_spec.2 cc W (cons_ne _ _); change Q S cc W = _ at e
  rw [e, fin, if_pos rfl]; split_ifs with h
  · exact iff_of_true (succ_ne_zero _) h
  · exact iff_of_false (fun k => k rfl) h
theorem qq_cc (h : Mb nc W) : qq S cc W = qC W := by
  obtain ⟨F, -, e, -⟩ := (Q_ex S).choose_spec.2 cc W (cons_ne _ _); change Q S cc W = _ at e
  rw [qq, e, fin, if_pos rfl, if_pos h, pd_succ, pd_succ]
theorem a0_cc : (atom 0 : 𝔐.N) ≠ cc := by unfold cc; exact atom_inj.not.mpr (show (0 : 𝔐.N) ≠ 1 + 1 from (succ_ne_zero _).symm)
theorem Q_a0 (W : 𝔐.N) : Q S (atom 0) W ≠ 0 ↔ Mb nn W := by
  obtain ⟨F, -, e, -⟩ := (Q_ex S).choose_spec.2 (atom 0) W (cons_ne _ _); change Q S (atom 0) W = _ at e
  rw [e, fin, if_neg a0_cc, if_pos rfl]; split_ifs with h
  · exact iff_of_true (succ_ne_zero _) h
  · exact iff_of_false (fun k => k rfl) h
theorem qq_a0 (h : Mb nn W) : qq S (atom 0) W = qN W := by
  obtain ⟨F, -, e, -⟩ := (Q_ex S).choose_spec.2 (atom 0) W (cons_ne _ _); change Q S (atom 0) W = _ at e
  rw [qq, e, fin, if_neg a0_cc, if_pos rfl, if_pos h, pd_succ, pd_succ]
/-- The place of W/t. -/
theorem pd_Q (t0 : t ≠ 0) (h : Q S t W ≠ 0) : pd (Q S t W) = qq S t W + 1 := by
  obtain ⟨F, -, e, -⟩ := (Q_ex S).choose_spec.2 t W t0; change Q S t W = _ at e
  have : pd (Q S t W) ≠ 0 := by
    rw [e, fin] at h ⊢
    split_ifs at h ⊢ <;> first | exact absurd rfl h | (rw [pd_succ]; first | exact succ_ne_zero _ | assumption)
  obtain ⟨k, e'⟩ := (zero_or_succ (pd (Q S t W))).resolve_left this
  rw [qq, e', pd_succ]

end LogicUnity.CrossRepo.WeakBase.Cup.Box
