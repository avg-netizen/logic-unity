import LogicUnity.CrossRepo.RoadWeakBaseCovOrdMap

/-!
# WEAK BASE, a well-order below the covering, part 1: exponents as trees, and how their words are read, in every model of RCA₀

A label is a tree of Σ that stands for an exponent below ε₀: `L0` for 0 and `Kl P b` for P + ω^b. It is chosen so that it is the tree of ω^(P + ω^b) in the trees of sources: `Kl P b` = b₁(P, b, a₀) if b = 0, and b₁(b₀(P, tail b, a₀), b, a₀) otherwise.
* `Lb t`: t is a label. `ww t`: its word. `xl t`: its value, an exponent.
* `rdg d c t`: the word of t, read after the letter c with the base letter d. `rdg_step`: the word of P + ω^b is read by one step more.
* **`rdg_lab`**: this reading, as a tree, is t again. **`rdg_top`**: over a list T, the word of ω^b after a letter with the tree X gives b₁(b₀(X, tail b, a₀), b, a₀), or b₁(X, a₁, a₀) for b = 0.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE.Clo
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b r s t u v w n p q c d P T : 𝔐.N}
open RCA0 Ktc Skl

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Labels -/

/-- The label of 0. -/
def L0 : 𝔐.N := atom 1
theorem L0_ne : (L0 : 𝔐.N) ≠ node a x y z := atom_ne_node _ _ _ _ _

open Classical in
theorem tb_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node 1 (t1 t) (t2 t) (t3 t) then (if t2 t = L0 then atom 0 else node 0 (atom 0) (F (t2 t)) (atom 0)) else atom 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node 1 (t1 t) (t2 t) (t3 t) then (if t2 t = L0 then atom 0 else node 0 (atom 0) (ent s (t2 t)) (atom 0)) else atom 0) (by unfold L0; tdd)
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]; split_ifs with k l
  · rfl
  · rw [val _ (t2_lt (by rw [k]; exact node_ne _ _ _ _))]
  · rfl
/-- **The tail of a label**: a comb whose length is the right depth of the label. -/
noncomputable def tb (t : 𝔐.N) : 𝔐.N := tb_ex.choose t
theorem fn_tb : Fn fun v : Fin 1 → 𝔐.N => tb (v 0) := tb_ex.choose_spec.1

open Classical in
/-- The first part of the tree of P + ω^b: P, and beside it the tail of b. -/
noncomputable def fp (P b : 𝔐.N) : 𝔐.N := if b = L0 then P else node 0 P (tb b) (atom 0)
/-- **The label of P + ω^b.** -/
noncomputable def Kl (P b : 𝔐.N) : 𝔐.N := node 1 (fp P b) b (atom 0)
theorem fn_fp : Fn fun v : Fin 2 → 𝔐.N => fp (v 0) (v 1) := by unfold fp L0; tdd [fn_tb.app1]
theorem fn_Kl : Fn fun v : Fin 2 → 𝔐.N => Kl (v 0) (v 1) := by unfold Kl; tdd [fn_fp.app2]
theorem fp_L0 (P : 𝔐.N) : fp P L0 = P := if_pos rfl
theorem fp_ne (h : b ≠ L0) (P : 𝔐.N) : fp P b = node 0 P (tb b) (atom 0) := if_neg h
theorem Kl_ne : Kl P b ≠ L0 := node_ne_atom _ _ _ _ _
open Classical in
theorem tb_Kl (P b : 𝔐.N) : tb (Kl P b) = if b = L0 then atom 0 else node 0 (atom 0) (tb b) (atom 0) := by
  rw [tb, tb_ex.choose_spec.2, Kl, t1_node, t2_node, t3_node, if_pos rfl]; rfl
theorem le_fp (P b : 𝔐.N) : P ≤ fp P b := by unfold fp; split_ifs; exacts [le_rfl, (lt_node _ _ _ _).1.le]
theorem lt_Kl (P b : 𝔐.N) : P < Kl P b ∧ b < Kl P b := ⟨(le_fp P b).trans_lt (lt_node _ _ _ _).1, (lt_node _ _ _ _).2.1⟩
open Classical in
/-- The part P of a label P + ω^b. -/
noncomputable def lP (t : 𝔐.N) : 𝔐.N := if t2 t = L0 then t1 t else t1 (t1 t)
theorem fn_lP : Fn fun v : Fin 1 → 𝔐.N => lP (v 0) := by unfold lP L0; tdd
@[simp] theorem lP_Kl (P b : 𝔐.N) : lP (Kl P b) = P := by
  rw [lP, Kl, t2_node, t1_node, fp]; split_ifs
  · rfl
  · rw [t1_node]
@[simp] theorem t2_Kl (P b : 𝔐.N) : t2 (Kl P b) = b := t2_node _ _ _ _
theorem Kl_inj {P' b' : 𝔐.N} (h : Kl P b = Kl P' b') : P = P' ∧ b = b' := ⟨by rw [← lP_Kl P b, h, lP_Kl], by rw [← t2_Kl P b, h, t2_Kl]⟩

open Classical in
/-- Recursion on labels with two parts. -/
theorem lab_rec {H : 𝔐.N → 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 2 → 𝔐.N => H (v 0) (v 1)) (a : 𝔐.N) :
    ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ (∀ P b, F (Kl P b) = H (F P) (F b)) ∧ ∀ t, t ≠ Kl (lP t) (t2 t) → F t = a := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = Kl (lP t) (t2 t) then H (ent s (lP t)) (ent s (t2 t)) else a) (by tdd [fn_Kl.app2, fn_lP.app1, hH.app2, fn_tb.app1])
  refine ⟨F, hF, fun P b => ?_, fun t h => ?_⟩
  · obtain ⟨s, h, val⟩ := e (Kl P b)
    rw [h, lP_Kl, t2_Kl, if_pos rfl, val _ (lt_Kl P b).1, val _ (lt_Kl P b).2]
  · obtain ⟨s, k, -⟩ := e t
    rw [k, if_neg h]
theorem L0_lab : (L0 : 𝔐.N) ≠ Kl (lP L0) (t2 L0) := fun h => Kl_ne h.symm

theorem ww_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ (∀ P b, F (Kl P b) = wjoin thr (F P) (cons 0 (whi (F b)))) ∧ ∀ t, t ≠ Kl (lP t) (t2 t) → F t = 0 :=
  lab_rec (H := fun p b => wjoin thr p (cons 0 (whi b))) (by tdd [fn_wjoin.app3, fn_whi.app1]) 0
/-- **The word of a label.** -/
noncomputable def ww (t : 𝔐.N) : 𝔐.N := ww_ex.choose t
theorem fn_ww : Fn fun v : Fin 1 → 𝔐.N => ww (v 0) := ww_ex.choose_spec.1
theorem ww_Kl (P b : 𝔐.N) : ww (Kl P b) = wjoin thr (ww P) (cons 0 (whi (ww b))) := ww_ex.choose_spec.2.1 P b
theorem ww_L0 : ww (L0 : 𝔐.N) = 0 := ww_ex.choose_spec.2.2 _ L0_lab

theorem xl_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ (∀ P b, F (Kl P b) = ad (F P) (om (F b) 0 0)) ∧ ∀ t, t ≠ Kl (lP t) (t2 t) → F t = 0 :=
  lab_rec (H := fun p b => ad p (om b 0 0)) (by rdd [fn_ad.app2, Fn.om]) 0
/-- **The value of a label**, an exponent. -/
noncomputable def xl (t : 𝔐.N) : 𝔐.N := xl_ex.choose t
theorem fn_xl : Fn fun v : Fin 1 → 𝔐.N => xl (v 0) := xl_ex.choose_spec.1
theorem xl_Kl (P b : 𝔐.N) : xl (Kl P b) = ad (xl P) (om (xl b) 0 0) := xl_ex.choose_spec.2.1 P b
theorem xl_L0 : xl (L0 : 𝔐.N) = 0 := xl_ex.choose_spec.2.2 _ L0_lab

open Classical in
theorem lb_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = L0 then 1 else if t = Kl (lP t) (t2 t) then (if F (lP t) = 1 ∧ F (t2 t) = 1 then 1 else 0) else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = L0 then 1 else if t = Kl (lP t) (t2 t) then (if ent s (lP t) = 1 ∧ ent s (t2 t) = 1 then 1 else 0) else 0) (by unfold L0; tdd [fn_Kl.app2, fn_lP.app1, fn_tb.app1])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  by_cases k : t = Kl (lP t) (t2 t)
  · have l := lt_Kl (lP t) (t2 t); rw [← k] at l
    rw [val _ l.1, val _ l.2]
  · simp only [if_neg k]
/-- **t is a label.** -/
def Lb (t : 𝔐.N) : Prop := lb_ex.choose t = 1
theorem sig_lb : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Lb (v 0) := by unfold Lb; rdd [(lb_ex (𝔐 := 𝔐)).choose_spec.1.app1]
theorem lb_L0 : Lb (L0 : 𝔐.N) := by rw [Lb, lb_ex.choose_spec.2, if_pos rfl]
theorem lb_Kl : Lb (Kl P b) ↔ Lb P ∧ Lb b := by
  unfold Lb; rw [lb_ex.choose_spec.2 (Kl P b), if_neg Kl_ne, lP_Kl, t2_Kl, if_pos rfl]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun h => one_ne h.symm) h
theorem lb_cases (h : Lb t) : t = L0 ∨ ∃ P b, t = Kl P b ∧ Lb P ∧ Lb b := by
  by_cases h0 : t = L0
  · exact .inl h0
  by_cases k : t = Kl (lP t) (t2 t)
  · exact .inr ⟨_, _, k, lb_Kl.mp (k ▸ h)⟩
  · rw [Lb, lb_ex.choose_spec.2, if_neg h0, if_neg k] at h; exact absurd h.symm one_ne

/-! ### Their words are pure -/

theorem pu_ww (h : Lb t) : Pu (ww t) := by
  refine strong1 (R := fun t => Lb t → Pu (ww t)) (by rdd [sig_lb.ap1, sig_pu.ap1, fn_ww.app1]) (fun t ih h => ?_) t h
  rcases lb_cases h with rfl | ⟨P, b, rfl, hP, hb⟩
  · rw [ww_L0]; exact pu_nil
  · rw [ww_Kl]; exact pu_join (ih _ (lt_Kl _ _).1 hP) (raise_spec (ih _ (lt_Kl _ _).2 hb)).1

/-! ### The reading -/

theorem wtg_app (h : Wl u) (d z : 𝔐.N) : wtg d (app u z) = app (wtg d u) (wtg d z) := by
  refine strong1 (R := fun u => Wl u → wtg d (app u z) = app (wtg d u) (wtg d z)) (by rdd [sig_wl.ap1, fn_wtg.app2, fn_app.app2]) (fun u ih h => ?_) u h
  by_cases u0 : u = 0
  · rw [u0, app_nil, wtg_nil, app_nil]
  · obtain ⟨e, h'⟩ := h.eq u0
    have k := ih _ (tl_lt u0) h'
    rw [e, app_cons, wtg_cons, wtg_cons, app_cons, k]
/-- The letters of a raised word, shifted by n, then read over the letter d, are those of the word itself over d + 1 + n. -/
theorem wtg_hi (h : Pu w) (d n : 𝔐.N) : wtg d (wsh thr n (whi w)) = wtg (d + 1 + n) w := by
  obtain ⟨h1, -, h2⟩ := h
  refine strong1 (R := fun w => Wl w → (∀ k, k < leng w → nth w k = 0 ∨ thr ≤ nth w k) → wtg d (wsh thr n (whi w)) = wtg (d + 1 + n) w) (by rdd [sig_wl.ap1, fn_leng.app1, fn_nth.app2, fn_wtg.app2, fn_wsh.app3, fn_whi.app1]) (fun w ih h1 h2 => ?_) w h1 h2
  by_cases w0 : w = 0
  · rw [w0, whi_nil, wsh_nil, wtg_nil, wtg_nil]
  · obtain ⟨e, h'⟩ := h1.eq w0
    have k := ih _ (tl_lt w0) h' fun k l => by rw [← nth_tl w0]; exact h2 _ ((succ_lt_leng w0).mpr l)
    have l := h2 0 (zero_lt_leng w0)
    rw [nth_hd w0] at l
    rw [e, whi_cons, wsh_cons, wtg_cons, wtg_cons, k]
    refine congrArg (cons · _) ?_
    have sub (m : 𝔐.N) : mns (thr + m) thr = m := RCA0.cancel thr _ _ (mns_add le_self_add)
    rcases l with l | l
    · rw [if_pos l, if_neg (lt_irrefl _), if_neg le_self_add.not_gt, if_pos (l ▸ thr_pos), sub]
    · have l0 : hd w ≠ 0 := (thr_pos.trans_le l).ne'
      rw [if_neg l0, if_neg (show ¬ thr + 1 + mns (hd w) thr < thr from (le_self_add.trans le_self_add).not_gt), if_neg (show ¬ thr + 1 + mns (hd w) thr + n < thr from ((le_self_add.trans le_self_add).trans le_self_add).not_gt),
        if_neg l.not_gt, show (thr : 𝔐.N) + 1 + mns (hd w) thr + n = thr + (1 + mns (hd w) thr + n) by ac_rfl, sub]
      ac_rfl

/-- **The word of t, read after the letter c with the base letter d.** -/
noncomputable def rdg (d c t : 𝔐.N) : 𝔐.N := proc d (say c) (rd (d + 1) (wtg d (ww t)))
theorem fn_rdg : Fn fun v : Fin 3 → 𝔐.N => rdg (v 0) (v 1) (v 2) := by unfold rdg say; tdd [fn_proc.app3, fn_rd.app2, fn_wtg.app2, fn_ww.app1]
theorem rdg_L0 (d c : 𝔐.N) : rdg d c L0 = say c := by rw [rdg, ww_L0, wtg_nil, rd_nil, proc_nil]
theorem ws_rdg (d c t : 𝔐.N) : Ws (rdg d c t) := ws_proc (ws_rd _ _) (by simp)
/-- **The word of P + ω^b is that of P, then the word of b read after the letter d.** -/
theorem rdg_step (hP : Lb P) (hb : Lb b) (d c : 𝔐.N) (o : On d (rdg (d + 1 + leng (ww P)) d b)) : rdg d c (Kl P b) = proc d (rdg d c P) (rdg (d + 1 + leng (ww P)) d b) := by
  have p := pu_ww hP; have q := pu_ww hb
  have t0 : (0 : 𝔐.N) < thr := thr_pos
  have e : wtg d (ww (Kl P b)) = app (wtg d (ww P)) (cons d (wtg (d + 1 + leng (ww P)) (ww b))) := by
    rw [ww_Kl, wjoin, wsh_cons, if_pos t0, wtg_app p.1, wtg_cons, if_pos t0, wtg_hi q]
  have l := (wtg_spec d p.1).2.1
  have r : rd (d + 1 + leng (ww P)) (cons d (wtg (d + 1 + leng (ww P)) (ww b))) = rdg (d + 1 + leng (ww P)) d b := by rw [rd_cons, rdg]
  rw [rdg, e]
  by_cases w0 : wtg d (ww P) = 0
  · have n0 : leng (ww P) = 0 := by rw [← l, w0, leng_nil]
    have e' : rdg d c P = say c := by rw [rdg, w0, rd_nil, proc_nil]
    rw [w0, app_nil, e', n0, _root_.add_zero, rd_cons]; rfl
  · rw [rd_app w0 _ (fun q h => ?_), l, r, proc_app (ws_rd _ _) (ws_rdg _ _ _)]; · rfl
    rw [l, r] at h
    rw [(on_iff (ws_rdg _ _ _)).mp o q h]; exact lt_succ_self _

/-- A script whose only base letter is c, without it: its tree is a₀, or it is the script of a tail. -/
theorem sA_dead (h : lv s = 0) : sA T (loop s a) = atom 0 := by rw [sA_loop, if_pos h]

/-- What is shown of the reading of t. The number p is the pair of c and T. -/
def Rg (t d p : 𝔐.N) : Prop := Lb t → fst p < d → On (fst p) (rdg d (fst p) t) ∧ lv (rdg d (fst p) t) ≠ 0 ∧ sA 0 (rdg d (fst p) t) = t ∧
  (t ≠ L0 → rdg d (fst p) t = loop (pa (rdg d (fst p) t)) (pb (rdg d (fst p) t)) ∧ lv (pb (rdg d (fst p) t)) ≠ 0 ∧ sA (snd p) (sn (fst p) (pa (rdg d (fst p) t))) = tb t)
theorem sig_rg : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Rg (v 0) (v 1) (v 2) := by
  unfold Rg L0 loop; tdd [sig_lb.ap1, sig_on.ap2, fn_rdg.app3, fn_lv.app1, fn_sA.app2, fn_sn.app2, fn_tb.app1]
/-- The step of the reading, given what is shown of its parts. -/
theorem rdg_Kl (hP : Lb P) (hb : Lb b) (c d : 𝔐.N) (h : c < d) (I : ∀ T, Rg b (d + 1 + leng (ww P)) (pair d T)) :
    rdg d c (Kl P b) = (if b = L0 then loop (rdg d c P) (say 0) else loop (seq (rdg d c P) (sn d (pa (rdg (d + 1 + leng (ww P)) d b)))) (rdg (d + 1 + leng (ww P)) d b)) := by
  have l : d < d + 1 + leng (ww P) := (lt_succ_self d).trans_le le_self_add
  have J := fun T => I T hb (by rwa [fst_pair])
  simp only [fst_pair, snd_pair] at J
  obtain ⟨j1, j2, -, j4⟩ := J 0
  rw [rdg_step hP hb d c j1]
  split_ifs with b0
  · rw [b0, rdg_L0, proc_say, if_pos rfl]
  · obtain ⟨k1, k2, -⟩ := j4 b0
    have w := ws_rdg (d + 1 + leng (ww P)) d b
    generalize rdg (d + 1 + leng (ww P)) d b = U at *
    rw [k1] at w
    have w := (ws_loop.mp w).1
    rw [k1] at j1 j2
    rw [on_loop] at j1; rw [lv_loop] at j2
    have s := sl_on w j1
    conv_lhs => rw [k1, proc_loop, if_neg k2, s, if_neg j2, ← k1]
/-- A reading without its base letter has the tree a₀. -/
theorem sA_sn (h : Lb P) (h' : c < d) (I : Rg P d (pair c T)) (T' : 𝔐.N) : sA T' (sn c (rdg d c P)) = atom 0 := by
  obtain ⟨j1, -, -, j4⟩ := I h (by rwa [fst_pair])
  simp only [fst_pair, snd_pair] at j1 j4
  by_cases P0 : P = L0
  · rw [P0, rdg_L0, sn_say, if_pos rfl, sA_nil]
  · obtain ⟨k, -⟩ := j4 P0
    rw [k] at j1 ⊢
    rw [sn_loop]; exact sA_dead ((on_loop).mp j1)
/-- **The reading of a label.** -/
theorem rdg_all (t d p : 𝔐.N) : Rg t d p := by
  refine strong3 (R := fun t d p => Rg t d p) (by rdd [sig_rg.ap3]) (fun t ih d p ht hd => ?_) t d p
  obtain ⟨c, T, hc, hT⟩ : ∃ c T, fst p = c ∧ snd p = T := ⟨_, _, rfl, rfl⟩
  rw [hc] at hd; rw [hc, hT]
  rcases lb_cases ht with rfl | ⟨P, b, rfl, hP, hb⟩
  · rw [rdg_L0]
    exact ⟨on_say.mpr rfl, by rw [lv_say]; exact one_ne, sA_say' _, fun h => absurd rfl h⟩
  · have IP (T : 𝔐.N) := ih P (lt_Kl _ _).1 d (pair c T)
    have Ib (T : 𝔐.N) := ih b (lt_Kl _ _).2 (d + 1 + leng (ww P)) (pair d T)
    have l : d < d + 1 + leng (ww P) := (lt_succ_self d).trans_le le_self_add
    have e := rdg_Kl hP hb c d hd Ib
    have dead := sA_sn hP hd (IP T) T
    obtain ⟨p1, p2, p3, -⟩ := IP T hP (by rwa [fst_pair])
    simp only [fst_pair] at p1 p2 p3
    have Jb := fun T => Ib T hb (by rwa [fst_pair])
    simp only [fst_pair, snd_pair] at Jb
    by_cases b0 : b = L0
    · rw [if_pos b0] at e
      rw [e, pa_loop, pb_loop, sA_loop, lv_loop, if_neg p2, p3, sA_say', b0, tb_Kl, if_pos rfl, Kl, fp_L0]
      exact ⟨on_loop.mpr p1, p2, rfl, fun _ => ⟨rfl, by rw [lv_say]; exact one_ne, dead⟩⟩
    · rw [if_neg b0] at e
      obtain ⟨q1, q2, q3, q4⟩ := Jb T
      obtain ⟨k1, k2, k3⟩ := q4 b0
      have k3' := ((Jb 0).2.2.2 b0).2.2
      have w := ws_rdg (d + 1 + leng (ww P)) d b
      generalize rdg (d + 1 + leng (ww P)) d b = V at *
      have w' : Ws (pa V) := (ws_loop.mp (k1 ▸ w)).1
      have o : On d (pa V) := on_loop.mp (k1 ▸ q1)
      have no (q : 𝔐.N) : ¬ Oc q (sn d (pa V)) := fun h => ((oc_sn w').mp h).2 ((on_iff w').mp o q ((oc_sn w').mp h).1)
      have v : lv (seq (rdg d c P) (sn d (pa V))) ≠ 0 := (lv_seq (s := rdg d c P) (t := sn d (pa V))).mpr (.inl p2)
      rw [e, pa_loop, pb_loop, sA_loop, lv_loop, if_neg v, sA_seq, p3, k3', q3, tb_Kl, if_neg b0, Kl, fp_ne b0, sn_seq, sA_seq, dead, sn_free (ws_sn w') (no c), k3]
      exact ⟨on_loop.mpr (on_seq.mpr ⟨p1, (on_iff (ws_sn w')).mpr fun q h => absurd h (no q)⟩), v, rfl, fun _ => ⟨rfl, q2, rfl⟩⟩
/-- **The word of a label, read in an exponent, is the label.** -/
theorem rdg_lab (h : Lb t) (l : c < d) : sA 0 (rdg d c t) = t := by have := (rdg_all t d (pair c 0) h (by rwa [fst_pair])).2.2.1; rwa [fst_pair] at this

/-- The tree of X·ω^(ω^b), as it stands in a sum: `Ns b X`. -/
noncomputable def Ns (b X : 𝔐.N) : 𝔐.N := node 1 (fp X b) b (atom 0)
/-- **Over a list T, the word of ω^b after the letter 0 is read as `Ns b` of the first tree of T.** -/
theorem rdg_top (hb : Lb b) (X : 𝔐.N) : sA (cons X 0) (rdg 1 0 (Kl L0 b)) = Ns b X := by
  have l : (1 : 𝔐.N) < 1 + 1 + leng (ww L0) := (lt_succ_self 1).trans_le le_self_add
  have s : sA (cons X 0) (say (0 : 𝔐.N)) = X := by rw [sA_say, leng_cons, leng_nil, _root_.zero_add, if_pos Ktc.zero_lt_one', nth_zero]
  have v0 : lv (say (0 : 𝔐.N)) ≠ 0 := by rw [lv_say]; exact one_ne
  rw [rdg_Kl lb_L0 hb 0 1 Ktc.zero_lt_one' fun T => rdg_all _ _ _, rdg_L0, Ns]
  split_ifs with b0
  · rw [sA_loop, if_neg v0, s, sA_say', b0, fp_L0]; rfl
  · have J := (rdg_all b (1 + 1 + leng (ww L0)) (pair 1 (cons X 0)) hb (by rwa [fst_pair])).2.2.2 b0
    rw [fst_pair, snd_pair] at J
    rw [sA_loop, if_neg ((lv_seq (s := say 0) (t := _)).mpr (.inl v0)), sA_seq, s, J.2.2, rdg_lab hb l, fp_ne b0]

end LogicUnity.CrossRepo.WeakBase.NxE.Clo
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Clo.rdg_lab
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Clo.rdg_top
