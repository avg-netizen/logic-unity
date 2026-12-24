import LogicUnity.CrossRepo.RoadWeakBaseKtcTree

/-!
# WEAK BASE, the case of Kruskal's theorem, part 3: words that write a label into an exponent, in every model of RCA₀

A label e (a term over c, h, k) is written as a word `Bw e l i`: it stands from the place i on, and its head is the letter l < i. `Ln e` is its length.
 Bw c l i = [l, i];  Bw (h x y) l i = Bw x l i ++ Bw y l (i+|x|) ++ [i];  Bw (k x y) l i = Bw x l i ++ Bw y i (i+|x|).
* `rd_app'`: a word w ++ z is read by eliminating the letter i from the reading of z at the reading of w, if z has no other letter from i on.
* **`rd_Bw`**: the reading of `Bw e l i` is a power s^a with a live exponent, all base letters are l, and its tree as an exponent is `Tu e`, which does not depend on l and i.
* `Tu c` = b₁(a₁,a₁); `Tu (h x y)` = b₁(b₀(Tu x, Tu y), a₁); `Tu (k x y)` = b₁(b₀(Tu x, Jn y), Tu y), with `Jn y` a dead tree (nil and sums of nils).
* **`tree_word`**: over one kid with the tree X the word `Wd e` has the tree b₁(b₀(X, Jn e), Tu e). `scp_Wd`, `ls_Wd`: the word is legal over one kid.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ktc
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Skl

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Reading a word in two parts -/

section
variable {i p q s t x y w z d : 𝔐.N}
theorem proc_app (hy : Ws y) (hz : Ws z) (x : 𝔐.N) : proc i x (sap y z) = proc i (proc i x y) z := by
  refine hz.ind (R := fun z y _ _ => Ws y → proc i x (sap y z) = proc i (proc i x y) z) (by rdd [sig_ws.ap1, fn_proc.app3, fn_sap.app2])
    (fun y _ _ _ => by rw [sap_nil, proc_nil]) (fun p y _ _ _ => ?_) (fun s t vs vt a b y _ _ hy => ?_) (fun s r vs vr a _ y _ _ hy => ?_) y 0 0 hy
  · rw [sap_say, proc_seq]
  · rw [sap_seq vs vt, b _ 0 0 (ws_sap hy vs), a _ 0 0 hy, proc_seq]
  · rw [sap_loop vs vr]; split_ifs with l
    · rw [a _ 0 0 hy, proc_loop, if_pos l]
    · rw [proc_seq]
/-- **Two parts of a word**: the second part may name the head of the first one, but no other place in it. -/
theorem rd_app' (h : w ≠ 0) (z : 𝔐.N) (k : ∀ q, Oc q (rd (d + leng w) z) → q ≤ d) : rd d (app w z) = proc d (rd d w) (rd (d + leng w) z) := by
  rw [Skl.app_ne h, rd_cons, rd_ne h]
  have e : d + leng w = d + 1 + leng (tl w) := by rw [Skl.leng_ne h]; ac_rfl
  rw [e] at k ⊢
  by_cases h' : tl w = 0
  · rw [h', app_nil, rd_nil, proc_nil, leng_nil, _root_.add_zero]
  · rw [rd_app h' z fun q o => (lt_succ_le _ _).mpr (k q o), proc_app (ws_rd _ _) (ws_rd _ _)]
end

/-! ### The words -/

open Classical in
theorem Ln_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ e, F e = if e = node 0 (t1 e) (t2 e) (t3 e) then F (t1 e) + F (t2 e) + 1 else if e = node 1 (t1 e) (t2 e) (t3 e) then F (t1 e) + F (t2 e) else 1 + 1 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun e s => if e = node 0 (t1 e) (t2 e) (t3 e) then ent s (t1 e) + ent s (t2 e) + 1 else if e = node 1 (t1 e) (t2 e) (t3 e) then ent s (t1 e) + ent s (t2 e) else 1 + 1) (by tdd)
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  split_ifs with b c
  · have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0)]
  · have h0 : t ≠ 0 := by rw [c]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0)]
  · rfl
/-- The length of the word of a label. -/
noncomputable def Ln (e : 𝔐.N) : 𝔐.N := Ln_ex.choose e
theorem fn_Ln : Fn fun v : Fin 1 → 𝔐.N => Ln (v 0) := Ln_ex.choose_spec.1

open Classical in
theorem Bw_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) ∧ ∀ e l i, F e l i =
    if e = node 0 (t1 e) (t2 e) (t3 e) then app (F (t1 e) l i) (app (F (t2 e) l (i + Ln (t1 e))) (cons i 0)) else
    if e = node 1 (t1 e) (t2 e) (t3 e) then app (F (t1 e) l i) (F (t2 e) i (i + Ln (t1 e))) else cons l (cons i 0) := by
  have hμ : Fn fun v : Fin 1 → 𝔐.N => snd (v 0) := by rdd
  -- arguments: ((l, i), e); the calls have l', i' ≤ l + i + |x|
  let b (p : 𝔐.N) : 𝔐.N := pair (pair (fst (fst p) + snd (fst p) + Ln (t1 (snd p)) + 1) (fst (fst p) + snd (fst p) + Ln (t1 (snd p)) + 1)) (snd p)
  let H (p s : 𝔐.N) : 𝔐.N :=
    if snd p = node 0 (t1 (snd p)) (t2 (snd p)) (t3 (snd p)) then app (ent s (pair (pair (fst (fst p)) (snd (fst p))) (t1 (snd p)))) (app (ent s (pair (pair (fst (fst p)) (snd (fst p) + Ln (t1 (snd p)))) (t2 (snd p)))) (cons (snd (fst p)) 0)) else
    if snd p = node 1 (t1 (snd p)) (t2 (snd p)) (t3 (snd p)) then app (ent s (pair (pair (fst (fst p)) (snd (fst p))) (t1 (snd p)))) (ent s (pair (pair (snd (fst p)) (snd (fst p) + Ln (t1 (snd p)))) (t2 (snd p)))) else
    cons (fst (fst p)) (cons (snd (fst p)) 0)
  obtain ⟨F, hF, eq⟩ := rec_size (𝔐 := 𝔐) (μ := snd) (b := b) (h := H) hμ (by simp only [b]; tdd [fn_Ln.app1]) (by simp only [H]; tdd [fn_Ln.app1, fn_app.app2])
  refine ⟨fun e l i => F (pair (pair l i) e), by rdd [hF.app1], fun e l i => ?_⟩
  beta_reduce
  have val (l' i' e' : 𝔐.N) (h1 : l' ≤ l + i + Ln (t1 e)) (h2 : i' ≤ l + i + Ln (t1 e)) (h3 : e' < e) : ent (low snd b F (pair (pair l i) e)) (pair (pair l' i') e') = F (pair (pair l' i') e') := by
    refine ent_low hμ hF ?_ ?_
    · simp only [b, fst_pair, snd_pair]
      exact pair_lt (add_lt_add (pair_lt (add_lt_add ((lt_succ_le _ _).mpr h1) ((lt_succ_le _ _).mpr h2))) h3)
    · rw [snd_pair, snd_pair]; exact h3
  rw [eq]
  simp only [H, fst_pair, snd_pair]
  split_ifs with b c
  · have h0 : e ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    rw [val _ _ _ (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (t1_lt h0), val _ _ _ (le_self_add.trans le_self_add) (by rw [add_assoc]; exact le_add_self) (t2_lt h0)]
  · have h0 : e ≠ 0 := by rw [c]; exact node_ne _ _ _ _
    rw [val _ _ _ (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (t1_lt h0), val _ _ _ (le_add_self.trans le_self_add) (by rw [add_assoc]; exact le_add_self) (t2_lt h0)]
  · rfl
/-- **The word of the label e**, from the place i on, with the head l. -/
noncomputable def Bw (e l i : 𝔐.N) : 𝔐.N := Bw_ex.choose e l i
theorem fn_Bw : Fn fun v : Fin 3 → 𝔐.N => Bw (v 0) (v 1) (v 2) := Bw_ex.choose_spec.1

/-! ### The trees of the exponents -/

open Classical in
theorem Jn_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ e, F e = if e = node 0 (t1 e) (t2 e) (t3 e) then node 0 (atom 0) (atom 0) (atom 0) else if e = node 1 (t1 e) (t2 e) (t3 e) then node 0 (atom 0) (F (t2 e)) (atom 0) else atom 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun e s => if e = node 0 (t1 e) (t2 e) (t3 e) then node 0 (atom 0) (atom 0) (atom 0) else if e = node 1 (t1 e) (t2 e) (t3 e) then node 0 (atom 0) (ent s (t2 e)) (atom 0) else atom 0) (by tdd)
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  split_ifs with b c
  · rfl
  · have h0 : t ≠ 0 := by rw [c]; exact node_ne _ _ _ _
    rw [val _ (t2_lt h0)]
  · rfl
/-- What is left of the base when its letters are taken away. -/
noncomputable def Jn (e : 𝔐.N) : 𝔐.N := Jn_ex.choose e
theorem fn_Jn : Fn fun v : Fin 1 → 𝔐.N => Jn (v 0) := Jn_ex.choose_spec.1
open Classical in
theorem Tu_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ e, F e = if e = node 0 (t1 e) (t2 e) (t3 e) then node 1 (node 0 (F (t1 e)) (F (t2 e)) (atom 0)) (atom 1) (atom 0) else
    if e = node 1 (t1 e) (t2 e) (t3 e) then node 1 (node 0 (F (t1 e)) (Jn (t2 e)) (atom 0)) (F (t2 e)) (atom 0) else node 1 (atom 1) (atom 1) (atom 0) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun e s => if e = node 0 (t1 e) (t2 e) (t3 e) then node 1 (node 0 (ent s (t1 e)) (ent s (t2 e)) (atom 0)) (atom 1) (atom 0) else
    if e = node 1 (t1 e) (t2 e) (t3 e) then node 1 (node 0 (ent s (t1 e)) (Jn (t2 e)) (atom 0)) (ent s (t2 e)) (atom 0) else node 1 (atom 1) (atom 1) (atom 0)) (by tdd [fn_Jn.app1])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  split_ifs with b c
  · have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0)]
  · have h0 : t ≠ 0 := by rw [c]; exact node_ne _ _ _ _
    rw [val _ (t1_lt h0), val _ (t2_lt h0)]
  · rfl
/-- **The exponent that stands for the label e.** -/
noncomputable def Tu (e : 𝔐.N) : 𝔐.N := Tu_ex.choose e
theorem fn_Tu : Fn fun v : Fin 1 → 𝔐.N => Tu (v 0) := Tu_ex.choose_spec.1

section
variable (x y z l i : 𝔐.N)
theorem cc_node {j a b c : 𝔐.N} : ¬ (cc : 𝔐.N) = node j a b c := atom_ne_node _ _ _ _ _
theorem n10 {a b c a' b' c' : 𝔐.N} : ¬ node (1 : 𝔐.N) a b c = node 0 a' b' c' := fun h => one_ne (node_inj.mp h).1
theorem Ln_cc : Ln (cc : 𝔐.N) = 1 + 1 := by rw [Ln, Ln_ex.choose_spec.2, if_neg cc_node, if_neg cc_node]
theorem Ln_hh : Ln (hh x y) = Ln x + Ln y + 1 := by rw [hh, Ln, Ln_ex.choose_spec.2, t1_node, t2_node, t3_node, if_pos rfl]; rfl
theorem Ln_kk : Ln (kk x y) = Ln x + Ln y := by rw [kk, Ln, Ln_ex.choose_spec.2, t1_node, t2_node, t3_node, if_neg n10, if_pos rfl]; rfl
theorem Bw_cc : Bw cc l i = cons l (cons i 0) := by rw [Bw, Bw_ex.choose_spec.2, if_neg cc_node, if_neg cc_node]
theorem Bw_hh : Bw (hh x y) l i = app (Bw x l i) (app (Bw y l (i + Ln x)) (cons i 0)) := by rw [hh, Bw, Bw_ex.choose_spec.2, t1_node, t2_node, t3_node, if_pos rfl]; rfl
theorem Bw_kk : Bw (kk x y) l i = app (Bw x l i) (Bw y i (i + Ln x)) := by rw [kk, Bw, Bw_ex.choose_spec.2, t1_node, t2_node, t3_node, if_neg n10, if_pos rfl]; rfl
theorem Jn_cc : Jn (cc : 𝔐.N) = atom 0 := by rw [Jn, Jn_ex.choose_spec.2, if_neg cc_node, if_neg cc_node]
theorem Jn_hh : Jn (hh x y) = node 0 (atom 0) (atom 0) (atom 0) := by rw [hh, Jn, Jn_ex.choose_spec.2, t1_node, t2_node, t3_node, if_pos rfl]
theorem Jn_kk : Jn (kk x y) = node 0 (atom 0) (Jn y) (atom 0) := by rw [kk, Jn, Jn_ex.choose_spec.2, t1_node, t2_node, t3_node, if_neg n10, if_pos rfl]; rfl
theorem Tu_cc : Tu (cc : 𝔐.N) = node 1 (atom 1) (atom 1) (atom 0) := by rw [Tu, Tu_ex.choose_spec.2, if_neg cc_node, if_neg cc_node]
theorem Tu_hh : Tu (hh x y) = node 1 (node 0 (Tu x) (Tu y) (atom 0)) (atom 1) (atom 0) := by rw [hh, Tu, Tu_ex.choose_spec.2, t1_node, t2_node, t3_node, if_pos rfl]; rfl
theorem Tu_kk : Tu (kk x y) = node 1 (node 0 (Tu x) (Jn y) (atom 0)) (Tu y) (atom 0) := by rw [kk, Tu, Tu_ex.choose_spec.2, t1_node, t2_node, t3_node, if_neg n10, if_pos rfl]; rfl
end

/-! ### Reading the words -/

section
variable {e l i s t : 𝔐.N}
/-- The tree of a script without base letters does not depend on the list. -/
theorem sA_dead (w : Ws s) (h : lv s = 0) (T : 𝔐.N) : sA T s = sA 0 s := by
  refine w.ind1 (R := fun s => lv s = 0 → sA T s = sA 0 s) (by rdd [fn_lv.app1, fn_sA.app2]) (fun _ => by rw [sA_nil, sA_nil]) (fun p h => ?_) (fun s t _ _ a b h => ?_) (fun s t _ _ _ _ h => ?_) h
  · rw [lv_say] at h; exact absurd h one_ne
  · have k := (lv_seq s t).not.mp (not_not.mpr h)
    push Not at k
    rw [sA_seq, sA_seq, a k.1, b k.2]
  · rw [lv_loop] at h; rw [sA_loop, sA_loop, if_pos h, if_pos h]

/-- The word of a label is not empty, and has the length `Ln`. -/
theorem leng_Bw (h : Lab e) (l i : 𝔐.N) : leng (Bw e l i) = Ln e ∧ Ln e ≠ 0 := by
  refine strong3 (R := fun e l i => Lab e → leng (Bw e l i) = Ln e ∧ Ln e ≠ 0) (by simp only [ne_eq]; rdd [sig_lab.ap1, fn_leng.app1, fn_Bw.app3, fn_Ln.app1]) (fun e ih l i h => ?_) e l i h
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · rw [Bw_cc, Ln_cc, leng_cons, leng_cons, leng_nil, _root_.zero_add]; exact ⟨rfl, two_ne.1⟩
  · rw [Bw_hh, Ln_hh, leng_app, leng_app, leng_cons, leng_nil, _root_.zero_add, (ih _ (lt_node _ _ _ _).1 _ _ a).1, (ih _ (lt_node _ _ _ _).2.1 _ _ b).1, add_assoc]
    exact ⟨rfl, by rw [← add_assoc]; exact succ_ne_zero _⟩
  · have k := ih _ (lt_node _ _ _ _).1 l i a
    rw [Bw_kk, Ln_kk, leng_app, k.1, (ih _ (lt_node _ _ _ _).2.1 _ _ b).1]
    exact ⟨rfl, fun h => k.2 (le_antisymm (le_self_add.trans h.le) _root_.zero_le)⟩
theorem Bw_ne (h : Lab e) (l i : 𝔐.N) : Bw e l i ≠ 0 := fun k => (leng_Bw h l i).2 (by rw [← (leng_Bw h l i).1, k, leng_nil])

/-- What is said of the reading S of the word of the label e with the head l. -/
def Rf (e l S : 𝔐.N) : Prop := S = loop (pa S) (pb S) ∧ On l (pa S) ∧ lv (pa S) ≠ 0 ∧ lv (pb S) ≠ 0 ∧ sA 0 S = Tu e ∧ sA 0 (sn l (pa S)) = Jn e
theorem sig_rf : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Rf (v 0) (v 1) (v 2) := by unfold Rf; simp only [ne_eq]; sdd [sig_on.ap2, fn_lv.app1, fn_sA.app2, fn_Tu.app1, fn_sn.app2, fn_Jn.app1]
theorem rf_iff {S : 𝔐.N} (w : Ws S) (h : Rf e l S) : ∃ s a, S = loop s a ∧ Ws s ∧ Ws a ∧ On l s ∧ lv s ≠ 0 ∧ lv a ≠ 0 ∧ sA 0 S = Tu e ∧ sA 0 (sn l s) = Jn e := by
  obtain ⟨h1, h2⟩ := h
  have := h1 ▸ w
  exact ⟨_, _, h1, (ws_loop.mp this).1, (ws_loop.mp this).2, h2⟩
theorem rf_mk {s a : 𝔐.N} (h : On l s ∧ lv s ≠ 0 ∧ lv a ≠ 0 ∧ sA 0 (loop s a) = Tu e ∧ sA 0 (sn l s) = Jn e) : Rf e l (loop s a) := by
  unfold Rf; rw [pa_loop, pb_loop]; exact ⟨rfl, h⟩

/-- **The reading of the word of a label**: a power with the base letter l, whose tree as an exponent is `Tu e`. -/
theorem rd_Bw (h : Lab e) (hl : l < i) : Rf e l (rd i (Bw e l i)) := by
  refine strong3 (R := fun e l i => Lab e → l < i → Rf e l (rd i (Bw e l i))) (by rdd [sig_lab.ap1, sig_rf.ap3, fn_rd.app2, fn_Bw.app3]) (fun e ih l i h hl => ?_) e l i h hl
  have one : lv (say (0 : 𝔐.N)) ≠ 0 := by rw [lv_say]; exact one_ne
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · -- [l, i]
    rw [Bw_cc, rd_cons, rd_cons, rd_nil, proc_nil, proc_say, if_pos rfl]
    refine rf_mk ⟨on_say.mpr rfl, by rw [lv_say]; exact one_ne, one, ?_, ?_⟩
    · rw [sA_loop, lv_say, if_neg one_ne, sA_say', sA_say', Tu_cc]
    · rw [sn_say, if_pos rfl, sA_nil, Jn_cc]
  · -- a sum
    have n1 := leng_Bw a l i
    have n2 := leng_Bw b l (i + Ln x)
    have hj : i < i + Ln x := lt_add_of_pos_right _ (lt_of_le_of_ne _root_.zero_le n1.2.symm)
    obtain ⟨s, r, e1, ws, wr, o1, v1, v2, t1, j1⟩ := rf_iff (ws_rd _ _) (ih _ (lt_node _ _ _ _).1 l i a hl)
    obtain ⟨s', r', e2, ws', wr', o1', v1', v2', t1', j1'⟩ := rf_iff (ws_rd _ _) (ih _ (lt_node _ _ _ _).2.1 l (i + Ln x) b (hl.trans hj))
    -- the second summand and the last letter
    have R2 : rd (i + Ln x) (app (Bw y l (i + Ln x)) (cons i 0)) = seq (loop s' r') (say i) := by
      rw [rd_app' (Bw_ne b _ _) _ fun q o => ?_, rd_cons, rd_nil, proc_nil, proc_say, if_neg hj.ne, e2]
      rw [rd_cons, rd_nil, proc_nil, oc_say] at o; rw [← o]; exact hj.le
    have o2 (q : 𝔐.N) (o : Oc q s') : q = l := (on_iff ws').mp o1' q o
    have R : rd i (Bw (hh x y) l i) = loop (seq (loop s r) (loop s' r')) (say 0) := by
      rw [Bw_hh, rd_app' (Bw_ne a _ _) _ fun q o => ?_, n1.1, R2, proc_seq, proc_say, if_pos rfl, e1, proc_loop, if_neg v2']
      · have f : ¬ Oc i s' := fun o => hl.ne (o2 _ o).symm
        rw [if_pos (not_not.mp f), sn_free ws' f]
      · rw [n1.1, R2, oc_seq, oc_loop, oc_say] at o
        rcases o with o | o
        · rw [o2 _ o]; exact hl.le
        · exact o.ge
    rw [R]
    refine rf_mk ⟨on_seq.mpr ⟨on_loop.mpr o1, on_loop.mpr o1'⟩, (lv_seq _ _).mpr (.inl (by rwa [lv_loop])), one, ?_, ?_⟩
    · rw [sA_loop, if_neg ((lv_seq _ _).mpr (.inl (by rwa [lv_loop]))), sA_seq, ← e1, ← e2, t1, t1', sA_say', Tu_hh]
    · rw [sn_seq, sn_loop, sn_loop, sA_seq, sA_loop, sA_loop, if_pos (show lv (sn l s) = 0 from o1), if_pos (show lv (sn l s') = 0 from o1'), Jn_hh]
  · -- a power
    have n1 := leng_Bw a l i
    have hj : i < i + Ln x := lt_add_of_pos_right _ (lt_of_le_of_ne _root_.zero_le n1.2.symm)
    obtain ⟨s, r, e1, ws, wr, o1, v1, v2, t1, j1⟩ := rf_iff (ws_rd _ _) (ih _ (lt_node _ _ _ _).1 l i a hl)
    obtain ⟨s', r', e2, ws', wr', o1', v1', v2', t1', j1'⟩ := rf_iff (ws_rd _ _) (ih _ (lt_node _ _ _ _).2.1 i (i + Ln x) b hj)
    have o2 (q : 𝔐.N) (o : Oc q s') : q = i := (on_iff ws').mp o1' q o
    have dead : lv (sn i s') = 0 := o1'
    have R : rd i (Bw (kk x y) l i) = loop (seq (loop s r) (sn i s')) (loop s' r') := by
      rw [Bw_kk, rd_app' (Bw_ne a _ _) _ fun q o => ?_, n1.1, e2, e1, proc_loop, if_neg v2', sl_on ws' o1', if_neg v1']
      rw [n1.1, e2, oc_loop] at o; exact (o2 _ o).le
    rw [R]
    refine rf_mk ⟨on_seq.mpr ⟨on_loop.mpr o1, ?_⟩, (lv_seq _ _).mpr (.inl (by rwa [lv_loop])), by rwa [lv_loop], ?_, ?_⟩
    · exact (on_iff (ws_sn ws')).mpr fun q o => absurd (((oc_sn ws').mp o)) fun h => h.2 (o2 _ h.1)
    · rw [sA_loop, if_neg ((lv_seq _ _).mpr (.inl (by rwa [lv_loop]))), sA_seq, ← e1, t1, j1', ← e2, t1', Tu_kk]
    · have f : ¬ Oc l (sn i s') := fun o => by have := (oc_sn ws').mp o; exact this.2 (o2 _ this.1)
      rw [sn_seq, sn_loop, sn_free (ws_sn ws') f, sA_seq, sA_loop, if_pos (show lv (sn l s) = 0 from o1), j1', Jn_kk]

/-! ### One kid -/

/-- The word that raises one kid to the power e. -/
noncomputable def Wd (e : 𝔐.N) : 𝔐.N := cons 0 (Bw e 1 (1 + 1))
theorem fn_Wd : Fn fun v : Fin 1 → 𝔐.N => Wd (v 0) := by unfold Wd; tdd [fn_Bw.app3]
/-- **The tree of the word `Wd e` over one kid with the tree X.** -/
theorem tree_word (h : Lab e) (X : 𝔐.N) : sA (cons X 0) (rd 1 (Wd e)) = node 1 (node 0 X (Jn e) (atom 0)) (Tu e) (atom 0) := by
  obtain ⟨s, a, e1, ws, wa, o, v1, v2, t, j⟩ := rf_iff (ws_rd _ _) (rd_Bw h (lt_succ_self (1 : 𝔐.N)))
  have p : (0 : 𝔐.N) < leng (cons X 0) := by rw [leng_cons]; exact lt_of_le_of_ne _root_.zero_le (succ_ne_zero _).symm
  rw [Wd, rd_cons, e1, proc_loop, if_neg v2, sl_on ws o, if_neg v1, sA_loop, if_neg ((lv_seq _ _).mpr (.inl (by rw [lv_say]; exact one_ne))), sA_seq, sA_say, if_pos p, nth_zero, ← e1, t, sA_dead (ws_sn ws) o, j]

/-- The word of a label is a list. -/
theorem ls_Bw (h : Lab e) (l i : 𝔐.N) : Ls (Bw e l i) := by
  refine strong3 (R := fun e l i => Lab e → Ls (Bw e l i)) (by rdd [sig_lab.ap1, sig_ls.ap1, fn_Bw.app3]) (fun e ih l i h => ?_) e l i h
  rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
  · rw [Bw_cc]; simp
  · rw [Bw_hh]; exact Urd.ls_app (ih _ (lt_node _ _ _ _).1 _ _ a) (Urd.ls_app (ih _ (lt_node _ _ _ _).2.1 _ _ b) (by simp))
  · rw [Bw_kk]; exact Urd.ls_app (ih _ (lt_node _ _ _ _).1 _ _ a) (ih _ (lt_node _ _ _ _).2.1 _ _ b)
theorem scp_app {d w z : 𝔐.N} (h : Scp d w) (k : Scp (d + leng w) z) : Scp d (app w z) := fun r hr => by
  rcases lt_or_ge r (leng w) with c | c
  · rw [nth_app1 c]; exact h r c
  · obtain ⟨m, rfl⟩ := exists_add_of_le c
    rw [leng_app] at hr
    rw [nth_app2, ← add_assoc]; exact k m (lt_of_add_lt_add_left hr)
theorem scp_cons {d a w : 𝔐.N} (h : a < d) (k : Scp (d + 1) w) : Scp d (cons a w) := fun r hr => by
  rcases zero_or_succ r with rfl | ⟨m, rfl⟩
  · rw [nth_zero, _root_.add_zero]; exact h
  · rw [leng_cons] at hr; rw [nth_succ, add_comm m 1, ← add_assoc]; exact k m (lt_of_add_lt_add_right hr)
theorem scp_nil (d : 𝔐.N) : Scp d 0 := fun _ h => (not_lt_nil h).elim
/-- Each letter names an earlier place, or the head. -/
theorem scp_Bw (h : Lab e) (hl : l < i) : Scp i (Bw e l i) := by
  have key : ∀ e l i : 𝔐.N, Lab e → l < i → ∀ r, r < leng (Bw e l i) → nth (Bw e l i) r < i + r := by
    refine strong3 (by rdd [sig_lab.ap1, fn_leng.app1, fn_nth.app2, fn_Bw.app3]) fun e ih l i h hl => ?_
    change Scp i (Bw e l i)
    rcases lab_cases h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
    · rw [Bw_cc]; exact scp_cons hl (scp_cons (lt_succ_self _) (scp_nil _))
    · have n1 := leng_Bw a l i
      have hj : i < i + Ln x := lt_add_of_pos_right _ (lt_of_le_of_ne _root_.zero_le n1.2.symm)
      rw [Bw_hh]
      refine scp_app (ih _ (lt_node _ _ _ _).1 _ _ a hl) ?_
      rw [n1.1]
      exact scp_app (ih _ (lt_node _ _ _ _).2.1 _ _ b (hl.trans hj)) (scp_cons (hj.trans_le le_self_add) (scp_nil _))
    · have n1 := leng_Bw a l i
      have hj : i < i + Ln x := lt_add_of_pos_right _ (lt_of_le_of_ne _root_.zero_le n1.2.symm)
      rw [Bw_kk]
      refine scp_app (ih _ (lt_node _ _ _ _).1 _ _ a hl) ?_
      rw [n1.1]; exact ih _ (lt_node _ _ _ _).2.1 _ _ b hj
  exact key e l i h hl
theorem ls_Wd (h : Lab e) : Ls (Wd e) := by rw [Wd, ls_cons]; exact ls_Bw h _ _
/-- **The word is scoped over one kid.** -/
theorem scp_Wd (h : Lab e) : Scp 1 (Wd e) := scp_cons (lt_of_le_of_ne _root_.zero_le one_ne.symm) (scp_Bw h (lt_succ_self _))
end

end LogicUnity.CrossRepo.WeakBase.Ktc
