import LogicUnity.CrossRepo.RoadWeakBaseGamUpLabVal
import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxDef

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: the sets of labels, last part: the class `LS`

After `nt-order/PROOF.md`, section 3. In every model of RCA₀.
* `kap`: a label as an element of the part Lab (`pL`); `kap_ip`, `kap_le`: embeddings are reflected.
* `Mp 𝔐`: what is used of the map from X, without the elements above t, to X/t: its values are in X/t, and it reflects the order.
* A set of labels Lab/b/b'/… is given by the list L of the removed elements, the last one first, each with the set before it. `Ty L`: the set, as a list of parts. `cd a L`: the label a as an element of it. `mm a L`: no removed element is below a.
* **`lsOf`**: with such a map each model of RCA₀ has sets of labels with values up to Γ (`Gup.Box.LS`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Rk
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y a b c d e L X : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Cup (sc sc_inj H fn_H H_cmp)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Labels as elements -/

open Classical in
theorem kap_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, t ≠ 0 → F t = if t = cc then 0 else if lb t = 0 then nd 3 (F (t1 t)) (F (t2 t)) else nd 4 (F (t1 t)) (F (t2 t)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = cc then 0 else if lb t = 0 then nd 3 (ent s (t1 t)) (ent s (t2 t)) else nd 4 (ent s (t1 t)) (ent s (t2 t))) (by
    generalize (cc : 𝔐.N) = c; tdd [(fn_nd 3).app2, (fn_nd 4).app2])
  refine ⟨F, hF, fun t t0 => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h, val _ (t1_lt t0), val _ (t2_lt t0)]
/-- **A label as an element of the part Lab.** -/
noncomputable def kap (t : 𝔐.N) : 𝔐.N := kap_ex.choose t
theorem fn_kap : Fn fun v : Fin 1 → 𝔐.N => kap (v 0) := kap_ex.choose_spec.1
theorem kap_cc : kap (cc : 𝔐.N) = 0 := by rw [kap, kap_ex.choose_spec.2 cc (cons_ne _ _), if_pos rfl]
theorem kap_hh (x y : 𝔐.N) : kap (hh x y) = nd 3 (kap x) (kap y) := by
  have n : hh x y ≠ (cc : 𝔐.N) := node_ne_atom _ _ _ _ _
  rw [kap, kap_ex.choose_spec.2 (hh x y) (cons_ne _ _), if_neg n, if_pos (by rw [hh, lb_node]), hh, t1_node, t2_node]; rfl
theorem kap_kk (x y : 𝔐.N) : kap (kk x y) = nd 4 (kap x) (kap y) := by
  have n : kk x y ≠ (cc : 𝔐.N) := node_ne_atom _ _ _ _ _
  rw [kap, kap_ex.choose_spec.2 (kk x y) (cons_ne _ _), if_neg n, if_neg (by rw [kk, lb_node]; exact one_ne), kk, t1_node, t2_node]; rfl
theorem kap_ip (h : Lab a) : Ip (kap a) pL := by
  refine strong1 (R := fun a => Lab a → Ip (kap a) pL) (.imp (sig_lab.ap1 (.var 0)) (sig_ip.ap2 fn_kap (.const _))) (fun a ih h => ?_) a h
  rcases lab_cases h with rfl | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, rfl, hx, hy⟩
  · rw [kap_cc]; exact ip_L.mpr (.inl rfl)
  · rw [kap_hh]; exact ip_L.mpr (.inr (.inl ⟨_, _, rfl, ih _ (lt_node _ _ _ _).1 hx, ih _ (lt_node _ _ _ _).2.1 hy⟩))
  · rw [kap_kk]; exact ip_L.mpr (.inr (.inr ⟨_, _, rfl, ih _ (lt_node _ _ _ _).1 hx, ih _ (lt_node _ _ _ _).2.1 hy⟩))
theorem kap_le (ha : Lab a) (hb : Lab b) (h : Le (kap b) (kap a)) : Emb b a := by
  have ec : Emb cc (cc : 𝔐.N) := emb_atom.mpr rfl
  refine strong2 (R := fun a b => Lab a → Lab b → Le (kap b) (kap a) → Emb b a) (.imp (sig_lab.ap1 (.var 0)) (.imp (sig_lab.ap1 (.var 1)) (.imp (sig_le.ap2 (fn_kap.app1 (.var 1)) (fn_kap.app1 (.var 0))) (sig_emb.ap2 (.var 1) (.var 0))))) (fun a ih b ha hb h => ?_) a b ha hb h
  rcases lab_cases hb with rfl | hb'
  · exact c_emb sig_low sig_all ha
  have nb : ∃ i u w, (i = 3 ∧ b = hh u w ∨ i = 4 ∧ b = kk u w) ∧ kap b = nd i (kap u) (kap w) ∧ Lab u ∧ Lab w := by
    rcases hb' with ⟨u, w, rfl, k⟩ | ⟨u, w, rfl, k⟩
    · exact ⟨3, u, w, .inl ⟨rfl, rfl⟩, kap_hh _ _, k⟩
    · exact ⟨4, u, w, .inr ⟨rfl, rfl⟩, kap_kk _ _, k⟩
  obtain ⟨i, u, w, e, kb, hu, hw⟩ := nb
  rcases lab_cases ha with rfl | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, rfl, hx, hy⟩
  · rw [kap_cc, le_nil, kb] at h; exact absurd h (nd_ne _ _ _)
  · have l := lt_node 0 x y cc
    have i1 := ih x l.1 b hx hb; have i2 := ih y l.2.1 b hy hb
    rw [kap_hh, kb, le_n3, ← kb] at h
    rcases h with h | h | ⟨rfl, h1, h2⟩
    · exact emb_in (.inl (i1 h))
    · exact emb_in (.inr (.inl (i2 h)))
    · rcases e with ⟨-, rfl⟩ | ⟨e, -⟩
      · exact emb_nn.mpr (.inr ⟨rfl, ih x l.1 u hx hu h1, ih y l.2.1 w hy hw h2, ec⟩)
      · omega
  · have l := lt_node 1 x y cc
    have i1 := ih x l.1 b hx hb; have i2 := ih y l.2.1 b hy hb
    rw [kap_kk, kb, le_n4, ← kb] at h
    rcases h with h | h | ⟨rfl, h1, h2⟩
    · exact emb_in (.inl (i1 h))
    · exact emb_in (.inr (.inl (i2 h)))
    · rcases e with ⟨e, -⟩ | ⟨-, rfl⟩
      · omega
      · exact emb_nn.mpr (.inr ⟨rfl, ih x l.1 u hx hu h1, ih y l.2.1 w hy hw h2, ec⟩)

/-! ### The names L -/

/-- **A map from X without the elements above t to X/t, that reflects the order.** -/
structure Mp (𝔐 : Model.{0}) [RCA0 𝔐] where
  Ft : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N
  fn_Ft : Fn fun v : Fin 3 → 𝔐.N => Ft (v 0) (v 1) (v 2)
  map_in : ∀ t X x : 𝔐.N, Il t X → Il x X → ¬ Le t x → Il (Ft t X x) (Qt t X)
  map_le : ∀ t X x y : 𝔐.N, Il t X → Il x X → Il y X → ¬ Le t x → ¬ Le t y → Le (Ft t X x) (Ft t X y) → Le x y

open Classical in
/-- **The set that belongs to L**, as a list of parts. -/
noncomputable def Ty (L : 𝔐.N) : 𝔐.N := if L = 0 then cons pL 0 else Qt (fst (hd L)) (snd (hd L))
theorem fn_Ty : Fn fun v : Fin 1 → 𝔐.N => Ty (v 0) := by classical unfold Ty; generalize (cons pL 0 : 𝔐.N) = c; tdd [fn_Qt.app2]
theorem Ty_nil : Ty (0 : 𝔐.N) = cons pL 0 := by classical exact if_pos rfl
theorem Ty_cons (e X L : 𝔐.N) : Ty (cons (pair e X) L) = Qt e X := by classical rw [Ty, if_neg (cons_ne _ _), hd_cons, fst_pair, snd_pair]
theorem ok_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ L, P L ↔ L = 0 ∨ P (tl L) ∧ L = cons (pair (fst (hd L)) (Ty (tl L))) (tl L) ∧ Il (fst (hd L)) (Ty (tl L)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun L s => if L = 0 ∨ ent s (tl L) = 1 ∧ L = cons (pair (fst (hd L)) (Ty (tl L))) (tl L) ∧ Il (fst (hd L)) (Ty (tl L)) then 1 else 0) (by tdd [fn_Ty.app1, sig_il.ap2])
  refine ⟨fun L => F L = 1, by rdd [hF.app1], fun L => ?_⟩
  obtain ⟨s, h, val⟩ := e L
  beta_reduce
  by_cases L0 : L = 0
  · rw [h, if_pos (.inl L0)]; exact iff_of_true rfl (.inl L0)
  rw [h, ← val _ (tl_lt L0)]
  split_ifs with k
  · exact iff_of_true rfl k
  · exact iff_of_false one_ne.symm k
/-- **The names that are used**: each removed element lies in the set before it. -/
def Okl (L : 𝔐.N) : Prop := ok_ex.choose L
theorem sig_okl : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Okl (v 0) := ok_ex.choose_spec.1
theorem okl_nil : Okl (0 : 𝔐.N) := (ok_ex.choose_spec.2 0).mpr (.inl rfl)
theorem okl_ne (h : L ≠ 0) (o : Okl L) : ∃ e, L = cons (pair e (Ty (tl L))) (tl L) ∧ Okl (tl L) ∧ Il e (Ty (tl L)) := by
  obtain ⟨o1, o2, o3⟩ := ((ok_ex.choose_spec.2 L).mp o).resolve_left h
  exact ⟨_, o2, o1, o3⟩
theorem okl_cons : Okl L → Il e (Ty L) → Okl (cons (pair e (Ty L)) L) := fun o h =>
  (ok_ex.choose_spec.2 _).mpr (.inr (by rw [hd_cons, tl_cons, fst_pair]; exact ⟨o, rfl, h⟩))

section
variable (M : Mp 𝔐)
include M
open Classical in
theorem cd_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ a L, F a L = if L = 0 then nd 0 (kap a) 0 else M.Ft (fst (hd L)) (snd (hd L)) (F a (tl L)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun a L s => if L = 0 then nd 0 (kap a) 0 else M.Ft (fst (hd L)) (snd (hd L)) (ent s (pair a (tl L)))) (by tdd [(fn_nd 0).app2, fn_kap.app1, M.fn_Ft.app3])
  refine ⟨F, hF, fun a L => ?_⟩
  obtain ⟨s, h, val⟩ := e a L
  rw [h]; split_ifs with L0
  · rfl
  · rw [val _ _ (add_lt_add_right (tl_lt L0) a)]
/-- **The label a as an element of the set of L.** -/
noncomputable def cd (a L : 𝔐.N) : 𝔐.N := (cd_ex M).choose a L
theorem fn_cd : Fn fun v : Fin 2 → 𝔐.N => cd M (v 0) (v 1) := (cd_ex M).choose_spec.1
theorem cd_nil (a : 𝔐.N) : cd M a 0 = nd 0 (kap a) 0 := by classical rw [cd, (cd_ex M).choose_spec.2, if_pos rfl]
theorem cd_cons (a e X L : 𝔐.N) : cd M a (cons (pair e X) L) = M.Ft e X (cd M a L) := by
  classical rw [cd, (cd_ex M).choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons, fst_pair, snd_pair]; rfl
theorem mm_ex : ∃ P : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => P (v 0) (v 1)) ∧ ∀ a L, P a L ↔ L = 0 ∨ P a (tl L) ∧ ¬ Le (fst (hd L)) (cd M a (tl L)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun a L s => if L = 0 ∨ ent s (pair a (tl L)) = 1 ∧ ¬ Le (fst (hd L)) (cd M a (tl L)) then 1 else 0) (by tdd [(fn_cd M).app2, sig_le.ap2])
  refine ⟨fun a L => F a L = 1, by rdd [hF.app2], fun a L => ?_⟩
  obtain ⟨s, h, val⟩ := e a L
  beta_reduce
  by_cases L0 : L = 0
  · rw [h, if_pos (.inl L0)]; exact iff_of_true rfl (.inl L0)
  rw [h, ← val _ _ (add_lt_add_right (tl_lt L0) a)]
  split_ifs with k
  · exact iff_of_true rfl k
  · exact iff_of_false one_ne.symm k
/-- **The label a is in the set of L**: no removed element is below it. -/
def mm (a L : 𝔐.N) : Prop := (mm_ex M).choose a L
theorem sig_mm : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => mm M (v 0) (v 1) := (mm_ex M).choose_spec.1
theorem mm_nil (a : 𝔐.N) : mm M a 0 := ((mm_ex M).choose_spec.2 a 0).mpr (.inl rfl)
theorem mm_cons : mm M a (cons (pair e X) L) ↔ mm M a L ∧ ¬ Le e (cd M a L) := by
  rw [mm, (mm_ex M).choose_spec.2, or_iff_right (cons_ne _ _), hd_cons, tl_cons, fst_pair]; rfl
/-- **The code of a label in the set is an element of the set.** -/
theorem cd_in (ha : Lab a) (o : Okl L) (m : mm M a L) : Il (cd M a L) (Ty L) := by
  refine strong1 (R := fun L => Okl L → mm M a L → Il (cd M a L) (Ty L)) (.imp sig_okl (.imp ((sig_mm M).ap2 (.const _) (.var 0)) (sig_il.ap2 ((fn_cd M).app2 (.const _) (.var 0)) fn_Ty))) (fun L ih o m => ?_) L o m
  by_cases L0 : L = 0
  · rw [L0, cd_nil, Ty_nil, il_0]; exact kap_ip ha
  obtain ⟨e, eL, o', ie⟩ := okl_ne L0 o
  have i := ih _ (tl_lt L0) o'
  revert i o' ie m; rw [eL]; generalize tl L = K
  rw [tl_cons, mm_cons, cd_cons, Ty_cons]
  exact fun m o' ie i => M.map_in _ _ _ ie (i m.1) m.2
/-- **The codes reflect embeddings.** -/
theorem cd_le (ha : Lab a) (hb : Lab b) (o : Okl L) (m : mm M a L) (n : mm M b L) (h : Le (cd M b L) (cd M a L)) : Emb b a := by
  refine strong1 (R := fun L => Okl L → mm M a L → mm M b L → Le (cd M b L) (cd M a L) → Emb b a) (.imp sig_okl (.imp ((sig_mm M).ap2 (.const _) (.var 0)) (.imp ((sig_mm M).ap2 (.const _) (.var 0))
    (.imp (sig_le.ap2 ((fn_cd M).app2 (.const _) (.var 0)) ((fn_cd M).app2 (.const _) (.var 0))) (sig_emb.ap2 (.const _) (.const _)))))) (fun L ih o m n h => ?_) L o m n h
  by_cases L0 : L = 0
  · rw [L0, cd_nil, cd_nil, le_00] at h; exact kap_le ha hb h.2.1
  obtain ⟨e, eL, o', ie⟩ := okl_ne L0 o
  have i := ih _ (tl_lt L0) o'
  revert i o' ie m n h; rw [eL]; generalize tl L = K
  rw [tl_cons, mm_cons, mm_cons, cd_cons, cd_cons]
  exact fun m n h o' ie i => i m.1 n.1 (M.map_le _ _ _ _ ie (cd_in M hb o' n.1) (cd_in M ha o' m.1) n.2 m.2 h)
end

/-! ### The values, and the class -/

open Classical in
/-- **The value of the set of L**: Γ for the set of all labels. -/
noncomputable def vl (L : 𝔐.N) : 𝔐.N := if L = 0 then Ntg.gam else H 0 (Vl (Ty L))
theorem fn_vl : Fn fun v : Fin 1 → 𝔐.N => vl (v 0) := by classical exact .ite (by tdd) (.const _) (fn_H.app2 (.const _) (fn_Vl.app1 fn_Ty))
theorem vl_nil : vl (0 : 𝔐.N) = Ntg.gam := by classical exact if_pos rfl
theorem vl_ne (h : L ≠ 0) : vl L = H 0 (Vl (Ty L)) := by classical exact if_neg h
/-- Each removal gives a smaller value. -/
theorem vl_dn (o : Okl L) (h : Il e (Ty L)) : cE (vl (cons (pair e (Ty L)) L)) (vl L) = .lt := by
  rw [vl_ne (cons_ne _ _), Ty_cons]
  by_cases L0 : L = 0
  · subst L0
    rw [vl_nil, Ty_nil] at *
    obtain ⟨b, Y, eq, ⟨u, rfl, a⟩ | ⟨u, rfl, a⟩⟩ := il_cases h
    · obtain ⟨rfl, rfl⟩ := cons_inj.mp eq
      have k := (val_dn u pL).1 a
      rw [vp_L] at k
      rw [Qt_inl]
      exact gam_cl (Cml.seed_lt Ntg.gam_ne) (bd_Vl_cons.mpr ⟨k.1, bd_Vl_cons.mpr ⟨k.2, by rw [Vl_nil]; exact Wob.bd_nil _⟩⟩)
    · obtain ⟨rfl, rfl⟩ := cons_inj.mp eq
      exact absurd a not_il
  · rw [vl_ne L0, H_cmp]; exact (val_dn e (Ty L)).2 h
theorem vl_gam (o : Okl L) (h : L ≠ 0) : cE (vl L) (Ntg.gam : 𝔐.N) = .lt := by
  refine strong1 (R := fun L => Okl L → L ≠ 0 → cE (vl L) (Ntg.gam : 𝔐.N) = .lt) (.imp sig_okl (.imp (Fn.eqF (.var 0) (.const _)).not ((ofn_cE.app2 fn_vl (.const _)).sig .lt))) (fun L ih o L0 => ?_) L o h
  obtain ⟨e, eL, o', ie⟩ := okl_ne L0 o
  have d := vl_dn o' ie
  rw [← eL] at d
  by_cases K0 : tl L = 0
  · rwa [K0, vl_nil] at d
  · exact cE_lt_trans d (ih _ (tl_lt L0) o' K0)
/-- **The sets of labels with their values**, from the map. -/
@[reducible] noncomputable def lsOf (M : Mp 𝔐) : Gup.Box.LS 𝔐 where
  mem := mm M
  quo b L := cons (pair (cd M b L) (Ty L)) L
  ok := Okl
  v := vl
  sig_mem := sig_mm M
  fn_quo := .cons (.pair ((fn_cd M).app2 (.var 0) (.var 1)) (fn_Ty.app1 (.var 1))) (.var 1)
  sig_ok := sig_okl
  fn_v := fn_vl
  ok_zero := okl_nil
  mem_zero _ _ := mm_nil M _
  ok_quo _ _ hb o m := okl_cons o (cd_in M hb o m)
  quo_mem _ _ _ hb ha o m n e := (mm_cons M).mpr ⟨n, fun h => e (cd_le M ha hb o n m h)⟩
  val_lt _ _ hb o m := vl_dn o (cd_in M hb o m)
  v_zero := vl_nil
  val_gam _ o h := vl_gam o h
  mg_v L o := by
    by_cases L0 : L = 0
    · rw [L0, vl_nil]; exact Ntg.mg_gam
    · rw [vl_ne L0]; exact mg_H Ntg.mg_seed (mg_val _).1

end LogicUnity.CrossRepo.WeakBase.Gup.Rk
#print axioms LogicUnity.CrossRepo.WeakBase.Gup.Rk.lsOf
