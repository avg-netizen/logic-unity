import LogicUnity.CrossRepo.RoadWeakBaseFinCodHt
import LogicUnity.CrossRepo.RoadWeakBaseCovUpDown

/-!
# WEAK BASE, the finite form for canonical codes: the height of a quotient of a set of labels

In every model of RCA₀, for the program of `RoadWeakBaseCovUpQuo`.
* `hb t`: the height of a label tree t. `rd_hb`: a last branch has at most this length. `hb_dc`: the height of the tree of a word.
* **`hv_quo`**: hv (T/t) ≤ 16 · (hv T + 1) · (hb t + 1). `hq_all`: the same for the four parts of the program.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinCod
open RCA0
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)
open LogicUnity.CrossRepo.WeakBase.FinTap.Hts (fn_max)
open LogicUnity.CrossRepo.WeakBase.Cup (sc sc_inj nC nE nL nB nW nD nS nq Kp Kp_ne kl kr kl_K kr_K kl_lt kr_lt fn_kl fn_kr fn_rd rd_ne rd_zero ap ap_ex fn_ap ap_nil ap_le dc fn_dc dc_nil Kd Bl qT qW qC qM fn_qT fn_qW fn_qC fn_qM pT pL pC pM pW sb prog Mem quo hx_lt hy_lt)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {b c h n s t u v w x y z B C D M T X Y : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The height of a label tree -/

theorem hb_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ F 0 = 0 ∧ ∀ t, t ≠ 0 → F t = max (F (kl t)) (F (kr t)) + 1 := by
  classical
  have p1 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (kl (v 0)) := by tdd [fn_kl.app1]
  have p2 : Fn fun v : Fin 2 → 𝔐.N => ent (v 1) (kr (v 0)) := by tdd [fn_kr.app1]
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = 0 then 0 else max (ent s (kl t)) (ent s (kr t)) + 1) (.ite (by tdd) (.const _) ((fn_max p1 p2).add (.const _)))
  refine ⟨F, hF, by obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl], fun t t0 => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h, if_neg t0, val _ (kl_lt t0), val _ (kr_lt t0)]
/-- **The height of a label tree.** -/
noncomputable def hb (t : 𝔐.N) : 𝔐.N := hb_ex.choose t
theorem fn_hb : Fn fun v : Fin 1 → 𝔐.N => hb (v 0) := hb_ex.choose_spec.1
@[simp] theorem hb_zero : hb (0 : 𝔐.N) = 0 := hb_ex.choose_spec.2.1
theorem hb_ne (h : t ≠ 0) : hb t = max (hb (kl t)) (hb (kr t)) + 1 := hb_ex.choose_spec.2.2 t h
theorem hb_kl (h : t ≠ 0) : hb (kl t) + 1 ≤ hb t := by rw [hb_ne h]; exact add_le_add_left (le_max_left _ _) 1
theorem hb_kr (h : t ≠ 0) : hb (kr t) + 1 ≤ hb t := by rw [hb_ne h]; exact add_le_add_left (le_max_right _ _) 1
theorem hb_K (P b : 𝔐.N) : hb (Kp P b) = max (hb P) (hb b) + 1 := by rw [hb_ne (Kp_ne _ _), kl_K, kr_K]
theorem rd_hb (t : 𝔐.N) : Cup.rd t ≤ hb t := by
  refine strong1 (R := fun t => Cup.rd t ≤ hb t) (by rdd [Cup.fn_rd.app1, fn_hb.app1]) (fun t ih => ?_) t
  by_cases t0 : t = 0
  · rw [t0, rd_zero]; exact _root_.zero_le
  · rw [rd_ne t0]; exact (add_le_add_left (ih _ (kr_lt t0)) 1).trans (hb_kr t0)
theorem dc_ne (h : w ≠ 0) : dc w = Kp (dc (tl w)) (snd (hd w)) ∨ dc w = Kp (snd (hd w)) (dc (tl w)) := by
  classical
  have e : dc w = if w = 0 then 0 else if fst (hd w) = 0 then Kp (dc (tl w)) (snd (hd w)) else Kp (snd (hd w)) (dc (tl w)) := Cup.dc_ex.choose_spec.2 w
  rw [if_neg h] at e; split_ifs at e
  exacts [.inl e, .inr e]
/-- The height of the tree of a word. -/
theorem hb_dc (h : w ≠ 0) : hb (dc (tl w)) + 1 ≤ hb (dc w) ∧ hb (snd (hd w)) + 1 ≤ hb (dc w) := by
  rcases dc_ne h with e | e <;> rw [e, hb_K]
  · exact ⟨add_le_add_left (le_max_left _ _) 1, add_le_add_left (le_max_right _ _) 1⟩
  · exact ⟨add_le_add_left (le_max_right _ _) 1, add_le_add_left (le_max_left _ _) 1⟩
theorem ap_ne (h : u ≠ 0) (w : 𝔐.N) : ap u w = cons (hd u) (ap (tl u) w) := by rw [ap, ap_ex.choose_spec.2, if_neg h]; rfl
theorem hb_ap (u w : 𝔐.N) : hb (dc u) ≤ hb (dc (ap u w)) ∧ hb (dc w) ≤ hb (dc (ap u w)) ∧ (u ≠ 0 → hb (dc w) + 1 ≤ hb (dc (ap u w))) := by
  have h1 : Fn fun v : Fin 1 → 𝔐.N => ap (v 0) w := fn_ap.app2 (.var 0) (.const _)
  have h2 : Fn fun v : Fin 1 → 𝔐.N => hb (dc (ap (v 0) w)) := fn_hb.app1 (fn_dc.app1 h1)
  have h3 : Fn fun v : Fin 1 → 𝔐.N => hb (dc (v 0)) := fn_hb.app1 fn_dc
  refine strong1 (R := fun u => hb (dc u) ≤ hb (dc (ap u w)) ∧ hb (dc w) ≤ hb (dc (ap u w)) ∧ (u ≠ 0 → hb (dc w) + 1 ≤ hb (dc (ap u w))))
    (by tdd [h2, h3]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, ap_nil, dc_nil, hb_zero]; exact ⟨_root_.zero_le, le_rfl, fun h => absurd rfl h⟩
  obtain ⟨i1, i2, -⟩ := ih _ (tl_lt u0)
  have k : hb (dc w) + 1 ≤ hb (dc (ap u w)) := by
    have := (hb_dc (cons_ne (hd u) (ap (tl u) w))).1
    rw [tl_cons, ← ap_ne u0] at this; exact (add_le_add_left i2 1).trans this
  refine ⟨?_, le_self_add.trans k, fun _ => k⟩
  have e (z : 𝔐.N) (z0 : z ≠ 0) : hb (dc z) = max (hb (dc (tl z))) (hb (snd (hd z))) + 1 := by
    rcases dc_ne z0 with h | h <;> rw [h, hb_K]
    rw [max_comm]
  rw [ap_ne u0, e u u0, e _ (cons_ne _ _), hd_cons, tl_cons]
  exact add_le_add_left (max_le_max i1 le_rfl) 1

/-! ### Heights of lists and of parts -/

theorem cs (h : hv b ≤ B) (k : hl Y ≤ B) : hl (cons b Y) ≤ B + 1 := by rw [hl_cons]; exact add_le_add_left (max_le h k) 1
theorem bC (h : hl X ≤ B) (k : hl Y ≤ B) : hv (nC X Y) ≤ B + 1 := by rw [hv_nC]; exact add_le_add_left (max_le h k) 1
theorem bL (h : hv T ≤ B) : hv (nL T) ≤ B + 1 := by rw [hv_nL]; exact add_le_add_left h 1
theorem bB (h : hv T ≤ B) (k : n ≤ B) : hv (nB T n) ≤ B + 1 := by rw [hv_nB]; exact add_le_add_left (max_le h k) 1
theorem bW (h : hl X ≤ B) : hv (nW X) ≤ B + 1 := by rw [hv_nW]; exact add_le_add_left h 1
theorem bD (h : hl X ≤ B) : hv (nD X) ≤ B + 1 := by rw [hv_nD]; exact add_le_add_left h 1
theorem bS (h : n ≤ B) (k : hl M ≤ B) : hv (nS n M) ≤ B + 1 := by rw [hv_nS]; exact add_le_add_left (max_le h k) 1
theorem b0 : hl (0 : 𝔐.N) ≤ B := by rw [hl_zero]; exact _root_.zero_le
theorem up {a : 𝔐.N} (n : 𝔐.N) (h : a ≤ B) : a ≤ B + n := h.trans le_self_add
theorem bq (h : hv C ≤ D) (k : hv B ≤ D + 2) : hv (nq B C) ≤ D + 11 := by
  have l := bW (cs (bL h) (b0 (𝔐 := 𝔐)))
  have k' : hv B ≤ D + 1 + 1 := k.trans (le_of_eq (by ring))
  exact (bD (cs (bC (cs (bW (cs (bC (cs l b0) (cs (bB k' _root_.zero_le) b0)) b0)) b0) (cs (up 4 l) b0 |>.trans (le_of_eq (by ring)))) b0)).trans (le_of_eq (by ring))
theorem kd_node {i : ℕ} (h : Kd i b) : hv b = max (if i = 6 then t1 b else if i = 2 ∨ i = 3 then hv (t1 b) else hl (t1 b)) (if i = 3 then t2 b else hl (t2 b)) + 1 := by
  rw [hv_ne h.1, pa1, pa2, h.2]; simp only [sc_inj]
theorem kl0 {i : ℕ} (h : Kd i b) (k : i ≠ 6 ∧ i ≠ 2 ∧ i ≠ 3) : hl (t1 b) + 1 ≤ hv b := by rw [kd_node h, if_neg k.1, if_neg (not_or.mpr k.2)]; exact add_le_add_left (le_max_left _ _) 1
theorem kl1 {i : ℕ} (h : Kd i b) (k : i ≠ 6 ∧ (i = 2 ∨ i = 3)) : hv (t1 b) + 1 ≤ hv b := by rw [kd_node h, if_neg k.1, if_pos k.2]; exact add_le_add_left (le_max_left _ _) 1
theorem kl2 {i : ℕ} (h : Kd i b) (k : i ≠ 3) : hl (t2 b) + 1 ≤ hv b := by rw [kd_node h, if_neg k]; exact add_le_add_left (le_max_right _ _) 1
theorem kl3 (h : Kd 3 b) : t2 b + 1 ≤ hv b := by rw [kd_node h]; exact add_le_add_left (le_max_right _ _) 1
theorem kl6 (h : Kd 6 b) : t1 b + 1 ≤ hv b := by rw [kd_node h]; exact add_le_add_left (le_max_left _ _) 1
theorem leng_hl (X : 𝔐.N) : leng X ≤ hl X := by
  refine strong1 (R := fun X => leng X ≤ hl X) (by rdd [fn_leng.app1, fn_hl.app1]) (fun X ih => ?_) X
  by_cases X0 : X = 0
  · rw [X0, leng_nil]; exact _root_.zero_le
  · rw [leng_ne X0]; exact (add_le_add_left (ih _ (tl_lt X0)) 1).trans (hl_tl X0)
/-- The second list begins at the place `leng u`. -/
theorem hl_ap (u w : 𝔐.N) : hl (ap u w) ≤ max (hl u) (leng u + hl w) := by
  have h1 : Fn fun v : Fin 1 → 𝔐.N => ap (v 0) w := fn_ap.app2 (.var 0) (.const _)
  refine strong1 (R := fun u => hl (ap u w) ≤ max (hl u) (leng u + hl w)) (Fn.leF (fn_hl.app1 h1) (fn_max fn_hl (fn_leng.add (.const _)))) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, ap_nil, leng_nil, _root_.zero_add]; exact le_max_right _ _
  rw [ap_ne u0, hl_cons, leng_ne u0]
  rcases le_total (hv (hd u)) (hl (ap (tl u) w)) with l | l
  · rw [max_eq_right l]
    refine (add_le_add_left (ih _ (tl_lt u0)) 1).trans ?_
    rcases le_total (hl (tl u)) (leng (tl u) + hl w) with l | l
    · rw [max_eq_right l]; exact le_trans (le_of_eq (by ring)) (le_max_right _ _)
    · rw [max_eq_left l]; exact (hl_tl u0).trans (le_max_left _ _)
  · rw [max_eq_left l]; exact (hl_hd u0).trans (le_max_left _ _)

/-! ### The bound -/

/-- The bound 16 · (h + 1) · (d + 1). -/
noncomputable def Gh (h d : 𝔐.N) : 𝔐.N := 16 * ((h + 1) * (d + 1))
/-- The bound less 16. -/
theorem gh_low (h d : 𝔐.N) : ∃ M, Gh h d = M + 16 ∧ (∀ h' d', h' + 1 ≤ h → d' ≤ d → Gh h' d' ≤ M) ∧ (∀ h' d', h' ≤ h → d' + 1 ≤ d → Gh h' d' + 16 * h ≤ M) ∧ 16 * h + 16 * d ≤ M := by
  refine ⟨16 * (h * d + h + d), by unfold Gh; ring, fun h' d' a b => ?_, fun h' d' a b => ?_, le_wit (16 * (h * d)) (by ring)⟩
  · exact (mul_le _ _ _ _ le_rfl (mul_le _ _ _ _ a (add_le_add_left b 1))).trans (le_wit (16 * d) (by ring))
  · exact (add_le_add_left (mul_le _ _ _ _ le_rfl (mul_le _ _ _ _ (add_le_add_left a 1) b)) _).trans (le_of_eq (by ring))
/-- The four claims for t and X. -/
def Hq (t X : 𝔐.N) : Prop :=
  (qT t X ≠ 0 → hv (pd (qT t X)) ≤ Gh (hv X) (hb t)) ∧ (qW t X ≠ 0 → hl (pd (qW t X)) ≤ Gh (hl X) (hb (dc t))) ∧ (qC t X ≠ 0 → hl (pd (qC t X)) ≤ Gh (hl X) (hb t)) ∧
    hl (qM t X) ≤ Gh (hl X) (hb t) ∧ leng (qM t X) = leng X
theorem sig_hq : Sig0 𝔐 fun x : Fin 2 → 𝔐.N => Hq (x 0) (x 1) := by
  have z (c : 𝔐.N) : Fn fun _ : Fin 2 → 𝔐.N => c := .const _
  have x0 : Fn fun x : Fin 2 → 𝔐.N => x 0 := .var 0
  have x1 : Fn fun x : Fin 2 → 𝔐.N => x 1 := .var 1
  have p {f : (Fin 2 → 𝔐.N) → 𝔐.N} (h : Fn f) : Fn fun x => pd (f x) := by tdd [h]
  have g {f g : (Fin 2 → 𝔐.N) → 𝔐.N} (h : Fn f) (k : Fn g) : Fn fun x => Gh (f x) (g x) := by unfold Gh; tdd [h, k]
  have t := fn_hb.app1 x0
  exact ((Fn.eqF fn_qT (z 0)).not.imp (Fn.leF (fn_hv.app1 (p fn_qT)) (g (fn_hv.app1 x1) t))).and
    (((Fn.eqF fn_qW (z 0)).not.imp (Fn.leF (fn_hl.app1 (p fn_qW)) (g (fn_hl.app1 x1) (fn_hb.app1 (fn_dc.app1 x0))))).and
    (((Fn.eqF fn_qC (z 0)).not.imp (Fn.leF (fn_hl.app1 (p fn_qC)) (g (fn_hl.app1 x1) t))).and
    ((Fn.leF (fn_hl.app1 fn_qM) (g (fn_hl.app1 x1) t)).and (Fn.eqF (fn_leng.app1 fn_qM) (fn_leng.app1 x1)))))

section
variable (ih : ∀ a b : 𝔐.N, a + b < t + X → Hq a b)
include ih
theorem hq_W : qW t X ≠ 0 → hl (pd (qW t X)) ≤ Gh (hl X) (hb (dc t)) := by
  obtain ⟨s1, s2, s3, sch, -, e, -, -⟩ := prog t X
  rw [e]
  by_cases X0 : X = 0
  · rw [pL, if_pos X0]; exact fun h => absurd rfl h
  have le1 {a b : 𝔐.N} (h : a ≤ t) (k : b < X) : a + b < t + X := add_lt_add_of_le_of_lt h k
  have le2 {a b : 𝔐.N} (h : a < t) (k : b ≤ X) : a + b < t + X := add_lt_add_of_lt_of_le h k
  have l0 : snd (hd t) ≤ t := (snd_le _).trans (hd_le _)
  obtain ⟨M, hM, g1, g2, g3⟩ := gh_low (hl X) (hb (dc t))
  rw [hM]
  have hX := hl_hd X0
  have tX := hl_tl X0
  have low {a : 𝔐.N} (h : a ≤ hl X) : a ≤ M := (h.trans (le_wit (15 * hl X + 16 * hb (dc t)) (by ring))).trans g3
  have r := low (le_self_add.trans tX)
  -- the two places of the first part
  have dn {a : 𝔐.N} (h : a + 1 ≤ hv (hd X)) : a + 1 ≤ hl X := h.trans (le_self_add.trans hX)
  have P : pW qT qW s1 s2 t (hd X) (tl X) X ≠ 0 → hl (pd (pW qT qW s1 s2 t (hd X) (tl X) X)) ≤ M + 16 := by
    unfold pW; split_ifs with k0 σ k1 w0 k2 c k3 c k4 w0 σ <;> intro h <;> first | exact absurd rfl h | rw [pd_succ]
    · obtain ⟨l, a, m1, m2⟩ := (sch.1 _ _ (hx_lt X0) (hy_lt X0)).2 σ
      have l' := (ap_le (fst (pd (s1 t (t1 (hd X)) (t2 (hd X))))) (snd (pd (s1 t (t1 (hd X)) (t2 (hd X)))))).1
      have q := hb_ap (fst (pd (s1 t (t1 (hd X)) (t2 (hd X))))) (snd (pd (s1 t (t1 (hd X)) (t2 (hd X)))))
      rw [a] at l' q
      have a1 := dn (kl0 k0 (by decide)); have a2 := dn (kl2 k0 (by decide))
      have i1 := ((ih _ _ (le1 l (hx_lt X0))).2.1 m1).trans (g1 _ _ a1 q.1)
      have i2 := ((ih _ _ (le1 l' (hy_lt X0))).2.1 m2).trans (g1 _ _ a2 q.2.1)
      exact (cs (up 1 (bC i1 (low (le_self_add.trans a2)))) (cs (bC (low (le_self_add.trans a1)) i2) (up 1 r))).trans (le_wit 13 (by ring))
    · exact up _ r
    · have q := (hb_dc (show t ≠ 0 by rw [c.1]; exact cons_ne _ _)).2
      have i := ((ih _ _ (le1 l0 (hx_lt X0))).1 c.2).trans (g1 _ _ (dn (kl1 k2 (by decide))) (le_self_add.trans q))
      exact (cs (bL i) (up 1 r)).trans (le_wit 14 (by ring))
    · have q := (hb_dc (show t ≠ 0 by rw [c.1]; exact cons_ne _ _)).2
      have a1 := dn (kl1 k3 (by decide)); have a2 := dn (kl3 k3)
      have i := ((ih _ _ (le1 l0 (hx_lt X0))).1 c.2.1).trans (g1 _ _ a1 (le_self_add.trans q))
      have d : Cup.rd (snd (hd t)) + 1 ≤ M := ((add_le_add_left (rd_hb _) 1).trans q).trans ((le_wit (16 * hl X + 15 * hb (dc t)) (by ring)).trans g3)
      exact (cs (up 1 (bB i (low (le_self_add.trans a2)))) (cs (bB (low (le_self_add.trans a1)) d) (up 1 r))).trans (le_wit 13 (by ring))
    · exact up _ r
    · have g := (lt_succ_le _ _).mp k4.2
      obtain ⟨l, a, u0, m1, m2⟩ := (sch.2.1 _ (hx_lt X0) g).2 σ
      have l' := (ap_le (fst (pd (s2 t (t1 (hd X)) 0))) (snd (pd (s2 t (t1 (hd X)) 0)))).2 u0
      have q := hb_ap (fst (pd (s2 t (t1 (hd X)) 0))) (snd (pd (s2 t (t1 (hd X)) 0)))
      rw [a] at l' q
      have a1 := dn (kl0 k4.1 (by decide))
      have i1 := ((ih _ _ (le1 l (hx_lt X0))).2.1 m1).trans (g1 _ _ a1 q.1)
      have e1 : hl (cons (nW (t1 (hd X))) 0) ≤ hl X := (cs (bW le_rfl) b0).trans ((add_le_add_left (kl0 k4.1 (by decide)) 1).trans hX)
      have i2 := (le_self_add.trans ((add_le_add_left ((ih _ _ (le2 l' g)).2.1 m2) (16 * hl X)).trans (g2 _ _ e1 (q.2.2 u0))))
      have a2 := bC (cs (bW i1) (b0 (𝔐 := 𝔐))) (cs (bC (low (le_self_add.trans a1)) i2) b0)
      exact (cs (up 5 (bW i1)) ((cs (up 2 a2) ((up 5 r).trans (le_of_eq (by ring)))).trans (le_of_eq (by ring)))).trans (le_wit 9 (by ring))
  rw [pL, if_neg X0]; split_ifs with p0 w0
  · exact fun h => absurd rfl h
  · intro _; rw [pd_succ]
    exact (cs (low (le_self_add.trans hX)) (((ih _ _ (le1 le_rfl (tl_lt X0))).2.1 w0).trans (g1 _ _ tX le_rfl))).trans (le_wit 15 (by ring))
  · intro _; exact P p0
/-- F ∖ P in a segment. -/
theorem hq_sb (hM : ∀ h' d', h' + 1 ≤ hl X → d' ≤ hb t → Gh h' d' ≤ M) (l : hl X ≤ M) (X0 : X ≠ 0) (k3 : Kd 3 (hd X)) : hv (nB (sb qT (kl t) (t1 (hd X))) (t2 (hd X))) ≤ M + 1 := by
  have l' : kl t + t1 (hd X) < t + X := add_lt_add_of_le_of_lt ((fst_le _).trans (tl_le _)) (hx_lt X0)
  have a1 := (kl1 k3 (by decide)).trans (le_self_add.trans (hl_hd X0)); have a2 := (kl3 k3).trans (le_self_add.trans (hl_hd X0))
  have t' : hb (kl t) ≤ hb t := by
    by_cases t0 : t = 0
    · rw [t0, le_antisymm ((fst_le _).trans (tl_le _)) _root_.zero_le (a := kl (0 : 𝔐.N))]
    · exact le_self_add.trans (hb_kl t0)
  refine bB ?_ ((le_self_add.trans a2).trans l)
  rw [sb]; split_ifs with m
  · exact (le_self_add.trans a1).trans l
  · exact ((ih _ _ l').1 m).trans (hM _ _ a1 t')
theorem hq_C : qC t X ≠ 0 → hl (pd (qC t X)) ≤ Gh (hl X) (hb t) := by
  obtain ⟨s1, s2, s3, sch, -, -, e, -⟩ := prog t X
  rw [e]
  obtain ⟨M, hM, g1, g2, g3⟩ := gh_low (hl X) (hb t)
  have lX : hl X ≤ M := (le_wit (15 * hl X + 16 * hb t) (by ring)).trans g3
  rw [hM]
  unfold pC; split_ifs with c g m c' <;> intro h <;> first | exact absurd rfl h | rw [pd_succ]
  all_goals
    obtain ⟨X0, k3⟩ := not_or.mp c
    replace k3 := not_not.mp k3
  · have i := ((ih t (tl X) (add_lt_add_right (tl_lt X0) t)).2.2.1 m).trans (g1 _ _ (hl_tl X0) le_rfl)
    exact (cs (hq_sb ih g1 lX X0 k3) (up 1 i)).trans (le_wit 14 (by ring))
  · have l : kl t + t1 (hd X) < t + X := add_lt_add_of_le_of_lt ((fst_le _).trans (tl_le _)) (hx_lt X0)
    have s := hq_sb ih g1 lX X0 k3
    rw [sb, if_neg c'.2] at s
    have a1 := (kl1 k3 (by decide)).trans (le_self_add.trans (hl_hd X0))
    have lt : hb t ≤ M := (le_wit (16 * hl X + 15 * hb t) (by ring)).trans g3
    have kt : hb (kr t) ≤ hb t := by
      by_cases t0 : t = 0
      · rw [t0, le_antisymm ((snd_le _).trans (tl_le _)) _root_.zero_le (a := kr (0 : 𝔐.N))]
      · exact le_self_add.trans (hb_kr t0)
    have d : Cup.rd (kr t) + 1 ≤ M + 1 := add_le_add_left (((rd_hb _).trans kt).trans lt) 1
    exact (cs (up 2 s |>.trans (le_of_eq (by ring))) (cs (bB (up 1 ((le_self_add.trans a1).trans lX)) d) (up 2 ((le_self_add.trans (hl_tl X0)).trans lX) |>.trans (le_of_eq (by ring))))).trans (le_wit 12 (by ring))
open Classical in
theorem hq_M : hl (qM t X) ≤ Gh (hl X) (hb t) ∧ leng (qM t X) = leng X := by
  obtain ⟨s1, s2, s3, sch, -, -, -, e⟩ := prog t X
  rw [e]
  by_cases X0 : X = 0
  · rw [pM, if_pos X0, X0]; exact ⟨b0, rfl⟩
  obtain ⟨M, hM, g1, g2, g3⟩ := gh_low (hl X) (hb t)
  have lX : hl X ≤ M := (le_wit (15 * hl X + 16 * hb t) (by ring)).trans g3
  obtain ⟨i1, i2⟩ := (ih t (tl X) (add_lt_add_right (tl_lt X0) t)).2.2.2
  rw [hM, pM, if_neg X0, leng_cons, i2, ← leng_ne X0]
  refine ⟨(cs ?_ (up 1 (i1.trans (g1 _ _ (hl_tl X0) le_rfl)))).trans (le_wit 14 (by ring)), rfl⟩
  split_ifs with k3
  · exact hq_sb ih g1 lX X0 k3
  · exact up 1 ((le_self_add.trans (hl_hd X0)).trans lX)
theorem hq_T : qT t X ≠ 0 → hv (pd (qT t X)) ≤ Gh (hv X) (hb t) := by
  obtain ⟨s1, s2, s3, sch, e, -, -, -⟩ := prog t X
  rw [e]
  obtain ⟨M, hM, g1, g2, g3⟩ := gh_low (hv X) (hb t)
  have lX : hv X ≤ M := (le_wit (15 * hv X + 16 * hb t) (by ring)).trans g3
  have lt : hb t ≤ M := (le_wit (16 * hv X + 15 * hb t) (by ring)).trans g3
  rw [hM]
  have nil : hv (nD (0 : 𝔐.N)) ≤ M + 16 := (bD (B := 0) b0).trans (le_wit (M + 15) (by ring))
  have fin {a : 𝔐.N} (h : a ≤ M + 3 + 11) : a ≤ M + 16 := h.trans (le_wit 2 (by ring))
  unfold pT; split_ifs with X0 t0 m k5 σ k6 t0 m l c <;> intro h <;> first | exact absurd rfl h | rw [pd_succ]
  · exact nil
  · subst X0
    obtain ⟨-, m⟩ := not_or.mp m
    obtain ⟨m1, m2⟩ := not_or.mp m
    have o (a : 𝔐.N) (l : a < t) := (ih a 0 (add_lt_add_left l 0)).1
    have i1 := (o _ (kr_lt t0) m1).trans (le_self_add.trans (g2 _ _ le_rfl (hb_kr t0)))
    have i2 := (o _ (kl_lt t0) m2).trans (le_self_add.trans (g2 _ _ le_rfl (hb_kl t0)))
    have r := ((rd_hb (kr t)).trans (le_self_add.trans (hb_kr t0))).trans lt
    exact fin (bq ((bS (up 2 r) ((cs (bB i2 _root_.zero_le) b0).trans (le_of_eq (by ring)))).trans (le_of_eq (by ring))) (up 2 (up 3 i1)))
  · obtain ⟨l, d, m⟩ := (sch.2.2 _ (t1_lt X0)).2 σ
    have i := (ih _ _ (add_lt_add_of_le_of_lt l (t1_lt X0))).2.1 m
    rw [d] at i
    exact (bD (i.trans (g1 _ _ (kl0 k5 (by decide)) le_rfl))).trans (le_wit 15 (by ring))
  · exact nil
  · obtain ⟨m1, m2⟩ := not_or.mp (not_or.mp m).2
    have i1 := ((ih _ _ (add_lt_add_left (kr_lt t0) X)).1 m1).trans (le_self_add.trans (g2 _ _ le_rfl (hb_kr t0)))
    have i2 := (add_le_add_left ((ih _ _ (add_lt_add_left (kl_lt t0) X)).1 m2) (16 * hv X)).trans (g2 _ _ le_rfl (hb_kl t0))
    obtain ⟨i3, i4⟩ := (ih t (t2 X) (add_lt_add_right (t2_lt X0) t)).2.2.2
    have r := ((rd_hb (kr t)).trans (le_self_add.trans (hb_kr t0))).trans lt
    have a2 := kl2 k6 (by decide); have a1 := kl6 k6
    refine fin (bq ((bS (up 2 r) ((hl_ap _ _).trans (max_le (up 2 (i3.trans (g1 _ _ a2 le_rfl))) ?_))).trans (le_of_eq (by ring))) (up 2 (up 3 i1)))
    rw [i4]
    have w := (leng_hl (t2 X)).trans (le_self_add.trans a2)
    rw [hl_cons, hv_nB, hl_zero, max_eq_left _root_.zero_le]
    rcases le_total (hv (pd (qT (kl t) X))) (t1 X + 1) with l | l
    · rw [max_eq_right l]
      exact (add_le_add w (add_le_add_left (add_le_add_left a1 1) 1)).trans ((le_wit (14 * hv X + 16 * hb t) (by ring)).trans (add_le_add_left g3 2))
    · rw [max_eq_left l]
      exact (add_le_add_left w _).trans ((le_wit (15 * hv X) (by ring)).trans (add_le_add_left i2 2))
  · obtain ⟨m1, m2⟩ := not_or.mp (not_or.mp m).2
    have i1 := ((ih _ _ (add_lt_add_left (kr_lt t0) X)).1 m1).trans (le_self_add.trans (g2 _ _ le_rfl (hb_kr t0)))
    have i3 := ((ih t (t2 X) (add_lt_add_right (t2_lt X0) t)).2.2.1 c).trans (g1 _ _ (kl2 k6 (by decide)) le_rfl)
    exact fin (bq ((bS ((le_self_add.trans (kl6 k6)).trans lX) i3).trans (le_wit 2 (by ring))) (up 2 (up 3 i1)))
end

theorem hq_all (t X : 𝔐.N) : Hq t X := by
  have key := strong2 (𝔐 := 𝔐) (R := fun n p => fst p + snd p = n → Hq (fst p) (snd p)) (by have := sig_hq (𝔐 := 𝔐); tdd [this.ap2]) (fun n ih p h => ?_) (t + X) (pair t X) (by rw [fst_pair, snd_pair])
  · rwa [fst_pair, snd_pair] at key
  · have ih' (a b : 𝔐.N) (l : a + b < fst p + snd p) : Hq a b := by
      have := ih _ (h ▸ l) (pair a b) (by rw [fst_pair, snd_pair]); rwa [fst_pair, snd_pair] at this
    exact ⟨hq_T ih', hq_W ih', hq_C ih', hq_M ih'⟩
/-- **The height of a quotient of a set of labels.** -/
theorem hv_quo (h : Mem t T) : hv (quo t T) ≤ 16 * ((hv T + 1) * (hb t + 1)) := (hq_all t T).1 h

end LogicUnity.CrossRepo.WeakBase.FinCod
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.hv_quo
