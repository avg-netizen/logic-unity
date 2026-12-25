import LogicUnity.CrossRepo.RoadWeakBaseKtOrdK

/-!
# WEAK BASE, the lower side for Kruskal's theorem over Σ with all four atoms: the system K⁺, the map to the trees, and ktSent ⟹ kpSent over RCA₀

The proofs follow `RoadWeakBaseKtOrdK`; new are three members and the values that belong to them.
* **`Kp u`**: u is in K⁺: the seed, or ⟨n;p,q;s⟩ with n < 4, with p, q in K⁺ and s a sorted sum of atoms in K⁺ (`Kps`), **or one of w₀, w₁, w₂ = ⟨4;0,0;s⟩ with s a sum of no, one, two seeds** (`Wm`). `kk_kp`: K is a part of K⁺.
* `Ik u`, `Jk s`: the tree of an expression and of a sum: **the seed ↦ b₁(a₀,a₀,a₀), w_i ↦ a_{i+1}**, ⟨n;p,q;s⟩ ↦ b_n(p, q, s), the empty sum ↦ a₀, (a) :: r ↦ b₀(a, a₀, r).
* **`Ik_refl`**: if Ik u is embedded in Ik v, then u ≤ v, for u, v in K⁺.
* **`kp_of_kt`, `Uni.kt_kp_prv`: RCA₀ derives ktSent ⟹ kpSent**: Kruskal's theorem for the trees over Σ implies that no sequence in K⁺ descends. `Uni.kp_kk_prv`: RCA₀ derives kpSent ⟹ kkSent.

Not here: the converse kpSent ⟹ ktSent; whether kkSent implies kpSent; anything on the order type.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ktp
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Swo (seed_le cE_le lt_le)
open NxE.Clo (cC_lt0)
open Cml (seed_lt)
open Kto (Kk Kks kk_iff kks_iff sig_kk sig_kks root Shk sig_shk)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The system K⁺ -/

/-- The three members w₀, w₁, w₂: stage 4, both parts the seed, and a sum of no, one, two seeds. -/
def w0 : 𝔐.N := mv sig4 0 0 0
def w1 : 𝔐.N := mv sig4 0 0 (tm (0 + 1) 0 0)
def w2 : 𝔐.N := mv sig4 0 0 (tm (0 + 1) 0 (tm (0 + 1) 0 0))
def Wm (u : 𝔐.N) : Prop := u = w0 ∨ u = w1 ∨ u = w2
theorem sig_wm : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Wm (v 0) := .or (Fn.eqF (.var 0) (.const _)) (.or (Fn.eqF (.var 0) (.const _)) (Fn.eqF (.var 0) (.const _)))
theorem wm_ne (h : Wm u) : u ≠ 0 := by rcases h with rfl | rfl | rfl <;> exact mv_ne _ _ _ _
theorem w_ne : (w1 : 𝔐.N) ≠ w0 ∧ (w2 : 𝔐.N) ≠ w0 ∧ (w2 : 𝔐.N) ≠ w1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have h := congrArg t3 h <;> simp only [w0, w1, w2, t3_mv] at h
  · exact tm_ne _ _ _ h
  · exact tm_ne _ _ _ h
  · have := congrArg tl h; rw [tl_tm, tl_tm] at this; exact tm_ne _ _ _ this

open Classical in
theorem kp_ex : ∃ P Q : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => Q (v 0)) ∧
    (∀ u, P u ↔ u = 0 ∨ Wm u ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shk u ∧ P (t1 u) ∧ P (t2 u) ∧ Q (t3 u)) ∧
    ∀ s, Q s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ P (ato s) ∧ Q (tl s) := by
  let p (s u : 𝔐.N) : Prop := fst (ent s u) = 1
  let q (s u : 𝔐.N) : Prop := snd (ent s u) = 1
  let A (u s : 𝔐.N) : Prop := u = 0 ∨ Wm u ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shk u ∧ p s (t1 u) ∧ p s (t2 u) ∧ q s (t3 u)
  let B (u s : 𝔐.N) : Prop := u = 0 ∨ ¬ op u = 0 ∧ u = tm (op u) 0 (tl u) ∧ (tl u = 0 ∨ ¬ ST cE (tl u) u = .gt) ∧ p s (ato u) ∧ q s (tl u)
  have sA : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => A (v 0) (v 1) := by simp only [A, p, q]; tdd [Fn.mv, sig_shk.ap1, sig_wm.ap1]
  have sB : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => B (v 0) (v 1) := by simp only [B, p, q, tm]; odd [Fn.op, Fn.ato, Fn.xp, OFn.sig, ofn_ST.app2, ofn_cN.app2, ofn_cE.app2]
  obtain ⟨F, hF, eq⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if A u s then 1 else 0) (if B u s then 1 else 0)) (.pair (.ite sA (.const _) (.const _)) (.ite sB (.const _) (.const _)))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  refine ⟨fun u => fst (F u) = 1, fun u => snd (F u) = 1, by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, fst_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, snd_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (ato_lt u0), val _ (tl_lt u0), ne_eq]
/-- **u is in K⁺.** -/
def Kp (u : 𝔐.N) : Prop := kp_ex.choose u
/-- s is a sorted sum of atoms in K⁺, with all exponents 0. -/
def Kps (s : 𝔐.N) : Prop := kp_ex.choose_spec.choose s
theorem sig_kp : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kp (v 0) := kp_ex.choose_spec.choose_spec.1
theorem sig_kps : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kps (v 0) := kp_ex.choose_spec.choose_spec.2.1
theorem kp_iff : Kp u ↔ u = 0 ∨ Wm u ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shk u ∧ Kp (t1 u) ∧ Kp (t2 u) ∧ Kps (t3 u) := kp_ex.choose_spec.choose_spec.2.2.1 u
theorem kps_iff : Kps s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ Kp (ato s) ∧ Kps (tl s) := kp_ex.choose_spec.choose_spec.2.2.2 s
@[simp] theorem kp_seed : Kp (0 : 𝔐.N) := kp_iff.mpr (.inl rfl)
@[simp] theorem kps_nil : Kps (0 : 𝔐.N) := kps_iff.mpr (.inl rfl)
theorem kp_wm (h : Wm u) : Kp u := kp_iff.mpr (.inr (.inl h))
theorem kp_mv (h : n < sig4) (a : Kp p) (b : Kp q) (c : Kps s) : Kp (mv n p q s) := by
  rw [kp_iff, Shk, hd_mv, t1_mv, t2_mv, t3_mv]; exact .inr (.inr ⟨rfl, h, a, b, c⟩)
theorem kps_go (h : Kps s) : Go s := by
  refine strong1 (R := fun s => Kps s → Go s) (by rdd [sig_kps.ap1, sig_go.ap1]) (fun s ih h => ?_) s h
  by_cases s0 : s = 0
  · rw [s0]; exact go_nil
  obtain ⟨-, e, a, -, b⟩ := (kps_iff.mp h).resolve_left s0
  have x : xp s = 0 := by rw [e, xp_tm]
  exact go_iff.mpr (.inr ⟨by rw [x]; exact e, by rw [x]; exact nf_iff.mpr (.inl rfl), a, ih _ (tl_lt s0) b⟩)


theorem kps_one (h : Kp x) : Kps (tm (x + 1) 0 0) :=
  kps_iff.mpr (.inr ⟨by rw [op_tm]; exact succ_ne_zero _, by rw [op_tm, tl_tm], .inl (tl_tm _ _ _), by rw [ato_tm, pd_succ]; exact h, by rw [tl_tm]; exact kps_nil⟩)
theorem kps_cons (h : Kp x) (k : Kps s) (g : s = 0 ∨ ST cE s (tm (x + 1) 0 s) ≠ .gt) : Kps (tm (x + 1) 0 s) :=
  kps_iff.mpr (.inr ⟨by rw [op_tm]; exact succ_ne_zero _, by rw [op_tm, tl_tm], by rw [tl_tm]; exact g, by rw [ato_tm, pd_succ]; exact h, by rw [tl_tm]; exact k⟩)
theorem kk_kp' (u : 𝔐.N) : (Kk u → Kp u) ∧ (Kks u → Kps u) := by
  refine strong1 (R := fun u => (Kk u → Kp u) ∧ (Kks u → Kps u)) (by rdd [sig_kp.ap1, sig_kps.ap1, sig_kk.ap1, sig_kks.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact kp_seed
    obtain ⟨e, sh, a, b, c⟩ := (kk_iff.mp h).resolve_left u0
    exact kp_iff.mpr (.inr (.inr ⟨e, sh, (ih _ (t1_lt u0)).1 a, (ih _ (t2_lt u0)).1 b, (ih _ (t3_lt u0)).2 c⟩))
  · by_cases u0 : u = 0
    · rw [u0]; exact kps_nil
    obtain ⟨o, e, g, a, b⟩ := (kks_iff.mp h).resolve_left u0
    exact kps_iff.mpr (.inr ⟨o, e, g, (ih _ (ato_lt u0)).1 a, (ih _ (tl_lt u0)).2 b⟩)
/-- **K is a part of K⁺.** -/
theorem kk_kp (h : Kk u) : Kp u := (kk_kp' u).1 h

/-! ### The map to the trees -/

open Classical in
theorem ik_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧
    (∀ u, C u = if u = 0 then node 1 (atom 0) (atom 0) (atom 0) else if u = w0 then atom 1 else if u = w1 then atom (1 + 1) else if u = w2 then atom (1 + 1 + 1) else node (hd u) (C (t1 u)) (C (t2 u)) (L (t3 u))) ∧
    ∀ s, L s = if s = 0 then atom 0 else node 0 (C (ato s)) (atom 0) (L (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair
      (if u = 0 then node 1 (atom 0) (atom 0) (atom 0) else if u = w0 then atom 1 else if u = w1 then atom (1 + 1) else if u = w2 then atom (1 + 1 + 1) else node (hd u) (fst (ent s (t1 u))) (fst (ent s (t2 u))) (snd (ent s (t3 u))))
      (if u = 0 then atom 0 else node 0 (fst (ent s (ato u))) (atom 0) (snd (ent s (tl u))))) (by odd [OFn.sig, Fn.ato])
  refine ⟨fun u => fst (F u), fun u => snd (F u), by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, fst_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, snd_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (ato_lt u0), val _ (tl_lt u0)]
/-- **The tree of an expression.** -/
noncomputable def Ik (u : 𝔐.N) : 𝔐.N := ik_ex.choose u
/-- The tree of a sum. -/
noncomputable def Jk (s : 𝔐.N) : 𝔐.N := ik_ex.choose_spec.choose s
theorem fn_Ik : Fn fun v : Fin 1 → 𝔐.N => Ik (v 0) := ik_ex.choose_spec.choose_spec.1
theorem fn_Jk : Fn fun v : Fin 1 → 𝔐.N => Jk (v 0) := ik_ex.choose_spec.choose_spec.2.1
theorem Ik_eq (u : 𝔐.N) : Ik u = open Classical in if u = 0 then node 1 (atom 0) (atom 0) (atom 0) else if u = w0 then atom 1 else if u = w1 then atom (1 + 1) else if u = w2 then atom (1 + 1 + 1) else
    node (hd u) (Ik (t1 u)) (Ik (t2 u)) (Jk (t3 u)) := by rw [Ik, ik_ex.choose_spec.choose_spec.2.2.1]; rfl
theorem Ik_seed : Ik (0 : 𝔐.N) = node 1 (atom 0) (atom 0) (atom 0) := by rw [Ik_eq, if_pos rfl]
theorem Ik_ne (h : u ≠ 0) (k : ¬ Wm u) : Ik u = node (hd u) (Ik (t1 u)) (Ik (t2 u)) (Jk (t3 u)) := by
  rw [Ik_eq, if_neg h, if_neg fun e => k (.inl e), if_neg fun e => k (.inr (.inl e)), if_neg fun e => k (.inr (.inr e))]
theorem Ik_w0 : Ik (w0 : 𝔐.N) = atom 1 := by rw [Ik_eq, if_neg (wm_ne (.inl rfl)), if_pos rfl]
theorem Ik_w1 : Ik (w1 : 𝔐.N) = atom (1 + 1) := by rw [Ik_eq, if_neg (wm_ne (.inr (.inl rfl))), if_neg w_ne.1, if_pos rfl]
theorem Ik_w2 : Ik (w2 : 𝔐.N) = atom (1 + 1 + 1) := by rw [Ik_eq, if_neg (wm_ne (.inr (.inr rfl))), if_neg w_ne.2.1, if_neg w_ne.2.2, if_pos rfl]
/-- The tree of w₀, w₁, w₂ is an atom, not `atom 0`. -/
theorem Ik_wm (h : Wm u) : ∃ i, i ≠ 0 ∧ i < sig4 ∧ Ik u = atom i := by
  obtain ⟨-, l1, l2, l3⟩ := lt_sig4 (𝔐 := 𝔐)
  rcases h with rfl | rfl | rfl
  · exact ⟨_, one_ne, l1, Ik_w0⟩
  · exact ⟨_, two_ne.1, l2, Ik_w1⟩
  · exact ⟨_, three_ne.1, l3, Ik_w2⟩
/-- Only w₀, w₁, w₂ have an atom as tree, and different ones. -/
theorem Ik_atom (h : Ik u = atom i) : Wm u ∧ ∀ v, Ik v = atom i → v = u := by
  have only {u i : 𝔐.N} (h : Ik u = atom i) : Wm u := by
    by_contra k
    by_cases u0 : u = 0
    · rw [u0, Ik_seed] at h; exact node_ne_atom _ _ _ _ _ h
    · rw [Ik_ne u0 k] at h; exact node_ne_atom _ _ _ _ _ h
  refine ⟨only h, fun v hv => ?_⟩
  obtain ⟨c1, c2, c3⟩ := three_ne (𝔐 := 𝔐)
  rcases only h with rfl | rfl | rfl <;> rcases only hv with rfl | rfl | rfl <;> first | rfl | skip
  all_goals simp only [Ik_w0, Ik_w1, Ik_w2, atom_inj] at h hv; rw [← hv] at h
  · exact absurd h.symm two_ne.2
  · exact absurd h.symm c2
  · exact absurd h two_ne.2
  · exact absurd h.symm c3
  · exact absurd h c2
  · exact absurd h c3
theorem Jk_nil : Jk (0 : 𝔐.N) = atom 0 := by rw [Jk, ik_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem Jk_ne (h : s ≠ 0) : Jk s = node 0 (Ik (ato s)) (atom 0) (Jk (tl s)) := by rw [Jk, ik_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem Ik_a0 : ¬ Emb (Ik u) (atom 0 : 𝔐.N) := by
  rw [emb_atom]; intro h
  obtain ⟨i, i0, -, e⟩ := Ik_wm (Ik_atom h).1
  rw [e] at h; exact i0 (atom_inj.mp h)
theorem Jk_atom (h : s ≠ 0) : ¬ Emb (Jk s) (atom i) := by rw [emb_atom, Jk_ne h]; exact node_ne_atom _ _ _ _ _
/-- Only the seed goes into the tree of the seed. -/
theorem Ik_sd (h : Emb (Ik u) (node 1 (atom 0) (atom 0) (atom 0))) : u = 0 := by
  by_contra u0
  rcases emb_node.mp h with h | h | h | ⟨x, y, z, e, h, -⟩
  · exact Ik_a0 h
  · exact Ik_a0 h
  · exact Ik_a0 h
  · by_cases w : Wm u
    · obtain ⟨i, -, -, k⟩ := Ik_wm w
      rw [k] at e; exact atom_ne_node _ _ _ _ _ e
    · rw [Ik_ne u0 w] at e
      obtain ⟨-, rfl, -⟩ := node_inj.mp e; exact Ik_a0 h

/-! ### The map reflects the embedding -/

/-- The four statements for a second argument v: expression or sum on the left, expression or sum on the right. -/
def Rp (v u : 𝔐.N) : Prop := (Kp u → Kp v → Emb (Ik u) (Ik v) → cE u v ≠ .gt) ∧ (Kp u → Kps v → Emb (Ik u) (Jk v) → v ≠ 0 ∧ cE u (ato v) ≠ .gt) ∧
  (Kps u → Kp v → Emb (Jk u) (Ik v) → cC u (tm (v + 1) 0 0) ≠ .gt) ∧ (Kps u → Kps v → Emb (Jk u) (Jk v) → cC u v ≠ .gt)
theorem sig_rp : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rp (v 0) (v 1) := by
  unfold Rp tm; odd [ofn_cE.app2, ofn_cC.app2, sig_kp.ap1, sig_kps.ap1, sig_emb.ap2, fn_Ik.app1, fn_Jk.app1, Fn.ato]

theorem rp_step (ih : ∀ v', v' < v → ∀ u : 𝔐.N, Rp v' u) (u : 𝔐.N) : Rp v u := by
  refine ⟨fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_⟩
  · -- expression in expression
    by_cases u0 : u = 0
    · rw [u0]; exact seed_le _
    by_cases v0 : v = 0
    · rw [v0, Ik_seed] at h; exact absurd (Ik_sd h) u0
    by_cases wv : Wm v
    · obtain ⟨i, -, -, e⟩ := Ik_wm wv
      rw [e, emb_atom] at h
      rw [(Ik_atom e).2 u h, cE_refl]; simp
    obtain ⟨-, -, b1, b2, b3⟩ := ((kp_iff.mp hv).resolve_left v0).resolve_left wv
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    rw [Ik_ne v0 wv] at h
    rcases emb_node.mp h with h | h | h | ⟨x, y, z, e, h1, h2, h3⟩
    · exact cE_le ((ih _ (t1_lt v0) u).1 hu b1 h) (lt_le p1)
    · exact cE_le ((ih _ (t2_lt v0) u).1 hu b2 h) p2
    · obtain ⟨s0, k⟩ := (ih _ (t3_lt v0) u).2.1 hu b3 h
      exact cE_le k (ato_le_of s0 ((kps_iff.mp b3).resolve_left s0).1 p4)
    · by_cases wu : Wm u
      · obtain ⟨i, -, -, k⟩ := Ik_wm wu
        rw [k] at e; exact absurd e (atom_ne_node _ _ _ _ _)
      obtain ⟨-, -, a1, a2, a3⟩ := ((kp_iff.mp hu).resolve_left u0).resolve_left wu
      rw [Ik_ne u0 wu] at e
      obtain ⟨m, rfl, rfl, rfl⟩ := node_inj.mp e
      exact mv_mono u0 v0 m.le ((ih _ (t1_lt v0) _).1 a1 b1 h1) ((ih _ (t2_lt v0) _).1 a2 b2 h2) ((ih _ (t3_lt v0) _).2.2.2 a3 b3 h3)
  · -- expression in sum
    by_cases v0 : v = 0
    · rw [v0, Jk_nil] at h; exact absurd h Ik_a0
    refine ⟨v0, ?_⟩
    obtain ⟨o, -, g1, b1, b2⟩ := (kps_iff.mp hv).resolve_left v0
    rw [Jk_ne v0] at h
    rcases emb_node.mp h with k | k | k | ⟨x, y, z, e, -, k, -⟩
    · exact (ih _ (ato_lt v0) u).1 hu b1 k
    · exact absurd k Ik_a0
    · obtain ⟨c0, k⟩ := (ih _ (tl_lt v0) u).2.1 hu b2 k
      have := ST_atom (g1.resolve_left c0)
      rw [cA_ne ((kps_iff.mp b2).resolve_left c0).1 o] at this
      exact cE_le k this
    · by_cases u0 : u = 0
      · rw [u0]; exact seed_le _
      by_cases wu : Wm u
      · obtain ⟨i, -, -, k⟩ := Ik_wm wu
        rw [k] at e; exact absurd e (atom_ne_node _ _ _ _ _)
      rw [Ik_ne u0 wu] at e
      obtain ⟨-, -, rfl, -⟩ := node_inj.mp e
      exact absurd k Ik_a0
  · -- sum in expression
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, Ik_seed, Jk_ne u0] at h
      rcases root h with (h | h | h) | ⟨h, -⟩
      · exact absurd h (by rw [← Jk_ne u0]; exact Jk_atom u0)
      · exact absurd h (by rw [← Jk_ne u0]; exact Jk_atom u0)
      · exact absurd h (by rw [← Jk_ne u0]; exact Jk_atom u0)
      · exact absurd h one_ne.symm
    by_cases wv : Wm v
    · obtain ⟨i, -, -, e⟩ := Ik_wm wv
      rw [e] at h; exact absurd h (Jk_atom u0)
    obtain ⟨o, -, -, a1, a2⟩ := (kps_iff.mp hu).resolve_left u0
    obtain ⟨-, -, b1, b2, b3⟩ := ((kp_iff.mp hv).resolve_left v0).resolve_left wv
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    have e := Jk_ne u0
    rw [e, Ik_ne v0 wv] at h
    rcases root h with (h | h | h) | ⟨-, h, -, -⟩
    · rw [← e] at h; exact cC_trans ((ih _ (t1_lt v0) u).2.2.1 hu b1 h) (one_mono (lt_le p1))
    · rw [← e] at h; exact cC_trans ((ih _ (t2_lt v0) u).2.2.1 hu b2 h) (one_mono p2)
    · rw [← e] at h; exact cC_trans ((ih _ (t3_lt v0) u).2.2.2 hu b3 h) p4
    · have l := (cE_T3 _ (t1 v) _).2.2.1 ((ih _ (t1_lt v0) _).1 a1 b1 h) p1
      rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA, if_neg o, op_tm, if_neg (succ_ne_zero _), ato_tm, pd_succ, l]; simp
  · -- sum in sum
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, Jk_nil] at h; exact absurd h (Jk_atom u0)
    obtain ⟨o, d, -, a1, a2⟩ := (kps_iff.mp hu).resolve_left u0
    obtain ⟨o', d', -, b1, b2⟩ := (kps_iff.mp hv).resolve_left v0
    have x : xp u = 0 := by rw [d, xp_tm]
    have x' : xp v = 0 := by rw [d', xp_tm]
    have e := Jk_ne u0
    rw [e, Jk_ne v0] at h
    rcases root h with (h | h | h) | ⟨-, h1, -, h3⟩
    · rw [← e] at h; exact cC_trans ((ih _ (ato_lt v0) u).2.2.1 hu b1 h) (one_le_sum v0 o')
    · rw [← e] at h; exact absurd h (Jk_atom u0)
    · rw [← e] at h; exact cC_trans ((ih _ (tl_lt v0) u).2.2.2 hu b2 h) (by rw [tl_lt_self (kps_go hv) v0]; simp)
    · rw [cC_ne u0 v0, ST_eq, cA_ne o o', x, x', cN_refl]
      exact sel_ne (sel_ne ((ih _ (ato_lt v0) _).1 a1 b1 h1) fun _ => by simp) fun _ => (ih _ (tl_lt v0) _).2.2.2 a2 b2 h3
theorem rp_all (v u : 𝔐.N) : Rp v u := strong2 (R := fun v u => Rp v u) sig_rp (fun _ ih u => rp_step ih u) v u
/-- **If the tree of u is embedded in the tree of v, then u ≤ v.** -/
theorem Ik_refl (hu : Kp u) (hv : Kp v) (h : Emb (Ik u) (Ik v)) : cE u v ≠ .gt := (rp_all v u).1 hu hv h

/-! ### The values are trees over Σ -/

theorem tr_Ik' (u : 𝔐.N) : (Kp u → Tr sig4 sig4 (Ik u)) ∧ (Kps u → Tr sig4 sig4 (Jk u)) := by
  obtain ⟨l0, l1, -, -⟩ := lt_sig4 (𝔐 := 𝔐)
  refine strong1 (R := fun u => (Kp u → Tr sig4 sig4 (Ik u)) ∧ (Kps u → Tr sig4 sig4 (Jk u))) (by rdd [sig_kp.ap1, sig_kps.ap1, (sig_tr (P := sig4) (Q := sig4)).ap1, fn_Ik.app1, fn_Jk.app1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0, Ik_seed]; exact tr_node.mpr ⟨l1, tr_atom.mpr l0, tr_atom.mpr l0, tr_atom.mpr l0⟩
    by_cases wu : Wm u
    · obtain ⟨i, -, l, e⟩ := Ik_wm wu
      rw [e]; exact tr_atom.mpr l
    obtain ⟨-, m, a, b, c⟩ := ((kp_iff.mp h).resolve_left u0).resolve_left wu
    rw [Ik_ne u0 wu]; exact tr_node.mpr ⟨m, (ih _ (t1_lt u0)).1 a, (ih _ (t2_lt u0)).1 b, (ih _ (t3_lt u0)).2 c⟩
  · by_cases u0 : u = 0
    · rw [u0, Jk_nil]; exact tr_atom.mpr l0
    obtain ⟨-, -, -, a, b⟩ := (kps_iff.mp h).resolve_left u0
    rw [Jk_ne u0]; exact tr_node.mpr ⟨l0, (ih _ (ato_lt u0)).1 a, tr_atom.mpr l0, (ih _ (tl_lt u0)).2 b⟩

/-- **If each sequence of trees over Σ has a good pair, then no sequence in K⁺ descends**, in every model of RCA₀. -/
theorem kp_of_kt (w : KT 𝔐 sig4 sig4) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Kp (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := by
  rintro ⟨F, f, m, d⟩
  obtain ⟨G, h, e⟩ := Uni.comp_fun f fn_Ik
  obtain ⟨i, j, l, k⟩ := w G h fun n => by rw [e]; exact (tr_Ik' _).1 (m _)
  rw [e, e] at k
  have down (m : 𝔐.N) : cE (f.val (i + m + 1)) (f.val i) = .lt := by
    refine strong1 (R := fun m => cE (f.val (i + m + 1)) (f.val i) = .lt) ((ofn_cE.app2 ((Wob.fn_val f).app1 (.add (.add (.const _) (.var 0)) (.const 1))) (.const _)).sig .lt) (fun m ih => ?_) m
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · rw [RCA0.add_zero]; exact d i
    · have := ih m (lt_succ_self m)
      rw [← _root_.add_assoc]
      exact cE_lt_trans (d _) this
  obtain ⟨p, rfl⟩ : ∃ m, j = i + m + 1 := by
    obtain ⟨m, hm⟩ := (le_iff_exists_add).mp l.le
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · rw [hm, RCA0.add_zero] at l; exact absurd l (lt_irrefl _)
    · exact ⟨m, by rw [hm, _root_.add_assoc]⟩
  refine Ik_refl (m _) (m _) k ?_
  rw [cE_swap, down p]; rfl

/-! ### K⁺ as one class with a mark for expressions and sums -/

/-- 0 for expressions, 1 for sums. -/
def Hz (k x : 𝔐.N) : Prop := (k = 0 ∧ Kp x) ∨ (k = 1 ∧ Kps x)
theorem sig_hz : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Hz (v 0) (v 1) := by unfold Hz; rdd [sig_kp.ap1, sig_kps.ap1]
/-- One step of the recursion. -/
def HzStep (R : 𝔐.N → 𝔐.N → Prop) (k x : 𝔐.N) : Prop :=
  (k = 0 ∧ (x = 0 ∨ (x = w0 ∨ x = w1 ∨ x = w2) ∨ x = mv (hd x) (t1 x) (t2 x) (t3 x) ∧ hd x < sig4 ∧ R 0 (t1 x) ∧ R 0 (t2 x) ∧ R 1 (t3 x))) ∨
  (k = 1 ∧ (x = 0 ∨ ¬ op x = 0 ∧ x = tm (op x) 0 (tl x) ∧ (tl x = 0 ∨ ¬ ST cE (tl x) x = .gt) ∧ R 0 (ato x) ∧ R 1 (tl x)))
theorem hz_iff {k x : 𝔐.N} : Hz k x ↔ HzStep Hz k x := by
  have a (y : 𝔐.N) : Hz 0 y ↔ Kp y := by simp [Hz, one_ne.symm]
  have b (y : 𝔐.N) : Hz 1 y ↔ Kps y := by simp [Hz, one_ne]
  rw [HzStep, a, a, a, b, b, show (hd x < sig4) = Shk x from rfl, show (x = w0 ∨ x = w1 ∨ x = w2) = Wm x from rfl]
  exact or_congr (and_congr_right fun _ => kp_iff) (and_congr_right fun _ => kps_iff)
end LogicUnity.CrossRepo.WeakBase.Ktp

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn Ksw Swo Ktp

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open Classical in
def dHzK : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Hz (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R k x => HzStep R k x) (by unfold HzStep w0 w1 w2 sig4; dfr [DfF.mv, DfF.tm, DfF.op, DfF.ato, DfO.app2 dST, DfO.app2 dcE]) (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_hz) (fun _ _ _ _ => hz_iff) fun 𝔐 _ R R' k x h => by
    by_cases e : x = 0
    · simp [HzStep, e]
    · rw [HzStep, HzStep, h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (ato_lt e), h _ _ (tl_lt e)]
def dKp : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Kp (v 0 : 𝔐.N) :=
  (Df.ap2 (P := fun 𝔐 _ k x => Hz k x) dHzK .zero (.var 0)).cast fun 𝔐 _ v _ => by simp [Hz, one_ne.symm]
def dKpLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => cE (v 0 : 𝔐.N) (v 1) = .lt := by dfr [DfO.app2 dcE]
/-- No sequence in K⁺ descends. -/
def dKpN : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Kp (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt :=
  .noDesc (P := fun _ _ u => Kp u) (E := fun _ _ u v => cE u v = .lt) dKp dKpLt
/-- **No sequence in the system K⁺ descends**, as a sentence. -/
def kpSent : Sentence := dKpN.φ
/-- **What `kpSent` says in a model of RCA₀.** -/
theorem tru_kpSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 kpSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Kp (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := dKpN.tru_iff 𝔐
/-- **RCA₀ derives: if no sequence in K⁺ descends, then none in K.** -/
theorem kp_kk_prv : Prv RCA (kpSent ⟹ kkSent) := prv_imp dKpN dKkN fun 𝔐 _ w => fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => kk_kp (a n), b⟩
/-- **RCA₀ derives: Kruskal's theorem for the trees over Σ implies that no sequence in K⁺ descends.** -/
theorem kt_kp_prv : Prv RCA (ktSent ⟹ kpSent) := prv_imp dKt dKpN fun 𝔐 _ w => kp_of_kt w
end
end LogicUnity.CrossRepo.WeakBase.Uni
