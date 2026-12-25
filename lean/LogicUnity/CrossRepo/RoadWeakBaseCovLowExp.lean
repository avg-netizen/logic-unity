import LogicUnity.CrossRepo.RoadWeakBaseCovLowLab
import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysDef

/-!
# WEAK BASE, a well-order below the covering, part 4: the expressions below φ(ω,0) as exponents, in every model of RCA₀

* `Sd s`: a sum of seeds. `Nq N`: N is the seed or ⟨0;0,0;s⟩ with a sum s of seeds, that is, one of the expressions that stand for the numbers.
* **`El u`**: u is in M_ℓ and below ℓ; `Els s`: s is a sum of such atoms. `el_iff`: then u is the seed or ⟨0;0,N;s⟩ with `Nq N` and `Els s`.
* `cm N`: the comb for the number N. `cm_refl`: it reflects the order.
* `Re u`, `Su s`: the terms of an expression and of a sum: the seed ↦ o; ⟨0;0,N;s⟩ ↦ v_(cm N)(Su s); the empty sum ↦ o; a sum with first atom a and rest r ↦ p(v₂(Re a), Su r).
* **`Re_refl`** (Lemma 7 of the paper proof): if Re u is embedded in Re v, with exchange in p, then u ≤ v. `lab_refl`: so the labels ω^(a+1) of these exponents reflect the order.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE.Clo
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b r s t u v w n m p q c d N X Y : 𝔐.N}
open RCA0 Ktc Skl WoK
open Ksw (Exm sig_exm exm_nn exm_atom exm_in emb_exm)
open Swo (nx_cc seed_le cE_le lt_le)
open Cml (Ml Mls ml_iff mls_iff mls_go sig_ml sig_mls ell ml_seed mls_nil)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Numbers -/

open Classical in
theorem sd_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ s, F s = if s = 0 then 1 else if op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ ato s = 0 ∧ F (tl s) = 1 then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => if u = 0 then 1 else if op u ≠ 0 ∧ u = tm (op u) 0 (tl u) ∧ ato u = 0 ∧ ent s (tl u) = 1 then 1 else 0) (by simp only [ne_eq, tm]; tdd [Fn.op, Fn.ato])
  refine ⟨F, hF, fun u => ?_⟩
  obtain ⟨s, h, val⟩ := e u
  rw [h]
  by_cases u0 : u = 0
  · rw [if_pos u0, if_pos u0]
  · rw [val _ (tl_lt u0)]
/-- **A sum of seeds.** -/
def Sd (s : 𝔐.N) : Prop := sd_ex.choose s = 1
theorem sig_sd : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Sd (v 0) := by unfold Sd; rdd [(sd_ex (𝔐 := 𝔐)).choose_spec.1.app1]
theorem sd_iff : Sd s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ ato s = 0 ∧ Sd (tl s) := by
  have h1 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
  unfold Sd; rw [sd_ex.choose_spec.2 s]
  split_ifs with a b
  · exact iff_of_true rfl (.inl a)
  · exact iff_of_true rfl (.inr b)
  · exact iff_of_false h1 (not_or.mpr ⟨a, b⟩)
/-- The next comb. -/
def nd (c : 𝔐.N) : 𝔐.N := node 0 (atom 0) c (atom 0)
theorem tw_nd : (tw : 𝔐.N) = nd (atom 0) := rfl
open Classical in
theorem cl_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ s, F s = if s = 0 then nd tw else nd (F (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => if u = 0 then nd tw else nd (ent s (tl u))) (by unfold nd tw; tdd)
  refine ⟨F, hF, fun u => ?_⟩
  obtain ⟨s, h, val⟩ := e u
  rw [h]; split_ifs with u0
  · rfl
  · rw [val _ (tl_lt u0)]
/-- The comb of a sum. -/
noncomputable def cl (s : 𝔐.N) : 𝔐.N := cl_ex.choose s
theorem fn_cl : Fn fun v : Fin 1 → 𝔐.N => cl (v 0) := cl_ex.choose_spec.1
theorem cl_nil : cl (0 : 𝔐.N) = nd tw := by rw [cl, cl_ex.choose_spec.2, if_pos rfl]
theorem cl_ne (h : s ≠ 0) : cl s = nd (cl (tl s)) := by rw [cl, cl_ex.choose_spec.2, if_neg h]; rfl
open Classical in
/-- **The comb of a number.** -/
noncomputable def cm (N : 𝔐.N) : 𝔐.N := if N = 0 then cl 0 else nd (cl (t3 N))
theorem fn_cm : Fn fun v : Fin 1 → 𝔐.N => cm (v 0) := by unfold cm nd; tdd [fn_cl.app1]
theorem cb_nd (h : Cb c) : Cb (nd c) := by
  have e : tow (nd c) = Kl L0 (tow c) := by
    rcases tow_cases (nd c) with ⟨-, e⟩ | e
    · rw [e, nd, t2_node]
    · rw [tow, tow_ex.choose_spec.2, nd, t2_node, if_pos rfl]; rfl
  exact ⟨by rw [e, tb_Kl, if_neg (tow_ne c), h.1]; rfl, node_ne_atom _ _ _ _ _⟩
theorem cb_tw : Cb (tw : 𝔐.N) := by
  have e0 : tow (atom 0 : 𝔐.N) = Kl L0 L0 := by rw [tow, tow_ex.choose_spec.2, if_neg (atom_ne_node _ _ _ _ _)]
  have e : tow (tw : 𝔐.N) = Kl L0 (Kl L0 L0) := by
    have : tow (tw : 𝔐.N) = Kl L0 (tow (atom 0)) := by rw [tow, tow_ex.choose_spec.2, tw, t2_node, if_pos rfl]; rfl
    rw [this, e0]
  exact ⟨by rw [e, tb_Kl, if_neg Kl_ne, tb_Kl, if_pos rfl]; rfl, node_ne_atom _ _ _ _ _⟩
theorem cb_cl (s : 𝔐.N) : Cb (cl s) := by
  refine strong1 (R := fun s => Cb (cl s)) (by rdd [sig_cb.ap1, fn_cl.app1]) (fun s ih => ?_) s
  by_cases s0 : s = 0
  · rw [s0, cl_nil]; exact cb_nd cb_tw
  · rw [cl_ne s0]; exact cb_nd (ih _ (tl_lt s0))
theorem cb_cm (N : 𝔐.N) : Cb (cm N) := by unfold cm; split_ifs; exacts [cb_cl _, cb_nd (cb_cl _)]

theorem xat {j a b e i : 𝔐.N} : ¬ Exm (node j a b e) (atom i) := fun k => node_ne_atom _ _ _ _ _ (exm_atom.mp k)
/-- A comb goes into the next one through its rest, or rest into rest. -/
theorem nd_nd (hc : Cb c) (h : Exm (nd c) (nd d)) : Exm (nd c) d ∨ Exm c d := by
  obtain ⟨c', e⟩ := cb_node hc
  have na {i : 𝔐.N} : ¬ Exm c (atom i) := by rw [e]; exact xat
  rcases exm_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩
  exacts [absurd h xat, .inl h, absurd h xat, .inr h, absurd h na]
/-- What does not go into a comb: a v, and a b₀ over a v. -/
def Nc (d : 𝔐.N) : Prop := (∀ a b e, ¬ Exm (node 1 a b e) d) ∧ ∀ a b e y z, ¬ Exm (node 0 (node 1 a b e) y z) d
theorem nc_nd (h : Nc d) : Nc (nd d) := by
  refine ⟨fun a b e k => ?_, fun a b e y z k => ?_⟩
  · rcases exm_nn.mp k with (k | k | k) | ⟨k, -⟩ | ⟨k, -⟩
    exacts [xat k, h.1 _ _ _ k, xat k, one_ne k, one_ne k]
  · rcases exm_nn.mp k with (k | k | k) | ⟨-, k, -⟩ | ⟨-, -, k, -⟩
    exacts [xat k, h.2 _ _ _ _ _ k, xat k, xat k, h.1 _ _ _ k]
theorem nc_tw : Nc (tw : 𝔐.N) := nc_nd (d := (atom 0 : 𝔐.N)) ⟨fun _ _ _ => xat, fun _ _ _ _ _ => xat⟩
theorem nc_cl (c : 𝔐.N) : Nc (cl c) := by
  -- the parameters are packed, so that the induction is over a bounded statement
  have K : ∀ c p q : 𝔐.N, ¬ Exm (node 1 (fst p) (fst (snd p)) (snd (snd p))) (cl c) ∧ ¬ Exm (node 0 (node 1 (fst p) (fst (snd p)) (snd (snd p))) (fst q) (snd q)) (cl c) := by
    refine strong3 (R := fun c p q => ¬ Exm (node 1 (fst p) (fst (snd p)) (snd (snd p))) (cl c) ∧ ¬ Exm (node 0 (node 1 (fst p) (fst (snd p)) (snd (snd p))) (fst q) (snd q)) (cl c)) (by tdd [sig_exm.ap2, fn_cl.app1]) fun c ih p q => ?_
    by_cases c0 : c = 0
    · rw [c0, cl_nil]; exact ⟨(nc_nd nc_tw).1 _ _ _, (nc_nd nc_tw).2 _ _ _ _ _⟩
    · have I : Nc (cl (tl c)) := ⟨fun a b e => by have := (ih _ (tl_lt c0) (pair a (pair b e)) 0).1; simpa only [fst_pair, snd_pair] using this,
        fun a b e y z => by have := (ih _ (tl_lt c0) (pair a (pair b e)) (pair y z)).2; simpa only [fst_pair, snd_pair] using this⟩
      rw [cl_ne c0]; exact ⟨(nc_nd I).1 _ _ _, (nc_nd I).2 _ _ _ _ _⟩
  exact ⟨fun a b e => by have := (K c (pair a (pair b e)) 0).1; simpa only [fst_pair, snd_pair] using this,
    fun a b e y z => by have := (K c (pair a (pair b e)) (pair y z)).2; simpa only [fst_pair, snd_pair] using this⟩
theorem nc_cm (N : 𝔐.N) : Nc (cm N) := by unfold cm; split_ifs; exacts [nc_cl _, nc_nd (nc_cl _)]
/-- The combs of numbers are longer than the first comb. -/
theorem nd_tw (hc : Cb c) : ¬ Exm (nd c) tw := fun k => by
  obtain ⟨c', e⟩ := cb_node hc
  rcases nd_nd hc k with k | k
  · exact xat k
  · rw [e] at k; exact xat k
theorem cl_nd (s : 𝔐.N) : ∃ c, Cb c ∧ cl s = nd c := by
  by_cases s0 : s = 0
  · exact ⟨tw, cb_tw, by rw [s0, cl_nil]⟩
  · exact ⟨_, cb_cl _, cl_ne s0⟩
theorem cl_tw (s : 𝔐.N) : ¬ Exm (cl s) tw := by obtain ⟨c, hc, e⟩ := cl_nd s; rw [e]; exact nd_tw hc
theorem cm_tw (N : 𝔐.N) : ¬ Exm (cm N) tw := by unfold cm; split_ifs; exacts [cl_tw _, nd_tw (cb_cl _)]

/-- A sum of seeds is sorted. -/
theorem sd_go (h : Sd s) : Go s := by
  refine strong1 (R := fun s => Sd s → Go s) (by rdd [sig_sd.ap1, sig_go.ap1]) (fun s ih h => ?_) s h
  by_cases s0 : s = 0
  · rw [s0]; exact go_nil
  obtain ⟨o, e, a, b⟩ := (sd_iff.mp h).resolve_left s0
  have g := ih _ (tl_lt s0) b
  have x : xp s = 0 := by rw [e, xp_tm]
  refine go_iff.mpr (.inr ⟨by rw [x]; exact e, by rw [x]; exact nf_iff.mpr (.inl rfl), ?_, g⟩)
  by_cases t0 : tl s = 0
  · exact .inl t0
  · obtain ⟨o', e', a', -⟩ := (sd_iff.mp b).resolve_left t0
    refine .inr ?_
    rw [ST_eq, cA_ne o' o, a, a', cE_refl, x, show xp (tl s) = 0 by rw [e', xp_tm], cN_refl]
    simp
theorem cl_refl (s' s : 𝔐.N) : Sd s → Sd s' → (Exm (cl s) (cl s') → cC s s' ≠ .gt) ∧ (Exm (nd (cl s)) (cl s') → cC s s' ≠ .gt) := by
  refine strong2 (R := fun s' s => Sd s → Sd s' → (Exm (cl s) (cl s') → cC s s' ≠ .gt) ∧ (Exm (nd (cl s)) (cl s') → cC s s' ≠ .gt)) (by unfold nd; simp only [ne_eq]; odd [OFn.sig, ofn_cC.app2, sig_sd.ap1, sig_exm.ap2, fn_cl.app1]) (fun s' ih s h h' => ?_) s' s
  by_cases s0' : s' = 0
  · have no : ¬ Exm (nd (cl s)) (cl s') := fun k => by
      rw [s0', cl_nil] at k
      rcases nd_nd (cb_cl _) k with k | k
      exacts [nd_tw (cb_cl _) k, cl_tw _ k]
    refine ⟨fun k => ?_, fun k => absurd k no⟩
    by_cases s0 : s = 0
    · rw [s0]; exact cC_zero_le _
    · rw [s0', cl_nil, cl_ne s0] at k
      rcases nd_nd (cb_cl _) k with k | k
      exacts [absurd k (nd_tw (cb_cl _)), absurd k (cl_tw _)]
  obtain ⟨o', e', a', b'⟩ := (sd_iff.mp h').resolve_left s0'
  have tls : cC (tl s') s' ≠ .gt := by rw [tl_lt_self (sd_go h') s0']; simp
  have I := fun s h => ih _ (tl_lt s0') s h b'
  refine ⟨fun k => ?_, fun k => ?_⟩
  · by_cases s0 : s = 0
    · rw [s0]; exact cC_zero_le _
    obtain ⟨o, e, a, b⟩ := (sd_iff.mp h).resolve_left s0
    rw [cl_ne s0, cl_ne s0'] at k
    rcases nd_nd (cb_cl _) k with k | k
    · rw [← cl_ne s0] at k; exact cC_trans ((I s h).1 k) tls
    · have := (I _ b).1 k
      rw [cC_ne s0 s0', ST_eq, cA_ne o o', a, a', cE_refl, show xp s = 0 by rw [e, xp_tm], show xp s' = 0 by rw [e', xp_tm], cN_refl]
      exact this
  · rw [cl_ne s0'] at k
    rcases nd_nd (cb_cl _) k with k | k
    exacts [cC_trans ((I s h).2 k) tls, cC_trans ((I s h).1 k) tls]

/-- **N stands for a number**: the seed, or ⟨0;0,0;s⟩ with a sum s of seeds. -/
def Nq (N : 𝔐.N) : Prop := N = 0 ∨ N = mv 0 0 0 (t3 N) ∧ Sd (t3 N)
theorem sig_nq : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Nq (v 0) := by unfold Nq; tdd [sig_sd.ap1, Fn.mv]
/-- **The combs reflect the order of the numbers.** -/
theorem cm_refl {N' : 𝔐.N} (h : Nq N) (h' : Nq N') (k : Exm (cm N) (cm N')) : cE N N' ≠ .gt := by
  by_cases n0 : N = 0
  · rw [n0]; exact seed_le _
  obtain ⟨e, a⟩ := h.resolve_left n0
  rw [cm, if_neg n0] at k
  by_cases n0' : N' = 0
  · rw [cm, if_pos n0', cl_nil] at k
    rcases nd_nd (cb_cl _) k with k | k
    exacts [absurd k (nd_tw (cb_cl _)), absurd k (cl_tw _)]
  obtain ⟨e', a'⟩ := h'.resolve_left n0'
  rw [cm, if_neg n0'] at k
  have K : cC (t3 N) (t3 N') ≠ .gt := by
    rcases nd_nd (cb_cl _) k with k | k
    exacts [(cl_refl _ _ a a').2 k, (cl_refl _ _ a a').1 k]
  rw [e, e']; exact mv_mono (mv_ne _ _ _ _) (mv_ne _ _ _ _) (by rw [hd_mv, hd_mv]) (by rw [t1_mv]; exact seed_le _) (by rw [t2_mv]; exact seed_le _) (by rw [t3_mv, t3_mv]; exact K)

/-! ### The expressions below ℓ -/

theorem le_tr (h : cE x y ≠ .gt) (k : cE y z ≠ .gt) : cE x z ≠ .gt := (cE_T3 x y z).1 h k
/-- The cases of u < v. -/
theorem low (u0 : u ≠ 0) (v0 : v ≠ 0) (h : cE u v = .lt) : s1 v u = .gt ∨ hd u < hd v ∨ hd u = hd v ∧ (cE (t1 u) (t1 v) = .lt ∨ cE (t1 u) (t1 v) = .eq ∧ (cE (t2 u) (t2 v) = .lt ∨ cE (t2 u) (t2 v) = .eq ∧ cC (t3 u) (t3 v) = .lt)) := by
  by_contra c
  push Not at c
  obtain ⟨a, b, d⟩ := c
  have M := (scan_mono v u).2 a
  rw [cE_ne u0 v0, if_neg (not_lt.mpr b)] at h
  split_ifs at h with n
  · revert h a; cases s1 v u <;> simp
  · obtain ⟨d1, d2⟩ := d (le_antisymm (not_lt.mp n) b)
    revert h d1 d2 M
    cases cE (t1 u) (t1 v) <;> (try simp only [sel_lt, sel_eq, sel_gt]) <;> cases cE (t2 u) (t2 v) <;> (try simp only [sel_lt, sel_eq, sel_gt]) <;>
      cases s2 v u <;> cases s3 v u <;> cases cC (t3 u) (t3 v) <;> simp
theorem lt0 : ¬ cE u 0 = .lt := fun h => by have := seed_le u; rw [cE_swap, h] at this; exact this rfl
theorem cC_lt0 : ¬ cC s 0 = .lt := fun h => by have := cC_zero_le s; rw [cC_swap, h] at this; exact this rfl
theorem seed_ge (u0 : u ≠ 0) : cE 0 u = .lt := by rw [cE_def]; simp [SE, u0]
/-- Nothing but the seed is below ⟨0;0,0;[]⟩. -/
theorem lt_one (h : cE u (mv 0 0 0 0) = .lt) : u = 0 := by
  by_contra u0
  rcases low u0 (mv_ne _ _ _ _) h with h | h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩
  · obtain ⟨y, t, p, k⟩ := s1_gt.mp h
    have : y = 0 := by
      rcases p with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      exacts [by rw [e, t1_mv], by rw [e, t2_mv], absurd (t3_mv _ _ _ _) e]
    rw [this, seed_ge u0] at k; cases k
  · rw [hd_mv] at h; exact absurd h (_root_.not_lt_zero (a := hd u))
  · rw [t1_mv] at h; exact lt0 h
  · rw [t2_mv] at h; exact lt0 h
  · rw [t3_mv] at h; exact cC_lt0 h
/-- The parts of a sum in M_ℓ. -/
theorem mls_ne (h : Mls s) (s0 : s ≠ 0) : op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ Ml (ato s) ∧ Mls (tl s) := (mls_iff.mp h).resolve_left s0
theorem sd_of (h : Mls s) (k : cC s (tm (mv 0 0 0 0 + 1) 0 0) = .lt) : Sd s := by
  refine strong1 (R := fun s => Mls s → cC s (tm (mv 0 0 0 0 + 1) 0 0) = .lt → Sd s) (by unfold tm; odd [OFn.sig, ofn_cC.app2, sig_mls.ap1, sig_sd.ap1]) (fun s ih h k => ?_) s h k
  by_cases s0 : s = 0
  · exact sd_iff.mpr (.inl s0)
  obtain ⟨o, e, -, -, b⟩ := mls_ne h s0
  refine sd_iff.mpr (.inr ⟨o, e, ?_, ih _ (tl_lt s0) b ?_⟩)
  · rw [cC_ne s0 (tm_ne _ _ _), ST_eq, cA_ne o (by rw [op_tm]; exact succ_ne_zero _), ato_tm, pd_succ, tl_tm, show xp s = 0 by rw [e, xp_tm], xp_tm, cN_refl] at k
    refine lt_one (u := ato s) ?_
    revert k
    cases cE (ato s) (mv 0 0 0 0) <;> simp only [sel_lt, sel_eq, sel_gt]
    · simp
    · intro k; exact absurd k cC_lt0
    · simp
  · exact (cC_T3 _ s _).2.1 (tl_lt_self (mls_go h) s0) (by rw [k]; simp)
/-- **In M_ℓ, what is below Ω stands for a number.** -/
theorem nq_of (h : Ml u) (k : cE u Cml.Om = .lt) : Nq u := by
  by_cases u0 : u = 0
  · exact .inl u0
  obtain ⟨e, -, -, -, hs⟩ := (ml_iff.mp h).resolve_left u0
  rcases low u0 (mv_ne _ _ _ _) k with h | h | ⟨a, h | ⟨b, h | ⟨c, h⟩⟩⟩
  · obtain ⟨y, t, p, k⟩ := s1_gt.mp h
    have : y = 0 ∨ y = mv 0 0 0 0 ∧ t = .eq := by
      rcases p with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -, -, e'⟩
      · exact .inl (by rw [e, t1_mv])
      · exact .inl (by rw [e, t2_mv])
      · rw [t3_mv, ato_tm, pd_succ] at e
        rw [t3_mv, xp_tm, tl_tm] at e'
        exact .inr ⟨e, (e'.resolve_right fun h => h.1 ⟨rfl, rfl⟩).2⟩
    rcases this with y0 | ⟨y1, rfl⟩
    · rw [y0, seed_ge u0] at k; cases k
    · exact .inl (lt_one (by rw [cE_swap, ← y1]; revert k; cases cE y u <;> simp))
  · rw [hd_mv] at h; exact absurd h (_root_.not_lt_zero (a := hd u))
  · rw [t1_mv] at h; exact absurd h lt0
  · rw [t2_mv] at h; exact absurd h lt0
  · rw [hd_mv] at a; rw [t1_mv] at b; rw [t2_mv] at c; rw [t3_mv] at h
    have z {x : 𝔐.N} (h : cE x 0 = .eq) : x = 0 := by by_contra x0; rw [cE_swap, seed_ge x0] at h; cases h
    refine .inr ⟨?_, sd_of hs h⟩
    conv_lhs => rw [e, a, z b, z c]

/-- **u is in M_ℓ and below ℓ.** -/
def El (u : 𝔐.N) : Prop := Ml u ∧ cE u ell = .lt
/-- s is a sum in M_ℓ, its atoms are below ℓ. -/
def Els (s : 𝔐.N) : Prop := Mls s ∧ (s = 0 ∨ cE (ato s) ell = .lt)
theorem sig_el : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => El (v 0) := by unfold El; odd [OFn.sig, ofn_cE.app2, sig_ml.ap1]
theorem sig_els : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Els (v 0) := by unfold Els; odd [OFn.sig, ofn_cE.app2, sig_mls.ap1, Fn.ato]
theorem el_nil : Els (0 : 𝔐.N) := ⟨mls_nil, .inl rfl⟩
/-- The atoms of the sum of u are at most u. -/
theorem ato_le (u0 : u ≠ 0) (h : Mls (t3 u)) (s0 : t3 u ≠ 0) : cE (ato (t3 u)) u ≠ .gt := ato_le_of s0 (mls_ne h s0).1 (parts u0).2.2.2
/-- **The expressions of M_ℓ below ℓ**: the seed and the ⟨0;0,N;s⟩, where N stands for a number and s is a sum of such expressions. -/
theorem el_ne (h : El u) (u0 : u ≠ 0) : u = mv 0 0 (t2 u) (t3 u) ∧ Nq (t2 u) ∧ Els (t3 u) := by
  obtain ⟨hu, l⟩ := h
  obtain ⟨e, -, -, h2, hs⟩ := (ml_iff.mp hu).resolve_left u0
  have hs' : Els (t3 u) := ⟨hs, or_iff_not_imp_left.mpr fun s0 => (cE_T3 _ u _).2.2.1 (ato_le u0 hs s0) l⟩
  have z {x : 𝔐.N} (h : cE x 0 = .eq) : x = 0 := by by_contra x0; rw [cE_swap, seed_ge x0] at h; cases h
  rcases low u0 (mv_ne _ _ _ _) l with h | h | ⟨a, h | ⟨b, h | ⟨c, h⟩⟩⟩
  · obtain ⟨y, t, p, k⟩ := s1_gt.mp h
    have : y = 0 ∨ y = Cml.Om ∧ t = .eq := by
      rcases p with ⟨e, -⟩ | ⟨e, e'⟩ | ⟨-, e, -⟩
      · exact .inl (by rw [e, t1_mv])
      · rw [t2_mv] at e; rw [t3_mv] at e'
        exact .inr ⟨e, (e'.resolve_right fun h => h.1 rfl).2⟩
      · exact absurd (by rw [t3_mv]) e
    rcases this with y0 | ⟨y1, rfl⟩
    · rw [y0, seed_ge u0] at k; cases k
    · have q := (nq_of hu (by rw [cE_swap, ← y1]; revert k; cases cE y u <;> simp)).resolve_left u0
      have q2 : t2 u = 0 := by rw [q.1, t2_mv]
      exact ⟨by rw [q2]; exact q.1, .inl q2, hs'⟩
  · rw [hd_mv] at h; exact absurd h (_root_.not_lt_zero (a := hd u))
  · rw [t1_mv] at h; exact absurd h lt0
  · rw [hd_mv] at a; rw [t1_mv] at b; rw [t2_mv] at h
    refine ⟨?_, nq_of h2 h, hs'⟩
    conv_lhs => rw [e, a, z b]
  · rw [t3_mv] at h; exact absurd h cC_lt0
theorem els_ne (h : Els s) (s0 : s ≠ 0) : op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ cE (ato (tl s)) (ato s) ≠ .gt) ∧ El (ato s) ∧ Els (tl s) := by
  obtain ⟨hs, l⟩ := h
  obtain ⟨o, e, a, b, c⟩ := mls_ne hs s0
  have l := l.resolve_left s0
  have a' : tl s = 0 ∨ cE (ato (tl s)) (ato s) ≠ .gt := by
    by_cases t0 : tl s = 0
    · exact .inl t0
    · have := ST_atom (a.resolve_left t0); rw [cA_ne (mls_ne c t0).1 o] at this; exact .inr this
  exact ⟨o, e, a', ⟨b, l⟩, c, a'.imp id fun h => (cE_T3 _ (ato s) _).2.2.1 h l⟩

/-! ### The terms of the expressions -/

open Classical in
theorem su_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ s, F s = if s = 0 then cc else hh (kk (if ato s = 0 then cc else kk (F (t3 (ato s))) (cm (t2 (ato s)))) tw) (F (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => if u = 0 then cc else hh (kk (if ato u = 0 then cc else kk (ent s (t3 (ato u))) (cm (t2 (ato u)))) tw) (ent s (tl u))) (by unfold hh kk cc tw; tdd [fn_cm.app1, Fn.ato])
  refine ⟨F, hF, fun u => ?_⟩
  obtain ⟨s, h, val⟩ := e u
  rw [h]
  by_cases u0 : u = 0
  · rw [if_pos u0, if_pos u0]
  · rw [if_neg u0, if_neg u0, val _ (tl_lt u0)]
    split_ifs with a
    · rfl
    · rw [val _ ((t3_lt a).trans (ato_lt u0))]
/-- **The term of a sum.** -/
noncomputable def Su (s : 𝔐.N) : 𝔐.N := su_ex.choose s
theorem fn_Su : Fn fun v : Fin 1 → 𝔐.N => Su (v 0) := su_ex.choose_spec.1
open Classical in
/-- **The term of an expression.** -/
noncomputable def Re (u : 𝔐.N) : 𝔐.N := if u = 0 then cc else kk (Su (t3 u)) (cm (t2 u))
theorem fn_Re : Fn fun v : Fin 1 → 𝔐.N => Re (v 0) := by unfold Re kk cc; tdd [fn_Su.app1, fn_cm.app1]
theorem Re_0 : Re (0 : 𝔐.N) = cc := by rw [Re, if_pos rfl]
theorem Re_ne (h : u ≠ 0) : Re u = kk (Su (t3 u)) (cm (t2 u)) := by rw [Re, if_neg h]
theorem Su_0 : Su (0 : 𝔐.N) = cc := by rw [Su, su_ex.choose_spec.2, if_pos rfl]
theorem Su_ne (h : s ≠ 0) : Su s = hh (kk (Re (ato s)) tw) (Su (tl s)) := by rw [Su, su_ex.choose_spec.2, if_neg h]; rfl
theorem tt_Su (s : 𝔐.N) : Tt (Su s) := by
  refine strong1 (R := fun s => Tt (Su s)) (by rdd [sig_tt.ap1, fn_Su.app1]) (fun s ih => ?_) s
  by_cases s0 : s = 0
  · rw [s0, Su_0]; exact tt_iff.mpr (.inl rfl)
  · rw [Su_ne s0]
    refine tt_iff.mpr (.inr (.inl ⟨_, _, rfl, tt_iff.mpr (.inr (.inr ⟨_, _, rfl, cb_tw, ?_⟩)), ih _ (tl_lt s0)⟩))
    by_cases a : ato s = 0
    · rw [a, Re_0]; exact tt_iff.mpr (.inl rfl)
    · rw [Re_ne a]; exact tt_iff.mpr (.inr (.inr ⟨_, _, rfl, cb_cm _, ih _ ((t3_lt a).trans (ato_lt s0))⟩))
theorem tt_Re (u : 𝔐.N) : Tt (Re u) := by
  by_cases a : u = 0
  · rw [a, Re_0]; exact tt_iff.mpr (.inl rfl)
  · rw [Re_ne a]; exact tt_iff.mpr (.inr (.inr ⟨_, _, rfl, cb_cm _, tt_Su _⟩))

/-! ### Lemma 7 -/

/-- [x]. -/
def on (x : 𝔐.N) : 𝔐.N := tm (x + 1) 0 0
/-- The five statements for a right side r and a left side l. -/
def Rl (r l : 𝔐.N) : Prop :=
  (El l → El r → (Exm (Re l) (Re r) → cE l r ≠ .gt) ∧ (Exm (kk (Re l) tw) (Re r) → cE l r ≠ .gt)) ∧
  (El l → Els r → (l ≠ 0 → Exm (Re l) (Su r) → r ≠ 0 ∧ cE l (ato r) ≠ .gt) ∧ (Exm (kk (Re l) tw) (Su r) → r ≠ 0 ∧ cE l (ato r) ≠ .gt)) ∧
  (Els l → El r → Exm (Su l) (Re r) → cC l (on r) ≠ .gt) ∧ (Els l → Els r → Exm (Su l) (Su r) → cC l r ≠ .gt)
theorem sig_rl : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rl (v 0) (v 1) := by
  unfold Rl on kk tw tm; simp only [ne_eq]
  odd [OFn.sig, ofn_cC.app2, ofn_cE.app2, sig_el.ap1, sig_els.ap1, sig_exm.ap2, fn_Re.app1, fn_Su.app1, Fn.ato]
theorem rl_all (r l : 𝔐.N) : Rl r l := by
  refine strong2 (R := Rl) sig_rl (fun r ih l => ?_) r l
  have ncc {j a b e : 𝔐.N} : ¬ Exm (node j a b e) cc := xat
  have n01 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
  -- expressions on the right
  have X (hr : El r) : (El l → (Exm (Re l) (Re r) → cE l r ≠ .gt) ∧ (Exm (kk (Re l) tw) (Re r) → cE l r ≠ .gt)) ∧ (Els l → Exm (Su l) (Re r) → cC l (on r) ≠ .gt) := by
    by_cases r0 : r = 0
    · rw [r0, Re_0]
      refine ⟨fun _ => ⟨fun h => ?_, fun h => absurd h ncc⟩, fun _ h => ?_⟩
      · by_cases l0 : l = 0
        · rw [l0]; exact seed_le _
        · rw [Re_ne l0] at h; exact absurd h ncc
      · by_cases l0 : l = 0
        · rw [l0]; exact cC_zero_le _
        · rw [Su_ne l0] at h; exact absurd h ncc
    obtain ⟨er, nr, sr⟩ := el_ne hr r0
    have I := ih _ (t3_lt r0)
    have at' (s0 : t3 r ≠ 0) : cE (ato (t3 r)) r ≠ .gt := ato_le r0 sr.1 s0
    rw [Re_ne r0]
    refine ⟨fun hl => ⟨fun h => ?_, fun h => ?_⟩, fun hl h => ?_⟩
    · by_cases l0 : l = 0
      · rw [l0]; exact seed_le _
      obtain ⟨el, nl, sl⟩ := el_ne hl l0
      have h' := h
      rw [Re_ne l0] at h
      rcases exm_nn.mp h with (k | k | k) | ⟨-, k, k', -⟩ | ⟨k, -⟩
      · rw [← kk, ← Re_ne l0] at k
        obtain ⟨s0, k⟩ := ((I l).2.1 hl sr).1 l0 k; exact le_tr k (at' s0)
      · exact absurd k ((nc_cm _).1 _ _ _)
      · exact absurd k ncc
      · have := mv_mono (mv_ne 0 0 (t2 l) (t3 l)) (mv_ne 0 0 (t2 r) (t3 r)) (by rw [hd_mv, hd_mv]) (by rw [t1_mv]; exact seed_le _) (by rw [t2_mv, t2_mv]; exact cm_refl nl nr k') (by rw [t3_mv, t3_mv]; exact (I _).2.2.2 sl sr k)
        rwa [← el, ← er] at this
      · exact absurd k one_ne
    · rcases exm_nn.mp h with (k | k | k) | ⟨-, k, -, -⟩ | ⟨k, -⟩
      · obtain ⟨s0, k⟩ := ((I l).2.1 hl sr).2 k; exact le_tr k (at' s0)
      · exact absurd k ((nc_cm _).1 _ _ _)
      · exact absurd k ncc
      · by_cases l0 : l = 0
        · rw [l0]; exact seed_le _
        · obtain ⟨s0, k⟩ := ((I l).2.1 hl sr).1 l0 k; exact le_tr k (at' s0)
      · exact absurd k one_ne
    · by_cases l0 : l = 0
      · rw [l0]; exact cC_zero_le _
      have h' := h
      rw [Su_ne l0] at h
      rcases exm_nn.mp h with (k | k | k) | ⟨k, -⟩ | ⟨-, k, -⟩
      · exact cC_trans ((I l).2.2.2 hl sr (by rw [Su_ne l0]; exact k)) (parts r0).2.2.2
      · exact absurd k ((nc_cm _).2 _ _ _ _ _)
      · exact absurd k ncc
      · exact absurd k n01
      · exact absurd k one_ne
  -- sums on the right
  have Y (hr : Els r) : (El l → (l ≠ 0 → Exm (Re l) (Su r) → r ≠ 0 ∧ cE l (ato r) ≠ .gt) ∧ (Exm (kk (Re l) tw) (Su r) → r ≠ 0 ∧ cE l (ato r) ≠ .gt)) ∧ (Els l → Exm (Su l) (Su r) → cC l r ≠ .gt) := by
    by_cases r0 : r = 0
    · rw [r0, Su_0]
      refine ⟨fun _ => ⟨fun l0 h => ?_, fun h => absurd h ncc⟩, fun _ h => ?_⟩
      · rw [Re_ne l0] at h; exact absurd h ncc
      · by_cases l0 : l = 0
        · rw [l0]; exact cC_zero_le _
        · rw [Su_ne l0] at h; exact absurd h ncc
    obtain ⟨o, er, so, ha, ht⟩ := els_ne hr r0
    have Ia := ih _ (ato_lt r0)
    have It := ih _ (tl_lt r0)
    -- v₂(a) into v₂(b)
    have vv {a b : 𝔐.N} (hb : b < r) (ea : El a) (eb : El b) (h : Exm (kk (Re a) tw) (kk (Re b) tw)) : cE a b ≠ .gt := by
      rcases exm_nn.mp h with (k | k | k) | ⟨-, k, -, -⟩ | ⟨k, -⟩
      exacts [((ih _ hb a).1 ea eb).2 k, absurd k (nc_tw.1 _ _ _), absurd k ncc, ((ih _ hb a).1 ea eb).1 k, absurd k one_ne]
    have up {a : 𝔐.N} (h : tl r ≠ 0 ∧ cE a (ato (tl r)) ≠ .gt) : cE a (ato r) ≠ .gt := le_tr h.2 (so.resolve_left h.1)
    rw [Su_ne r0]
    refine ⟨fun hl => ⟨fun l0 h => ⟨r0, ?_⟩, fun h => ⟨r0, ?_⟩⟩, fun hl h => ?_⟩
    · have h' := h
      rw [Re_ne l0] at h
      rcases exm_nn.mp h with (k | k | k) | ⟨k, -⟩ | ⟨k, -⟩
      · rcases exm_nn.mp k with (k | k | k) | ⟨-, -, k, -⟩ | ⟨k, -⟩
        · exact ((Ia l).1 hl ha).1 (by rw [Re_ne l0]; exact k)
        · exact absurd k (nc_tw.1 _ _ _)
        · exact absurd k ncc
        · exact absurd k (cm_tw _)
        · exact absurd k one_ne
      · exact up (((It l).2.1 hl ht).1 l0 (by rw [Re_ne l0]; exact k))
      · exact absurd k ncc
      · exact absurd k one_ne
      · exact absurd k one_ne
    · rcases exm_nn.mp h with (k | k | k) | ⟨k, -⟩ | ⟨k, -⟩
      exacts [vv (ato_lt r0) hl ha k, up (((It l).2.1 hl ht).2 k), absurd k ncc, absurd k one_ne, absurd k one_ne]
    · by_cases l0 : l = 0
      · rw [l0]; exact cC_zero_le _
      obtain ⟨o', el, so', ha', ht'⟩ := els_ne hl l0
      -- from the first atoms and the rests
      have fin (h1 : cE (ato l) (ato r) ≠ .gt) (h2 : cE (ato l) (ato r) = .eq → cC (tl l) (tl r) ≠ .gt) : cC l r ≠ .gt := by
        rw [cC_ne l0 r0, ST_eq, cA_ne o' o, show xp l = 0 by rw [el, xp_tm], show xp r = 0 by rw [er, xp_tm], cN_refl]
        revert h1 h2; cases cE (ato l) (ato r) <;> simp
      have h' := h
      rw [Su_ne l0] at h
      rcases exm_nn.mp h with (k | k | k) | ⟨-, k, k', -⟩ | ⟨-, -, k, k', -⟩
      · rcases exm_nn.mp k with (k | k | k) | ⟨k, -⟩ | ⟨-, k, -⟩
        · exact cC_trans ((Ia l).2.2.1 hl ha (by rw [Su_ne l0]; exact k)) (one_le_sum r0 o)
        · exact absurd k (nc_tw.2 _ _ _ _ _)
        · exact absurd k ncc
        · exact absurd k n01
        · exact absurd k one_ne
      · exact cC_trans ((It l).2.2.2 hl ht (by rw [Su_ne l0]; exact k)) (by rw [tl_lt_self (mls_go hr.1) r0]; simp)
      · exact absurd k ncc
      · exact fin (vv (ato_lt r0) ha' ha k) fun _ => (It _).2.2.2 ht' ht k'
      · -- crosswise
        obtain ⟨t0, q⟩ := ((It _).2.1 ha' ht).2 k
        refine fin (up ⟨t0, q⟩) fun e => ?_
        have ba : cE (ato r) (ato (tl r)) ≠ .gt := le_tr (y := ato l) (by rw [cE_swap, e]; simp) q
        have c : cC (tl l) (on (ato r)) ≠ .gt := by
          by_cases l1 : tl l = 0
          · rw [l1]; exact cC_zero_le _
          rw [Su_ne l1] at k'
          rcases exm_nn.mp k' with (k | k | k) | ⟨k, -⟩ | ⟨-, k, -⟩
          · exact (Ia _).2.2.1 ht' ha (by rw [Su_ne l1]; exact k)
          · exact absurd k (nc_tw.2 _ _ _ _ _)
          · exact absurd k ncc
          · exact absurd k n01
          · exact absurd k one_ne
        exact cC_trans c (cC_trans (one_mono ba) (one_le_sum t0 (els_ne ht t0).1))
  exact ⟨fun a b => (X b).1 a, fun a b => (Y b).1 a, fun a b => (X b).2 a, fun a b => (Y b).2 a⟩
/-- **Lemma 7**: if the term of u is embedded in that of v, then u ≤ v. -/
theorem Re_refl (hu : El u) (hv : El v) (h : Exm (Re u) (Re v)) : cE u v ≠ .gt := ((rl_all v u).1 hu hv).1 h

/-! ### The labels -/

/-- **The label of an expression below ℓ**: ω^(a+1) for the exponent a of its term. -/
noncomputable def lab (u : 𝔐.N) : 𝔐.N := fL (ta (Re u))
theorem fn_lab : Fn fun v : Fin 1 → 𝔐.N => lab (v 0) := by unfold lab; exact fn_fL.app1 (fn_ta.app1 (fn_Re.app1 (.var 0)))
theorem fb_lab (u : 𝔐.N) : Fb (lab u) := fb_ta (tt_Re u)
/-- **The labels reflect the order of the expressions below ℓ.** -/
theorem lab_refl (hu : El u) (hv : El v) (h : Emb (lab u) (lab v)) : cE u v ≠ .gt := Re_refl hu hv (ta_refl (tt_Re u) (tt_Re v) (f_f h))

end LogicUnity.CrossRepo.WeakBase.NxE.Clo
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Clo.lab_refl
