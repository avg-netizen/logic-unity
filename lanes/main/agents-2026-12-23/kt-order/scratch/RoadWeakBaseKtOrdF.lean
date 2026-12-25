import LogicUnity.CrossRepo.RoadWeakBaseKtOrdK

/-!
# WEAK BASE, the lower side for all terms over c, g, h, k, f: the system F, the map to the terms, and fuSent ⟹ ftSent over RCA₀

* **`Ft u`**: u is in F: the seed, or ⟨0;p,q;s⟩, ⟨1;0,q;s⟩, ⟨2;0,q;s⟩, ⟨3;0,0;s⟩ with p, q in F and s a sorted sum of atoms in F (`Fts`). **`mg_ft`**: M_Γ is a part of F. **`ft_kk`**: F is a part of K.
* `Qf u`, `Lf s`: the term of an expression and of a sum. With z = g(c): the seed ↦ z, ⟨0;p,q;s⟩ ↦ f(p, q, s), ⟨1;0,q;s⟩ ↦ h(q, f(z, q, s)), **⟨2;0,q;s⟩ ↦ k(q, f(z, q, s))**, ⟨3;0,0;s⟩ ↦ g(f(z, z, s)); the empty sum ↦ c, (a) :: r ↦ f(a, c, r).
* **`Qf_refl`**: if Qf u is embedded in Qf v, then u ≤ v, for u, v in F.
* **`ft_of_fu`, `Uni.fu_ft_prv`: RCA₀ derives fuSent ⟹ ftSent**: Kruskal's theorem for these terms implies that no sequence in F descends. `ft_mg_prv`, `kk_ft_prv`: RCA₀ derives ftSent ⟹ mgSent and kkSent ⟹ ftSent.

Not here: the converse ftSent ⟹ fuSent; anything on the order type.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fto
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c d : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Swo (seed_le cE_le lt_le zz)
open Cml (seed_lt)
open Ntg (Mg Mgs mg_iff mgs_iff sig_mg sig_mgs nk_cc)
open Kto (Kk Kks kk_iff kks_iff sig_kk sig_kks kk_seed kks_nil)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The system F -/

/-- The four stages; from 1 on the first part is the seed, at 3 also the second. -/
def Shf (u : 𝔐.N) : Prop := hd u = 0 ∨ ((hd u = 1 ∨ hd u = 1 + 1) ∧ t1 u = 0) ∨ (hd u = 1 + 1 + 1 ∧ t1 u = 0 ∧ t2 u = 0)
theorem sig_shf : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Shf (v 0) := by unfold Shf; odd []

open Classical in
theorem ft_ex : ∃ P Q : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => Q (v 0)) ∧
    (∀ u, P u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shf u ∧ P (t1 u) ∧ P (t2 u) ∧ Q (t3 u)) ∧
    ∀ s, Q s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ P (ato s) ∧ Q (tl s) := by
  let p (s u : 𝔐.N) : Prop := fst (ent s u) = 1
  let q (s u : 𝔐.N) : Prop := snd (ent s u) = 1
  let A (u s : 𝔐.N) : Prop := u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shf u ∧ p s (t1 u) ∧ p s (t2 u) ∧ q s (t3 u)
  let B (u s : 𝔐.N) : Prop := u = 0 ∨ ¬ op u = 0 ∧ u = tm (op u) 0 (tl u) ∧ (tl u = 0 ∨ ¬ ST cE (tl u) u = .gt) ∧ p s (ato u) ∧ q s (tl u)
  have sA : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => A (v 0) (v 1) := by simp only [A, p, q]; tdd [Fn.mv, sig_shf.ap1]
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
/-- **u is in F.** -/
def Ft (u : 𝔐.N) : Prop := ft_ex.choose u
/-- s is a sorted sum of atoms in F, with all exponents 0. -/
def Fts (s : 𝔐.N) : Prop := ft_ex.choose_spec.choose s
theorem sig_ft : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ft (v 0) := ft_ex.choose_spec.choose_spec.1
theorem sig_fts : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fts (v 0) := ft_ex.choose_spec.choose_spec.2.1
theorem ft_iff : Ft u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shf u ∧ Ft (t1 u) ∧ Ft (t2 u) ∧ Fts (t3 u) := ft_ex.choose_spec.choose_spec.2.2.1 u
theorem fts_iff : Fts s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ Ft (ato s) ∧ Fts (tl s) := ft_ex.choose_spec.choose_spec.2.2.2 s
@[simp] theorem ft_seed : Ft (0 : 𝔐.N) := ft_iff.mpr (.inl rfl)
@[simp] theorem fts_nil : Fts (0 : 𝔐.N) := fts_iff.mpr (.inl rfl)
theorem ft_mv : Ft (mv n p q s) ↔ (n = 0 ∨ ((n = 1 ∨ n = 1 + 1) ∧ p = 0) ∨ (n = 1 + 1 + 1 ∧ p = 0 ∧ q = 0)) ∧ Ft p ∧ Ft q ∧ Fts s := by
  rw [ft_iff, Shf, hd_mv, t1_mv, t2_mv, t3_mv]; simp
theorem fts_go (h : Fts s) : Go s := by
  refine strong1 (R := fun s => Fts s → Go s) (by rdd [sig_fts.ap1, sig_go.ap1]) (fun s ih h => ?_) s h
  by_cases s0 : s = 0
  · rw [s0]; exact go_nil
  obtain ⟨-, e, a, -, b⟩ := (fts_iff.mp h).resolve_left s0
  have x : xp s = 0 := by rw [e, xp_tm]
  exact go_iff.mpr (.inr ⟨by rw [x]; exact e, by rw [x]; exact nf_iff.mpr (.inl rfl), a, ih _ (tl_lt s0) b⟩)


theorem fts_one (h : Ft x) : Fts (tm (x + 1) 0 0) :=
  fts_iff.mpr (.inr ⟨by rw [op_tm]; exact succ_ne_zero _, by rw [op_tm, tl_tm], .inl (tl_tm _ _ _), by rw [ato_tm, pd_succ]; exact h, by rw [tl_tm]; exact fts_nil⟩)
theorem fts_cons (h : Ft x) (k : Fts s) (g : s = 0 ∨ ST cE s (tm (x + 1) 0 s) ≠ .gt) : Fts (tm (x + 1) 0 s) :=
  fts_iff.mpr (.inr ⟨by rw [op_tm]; exact succ_ne_zero _, by rw [op_tm, tl_tm], by rw [tl_tm]; exact g, by rw [ato_tm, pd_succ]; exact h, by rw [tl_tm]; exact k⟩)
theorem mg_ft' (u : 𝔐.N) : (Mg u → Ft u) ∧ (Mgs u → Fts u) := by
  refine strong1 (R := fun u => (Mg u → Ft u) ∧ (Mgs u → Fts u)) (by rdd [sig_mg.ap1, sig_mgs.ap1, sig_ft.ap1, sig_fts.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact ft_seed
    obtain ⟨e, sh, a, b, c⟩ := (mg_iff.mp h).resolve_left u0
    refine ft_iff.mpr (.inr ⟨e, ?_, (ih _ (t1_lt u0)).1 a, (ih _ (t2_lt u0)).1 b, (ih _ (t3_lt u0)).2 c⟩)
    rcases sh with m | ⟨m, k⟩ | ⟨m, k, -⟩
    exacts [.inl m, .inr (.inl ⟨.inl m, k⟩), .inr (.inl ⟨.inr m, k⟩)]
  · by_cases u0 : u = 0
    · rw [u0]; exact fts_nil
    obtain ⟨o, e, g, a, b⟩ := (mgs_iff.mp h).resolve_left u0
    exact fts_iff.mpr (.inr ⟨o, e, g, (ih _ (ato_lt u0)).1 a, (ih _ (tl_lt u0)).2 b⟩)
/-- **M_Γ is a part of F.** -/
theorem mg_ft (h : Mg u) : Ft u := (mg_ft' u).1 h

theorem ft_kk' (u : 𝔐.N) : (Ft u → Kk u) ∧ (Fts u → Kks u) := by
  refine strong1 (R := fun u => (Ft u → Kk u) ∧ (Fts u → Kks u)) (by rdd [sig_ft.ap1, sig_fts.ap1, sig_kk.ap1, sig_kks.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact kk_seed
    obtain ⟨e, sh, a, b, c⟩ := (ft_iff.mp h).resolve_left u0
    refine kk_iff.mpr (.inr ⟨e, ?_, (ih _ (t1_lt u0)).1 a, (ih _ (t2_lt u0)).1 b, (ih _ (t3_lt u0)).2 c⟩)
    show hd u < sig4
    obtain ⟨l0, l1, l2, l3⟩ := lt_sig4 (𝔐 := 𝔐)
    rcases sh with m | ⟨m | m, -⟩ | ⟨m, -⟩ <;> rw [m] <;> assumption
  · by_cases u0 : u = 0
    · rw [u0]; exact kks_nil
    obtain ⟨o, e, g, a, b⟩ := (fts_iff.mp h).resolve_left u0
    exact kks_iff.mpr (.inr ⟨o, e, g, (ih _ (ato_lt u0)).1 a, (ih _ (tl_lt u0)).2 b⟩)
/-- **F is a part of K.** -/
theorem ft_kk (h : Ft u) : Kk u := (ft_kk' u).1 h

/-! ### The map to the terms -/

open Classical in
theorem qf_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧
    (∀ u, C u = if u = 0 then zz else if hd u = 0 then ff (C (t1 u)) (C (t2 u)) (L (t3 u)) else
      if hd u = 1 + 1 + 1 then gg (ff zz zz (L (t3 u))) else node (pd (hd u)) (C (t2 u)) (ff zz (C (t2 u)) (L (t3 u))) cc) ∧
    ∀ s, L s = if s = 0 then cc else ff (C (ato s)) cc (L (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair
      (if u = 0 then zz else if hd u = 0 then ff (fst (ent s (t1 u))) (fst (ent s (t2 u))) (snd (ent s (t3 u))) else
        if hd u = 1 + 1 + 1 then gg (ff zz zz (snd (ent s (t3 u)))) else node (pd (hd u)) (fst (ent s (t2 u))) (ff zz (fst (ent s (t2 u))) (snd (ent s (t3 u)))) cc)
      (if u = 0 then cc else ff (fst (ent s (ato u))) cc (snd (ent s (tl u))))) (by unfold zz gg ff cc; odd [OFn.sig, Fn.ato, Fn.pd])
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
/-- **The term of an expression.** -/
noncomputable def Qf (u : 𝔐.N) : 𝔐.N := qf_ex.choose u
/-- The term of a sum. -/
noncomputable def Lf (s : 𝔐.N) : 𝔐.N := qf_ex.choose_spec.choose s
theorem fn_Qf : Fn fun v : Fin 1 → 𝔐.N => Qf (v 0) := qf_ex.choose_spec.choose_spec.1
theorem fn_Lf : Fn fun v : Fin 1 → 𝔐.N => Lf (v 0) := qf_ex.choose_spec.choose_spec.2.1
theorem Qf_eq (u : 𝔐.N) : Qf u = open Classical in if u = 0 then zz else if hd u = 0 then ff (Qf (t1 u)) (Qf (t2 u)) (Lf (t3 u)) else
      if hd u = 1 + 1 + 1 then gg (ff zz zz (Lf (t3 u))) else node (pd (hd u)) (Qf (t2 u)) (ff zz (Qf (t2 u)) (Lf (t3 u))) cc := qf_ex.choose_spec.choose_spec.2.2.1 u
theorem Qf_seed : Qf (0 : 𝔐.N) = zz := by rw [Qf_eq, if_pos rfl]
theorem Qf_0 (h : u ≠ 0) (k : hd u = 0) : Qf u = ff (Qf (t1 u)) (Qf (t2 u)) (Lf (t3 u)) := by rw [Qf_eq, if_neg h, if_pos k]
/-- Stages 1 and 2: the symbol h or k, that is the node with label 0 or 1. -/
theorem Qf_m (h : u ≠ 0) (k : hd u = 1 ∨ hd u = 1 + 1) : ∃ j, (j = 0 ∨ j = 1) ∧ hd u = j + 1 ∧ Qf u = node j (Qf (t2 u)) (ff zz (Qf (t2 u)) (Lf (t3 u))) cc := by
  rcases k with k | k
  · exact ⟨0, .inl rfl, by rw [k, _root_.zero_add], by rw [Qf_eq, if_neg h, k, if_neg one_ne, if_neg three_ne.2.1.symm, show pd (1 : 𝔐.N) = 0 by rw [show (1 : 𝔐.N) = 0 + 1 by rw [_root_.zero_add], pd_succ]]⟩
  · exact ⟨1, .inr rfl, k, by rw [Qf_eq, if_neg h, k, if_neg two_ne.1, if_neg three_ne.2.2.symm, pd_succ]⟩
theorem Qf_3 (h : u ≠ 0) (k : hd u = 1 + 1 + 1) : Qf u = gg (ff zz zz (Lf (t3 u))) := by rw [Qf_eq, if_neg h, if_neg (by rw [k]; exact three_ne.1), if_pos k]
theorem Lf_nil : Lf (0 : 𝔐.N) = cc := by rw [Lf, qf_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem Lf_ne (h : s ≠ 0) : Lf s = ff (Qf (ato s)) cc (Lf (tl s)) := by rw [Lf, qf_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem Qf_mv0 : Qf (mv 0 p q s) = ff (Qf p) (Qf q) (Lf s) := by rw [Qf_0 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t1_mv, t2_mv, t3_mv]

/-! ### Small facts on the embedding -/

theorem mid (h : j = 0 ∨ j = 1) : j ≠ 1 + 1 ∧ j ≠ 1 + 1 + 1 := by
  rcases h with rfl | rfl
  exacts [⟨two_ne.1.symm, three_ne.1.symm⟩, ⟨two_ne.2.symm, three_ne.2.1.symm⟩]
theorem kff {x' y' z' : 𝔐.N} (h : Emb (ff x y z) (ff x' y' z')) : (Emb (ff x y z) x' ∨ Emb (ff x y z) y' ∨ Emb (ff x y z) z') ∨ Emb x x' ∧ Emb y y' ∧ Emb z z' :=
  (emb_nn.mp h).imp_right fun h => h.2
/-- Into f(x′,y′,z′), with another symbol at the root. -/
theorem kxf {x' y' z' : 𝔐.N} (n : j ≠ 1 + 1) (h : Emb (node j x y z) (ff x' y' z')) : Emb (node j x y z) x' ∨ Emb (node j x y z) y' ∨ Emb (node j x y z) z' :=
  (emb_nn.mp h).resolve_right fun h => n h.1
/-- Into h(x′,y′) or k(x′,y′). -/
theorem kxm {x' y' : 𝔐.N} (h : Emb (node j x y z) (node i x' y' cc)) : (Emb (node j x y z) x' ∨ Emb (node j x y z) y') ∨ (j = i ∧ Emb x x' ∧ Emb y y') := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [.inl (.inl h), .inl (.inr h), absurd h nk_cc, .inr ⟨h.1, h.2.1, h.2.2.1⟩]
theorem kgf {x' y' z' : 𝔐.N} (h : Emb (gg x) (ff x' y' z')) : Emb (gg x) x' ∨ Emb (gg x) y' ∨ Emb (gg x) z' := kxf three_ne.2.2 h
theorem kfm {x' y' : 𝔐.N} (l : i = 0 ∨ i = 1) (h : Emb (ff x y z) (node i x' y' cc)) : Emb (ff x y z) x' ∨ Emb (ff x y z) y' := (kxm h).resolve_right fun h => (mid l).1 h.1.symm
theorem kgm {x' y' : 𝔐.N} (l : i = 0 ∨ i = 1) (h : Emb (gg x) (node i x' y' cc)) : Emb (gg x) x' ∨ Emb (gg x) y' := (kxm h).resolve_right fun h => (mid l).2 h.1.symm
/-- Into g(s), with another symbol at the root. -/
theorem kxg (n : j ≠ 1 + 1 + 1) (h : Emb (node j x y z) (gg s)) : Emb (node j x y z) s := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [absurd h nk_cc, absurd h nk_cc, h, absurd h.1 n]
theorem kfg (h : Emb (ff x y z) (gg s)) : Emb (ff x y z) s := kxg three_ne.2.2.symm h
theorem kgg (h : Emb (gg x) (gg s)) : Emb (gg x) s ∨ Emb x s := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [absurd h nk_cc, absurd h nk_cc, .inl h, .inr h.2.2.2]
theorem Qf_cc : ¬ Emb (Qf u) (cc : 𝔐.N) := by rw [Qf_eq]; split_ifs <;> exact nk_cc
theorem Lf_cc (h : s ≠ 0) : ¬ Emb (Lf s) (cc : 𝔐.N) := by rw [Lf_ne h]; exact nk_cc
theorem Lf_zz (h : s ≠ 0) : ¬ Emb (Lf s) (zz : 𝔐.N) := fun k => by rw [Lf_ne h] at k; exact nk_cc (kfg k)
theorem Qf_zz (h : u ≠ 0) (m : Shf u) : ¬ Emb (Qf u) (zz : 𝔐.N) := fun k => by
  rcases m with m | ⟨m, -⟩ | ⟨m, -⟩
  · rw [Qf_0 h m] at k; exact nk_cc (kfg k)
  · obtain ⟨j, l, -, e⟩ := Qf_m h m
    rw [e] at k; exact nk_cc (kxg (mid l).2 k)
  · rw [Qf_3 h m] at k; rcases kgg k with k | k <;> exact nk_cc k
/-- If ⟨0;0,q;s⟩ ≤ q′, then ⟨n;0,q;s⟩ ≤ ⟨n;0,q′;s′⟩. -/
theorem raise_le (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : hd u = n) (hv : hd v = n) (p1 : t1 u = 0) (p2 : t1 v = 0) (h : cE (mv 0 0 (t2 u) (t3 u)) (t2 v) ≠ .gt) : cE u v ≠ .gt := by
  obtain ⟨-, a2, a3, a4⟩ := parts (mv_ne 0 0 (t2 u) (t3 u))
  rw [t2_mv] at a2 a3; rw [t3_mv] at a3 a4
  obtain ⟨-, b2, -, -⟩ := parts v0
  have le := cE_le a2 h
  have c : cC (t3 u) (tm (t2 v + 1) 0 0) ≠ .gt := cC_trans a4 (one_mono h)
  rcases e : cE (t2 u) (t2 v) with _ | _ | _
  · rw [cE_ne u0 v0, hu, hv, if_neg (lt_irrefl _), if_neg (lt_irrefl _), p1, p2, cE_refl, sel_eq, e, sel_lt, s3_eq]
    exact cC_trans c (one_mono b2)
  · have k : cE (t2 u) (mv 0 0 (t2 u) (t3 u)) = .eq := by
      have k1 : cE (mv 0 0 (t2 u) (t3 u)) (t2 u) ≠ .gt := cE_le h (by rw [cE_swap, e]; simp)
      rw [cE_swap] at k1
      revert a2 k1; cases cE (t2 u) (mv 0 0 (t2 u) (t3 u)) <;> simp
    exact mv_mono u0 v0 (by rw [hu, hv]) (by rw [p1]; exact seed_le _) le (by rw [a3 k]; exact cC_zero_le _)
  · exact absurd e le


/-! ### The map reflects the embedding -/

/-- The four statements for a second argument v: expression or sum on the left, expression or sum on the right. -/
def Rf (v u : 𝔐.N) : Prop := (Ft u → Ft v → Emb (Qf u) (Qf v) → cE u v ≠ .gt) ∧ (Ft u → Fts v → Emb (Qf u) (Lf v) → v ≠ 0 ∧ cE u (ato v) ≠ .gt) ∧
  (Fts u → Ft v → Emb (Lf u) (Qf v) → cC u (tm (v + 1) 0 0) ≠ .gt) ∧ (Fts u → Fts v → Emb (Lf u) (Lf v) → cC u v ≠ .gt)
theorem sig_rf : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rf (v 0) (v 1) := by
  unfold Rf tm; odd [ofn_cE.app2, ofn_cC.app2, sig_ft.ap1, sig_fts.ap1, sig_emb.ap2, fn_Qf.app1, fn_Lf.app1, Fn.ato]
section
variable (mp' : Ft p) (mq : Ft q) (ms : Fts s) (ip : ∀ u, Rf p u) (iq : ∀ u, Rf q u) (is : ∀ u, Rf s u)
include mp' mq ms ip iq is
/-- Expression in an expression of stage 0. -/
theorem step0 (hu : Ft u) (h : Emb (Qf u) (ff (Qf p) (Qf q) (Lf s))) : cE u (mv 0 p q s) ≠ .gt := by
  obtain ⟨p1, p2, -, p4⟩ := parts (mv_ne 0 p q s)
  rw [t1_mv] at p1; rw [t2_mv] at p2; rw [t3_mv] at p4
  have comp (h : Emb (Qf u) (Qf p) ∨ Emb (Qf u) (Qf q) ∨ Emb (Qf u) (Lf s)) : cE u (mv 0 p q s) ≠ .gt := by
    rcases h with h | h | h
    · exact cE_le ((ip u).1 hu mp' h) (lt_le p1)
    · exact cE_le ((iq u).1 hu mq h) p2
    · obtain ⟨s0, k⟩ := (is u).2.1 hu ms h
      exact cE_le k (ato_le_of s0 ((fts_iff.mp ms).resolve_left s0).1 p4)
  by_cases u0 : u = 0
  · rw [u0]; exact seed_le _
  obtain ⟨-, sh, a1, a2, a3⟩ := (ft_iff.mp hu).resolve_left u0
  rcases sh with m | ⟨m, -⟩ | ⟨m, -⟩
  · have e := Qf_0 u0 m
    rw [e] at h
    rcases kff h with h | ⟨h1, h2, h3⟩
    · rw [← e] at h; exact comp h
    · exact mv_mono u0 (mv_ne _ _ _ _) (by rw [m]; exact _root_.zero_le) (by rw [t1_mv]; exact (ip _).1 a1 mp' h1) (by rw [t2_mv]; exact (iq _).1 a2 mq h2) (by rw [t3_mv]; exact (is _).2.2.2 a3 ms h3)
  · obtain ⟨j, l, -, e⟩ := Qf_m u0 m
    rw [e] at h; have := kxf (mid l).1 h; rw [← e] at this; exact comp this
  · have e := Qf_3 u0 m
    rw [e] at h; have := kgf h; rw [← e] at this; exact comp this
/-- Sum in an expression of stage 0. -/
theorem step0' (hu : Fts u) (h : Emb (Lf u) (ff (Qf p) (Qf q) (Lf s))) : cC u (tm (mv 0 p q s + 1) 0 0) ≠ .gt := by
  obtain ⟨p1, p2, -, p4⟩ := parts (mv_ne 0 p q s)
  rw [t1_mv] at p1; rw [t2_mv] at p2; rw [t3_mv] at p4
  by_cases u0 : u = 0
  · rw [u0]; exact cC_zero_le _
  obtain ⟨o, -, -, a1, a2⟩ := (fts_iff.mp hu).resolve_left u0
  have e := Lf_ne u0
  rw [e] at h
  rcases kff h with (h | h | h) | ⟨h, -⟩
  · rw [← e] at h; exact cC_trans ((ip u).2.2.1 hu mp' h) (one_mono (lt_le p1))
  · rw [← e] at h; exact cC_trans ((iq u).2.2.1 hu mq h) (one_mono p2)
  · rw [← e] at h; exact cC_trans ((is u).2.2.2 hu ms h) p4
  · have l := (cE_T3 _ p _).2.2.1 ((ip _).1 a1 mp' h) p1
    rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA, if_neg o, op_tm, if_neg (succ_ne_zero _), ato_tm, pd_succ, l]; simp
end

theorem rf_step (ih : ∀ v', v' < v → ∀ u : 𝔐.N, Rf v' u) (u : 𝔐.N) : Rf v u := by
  -- ⟨0; the parts of v⟩ is below v
  have low (v0 : v ≠ 0) : cE (mv 0 (t1 v) (t2 v) (t3 v)) v ≠ .gt :=
    mv_mono (mv_ne _ _ _ _) v0 (by rw [hd_mv]; exact _root_.zero_le) (by rw [t1_mv, cE_refl]; simp) (by rw [t2_mv, cE_refl]; simp) (by rw [t3_mv, cC_refl]; simp)
  have S0 (v0 : v ≠ 0) (hv : Ft v) {w : 𝔐.N} (hw : Ft w) (h : Emb (Qf w) (ff (Qf (t1 v)) (Qf (t2 v)) (Lf (t3 v)))) : cE w (mv 0 (t1 v) (t2 v) (t3 v)) ≠ .gt := by
    obtain ⟨-, -, b1, b2, b3⟩ := (ft_iff.mp hv).resolve_left v0
    exact step0 b1 b2 b3 (ih _ (t1_lt v0)) (ih _ (t2_lt v0)) (ih _ (t3_lt v0)) hw h
  have S0' (v0 : v ≠ 0) (hv : Ft v) (hu : Fts u) (h : Emb (Lf u) (ff (Qf (t1 v)) (Qf (t2 v)) (Lf (t3 v)))) : cC u (tm (v + 1) 0 0) ≠ .gt := by
    obtain ⟨-, -, b1, b2, b3⟩ := (ft_iff.mp hv).resolve_left v0
    exact cC_trans (step0' b1 b2 b3 (ih _ (t1_lt v0)) (ih _ (t2_lt v0)) (ih _ (t3_lt v0)) hu h) (one_mono (low v0))
  refine ⟨fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_, fun hu hv h => ?_⟩
  · -- expression in expression
    by_cases u0 : u = 0
    · rw [u0]; exact seed_le _
    obtain ⟨-, sh, a1, a2, a3⟩ := (ft_iff.mp hu).resolve_left u0
    by_cases v0 : v = 0
    · rw [v0, Qf_seed] at h; exact absurd h (Qf_zz u0 sh)
    obtain ⟨-, sh', b1, b2, b3⟩ := (ft_iff.mp hv).resolve_left v0
    obtain ⟨p1, p2, -, p4⟩ := parts v0
    rcases sh' with m' | ⟨m', e1⟩ | ⟨m', e1, e2⟩
    · rw [Qf_0 v0 m'] at h; exact cE_le (S0 v0 hv hu h) (low v0)
    · -- v is at stage 1 or 2
      have S := S0 v0 hv (w := u) hu
      obtain ⟨i, l', mi, ev⟩ := Qf_m v0 m'
      rw [ev] at h; rw [e1, Qf_seed] at S
      have comp (h : Emb (Qf u) (Qf (t2 v)) ∨ Emb (Qf u) (ff zz (Qf (t2 v)) (Lf (t3 v)))) : cE u v ≠ .gt := by
        rcases h with h | h
        · exact cE_le ((ih _ (t2_lt v0) u).1 hu b2 h) p2
        · refine cE_le (S h) ?_
          have := low v0; rwa [e1] at this
      rcases sh with m | ⟨m, d1⟩ | ⟨m, -⟩
      · have e := Qf_0 u0 m; rw [e] at h; have := kfm l' h; rw [← e] at this; exact comp this
      · obtain ⟨j, l, mj, e⟩ := Qf_m u0 m
        rw [e] at h
        have mu : Ft (mv 0 0 (t2 u) (t3 u)) := ft_mv.mpr ⟨.inl rfl, ft_seed, a2, a3⟩
        have eu : Qf (mv 0 0 (t2 u) (t3 u)) = ff zz (Qf (t2 u)) (Lf (t3 u)) := by rw [Qf_mv0, Qf_seed]
        rcases kxm h with h | ⟨ji, h1, h2⟩
        · rw [← e] at h; exact comp h
        · have q1 := (ih _ (t2_lt v0) _).1 a2 b2 h1
          rw [← ji] at mi
          have fin (k : cC (t3 u) (t3 v) ≠ .gt) : cE u v ≠ .gt := mv_mono u0 v0 (by rw [mj, mi]) (by rw [d1]; exact seed_le _) q1 k
          rcases kff h2 with (h | h | h) | ⟨-, -, h⟩
          · exact absurd (kfg h) nk_cc
          · rw [← eu] at h; exact raise_le u0 v0 mj mi d1 e1 ((ih _ (t2_lt v0) _).1 mu b2 h)
          · rw [← eu] at h
            obtain ⟨s0, k⟩ := (ih _ (t3_lt v0) _).2.1 mu b3 h
            have a4 := (parts (mv_ne 0 0 (t2 u) (t3 u))).2.2.2
            rw [t3_mv] at a4
            exact fin (cC_trans a4 (cC_trans (one_mono k) (one_le_sum s0 ((fts_iff.mp b3).resolve_left s0).1)))
          · exact fin ((ih _ (t3_lt v0) _).2.2.2 a3 b3 h)
      · have e := Qf_3 u0 m
        rw [e] at h; have := kgm l' h; rw [← e] at this; exact comp this
    · -- v is at stage 3
      have S {w : 𝔐.N} (hw : Ft w) (h : Emb (Qf w) (ff zz zz (Lf (t3 v)))) : cE w (mv 0 0 0 (t3 v)) ≠ .gt :=
        step0 ft_seed ft_seed b3 (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (t3_lt v0)) hw (by rw [Qf_seed]; exact h)
      have l : cE (mv 0 0 0 (t3 v)) v ≠ .gt := mv_mono (mv_ne _ _ _ _) v0 (by rw [hd_mv]; exact _root_.zero_le) (by rw [t1_mv]; exact seed_le _) (by rw [t2_mv]; exact seed_le _) (by rw [t3_mv, cC_refl]; simp)
      have into (h : Emb (Qf u) (ff zz zz (Lf (t3 v)))) : cE u v ≠ .gt := cE_le (S hu h) l
      rw [Qf_3 v0 m'] at h
      rcases sh with m | ⟨m, -⟩ | ⟨m, d1, d2⟩
      · have e := Qf_0 u0 m
        rw [e] at h; have := kfg h; rw [← e] at this; exact into this
      · obtain ⟨j, l, -, e⟩ := Qf_m u0 m
        rw [e] at h; have := kxg (mid l).2 h; rw [← e] at this; exact into this
      · have e := Qf_3 u0 m
        rw [e] at h
        rcases kgg h with h | h
        · rw [← e] at h; exact into h
        · have k := S (w := mv 0 0 0 (t3 u)) (ft_mv.mpr ⟨.inl rfl, ft_seed, ft_seed, a3⟩) (by rw [Qf_mv0, Qf_seed]; exact h)
          have g : cE (mv 0 0 0 (t3 u)) (mv 0 0 0 (t3 v)) = cC (t3 u) (t3 v) := cE_gE _ _
          rw [g] at k
          exact mv_mono u0 v0 (by rw [m, m']) (by rw [d1]; exact seed_le _) (by rw [d2]; exact seed_le _) k
  · -- expression in sum
    by_cases v0 : v = 0
    · rw [v0, Lf_nil] at h; exact absurd h Qf_cc
    refine ⟨v0, ?_⟩
    obtain ⟨o, -, g1, b1, b2⟩ := (fts_iff.mp hv).resolve_left v0
    rw [Lf_ne v0] at h
    have K : Emb (Qf u) (Qf (ato v)) ∨ Emb (Qf u) (Lf (tl v)) := by
      have drop (h : Emb (Qf u) (Qf (ato v)) ∨ Emb (Qf u) cc ∨ Emb (Qf u) (Lf (tl v))) : Emb (Qf u) (Qf (ato v)) ∨ Emb (Qf u) (Lf (tl v)) := h.imp_right fun h => h.resolve_left Qf_cc
      by_cases u0 : u = 0
      · rw [u0, Qf_seed] at h drop ⊢; exact drop (kgf h)
      obtain ⟨-, m | ⟨m, -⟩ | ⟨m, -⟩, -⟩ := (ft_iff.mp hu).resolve_left u0
      · rw [Qf_0 u0 m] at h drop ⊢
        rcases kff h with h | ⟨-, h, -⟩
        exacts [drop h, absurd h Qf_cc]
      · obtain ⟨j, l, -, e⟩ := Qf_m u0 m
        rw [e] at h drop ⊢; exact drop (kxf (mid l).1 h)
      · rw [Qf_3 u0 m] at h drop ⊢; exact drop (kgf h)
    rcases K with k | k
    · exact (ih _ (ato_lt v0) u).1 hu b1 k
    · obtain ⟨c0, k⟩ := (ih _ (tl_lt v0) u).2.1 hu b2 k
      have := ST_atom (g1.resolve_left c0)
      rw [cA_ne ((fts_iff.mp b2).resolve_left c0).1 o] at this
      exact cE_le k this
  · -- sum in expression
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, Qf_seed] at h; exact absurd h (Lf_zz u0)
    obtain ⟨-, sh', b1, b2, b3⟩ := (ft_iff.mp hv).resolve_left v0
    have S := S0' v0 hv hu
    have e := Lf_ne u0
    rcases sh' with m' | ⟨m', e1⟩ | ⟨m', e1, e2⟩
    · rw [Qf_0 v0 m'] at h; exact S h
    · obtain ⟨i, l', -, ev⟩ := Qf_m v0 m'
      rw [ev, e] at h; rw [e1, Qf_seed] at S
      have := kfm l' h; rw [← e] at this
      rcases this with h | h
      · exact cC_trans ((ih _ (t2_lt v0) u).2.2.1 hu b2 h) (one_mono (parts v0).2.1)
      · exact S h
    · have l : cE (mv 0 0 0 (t3 v)) v ≠ .gt := mv_mono (mv_ne _ _ _ _) v0 (by rw [hd_mv]; exact _root_.zero_le) (by rw [t1_mv]; exact seed_le _) (by rw [t2_mv]; exact seed_le _) (by rw [t3_mv, cC_refl]; simp)
      have into (h : Emb (Lf u) (ff zz zz (Lf (t3 v)))) : cC u (tm (v + 1) 0 0) ≠ .gt :=
        cC_trans (step0' ft_seed ft_seed b3 (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (pos_iff_ne_zero.mpr v0)) (ih _ (t3_lt v0)) hu (by rw [Qf_seed]; exact h)) (one_mono l)
      rw [e, Qf_3 v0 m'] at h
      have := kfg h; rw [← e] at this; exact into this
  · -- sum in sum
    by_cases u0 : u = 0
    · rw [u0]; exact cC_zero_le _
    by_cases v0 : v = 0
    · rw [v0, Lf_nil] at h; exact absurd h (Lf_cc u0)
    obtain ⟨o, d, -, a1, a2⟩ := (fts_iff.mp hu).resolve_left u0
    obtain ⟨o', d', -, b1, b2⟩ := (fts_iff.mp hv).resolve_left v0
    have x : xp u = 0 := by rw [d, xp_tm]
    have x' : xp v = 0 := by rw [d', xp_tm]
    have e := Lf_ne u0
    rw [e, Lf_ne v0] at h
    rcases kff h with (h | h | h) | ⟨h1, -, h3⟩
    · rw [← e] at h; exact cC_trans ((ih _ (ato_lt v0) u).2.2.1 hu b1 h) (one_le_sum v0 o')
    · exact absurd h nk_cc
    · rw [← e] at h; exact cC_trans ((ih _ (tl_lt v0) u).2.2.2 hu b2 h) (by rw [tl_lt_self (fts_go hv) v0]; simp)
    · rw [cC_ne u0 v0, ST_eq, cA_ne o o', x, x', cN_refl]
      exact sel_ne (sel_ne ((ih _ (ato_lt v0) _).1 a1 b1 h1) fun _ => by simp) fun _ => (ih _ (tl_lt v0) _).2.2.2 a2 b2 h3
theorem rf_all (v u : 𝔐.N) : Rf v u := strong2 (R := fun v u => Rf v u) sig_rf (fun _ ih u => rf_step ih u) v u
/-- **If the term of u is embedded in the term of v, then u ≤ v.** -/
theorem Qf_refl (hu : Ft u) (hv : Ft v) (h : Emb (Qf u) (Qf v)) : cE u v ≠ .gt := (rf_all v u).1 hu hv h

/-! ### The values are terms -/

theorem fu_cc : Fu (cc : 𝔐.N) := Uni.fu_iff.mpr (.inl rfl)
theorem fu_ff (a : Fu x) (b : Fu y) (c : Fu z) : Fu (ff x y z) := Uni.fu_iff.mpr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, a, b, c⟩))))
theorem fu_gg (a : Fu x) : Fu (gg x) := Uni.fu_iff.mpr (.inr (.inr (.inr (.inr ⟨_, rfl, a⟩))))
theorem fu_Qf' (u : 𝔐.N) : (Ft u → Fu (Qf u)) ∧ (Fts u → Fu (Lf u)) := by
  refine strong1 (R := fun u => (Ft u → Fu (Qf u)) ∧ (Fts u → Fu (Lf u))) (by rdd [sig_ft.ap1, sig_fts.ap1, sig_fu.ap1, fn_Qf.app1, fn_Lf.app1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0, Qf_seed]; exact fu_gg fu_cc
    obtain ⟨-, sh, a, b, c⟩ := (ft_iff.mp h).resolve_left u0
    have a := (ih _ (t1_lt u0)).1 a; have b := (ih _ (t2_lt u0)).1 b; have c := (ih _ (t3_lt u0)).2 c
    rcases sh with m | ⟨m, -⟩ | ⟨m, -⟩
    · rw [Qf_0 u0 m]; exact fu_ff a b c
    · obtain ⟨j, l, -, e⟩ := Qf_m u0 m
      have w := fu_ff (fu_gg fu_cc) b c
      rw [e]
      rcases l with rfl | rfl
      · exact Uni.fu_iff.mpr (.inr (.inl ⟨_, _, rfl, b, w⟩))
      · exact Uni.fu_iff.mpr (.inr (.inr (.inl ⟨_, _, rfl, b, w⟩)))
    · rw [Qf_3 u0 m]; exact fu_gg (fu_ff (fu_gg fu_cc) (fu_gg fu_cc) c)
  · by_cases u0 : u = 0
    · rw [u0, Lf_nil]; exact fu_cc
    obtain ⟨-, -, -, a, b⟩ := (fts_iff.mp h).resolve_left u0
    rw [Lf_ne u0]; exact fu_ff ((ih _ (ato_lt u0)).1 a) fu_cc ((ih _ (tl_lt u0)).2 b)

/-- **If each sequence of these terms has a good pair, then no sequence in F descends**, in every model of RCA₀. -/
theorem ft_of_fu (w : GoodPairs {t : 𝔐.N | Fu t} Emb) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ft (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := by
  rintro ⟨F, f, m, d⟩
  obtain ⟨G, h, e⟩ := Uni.comp_fun f fn_Qf
  obtain ⟨i, j, l, k⟩ := w G h fun n => by rw [e]; exact (fu_Qf' _).1 (m _)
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
  refine Qf_refl (m _) (m _) k ?_
  rw [cE_swap, down p]; rfl

/-! ### F as one class with a mark for expressions and sums -/

/-- 0 for expressions, 1 for sums. -/
def Hf (k x : 𝔐.N) : Prop := (k = 0 ∧ Ft x) ∨ (k = 1 ∧ Fts x)
theorem sig_hf : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Hf (v 0) (v 1) := by unfold Hf; rdd [sig_ft.ap1, sig_fts.ap1]
/-- One step of the recursion. -/
def HfStep (R : 𝔐.N → 𝔐.N → Prop) (k x : 𝔐.N) : Prop :=
  (k = 0 ∧ (x = 0 ∨ x = mv (hd x) (t1 x) (t2 x) (t3 x) ∧ (hd x = 0 ∨ ((hd x = 1 ∨ hd x = 1 + 1) ∧ t1 x = 0) ∨ (hd x = 1 + 1 + 1 ∧ t1 x = 0 ∧ t2 x = 0)) ∧ R 0 (t1 x) ∧ R 0 (t2 x) ∧ R 1 (t3 x))) ∨
  (k = 1 ∧ (x = 0 ∨ ¬ op x = 0 ∧ x = tm (op x) 0 (tl x) ∧ (tl x = 0 ∨ ¬ ST cE (tl x) x = .gt) ∧ R 0 (ato x) ∧ R 1 (tl x)))
theorem hf_iff {k x : 𝔐.N} : Hf k x ↔ HfStep Hf k x := by
  have a (y : 𝔐.N) : Hf 0 y ↔ Ft y := by simp [Hf, one_ne.symm]
  have b (y : 𝔐.N) : Hf 1 y ↔ Fts y := by simp [Hf, one_ne]
  rw [HfStep, a, a, a, b, b, show ((hd x = 0 ∨ ((hd x = 1 ∨ hd x = 1 + 1) ∧ t1 x = 0) ∨ (hd x = 1 + 1 + 1 ∧ t1 x = 0 ∧ t2 x = 0))) = Shf x from rfl]
  exact or_congr (and_congr_right fun _ => ft_iff) (and_congr_right fun _ => fts_iff)
end LogicUnity.CrossRepo.WeakBase.Fto

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn Ksw Swo Fto

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open Classical in
def dHf : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Hf (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R k x => HfStep R k x) (by unfold HfStep; dfr [DfF.mv, DfF.tm, DfF.op, DfF.ato, DfO.app2 dST, DfO.app2 dcE]) (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_hf) (fun _ _ _ _ => hf_iff) fun 𝔐 _ R R' k x h => by
    by_cases e : x = 0
    · simp [HfStep, e]
    · rw [HfStep, HfStep, h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (ato_lt e), h _ _ (tl_lt e)]
def dFt : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Ft (v 0 : 𝔐.N) :=
  (Df.ap2 (P := fun 𝔐 _ k x => Hf k x) dHf .zero (.var 0)).cast fun 𝔐 _ v _ => by simp [Hf, one_ne.symm]
def dFtLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => cE (v 0 : 𝔐.N) (v 1) = .lt := by dfr [DfO.app2 dcE]
/-- No sequence in F descends. -/
def dFtN : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ft (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt :=
  .noDesc (P := fun _ _ u => Ft u) (E := fun _ _ u v => cE u v = .lt) dFt dFtLt
/-- **No sequence in the system F descends**, as a sentence. -/
def ftSent : Sentence := dFtN.φ
/-- **What `ftSent` says in a model of RCA₀.** -/
theorem tru_ftSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ftSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ft (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := dFtN.tru_iff 𝔐
/-- **RCA₀ derives: if no sequence in F descends, then none in M_Γ.** -/
theorem ft_mg_prv : Prv RCA (ftSent ⟹ mgSent) := prv_imp dFtN dMgN fun 𝔐 _ w => fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => mg_ft (a n), b⟩
/-- **RCA₀ derives: if no sequence in K descends, then none in F.** -/
theorem kk_ft_prv : Prv RCA (kkSent ⟹ ftSent) := prv_imp dKkN dFtN fun 𝔐 _ w => fun ⟨F, f, a, b⟩ => w ⟨F, f, fun n => ft_kk (a n), b⟩
/-- **RCA₀ derives: Kruskal's theorem for all terms over c, g, h, k, f implies that no sequence in F descends.** -/
theorem fu_ft_prv : Prv RCA (fuSent ⟹ ftSent) := prv_imp dGfu dFtN fun 𝔐 _ w => ft_of_fu w
end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Fto.Qf_refl
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.ft_mg_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.kk_ft_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.fu_ft_prv
