import LogicUnity.CrossRepo.RoadWeakBaseKtOrdF

/-!
# WEAK BASE, the systems M_Γ, F and K one above the other

* **`mg_kapF`: each expression of M_Γ is below κ₁ = ⟨2; 0, G([Γ,0]); []⟩** (`kapF`), a member of F (`ft_kapF`).
* **`ft_kapK`: each expression of F is below κ₂ = ⟨3; 0, G([]); []⟩** (`kapK`), a member of K (`kk_kapK`).
* `ftSent_nat`: no sequence in F descends, on ℕ.

These are the heights for the two separations in `RoadWeakBaseKtOrdAEnd` and `RoadWeakBaseKtOrdBEnd`. Made by script from `RoadWeakBaseNtOrdSys`, except the stages of F.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fto
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Swo (seed_le cE_le lt_le)
open Cml (seed_lt)
open Ntg (Mg Mgs mg_iff mgs_iff sig_mg sig_mgs gam gam_ne mg_gam)
open Kto (Kk kk_mv kk_seed kks_nil)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### M_Γ below a member of F -/

theorem mg_top_all (v0 : v ≠ 0) (hv : hd v = 1 + 1) (e1 : t1 v = 0) (e2 : cE gam (t2 v) = .lt) (u : 𝔐.N) : (Mg u → cE u v = .lt) ∧ (Mgs u → cC u (tm (v + 1) 0 0) = .lt) := by
  refine strong1 (R := fun u => (Mg u → cE u v = .lt) ∧ (Mgs u → cC u (tm (v + 1) 0 0) = .lt)) (by unfold tm; odd [ofn_cE.app2, ofn_cC.app2, sig_mg.ap1, sig_mgs.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact seed_lt v0
    obtain ⟨e, sh, a, b, c⟩ := (mg_iff.mp h).resolve_left u0
    have a := (ih _ (t1_lt u0)).1 a; have b := (ih _ (t2_lt u0)).1 b; have c := (ih _ (t3_lt u0)).2 c
    have k3 : s3 u v = .lt := by rw [s3_eq]; exact c
    have k1 : s1 u v = .lt := by
      simp only [s1, S1, S2, a, b, sel_lt]; exact k3
    have low (l : hd u < hd v) : cE u v = .lt := by rw [cE_ne u0 v0, if_pos l, k1]
    rcases sh with m | ⟨m, -⟩ | ⟨m, d1, d2⟩
    · exact low (by rw [m, hv]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _))
    · exact low (by rw [m, hv]; exact lt_succ_self _)
    · rw [cE_ne u0 v0, m, hv, if_neg (lt_irrefl _), if_neg (lt_irrefl _), d1, e1, cE_refl, sel_eq, (cE_T3 _ gam _).2.2.1 d2 e2, sel_lt, k3]
  · by_cases u0 : u = 0
    · rw [u0]; exact cC_zero (tm_ne _ _ _)
    obtain ⟨o, -, -, a, -⟩ := (mgs_iff.mp h).resolve_left u0
    rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA_ne o (by rw [op_tm]; exact succ_ne_zero _), ato_tm, pd_succ, (ih _ (ato_lt u0)).1 a]; rfl
/-- **Each expression of M_Γ is below each ⟨2;0,q;s⟩ with Γ < q.** -/
theorem mg_top (h : Mg u) (q0 : cE gam q = .lt) : cE u (mv (1 + 1) 0 q s) = .lt :=
  (mg_top_all (mv_ne _ _ _ _) (hd_mv _ _ _ _) (t1_mv _ _ _ _) (by rw [t2_mv]; exact q0) u).1 h
/-- G([Γ, 0]) = ⟨0;0,0;[Γ, seed]⟩. -/
noncomputable def gam1 : 𝔐.N := mv 0 0 0 (tm (gam + 1) 0 (tm (0 + 1) 0 0))
theorem ft_gam1 : Ft (gam1 : 𝔐.N) := by
  refine ft_mv.mpr ⟨.inl rfl, ft_seed, ft_seed, fts_cons (mg_ft mg_gam) (fts_one ft_seed) (.inr ?_)⟩
  rw [ST_eq, cA_ne (by rw [op_tm]; exact succ_ne_zero _) (by rw [op_tm]; exact succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ, seed_lt (show (gam : 𝔐.N) ≠ 0 from mv_ne _ _ _ _), sel_lt]; simp
theorem gam_gam1 : cE gam (gam1 : 𝔐.N) = .lt := by
  have p := (parts (mv_ne (𝔐 := 𝔐) 0 0 0 (tm (gam + 1) 0 (tm (0 + 1) 0 0)))).2.2.2
  rw [t3_mv, cC_ne (tm_ne _ _ _) (tm_ne _ _ _), ST_eq, cA_ne (by rw [op_tm]; exact succ_ne_zero _) (by rw [op_tm]; exact succ_ne_zero _), ato_tm, ato_tm, pd_succ, pd_succ, xp_tm, xp_tm, cN_refl, tl_tm, tl_tm] at p
  have n : cC (tm (0 + 1) 0 0) (0 : 𝔐.N) = .gt := by rw [cC_swap, cC_zero (tm_ne _ _ _)]; rfl
  rw [n] at p
  show cE gam (mv 0 0 0 (tm (gam + 1) 0 (tm (0 + 1) 0 0))) = .lt
  revert p; cases cE gam (mv 0 0 0 (tm (gam + 1) 0 (tm (0 + 1) 0 (0 : 𝔐.N)))) <;> simp
/-- **κ₁ = ⟨2; 0, G([Γ,0]); []⟩**, a member of F above all of M_Γ. -/
noncomputable def kapF : 𝔐.N := mv (1 + 1) 0 gam1 0
theorem ft_kapF : Ft (kapF : 𝔐.N) := ft_mv.mpr ⟨.inr (.inl ⟨.inr rfl, rfl⟩), ft_seed, ft_gam1, fts_nil⟩
theorem mg_kapF (h : Mg u) : cE u kapF = .lt := mg_top h gam_gam1

/-! ### F below a member of K -/

theorem ft_top_all (v0 : v ≠ 0) (hv : hd v = 1 + 1 + 1) (e1 : t1 v = 0) (e2 : t2 v ≠ 0) (u : 𝔐.N) : (Ft u → cE u v = .lt) ∧ (Fts u → cC u (tm (v + 1) 0 0) = .lt) := by
  refine strong1 (R := fun u => (Ft u → cE u v = .lt) ∧ (Fts u → cC u (tm (v + 1) 0 0) = .lt)) (by unfold tm; odd [ofn_cE.app2, ofn_cC.app2, sig_ft.ap1, sig_fts.ap1]) (fun u ih => ⟨fun h => ?_, fun h => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0]; exact seed_lt v0
    obtain ⟨e, sh, a, b, c⟩ := (ft_iff.mp h).resolve_left u0
    have a := (ih _ (t1_lt u0)).1 a; have b := (ih _ (t2_lt u0)).1 b; have c := (ih _ (t3_lt u0)).2 c
    have k3 : s3 u v = .lt := by rw [s3_eq]; exact c
    have k1 : s1 u v = .lt := by
      simp only [s1, S1, S2, a, b, sel_lt]; exact k3
    have low (l : hd u < hd v) : cE u v = .lt := by rw [cE_ne u0 v0, if_pos l, k1]
    rcases sh with m | ⟨m | m, -⟩ | ⟨m, d1, d2⟩
    · exact low (by rw [m, hv]; exact lt_of_le_of_lt _root_.zero_le (lt_succ_self _))
    · exact low (by rw [m, hv]; exact (lt_succ_self _).trans (lt_succ_self _))
    · exact low (by rw [m, hv]; exact lt_succ_self _)
    · rw [cE_ne u0 v0, m, hv, if_neg (lt_irrefl _), if_neg (lt_irrefl _), d1, e1, cE_refl, sel_eq, d2, seed_lt e2, sel_lt, k3]
  · by_cases u0 : u = 0
    · rw [u0]; exact cC_zero (tm_ne _ _ _)
    obtain ⟨o, -, -, a, -⟩ := (fts_iff.mp h).resolve_left u0
    rw [cC_ne u0 (tm_ne _ _ _), ST_eq, cA_ne o (by rw [op_tm]; exact succ_ne_zero _), ato_tm, pd_succ, (ih _ (ato_lt u0)).1 a]; rfl
/-- **Each expression of F is below each ⟨3;0,q;s⟩ with q not the seed.** -/
theorem ft_top (h : Ft u) (q0 : q ≠ 0) : cE u (mv (1 + 1 + 1) 0 q s) = .lt :=
  (ft_top_all (mv_ne _ _ _ _) (hd_mv _ _ _ _) (t1_mv _ _ _ _) (by rw [t2_mv]; exact q0) u).1 h
/-- **κ₂ = ⟨3; 0, G([]); []⟩**, a member of K above all of F. -/
noncomputable def kapK : 𝔐.N := mv (1 + 1 + 1) 0 (mv 0 0 0 0) 0
theorem kk_kapK : Kk (kapK : 𝔐.N) := kk_mv.mpr ⟨(lt_sig4 (𝔐 := 𝔐)).2.2.2, kk_seed, kk_mv.mpr ⟨(lt_sig4 (𝔐 := 𝔐)).1, kk_seed, kk_seed, kks_nil⟩, kks_nil⟩
theorem ft_kapK (h : Ft u) : cE u kapK = .lt := ft_top h (mv_ne _ _ _ _)
end LogicUnity.CrossRepo.WeakBase.Fto

/-! ### On ℕ -/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above.Product RCA0 Fto

set_option autoImplicit false

local notation "EE" => (fun x : Ordinal.{0} => Ordinal.epsilon x)

/-- **On ℕ each member of F is the code of an expression with sorted sums**, and the same for sums. -/
theorem ft_expr (x : ℕ) : (Ft (show standard.N from x) → ∃ u : Expr, ce u = x ∧ u.WF EE) ∧ (Fts (show standard.N from x) → ∃ s : Cnf, cs s = x ∧ cnfSorted EE s) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨.seed, x0.symm, trivial⟩
      · obtain ⟨e, -, a, b, c⟩ := (ft_iff.mp h).resolve_left x0
        obtain ⟨p, hp, wp⟩ := (ih _ (t1_lt x0)).1 a
        obtain ⟨q, hq, wq⟩ := (ih _ (t2_lt x0)).1 b
        obtain ⟨s, hs, ws⟩ := (ih _ (t3_lt x0)).2 c
        exact ⟨.move (hd (show standard.N from x)) p q s, by rw [ce, hp, hq, hs]; exact e.symm, wp, wq, ws.1, ws.2⟩
    · by_cases x0 : (show standard.N from x) = 0
      · exact ⟨[], x0.symm, trivial, trivial⟩
      · obtain ⟨o, e, g, a, b⟩ := (fts_iff.mp h).resolve_left x0
        obtain ⟨u, hu, wu⟩ := (ih _ (ato_lt x0)).1 a
        obtain ⟨s, hs, ws⟩ := (ih _ (tl_lt x0)).2 b
        obtain ⟨f, hf⟩ := (nf_std _).mp (nf_iff.mpr (.inl rfl) : NF (0 : standard.N))
        have ex : cs ((some u, f) :: s) = x := by rw [cs, hu, hs, hf, ato, pd_add o]; exact e.symm
        refine ⟨(some u, f) :: s, ex, ⟨wu, ws.1⟩, ?_⟩
        cases s with
        | nil => trivial
        | cons y t =>
          obtain ⟨o', f'⟩ := y
          refine ⟨?_, ws.2⟩
          have g := g.resolve_left (by rw [← hs, cs_zero]; simp)
          rw [← hs, show (show standard.N from x) = cs ((some u, f) :: (o', f') :: t) from ex.symm, ST_std] at g
          have c := cmpOptExp_spec epsilon_jump (o₁ := o') (o₂ := some u) (e₁ := f') (e₂ := f) (cnfSorted_head_opt_wf ws) wu
          revert g c; cases cmpOptExp o' f' (some u) f
          · exact fun _ c => le_of_lt c
          · exact fun _ c => le_of_eq c
          · exact fun g => (g rfl).elim
/-- **`ftSent` is true on ℕ.** -/
theorem ftSent_nat : Tru standard Uni.ftSent := (Uni.tru_ftSent _).mpr fun ⟨F, f, p, r⟩ => by
  choose g e w using fun n : ℕ => (ft_expr _).1 (p n)
  obtain ⟨n, no⟩ := WellFounded.not_rel_apply_succ (r := fun a b : Ordinal.{0} => a < b) fun n => (g n).val EE
  refine no ?_
  have c := cmpExpr_spec epsilon_jump (w (n + 1)) (w n)
  rw [← cE_std, e, e, show cE (f.val (n + 1 : ℕ)) (f.val n) = .lt from r n] at c
  exact c
end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Fto.mg_kapF
#print axioms LogicUnity.CrossRepo.WeakBase.Fto.ft_kapK
#print axioms LogicUnity.CrossRepo.WeakBase.Std.ftSent_nat
