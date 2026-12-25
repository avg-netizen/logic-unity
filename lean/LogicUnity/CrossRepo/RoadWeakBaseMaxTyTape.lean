import LogicUnity.CrossRepo.RoadWeakBaseMaxTyRow
import LogicUnity.CrossRepo.RoadWeakBaseGamUpFin
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndFin
import LogicUnity.CrossRepo.RoadWeakBaseExprCodType
import LogicUnity.CrossRepo.RoadFiniteProofUpChain

/-!
# WEAK BASE, maximal order types, part 3: the coverings of tapes, and the lowest row

On ℕ, for the tapes of the library. `Covers U V`: both tapes are recognized, and the tree of U is embedded in the tree of V.
* **`cod_max`**: covering on the canonical codes (`QiCode`) has the maximal order type φ(1,1,φ(ω,0)+1,0).
* **`rec_max`**: covering on all recognized tapes has the maximal order type φ(1,1,Γ₀+1,0).
* **`nt_max`**: the terms over c, g, h, k, f in which the second place of each k contains neither g nor f (`KTm.Ok`): also φ(1,1,Γ₀+1,0).
* **`gf_max`**: the terms over c, g, f (`KTm.NoHK`): φ(1,0,1,0), the order type of the canonical codes themselves (`cod_type`).
-/

namespace LogicUnity.CrossRepo.WeakBase.MaxTy
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase Ordinal RCA0 Ktc Uni
open LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Std.Lad
open LogicUnity.CrossRepo.WeakBase.Std.Mt (K Q A A_eps A_pos)
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.RoadFiniteProof.Reduce (Covers Recognized code_recognized)
open scoped Ordinal

set_option autoImplicit false

/-! ### Covering of the canonical codes -/

theorem rec_std (U : TrackA.Raw.Pat) : Rcg (ct U) ↔ Recognized U := by
  rw [Rcg, prs_std, Ne, oc_zero, Recognized, Option.isSome_iff_ne_none]
/-- Covering on recognized tapes. -/
def cvR (U V : {U : TrackA.Raw.Pat // Recognized U}) : Prop := Covers U.1 V.1
/-- Covering on canonical codes. -/
def cvC (U V : QiCode) : Prop := Covers U.1 V.1
instance : IsPreorder {U : TrackA.Raw.Pat // Recognized U} cvR where
  refl U := (RoadFiniteProof.Up.covers_iff_emb _ _).mpr ⟨U.2, U.2, Four.Emb.refl _⟩
  trans U V W h k := by
    have h := (RoadFiniteProof.Up.covers_iff_emb _ _).mp h
    have k := (RoadFiniteProof.Up.covers_iff_emb _ _).mp k
    exact (RoadFiniteProof.Up.covers_iff_emb _ _).mpr ⟨h.1, k.2.1, h.2.2.trans k.2.2⟩
instance : IsPreorder QiCode cvC := pre (r := cvR) inferInstance fun U : QiCode => ⟨U.1, code_recognized U⟩

section
open NxE.Clo
/-- The step from tapes to terms in `covc_good_fkk`. -/
theorem jk_cov {s t : Q} (hs : Fk s) (ht : Fk t) (e : Cov (prt (Jk 0 s)) (prt (Jk 0 t))) : Exk s t := by
  have hi := Jk_leg hs 0
  have hj := Jk_leg ht 0
  have L {p : Q} (h : Leg p) : Ls (prt p) := by unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can h) 0).1.1
  have k := (Rco.cov_rows (Urd.leg_can hi) (Urd.leg_can hj) (Urd.prs_rows (Urd.leg_can hi)).2.symm (Urd.prs_rows (Urd.leg_can hj)).2.symm (L hi) (L hj) (rcg_of_cod (Urd.cod_print hi)) (rcg_of_cod (Urd.cod_print hj))).mp e
  rw [Jk_can hs, Jk_can ht] at k
  exact Zk_refk hs ht k
/-- **The maximal order type of the covering of the canonical codes is φ(1,1,φ(ω,0)+1,0).** -/
theorem cod_max : MaxType cvC (phi 1 1 (veblen ω 0 + 1) 0) := by
  obtain ⟨f, o⟩ := ml_rank
  let S : Cue.UpSys standard := Cup.Box.upSys Cup.Box.dw
  have T (U : QiCode) : S.T (S.tm (ct U.1)) := S.tm_T _ (cod_std.mpr ⟨U, rfl⟩)
  have cv {U V : QiCode} (h : S.le (S.tm (ct U.1)) (S.tm (ct V.1))) : cvC U V := (cov_std _ _).mp (S.tm_cov _ _ (cod_std.mpr ⟨U, rfl⟩) (cod_std.mpr ⟨V, rfl⟩) h)
  refine row o (phi_eps (by simp) _) S.Nm (fun W x => S.In (S.tm (ct x.1)) W) S.val S.val_ml (fun t => ?_) (fun W t n m => ?_)
    (fun u x => ct x.1 = prt (Jk 0 (Qk u))) (fun u _ => cod_std.mp (Urd.cod_print (Jk_leg (fk_Qk' u).1 0))) fun u v x y hu hv a b h => ?_
  · by_cases c : S.tm (ct t.1) = S.c
    · exact .inl fun x => cv (by rw [c]; exact S.c_le _ (T x))
    · exact .inr ⟨_, S.first _ (T t) c, fun x k => S.mem_quo _ _ _ (.inl rfl) (T x) (T t) (S.in_W0 _ (T x)) (S.in_W0 _ (T t)) fun h => k (cv h)⟩
  · by_cases c : S.tm (ct t.1) = S.c
    · exact .inl fun x => cv (by rw [c]; exact S.c_le _ (T x))
    · exact .inr ⟨_, (S.down _ _ (T t) c n m).1, (S.down _ _ (T t) c n m).2, fun x a k => S.mem_quo _ _ _ (.inr n) (T x) (T t) a m fun h => k (cv h)⟩
  · have e := (cov_std _ _).mpr h
    rw [a, b] at e
    exact Qk_refl hu hv (jk_cov (fk_Qk' u).1 (fk_Qk' v).1 e)
end

/-! ### Covering of all recognized tapes -/

/-- The names behind the recognized tapes. -/
noncomputable def SG : Gup.UpSys standard := letI := Gup.Rk.theLS standard; Gup.Box.upSys Gup.Box.down_all
theorem nt_top (t : Q) (ht : Nt t) : (∀ x, Nt x → Emb t x) ∨ ∃ W, SG.Nm W ∧ ∀ x, Nt x → ¬ Emb t x → SG.In x W := by
  by_cases c : t = cc
  · exact .inl fun x hx => by rw [c]; exact c_emb sig_all sig_lab hx
  · exact .inr ⟨_, SG.first _ ht c, fun x hx k => SG.mem_quo _ _ _ (.inl rfl) hx ht (SG.in_W0 _ hx) (SG.in_W0 _ ht) k⟩
theorem nt_step (W t : Q) (n : SG.Nm W) (ht : Nt t) (m : SG.In t W) : (∀ x, Nt x → Emb t x) ∨ ∃ W', SG.Nm W' ∧ cE (SG.val W') (SG.val W) = .lt ∧ ∀ x, Nt x → SG.In x W → ¬ Emb t x → SG.In x W' := by
  by_cases c : t = cc
  · exact .inl fun x hx => by rw [c]; exact c_emb sig_all sig_lab hx
  · exact .inr ⟨_, (SG.down _ _ ht c n m).1, (SG.down _ _ ht c n m).2, fun x hx a k => SG.mem_quo _ _ _ (.inr n) hx ht a m k⟩
/-- **The maximal order type of the terms in which the second place of each k contains neither g nor f is φ(1,1,Γ₀+1,0).** -/
theorem nt_max : MaxType (fun a b : {s : KTm // s.Ok} => KTm.Le a.1 b.1) (phi 1 1 (Γ₀ + 1) 0) := by
  obtain ⟨f, o⟩ := mg_rank
  exact rowC o (phi_eps (by simp) _) (D := Nt) (E := Emb) (fun s => s.1.cod) (fun s => (nt_cod_std _).mpr ⟨s.1, s.2, rfl⟩)
    (fun t h => by obtain ⟨s, p, e⟩ := (nt_cod_std t).mp h; exact ⟨⟨s, p⟩, e⟩) (fun _ _ => le_std.symm)
    SG.Nm (fun W x => SG.In x W) SG.val SG.val_mg nt_top nt_step Ntg.Qg (fun u _ => (Ntg.nt_Qg' u).1) fun _ _ hu hv h => Ntg.Qg_refl hu hv h
/-- The tape of a term is one of the library. -/
theorem tape_ex (t : Q) (h : Nt t) : ∃ U : {U : TrackA.Raw.Pat // Recognized U}, ct U.1 = app stm (RR 0 (G t)) := by
  obtain ⟨p, -, e⟩ := leg_std.mp (G_leg h)
  have k : app stm (RR 0 (G t)) = ct (BOPath.Above.Product.stem ++ p.rows (TapeText.T 0)) := by
    rw [← e, stm_std, show (0 : Q) = nn 0 from rfl, RR_std, ct_app]
  exact ⟨⟨_, (rec_std _).mp (by rw [← k]; exact (Urd.prs_rows (G_leg h)).1)⟩, k.symm⟩
/-- **The maximal order type of the covering of all recognized tapes is φ(1,1,Γ₀+1,0).** -/
theorem rec_max : MaxType cvR (phi 1 1 (Γ₀ + 1) 0) := by
  obtain ⟨f, o⟩ := mg_rank
  let d (U : {U : TrackA.Raw.Pat // Recognized U}) : Q := D (sh (srcT (ct U.1)))
  have T (U : {U : TrackA.Raw.Pat // Recognized U}) : Nt (d U) := D_nt (M_sh (srcT_leg _)).1
  have cv {U V : {U : TrackA.Raw.Pat // Recognized U}} (h : Emb (d U) (d V)) : cvR U V :=
    (cov_std _ _).mp ⟨(rec_std _).mpr U.2, (rec_std _).mpr V.2, D_refl (M_sh (srcT_leg _)).1 (M_sh (srcT_leg _)).1 h⟩
  refine row o (phi_eps (by simp) _) SG.Nm (fun W x => SG.In (d x) W) SG.val SG.val_mg
    (fun t => (nt_top _ (T t)).imp (fun k x => cv (k _ (T x))) fun ⟨W, n, k⟩ => ⟨W, n, fun x c => k _ (T x) fun h => c (cv h)⟩)
    (fun W t n m => (nt_step W _ n (T t) m).imp (fun k x => cv (k _ (T x))) fun ⟨W', n', l, k⟩ => ⟨W', n', l, fun x a c => k _ (T x) a fun h => c (cv h)⟩)
    (fun u x => ct x.1 = app stm (RR 0 (G (Ntg.Qg u)))) (fun u _ => tape_ex _ (Ntg.nt_Qg' u).1) fun u v x y hu hv a b h => ?_
  have e := (cov_std _ _).mpr h
  rw [a, b] at e
  have hi := G_leg (Ntg.nt_Qg' u).1
  have hj := G_leg (Ntg.nt_Qg' v).1
  have L {p : Q} (h : Leg p) : Ls (app stm (RR 0 p)) := Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ h 0).1.1
  exact Ntg.Qg_refl hu hv (Y_refl (Ntg.nt_Qg' u).1 (Ntg.nt_Qg' v).1 ((Rco.cov_rows hi hj (Urd.prs_rows hi).2.symm (Urd.prs_rows hj).2.symm (L hi) (L hj) (Urd.prs_rows hi).1 (Urd.prs_rows hj).1).mp e))

/-! ### The terms over c, g, f -/

theorem cod_type : type (before : QiCode → QiCode → Prop) = phi 1 0 1 0 := Calibration.qi_type.trans Std.Mt.xi_eq
theorem gf_top (t : Q) (ht : Kcn.Tgf t) : (∀ x, Kcn.Tgf x → Emb t x) ∨ ∃ W, Wob.Nm W ∧ ∀ x, Kcn.Tgf x → ¬ Emb t x → Wob.Q x W ≠ 0 := by
  by_cases c : t = cc
  · exact .inl fun x hx => by rw [c]; exact c_emb Kcn.sig_gf sig_all hx
  · exact .inr ⟨_, Wob.nm_top ht c, fun x hx k => (Wob.quo_mem ht hx (Wob.mem_top ht) (Wob.mem_top hx) k).2⟩
/-- **The maximal order type of the terms over c, g, f is φ(1,0,1,0)**, that of the order of the canonical codes. -/
theorem gf_max : MaxType (fun a b : {s : KTm // s.NoHK} => KTm.Le a.1 b.1) (phi 1 0 1 0) := by
  have e : ω ^ phi 1 0 1 0 = phi 1 0 1 0 := phi_eps (by simp) _
  have T (s : {s : KTm // s.NoHK}) : Kcn.Tgf s.1.cod := (tgf_std _).mpr ⟨s.1, s.2, rfl⟩
  choose B hB using fun W : Q => cod_std.mp (Wob.cod_cdV W)
  let S : Names (fun a b : {s : KTm // s.NoHK} => KTm.Le a.1 b.1) (phi 1 0 1 0) :=
    { N := {W // Wob.Nm W}
      In := fun W x => Wob.Q x.1.cod W.1 ≠ 0
      val := fun W => 1 + typein before (B W.1)
      pos := fun W => lt_of_lt_of_le zero_lt_one le_self_add
      lt := fun W => eps_add e (one_lt_eps e) (by rw [← cod_type]; exact typein_lt_type _ _)
      top := fun t => (gf_top _ (T t)).imp (fun k x => le_std.mp (k _ (T x))) fun ⟨W, n, k⟩ => ⟨⟨W, n⟩, fun x c => k _ (T x) fun h => c (le_std.mp h)⟩
      step := fun W t m => by
        by_cases c : t.1.cod = cc
        · exact .inl fun x => le_std.mp (by rw [c]; exact c_emb Kcn.sig_gf sig_all (T x))
        · have k := Wob.V_quo (T t) c m W.2
          refine .inr ⟨⟨_, k.2⟩, (add_lt_add_iff_left 1).mpr ((typein_lt_typein _).mpr ?_), fun x a n => (Wob.quo_mem (T t) (T x) m a fun h => n (le_std.mp h)).2⟩
          rw [← clt_std, hB, hB, Wob.cdV_lt]; exact k.1 }
  have en (a : Set.Iio (phi 1 0 1 0)) : ∃ C : QiCode, typein before C = a.1 := typein_surj _ (by rw [cod_type]; exact a.2)
  choose C hC using en
  choose x hx kx using fun a => (tgf_std _).mp (WoK.tgf_Qs (can (srcT (ct (C a).1))))
  refine maxType S (zero_lt_one.trans (one_lt_eps e)) (fun a => ⟨x a, hx a⟩) fun a b h => ?_
  have h := le_std.mpr h
  rw [kx, kx] at h
  have n := WoK.Qs_refl (Urd.leg_can (srcT_leg _)) (Urd.leg_can (srcT_leg _)) h
  by_contra l
  rw [not_le] at l
  exact n ((clt_std _ _).mpr ((typein_lt_typein before).mp (by rw [hC, hC]; exact l)))

end LogicUnity.CrossRepo.WeakBase.MaxTy
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.cod_max
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.rec_max
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.nt_max
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.gf_max
