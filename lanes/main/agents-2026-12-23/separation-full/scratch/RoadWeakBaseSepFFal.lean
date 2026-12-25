import RoadWeakBaseSepFTre
import LogicUnity.CrossRepo.RoadWeakBaseSepRed

/-!
# WEAK BASE, the system S with transfinite induction along all canonical codes: a closed tree for each instance of a true formula ¬Λ(m,n), in every model of RCA₀

Λ(m,n) is ∃k θ(k,m,n), θ bounded. If m is not a canonical code before the canonical code n, then ¬θ(k,m,n) is true for each number k, and PAT has a coded derivation of it (`bdd_comp` of `RoadWeakBaseSigComp`), which is also a derivation of S (`der_emb`).
* `wq ρ m n k`: such a derivation, a function of the model.
* `dO_pat`: a derivation of PAT has a height below `GG` and the bound 0 for the quantifiers over sets.
* **`fq ρ m n k`**: the tree for ¬θ(k,m,n); **`fq_spec`**. `NL_cj`, `sub_NL`: ¬Λ(m,n) is ∀k ¬θ(k,m,n), on evaluated codes. `ev_LC`: the value of the code of Λ does not depend on the assignment.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepF
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Syn (Fml Bdd nil cns)
open LogicUnity.CrossRepo.WeakBase.Unprov (go gc nm cd_nm fn_nm nm_zero nm_succ gen gc_ex ins_go nn_gc fm_gc fm_go bnd)
variable {𝔐 : Model.{0}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The matrix of Λ -/

/-- The bounded matrix: Λ is ∃k θ. -/
noncomputable def thL : Fml Syn.Tm 3 0 := lam_shape.choose
theorem bdd_thL : Bdd thL := lam_shape.choose_spec.1
theorem lam_ex : lam = thL.ex := lam_shape.choose_spec.2
/-- The code of ¬θ(k,m,n) with numerals. -/
noncomputable def nth (m n k : 𝔐.N) : 𝔐.N := Gtz.ins (nm k) 0 (Gtz.ng (go (cns (nm m) (cns (nm n) nil)) thL))
theorem cd1 (n : 𝔐.N) : ∀ i, Gtz.Std.Cd ((cns (nm n) nil : Fin 1 → 𝔐.N) i) := fun i => Fin.cases (cd_nm n) (fun i => i.elim0) i
theorem cd3 (m n : 𝔐.N) : ∀ i, Gtz.Std.Cd ((cns (nm m) (cns (nm n) nil) : Fin 2 → 𝔐.N) i) := fun i => Fin.cases (cd_nm m) (cd1 n) i
theorem nth_eq (m n k : 𝔐.N) : nth m n k = Gtz.ng (gc (cns (nm k) (cns (nm m) (cns (nm n) nil))) thL) := (ins_go (cd3 m n) thL (nm k)).2
/-- **PAT derives ¬θ(k,m,n), if Λ(m,n) is false.** -/
theorem dv_nth {m n : 𝔐.N} (h : ¬ Lam m n) (k : 𝔐.N) : ∃ d, Gtz.Der d ∧ ∀ X, Mem X (Gtz.need d) → X = nth m n k := by
  have q : ¬ Syn.Sat thL (cns k (cns m (cns n nil))) (nil : Fin 0 → 𝔐.sets) := fun s => h ((sat_lam 𝔐 (cns m (cns n nil)) nil).mp (by rw [lam_ex]; exact Syn.sat_ex.mpr ⟨k, s⟩))
  have := (LogicUnity.CrossRepo.WeakBase.Unprov.bdd_comp gen bdd_thL rfl (cns k (cns m (cns n nil))) nil).2 q
  rw [nth_eq]
  rwa [show (fun i => nm (cns k (cns m (cns n nil)) i)) = (cns (nm k) (cns (nm m) (cns (nm n) nil)) : Fin 3 → 𝔐.N) from funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i) i] at this

/-! ### ¬Λ(m,n) as an evaluated code -/

theorem ev_nm (ρ x : 𝔐.N) : ev ρ (nm x) = cst x := by
  refine strong1 (R := fun x => ev ρ (nm x) = cst x) (by gdd [fn_ev.app2, fn_nm.app1]) (fun x ih => ?_) x
  rcases zero_or_succ x with rfl | ⟨y, rfl⟩
  · rw [nm_zero]; exact ev_cst _ _
  · rw [nm_succ, ev_Ad (ih y (lt_succ_self y)) (ev_Sc (ev_cst ρ 0)), _root_.zero_add]
theorem NL_eq (ρ m n : 𝔐.N) : NL ρ m n = Al (ev ρ (Gtz.ng (go (cns (nm m) (cns (nm n) nil)) thL))) := by
  rw [NL, ← ev_ins (ev_nm ρ n), ← ev_ins (ev_nm ρ m), ← lc_s, lc_eq, ins_emb (fm_go (cd1 n) lam).1]
  have := (ins_go (cd1 n) lam (nm m)).1
  rw [show Gtz.ins (nm m) 0 (go (cns (nm n) nil) lam) = gc (cns (nm m) (cns (nm n) nil)) lam from this, ← ev_ng, ng_emb (fm_gc (cd3 m n) lam), lam_ex, gc_ex, Gtz.ng_Ex, ev_Al]
theorem NL_cj (ρ m n : 𝔐.N) : Cj (NL ρ m n) := by rw [NL_eq]; exact cj_Al
/-- The part number k of ¬Λ(m,n) is the value of ¬θ(k,m,n). -/
theorem sub_NL (ρ m n k : 𝔐.N) : Sub (NL ρ m n) k = ev ρ (nth m n k) := by rw [NL_eq, sub_Al, nth, ← ins_emb (fm_go (cd3 m n) thL).2, ev_ins (ev_nm ρ k)]
/-- The value of the code of Λ does not depend on the assignment. -/
theorem ev_LC {ρ a n : 𝔐.N} : ev (upd ρ (fv a) n) LC = ev ρ LC := by
  refine ev_upd _ (mt (oc_emb fm_LC.1 a).mp ?_)
  rw [LC]; exact (LogicUnity.CrossRepo.WeakBase.Sep.oc_cF lam fun i j => Fin.cases (by simp [bnd, Gtz.Std.oc_bv]) (fun i => Fin.cases (by simp [bnd, Gtz.Std.oc_bv]) (fun i => i.elim0) i) i).1

/-! ### The derivations as a function -/

theorem wq_ex : ∃ g : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => g (v 0)) ∧ ∀ x, Lam (fst (snd x)) (fst (snd (snd x))) ∨
    (Gtz.Der (g x) ∧ ∀ X, X < Gtz.need (g x) → Mem X (Gtz.need (g x)) → ev (fst x) X = Sub (NL (fst x) (fst (snd x)) (fst (snd (snd x)))) (snd (snd (snd x)))) := by
  refine LogicUnity.CrossRepo.WeakBase.Res.fn_ch (R := fun x d => Lam (fst (snd x)) (fst (snd (snd x))) ∨
    (Gtz.Der d ∧ ∀ X, X < Gtz.need d → Mem X (Gtz.need d) → ev (fst x) X = Sub (NL (fst x) (fst (snd x)) (fst (snd (snd x)))) (snd (snd (snd x)))))
    (by gdd [sig_Lam.ap2, Gtz.sig_der.ap1, Gtz.fn_need.app1, sig_mem.ap2, fn_ev.app2, fn_Sub.app2, fn_NL.app3]) fun x => ?_
  by_cases h : Lam (fst (snd x)) (fst (snd (snd x)))
  · exact ⟨0, .inl h⟩
  · obtain ⟨d, a, b⟩ := dv_nth h (snd (snd (snd x)))
    exact ⟨d, .inr ⟨a, fun X _ m => by rw [b X m, sub_NL]⟩⟩
/-- **A derivation in PAT of ¬θ(k,m,n).** -/
noncomputable def wq (ρ m n k : 𝔐.N) : 𝔐.N := wq_ex.choose (pair ρ (pair m (pair n k)))
theorem fn_wq : Fn fun v : Fin 4 → 𝔐.N => wq (v 0) (v 1) (v 2) (v 3) := (wq_ex.choose_spec.1).app1 (F := wq_ex.choose) (by rdd)
theorem wq_spec {m n : 𝔐.N} (h : ¬ Lam m n) (ρ k : 𝔐.N) : Gtz.Der (wq ρ m n k) ∧ ∀ X, Mem X (Gtz.need (wq ρ m n k)) → ev ρ X = Sub (NL ρ m n) k := by
  have := wq_ex.choose_spec.2 (pair ρ (pair m (pair n k)))
  simp only [fst_pair, snd_pair] at this
  obtain ⟨a, b⟩ := this.resolve_left h
  exact ⟨a, fun X q => b X (mem_lt q) q⟩

/-! ### Derivations of PAT in the system -/

theorem der_pat (d : 𝔐.N) (h : Gtz.Der d) : Der d := der_s d (der_emb h).1
theorem need_pat (d : 𝔐.N) (h : Gtz.Der d) : need d = Gtz.need d := (need_s d (der_emb h).1).trans (der_emb h).2.1
/-- **The height of a derivation of PAT is below `GG`, and its bound is 0.** -/
theorem dO_pat (d : 𝔐.N) : Gtz.Der d → vLt (dO d) GG ∧ dh d = 0 := by
  refine strong1 (R := fun d => Gtz.Der d → vLt (dO d) GG ∧ dh d = 0) (by gdd [Gtz.sig_der.ap1, sig_vLt.ap2, fn_dO.app1, fn_dh.app1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact Gtz.derT_zero (Gtz.der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  have o {e : 𝔐.N} (k : Gtz.Der e) := (vn_dO e (der_pat e k)).1
  rcases Gtz.der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [dO_ax, dh_def (dn_ne _ _ _ _ _ _), dhT]; exact ⟨one_GG, by simp⟩
  · have g := (Gtz.der_or.mp h).2.2; rw [dO_or, dh_or]; exact ⟨GG_vS (o g) (i4 g).1, (i4 g).2⟩
  · have g := (Gtz.der_and.mp h).2; rw [dO_and, dh_and, (i4 g.1).2, (i5 g.2).2, max_self]; exact ⟨GG_vS (vn_vs (o g.1) (o g.2)) (GG_vs (o g.1) (o g.2) (i4 g.1).1 (i5 g.2).1), rfl⟩
  · have g := (Gtz.der_ex.mp h).2.2; rw [dO_exi, dh_exi]; exact ⟨GG_vS (o g) (i4 g).1, (i4 g).2⟩
  · have g := (Gtz.der_all.mp h).2.1; rw [dO_all, dh_all]; exact ⟨GG_vS (o g) (i4 g).1, (i4 g).2⟩
  · have g := (Gtz.der_ind.mp h).2.2; rw [dO_ind, dh_ind, (i4 g.1).2, (i5 g.2.1).2, max_self, sh_fm (Gtz.der_ind.mp h).1, max_self]
    exact ⟨GG_vw (vn_vs (o g.1) (o g.2.1)) (GG_vs (o g.1) (o g.2.1) (i4 g.1).1 (i5 g.2.1).1), rfl⟩
  · have g := (Gtz.der_cut.mp h).2; rw [dO_cut, dh_cut, (i4 g.1).2, (i5 g.2).2, max_self, sh_fm (Gtz.der_cut.mp h).1, max_self]
    exact ⟨GG_vS (vn_vs (o g.1) (o g.2)) (GG_vs (o g.1) (o g.2) (i4 g.1).1 (i5 g.2).1), rfl⟩

/-- **A closed tree for ¬θ(k,m,n).** -/
noncomputable def fq (ρ m n k : 𝔐.N) : 𝔐.N := sL (wq ρ m n k) ρ
theorem fn_fq : Fn fun v : Fin 4 → 𝔐.N => fq (v 0) (v 1) (v 2) (v 3) := by unfold fq; ddd [fn_wq.app4]
/-- **It has at most this formula in its end sequent, the bound 0 and a height below `GG`.** -/
theorem fq_spec {m n : 𝔐.N} (h : ¬ Lam m n) (ρ k X : 𝔐.N) : Gd false (fq ρ m n k) ∧ (In (fq ρ m n k) X → X = Sub (NL ρ m n) k) ∧ tb false (fq ρ m n k) = 0 ∧ vLt (tO (fq ρ m n k)) GG := by
  obtain ⟨a, b⟩ := wq_spec h ρ k
  rw [fq, tb_L, tO_L]
  refine ⟨gd_L.mpr (der_pat _ a), fun q => ?_, (dO_pat _ a).2, (dO_pat _ a).1⟩
  obtain ⟨-, Y, p, e⟩ := in_L.mp q
  rw [need_pat _ a] at p; rw [e, b Y p]
end LogicUnity.CrossRepo.WeakBase.Gts.SepF
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.fq_spec
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.ev_LC
