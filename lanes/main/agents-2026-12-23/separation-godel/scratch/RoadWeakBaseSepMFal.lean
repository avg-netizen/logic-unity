import RoadWeakBaseSepMTre
import LogicUnity.CrossRepo.RoadWeakBaseGtzRed
import LogicUnity.CrossRepo.RoadWeakBaseUnprovGen
import LogicUnity.CrossRepo.RoadWeakBaseResUp

/-!
# Over the system M in place of the canonical codes. WEAK BASE, transfinite induction below K, part 5: a closed tree without cuts for each instance of a true formula ¬Λ(m,n), in every model of RCA₀

Made from `RoadWeakBaseSepFal` by a change of names (lanes/main/agents-2026-12-23/separation-godel/scratch/portm.py); N, N₀ stand here for N(M), N₀(M).

Λ(m,n) is ∃k θ(k,m,n), θ bounded. If m is not before n, then ¬θ(k,m,n) is true for each number k, and PAT has a coded derivation of it (`bdd_comp` of `RoadWeakBaseSigComp`).
* `wq ρ m n k`: such a derivation, a function of the model.
* `itR j T`: j times "lower the cut rank by one". `dO_pat`: a derivation of PAT has a notation below K; so has each tree `itR j (sL d ρ)`.
* **`fq ρ m n k`**: the tree for ¬θ(k,m,n) with rank bound 0 and a notation below K; **`fq_spec`**. `NL_cj`, `sub_NL`: ¬Λ(m,n) is ∀k ¬θ(k,m,n), on evaluated codes.
-/

namespace LogicUnity.CrossRepo.WeakBase.MSep
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Syn (Fml Bdd nil cns)
open LogicUnity.CrossRepo.WeakBase.NxE (aA aA_ne)
open LogicUnity.CrossRepo.WeakBase.NxE.Cvo (NFW sig_nfw nfw_zero nfw_K cW_left N0 sig_n0)
open LogicUnity.CrossRepo.WeakBase.Gtz hiding need need_ex needT fn_need need_def need_ax need_or need_and need_exi need_all need_ind need_cut Der DerT derT_zero der_ex' sig_der der_iff der_ax der_or der_and der_ex der_all der_ind der_cut der_cases mk fn_mk
open LogicUnity.CrossRepo.WeakBase.Unprov (go gc nm cd_nm fn_nm nm_zero nm_succ gen gc_ex ins_go nn_gc)
variable {𝔐 : Model.{0}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The matrix of Λ -/

/-- The bounded matrix: Λ is ∃k θ. -/
noncomputable def thL : Fml Syn.Tm 3 0 := lam_shape.choose
theorem bdd_thL : Bdd thL := lam_shape.choose_spec.1
theorem lam_ex : lam = thL.ex := lam_shape.choose_spec.2
/-- The code of ¬θ(k,m,n) with numerals. -/
noncomputable def nth (m n k : 𝔐.N) : 𝔐.N := Gtz.ins (nm k) 0 (ng (go (cns (nm m) (cns (nm n) nil)) thL))
theorem cd3 (m n : 𝔐.N) : ∀ i, Gtz.Std.Cd ((cns (nm m) (cns (nm n) nil) : Fin 2 → 𝔐.N) i) := fun i => Fin.cases (cd_nm m) (fun i => Fin.cases (cd_nm n) (fun i => i.elim0) i) i
theorem nth_eq (m n k : 𝔐.N) : nth m n k = ng (gc (cns (nm k) (cns (nm m) (cns (nm n) nil))) thL) := (ins_go (cd3 m n) thL (nm k)).2
/-- **PAT derives ¬θ(k,m,n), if m is not before n.** -/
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
theorem NL_eq (ρ m n : 𝔐.N) : NL ρ m n = Al (ev ρ (ng (go (cns (nm m) (cns (nm n) nil)) thL))) := by
  rw [NL, ← ev_ins (ev_nm ρ n), ← ev_ins (ev_nm ρ m), show Gtz.ins (nm n) 1 LC = lc (nm n) by rw [lc], lc_eq]
  have := (ins_go (c := (cns (nm n) nil : Fin 1 → 𝔐.N)) (fun i => Fin.cases (cd_nm n) (fun i => i.elim0) i) lam (nm m)).1
  rw [show Gtz.ins (nm m) 0 (go (cns (nm n) nil) lam) = gc (cns (nm m) (cns (nm n) nil)) lam from this, lam_ex, gc_ex, ← ev_ng, ng_Ex, ev_Al]
theorem NL_cj (ρ m n : 𝔐.N) : Cj (NL ρ m n) := by rw [NL_eq]; exact .inr (by simp)
/-- The part number k of ¬Λ(m,n) is the value of ¬θ(k,m,n). -/
theorem sub_NL (ρ m n k : 𝔐.N) : Sub (NL ρ m n) k = ev ρ (nth m n k) := by rw [NL_eq, sub_Al, nth, ev_ins (ev_nm ρ k)]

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

/-! ### Notations below K -/

section
variable {a b : 𝔐.N}
theorem ns_K (ha : NFW a) (hb : NFW b) (h : NxE.Cvo.nLt a Ka) (k : NxE.Cvo.nLt b Ka) : NxE.Cvo.nLt (MSep.ns a b) Ka := by
  have := ns_w ha hb nf_Ka (by rwa [ow_K]) (by rwa [ow_K]); rwa [ow_K] at this
theorem ow_lK (ha : NFW a) (h : NxE.Cvo.nLt a Ka) : NxE.Cvo.nLt (ow a) Ka := by have := w_lt ha nf_Ka h; rwa [ow_K] at this
theorem one_K : NxE.Cvo.nLt (one' : 𝔐.N) Ka := ow_lK nfw_zero (cW_left aA_ne)
end
/-- **The notation of a derivation of PAT is below K.** -/
theorem dO_pat (d : 𝔐.N) : Gtz.Der d → NxE.Cvo.nLt (dO d) Ka := by
  refine strong1 (R := fun d => Gtz.Der d → NxE.Cvo.nLt (dO d) Ka) (by gdd [Gtz.sig_der.ap1, NxE.Cvo.sig_nLt.ap2, fn_dO.app1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact Gtz.derT_zero (Gtz.der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  have o {e : 𝔐.N} (k : Gtz.Der e) := (nf_dO e (der_pat e k)).1
  have one {a : 𝔐.N} (ha : NFW a) (h : NxE.Cvo.nLt a Ka) : NxE.Cvo.nLt (MSep.ns a one') Ka := ns_K ha nf_one' h one_K
  rcases Gtz.der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [dO_ax]; exact one_K
  · have g := (Gtz.der_or.mp h).2.2; rw [dO_or]; exact one (o g) (i4 g)
  · have g := (Gtz.der_and.mp h).2; rw [dO_and]; exact one (nf_ns (o g.1) (o g.2)) (ns_K (o g.1) (o g.2) (i4 g.1) (i5 g.2))
  · have g := (Gtz.der_ex.mp h).2.2; rw [dO_exi]; exact one (o g) (i4 g)
  · have g := (Gtz.der_all.mp h).2.1; rw [dO_all]; exact one (o g) (i4 g)
  · have g := (Gtz.der_ind.mp h).2.2; rw [dO_ind]; exact ow_lK (nf_ns (o g.1) (o g.2.1)) (ns_K (o g.1) (o g.2.1) (i4 g.1) (i5 g.2.1))
  · have g := (Gtz.der_cut.mp h).2; rw [dO_cut]; exact one (nf_ns (o g.1) (o g.2)) (ns_K (o g.1) (o g.2) (i4 g.1) (i5 g.2))

/-! ### Lowering the rank bound -/

open Classical in
theorem itR_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ T j, F T j = if j = 0 then T else sR (F T (pd j)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun T j s => if j = 0 then T else sR (ent s (pair T (pd j)))) (by ddd)
  refine ⟨F, hF, fun T j => ?_⟩
  obtain ⟨s, h, val⟩ := e T j
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) T)]
/-- **j times "lower the cut rank by one".** -/
noncomputable def itR (j T : 𝔐.N) : 𝔐.N := itR_ex.choose T j
theorem fn_itR : Fn fun v : Fin 2 → 𝔐.N => itR (v 0) (v 1) := Fn.app2 (F := itR_ex.choose) itR_ex.choose_spec.1 (.var 1) (.var 0)
theorem itR_zero (T : 𝔐.N) : itR 0 T = T := by rw [itR, itR_ex.choose_spec.2, if_pos rfl]
theorem itR_succ (j T : 𝔐.N) : itR (j + 1) T = sR (itR j T) := by rw [itR, itR_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
theorem itR_spec {T : 𝔐.N} (h : Gd T) (j X : 𝔐.N) : Gd (itR j T) ∧ (In (itR j T) X → In T X) ∧ (j ≤ tg T → tg (itR j T) + j = tg T) ∧ (NxE.Cvo.nLt (tO T) Ka → NxE.Cvo.nLt (tO (itR j T)) Ka) := by
  refine strong1 (R := fun j => Gd (itR j T) ∧ (In (itR j T) X → In T X) ∧ (j ≤ tg T → tg (itR j T) + j = tg T) ∧ (NxE.Cvo.nLt (tO T) Ka → NxE.Cvo.nLt (tO (itR j T)) Ka))
    (by gdd [sig_gd.ap1, sig_in.ap2, fn_tg.app1, fn_itR.app2, NxE.Cvo.sig_nLt.ap2, fn_tO.app1]) (fun n ih => ?_) j
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [itR_zero]; exact ⟨h, id, fun _ => _root_.add_zero _, id⟩
  · obtain ⟨a, b, c, e⟩ := ih n (lt_succ_self n)
    rw [itR_succ]
    refine ⟨gd_R.mpr a, fun k => b (in_R.mp k), fun l => ?_, fun k => by rw [tO_R]; exact ow_lK (nf_tO _ a).1 (e k)⟩
    have c := c ((lt_succ_self n).le.trans l)
    rcases zero_or_succ (tg (itR n T)) with e | ⟨z, e⟩
    · rw [e, _root_.zero_add] at c; exact absurd ((lt_succ_self n).trans_le (l.trans c.symm.le)) (lt_irrefl _)
    · rw [tg_R, e, pd_succ, ← c, e, add_assoc, add_comm 1 n]
/-- With the full number the rank bound is 0. -/
theorem itR_tg {T : 𝔐.N} (h : Gd T) : tg (itR (tg T) T) = 0 := add_right_cancel (((itR_spec h (tg T) 0).2.2.1 le_rfl).trans (_root_.zero_add _).symm)

/-! ### The tree -/

/-- **A closed tree for ¬θ(k,m,n).** -/
noncomputable def fq (ρ m n k : 𝔐.N) : 𝔐.N := itR (dg (wq ρ m n k)) (sL (wq ρ m n k) ρ)
theorem fn_fq : Fn fun v : Fin 4 → 𝔐.N => fq (v 0) (v 1) (v 2) (v 3) := by unfold fq; ddd [fn_itR.app2, fn_dg.app1, fn_wq.app4]
/-- **It has at most this formula in its end sequent, the rank bound 0 and a notation below K.** -/
theorem fq_spec {m n : 𝔐.N} (h : ¬ Lam m n) (ρ k X : 𝔐.N) : Gd (fq ρ m n k) ∧ (In (fq ρ m n k) X → X = Sub (NL ρ m n) k) ∧ tg (fq ρ m n k) = 0 ∧ NxE.Cvo.nLt (tO (fq ρ m n k)) Ka := by
  obtain ⟨a, b⟩ := wq_spec h ρ k
  have g : Gd (sL (wq ρ m n k) ρ) := gd_L.mpr (der_pat _ a)
  obtain ⟨c1, c2, -, c4⟩ := itR_spec g (dg (wq ρ m n k)) X
  refine ⟨c1, fun q => ?_, ?_, c4 (by rw [tO_L]; exact dO_pat _ a)⟩
  · obtain ⟨-, Y, p, e⟩ := in_L.mp (c2 q)
    rw [need_pat _ a] at p; rw [e, b Y p]
  · have := itR_tg g; rwa [tg_L] at this
end LogicUnity.CrossRepo.WeakBase.MSep
#print axioms LogicUnity.CrossRepo.WeakBase.MSep.fq_spec
