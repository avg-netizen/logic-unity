import LogicUnity.CrossRepo.RoadWeakBaseGtzHilDrv
import LogicUnity.CrossRepo.RoadWeakBaseGtzStdTru

/-!
# WEAK BASE: the coded system and the usual Peano arithmetic on mathlib's formulas

* `rF`: the code of one of mathlib's formulas, with → as `Im` and ⊥ as `Fa`; `rc φ` for a formula, `ro φ` for A(x) with x open. `tr_rF1`: its translation to PAT is the code `tF` of `RoadWeakBaseGtzStdTr`.
* `tr_inj`: different usual codes have different translations. So `rc_inst`, `ro_next`, the codes of A(t) and A(Sx), follow from what is known for `tF`.
* **`pa_hder`**: in every model of RCA₀, if `UsualPa.PA φ`, there is d with `HDer d` and `fml d` = `rc φ`.
* On ℕ: `rF_surj`, every usual code is the code of a formula; `rF_inj`, of one formula only.
* **`hder_pa`**: on ℕ, if `HDer d` and `fml d` = `rc φ`, then `UsualPa.PA φ`. **`pa_iff`**: both directions together.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gtz.Std RCA0
open FirstOrder FirstOrder.Language
open LogicUnity.CrossRepo.UsualPa (LA Form Form1 PA)
variable {𝔐 : Model.{u}} [RCA0 𝔐] {α β : Type}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Codes of mathlib's formulas -/

/-- **The code of a formula** below k quantifiers. -/
noncomputable def rF (e : α → ℕ → 𝔐.N) : ∀ {n : ℕ}, (Fin n → ℕ → 𝔐.N) → ℕ → LA.BoundedFormula α n → 𝔐.N
  | _, _, _, .falsum => Fa
  | _, b, k, .equal s t => Eq' (tT (Sum.elim (fun a => e a k) fun i => b i k) s) (tT (Sum.elim (fun a => e a k) fun i => b i k) t)
  | _, _, _, .rel R _ => Empty.elim R
  | _, b, k, .imp f g => Im (rF e b k f) (rF e b k g)
  | _, b, k, .all f => Al (rF e (Fin.snoc b (Std.lv k)) (k + 1) f)
theorem tm_lv {l j : ℕ} (h : l < j) : Tm (L j : 𝔐.N) (Std.lv l j) := by rw [Std.lv, tm_bv, L_lt']; omega
theorem hf_rF {e : α → ℕ → 𝔐.N} {n : ℕ} (φ : LA.BoundedFormula α n) : ∀ {b : Fin n → ℕ → 𝔐.N} {d : ℕ}, (∀ a j, d ≤ j → Tm (L j) (e a j)) → (∀ i j, d ≤ j → Tm (L j) (b i j)) → Hf (L d) (rF e b d φ) ∧ tr (rF e b d φ) = tF e b d φ := by
  induction φ with
  | falsum => intro b d h k; simp [rF, tF]
  | equal t t' =>
    intro b d h k
    have q : ∀ x : α ⊕ Fin _, Tm (L d) (Sum.elim (fun a => e a d) (fun i => b i d) x) := by rintro (a | i); exacts [h a d le_rfl, k i d le_rfl]
    exact ⟨hf_eq.mpr ⟨tm_tT q t, tm_tT q t'⟩, tr_Eq (tm_tT q t) (tm_tT q t')⟩
  | rel R => exact R.elim
  | imp f g hf hg =>
    intro b d h k
    refine ⟨hf_im.mpr ⟨(hf h k).1, (hg h k).1⟩, ?_⟩
    rw [rF, tr_Im, (hf h k).2, (hg h k).2]; rfl
  | all f hf =>
    intro b d h k
    have q := hf (b := Fin.snoc b (Std.lv d)) (d := d+1) (fun a j l => h a j (by omega)) (fun i => snoc_forall (P := fun c : ℕ → 𝔐.N => ∀ j, d+1 ≤ j → Tm (L j) (c j)) (fun i j l => k i j (by omega)) (fun j l => tm_lv (by omega)) i)
    refine ⟨?_, ?_⟩
    · rw [rF, hf_al, ← L_succ]; exact q.1
    · rw [rF, tr_Al, q.2]; rfl

/-- The label of a usual code tells its form. -/
theorem hf_lab {K y : 𝔐.N} (h : Hf K y) : (hd y = L 7 → y = Fa) ∧ (hd y = L 6 → y = Eq' (p1 y) (p2 y) ∧ Tm K (p1 y) ∧ Tm K (p2 y)) ∧ (hd y = L 9 → y = Im (p1 y) (p2 y) ∧ Hf K (p1 y) ∧ Hf K (p2 y)) ∧
    (hd y = L 10 → y = Al (p1 y) ∧ Hf (K + 1) (p1 y)) := by
  have no : ∀ {i j : ℕ}, hd y = L i → hd y = L j → i = j := fun a b => L_inj.mp (a.symm.trans b)
  rcases hf_iff.mp h with b | b | b | b
  · have l : hd y = L 7 := by rw [b]; exact hd_nd _ _ _
    exact ⟨fun _ => b, fun e => absurd (no l e) (by norm_num), fun e => absurd (no l e) (by norm_num), fun e => absurd (no l e) (by norm_num)⟩
  · have l : hd y = L 6 := by rw [b.1]; exact hd_nd _ _ _
    exact ⟨fun e => absurd (no l e) (by norm_num), fun _ => b, fun e => absurd (no l e) (by norm_num), fun e => absurd (no l e) (by norm_num)⟩
  · have l : hd y = L 9 := by rw [b.1]; exact hd_nd _ _ _
    exact ⟨fun e => absurd (no l e) (by norm_num), fun e => absurd (no l e) (by norm_num), fun _ => b, fun e => absurd (no l e) (by norm_num)⟩
  · have l : hd y = L 10 := by rw [b.1]; exact hd_nd _ _ _
    exact ⟨fun e => absurd (no l e) (by norm_num), fun e => absurd (no l e) (by norm_num), fun e => absurd (no l e) (by norm_num), fun _ => b⟩
/-- The translation keeps the label. -/
theorem hd_tr {K y : 𝔐.N} (h : Hf K y) : hd (tr y) = hd y := by
  rcases hf_iff.mp h with b | ⟨b, b1, b2⟩ | ⟨b, -⟩ | ⟨b, -⟩ <;> rw [b]
  · rw [tr_Fa]
  · rw [tr_Eq b1 b2]
  · rw [tr_Im, hd_nd, hd_nd]
  · rw [tr_Al, hd_nd, hd_nd]
/-- **Different usual codes have different translations.** -/
theorem tr_inj {K A : 𝔐.N} (h : Hf K A) : ∀ {B : 𝔐.N}, Hf K B → tr A = tr B → A = B := by
  intro B k e
  have key : ∀ x K y : 𝔐.N, Hf K x → Hf K y → tr x = tr y → x = y := by
    refine strong3 (R := fun x K y => Hf K x → Hf K y → tr x = tr y → x = y) (by gdd [sig_hf.ap2, fn_tr.app1]) (fun x ih K y h k e => ?_)
    have l1 : x ≠ 0 → p1 x < x := p1_lt
    have l2 : x ≠ 0 → p2 x < x := p2_lt
    have l : hd y = hd x := by rw [← hd_tr h, ← hd_tr k, e]
    obtain ⟨s1, s2, s3, s4⟩ := hf_lab k
    rcases hf_iff.mp h with a | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1⟩ <;> have t0 : x ≠ 0 := (by rw [a]; exact nd_ne _ _ _)
    · exact a.trans (s1 (l.trans (by rw [a]; exact hd_nd _ _ _))).symm
    · obtain ⟨b, b1, b2⟩ := s2 (l.trans (by rw [a]; exact hd_nd _ _ _))
      rw [a, b, tr_Eq a1 a2, tr_Eq b1 b2] at e
      exact a.trans (e.trans b.symm)
    · obtain ⟨b, b1, b2⟩ := s3 (l.trans (by rw [a]; exact hd_nd _ _ _))
      rw [a, b, tr_Im, tr_Im] at e
      obtain ⟨-, u, v⟩ := nd_inj.mp e
      have u := congrArg ng u
      rw [ng_ng (fm_tr a1), ng_ng (fm_tr b1)] at u
      rw [a, b, ih _ (l1 t0) _ _ a1 b1 u, ih _ (l2 t0) _ _ a2 b2 v]
    · obtain ⟨b, b1⟩ := s4 (l.trans (by rw [a]; exact hd_nd _ _ _))
      rw [a, b, tr_Al, tr_Al] at e
      obtain ⟨-, u, -⟩ := nd_inj.mp e
      rw [a, b, ih _ (l1 t0) _ _ a1 b1 u]
  exact key _ _ _ h k e

/-- The bound variables of an open formula. -/
def bs (n : ℕ) (i : Fin n) (k : ℕ) : 𝔐.N := Std.lv i k
theorem bs_snoc (n : ℕ) : (Fin.snoc (bs n) (Std.lv n) : Fin (n+1) → ℕ → 𝔐.N) = bs (n+1) := by
  funext i; induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; rfl
  | cast i => rw [Fin.snoc_castSucc]; rfl
/-- The code of a formula with n open places. -/
noncomputable def rn {n : ℕ} (φ : LA.BoundedFormula ℕ n) : 𝔐.N := rF e0 (bs n) n φ
theorem hf_rn {n : ℕ} (φ : LA.BoundedFormula ℕ n) : Hf (L n : 𝔐.N) (rn φ) ∧ tr (rn φ : 𝔐.N) = tF e0 (bs n) n φ := hf_rF φ (fun _ _ _ => tm_fv) fun i j l => tm_lv (by omega)
/-- **The code of a formula.** -/
noncomputable def rc (φ : Form) : 𝔐.N := rn φ
/-- **The code of A(x)**, x open. -/
noncomputable def ro (φ : Form1) : 𝔐.N := rn φ
section
variable (φ ψ : Form) (θ θ' : Form1) (s t : LA.Term ℕ)
theorem L_one : (L 1 : 𝔐.N) = 1 := by simp [L]
theorem hf_rc : Hf 0 (rc φ : 𝔐.N) := by have := (hf_rn (𝔐 := 𝔐) φ).1; rwa [L_zero] at this
theorem hf_ro : Hf 1 (ro θ : 𝔐.N) := by have := (hf_rn (𝔐 := 𝔐) θ).1; rwa [L_one] at this
theorem tr_rc : tr (rc φ : 𝔐.N) = Std.co φ := (hf_rn φ).2.trans (congrArg (fun b => tF e0 b 0 φ) (funext fun i => i.elim0))
theorem tr_ro : tr (ro θ : 𝔐.N) = Std.op θ := (hf_rn θ).2.trans (congrArg (fun b => tF e0 b 1 θ) (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl))
theorem rc_imp : (rc (φ.imp ψ) : 𝔐.N) = Im (rc φ) (rc ψ) := rfl
theorem ro_imp : (ro (θ.imp θ') : 𝔐.N) = Im (ro θ) (ro θ') := rfl
theorem rc_bot : (rc (⊥ : Form) : 𝔐.N) = Fa := rfl
theorem rc_all : (rc (θ.all : Form) : 𝔐.N) = Al (ro θ) := by
  change Al (rF e0 (Fin.snoc (bs 0) (Std.lv 0)) 1 θ) = _
  rw [bs_snoc]; rfl
theorem rc_equal : (rc (s.equal t) : 𝔐.N) = Eq' (ct s) (ct t) := by
  change Eq' (tT _ (Term.relabel _ _)) (tT _ (Term.relabel _ _)) = _
  rw [tT_relabel, tT_relabel]; rfl
/-- **A(t).** -/
theorem rc_inst : (rc (UsualPa.inst θ t) : 𝔐.N) = ins (ct t) 0 (ro θ) := by
  have c : Tm (0 : 𝔐.N) (ct t) := tm_ct t 0
  refine tr_inj (hf_rc _) (hf_ins c (by rw [zero_add]; exact hf_ro θ)) ?_
  rw [tr_rc, co_inst, tr_ins c (hf_ro θ), tr_ro, (ins_op θ _).1]
end

/-- `nxt` on the codes of `RoadWeakBaseGtzStdTr`, also negated: the bound variable that is open at the outside is e' = S e. -/
theorem nxt_tF {e e' : α → ℕ → 𝔐.N} {n : ℕ} (φ : LA.BoundedFormula α n) : ∀ {b b' : Fin n → ℕ → 𝔐.N} {d : ℕ}, (∀ a j, d ≤ j → nxt (L j) (e a (j+1)) = e' a (j+1)) →
    (∀ i j, d ≤ j → nxt (L j) (b i (j+1)) = b' i (j+1)) → nxt (L d) (rF e b (d+1) φ) = rF e' b' (d+1) φ := by
  have T : ∀ {γ : Type} {f f' : γ → 𝔐.N} {k : 𝔐.N}, (∀ x, nxt k (f x) = f' x) → ∀ t : LA.Term γ, nxt k (tT f t) = tT f' t := by
    intro γ f f' k h t
    induction t with
    | var a => exact h a
    | func g ts ih => cases g <;> simp [tT, fnc, ih]
  induction φ with
  | falsum => intro b b' d h k; simp [rF]
  | equal t t' =>
    intro b b' d h k
    have q : ∀ x : α ⊕ Fin _, nxt (L d) (Sum.elim (fun a => e a (d+1)) (fun i => b i (d+1)) x) = Sum.elim (fun a => e' a (d+1)) (fun i => b' i (d+1)) x := by
      rintro (a | i); exacts [h a d le_rfl, k i d le_rfl]
    simp [rF, T q]
  | rel R => exact R.elim
  | imp f g hf hg => intro b b' d h k; simp [rF, hf h k, hg h k]
  | all f hf =>
    intro b b' d h k
    have q := hf (b := Fin.snoc b (Std.lv (d+1))) (b' := Fin.snoc b' (Std.lv (d+1))) (d := d+1) (fun a j l => h a j (by omega)) (fun i j l => by
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Std.lv]; exact nxt_other (by rw [Ne, L_inj]; omega)
      | cast i => simpa using k i j (by omega))
    simp only [rF, nxt_Al, ← L_succ, q]
theorem tr_rF1 {e : α → ℕ → 𝔐.N} {n : ℕ} (φ : LA.BoundedFormula α n) {b : Fin n → ℕ → 𝔐.N} {d : ℕ} (h : ∀ a j, d ≤ j → Tm (L j) (e a j)) (k : ∀ i j, d ≤ j → Tm (L j) (b i j)) : tr (rF e b d φ) = tF e b d φ := (hf_rF φ h k).2
/-- **A(Sx).** -/
theorem ro_next (θ : Form1) : (ro (UsualPa.next θ) : 𝔐.N) = nxt 0 (ro θ) := by
  have o : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
  have t1 : ∀ j, 1 ≤ j → Tm (L j : 𝔐.N) (Sc (Std.lv 0 j)) := fun j l => tm_Sc.mpr (tm_lv l)
  have N : nxt 0 (ro θ : 𝔐.N) = rF e0 (fun _ k => Sc (Std.lv 0 k)) 1 θ := by
    have := nxt_tF (𝔐 := 𝔐) (e := e0) (e' := e0) θ (b := bs 1) (b' := fun _ k => Sc (Std.lv 0 k)) (d := 0) (fun _ _ _ => nxt_fv) (fun i j _ => by
      rw [Fin.fin_one_eq_zero i]; exact nxt_same)
    rwa [L_zero] at this
  refine tr_inj (hf_ro _) (hf_nxt (hf_ro θ) o) ?_
  rw [tr_ro, N, tr_rF1 (e := e0) θ (fun _ _ _ => tm_fv) (fun _ j l => t1 j l)]
  refine (tF_relabel (n := 1) (k := 0) _ _ _).trans ((tF_subst _ _ _).trans ?_)
  rw [← tF_toFormula e0 θ (b₀ := fun i => i.elim0)]
  refine congrArg₂ (fun x y => tF x y 1 θ.toFormula) (funext fun a => ?_) (funext fun i => i.elim0)
  rcases a with a | i <;> rfl

/-- **What the usual system derives has a coded derivation**, in every model of RCA₀. -/
theorem pa_hder {φ : Form} (h : PA φ) : ∃ d : 𝔐.N, HDer d ∧ fml d = rc φ := by
  have F := fun ψ => hf_rc (𝔐 := 𝔐) ψ
  have T := fun t => tm_ct (𝔐 := 𝔐) t 0
  have z := tm_zero (𝔐 := 𝔐) (k := 0)
  have mk : ∀ {d A : 𝔐.N} {P : Prop} {ψ : Form}, (HDer d ↔ P) ∧ fml d = A → P → rc ψ = A → ∃ d : 𝔐.N, HDer d ∧ fml d = rc ψ := fun h p e => ⟨_, h.1.mpr p, h.2.trans e.symm⟩
  induction h with
  | k1a φ ψ => exact mk (hder_k1a (c := 0)) ⟨F φ, F ψ⟩ rfl
  | k1b φ ψ χ => exact mk hder_k1b ⟨F φ, F ψ, F χ⟩ rfl
  | @k2 φ ψ _ _ a b =>
    obtain ⟨d, hd, ed⟩ := a
    obtain ⟨e, he, ee⟩ := b
    exact ⟨hMp (rc φ) (rc ψ) d e, hder_mp.mpr ⟨F φ, F ψ, ⟨hd, ed⟩, he, ee⟩, fml_mp⟩
  | k8 φ => exact mk (hder_k8 (b := 0) (c := 0)) (F φ) rfl
  | @k9 ψ φ a oψ oφ _ ih =>
    obtain ⟨d, hd, ed⟩ := ih
    refine ⟨hGen (rc ψ) (ro φ) (L a) d, hder_gen.mpr ⟨F ψ, hf_ro φ, ⟨?_, ?_⟩, hd, ?_⟩, ?_⟩
    · rw [← oc_tr (F ψ), tr_rc]; exact (oc_co ψ oψ).1
    · rw [← oc_tr (hf_ro φ), tr_ro]; exact (oc_op φ oφ).1
    · rw [ed, rc_imp, rc_inst]; rfl
    · rw [fml_gen, rc_imp, rc_all]
  | k10 φ t => exact mk (hder_k10 (c := 0)) ⟨hf_ro φ, T t⟩ (by rw [rc_imp, rc_all, rc_inst])
  | k13 φ => exact mk (hder_k13 (b := 0) (c := 0)) (hf_ro φ) (by rw [rc_imp, rc_imp, rc_all, rc_all, rc_inst, ro_imp, ro_next]; rfl)
  | k14 s t => exact mk (hder_k14 (c := cst 0)) ⟨T s, T t, z⟩ (by rw [rc_imp, rc_equal, rc_equal]; rfl)
  | k15 s => exact mk (hder_k15 (b := cst 0) (c := cst 0)) ⟨T s, z, z⟩ (by rw [rc_imp, rc_equal]; rfl)
  | k16 r s t => exact mk hder_k16 ⟨T r, T s, T t⟩ (by rw [rc_imp, rc_imp, rc_equal, rc_equal, rc_equal])
  | k17 s t => exact mk (hder_k17 (c := cst 0)) ⟨T s, T t, z⟩ (by rw [rc_imp, rc_equal, rc_equal]; rfl)
  | k18 s => exact mk (hder_k18 (b := cst 0) (c := cst 0)) ⟨T s, z, z⟩ (by rw [rc_equal]; rfl)
  | k19 s t => exact mk (hder_k19 (c := cst 0)) ⟨T s, T t, z⟩ (by rw [rc_equal]; rfl)
  | k20 s => exact mk (hder_k20 (b := cst 0) (c := cst 0)) ⟨T s, z, z⟩ (by rw [rc_equal]; rfl)
  | k21 s t => exact mk (hder_k21 (c := cst 0)) ⟨T s, T t, z⟩ (by rw [rc_equal]; rfl)

/-! ### Different formulas have different codes -/

theorem tT_inj {γ : Type} {f : γ → 𝔐.N} (hf : ∀ x y, f x = f y → x = y) (v : ∀ x, hd (f x) = L 1 ∨ hd (f x) = L 2) (s : LA.Term γ) : ∀ t : LA.Term γ, tT f s = tT f t → s = t := by
  have n : ∀ x (j : ℕ) (a b : 𝔐.N), j ≠ 1 → j ≠ 2 → f x ≠ nd j a b := fun x j a b h1 h2 e => by
    rcases v x with h | h <;> rw [e, hd_nd, L_inj] at h
    exacts [h1 h, h2 h]
  induction s with
  | var x =>
    intro t e
    cases t with
    | var y => rw [hf x y e]
    | func g ts => cases g <;> exact absurd e (n x _ _ _ (by norm_num) (by norm_num))
  | func g ts ih =>
    intro t e
    cases t with
    | var y => cases g <;> exact absurd e.symm (n y _ _ _ (by norm_num) (by norm_num))
    | func g' ts' =>
      cases g <;> cases g' <;> simp only [tT, fnc, nd_inj] at e <;> first | (exfalso; revert e; norm_num; done) | skip
      · congr 1; try (funext i; exact i.elim0)
      · congr 1; funext i; rw [Fin.fin_one_eq_zero i]; exact ih 0 _ e.2.1
      · congr 1; funext i; fin_cases i; exacts [ih 0 _ e.2.1, ih 1 _ e.2.2]
      · congr 1; funext i; fin_cases i; exacts [ih 0 _ e.2.1, ih 1 _ e.2.2]
/-- The variables of an open formula and their codes. -/
def vs (n : ℕ) : ℕ ⊕ Fin n → 𝔐.N := Sum.elim (fun a => e0 a n) fun i => bs n i n
theorem vs_hd (n : ℕ) (x : ℕ ⊕ Fin n) : hd (vs n x : 𝔐.N) = L 1 ∨ hd (vs n x : 𝔐.N) = L 2 := by rcases x with a | i; exacts [.inl (hd_nd _ _ _), .inr (hd_nd _ _ _)]
theorem vs_inj (n : ℕ) (x y : ℕ ⊕ Fin n) (h : (vs n x : 𝔐.N) = vs n y) : x = y := by
  rcases x with a | i <;> rcases y with c | j
  · rw [L_inj.mp (nd_inj.mp h).2.1]
  · exact absurd (nd_inj.mp h).1 (by norm_num)
  · exact absurd (nd_inj.mp h).1 (by norm_num)
  · have := L_inj.mp (nd_inj.mp h).2.1
    congr 1; ext; omega
theorem rF_inj {n : ℕ} (φ : LA.BoundedFormula ℕ n) : ∀ ψ : LA.BoundedFormula ℕ n, (rn φ : 𝔐.N) = rn ψ → φ = ψ := by
  induction φ with
  | falsum =>
    intro ψ e
    cases ψ with
    | falsum => rfl
    | rel R => exact R.elim
    | _ => exact absurd (nd_inj.mp e).1 (by norm_num)
  | equal s t =>
    intro ψ e
    cases ψ with
    | equal s' t' => rw [tT_inj (vs_inj _) (vs_hd _) s s' (nd_inj.mp e).2.1, tT_inj (vs_inj _) (vs_hd _) t t' (nd_inj.mp e).2.2]
    | rel R => exact R.elim
    | _ => exact absurd (nd_inj.mp e).1 (by norm_num)
  | rel R => exact R.elim
  | imp f g hf hg =>
    intro ψ e
    cases ψ with
    | imp f' g' => rw [hf f' (nd_inj.mp e).2.1, hg g' (nd_inj.mp e).2.2]
    | rel R => exact R.elim
    | _ => exact absurd (nd_inj.mp e).1 (by norm_num)
  | @all n f hf =>
    intro ψ e
    cases ψ with
    | all f' =>
      have e := (nd_inj.mp e).2.1
      rw [bs_snoc] at e
      rw [hf f' e]
    | rel R => exact R.elim
    | _ => exact absurd (nd_inj.mp e).1 (by norm_num)

/-! ### On ℕ every usual code is the code of a formula -/

theorem tm_surj {n : ℕ} {t : Q} (h : Tm (L n) t) : ∃ s : LA.Term (ℕ ⊕ Fin n), tT (vs n) s = t := by
  refine tm_rec (R := fun t => ∃ s : LA.Term (ℕ ⊕ Fin n), tT (vs n) s = t) ⟨UsualPa.O, rfl⟩ (fun a => ⟨.var (.inl a), ?_⟩) (fun i l => ?_) ?_ ?_ ?_ h
  · exact congrArg (fun x : Q => fv x) (L_std a)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, (L m : Q) = i := ⟨i, L_std i⟩
    rw [L_lt'] at l
    refine ⟨.var (.inr ⟨n - 1 - m, by omega⟩), ?_⟩
    change bv (L (n - 1 - (n - 1 - m))) = bv (L m)
    rw [show n - 1 - (n - 1 - m) = m by omega]
  · rintro t ⟨s, rfl⟩; exact ⟨UsualPa.S s, rfl⟩
  · rintro s t ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨UsualPa.plus s t, rfl⟩
  · rintro s t ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨UsualPa.times s t, rfl⟩
theorem rF_surj {A : Q} : ∀ {n : ℕ}, Hf (L n) A → ∃ φ : LA.BoundedFormula ℕ n, rn φ = A := by
  refine q_ind (R := fun A => ∀ {n : ℕ}, Hf (L n) A → ∃ φ : LA.BoundedFormula ℕ n, rn φ = A) (fun x ih n h => ?_) A
  have l1 : x ≠ 0 → p1 x < x := p1_lt
  have l2 : x ≠ 0 → p2 x < x := p2_lt
  rcases hf_iff.mp h with a | ⟨a, a1, a2⟩ | ⟨a, a1, a2⟩ | ⟨a, a1⟩ <;> have t0 : x ≠ 0 := (by rw [a]; exact nd_ne _ _ _)
  · exact ⟨.falsum, a.symm⟩
  · obtain ⟨s, hs⟩ := tm_surj a1
    obtain ⟨t, ht⟩ := tm_surj a2
    refine ⟨.equal s t, ?_⟩
    rw [a, ← hs, ← ht]; rfl
  · obtain ⟨f, hf⟩ := ih _ (l1 t0) a1
    obtain ⟨g, hg⟩ := ih _ (l2 t0) a2
    refine ⟨f.imp g, ?_⟩
    rw [a, ← hf, ← hg]; rfl
  · rw [← L_succ] at a1
    obtain ⟨f, hf⟩ := ih _ (l1 t0) a1
    refine ⟨f.all, ?_⟩
    rw [a, ← hf]
    change Al (rF e0 (Fin.snoc (bs n) (Std.lv n)) (n+1) f) = _
    rw [bs_snoc]; rfl
theorem rc_surj {A : Q} (h : Hf 0 A) : ∃ φ : Form, rc φ = A := rF_surj (by rwa [L_zero])
theorem ro_surj {A : Q} (h : Hf 1 A) : ∃ φ : Form1, ro φ = A := rF_surj (by rwa [L_one])
theorem ct_surj {t : Q} (h : Tm 0 t) : ∃ s : LA.Term ℕ, ct s = t := by
  refine tm_rec (R := fun t => ∃ s : LA.Term ℕ, ct s = t) ⟨UsualPa.O, rfl⟩ (fun a => ⟨.var a, ?_⟩) (fun i l => absurd l (RCA0.not_lt_zero i)) ?_ ?_ ?_ h
  · exact congrArg (fun x : Q => fv x) (L_std a)
  · rintro t ⟨s, rfl⟩; exact ⟨UsualPa.S s, rfl⟩
  · rintro s t ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨UsualPa.plus s t, rfl⟩
  · rintro s t ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨UsualPa.times s t, rfl⟩

/-! ### Back to the usual system -/

/-- A free variable of φ occurs in the code of φ. -/
theorem oc_rF {a : ℕ} {n : ℕ} (φ : LA.BoundedFormula ℕ n) : ∀ {b : Fin n → ℕ → 𝔐.N} {d : ℕ}, a ∈ φ.freeVarFinset → Oc (L a) (rF e0 b d φ) := by
  have T : ∀ {n d : ℕ} {b : Fin n → 𝔐.N} (t : LA.Term (ℕ ⊕ Fin n)), a ∈ t.varFinsetLeft → Oc (L a) (tT (Sum.elim (fun a => e0 a d) b) t) := by
    intro n d b t
    induction t with
    | var i =>
      rcases i with c | i
      · intro h; simp at h; subst h; exact (oc_fv _ _).mpr rfl
      · intro h; simp at h
    | func f ts ih =>
      intro h
      simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
      obtain ⟨i, h⟩ := h
      have := ih i h
      cases f
      · exact i.elim0
      · rw [Fin.fin_one_eq_zero i] at this; exact (oc_Sc _ _).mpr this
      · fin_cases i; exacts [(oc_Ad _ _ _).mpr (.inl this), (oc_Ad _ _ _).mpr (.inr this)]
      · fin_cases i; exacts [(oc_Mu _ _ _).mpr (.inl this), (oc_Mu _ _ _).mpr (.inr this)]
  induction φ with
  | falsum => intro b d h; simp at h
  | equal s t =>
    intro b d h
    simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at h
    exact (oc_Eq _ _ _).mpr (h.imp (T s) (T t))
  | rel R => exact R.elim
  | imp f g hf hg =>
    intro b d h
    simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at h
    exact (oc_Or _ _ _).mpr (h.imp hf hg)
  | all f hf => intro b d h; exact (oc_Al _ _).mpr (hf h)

/-- **On ℕ a coded derivation of the code of φ gives a derivation of φ in the usual system.** -/
theorem hder_pa {d : Q} : HDer d → ∀ φ : Form, fml d = rc φ → PA φ := by
  refine q_ind (R := fun d => HDer d → ∀ φ : Form, fml d = rc φ → PA φ) (fun x ih H φ e => ?_) d
  have I : ∀ {ψ : Form}, (rc φ : Q) = rc ψ → φ = ψ := fun h => rF_inj φ _ h
  have l4 : ∀ {j a b c e f}, x = dn j a b c e f → e < x := fun {j a b c e f} g => by
    have := q4_lt (x := x) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 x = e by rw [g]; simp] at this
  have l5 : ∀ {j a b c e f}, x = dn j a b c e f → f < x := fun {j a b c e f} g => by
    have := q5_lt (x := x) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 x = f by rw [g]; simp] at this
  rcases hder_cases H with ⟨i, a, b, c, g⟩ | ⟨A, B, e1, e2, g⟩ | ⟨C, A, a, e1, g⟩
  · rw [g] at H e
    rw [fml_ax] at e
    rcases hder_ax.mp H with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb, hc⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha, ht⟩ | ⟨rfl, ha⟩ | ⟨h, ha, hb, hc⟩
    · obtain ⟨A, rfl⟩ := rc_surj ha
      obtain ⟨B, rfl⟩ := rc_surj hb
      rw [I (ψ := A.imp (B.imp A)) (e.symm.trans (by simp [axf]; rfl))]; exact .k1a _ _
    · obtain ⟨A, rfl⟩ := rc_surj ha
      obtain ⟨B, rfl⟩ := rc_surj hb
      obtain ⟨C, rfl⟩ := rc_surj hc
      rw [I (ψ := (A.imp B).imp ((A.imp (B.imp C)).imp (A.imp C))) (e.symm.trans (by simp [axf]; rfl))]; exact .k1b _ _ _
    · obtain ⟨A, rfl⟩ := rc_surj ha
      rw [I (ψ := ((A.imp ⊥).imp ⊥).imp A) (e.symm.trans (by simp [axf]; rfl))]; exact .k8 _
    · obtain ⟨A, rfl⟩ := ro_surj ha
      obtain ⟨t, rfl⟩ := ct_surj ht
      rw [I (ψ := (A.all : Form).imp (UsualPa.inst A t)) (e.symm.trans (by rw [rc_imp, rc_all, rc_inst]; simp [axf]))]; exact .k10 _ _
    · obtain ⟨A, rfl⟩ := ro_surj ha
      rw [I (ψ := (UsualPa.inst A UsualPa.O).imp (((A.imp (UsualPa.next A)).all : Form).imp A.all)) (e.symm.trans (by rw [rc_imp, rc_imp, rc_all, rc_all, rc_inst, ro_imp, ro_next, ct_O]; simp [axf]))]; exact .k13 _
    · obtain ⟨s, rfl⟩ := ct_surj ha
      obtain ⟨t, rfl⟩ := ct_surj hb
      obtain ⟨r, rfl⟩ := ct_surj hc
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [I (ψ := ((UsualPa.S s).equal (UsualPa.S t) : Form).imp (s.equal t)) (e.symm.trans (by rw [rc_imp, rc_equal, rc_equal]; simp [axf, ct_S]))]; exact .k14 _ _
      · rw [I (ψ := ((UsualPa.S s).equal UsualPa.O : Form).imp ⊥) (e.symm.trans (by rw [rc_imp, rc_equal, rc_bot]; simp [axf, ct_S, ct_O]))]; exact .k15 _
      · rw [I (ψ := (s.equal t : Form).imp ((s.equal r : Form).imp (t.equal r))) (e.symm.trans (by rw [rc_imp, rc_imp, rc_equal, rc_equal, rc_equal]; simp [axf]))]; exact .k16 _ _ _
      · rw [I (ψ := (s.equal t : Form).imp ((UsualPa.S s).equal (UsualPa.S t))) (e.symm.trans (by rw [rc_imp, rc_equal, rc_equal]; simp [axf, ct_S]))]; exact .k17 _ _
      · rw [I (ψ := (UsualPa.plus s UsualPa.O).equal s) (e.symm.trans (by rw [rc_equal]; simp [axf, ct_plus, ct_O]))]; exact .k18 _
      · rw [I (ψ := (UsualPa.plus s (UsualPa.S t)).equal (UsualPa.S (UsualPa.plus s t))) (e.symm.trans (by rw [rc_equal]; simp [axf, ct_plus, ct_S]))]; exact .k19 _ _
      · rw [I (ψ := (UsualPa.times s UsualPa.O).equal UsualPa.O) (e.symm.trans (by rw [rc_equal]; simp [axf, ct_times, ct_O]))]; exact .k20 _
      · rw [I (ψ := (UsualPa.times s (UsualPa.S t)).equal (UsualPa.plus (UsualPa.times s t) s)) (e.symm.trans (by rw [rc_equal]; simp [axf, ct_times, ct_plus, ct_S]))]; exact .k21 _ _
  · have m4 := l4 g
    have m5 := l5 g
    rw [g] at H e
    obtain ⟨hA, hB, ⟨h1, r1⟩, h2, r2⟩ := hder_mp.mp H
    obtain ⟨A, rfl⟩ := rc_surj hA
    rw [fml_mp] at e
    exact .k2 (ih _ m4 h1 A r1) (ih _ m5 h2 (A.imp φ) (r2.trans (by rw [e]; rfl)))
  · have m4 := l4 g
    rw [g] at H e
    obtain ⟨hC, hA, ⟨oC, oA⟩, h1, r1⟩ := hder_gen.mp H
    obtain ⟨C, rfl⟩ := rc_surj hC
    obtain ⟨A, rfl⟩ := ro_surj hA
    rw [fml_gen] at e
    have ea : (L a : Q) = a := L_std a
    rw [I (ψ := C.imp A.all) (e.symm.trans (by rw [rc_imp, rc_all]))]
    refine .k9 (a := a) (fun h => oC ?_) (fun h => oA ?_) (ih _ m4 h1 _ (r1.trans ?_))
    · have := oc_rF (𝔐 := standard) C (b := bs 0) (d := 0) h; rwa [ea] at this
    · have := oc_rF (𝔐 := standard) A (b := bs 1) (d := 1) h; rwa [ea] at this
    · rw [rc_imp, rc_inst]
      have : (ct (UsualPa.x a) : Q) = fv a := congrArg (fun x : Q => fv x) ea
      rw [this]
/-- **On ℕ the coded system and the usual system derive the same formulas.** -/
theorem pa_iff (φ : Form) : PA φ ↔ ∃ d : Q, HDer d ∧ fml d = rc φ := ⟨pa_hder, fun ⟨_, h, e⟩ => hder_pa h φ e⟩
end LogicUnity.CrossRepo.WeakBase.Gtz.Hil
