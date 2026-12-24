import LogicUnity.CrossRepo.RoadWeakBaseGtzStdPa

/-!
# WEAK BASE: the formulas of the usual Peano arithmetic as codes, in every model of RCA₀

* `Fa` is ⊥ and `Im A B` is A → B. **`Hf k A`**: A is a usual formula, built from ⊥ and s = t by → and ∀; bound variables below k may be open. `hf_fa`, `hf_eq`, `hf_im`, `hf_al`: one clause for each sign.
  → is the node with the label that PAT uses for ∨, and ⊥ is the node 0 ≠ 0. They are codes of their own and are not read as formulas of PAT.
* `nxt k A`: A(Sx), the successor of the bound variable k in its own place. `ins_nxt`: a term c put into A(Sx) gives A(Sc).
* **`tr`**: the translation to PAT. ⊥ ↦ 0 ≠ 0, A → B ↦ ¬A ∨ B, the rest unchanged. `fm_tr`: it gives formulas of PAT. `tr_ins`: it commutes with `ins`. `oc_tr`: the same free variables.
* `tm_ind`, `fm_ind`, `hf_ind`: induction on terms, formulas of PAT, usual formulas, inside the model. `ng_ng`, `fm_ng`, `oc_ng`, `sb_ng`: ¬ on codes.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gtz.Std RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Induction inside the model -/

/-- Induction on terms. -/
theorem tm_ind {R : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) {K : 𝔐.N} (c : R (cst 0)) (f : ∀ a, R (fv a)) (b : ∀ i, i < K → R (bv i)) (S : ∀ t, R t → R (Sc t))
    (A : ∀ s t, R s → R t → R (Ad s t)) (M : ∀ s t, R s → R t → R (Mu s t)) {t : 𝔐.N} : Tm K t → R t := by
  refine strong1 (R := fun t => Tm K t → R t) (by gdd [sig_tm.ap2, h.ap1]) (fun t ih h => ?_) t
  have l1 : t ≠ 0 → p1 t < t := p1_lt
  have l2 : t ≠ 0 → p2 t < t := p2_lt
  rcases tm_iff.mp h with e | e | ⟨e, l⟩ | ⟨e, h⟩ | ⟨e | e, h, k⟩
  · exact e ▸ c
  · rw [e]; exact f _
  · rw [e]; exact b _ l
  · have t0 : t ≠ 0 := by rw [e]; exact nd_ne _ _ _
    rw [e]; exact S _ (ih _ (l1 t0) h)
  · have t0 : t ≠ 0 := by rw [e]; exact nd_ne _ _ _
    rw [e]; exact A _ _ (ih _ (l1 t0) h) (ih _ (l2 t0) k)
  · have t0 : t ≠ 0 := by rw [e]; exact nd_ne _ _ _
    rw [e]; exact M _ _ (ih _ (l1 t0) h) (ih _ (l2 t0) k)
/-- Induction on formulas of PAT, with one more number k that grows with K at each quantifier. -/
theorem fm_ind {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (E : ∀ s t K k, Tm K s → Tm K t → R (Eq' s t) K k) (N : ∀ s t K k, Tm K s → Tm K t → R (Ne' s t) K k)
    (A : ∀ A B K k, Fm K A → Fm K B → R A K k → R B K k → R (An A B) K k) (O : ∀ A B K k, Fm K A → Fm K B → R A K k → R B K k → R (Or' A B) K k)
    (U : ∀ F K k, Fm (K+1) F → R F (K+1) (k+1) → R (Al F) K k) (X : ∀ F K k, Fm (K+1) F → R F (K+1) (k+1) → R (Ex' F) K k) : ∀ {x K : 𝔐.N}, Fm K x → ∀ k, R x K k := by
  intro x K f k
  refine strong3 (R := fun x K k => Fm K x → R x K k) (by gdd [sig_fm.ap2, h.ap3]) (fun x ih K k h => ?_) x K k f
  have l1 : x ≠ 0 → p1 x < x := p1_lt
  have l2 : x ≠ 0 → p2 x < x := p2_lt
  rcases fm_iff.mp h with ⟨e | e, h, k⟩ | ⟨e | e, h, k⟩ | ⟨e | e, h⟩ <;> have t0 : x ≠ 0 := (by rw [e]; exact nd_ne _ _ _)
  · rw [e]; exact E _ _ _ _ h k
  · rw [e]; exact N _ _ _ _ h k
  · rw [e]; exact A _ _ _ _ h k (ih _ (l1 t0) _ _ h) (ih _ (l2 t0) _ _ k)
  · rw [e]; exact O _ _ _ _ h k (ih _ (l1 t0) _ _ h) (ih _ (l2 t0) _ _ k)
  · rw [e]; exact U _ _ _ h (ih _ (l1 t0) _ _ h)
  · rw [e]; exact X _ _ _ h (ih _ (l1 t0) _ _ h)

theorem tm_mono {K K' t : 𝔐.N} (h : Tm K t) (l : K ≤ K') : Tm K' t :=
  tm_ind (R := fun t => Tm K' t) (by gdd [sig_tm.ap2]) (by simp) (by simp) (fun i h => tm_bv.mpr (h.trans_le l)) (fun _ => tm_Sc.mpr) (fun _ _ a b => tm_Ad.mpr ⟨a, b⟩) (fun _ _ a b => tm_Mu.mpr ⟨a, b⟩) h
/-- ¬¬A = A, and ¬A is a formula. -/
theorem ng_ng {K A : 𝔐.N} (h : Fm K A) : ng (ng A) = A :=
  fm_ind (R := fun A _ _ => ng (ng A) = A) (by gdd [fn_ng.app1]) (by simp) (by simp) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) (fun _ _ _ _ a => by simp [a]) h 0
theorem fm_ng {K A : 𝔐.N} (h : Fm K A) : Fm K (ng A) :=
  fm_ind (R := fun A K _ => Fm K (ng A)) (by gdd [fn_ng.app1, sig_fm.ap2]) (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) (fun _ _ _ _ a => by simp [a]) h 0
theorem oc_ng {a K A : 𝔐.N} (h : Fm K A) : Oc a (ng A) ↔ Oc a A :=
  fm_ind (R := fun A _ _ => Oc a (ng A) ↔ Oc a A) (by gdd [fn_ng.app1, sig_oc.ap2]) (by simp) (by simp) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) (fun _ _ _ _ a => by simp [a]) h 0

/-! ### Operations that change bound variables only -/

section
variable {G : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)} {q k K n A B F s t : 𝔐.N}
theorem sb_cst : sbR hG fn_ndN q k (cst n) = G q k (cst n) := sbR_lf (nd_ne _ _ _) (by simp)
theorem sb_fv : sbR hG fn_ndN q k (fv n) = G q k (fv n) := sbR_lf (nd_ne _ _ _) (by simp)
theorem sb_bv : sbR hG fn_ndN q k (bv n) = G q k (bv n) := sbR_lf (nd_ne _ _ _) (by simp)
@[simp] theorem sb_Sc : sbR hG fn_ndN q k (Sc A) = Sc (sbR hG fn_ndN q k A) := by rw [sbR_bin (nd_ne _ _ _) (by simp)]; simp [sbR_zero]
@[simp] theorem sb_Ad : sbR hG fn_ndN q k (Ad A B) = Ad (sbR hG fn_ndN q k A) (sbR hG fn_ndN q k B) := by rw [sbR_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem sb_Mu : sbR hG fn_ndN q k (Mu A B) = Mu (sbR hG fn_ndN q k A) (sbR hG fn_ndN q k B) := by rw [sbR_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem sb_Eq : sbR hG fn_ndN q k (Eq' A B) = Eq' (sbR hG fn_ndN q k A) (sbR hG fn_ndN q k B) := by rw [sbR_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem sb_Ne : sbR hG fn_ndN q k (Ne' A B) = Ne' (sbR hG fn_ndN q k A) (sbR hG fn_ndN q k B) := by rw [sbR_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem sb_An : sbR hG fn_ndN q k (An A B) = An (sbR hG fn_ndN q k A) (sbR hG fn_ndN q k B) := by rw [sbR_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem sb_Or : sbR hG fn_ndN q k (Or' A B) = Or' (sbR hG fn_ndN q k A) (sbR hG fn_ndN q k B) := by rw [sbR_bin (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem sb_Al : sbR hG fn_ndN q k (Al F) = Al (sbR hG fn_ndN q (k + 1) F) := by rw [sbR_qu (nd_ne _ _ _) (by simp)]; simp
@[simp] theorem sb_Ex : sbR hG fn_ndN q k (Ex' F) = Ex' (sbR hG fn_ndN q (k + 1) F) := by rw [sbR_qu (nd_ne _ _ _) (by simp)]; simp
/-- ¬ commutes with such an operation. -/
theorem sb_ng (h : Fm K A) (k : 𝔐.N) : sbR hG fn_ndN q k (ng A) = ng (sbR hG fn_ndN q k A) :=
  fm_ind (R := fun A _ k => sbR hG fn_ndN q k (ng A) = ng (sbR hG fn_ndN q k A)) (by gdd [fn_ng.app1, (fn_sbR (hG := hG) (hM := fn_ndN)).app3]) (by simp) (by simp)
    (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) (fun _ _ _ _ a => by simp [a]) h k
end
theorem ins_ng {K A : 𝔐.N} (h : Fm K A) (c k : 𝔐.N) : ins c k (ng A) = ng (ins c k A) := sb_ng h k

/-! ### Usual formulas -/

/-- ⊥ -/
abbrev Fa : 𝔐.N := nd 7 (cst 0) (cst 0)
/-- A → B -/
abbrev Im (A B : 𝔐.N) : 𝔐.N := nd 9 A B
theorem hf_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ k A, R k A ↔
    A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ (A = Im (p1 A) (p2 A) ∧ R k (p1 A) ∧ R k (p2 A)) ∨ (A = Al (p1 A) ∧ R (k + 1) (p1 A)) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ k A s => A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨
    (A = Im (p1 A) (p2 A) ∧ ent s (pair 0 (pair k (p1 A))) = 1 ∧ ent s (pair 0 (pair k (p2 A))) = 1) ∨ (A = Al (p1 A) ∧ ent s (pair 0 (pair (k + 1) (p1 A))) = 1)) (by gdd [sig_tm.ap2])
  refine ⟨fun k t => R 0 k t, hR.ap3 (.const 0) (.var 0) (.var 1), fun k t => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 k t
  beta_reduce; rw [h]
  by_cases t0 : t = 0
  · subst t0; simp [eq_comm (a := (0 : 𝔐.N))]
  rw [val _ _ le_self_add (p1_lt t0), val _ _ le_self_add (p2_lt t0), val _ _ (add_le_add_right (one_le t0) k) (p1_lt t0)]
/-- **A is a usual formula**: built from ⊥ and equations by → and ∀; bound variables below k may be open. -/
def Hf (k A : 𝔐.N) : Prop := hf_ex.choose k A
theorem sig_hf : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Hf (v 0) (v 1) := hf_ex.choose_spec.1
theorem hf_iff {k A : 𝔐.N} : Hf k A ↔ A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ (A = Im (p1 A) (p2 A) ∧ Hf k (p1 A) ∧ Hf k (p2 A)) ∨ (A = Al (p1 A) ∧ Hf (k + 1) (p1 A)) := hf_ex.choose_spec.2 k A
section
variable {k s t A B F : 𝔐.N}
/-- **The clauses for usual formulas.** -/
@[simp] theorem hf_fa : Hf k Fa := hf_iff.mpr (.inl rfl)
@[simp] theorem hf_eq : Hf k (Eq' s t) ↔ Tm k s ∧ Tm k t := by rw [hf_iff]; simp
@[simp] theorem hf_im : Hf k (Im A B) ↔ Hf k A ∧ Hf k B := by rw [hf_iff]; simp
@[simp] theorem hf_al : Hf k (Al F) ↔ Hf (k + 1) F := by rw [hf_iff]; simp
end
/-- Induction on usual formulas. -/
theorem hf_ind {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (N : ∀ K k, R Fa K k) (E : ∀ s t K k, Tm K s → Tm K t → R (Eq' s t) K k)
    (O : ∀ A B K k, Hf K A → Hf K B → R A K k → R B K k → R (Im A B) K k) (U : ∀ F K k, Hf (K+1) F → R F (K+1) (k+1) → R (Al F) K k) : ∀ {x K : 𝔐.N}, Hf K x → ∀ k, R x K k := by
  intro x K f k
  refine strong3 (R := fun x K k => Hf K x → R x K k) (by gdd [sig_hf.ap2, h.ap3]) (fun x ih K k h => ?_) x K k f
  have l1 : x ≠ 0 → p1 x < x := p1_lt
  have l2 : x ≠ 0 → p2 x < x := p2_lt
  rcases hf_iff.mp h with e | ⟨e, h, k⟩ | ⟨e, h, k⟩ | ⟨e, h⟩ <;> have t0 : x ≠ 0 := (by rw [e]; exact nd_ne _ _ _)
  · rw [e]; exact N _ _
  · rw [e]; exact E _ _ _ _ h k
  · rw [e]; exact O _ _ _ _ h k (ih _ (l1 t0) _ _ h) (ih _ (l2 t0) _ _ k)
  · rw [e]; exact U _ _ _ h (ih _ (l1 t0) _ _ h)

/-! ### A(c) and A(Sx) -/

open Classical in
noncomputable def nxtG (_ k x : 𝔐.N) : 𝔐.N := if hd x = L 2 ∧ p1 x = k then Sc x else x
theorem fn_nxtG : Fn fun v : Fin 3 → 𝔐.N => nxtG (v 0) (v 1) (v 2) := by unfold nxtG; gdd
/-- **A(Sx)**: Sx in the place of the bound variable x with number k. -/
noncomputable def nxt (k x : 𝔐.N) : 𝔐.N := sbR fn_nxtG fn_ndN 0 k x
theorem fn_nxt : Fn fun v : Fin 2 → 𝔐.N => nxt (v 0) (v 1) := (fn_sbR (hG := fn_nxtG) (hM := fn_ndN)).app3 (.const 0) (.var 0) (.var 1)
section
variable {k K n A B F s t c : 𝔐.N}
@[simp] theorem nxt_cst : nxt k (cst n) = cst n := by rw [nxt, sb_cst, nxtG, if_neg (by simp)]
@[simp] theorem nxt_fv : nxt k (fv n) = fv n := by rw [nxt, sb_fv, nxtG, if_neg (by simp)]
theorem nxt_same : nxt k (bv k) = Sc (bv k) := by rw [nxt, sb_bv, nxtG, if_pos (by simp)]
theorem nxt_other (h : n ≠ k) : nxt k (bv n) = bv n := by rw [nxt, sb_bv, nxtG, if_neg (by simpa using h)]
@[simp] theorem nxt_Sc : nxt k (Sc A) = Sc (nxt k A) := sb_Sc
@[simp] theorem nxt_Ad : nxt k (Ad A B) = Ad (nxt k A) (nxt k B) := sb_Ad
@[simp] theorem nxt_Mu : nxt k (Mu A B) = Mu (nxt k A) (nxt k B) := sb_Mu
@[simp] theorem nxt_Eq : nxt k (Eq' A B) = Eq' (nxt k A) (nxt k B) := sb_Eq
@[simp] theorem nxt_Ne : nxt k (Ne' A B) = Ne' (nxt k A) (nxt k B) := sb_Ne
@[simp] theorem nxt_Im : nxt k (Im A B) = Im (nxt k A) (nxt k B) := sb_Or
@[simp] theorem nxt_Al : nxt k (Al F) = Al (nxt (k + 1) F) := sb_Al

theorem tm_nxt (h : Tm K t) (l : k < K) : Tm K (nxt k t) :=
  tm_ind (R := fun t => Tm K (nxt k t)) (by gdd [sig_tm.ap2, fn_nxt.app2]) (by simp) (by simp)
    (fun i h => by by_cases e : i = k; · { rw [e, nxt_same]; simpa using l }; · { rw [nxt_other e]; simpa using h }) (fun _ a => by simpa using a) (fun _ _ a b => by simp [a, b]) (fun _ _ a b => by simp [a, b]) h
theorem hf_nxt (h : Hf K A) (l : k < K) : Hf K (nxt k A) :=
  hf_ind (R := fun A K k => k < K → Hf K (nxt k A)) (by gdd [sig_hf.ap2, fn_nxt.app2]) (by simp) (fun _ _ _ _ a b l => by simp [tm_nxt a l, tm_nxt b l]) (fun _ _ _ _ _ _ a b l => by simp [a l, b l])
    (fun _ _ _ _ a l => by simpa using a (add_lt_add_left l 1)) h k l
theorem insT_nxt (h : Tm K t) : ins c k (nxt k t) = ins (Sc c) k t :=
  tm_ind (R := fun t => ins c k (nxt k t) = ins (Sc c) k t) (by gdd [fn_ins.app3, fn_nxt.app2]) (by simp) (by simp)
    (fun i h => by by_cases e : i = k; · { rw [e, nxt_same, ins_Sc, ins_bv_same, ins_bv_same] }; · { rw [nxt_other e, ins_bv_other _ _ _ e, ins_bv_other _ _ _ e] }) (fun _ a => by simp [a]) (fun _ _ a b => by simp [a, b]) (fun _ _ a b => by simp [a, b]) h
/-- **A term c put into A(Sx) gives A(Sc).** -/
theorem ins_nxt (h : Hf K A) (k : 𝔐.N) : ins c k (nxt k A) = ins (Sc c) k A :=
  hf_ind (R := fun A _ k => ins c k (nxt k A) = ins (Sc c) k A) (by gdd [fn_ins.app3, fn_nxt.app2]) (by simp) (fun _ _ _ _ a b => by simp [insT_nxt a, insT_nxt b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) h k

theorem tm_ins (hc : Tm 0 c) (h : Tm (k + 1) t) : Tm k (ins c k t) :=
  tm_ind (R := fun t => Tm k (ins c k t)) (by gdd [sig_tm.ap2, fn_ins.app3]) (by simp) (by simp)
    (fun i h => by
      by_cases e : i = k
      · rw [e, ins_bv_same]; exact tm_mono hc zero_le
      · rw [ins_bv_other _ _ _ e]; exact tm_bv.mpr (((lt_succ _ _).mp h).resolve_right e)) (fun _ a => by simpa using a) (fun _ _ a b => by simp [a, b]) (fun _ _ a b => by simp [a, b]) h
theorem fm_ins (hc : Tm 0 c) (h : Fm (k + 1) A) : Fm k (ins c k A) :=
  fm_ind (R := fun A K k => K = k + 1 → Fm k (ins c k A)) (by gdd [sig_fm.ap2, fn_ins.app3]) (fun _ _ _ _ a b e => by subst e; simp [tm_ins hc a, tm_ins hc b]) (fun _ _ _ _ a b e => by subst e; simp [tm_ins hc a, tm_ins hc b])
    (fun _ _ _ _ _ _ a b e => by simp [a e, b e]) (fun _ _ _ _ _ _ a b e => by simp [a e, b e]) (fun _ _ _ _ a e => by simpa using a (by rw [e])) (fun _ _ _ _ a e => by simpa using a (by rw [e])) h k rfl
/-- A usual formula A(x) with a term c for x is a usual formula. -/
theorem hf_ins (hc : Tm 0 c) (h : Hf (k + 1) A) : Hf k (ins c k A) :=
  hf_ind (R := fun A K k => K = k + 1 → Hf k (ins c k A)) (by gdd [sig_hf.ap2, fn_ins.app3]) (by simp) (fun _ _ _ _ a b e => by subst e; simp [tm_ins hc a, tm_ins hc b])
    (fun _ _ _ _ _ _ a b e => by simp [a e, b e]) (fun _ _ _ _ a e => by simpa using a (by rw [e])) h k rfl
end

/-! ### The translation -/

def trG (_ _ x : 𝔐.N) : 𝔐.N := x
theorem fn_trG : Fn fun v : Fin 3 → 𝔐.N => trG (v 0) (v 1) (v 2) := .var 2
open Classical in
noncomputable def trM (l x y : 𝔐.N) : 𝔐.N := if l = L 9 then Or' (ng x) y else ndN l x y
theorem fn_trM : Fn fun v : Fin 3 → 𝔐.N => trM (v 0) (v 1) (v 2) := by unfold trM; gdd [fn_ng.app1, fn_ndN.app3]
/-- **The translation to PAT**: A → B ↦ ¬A ∨ B, the rest unchanged. -/
noncomputable def tr (x : 𝔐.N) : 𝔐.N := sbR fn_trG fn_trM 0 0 x
theorem fn_tr : Fn fun v : Fin 1 → 𝔐.N => tr (v 0) := (fn_sbR (hG := fn_trG) (hM := fn_trM)).app3 (.const 0) (.const 0) (.var 0)
theorem tr_eq (x k : 𝔐.N) : sbR fn_trG fn_trM 0 k x = tr x := by
  refine strong2 (R := fun x k => sbR fn_trG fn_trM 0 k x = sbR fn_trG fn_trM 0 0 x) (by gdd [(fn_sbR (hG := fn_trG) (hM := fn_trM)).app3]) (fun x ih k => ?_) x k
  by_cases x0 : x = 0
  · subst x0; exact sbR_zero.trans sbR_zero.symm
  by_cases h1 : Lf (hd x)
  · rw [sbR_lf x0 h1, sbR_lf x0 h1]; rfl
  by_cases h2 : Bin (hd x)
  · rw [sbR_bin x0 h2, sbR_bin x0 h2, ih _ (p1_lt x0) k, ih _ (p2_lt x0) k]
  by_cases h3 : Qu (hd x)
  · rw [sbR_qu x0 h3, sbR_qu x0 h3, ih _ (p1_lt x0) (k + 1), ih _ (p1_lt x0) (0 + 1)]
  · rw [sbR_junk h1 h2 h3, sbR_junk h1 h2 h3]
section
variable {k K n A B F s t a c : 𝔐.N}
@[simp] theorem tr_lf {j : ℕ} (h : j < 3) : tr (nd j n 0 : 𝔐.N) = nd j n 0 := by rw [tr, sbR_lf (nd_ne _ _ _) (by rw [hd_nd]; interval_cases j <;> simp [Lf])]; rfl
theorem tr_bin {j : ℕ} (h : Bin (L j : 𝔐.N)) (h9 : j ≠ 9) : tr (nd j A B : 𝔐.N) = nd j (tr A) (tr B) := by
  rw [tr, sbR_bin (nd_ne _ _ _) (by rwa [hd_nd]), hd_nd, trM, if_neg (by rwa [L_inj]), p1_nd, p2_nd]; rfl
theorem tr_0 : tr (0 : 𝔐.N) = 0 := sbR_zero
@[simp] theorem tr_Im : tr (Im A B) = Or' (ng (tr A)) (tr B) := by rw [tr, sbR_bin (nd_ne _ _ _) (by simp), hd_nd, trM, if_pos rfl, p1_nd, p2_nd]; rfl
@[simp] theorem tr_Al : tr (Al F) = Al (tr F) := by rw [tr, sbR_qu (nd_ne _ _ _) (by simp), hd_nd, trM, if_neg (by simp), p1_nd, tr_eq]; rfl
theorem tr_tm (h : Tm K t) : tr t = t :=
  tm_ind (R := fun t => tr t = t) (by gdd [fn_tr.app1]) (tr_lf (by norm_num)) (fun _ => tr_lf (by norm_num)) (fun _ _ => tr_lf (by norm_num)) (fun _ a => by rw [tr_bin (by simp) (by norm_num), a, tr_0])
    (fun _ _ a b => by rw [tr_bin (by simp) (by norm_num), a, b]) (fun _ _ a b => by rw [tr_bin (by simp) (by norm_num), a, b]) h
theorem tr_Eq (h : Tm K s) (k : Tm K t) : tr (Eq' s t) = Eq' s t := by rw [tr_bin (by simp) (by norm_num), tr_tm h, tr_tm k]
@[simp] theorem tr_Fa : tr (Fa : 𝔐.N) = Ne' (cst 0) (cst 0) := by rw [tr_bin (by simp) (by norm_num), tr_lf (by norm_num)]
/-- **The translation gives formulas of PAT.** -/
theorem fm_tr (h : Hf K A) : Fm K (tr A) :=
  hf_ind (R := fun A K _ => Fm K (tr A)) (by gdd [fn_tr.app1, sig_fm.ap2]) (by simp) (fun _ _ _ _ a b => by simp [tr_Eq a b, a, b]) (fun _ _ _ _ _ _ a b => by simp [fm_ng a, b]) (fun _ _ _ _ a => by simpa using a) h 0
/-- The same free variables. -/
theorem oc_tr (h : Hf K A) : Oc a (tr A) ↔ Oc a A :=
  hf_ind (R := fun A _ _ => Oc a (tr A) ↔ Oc a A) (by gdd [fn_tr.app1, sig_oc.ap2]) (by simp) (fun _ _ _ _ a b => by rw [tr_Eq a b]) (fun _ _ _ _ c _ a b => by simp [oc_ng (fm_tr c), a, b]) (fun _ _ _ _ a => by simp [a]) h 0
/-- An operation that changes bound variables only commutes with the translation, if it puts terms in their place. -/
theorem tr_sb {G : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)} {q : 𝔐.N} (g0 : ∀ k, tr (G q k (cst 0)) = G q k (cst 0)) (g1 : ∀ k a, tr (G q k (fv a)) = G q k (fv a))
    (g2 : ∀ k i, tr (G q k (bv i)) = G q k (bv i)) (h : Hf K A) (k : 𝔐.N) : tr (sbR hG fn_ndN q k A) = sbR hG fn_ndN q k (tr A) := by
  have T : ∀ {K t : 𝔐.N}, Tm K t → ∀ k, tr (sbR hG fn_ndN q k t) = sbR hG fn_ndN q k t := fun {K t} h k =>
    tm_ind (R := fun t => tr (sbR hG fn_ndN q k t) = sbR hG fn_ndN q k t) (by gdd [fn_tr.app1, (fn_sbR (hG := hG) (hM := fn_ndN)).app3]) (by rw [sb_cst, g0]) (fun _ => by rw [sb_fv, g1]) (fun _ _ => by rw [sb_bv, g2])
      (fun _ a => by rw [sb_Sc, tr_bin (by simp) (by norm_num), a, tr_0]) (fun _ _ a b => by rw [sb_Ad, tr_bin (by simp) (by norm_num), a, b]) (fun _ _ a b => by rw [sb_Mu, tr_bin (by simp) (by norm_num), a, b]) h
  refine hf_ind (R := fun A _ k => tr (sbR hG fn_ndN q k A) = sbR hG fn_ndN q k (tr A)) (by gdd [fn_tr.app1, (fn_sbR (hG := hG) (hM := fn_ndN)).app3]) ?_ ?_ ?_ ?_ h k
  · intro K k; rw [tr_Fa, sb_Ne, tr_bin (by simp) (by norm_num), T (K := 0) tm_zero]
  · intro s t K k a b; rw [tr_Eq a b, sb_Eq, tr_bin (by simp) (by norm_num), T a, T b]
  · intro A B K k a b c d; rw [sb_Or, tr_Im, tr_Im, sb_Or, sb_ng (fm_tr a), c, d]
  · intro F K k a b; rw [sb_Al, tr_Al, tr_Al, sb_Al, b]
/-- **The translation of A(c) is the translation of A(x) with c for x.** -/
theorem tr_ins (hc : Tm 0 c) (h : Hf K A) (k : 𝔐.N) : tr (ins c k A) = ins c k (tr A) := by
  refine tr_sb (hG := fn_insG) (fun k => ?_) (fun k a => ?_) (fun k i => ?_) h k
  · rw [insG, if_neg (by simp)]; exact tr_lf (by norm_num)
  · rw [insG, if_neg (by simp)]; exact tr_lf (by norm_num)
  · rw [insG]; split_ifs
    exacts [tr_tm hc, tr_lf (by norm_num)]
theorem tr_nxt (h : Hf K A) (k : 𝔐.N) : tr (nxt k A) = nxt k (tr A) := by
  refine tr_sb (hG := fn_nxtG) (fun k => ?_) (fun k a => ?_) (fun k i => ?_) h k
  · rw [nxtG, if_neg (by simp)]; exact tr_lf (by norm_num)
  · rw [nxtG, if_neg (by simp)]; exact tr_lf (by norm_num)
  · rw [nxtG]; split_ifs
    exacts [tr_tm (tm_Sc.mpr (tm_bv.mpr (lt_succ_self i))), tr_lf (by norm_num)]
end
end LogicUnity.CrossRepo.WeakBase.Gtz.Hil
