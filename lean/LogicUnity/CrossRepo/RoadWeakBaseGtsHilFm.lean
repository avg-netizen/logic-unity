import LogicUnity.CrossRepo.RoadWeakBaseGtsDv
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilFm

/-!
# WEAK BASE: the formulas of the usual second-order arithmetic (set variables, no set terms) as codes, in every model of RCA₀

* `Fa` is ⊥ and `Im A B` is A → B. **`Hf k j A`**: A is a usual formula, built from ⊥, s = t and t ∈ Y by →, ∀x and ∀Y; **Y is a set variable; there are no set terms**. Bound number variables below k and bound set variables below j may be open. `hf_fa` to `hf_as`: one clause for each sign.
  → is the node with the label that S uses for ∨, and ⊥ is the node 0 ≠ 0. They are codes of their own and are not read as formulas of S. (That the code is also one of `Fm` is `hf_fm`; it is used only for lemmas on codes.)
* `Nt`, `Cj`, `Eqv`: ¬, ∧, ↔, written with → and ⊥.
* `sh_im`, `sh_hal`, `sh_has`: for a usual formula A, `sh A = 0` says that no quantifier over sets occurs in A.
* `nxt k A`: A(Sx). `ins_nxt`: a term c put into A(Sx) gives A(Sc).
* **`tr`**: the translation to S. ⊥ ↦ 0 ≠ 0, A → B ↦ ¬A ∨ B, the rest unchanged. `fm_tr`: it gives formulas of S. `tr_ins`, `tr_insX`: it commutes with `ins`. `oc_tr`: the same free variables. `sh_tr`: the same height of quantifiers over sets.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Usual formulas -/

/-- ⊥ -/
abbrev Fa : 𝔐.N := nd 7 (cst 0) (cst 0)
/-- A → B -/
abbrev Im (A B : 𝔐.N) : 𝔐.N := nd 9 A B
/-- ¬A is A → ⊥, A ∧ B is ¬(A → ¬B), A ↔ B is (A → B) ∧ (B → A). -/
abbrev Nt (A : 𝔐.N) : 𝔐.N := Im A Fa
abbrev Cj (A B : 𝔐.N) : 𝔐.N := Nt (Im A (Nt B))
abbrev Eqv (A B : 𝔐.N) : 𝔐.N := Cj (Im A B) (Im B A)
/-- X is a set variable, free or bound below j. -/
def Vb (j X : 𝔐.N) : Prop := X = fX (p1 X) ∨ (X = bX (p1 X) ∧ p1 X < j)
theorem sig_vb : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Vb (v 0) (v 1) := by unfold Vb; gdd
@[simp] theorem vb_fX {j a : 𝔐.N} : Vb j (fX a) := .inl (by simp)
@[simp] theorem vb_bX {j a : 𝔐.N} : Vb j (bX a) ↔ a < j := by simp [Vb]
theorem hf_ex : ∃ R : 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) ∧ ∀ k j A, R k j A ↔
    A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ (A = El (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Vb j (p2 A)) ∨ (A = Im (p1 A) (p2 A) ∧ R k j (p1 A) ∧ R k j (p2 A)) ∨
    (A = Al (p1 A) ∧ R (k + 1) j (p1 A)) ∨ (A = As (p1 A) ∧ R k (j + 1) (p1 A)) := by
  obtain ⟨R, hR, h⟩ := rel_ex2 (𝔐 := 𝔐) (T := fun k j A s => A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ (A = El (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Vb j (p2 A)) ∨
    (A = Im (p1 A) (p2 A) ∧ ent s (pair (pair k j) (p1 A)) = 1 ∧ ent s (pair (pair k j) (p2 A)) = 1) ∨ (A = Al (p1 A) ∧ ent s (pair (pair (k + 1) j) (p1 A)) = 1) ∨ (A = As (p1 A) ∧ ent s (pair (pair k (j + 1)) (p1 A)) = 1)) (by gdd [sig_tm.ap2, sig_vb.ap2])
  refine ⟨R, hR, fun k j A => ?_⟩
  obtain ⟨s, h, val⟩ := h k j A
  rw [h]
  by_cases A0 : A = 0
  · subst A0; simp [eq_comm (a := (0 : 𝔐.N))]
  have l1 := p1_lt A0
  rw [val _ _ _ le_self_add le_self_add l1, val _ _ _ le_self_add le_self_add (p2_lt A0), val _ _ _ le_rfl le_self_add l1, val _ _ _ le_self_add le_rfl l1]
/-- **A is a usual formula**: built from ⊥, equations and t ∈ Y, Y a set variable, by →, ∀x and ∀Y; bound number variables below k and bound set variables below j may be open. -/
def Hf (k j A : 𝔐.N) : Prop := hf_ex.choose k j A
theorem sig_hf : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Hf (v 0) (v 1) (v 2) := hf_ex.choose_spec.1
theorem hf_iff {k j A : 𝔐.N} : Hf k j A ↔ A = Fa ∨ (A = Eq' (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ (A = El (p1 A) (p2 A) ∧ Tm k (p1 A) ∧ Vb j (p2 A)) ∨ (A = Im (p1 A) (p2 A) ∧ Hf k j (p1 A) ∧ Hf k j (p2 A)) ∨
    (A = Al (p1 A) ∧ Hf (k + 1) j (p1 A)) ∨ (A = As (p1 A) ∧ Hf k (j + 1) (p1 A)) := hf_ex.choose_spec.2 k j A
section
variable {k j s t Y A B F : 𝔐.N}
/-- **The clauses for usual formulas.** -/
@[simp] theorem hf_fa : Hf k j Fa := hf_iff.mpr (.inl rfl)
@[simp] theorem hf_eq : Hf k j (Eq' s t) ↔ Tm k s ∧ Tm k t := by rw [hf_iff]; simp
@[simp] theorem hf_el : Hf k j (El t Y) ↔ Tm k t ∧ Vb j Y := by rw [hf_iff]; simp
@[simp] theorem hf_im : Hf k j (Im A B) ↔ Hf k j A ∧ Hf k j B := by rw [hf_iff]; simp
@[simp] theorem hf_al : Hf k j (Al F) ↔ Hf (k + 1) j F := by rw [hf_iff]; simp
@[simp] theorem hf_as : Hf k j (As F) ↔ Hf k (j + 1) F := by rw [hf_iff]; simp
/-- **`sh A = 0` for a usual formula**: no ∀Y occurs. -/
theorem sh_im : sh (Im A B) = 0 ↔ sh A = 0 ∧ sh B = 0 := by rw [sh_Or, up_eq]; simp
theorem sh_hal : sh (Al F) = 0 ↔ sh F = 0 := by rw [sh_Al, up_eq]
theorem sh_has : sh (As F) ≠ 0 := by rw [sh_As]; exact succ_ne_zero _
end
/-- Induction on usual formulas. -/
theorem hf_ind3 {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (N : ∀ K J, R Fa K J) (E : ∀ s t K J, Tm K s → Tm K t → R (Eq' s t) K J) (M : ∀ t Y K J, Tm K t → Vb J Y → R (El t Y) K J)
    (O : ∀ A B K J, Hf K J A → Hf K J B → R A K J → R B K J → R (Im A B) K J) (U : ∀ F K J, Hf (K+1) J F → R F (K+1) J → R (Al F) K J) (V : ∀ F K J, Hf K (J+1) F → R F K (J+1) → R (As F) K J) : ∀ x K J : 𝔐.N, Hf K J x → R x K J := by
  refine strong3 (R := fun x K J => Hf K J x → R x K J) (by gdd [sig_hf.ap3, h.ap3]) (fun x ih K J h => ?_)
  have l1 : x ≠ 0 → p1 x < x := p1_lt
  have l2 : x ≠ 0 → p2 x < x := p2_lt
  rcases hf_iff.mp h with e | ⟨e, h, k⟩ | ⟨e, h, k⟩ | ⟨e, h, k⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> have t0 : x ≠ 0 := (by rw [e]; exact nd_ne _ _ _)
  · rw [e]; exact N _ _
  · rw [e]; exact E _ _ _ _ h k
  · rw [e]; exact M _ _ _ _ h k
  · rw [e]; exact O _ _ _ _ h k (ih _ (l1 t0) _ _ h) (ih _ (l2 t0) _ _ k)
  · rw [e]; exact U _ _ _ h (ih _ (l1 t0) _ _ h)
  · rw [e]; exact V _ _ _ h (ih _ (l1 t0) _ _ h)
/-- The same with one more number k, which may grow by 1 where a variable is bound. -/
theorem hf_ind {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3)) (N : ∀ k K J, R Fa k K J) (E : ∀ s t k K J, Tm K s → Tm K t → R (Eq' s t) k K J)
    (M : ∀ t Y k K J, Tm K t → Vb J Y → R (El t Y) k K J) (O : ∀ A B k K J, Hf K J A → Hf K J B → R A k K J → R B k K J → R (Im A B) k K J)
    (U : ∀ F k K J, Hf (K+1) J F → (∀ b, R F (k + ic b 10) (K+1) J) → R (Al F) k K J) (V : ∀ F k K J, Hf K (J+1) F → (∀ b, R F (k + ic b 17) K (J+1)) → R (As F) k K J) {x K J : 𝔐.N} (f : Hf K J x) (k : 𝔐.N) : R x k K J := by
  have o (b : Bool) (j : ℕ) : (ic b j : 𝔐.N) ≤ 1 := by unfold ic; split_ifs <;> simp
  have s1 {i K J : 𝔐.N} (b : Bool) (j : ℕ) (l : i < K + J + k + 1) : i + ic b j < K + 1 + J + k + 1 := by
    rw [show K + 1 + J + k + 1 = K + J + k + 1 + 1 by ring]; exact (add_le_add_right (o b j) i).trans_lt (add_lt_add_left l 1)
  have s2 {i K J : 𝔐.N} (b : Bool) (j : ℕ) (l : i < K + J + k + 1) : i + ic b j < K + (J + 1) + k + 1 := by
    rw [show K + (J + 1) + k + 1 = K + 1 + J + k + 1 by ring]; exact s1 b j l
  refine hf_ind3 (R := fun A K J => ∀ i, i < K + J + k + 1 → R A i K J) (by have := fun {m} {a b c d : (Fin m → 𝔐.N) → 𝔐.N} => sig_ap4 (m := m) h (a := a) (b := b) (c := c) (d := d); gdd [this]) ?_ ?_ ?_ ?_ ?_ ?_ x K J f k
    ((lt_succ _ _).mpr (lt_or_eq_of_le le_add_self))
  · exact fun K J i _ => N _ _ _
  · exact fun s t K J h h' i _ => E _ _ _ _ _ h h'
  · exact fun s t K J h h' i _ => M _ _ _ _ _ h h'
  · exact fun A B K J h h' a b i l => O _ _ _ _ _ h h' (a i l) (b i l)
  · exact fun F K J h a i l => U _ _ _ _ h fun b => a _ (s1 b 10 l)
  · exact fun F K J h a i l => V _ _ _ _ h fun b => a _ (s2 b 17 l)
theorem vb_st {K J Y : 𝔐.N} (h : Vb J Y) : St K J Y := by
  rcases h with e | ⟨e, l⟩ <;> rw [e]
  exacts [sw_fX.mpr rfl, sw_bX.mpr l]
/-- The code of a usual formula is also in `Fm`; used only for lemmas on codes. -/
theorem hf_fm {K J A : 𝔐.N} (h : Hf K J A) : Fm K J A :=
  hf_ind3 (R := fun A K J => Fm K J A) (by gdd [(sig_w _).ap3]) (fun _ _ => w_Ne.mpr ⟨tm_zero, tm_zero⟩) (fun _ _ _ _ a b => w_Eq.mpr ⟨a, b⟩) (fun _ _ _ _ a b => w_El.mpr ⟨a, vb_st b⟩) (fun _ _ _ _ _ _ a b => w_Or.mpr ⟨a, b⟩)
    (fun _ _ _ _ a => w_Al.mpr a) (fun _ _ _ _ a => w_As.mpr a) A K J h

/-- One more open place for a set may be allowed. -/
theorem hf_mono {K J A : 𝔐.N} (h : Hf K J A) : Hf K (J + 1) A := by
  refine hf_ind3 (R := fun A K J => Hf K (J + 1) A) (by gdd [sig_hf.ap3]) (fun _ _ => hf_fa) (fun _ _ _ _ a b => hf_eq.mpr ⟨a, b⟩) (fun t Y _ _ a b => hf_el.mpr ⟨a, ?_⟩) (fun _ _ _ _ _ _ a b => hf_im.mpr ⟨a, b⟩)
    (fun _ _ _ _ a => hf_al.mpr a) (fun _ _ _ _ a => hf_as.mpr a) A K J h
  rcases b with e | ⟨e, l⟩ <;> rw [e]
  exacts [vb_fX, vb_bX.mpr (l.trans (lt_succ_self _))]

/-! ### A(Sx), and which formulas come out -/

/-- **A(Sx)**: Sx in the place of the bound number variable x with number k. -/
noncomputable def nxt (k x : 𝔐.N) : 𝔐.N := sbo Gtz.Hil.fn_nxtG false 0 k x
theorem fn_nxt : Fn fun v : Fin 2 → 𝔐.N => nxt (v 0) (v 1) := (fn_sbo Gtz.Hil.fn_nxtG false).app3 (.const 0) (.var 0) (.var 1)
theorem lc_nxt : Lc false (Gtz.Hil.nxtG (𝔐 := 𝔐)) := fun q k x j e h => by rw [Gtz.Hil.nxtG, if_neg fun c => h (e ▸ c.1)]
section
variable {k K J j A F s t c a : 𝔐.N}
/-- **A term c put into A(Sx) gives A(Sc).** -/
theorem ins_nxt (x k : 𝔐.N) : ins false c k (nxt k x) = ins false (Sc c) k x := by
  refine sb_ind (R := fun x k => ins false c k (nxt k x) = ins false (Sc c) k x) (by gdd [(fn_ins _).app3, fn_nxt.app2]) ?_ ?_ ?_ ?_ ?_ x k
  · intro _; simp [nxt]
  · intro x k x0 h
    have g (y : 𝔐.N) : ins false y k x = open Classical in if hd x = L 2 ∧ p1 x = k then y else x := by rw [ins_lf x0 h, insG, fst_pair, snd_pair]; rfl
    rw [nxt, so_lf x0 h, Gtz.Hil.nxtG, g]
    split_ifs with d
    · rw [ins_Sc, g, if_pos d]
    · rw [g, if_neg d]
  · intro x k x0 h a b; unfold nxt at a b ⊢; rw [ins_so] at a b ⊢; rw [ins_so] at a b ⊢
    rw [so_bin x0 h, so_bin ndN_ne (by rwa [hd_ndN]), so_bin x0 h]; simp only [hd_ndN, p1_ndN, p2_ndN]; rw [a, b]
  · intro x k x0 h a; unfold nxt at a ⊢; rw [ins_so, ins_so]
    obtain ⟨j, e, h'⟩ := h.lab
    rw [e] at h
    have := a (k + ic false j); rw [ins_so, ins_so] at this
    rw [so_qu x0 e h, so_qu x0 e h, so_qd _ _ _ _ _ h, this]
  · intro x k h1 h2 h3; unfold nxt; rw [ins_so, ins_so, so_junk h1 h2 h3, so_junk h1 h2 h3, so_zero]
theorem tm_nxt (h : Tm K t) (l : k < K) : Tm K (nxt k t) := by
  refine tm_ind (R := fun t K => k < K → Tm K (nxt k t)) (by gdd [fn_nxt.app2, sig_tm.ap2]) ?_ ?_ ?_ ?_ ?_ t K h l
  · intro _ _; rw [nxt, so_cst lc_nxt]; exact tm_zero
  · intro _ _ _; rw [nxt, so_fv lc_nxt]; exact tm_fv
  · intro a K h l; rw [nxt, so_lf (nd_ne _ _ _) (by simp), Gtz.Hil.nxtG]; split_ifs
    exacts [tm_Sc.mpr (tm_bv.mpr h), tm_bv.mpr h]
  · intro t K _ a l; unfold nxt at a ⊢; rw [so_Sc]; exact tm_Sc.mpr (a l)
  · intro s t K _ _ a b; unfold nxt at a b ⊢; rw [← forall_and]; intro l; rw [so_Ad, so_Mu]; exact ⟨tm_Ad.mpr ⟨a l, b l⟩, tm_Mu.mpr ⟨a l, b l⟩⟩
/-- An operation on number variables does not change set variables. -/
theorem so_vb {G : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)} {q Y : 𝔐.N} (hl : Lc false G) (h : Vb J Y) : sbo hG false q k Y = Y := by
  rcases h with e | ⟨e, l⟩ <;> rw [e]
  exacts [so_fX hl, so_bX hl]
theorem hf_nxt (h : Hf K J A) (l : k < K) : Hf K J (nxt k A) := by
  refine hf_ind (R := fun A k K J => k < K → Hf K J (nxt k A)) (by gdd [sig_hf.ap3, fn_nxt.app2]) ?_ ?_ ?_ ?_ ?_ ?_ h k l
  · intro k K J _; unfold nxt; rw [so_Ne, so_cst lc_nxt]; exact hf_fa
  · intro s t k K J a b l; have a := tm_nxt a l; have b := tm_nxt b l; unfold nxt at a b ⊢; rw [so_Eq]; exact hf_eq.mpr ⟨a, b⟩
  · intro t Y k K J a b l; have a := tm_nxt a l; unfold nxt at a ⊢; rw [so_El, so_vb lc_nxt b]; exact hf_el.mpr ⟨a, b⟩
  · intro A B k K J _ _ a b l; have a := a l; have b := b l; unfold nxt at a b ⊢; rw [so_Or]; exact hf_im.mpr ⟨a, b⟩
  · intro F k K J _ a l; have a := a false (add_lt_add_left l 1); unfold nxt at a ⊢; rw [so_Al]; exact hf_al.mpr a
  · intro F k K J _ a l; have a := a false (by simpa using l); unfold nxt at a ⊢; rw [so_As]; exact hf_as.mpr a
/-- A usual formula A(x) with a term c for x is a usual formula. -/
theorem hf_ins (hc : Tm 0 c) (h : Hf (k + 1) J A) : Hf k J (ins false c k A) := by
  refine hf_ind (R := fun A k K J => K = k + 1 → Hf k J (ins false c k A)) (by gdd [sig_hf.ap3, (fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ ?_ h k rfl
  · intro k K J _; rw [ins_Ne, ins_cst]; exact hf_fa
  · rintro s t k K J a b rfl; rw [ins_Eq]; exact hf_eq.mpr ⟨tm_ins hc _ _ a, tm_ins hc _ _ b⟩
  · rintro t Y k K J a b rfl; rw [ins_El, ins_so _ _ _ Y, so_vb (lc_ins _) b]; exact hf_el.mpr ⟨tm_ins hc _ _ a, b⟩
  · intro A B k K J _ _ a b l; rw [ins_Or]; exact hf_im.mpr ⟨a l, b l⟩
  · rintro F k K J _ a rfl; rw [ins_Al]; exact hf_al.mpr (a false rfl)
  · rintro F k K J _ a rfl; rw [ins_As]; have := a false (by simp); rw [ic_n4, _root_.add_zero] at this ⊢; exact hf_as.mpr this
theorem ins_tm {Y : 𝔐.N} (h : Tm K t) : ins true Y j t = t := so_tm (hG := fn_insG) (lc_ins true) h
/-- A usual formula F(X) with a free set variable for X is a usual formula. -/
theorem hf_insX (a : 𝔐.N) (h : Hf K (j + 1) A) : Hf K j (ins true (fX a) j A) := by
  refine hf_ind (R := fun A j K J => J = j + 1 → Hf K j (ins true (fX a) j A)) (by gdd [sig_hf.ap3, (fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ ?_ h j rfl
  · intro k K J _; rw [ins_Ne, ins_cst]; exact hf_fa
  · rintro s t k K J a b rfl; rw [ins_Eq, ins_tm a, ins_tm b]; exact hf_eq.mpr ⟨a, b⟩
  · rintro t Y k K J a b rfl; rw [ins_El, ins_tm a]; refine hf_el.mpr ⟨a, ?_⟩
    rcases b with e | ⟨e, l⟩ <;> rw [e]
    · rw [ins_fX]; exact vb_fX
    · rw [ins_bX]; split_ifs with c
      exacts [vb_fX, vb_bX.mpr (((lt_succ _ _).mp l).resolve_right c)]
  · intro A B k K J _ _ a b l; rw [ins_Or]; exact hf_im.mpr ⟨a l, b l⟩
  · rintro F k K J _ a rfl; rw [ins_Al]; have := a true (by simp); rw [ic_s1, _root_.add_zero] at this ⊢; exact hf_al.mpr this
  · rintro F k K J _ a rfl; rw [ins_As]; exact hf_as.mpr (a true rfl)
end

/-! ### The translation -/

theorem fn_trG : Fn fun v : Fin 3 → 𝔐.N => Gtz.Hil.trG (v 0) (v 1) (v 2) := .var 2
open Classical in
noncomputable def trM (l x y : 𝔐.N) : 𝔐.N := if l = L 9 then Or' (ng x) y else ndN l x y
theorem fn_trM : Fn fun v : Fin 3 → 𝔐.N => trM (v 0) (v 1) (v 2) := by unfold trM; gdd [fn_ng.app1, fn_ndN.app3]
/-- **The translation to S**: A → B ↦ ¬A ∨ B, the rest unchanged. -/
noncomputable def tr (x : 𝔐.N) : 𝔐.N := sbR fn_trG fn_trM 0 0 x
theorem fn_tr : Fn fun v : Fin 1 → 𝔐.N => tr (v 0) := (fn_sbR (hG := fn_trG) (hM := fn_trM)).app3 (.const 0) (.const 0) (.var 0)
theorem tr_eq (x k : 𝔐.N) : sbR fn_trG fn_trM 0 k x = tr x := by
  refine sb_ind (R := fun x k => sbR fn_trG fn_trM 0 k x = sbR fn_trG fn_trM 0 0 x) (by gdd [(fn_sbR (hG := fn_trG) (hM := fn_trM)).app3]) ?_ ?_ ?_ ?_ ?_ x k
  · intro _; exact sbR_zero.trans sbR_zero.symm
  · intro x k x0 h; rw [sbR_lf x0 h, sbR_lf x0 h]; rfl
  · intro x k x0 h a b; rw [sbR_bin x0 h, sbR_bin x0 h, a, b]
  · intro x k x0 h a; rw [sbR_qu x0 h, sbR_qu x0 h, a, a (0 + _)]
  · intro x k h1 h2 h3; rw [sbR_junk h1 h2 h3, sbR_junk h1 h2 h3]
section
variable {k K J A B F s t a c Y : 𝔐.N}
theorem tr_lf {j : ℕ} (h : Lf (L j : 𝔐.N)) : tr (nd j a 0 : 𝔐.N) = nd j a 0 := by rw [tr, sbR_lf (nd_ne _ _ _) (by rwa [hd_nd])]; rfl
theorem tr_bin {j : ℕ} (h : Bin (L j : 𝔐.N)) (h9 : j ≠ 9) : tr (nd j A B : 𝔐.N) = nd j (tr A) (tr B) := by
  rw [tr, sbR_bin (nd_ne _ _ _) (by rwa [hd_nd]), hd_nd, trM, if_neg (by rwa [L_inj]), p1_nd, p2_nd]; rfl
theorem tr_0 : tr (0 : 𝔐.N) = 0 := sbR_zero
/-- ¬A ∨ B, the translation of →. -/
noncomputable def Ip (A B : 𝔐.N) : 𝔐.N := Or' (ng A) B
@[simp] theorem tr_Im : tr (Im A B) = Ip (tr A) (tr B) := by rw [tr, sbR_bin (nd_ne _ _ _) (by simp), hd_nd, trM, if_pos rfl, p1_nd, p2_nd]; rfl
@[simp] theorem tr_Al : tr (Al F) = Al (tr F) := by rw [tr, sbR_qu (nd_ne _ _ _) (by simp), hd_nd, trM, if_neg (by simp), p1_nd, tr_eq]; rfl
@[simp] theorem tr_As : tr (As F) = As (tr F) := by rw [tr, sbR_qu (nd_ne _ _ _) (by simp), hd_nd, trM, if_neg (by simp), p1_nd, tr_eq]; rfl
theorem tr_tm (h : Tm K t) : tr t = t := by
  refine tm_ind (R := fun t _ => tr t = t) (by gdd [fn_tr.app1]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _; exact tr_lf (by simp)
  · intro _ _; exact tr_lf (by simp)
  · intro _ _ _; exact tr_lf (by simp)
  · intro t _ _ a; rw [tr_bin (by simp) (by norm_num), a, tr_0]
  · intro s t _ _ _ a b; rw [tr_bin (by simp) (by norm_num), tr_bin (by simp) (by norm_num), a, b]; exact ⟨rfl, rfl⟩
theorem tr_vb (h : Vb J Y) : tr Y = Y := by
  rcases h with e | ⟨e, l⟩ <;> rw [e] <;> exact tr_lf (by simp)
theorem tr_Eq (h : Tm K s) (k : Tm K t) : tr (Eq' s t) = Eq' s t := by rw [tr_bin (by simp) (by norm_num), tr_tm h, tr_tm k]
theorem tr_El (h : Tm K t) (k : Vb J Y) : tr (El t Y) = El t Y := by rw [tr_bin (by simp) (by norm_num), tr_tm h, tr_vb k]
@[simp] theorem tr_Fa : tr (Fa : 𝔐.N) = Ne' (cst 0) (cst 0) := by rw [tr_bin (by simp) (by norm_num), tr_lf (by simp)]
/-- **The translation gives formulas of S**, with the same height of the quantifiers over sets. -/
theorem fm_tr (h : Hf K J A) : Fm K J (tr A) := by
  refine hf_ind3 (R := fun A K J => Fm K J (tr A)) (by gdd [fn_tr.app1, (sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_ ?_ A K J h
  · intro _ _; rw [tr_Fa]; exact w_Ne.mpr ⟨tm_zero, tm_zero⟩
  · intro s t _ _ a b; rw [tr_Eq a b]; exact w_Eq.mpr ⟨a, b⟩
  · intro t Y _ _ a b; rw [tr_El a b]; exact w_El.mpr ⟨a, vb_st b⟩
  · intro A B _ _ _ _ a b; rw [tr_Im]; exact w_Or.mpr ⟨(w_ng _ _ _ a).1, b⟩
  · intro F _ _ _ a; rw [tr_Al]; exact w_Al.mpr a
  · intro F _ _ _ a; rw [tr_As]; exact w_As.mpr a
theorem sh_tr (h : Hf K J A) : sh (tr A) = sh A := by
  refine hf_ind3 (R := fun A K J => Hf K J A → sh (tr A) = sh A) (by gdd [fn_tr.app1, fn_sh.app1, sig_hf.ap3]) ?_ ?_ ?_ ?_ ?_ ?_ A K J h h
  · intro _ _ _; rw [tr_Fa]
  · intro s t _ _ a b _; rw [tr_Eq a b]
  · intro t Y _ _ a b _; rw [tr_El a b]
  · intro A B _ _ h h' a b _; rw [tr_Im, Ip, sh_Or, sh_Or, (w_ng _ _ _ (fm_tr h)).2.2.1, a h, b h']
  · intro F _ _ h a _; rw [tr_Al, sh_Al, sh_Al, a h]
  · intro F _ _ h a _; rw [tr_As, sh_As, sh_As, a h]
/-- The same free variables. -/
theorem oc_tr (h : Hf K J A) : Oc a (tr A) ↔ Oc a A := by
  refine hf_ind3 (R := fun A _ _ => Oc a (tr A) ↔ Oc a A) (by gdd [fn_tr.app1, sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ ?_ A K J h
  · intro _ _; rw [tr_Fa]
  · intro s t _ _ a b; rw [tr_Eq a b]
  · intro t Y _ _ a b; rw [tr_El a b]
  · intro A B _ _ h _ a b; rw [tr_Im, Ip, oc_Or, oc_Or, oc_ng _ _ _ (fm_tr h), a, b]
  · intro F _ _ _ a; rw [tr_Al, oc_Al, oc_Al, a]
  · intro F _ _ _ a; rw [tr_As, oc_As, oc_As, a]
/-- An operation on bound variables commutes with the translation, if it makes terms from terms and set variables from set variables. -/
theorem tr_so {G : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {hG : Fn fun v : Fin 3 → 𝔐.N => G (v 0) (v 1) (v 2)} {b : Bool} {q : 𝔐.N} (hl : Lc b G) (hT : ∀ K k t, Tm K t → tr (sbo hG b q k t) = sbo hG b q k t)
    (hY : ∀ J k Y, Vb J Y → tr (sbo hG b q k Y) = sbo hG b q k Y) (h : Hf K J A) (k : 𝔐.N) : tr (sbo hG b q k A) = sbo hG b q k (tr A) := by
  refine hf_ind (R := fun A k _ _ => tr (sbo hG b q k A) = sbo hG b q k (tr A)) (by gdd [fn_tr.app1, (fn_sbo hG b).app3]) ?_ ?_ ?_ ?_ ?_ ?_ h k
  · intro k _ _; rw [tr_Fa, so_Ne, so_cst hl, tr_Fa]
  · intro s t k _ _ a b; rw [tr_Eq a b, so_Eq, tr_bin (by simp) (by norm_num), hT _ _ _ a, hT _ _ _ b]
  · intro t Y k _ _ a b; rw [tr_El a b, so_El, tr_bin (by simp) (by norm_num), hT _ _ _ a, hY _ _ _ b]
  · intro A B k _ _ h _ a b; rw [so_Or, tr_Im, tr_Im, Ip, Ip, so_Or, (so_ng (fm_tr h) k).1, a, b]
  · intro F k _ _ _ a; rw [so_Al, tr_Al, tr_Al, so_Al, a]
  · intro F k _ _ _ a; rw [so_As, tr_As, tr_As, so_As, a]
/-- **The translation of A(c) is the translation of A(x) with c for x**; for a term c and for a set variable. -/
theorem tr_ins (hc : Tm 0 c) (h : Hf K J A) (k : 𝔐.N) : tr (ins false c k A) = ins false c k (tr A) := by
  refine tr_so (hG := fn_insG) (lc_ins false) (fun K k t h => ?_) (fun J k Y h => by rw [so_vb (lc_ins _) h, tr_vb h]) h k
  change tr (ins false c k t) = ins false c k t
  refine tm_ind (R := fun t _ => tr (ins false c k t) = ins false c k t) (by gdd [fn_tr.app1, (fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _; rw [ins_cst]; exact tr_lf (by simp)
  · intro _ _; rw [ins_fv]; exact tr_lf (by simp)
  · intro _ _ _; rw [ins_bv]; split_ifs; exacts [tr_tm hc, tr_lf (by simp)]
  · intro t _ _ a; rw [ins_Sc, tr_bin (by simp) (by norm_num), a, tr_0]
  · intro s t _ _ _ a b; rw [ins_Ad, ins_Mu, tr_bin (by simp) (by norm_num), tr_bin (by simp) (by norm_num), a, b]; exact ⟨rfl, rfl⟩
theorem tr_insX (a : 𝔐.N) (h : Hf K J A) (k : 𝔐.N) : tr (ins true (fX a) k A) = ins true (fX a) k (tr A) := by
  refine tr_so (hG := fn_insG) (lc_ins true) (fun K k t h => by rw [so_tm (lc_ins _) h, tr_tm h]) (fun J k Y h => ?_) h k
  change tr (ins true (fX a) k Y) = ins true (fX a) k Y
  rcases h with e | ⟨e, l⟩ <;> rw [e]
  · rw [ins_fX]; exact tr_lf (by simp)
  · rw [ins_bX]; split_ifs <;> exact tr_lf (by simp)
end
end LogicUnity.CrossRepo.WeakBase.Gts.Hil
