import RoadWeakBaseUnpSetUCal

/-!
# WEAK BASE: the formulas of the system S with set terms, written without set terms, in every model of RCA₀

* `sft t`: the term t below one more number quantifier (all open places move by one).
* **`un A`, `dn' A`**: the formula A of S, and its negation, as usual formulas with ⊥, →, ∀x, ∀X only. **t ∈ {x : A} becomes ∀x(x = t → A(x))**; no term is put into A. `un_ng`; `un_dn`: one of the two is the negation of the other; `hf_un`: they are usual formulas; `sh_un`: without quantifiers over sets if A is; `un_ins`, `un_insX`: they commute with `ins`; `oc_un`.
* `ds l`: for a list l of formulas, ¬A₁ → (¬A₂ → … → ⊥); `ds_in`, `ds_el`. `ax_hv`: the arithmetical axioms. These parts are made from `RoadWeakBaseUnprovPaRev` by a script.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {A B C F G s t x y a k K J c l D X : 𝔐.N} {Γ : List 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### A term below one more quantifier -/

open Classical in
noncomputable def sftG (_ _ x : 𝔐.N) : 𝔐.N := if hd x = L 2 then bv (p1 x + 1) else x
theorem fn_sftG : Fn fun v : Fin 3 → 𝔐.N => sftG (v 0) (v 1) (v 2) := by unfold sftG; gdd
theorem lc_sft : Lc false (sftG (𝔐 := 𝔐)) := fun q k x j e h => by
  have : hd x ≠ L 2 := fun c => h (e.symm.trans c)
  rw [sftG, if_neg this]
/-- **t with all open places moved by one.** -/
noncomputable def sft (t : 𝔐.N) : 𝔐.N := sbo fn_sftG false 0 0 t
theorem fn_sft : Fn fun v : Fin 1 → 𝔐.N => sft (v 0) := (fn_sbo fn_sftG false).app3 (.const 0) (.const 0) (.var 0)
@[simp] theorem sft_cst : sft (cst a : 𝔐.N) = cst a := so_cst lc_sft
@[simp] theorem sft_fv : sft (fv a : 𝔐.N) = fv a := so_fv lc_sft
@[simp] theorem sft_bv : sft (bv a : 𝔐.N) = bv (a + 1) := by rw [sft, so_lf (nd_ne _ _ _) (by simp), sftG, if_pos (by simp), p1_nd]
@[simp] theorem sft_Sc : sft (Sc t) = Sc (sft t) := so_Sc _ _ _ _ _
@[simp] theorem sft_Ad : sft (Ad s t) = Ad (sft s) (sft t) := so_Ad _ _ _ _ _ _
@[simp] theorem sft_Mu : sft (Mu s t) = Mu (sft s) (sft t) := so_Mu _ _ _ _ _ _
theorem tm_sft (h : Tm K t) : Tm (K + 1) (sft t) :=
  Gts.tm_ind (R := fun t K => Tm (K + 1) (sft t)) (by gdd [fn_sft.app1, sig_tm.ap2]) (by simp) (by simp) (fun _ _ l => by simpa using l) (fun _ _ _ a => by simpa using a) (fun _ _ _ _ _ a b => by simp [a, b]) t K h
theorem sft_0 (h : Tm 0 t) : sft t = t :=
  Gts.tm_ind (R := fun t K => K = 0 → sft t = t) (by gdd [fn_sft.app1]) (by simp) (by simp) (fun i _ l e => absurd (e ▸ l) (RCA0.not_lt_zero i)) (fun _ _ _ a e => by simp [a e])
    (fun _ _ _ _ _ a b => by rw [← forall_and]; intro e; simp [a e, b e]) t 0 h rfl
theorem oc_sft (h : Tm K t) : Oc a (sft t) ↔ Oc a t :=
  Gts.tm_ind (R := fun t _ => Oc a (sft t) ↔ Oc a t) (by gdd [fn_sft.app1, sig_oc.ap2]) (by simp) (by simp) (fun _ _ _ => by simp) (fun _ _ _ a => by simpa using a) (fun _ _ _ _ _ a b => by simp [a, b]) t K h
theorem ins_sft (hc : Tm 0 c) (h : Tm K t) : ins false c (k + 1) (sft t) = sft (ins false c k t) := by
  refine Gts.tm_ind (R := fun t _ => ins false c (k + 1) (sft t) = sft (ins false c k t)) (by gdd [fn_sft.app1, (fn_ins _).app3]) (by simp) (by simp) (fun i _ _ => ?_) (fun _ _ _ a => by simp [a]) (fun _ _ _ _ _ a b => by simp [a, b]) t K h
  rw [sft_bv, ins_bv, ins_bv]; by_cases e : i = k
  · rw [if_pos e, if_pos (by rw [e]), sft_0 hc]
  · rw [if_neg e, if_neg (fun h => e (add_right_cancel h)), sft_bv]

/-! ### Formulas without set terms -/

open Classical in
/-- t ∈ X without set terms; U is the translation of the formula of X. -/
noncomputable def mbT (t X U : 𝔐.N) : 𝔐.N := if hd X = L 12 then Al (Im (Eq' (bv 0) (sft t)) U) else El t X
open Classical in
/-- One step: the translation of x and of ¬x, from those of the parts. -/
noncomputable def udT (G : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 6 then cons (Eq' (p1 x) (p2 x)) (Im (Eq' (p1 x) (p2 x)) Fa)
  else if hd x = L 7 then cons (Im (Eq' (p1 x) (p2 x)) Fa) (Eq' (p1 x) (p2 x))
  else if hd x = L 8 then cons (Im (Im (hd (G (p1 x))) (tl (G (p2 x)))) Fa) (Im (hd (G (p1 x))) (tl (G (p2 x))))
  else if hd x = L 9 then cons (Im (tl (G (p1 x))) (hd (G (p2 x)))) (Im (Im (tl (G (p1 x))) (hd (G (p2 x)))) Fa)
  else if hd x = L 10 then cons (Al (hd (G (p1 x)))) (Im (Al (hd (G (p1 x)))) Fa)
  else if hd x = L 11 then cons (Im (Al (tl (G (p1 x)))) Fa) (Al (tl (G (p1 x))))
  else if hd x = L 17 then cons (As (hd (G (p1 x)))) (Im (As (hd (G (p1 x)))) Fa)
  else if hd x = L 18 then cons (Im (As (tl (G (p1 x)))) Fa) (As (tl (G (p1 x))))
  else if hd x = L 15 then cons (mbT (p1 x) (p2 x) (hd (G (p1 (p2 x))))) (Im (mbT (p1 x) (p2 x) (hd (G (p1 (p2 x))))) Fa)
  else if hd x = L 16 then cons (Im (mbT (p1 x) (p2 x) (hd (G (p1 (p2 x))))) Fa) (mbT (p1 x) (p2 x) (hd (G (p1 (p2 x)))))
  else 0
theorem p12_lt (x0 : x ≠ 0) : p1 (p2 x) < x := by
  by_cases c : p2 x = 0
  · rw [c]; exact ((hd_le _).trans (tl_le _)).trans_lt (pos_iff_ne_zero.mpr x0)
  · exact (p1_lt c).trans (p2_lt x0)
theorem ud_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = udT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => udT (fun y => ent s y) x) (by unfold udT mbT; gdd [fn_sft.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold udT; beta_reduce; rw [val _ (p1_lt x0), val _ (p2_lt x0), val _ (p12_lt x0)]
noncomputable def ud (x : 𝔐.N) : 𝔐.N := ud_ex.choose x
theorem fn_ud : Fn fun v : Fin 1 → 𝔐.N => ud (v 0) := ud_ex.choose_spec.1
theorem ud_def (h : x ≠ 0) : ud x = udT ud x := ud_ex.choose_spec.2 x h
/-- **A without set terms**, and **¬A without set terms**. -/
noncomputable def un (x : 𝔐.N) : 𝔐.N := hd (ud x)
noncomputable def dn' (x : 𝔐.N) : 𝔐.N := tl (ud x)
theorem fn_un : Fn fun v : Fin 1 → 𝔐.N => un (v 0) := (fn_ud.app1 (.var 0)).hd
theorem fn_dn' : Fn fun v : Fin 1 → 𝔐.N => dn' (v 0) := (fn_ud.app1 (.var 0)).tl
/-- t ∈ X without set terms. -/
noncomputable def mb (t X : 𝔐.N) : 𝔐.N := mbT t X (un (p1 X))
theorem mb_Cm : mb t (Cm A) = Al (Im (Eq' (bv 0) (sft t)) (un A)) := by simp [mb, mbT]
@[simp] theorem mb_fX : mb t (fX a) = El t (fX a) := by simp [mb, mbT]
@[simp] theorem mb_bX : mb t (bX a) = El t (bX a) := by simp [mb, mbT]
@[simp] theorem un_Eq : un (Eq' s t) = Eq' s t := by rw [un, ud_def (nd_ne _ _ _), udT]; simp
@[simp] theorem dn_Eq : dn' (Eq' s t) = Im (Eq' s t) Fa := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp
@[simp] theorem un_Ne : un (Ne' s t) = Im (Eq' s t) Fa := by rw [un, ud_def (nd_ne _ _ _), udT]; simp
@[simp] theorem dn_Ne : dn' (Ne' s t) = Eq' s t := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp
@[simp] theorem un_An : un (An A B) = Im (Im (un A) (dn' B)) Fa := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [un, dn']
@[simp] theorem dn_An : dn' (An A B) = Im (un A) (dn' B) := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [un, dn']
@[simp] theorem un_Or : un (Or' A B) = Im (dn' A) (un B) := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [un, dn']
@[simp] theorem dn_Or : dn' (Or' A B) = Im (Im (dn' A) (un B)) Fa := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [un, dn']
@[simp] theorem un_Al : un (Al F) = Al (un F) := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [un]
@[simp] theorem dn_Al : dn' (Al F) = Im (Al (un F)) Fa := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [un]
@[simp] theorem un_Ex : un (Ex' F) = Im (Al (dn' F)) Fa := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [dn']
@[simp] theorem dn_Ex : dn' (Ex' F) = Al (dn' F) := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [dn']
@[simp] theorem un_As : un (As F) = As (un F) := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [un]
@[simp] theorem dn_As : dn' (As F) = Im (As (un F)) Fa := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [un]
@[simp] theorem un_Es : un (Es F) = Im (As (dn' F)) Fa := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [dn']
@[simp] theorem dn_Es : dn' (Es F) = As (dn' F) := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [dn']
@[simp] theorem un_El : un (El t X) = mb t X := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [mb, un]
@[simp] theorem dn_El : dn' (El t X) = Im (mb t X) Fa := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [mb, un]
@[simp] theorem un_Nl : un (Nl t X) = Im (mb t X) Fa := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [mb, un]
@[simp] theorem dn_Nl : dn' (Nl t X) = mb t X := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [mb, un]

/-- **They are usual formulas.** -/
theorem hf_un (h : Fm K J A) : Hf K J (un A) ∧ Hf K J (dn' A) := by
  refine w_ind (e := false) (R := fun A K J => Hf K J (un A) ∧ Hf K J (dn' A)) (by gdd [sig_hf.ap3, fn_un.app1, fn_dn'.app1]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro K J s t a b; have a := tt_tm.mp a; have b := tt_tm.mp b; simp [a, b]
  · intro K J t X a b ih
    have a := tt_tm.mp a
    have m : Hf K J (mb t X) := by
      rcases sw_cases b with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, -, w⟩
      · simp [a]
      · simp [a, l]
      · have := lt_succ_self K
        rw [mb_Cm, hf_al, hf_im, hf_eq, tm_bv]; exact ⟨⟨zero_le.trans_lt this, tm_sft a⟩, (ih A rfl).1⟩
    simp [m]
  · intro K J A B _ _ a b; simp [a, b]
  · intro K J F _ a; simp [a]
  · intro K J F _ a; simp [a]
/-- **No quantifier over sets, if there is none in A.** -/
theorem sh_un (h : Fm K J A) (s : sh A = 0) : sh (un A) = 0 ∧ sh (dn' A) = 0 := by
  have n {x y : 𝔐.N} (a : sh x = 0) (b : sh y = 0) : sh (Im x y) = 0 := sh_im.mpr ⟨a, b⟩
  have z : sh (Fa : 𝔐.N) = 0 := sh_Ne _ _
  refine w_ind (e := false) (R := fun A K J => sh A = 0 → sh (un A) = 0 ∧ sh (dn' A) = 0) (by gdd [fn_sh.app1, fn_un.app1, fn_dn'.app1]) ?_ ?_ ?_ ?_ ?_ A K J h s
  · intro K J s t a b
    have e : sh (Eq' s t) = 0 := sh_Eq s t
    have e' : sh (Im (Eq' s t) Fa) = 0 := n e z
    rw [un_Eq, dn_Eq, un_Ne, dn_Ne]; exact ⟨fun _ => ⟨e, e'⟩, fun _ => ⟨e', e⟩⟩
  · intro K J t X a b ih
    have m : sh (mb t X) = 0 := by
      rcases sw_cases b with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, sA, w⟩
      · rw [mb_fX]; exact sh_El _ _
      · rw [mb_bX]; exact sh_El _ _
      · rw [mb_Cm]; exact sh_hal.mpr (n (sh_Eq _ _) (ih A rfl sA).1)
    rw [un_El, dn_El, un_Nl, dn_Nl]; exact ⟨fun _ => ⟨m, n m z⟩, fun _ => ⟨n m z, m⟩⟩
  · intro K J A B _ _ a b
    have sp : sh A = 0 ∧ sh B = 0 → (sh (un A) = 0 ∧ sh (dn' A) = 0) ∧ sh (un B) = 0 ∧ sh (dn' B) = 0 := fun h => ⟨a h.1, b h.2⟩
    rw [un_An, dn_An, un_Or, dn_Or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := sp (by rw [sh_An, up_eq] at h; simpa using h); exact ⟨n (n this.1.1 this.2.2) z, n this.1.1 this.2.2⟩
    · have := sp (sh_im.mp h); exact ⟨n this.1.2 this.2.1, n (n this.1.2 this.2.1) z⟩
  · intro K J F _ a
    rw [un_Al, dn_Al, un_Ex, dn_Ex]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := a (sh_hal.mp h); exact ⟨sh_hal.mpr this.1, n (sh_hal.mpr this.1) z⟩
    · have := a (by rwa [sh_Ex, up_eq] at h); exact ⟨n (sh_hal.mpr this.2) z, sh_hal.mpr this.2⟩
  · intro K J F _ _; exact ⟨fun h => absurd h sh_has, fun h => absurd (by rwa [sh_Es] at h) (succ_ne_zero (sh F))⟩
theorem un_ng (h : Fm K J A) : un (ng A) = dn' A ∧ dn' (ng A) = un A := by
  refine w_ind (e := false) (R := fun A K J => un (ng A) = dn' A ∧ dn' (ng A) = un A) (by gdd [fn_ng.app1, fn_un.app1, fn_dn'.app1]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _ a b; simp [a, b]
  · intro _ _ _ _ a; simp [a]
  · intro _ _ _ _ a; simp [a]
/-- No new free variables. -/
theorem oc_un (h : Fm K J A) (o : ¬ Oc a A) : ¬ Oc a (un A) ∧ ¬ Oc a (dn' A) := by
  refine w_ind (e := false) (R := fun A K J => ¬ Oc a A → ¬ Oc a (un A) ∧ ¬ Oc a (dn' A)) (by gdd [sig_oc.ap2, fn_un.app1, fn_dn'.app1]) ?_ ?_ ?_ ?_ ?_ A K J h o
  · intro _ _ _ _ _ _; simp
  · intro K J t X ht b ih
    have ht := tt_tm.mp ht
    have m : ¬ Oc a t → ¬ Oc a X → ¬ Oc a (mb t X) := by
      intro o1 o2
      rcases sw_cases b with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, sA, w⟩
      · rw [mb_fX, oc_El]; tauto
      · rw [mb_bX, oc_El]; tauto
      · have := (ih A rfl (by rwa [oc_Cm] at o2)).1
        rw [mb_Cm]; simp only [oc_Al, oc_Or, oc_Eq, oc_bv, oc_sft ht]; tauto
    simp only [un_El, dn_El, un_Nl, dn_Nl, oc_El, oc_Nl, oc_Or, oc_Ne, oc_cst]; tauto
  · intro _ _ _ _ _ _ a b; simp only [oc_An, un_An, dn_An, un_Or, dn_Or, oc_Or, oc_Ne, oc_cst]; tauto
  · intro _ _ _ _ a; simp only [oc_Al, un_Al, dn_Al, oc_Ex, un_Ex, dn_Ex, oc_Or, oc_Ne, oc_cst]; tauto
  · intro _ _ _ _ a; simp only [oc_As, un_As, dn_As, oc_Es, un_Es, dn_Es, oc_Or, oc_Ne, oc_cst]; tauto
/-- **They commute with a term for a number variable, and with a set variable for a set variable.** -/
theorem un_ins (hc : Tm 0 c) (h : Fm K J A) (k : 𝔐.N) : un (ins false c k A) = ins false c k (un A) ∧ dn' (ins false c k A) = ins false c k (dn' A) := by
  refine w_indP (R := fun A k _ _ => un (ins false c k A) = ins false c k (un A) ∧ dn' (ins false c k A) = ins false c k (dn' A)) (by gdd [(fn_ins _).app3, fn_un.app1, fn_dn'.app1]) ?_ ?_ ?_ ?_ ?_ h k
  · intro _ _ _ _ _ _ _; simp
  · intro k K J t X ht b ih
    have m : mb (ins false c k t) (ins false c k X) = ins false c k (mb t X) := by
      rcases sw_cases b with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, sA, w⟩
      · simp
      · simp
      · have := (ih A rfl false).1; rw [ic_n3] at this
        rw [ins_Cm, ic_n3, mb_Cm, mb_Cm, this, ins_Al, ic_n1, ins_Or, ins_Eq, ins_bv, if_neg (succ_ne_zero k).symm, ins_sft hc ht]
    simp [m]
  · intro _ _ _ _ _ _ _ a b; simp [a, b]
  · intro k _ _ _ _ a; have := a false; simp only [ic_n1] at this; simp [this]
  · intro k _ _ _ _ a; have := a false; simp only [ic_n4] at this; simp only [_root_.add_zero] at this; simp [this]
theorem un_insX (h : Fm K J A) (k : 𝔐.N) : un (ins true (fX a) k A) = ins true (fX a) k (un A) ∧ dn' (ins true (fX a) k A) = ins true (fX a) k (dn' A) := by
  refine w_indP (R := fun A k _ _ => un (ins true (fX a) k A) = ins true (fX a) k (un A) ∧ dn' (ins true (fX a) k A) = ins true (fX a) k (dn' A)) (by gdd [(fn_ins _).app3, fn_un.app1, fn_dn'.app1]) ?_ ?_ ?_ ?_ ?_ h k
  · intro _ _ _ _ _ _ _; simp
  · intro k K J t X ht b ih
    have m : mb (ins true (fX a) k t) (ins true (fX a) k X) = ins true (fX a) k (mb t X) := by
      rcases sw_cases b with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, sA, w⟩
      · simp
      · rw [mb_bX, ins_El, ins_bX]; split_ifs <;> simp
      · have := (ih A rfl true).1; rw [ic_s3, _root_.add_zero] at this
        rw [ins_Cm, ic_s3, _root_.add_zero, mb_Cm, mb_Cm, this, ins_Al, ic_s1, _root_.add_zero, ins_Or, ins_Eq, ins_bv', ins_tm ht, ins_tm (tm_sft ht)]
    simp [m]
  · intro _ _ _ _ _ _ _ a b; simp [a, b]
  · intro k _ _ _ _ a; have := a true; simp only [ic_s1, _root_.add_zero] at this; simp [this]
  · intro k _ _ _ _ a; have := a true; simp only [ic_s4] at this; simp [this]
/-- **One of the two is the negation of the other.** -/
theorem un_dn (h : Fm K J A) : dn' A = Im (un A) Fa ∨ un A = Im (dn' A) Fa := by
  rcases w_iff.mp h with ⟨e | e, -⟩ | ⟨e | e, -⟩ | ⟨e | e, -⟩ | ⟨e | e, -⟩ | ⟨e | e, -⟩ <;> rw [e] <;> simp
theorem clash (f : Fm K J A) (h : HG Γ (un A)) (k : HG Γ (dn' A)) : HG Γ Fa := by
  rcases un_dn f with e | e
  · rw [e] at k; exact k.mp h
  · rw [e] at h; exact h.mp k

/-! ### Lists of formulas -/

theorem ds_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = open Classical in if x = 0 then Fa else Im (Im (un (hd x)) Fa) (F (tl x)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then Fa else Im (Im (un (hd x)) Fa) (ent s (tl x))) (by gdd [fn_un.app1])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  · simp only [if_neg x0]; rw [val _ (tl_lt x0)]
/-- **¬A₁ → (¬A₂ → … → ⊥)** for the list A₁, A₂, …. -/
noncomputable def ds (l : 𝔐.N) : 𝔐.N := ds_ex.choose l
theorem fn_ds : Fn fun v : Fin 1 → 𝔐.N => ds (v 0) := ds_ex.choose_spec.1
theorem ds_z : ds (0 : 𝔐.N) = Fa := by rw [ds, ds_ex.choose_spec.2, if_pos rfl]
theorem ds_c (h : l ≠ 0) : ds l = Im (Im (un (hd l)) Fa) (ds (tl l)) := by rw [ds, ds_ex.choose_spec.2, if_neg h]; rfl
/-- The entries of l are formulas. -/
def Fl (l : 𝔐.N) : Prop := ∀ X, Mem X l → Fm 0 0 X
theorem mem_hd (h : l ≠ 0) : Mem (hd l) l := mem_iff.mpr ⟨h, .inl rfl⟩
theorem mem_tl (h : l ≠ 0) (m : Mem X (tl l)) : Mem X l := mem_iff.mpr ⟨h, .inr m⟩
theorem hf_ds (h : Fl l) : Hf 0 0 (ds l) := by
  refine list_ind (R := fun l => (∀ X, X < l → Mem X l → Fm 0 0 X) → Hf 0 0 (ds l)) (by gdd [sig_mem.ap2, (sig_w _).ap3, sig_hf.ap3, fn_ds.app1]) (fun _ => by rw [ds_z]; exact hf_fa) (fun l l0 ih h => ?_) l fun X _ => h X
  have h' X (m : Mem X l) := h X (mem_lt m) m
  rw [ds_c l0, hf_im, hf_ne]
  exact ⟨(hf_un (h' _ (mem_hd l0))).1, ih fun X _ m => h' X (mem_tl l0 m)⟩
theorem oc_ds (h : Fl l) (o : ∀ X, Mem X l → ¬ Oc a X) : ¬ Oc a (ds l) := by
  refine list_ind (R := fun l => (∀ X, X < l → Mem X l → Fm 0 0 X ∧ ¬ Oc a X) → ¬ Oc a (ds l)) (by gdd [sig_mem.ap2, (sig_w _).ap3, sig_oc.ap2, fn_ds.app1]) (fun _ => by rw [ds_z]; simp) (fun l l0 ih h => ?_) l fun X _ m => ⟨h X m, o X m⟩
  have h' X (m : Mem X l) := h X (mem_lt m) m
  have a := oc_un (h' _ (mem_hd l0)).1 (h' _ (mem_hd l0)).2
  have b := ih fun X _ m => h' X (mem_tl l0 m)
  rw [ds_c l0]; simp only [oc_Or, oc_Ne, oc_cst]; tauto
/-- Induction for "the usual system derives F x", F a function of the model. -/
theorem hv_ind {P : 𝔐.N → Prop} {H : 𝔐.N → 𝔐.N} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (hH : Fn fun v : Fin 1 → 𝔐.N => H (v 0)) (s : ∀ x, (∀ y, y < x → P y → Hv (H y)) → P x → Hv (H x)) (x : 𝔐.N) (h : P x) : Hv (H x) := by
  obtain ⟨e, r⟩ := Gtz.Hil.ex_ind (R := fun x _ e => P x → HDer e ∧ fml e = H x) (by gdd [hP.ap1, sig_hder.ap1, fn_fml.app1, hH.app1]) x (fun y ih k lk => by
    by_cases p : P y
    · obtain ⟨e, r⟩ := s y (fun z l pz => by obtain ⟨e, r⟩ := ih z l k ((add_le_add_right l.le k).trans lk); exact ⟨e, r pz⟩) p
      exact ⟨e, fun _ => r⟩
    · exact ⟨0, fun q => absurd q p⟩) x 0 (by rw [zero_add])
  exact ⟨e, r h⟩
/-- Each entry implies `ds l`. -/
theorem ds_in (h : Fl l) (m : Mem A l) : Hv (Im (un A) (ds l)) := by
  have f := (hf_un (h _ m)).1
  refine hv_ind (P := fun l => (∀ X, X < l → Mem X l → Fm 0 0 X) ∧ Mem A l) (H := fun l => Im (un A) (ds l)) (by gdd [sig_mem.ap2, (sig_w _).ap3]) (by gdd [fn_ds.app1]) (fun l ih h => ?_) l ⟨fun X _ => h X, m⟩
  obtain ⟨h, m⟩ := h
  have h : Fl l := fun X m => h X (mem_lt m) m
  obtain ⟨l0, m⟩ := mem_iff.mp m
  have ht : Fl (tl l) := fun X m => h X (mem_tl l0 m)
  have fh := (hf_un (h _ (mem_hd l0))).1
  rw [ds_c l0]
  have o : OK [Im (un (hd l)) Fa, un A] := (ok_nil.cons f).cons (hf_ne.mpr fh)
  change HG [Im (un (hd l)) Fa, un A] (ds (tl l))
  rcases m with e | m
  · have b : HG [Im (un (hd l)) Fa, un A] (Im (un (hd l)) Fa) := HG.at o List.mem_cons_self
    have b' : HG [Im (un (hd l)) Fa, un A] (un (hd l)) := by rw [← e]; exact HG.at (by rw [e]; rwa [e] at o) (by simp)
    exact HG.exf (b.mp b') (hf_ds ht)
  · exact ((ih _ (tl_lt l0) ⟨fun X _ => ht X, m⟩).up o).mp (HG.at o (by simp))
/-- **What follows from each entry follows from `ds l`.** -/
theorem ds_im (g : Fl l) (c : Hf 0 0 C) (e : ∀ X, Mem X l → Hv (Im (un X) C)) : Hv (Im (ds l) C) := by
  refine hv_ind (P := fun k => ∀ X, X < k → Mem X k → Mem X l) (H := fun k => Im (ds k) C) (by gdd [sig_mem.ap2]) (by gdd [fn_ds.app1]) (fun k ih s => ?_) l fun X _ m => m
  have s : ∀ X, Mem X k → Mem X l := fun X m => s X (mem_lt m) m
  have fk : Fl k := fun X m => g X (s X m)
  by_cases k0 : k = 0
  · subst k0; rw [ds_z]
    exact HG.exf (Γ := [Fa]) (HG.at (ok_nil.cons hf_fa) (by simp)) c
  have ft : Fl (tl k) := fun X m => fk X (mem_tl k0 m)
  have i := ih _ (tl_lt k0) fun X _ m => s X (mem_tl k0 m)
  have q := e _ (s _ (mem_hd k0))
  have fh := (hf_un (fk _ (mem_hd k0))).1
  have fd := hf_ds fk
  rw [ds_c k0] at fd ⊢
  -- if ¬C, then ¬A₁, so the rest, so C
  change HG [Im (Im (un (hd k)) Fa) (ds (tl k))] C
  refine HG.byc ?_
  have o : OK [Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] := (ok_nil.cons fd).cons (hf_ne.mpr c)
  have n : HG [Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (Im (un (hd k)) Fa) := by
    have o' := o.cons fh
    have a : HG [un (hd k), Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (Im C Fa) := HG.at o' (by simp)
    have b : HG [un (hd k), Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (un (hd k)) := HG.at o' (by simp)
    exact a.mp ((q.up o').mp b)
  have a : HG [Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (Im C Fa) := HG.at o (by simp)
  have b : HG [Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (Im (Im (un (hd k)) Fa) (ds (tl k))) := HG.at o (by simp)
  exact a.mp ((i.up o).mp (b.mp n))
theorem ds_el (h : Hv (ds l)) (g : Fl l) (c : Hf 0 0 C) (e : ∀ X, Mem X l → Hv (Im (un X) C)) : Hv C := (ds_im g c e).mp h

/-! ### The rules of PAT -/

/-- D is implied by each entry of l. -/
def Im1 (l D : 𝔐.N) : Prop := Hf 0 0 D ∧ ∀ X, Mem X l → Hv (Im (un X) D)
theorem Im1.hit (h : Im1 l D) (m : Mem X l) (k : HG Γ (un X)) : HG Γ D := ((h.2 X m).up k.fo.1).mp k
/-- X, in the assumptions, gives D. -/
theorem Im1.th (h : Im1 l D) (o : OK Γ) (m : Mem X l) (k : un X ∈ Γ) : HG Γ D := h.hit m (HG.at o k)
/-- With s ≠ t in the list, s = t may be assumed. -/
theorem Im1.ne (h : Im1 l D) (m : Mem (Ne' s t) l) (k : HG (Eq' s t :: Γ) D) : HG Γ D := by
  have o := k.fo.1
  have n : Hf 0 0 (Im D Fa) := hf_ne.mpr h.1
  refine HG.byc (Γ := Γ) (A := D) ?_
  have o1 : OK (Im D Fa :: Γ) := o.tl.cons n
  have a : HG (Im D Fa :: Γ) (Im D Fa) := HG.at o1 (by simp)
  suffices q : HG (Im D Fa :: Γ) (Im (Eq' s t) Fa) from HG.mp (B := Fa) a (h.hit m (by rw [un_Ne]; exact q))
  have k' : HG (Im D Fa :: Γ) (Im (Eq' s t) D) := HG.wk (Γ := Γ) k n
  have k2 : HG (Eq' s t :: Im D Fa :: Γ) (Im (Eq' s t) D) := HG.wk (Γ := Im D Fa :: Γ) k' o.hd
  have b : HG (Eq' s t :: Im D Fa :: Γ) D := HG.mp k2 (HG.at (o1.cons o.hd) (by simp))
  have a' : HG (Eq' s t :: Im D Fa :: Γ) (Im D Fa) := HG.wk (Γ := Im D Fa :: Γ) a o.hd
  have q : HG (Eq' s t :: Im D Fa :: Γ) Fa := HG.mp a' b
  exact q
/-- **Each axiom of PAT.** -/
theorem ax_hv {j s t u v : 𝔐.N} (i : Ix j) (hs : Tm 0 s) (ht : Tm 0 t) (hu : Tm 0 u) (hv : Tm 0 v) (h : Im1 (axl j s t u v) D) : Hv D := by
  have E {a b : 𝔐.N} (p : Tm 0 a) (q : Tm 0 b) : OK [Eq' a b] := ok_nil.cons (hf_eq.mpr ⟨p, q⟩)
  have E2 {a b c d : 𝔐.N} (p : Tm 0 a) (q : Tm 0 b) (p' : Tm 0 c) (q' : Tm 0 d) : OK [Eq' c d, Eq' a b] := (E p q).cons (hf_eq.mpr ⟨p', q'⟩)
  have hit {Γ : List 𝔐.N} {a b : 𝔐.N} (m : Mem (Eq' a b) (axl j s t u v)) (k : HG Γ (Eq' a b)) : HG Γ D := h.hit m (by rwa [un_Eq])
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (hit (a := s) (b := t) (by simp [axl]) (HG.at (E hs ht) (by simp)))
  · exact hit (Γ := []) (a := s) (b := s) (by simp [axl]) (hv_r hs)
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (h.ne (Γ := [_]) (s := s) (t := u) (by simp [axl]) (hit (a := t) (b := u) (by simp [axl]) ?_))
    have o := E2 hs ht hs hu
    exact HG.eu (r := s) (HG.at o (by simp)) (HG.at o (by simp))
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (hit (a := Sc s) (b := Sc t) (by simp [axl]) (HG.sc (HG.at (E hs ht) (by simp))))
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (h.ne (Γ := [_]) (s := u) (t := v) (by simp [axl]) (hit (a := Ad s u) (b := Ad t v) (by simp [axl]) ?_))
    have o := E2 hs ht hu hv
    exact add_cg (HG.at o (by simp)) (HG.at o (by simp))
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (h.ne (Γ := [_]) (s := u) (t := v) (by simp [axl]) (hit (a := Mu s u) (b := Mu t v) (by simp [axl]) ?_))
    have o := E2 hs ht hu hv
    exact mul_cg (HG.at o (by simp)) (HG.at o (by simp))
  · refine h.ne (Γ := []) (s := Sc s) (t := cst 0) (by simp [axl]) (HG.exf ?_ h.1)
    exact ⟨_, hder_k15.1.mpr ⟨hs, tm_zero, tm_zero⟩, hder_k15.2⟩
  · refine h.ne (Γ := []) (s := Sc s) (t := Sc t) (by simp [axl]) (hit (a := s) (b := t) (by simp [axl]) (HG.pr (HG.at (E (tm_Sc.mpr hs) (tm_Sc.mpr ht)) (by simp))))
  · exact hit (Γ := []) (a := Ad t (cst 0)) (b := t) (by simp [axl]) (e_z ht)
  · exact hit (Γ := []) (a := Ad t (Sc u)) (b := Sc (Ad t u)) (by simp [axl]) (e_S ht hu)
  · exact hit (Γ := []) (a := Mu t (cst 0)) (b := cst 0) (by simp [axl]) (e_mz ht)
  · exact hit (Γ := []) (a := Mu t (Sc u)) (b := Ad (Mu t u) t) (by simp [axl]) (e_mS ht hu)

end LogicUnity.CrossRepo.WeakBase.Gts.Hil
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Hil.ax_hv
