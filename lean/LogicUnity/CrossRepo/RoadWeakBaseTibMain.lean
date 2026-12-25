import LogicUnity.CrossRepo.RoadWeakBaseTibVal
import LogicUnity.CrossRepo.RoadWeakBaseTibSen
import LogicUnity.CrossRepo.RoadWeakBaseUnpTiMain
import LogicUnity.CrossRepo.RoadWeakBaseSoundSen

/-!
# WEAK BASE, the system S + TI: the finite forms are not derivable in `TIx`, and they give the truth of derivable existential formulas

`TIx` (`RoadWeakBaseUnpTiThy`) is ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed notation below φ(1,0,0,0). `Bt φ` (`RoadWeakBaseUnpTiMain`): "the code of φ has a derivation in S + TI".

* **`tix_finite`**: `TIx` does not derive `ftmSent` (terms over c, g, f, k + i symbols), nor `fndSent` (descents of canonical codes, k + i rows), nor `flmArSent` (covering, k + i rows). From `RoadWeakBaseTibSen` and Gödel's second theorem for `TIx` (`tix_not`).
* **`ftm_sound`, `fnd_sound`**: for each sentence ∃x θ, θ bounded, RCA₀ derives `ftmSent ⟹ (Bt (∃x θ) ⟹ ∃x θ)`, the same from `fndSent`; `ftm_sound_iff`: with ⟺. **`fnd_sound_all`**: for ∀y ∃x θ.
* **`Rfn θ`**: ∀y ("∃x θ(x, numeral of y) has a derivation in S + TI" ⟹ ∃x θ(x, y)). `tru_Rfn`; **`ftm_rfn`, `fnd_rfn`**: RCA₀ derives it from `ftmSent`, from `fndSent`.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
Not here: one sentence for all θ together; the converse direction (a finite form from such a truth statement); a theory stronger than `TIx`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ram.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar L cst Ad Sc)
open LogicUnity.CrossRepo.WeakBase.Ram.Unp
open LogicUnity.CrossRepo.WeakBase.Unprov (nm cd_nm nm_zero nm_succ gc go dnm ins_go ar_and sig_comp_sent)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 ftmSent tru_ftmSent)
open LogicUnity.CrossRepo.WeakBase.Feq (aFnd fndSent ftm_of_fnd)
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent)
open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf)

set_option autoImplicit false

noncomputable section

/-- **ACA₀ with induction for all formulas and transfinite induction along each fixed notation below φ(1,0,0,0) does not derive the finite forms.** -/
theorem tix_finite : ¬ Prv TIx ftmSent ∧ ¬ Prv TIx fndSent ∧ ¬ Prv TIx flmArSent := ⟨tix_not ftm_ti_prv, tix_not fnd_ti_prv, tix_not flm_ti_prv⟩

/-! ### Derivable existential formulas are true -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- The numeral of x has the value x. -/
theorem ev_nm (x : 𝔐.N) : Ram.ev 0 (nm x) = cst x := by
  refine strong1 (R := fun x => Ram.ev 0 (nm x) = cst x) (by rdd [Ram.fn_ev.app2, Unprov.fn_nm.app1]) (fun x ih => ?_) x
  rcases zero_or_succ x with rfl | ⟨x, rfl⟩
  · rw [nm_zero]; exact (Ram.ev_cst _ _)
  · rw [nm_succ, Ram.ev_Ad (ih x (lt_succ_self x)) (Ram.ev_Sc (Ram.ev_cst _ _)), zero_add]
/-- Without set variables the code with closed terms is that of PAT. -/
theorem gC_gc {n k : ℕ} {C : Fin k → 𝔐.N} {c : Fin n → 𝔐.N} (hk : Fin k → False) (h : ∀ i, Gtz.Std.Cd (c i)) (φ : Fml Syn.Tm n k) (a : Ar φ = true) : gC C c φ = gc c φ :=
  (cG_emb φ (fun i j _ => (h i).tm j) fun i => (hk i).elim).trans (Gts.Unp.gC_ar (C := C) h φ a)
theorem ar_ex {n : ℕ} {θ : Fml Syn.Tm (n+1) 0} (b : Bdd θ) : Ar θ.ex = true := show Ar θ = true from Pit.ar_bdd b rfl
/-- For a sentence, in a model. -/
theorem sC_true (f : Fin3 (𝔐 := 𝔐) Tgf) {θ : Fml Syn.Tm 1 0} (b : Bdd θ) (d : DT (sC θ.ex : 𝔐.N)) : Syn.Tru 𝔐 θ.ex := by
  obtain ⟨K, d⟩ := d
  exact dv_true (v := nil) (C := nil) f (val_VK K) b (fun i => i.elim0) (fun i => i.elim0) d
theorem ftm_fnd (h : Syn.Tru 𝔐 fndSent) : Fin3 (𝔐 := 𝔐) Tgf := ftm_of_fnd ((aFnd.df.tru_iff 𝔐).mp h)
end
/-- **RCA₀ derives: by the finite form of Kruskal's theorem for terms over c, g, f, ∃x θ is true if it has a derivation in S + TI.** -/
theorem ftm_sound {θ : Fml Syn.Tm 1 0} (b : Bdd θ) : Prv RCA (ftmSent ⟹ (Bt θ.ex ⟹ θ.ex)) := Pit.prv_impl fun 𝔐 _ f =>
  sat_imp.mpr fun d => sC_true ((tru_ftmSent 𝔐).mp f) b ((tru_Bt 𝔐 (ar_ex b)).mp d)
theorem ftm_sound_iff {θ : Fml Syn.Tm 1 0} (b : Bdd θ) : Prv RCA (ftmSent ⟹ (Bt θ.ex ⟺ θ.ex)) := Pit.prv_impl fun 𝔐 _ f =>
  Syn.sat_iff.mpr ⟨fun d => sC_true ((tru_ftmSent 𝔐).mp f) b ((tru_Bt 𝔐 (ar_ex b)).mp d), fun h => (tru_Bt 𝔐 (ar_ex b)).mpr (by
    rw [sC_ar (ar_ex b)]; exact ⟨0, dv_emb (Gts.dv_emb (sig_comp_sent Unprov.gen b h))⟩)⟩
/-- **From the finite statement on canonical codes.** -/
theorem fnd_sound {θ : Fml Syn.Tm 1 0} (b : Bdd θ) : Prv RCA (fndSent ⟹ (Bt θ.ex ⟹ θ.ex)) := Pit.prv_impl fun 𝔐 _ f =>
  sat_imp.mpr fun d => sC_true (ftm_fnd f) b ((tru_Bt 𝔐 (ar_ex b)).mp d)
/-- **The same for ∀y ∃x θ.** -/
theorem fnd_sound_all {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (fndSent ⟹ (Bt θ.ex.all ⟹ θ.ex.all)) := Pit.prv_impl fun 𝔐 _ f =>
  sat_imp.mpr fun d => fun y => by
    obtain ⟨K, d⟩ := (tru_Bt 𝔐 (φ := θ.ex.all) (ar_ex b)).mp d
    refine dv_true (v := cns y nil) (C := nil) (c := Fin.cons (cst y) nil) (ftm_fnd f) (val_VK K) b (fun i => i.elim0) (fun i => ?_) ?_
    · rw [Fin.fin_one_eq_zero i]; exact (Ram.ev_cst _ _)
    · have := DV.inst (Γ := ∅) (C := nil) (c := nil) (fun i => i.elim0) (fun i => i.elim0) θ.ex (cd_tm (Ram.tm_cst (a := y))) (d.mono (by intro X h; exact .inl h))
      exact this.mono (by intro X h; exact h.elim id fun h => h.elim)

/-! ### With a parameter -/

/-- "The formula ∃x θ with the numeral of y has a derivation in S + TI", ∃z ζ with ζ bounded. -/
def prP (θ : Fml Syn.Tm 2 0) : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => DT (Gtz.ins (nm (v 0)) 0 (L (Unprov.oN θ.ex)) : 𝔐.N) :=
  (Sg.ex (n := 1) (k := 0) (R := fun _ _ v c _ => c = Gtz.ins (nm (v 0)) 0 (L (Unprov.oN θ.ex)) ∧ DT c)
    ((Pit.gins dnm .zero (Sound.dL (Unprov.oN θ.ex))).d.pos.and (prT.ren (fun _ => 0) id))).cast fun _ _ _ _ => exists_eq_left
/-- **∀y ("∃x θ(x, numeral of y) has a derivation in S + TI" ⟹ ∃x θ(x, y)).** -/
def Rfn (θ : Fml Syn.Tm 2 0) : Sentence := ((prP θ).θ.ex ⟹ θ.ex).all
/-- **What it says in a model of RCA₀.** -/
theorem tru_Rfn (𝔐 : Model.{0}) [RCA0 𝔐] {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Syn.Tru 𝔐 (Rfn θ) ↔ ∀ y : 𝔐.N, DT (gC nil (fun _ : Fin 1 => nm y) θ.ex) → ∃ x, Syn.Sat θ (cns x (cns y nil)) nil := by
  refine forall_congr' fun y => sat_imp.trans (imp_congr ?_ sat_ex)
  refine (sat_ex.trans ((prP θ).sat 𝔐 (cns y nil) nil).symm).trans (iff_of_eq ?_)
  rw [Unprov.L_oN, gC_gc (fun i => i.elim0) (fun _ => cd_nm y) _ (ar_ex b)]
  refine congrArg DT ((ins_go (fun i => i.elim0) θ.ex (nm y)).1.trans (congrArg (gc · θ.ex) (funext fun i => ?_)))
  rw [Fin.fin_one_eq_zero i]; rfl
theorem ar_Rfn {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Ar (Rfn θ) = true := ar_and.mpr ⟨show Ar (prP θ).θ = true from Pit.ar_bdd (prP θ).b rfl, ar_ex b⟩
/-- In a model. -/
theorem rfn_of {𝔐 : Model.{0}} [RCA0 𝔐] (f : Fin3 (𝔐 := 𝔐) Tgf) {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Syn.Tru 𝔐 (Rfn θ) := (tru_Rfn 𝔐 b).mpr fun y ⟨K, d⟩ =>
  sat_ex.mp (dv_true (v := cns y nil) (C := nil) f (val_VK K) b (fun i => i.elim0) (fun i => by rw [Fin.fin_one_eq_zero i]; exact ev_nm y) d)
/-- **RCA₀ derives `Rfn θ` from the finite form of Kruskal's theorem for terms over c, g, f.** -/
theorem ftm_rfn {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (ftmSent ⟹ Rfn θ) := Pit.prv_impl fun 𝔐 _ f => rfn_of ((tru_ftmSent 𝔐).mp f) b
/-- **From the finite statement on canonical codes.** -/
theorem fnd_rfn {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (fndSent ⟹ Rfn θ) := Pit.prv_impl fun _ _ f => rfn_of (ftm_fnd f) b
end
end LogicUnity.CrossRepo.WeakBase.Ram.Tib
