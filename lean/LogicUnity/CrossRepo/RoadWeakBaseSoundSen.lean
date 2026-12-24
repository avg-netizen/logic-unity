import LogicUnity.CrossRepo.RoadWeakBaseSoundVal
import LogicUnity.CrossRepo.RoadWeakBaseUnprovPat
import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqSen

/-!
# WEAK BASE: the finite form of the tree theorem gives the truth of the existential formulas derivable in PAT; derivations in RCA₀

θ is a bounded formula without set variables. `Bp φ`: "the code of φ has a derivation in PAT" (`RoadWeakBaseUnprovPat`).

* **`ftc_sound`**: RCA₀ derives `ftcSent ⟹ (Bp (∃x θ) ⟹ ∃x θ)`, for each sentence ∃x θ. `ftc_sound_iff`: with ⟺ (the other direction is `sig_comp` and needs no hypothesis). `ftm_sound`, `fnd_sound`: from `ftmSent` and from `fndSent`, the finite statement on notations.
* `ftc_sound_all`: the same for ∀y ∃x θ.
* **`Rfn θ`**: ∀y ("∃x θ(x, numeral of y) has a derivation in PAT" ⟹ ∃x θ(x, y)), one sentence for each θ. `tru_Rfn`; **`ftc_rfn`, `fnd_rfn`**: RCA₀ derives it from `ftcSent`, from `fndSent`.
* `sound_pa`: the same derivations in `PAx`, Peano arithmetic in the language of the library, since no sentence here has a set variable.

One sentence for all θ together is not stated here.
-/

namespace LogicUnity.CrossRepo.WeakBase.Sound
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar ar_sub L)
open LogicUnity.CrossRepo.WeakBase.Gtz.Std LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase.Ftm LogicUnity.CrossRepo.WeakBase.Feq

set_option autoImplicit false

noncomputable section

/-- For a sentence, in a model. -/
theorem cS_true {𝔐 : Model.{0}} [RCA0 𝔐] (f : Fin3 (𝔐 := 𝔐) Tcf) {θ : Fml Syn.Tm 1 0} (b : Bdd θ) (d : Dv {(cS θ.ex : 𝔐.N)}) : Syn.Tru 𝔐 θ.ex :=
  dv_true f b (fun i => i.elim0) nil ((iff_of_eq (congrArg (fun c : Fin 0 → 𝔐.N => Dv {gc c θ.ex}) (nil_eq _))).mpr d)
/-- **RCA₀ derives: by the finite form of the tree theorem, ∃x θ is true if it has a derivation in PAT.** -/
theorem ftc_sound {θ : Fml Syn.Tm 1 0} (b : Bdd θ) : Prv RCA (ftcSent ⟹ (Bp θ.ex ⟹ θ.ex)) := Pit.prv_impl fun 𝔐 _ f =>
  sat_imp.mpr fun d => cS_true ((tru_ftcSent 𝔐).mp f) b ((tru_Bp 𝔐 _).mp d)
theorem ftc_sound_iff {θ : Fml Syn.Tm 1 0} (b : Bdd θ) : Prv RCA (ftcSent ⟹ (Bp θ.ex ⟺ θ.ex)) := Pit.prv_impl fun 𝔐 _ f =>
  sat_iff.mpr ⟨fun d => cS_true ((tru_ftcSent 𝔐).mp f) b ((tru_Bp 𝔐 _).mp d), fun h => (tru_Bp 𝔐 _).mpr (sig_comp_sent gen b h)⟩
theorem ftm_ftc (𝔐 : Model.{0}) [RCA0 𝔐] (f : Syn.Tru 𝔐 ftmSent) : Syn.Tru 𝔐 ftcSent := (tru_ftcSent 𝔐).mpr (((tru_ftmSent 𝔐).mp f).mono fun _ => tcf_tgf)
theorem fnd_ftc (𝔐 : Model.{0}) [RCA0 𝔐] (f : Syn.Tru 𝔐 fndSent) : Syn.Tru 𝔐 ftcSent :=
  ftm_ftc 𝔐 ((tru_ftmSent 𝔐).mpr (ftm_of_fnd ((aFnd.df.tru_iff 𝔐).mp f)))
/-- From the finite form for the terms over c, g, f. -/
theorem ftm_sound {θ : Fml Syn.Tm 1 0} (b : Bdd θ) : Prv RCA (ftmSent ⟹ (Bp θ.ex ⟹ θ.ex)) := Pit.prv_impl fun 𝔐 _ f =>
  sat_imp.mpr fun d => cS_true ((tru_ftcSent 𝔐).mp (ftm_ftc 𝔐 f)) b ((tru_Bp 𝔐 _).mp d)
/-- **From the finite statement on notations.** -/
theorem fnd_sound {θ : Fml Syn.Tm 1 0} (b : Bdd θ) : Prv RCA (fndSent ⟹ (Bp θ.ex ⟹ θ.ex)) := Pit.prv_impl fun 𝔐 _ f =>
  sat_imp.mpr fun d => cS_true ((tru_ftcSent 𝔐).mp (fnd_ftc 𝔐 f)) b ((tru_Bp 𝔐 _).mp d)
/-- **The same for ∀y ∃x θ.** -/
theorem fnd_sound_all {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (fndSent ⟹ (Bp θ.ex.all ⟹ θ.ex.all)) := Pit.prv_impl fun 𝔐 _ f =>
  sat_imp.mpr fun d => fun y => by
    refine dv_true ((tru_ftcSent 𝔐).mp (fnd_ftc 𝔐 f)) b (fun i => i.elim0) (cns y nil) ?_
    exact dv_clN_inst θ.ex ((tru_Bp 𝔐 _).mp d) _ fun i => cd_nm _

/-! ### With a parameter -/

/-- The value of a natural number, in the class `PfF`. -/
def dL (m : ℕ) {n : ℕ} : PfF (n := n) (k := 0) fun _ _ _ _ => L m :=
  .ofT ((nT m).sub fun i => i.elim0) fun _ _ _ _ => (Tm.val_sub _ _ _).trans (ev_nT _ m)
/-- "The formula ∃x θ with the numeral of y has a derivation in PAT", ∃z ζ with ζ bounded. -/
def prP (θ : Fml Syn.Tm 2 0) : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => Dv {(Gtz.ins (nm (v 0)) 0 (L (Unprov.oN θ.ex)) : 𝔐.N)} :=
  (Sg.ex (n := 1) (k := 0) (R := fun _ _ v c _ => c = Gtz.ins (nm (v 0)) 0 (L (Unprov.oN θ.ex)) ∧ Dv {c})
    ((Pit.gins dnm .zero (dL (Unprov.oN θ.ex))).d.pos.and (prSg.ren (fun _ => 0) id))).cast fun _ _ _ _ => exists_eq_left
/-- **∀y ("∃x θ(x, numeral of y) has a derivation in PAT" ⟹ ∃x θ(x, y)).** -/
def Rfn (θ : Fml Syn.Tm 2 0) : Sentence := ((prP θ).θ.ex ⟹ θ.ex).all
/-- **What it says in a model of RCA₀.** -/
theorem tru_Rfn (𝔐 : Model.{0}) [RCA0 𝔐] (θ : Fml Syn.Tm 2 0) : Syn.Tru 𝔐 (Rfn θ) ↔ ∀ y : 𝔐.N, Dv {gc (fun _ : Fin 1 => nm y) θ.ex} → ∃ x, Sat θ (cns x (cns y nil)) nil := by
  refine forall_congr' fun y => sat_imp.trans (imp_congr ?_ sat_ex)
  refine (sat_ex.trans ((prP θ).sat 𝔐 (cns y nil) nil).symm).trans (iff_of_eq ?_)
  rw [L_oN]
  refine congrArg (fun c => Dv {c}) ((ins_go (fun i => i.elim0) θ.ex (nm y)).1.trans (congrArg (gc · θ.ex) (funext fun i => ?_)))
  rw [Fin.fin_one_eq_zero i]; rfl
theorem ar_Rfn {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Ar (Rfn θ) = true := ar_and.mpr ⟨show Ar (prP θ).θ = true from Pit.ar_bdd (prP θ).b rfl, show Ar θ = true from Pit.ar_bdd b rfl⟩
/-- **RCA₀ derives `Rfn θ` from the finite form of the tree theorem.** -/
theorem ftc_rfn {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (ftcSent ⟹ Rfn θ) := Pit.prv_impl fun 𝔐 _ f => (tru_Rfn 𝔐 θ).mpr fun y d => by
  refine sat_ex.mp (dv_true ((tru_ftcSent 𝔐).mp f) b (fun i => i.elim0) (cns y nil) ?_)
  rwa [show (fun i => nm ((cns y nil : Fin 1 → 𝔐.N) i)) = fun _ => nm y from funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl]
/-- **From the finite statement on notations.** -/
theorem fnd_rfn {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (fndSent ⟹ Rfn θ) := Pit.prv_impl fun 𝔐 _ f =>
  sat_imp.mp ((ftc_rfn b).sound 𝔐 (rca_iff.mpr inferInstance)) (fnd_ftc 𝔐 f)
/-- **The derivations in Peano arithmetic.** -/
theorem sound_pa {θ : Fml Syn.Tm 1 0} (b : Bdd θ) {χ : Fml Syn.Tm 2 0} (c : Bdd χ) : Prv PAx (fndSent ⟹ (Bp θ.ex ⟹ θ.ex)) ∧ Prv PAx (fndSent ⟹ Rfn χ) :=
  ⟨cons_rca (fnd_sound b) (ar_and.mpr ⟨ar_fnd, ar_and.mpr ⟨ar_Bp _, show Ar θ = true from Pit.ar_bdd b rfl⟩⟩), cons_rca (fnd_rfn c) (ar_and.mpr ⟨ar_fnd, ar_Rfn c⟩)⟩
end
end LogicUnity.CrossRepo.WeakBase.Sound
#print axioms LogicUnity.CrossRepo.WeakBase.Sound.ftc_sound_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Sound.fnd_sound_all
#print axioms LogicUnity.CrossRepo.WeakBase.Sound.sound_pa
