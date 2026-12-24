import LogicUnity.CrossRepo.RoadWeakBaseUnprovNum
import LogicUnity.CrossRepo.RoadWeakBaseUnprovFix
import LogicUnity.CrossRepo.RoadWeakBaseUnprovCond
import LogicUnity.CrossRepo.RoadWeakBaseUnprovGen

/-!
# WEAK BASE: the provability predicate for PAT, and its conditions

* `prSg`: "c has a derivation in PAT" (`Dv {c}`) in the form ∃z θ, θ bounded. **`Bp φ`**: the sentence "the code of φ has a derivation in PAT". `tru_Bp`: in every model of RCA₀ it says `Dv {cS φ}`.
* `Bp_D1`, `Bp_D2`, `Bp_con`, `Bp_fix`: the conditions, except the third; `Bp_con`: from `patArSent`, "PAT has no derivation of the empty sequent", RCA₀ derives ¬ Bp ⊥. The third condition is `d3_of` of `RoadWeakBaseSigComp`.
* **`condPA`**: all the conditions `Cond PAx Bp patArSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Der need nee der_nee Mem mem_lt nd cst Sc Ad Ne' Eq' tm_zero patArSent tru_patArSent Ar ar_pat L)
open LogicUnity.CrossRepo.WeakBase.Gtz.Std

set_option autoImplicit false

noncomputable section

/-- "PAT derives c." -/
def prSg : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => Dv {(v 0 : 𝔐.N)} :=
  (Sg.ex (n := 1) (k := 0) (R := fun 𝔐 _ v d _ => Der d ∧ ∀ X, X < nee d → Mem X (nee d) → X = v 0)
    (Pf.and (.ap3 (P := fun _ _ _ _ x => Der x) Pit.aDer .zero .zero (.var 0))
      (Pf.ball (B := fun 𝔐 _ w _ => nee (w 0)) (R := fun 𝔐 _ w X _ => Mem X (nee (w 0)) → X = w 1) (Pit.afnee (.var 0))
        (Pf.imp (Pit.afMem (.var 0) (Pit.afnee (.var 1))) (.eqF (.var 0) (.var 2))))).pos).cast fun 𝔐 _ v _ =>
    exists_congr fun d => and_congr_right fun hd => by
      rw [← der_nee hd]
      exact ⟨fun h X m => h X (mem_lt m) m, fun h X _ m => h X m⟩
/-- **"The code of φ has a derivation in PAT."** -/
def Bp (φ : Sentence) : Sentence := pB (P := fun _ _ x => Dv {x}) prSg cN φ
theorem tru_Bp (𝔐 : Model.{0}) [RCA0 𝔐] (φ : Sentence) : Syn.Tru 𝔐 (Bp φ) ↔ Dv {(cS φ : 𝔐.N)} := by
  rw [← L_cN]; exact tru_pB (P := fun _ _ x => Dv {x}) prSg cN 𝔐 φ
theorem ar_Bp (φ : Sentence) : Ar (Bp φ) = true := ar_pB (P := fun _ _ x => Dv {x}) prSg cN φ
theorem Bp_shape (φ : Sentence) : ∃ θ : Fml Tm 1 0, Bdd θ ∧ Bp φ = θ.ex := pB_shape (P := fun _ _ x => Dv {x}) prSg cN φ

theorem Bp_D1 {φ : Sentence} (p : Prv PAx φ) : Prv PAx (Bp φ) := cons_rca (rca_prv.{0} fun 𝔐 _ => (tru_Bp 𝔐 φ).mpr (dv_of_prv p)) (ar_Bp φ)
theorem Bp_D2 (φ ψ : Sentence) : Prv PAx (Bp (φ ⟹ ψ) ⟹ Bp φ ⟹ Bp ψ) := by
  refine cons_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h => sat_imp.mpr fun g => ?_) (ar_and.mpr ⟨ar_Bp _, ar_and.mpr ⟨ar_Bp _, ar_Bp _⟩⟩)
  exact (tru_Bp 𝔐 ψ).mpr (dv_mp (fun i => i.elim0) ((tru_Bp 𝔐 _).mp h) ((tru_Bp 𝔐 _).mp g))
/-- A derivation of ⊥ gives a derivation of the empty sequent. -/
theorem dv_bot {𝔐 : Model.{0}} [RCA0 𝔐] (h : Dv {(cS bot : 𝔐.N)}) : ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  have e : (cS bot : 𝔐.N) = Gtz.ng (Eq' (cst 0) (cst 0)) := rfl
  have q : Dv (∅ : Set 𝔐.N) := Dv.cut (C := Eq' (cst 0) (cst 0)) (Dv.refl tm_zero (.inl rfl)) (h.mono (by rw [e]; rintro X rfl; exact .inl rfl)) (by simp)
  exact q.empty
theorem Bp_con : Prv PAx (patArSent ⟹ ∼(Bp bot)) :=
  cons_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h b => (tru_patArSent 𝔐).mp h (dv_bot ((tru_Bp 𝔐 _).mp b))) (ar_and.mpr ⟨ar_pat, ar_Bp _⟩)

/-- The numeral, in the class `PfF`. -/
def dnm : PfF (n := 1) (k := 0) fun _ _ v _ => nm (v 0) :=
  .reco (fun _ _ G x => if x = 0 then cst 0 else Ad (G (pd x)) (Sc (cst 0))) (by pfr [Pit.gL, Pit.gnd]) (fun _ _ => fn_nm)
    (fun 𝔐 _ x => by
      by_cases h : x = 0
      · subst h; simp
      · obtain ⟨y, rfl⟩ := (zero_or_succ x).resolve_left h
        rw [if_neg h, nm_succ, pd_succ])
    fun 𝔐 _ G G' x l => by
      by_cases h : x = 0
      · simp [h]
      · obtain ⟨y, rfl⟩ := (zero_or_succ x).resolve_left h
        simp only [if_neg h]; rw [l _ (by rw [pd_succ]; exact lt_succ_self y)]
/-- "Put the numeral of x into x." -/
def dD : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => Gtz.ins (nm (v 0)) 0 (v 0) := Pit.gins dnm .zero (.var 0)
theorem Bp_fix : ∃ G : Sentence, Ar G = true ∧ Prv PAx (G ⟺ ∼(Bp G)) := by
  have hc {𝔐 : Model.{0}} [RCA0 𝔐] : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  obtain ⟨G, a, h⟩ := diag (D := fun _ _ x => Gtz.ins (nm x) 0 x) dD cN oN (fun ψ _ _ _ => by
    rw [L_cN, cS, gc_at, cT_nT]
    conv_lhs => arg 3; rw [L_oN]
    exact (ins_go hc ψ _).1) prSg.θ.ex (show Ar prSg.θ = true from Pit.ar_bdd prSg.b rfl)
  exact ⟨G, a, cons_rca h (ar_and.mpr ⟨ar_and.mpr ⟨a, ar_Bp G⟩, ar_and.mpr ⟨ar_Bp G, a⟩⟩)⟩

/-- **All the conditions, for `PAx`, the predicate `Bp` and the consistency sentence `patArSent`.** -/
theorem condPA : Cond PAx Bp patArSent where
  ar φ _ := ar_Bp φ
  D1 _ _ p := Bp_D1 p
  D2 φ ψ _ _ := Bp_D2 φ ψ
  D3 φ _ := (d3_of gen Bp_shape (fun 𝔑 _ φ => tru_Bp 𝔑 φ) φ).2
  fix := Bp_fix
  con := Bp_con
end
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.condPA
