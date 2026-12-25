import LogicUnity.CrossRepo.RoadWeakBaseFinSepUp
import LogicUnity.CrossRepo.RoadWeakBaseSepFGMain
import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqSen
import LogicUnity.CrossRepo.RoadWeakBaseExactTree
import LogicUnity.CrossRepo.RoadWeakBaseUnprovPax
import LogicUnity.CrossRepo.RoadWeakBaseKpiMain

/-!
# WEAK BASE: the finite forms of the two cases of Kruskal's theorem are different over ACA₀

* **`fouSent`**: for every k there is n such that among any n terms over c, g, h, f (constant, one, two, three places), the i-th with at most k + i symbols, an earlier one is embedded in a later one. `ftmSent` (`RoadWeakBaseFiniteTerms`) is the same without h. No set variable, free or bound (`ar_fou`); true on ℕ (`fouSent_nat`); ACA₀ derives it from `foSent` (`fo_fou_aca`).
* `fou_ftm_prv`: RCA₀ derives `fouSent ⟹ ftmSent`.
* **`fou_tc_prv`**: RCA₀ derives `fouSent ⟹ tcPi1`, "S with transfinite induction along all canonical codes, for all formulas, derives no contradiction".
* `nd_fnd_aca`, `nd_ftm_aca`: ACA₀ derives `ndSent ⟹ fndSent` and `ndSent ⟹ ftmSent`. **`tco_ftm`**: so `TCo` (ACA₀, induction and transfinite induction along the canonical codes for all formulas) derives `ftmSent` and `fndSent`. **`tco_fou`**: it does not derive `fouSent`.
* **`finite_sep`**: ACA₀ with induction for all formulas does not derive `ftmSent ⟹ fouSent`, nor `fndSent ⟹ fouSent`. `finite_sep_aca`: a fortiori ACA₀ does not. **`infinite_sep`**: nor does it derive `fouSent` from one of `gfSent`, `ndSent`, `codSent`, the statements on infinite sequences for the case without h.

* **`finite_sep_pa`**: Peano arithmetic (`Unprov.PAx`) derives `fouSent ⟹ ftmSent`, but not `ftmSent ⟹ fouSent`, `fndSent ⟹ fouSent`.
* `pi1_fou`: Π¹₁-CA₀ derives `fouSent`.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinSep
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 sy fn_sy aFin dCxA ftmSent tru_ftmSent aFtm sy_gg sy_ff sy_cc)
open LogicUnity.CrossRepo.WeakBase.Fsp.Tib (sy_hh)
open LogicUnity.CrossRepo.WeakBase.Uni (Fou NoK sig_noK)
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh ff)
open LogicUnity.CrossRepo.WeakBase.Feq (fndSent tru_fndSent)
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx sox_nat)
open LogicUnity.CrossRepo.WeakBase.Gts.SepFG (TCo tco_nd tco_not tco_mp sox_tco tco_gf)
open LogicUnity.CrossRepo.WeakBase.Gts.SepF.Pit (tcPi1 tru_tcPi1)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### The sentence -/

noncomputable section
def dFouA : Af (n := 1) (k := 0) fun 𝔐 _ v _ => Fou (v 0 : 𝔐.N) := dCxA (A := fun _ _ => NoK) (fun _ _ => sig_noK) (by unfold NoK; afr)
def aFou : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Fin3 (𝔐 := 𝔐) Fou := aFin (C := fun _ _ => Fou) dFouA
/-- **The finite form of Kruskal's theorem for the terms over c, g, h, f**, with at most k + i symbols for the term number i. -/
def fouSent : Sentence := aFou.φ
theorem ar_fou : Gtz.Ar fouSent = true := aFou.ar
theorem tru_fouSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 fouSent ↔ Fin3 (𝔐 := 𝔐) Fou := aFou.df.tru_iff 𝔐
end
/-- **RCA₀ derives the case without h from the case with h.** -/
theorem fou_ftm_prv : Prv RCA (fouSent ⟹ ftmSent) := Uni.prv_imp aFou.df aFtm.df fun _ _ w => w.mono fun _ => Uni.gf_fo
/-- **RCA₀ derives: the finite form with h implies that S with transfinite induction along all canonical codes derives no contradiction.** -/
theorem fou_tc_prv : Prv RCA (fouSent ⟹ tcPi1) := Fnf.Pit.prv_impl fun 𝔐 _ h => (tru_tcPi1 𝔐).mpr (Fsp.Tib.sep_con ((tru_fouSent 𝔐).mp h))

/-! ### From the infinite to the finite forms, in ACA₀ -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
theorem sig_fo : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fou (v 0) := Ktc.sig_cx sig_noK Ktc.sig_all
open Classical in
/-- A bound for the codes of terms with at most m symbols. -/
theorem cap_ex : ∃ B : 𝔐.N → 𝔐.N, ∀ m U : 𝔐.N, Fou U → sy U ≤ m → U ≤ B m := by
  obtain ⟨B, hB, e⟩ := rec_one (𝔐 := 𝔐) (H := fun k s => if k = 0 then 0 else node (1 + 1 + 1) (ent s (pd k) + cc) (ent s (pd k) + cc) (ent s (pd k) + cc)) (by unfold cc; tdd)
  have B1 (m : 𝔐.N) : B (m + 1) = node (1 + 1 + 1) (B m + cc) (B m + cc) (B m + cc) := by
    obtain ⟨s, h, val⟩ := e (m + 1)
    rw [h, if_neg (succ_ne_zero _), pd_succ, val _ (lt_succ_self m)]
  have nm {j x y z j' x' y' z' : 𝔐.N} (a : j ≤ j') (b : x ≤ x') (c : y ≤ y') (d : z ≤ z') : node j x y z ≤ node j' x' y' z' :=
    cons_mono (add_le_add_left a 1) (cons_mono b (cons_mono c d))
  have st (m : 𝔐.N) : B m + cc ≤ B (m + 1) := by
    rw [B1]
    have := t1_lt (node_ne (𝔐 := 𝔐) (j := 1 + 1 + 1) (x := B m + cc) (y := B m + cc) (z := B m + cc))
    rw [t1_node] at this; exact this.le
  have mo {m m' : 𝔐.N} (l : m ≤ m') : B m ≤ B m' := by
    obtain ⟨i, rfl⟩ := exists_add_of_le l
    refine strong1 (R := fun i => B m ≤ B (m + i)) (by gdd [hB.app1]) (fun i ih => ?_) i
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · rw [_root_.add_zero]
    · rw [← add_assoc]; exact (ih i (lt_succ_self i)).trans (le_self_add.trans (st _))
  have key (U : 𝔐.N) : Fou U → U ≤ B (sy U) := by
    refine strong1 (R := fun U => Fou U → U ≤ B (sy U)) (by gdd [hB.app1, fn_sy.app1, sig_fo.ap1]) (fun U ih h => ?_) U
    have g {x m : 𝔐.N} (l : x < U) (h : Fou x) (k : sy x ≤ m) : x ≤ B m + cc := ((ih x l h).trans (mo k)).trans le_self_add
    have c3 {m : 𝔐.N} : (cc : 𝔐.N) ≤ B m + cc := le_add_self
    have lt1 {j x y z : 𝔐.N} (e : U = node j x y z) : x < U ∧ y < U ∧ z < U := by
      have e0 : U ≠ 0 := by rw [e]; exact node_ne _ _ _ _
      have a := t1_lt e0; have b := t2_lt e0; have c := t3_lt e0
      rw [show t1 U = x by rw [e, t1_node]] at a; rw [show t2 U = y by rw [e, t2_node]] at b; rw [show t3 U = z by rw [e, t3_node]] at c
      exact ⟨a, b, c⟩
    rcases Uni.fo_iff.mp h with e | ⟨x, e, hx⟩ | ⟨x, y, e, hx, hy⟩ | ⟨x, y, z, e, hx, hy, hz⟩
    · rw [e, sy_cc, ← zero_add (1 : 𝔐.N)]; exact le_add_self.trans (st 0)
    · obtain ⟨-, -, a⟩ := lt1 (j := 1 + 1 + 1) (x := cc) (y := cc) (z := x) e
      rw [show sy U = sy x + 1 by rw [e, sy_gg, add_comm], B1]
      conv_lhs => rw [e]
      exact nm le_rfl c3 c3 (g a hx le_rfl)
    · obtain ⟨a, b, -⟩ := lt1 (j := 0) (x := x) (y := y) (z := cc) e
      rw [show sy U = (1 + sy x + sy y) + 1 by rw [e, sy_hh], B1]
      conv_lhs => rw [e]
      exact nm zero_le (g a hx (le_add_self.trans le_self_add)) (g b hy le_add_self) c3
    · obtain ⟨a, b, c⟩ := lt1 (j := 1 + 1) (x := x) (y := y) (z := z) e
      rw [show sy U = (sy x + sy y + sy z) + 1 by rw [e, sy_ff]; ring, B1]
      conv_lhs => rw [e]
      exact nm le_self_add (g a hx (le_self_add.trans le_self_add)) (g b hy (le_add_self.trans le_self_add)) (g c hz le_add_self)
  exact ⟨B, fun m U h l => (key U h).trans (mo l)⟩
/-- With arithmetical comprehension, Kruskal's theorem for these terms gives its finite form. -/
theorem fou_of_fo (A : SigmaCA 𝔐) (w : GoodPairs {t : 𝔐.N | Fou t} Emb) : Fin3 (𝔐 := 𝔐) Fou := fun k => by
  by_contra bad
  push Not at bad
  obtain ⟨B, hB⟩ := cap_ex (𝔐 := 𝔐)
  obtain ⟨F, f, h1, h2⟩ := Kpi.konig A (P := fun i U => Fou U ∧ sy U ≤ k + i) (C := fun U V => Emb U V) (by rdd [sig_fo.ap1, fn_sy.app1]) (by rdd [sig_emb.ap2])
    (fun i => ⟨B (k + i), fun U a => hB _ U a.1 a.2⟩) fun n => by obtain ⟨s, a, b⟩ := bad n; exact ⟨s, a, b⟩
  obtain ⟨i, j, l, e⟩ := w F f fun n => (h1 n).1
  exact h2 i j l e
/-- With arithmetical comprehension: no sequence of canonical codes descends, so the finite descents are bounded. -/
theorem fnd_of_nd (A : SigmaCA 𝔐) (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) : Feq.Fnd 𝔐 := Exact.fnd_iff.mpr fun k => by
  obtain ⟨c, h⟩ := Exact.ub_ex k
  exact Exact.tree A h fun F f hf => by
    by_contra q
    push Not at q
    exact w ⟨F, f, fun n => (hf n).1, q⟩
end
/-- **ACA₀ derives `ndSent ⟹ fndSent`.** -/
theorem nd_fnd_aca : Prv ACA (Uni.ndSent ⟹ fndSent) := prv_iff.{0}.mpr fun 𝔐 m => by
  obtain ⟨R, A⟩ := aca_iff.mp m
  exact sat_imp.mpr fun h => (tru_fndSent 𝔐).mpr (fnd_of_nd A ((Uni.tru_ndSent 𝔐).mp h))
/-- **ACA₀ derives `ndSent ⟹ ftmSent`.** -/
theorem nd_ftm_aca : Prv ACA (Uni.ndSent ⟹ ftmSent) := prv_iff.{0}.mpr fun 𝔐 m => by
  obtain ⟨R, A⟩ := aca_iff.mp m
  exact sat_imp.mpr fun h => (sat_iff.mp (Feq.ftm_fnd_iff_prv.sound 𝔐 (rca_iff.mpr R))).mpr (sat_imp.mp (nd_fnd_aca.sound 𝔐 m) h)
/-- **ACA₀ derives `foSent ⟹ fouSent`.** -/
theorem fo_fou_aca : Prv ACA (Uni.foSent ⟹ fouSent) := prv_iff.{0}.mpr fun 𝔐 m => by
  obtain ⟨R, A⟩ := aca_iff.mp m
  exact sat_imp.mpr fun h => (tru_fouSent 𝔐).mpr (fou_of_fo A ((Uni.tru_foSent 𝔐).mp h))
/-- **`fouSent` is true on ℕ.** -/
theorem fouSent_nat : Tru standard fouSent :=
  sat_imp.mp (fo_fou_aca.sound standard fun χ h => sox_nat χ (.inl h)) ((sat_iff.mp (Uni.fo_mo_iff_prv.sound standard fun χ h => sox_nat χ (.inl (.inl h)))).mpr Uni.moSent_nat)

/-! ### The separation -/

/-- **`TCo` derives `ftmSent` and `fndSent`.** -/
theorem tco_ftm : Prv TCo ftmSent ∧ Prv TCo fndSent := by
  have g {φ : Sentence} (h : Prv ACA (Uni.ndSent ⟹ φ)) : Prv TCo φ := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp (h.sound 𝔐 fun χ r => M χ (.inl (.inl r))) (tco_nd.sound 𝔐 M)
  exact ⟨g nd_ftm_aca, g nd_fnd_aca⟩
/-- **`TCo` does not derive `fouSent`.** -/
theorem tco_fou : ¬ Prv TCo fouSent := tco_not fou_tc_prv
/-- What `TCo` derives does not give `fouSent` over ACA₀ with induction for all formulas. -/
theorem sep_of {φ : Sentence} (a : Prv TCo φ) : ¬ Prv SOx (φ ⟹ fouSent) := fun p =>
  tco_fou (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tco p).sound 𝔐 M) (a.sound 𝔐 M))
/-- **ACA₀ with induction for all formulas derives the finite form with h neither from the finite form without h nor from the finite statement on descents of canonical codes.** -/
theorem finite_sep : ¬ Prv SOx (ftmSent ⟹ fouSent) ∧ ¬ Prv SOx (fndSent ⟹ fouSent) := ⟨sep_of tco_ftm.1, sep_of tco_ftm.2⟩
/-- **The same for ACA₀.** -/
theorem finite_sep_aca : ¬ Prv ACA (ftmSent ⟹ fouSent) ∧ ¬ Prv ACA (fndSent ⟹ fouSent) :=
  ⟨fun p => finite_sep.1 (Unprov.Prv.mono (fun _ h => .inl h) p), fun p => finite_sep.2 (Unprov.Prv.mono (fun _ h => .inl h) p)⟩
/-- **Nor from Kruskal's theorem for the terms over c, g, f on infinite sequences**, nor from the well-foundedness of the canonical codes. -/
theorem infinite_sep : ¬ Prv SOx (Uni.gfSent ⟹ fouSent) ∧ ¬ Prv SOx (Uni.ndSent ⟹ fouSent) ∧ ¬ Prv SOx (Uni.codSent ⟹ fouSent) := ⟨sep_of tco_gf.1, sep_of tco_nd, sep_of tco_gf.2⟩
/-- A model of ACA₀ with induction for all formulas is one of Peano arithmetic. -/
theorem mod_pax {𝔐 : Model.{0}} (M : Mod 𝔐 SOx) : Mod 𝔐 Unprov.PAx := by
  rintro χ (h | ⟨m, φ, -, rfl⟩)
  · exact M χ (.inl (.inl (.inl (.inl h))))
  · exact M _ (.inr ⟨m, 0, φ, rfl⟩)
theorem sox_of_pax {φ : Sentence} (h : Prv Unprov.PAx φ) : Prv SOx φ := prv_iff.{0}.mpr fun 𝔐 M => h.sound 𝔐 (mod_pax M)
/-- **Peano arithmetic derives the finite form without h from the one with h, and not conversely.** -/
theorem finite_sep_pa : Prv Unprov.PAx (fouSent ⟹ ftmSent) ∧ ¬ Prv Unprov.PAx (ftmSent ⟹ fouSent) ∧ ¬ Prv Unprov.PAx (fndSent ⟹ fouSent) :=
  ⟨Unprov.cons_rca fou_ftm_prv (Unprov.ar_and.mpr ⟨ar_fou, Ftm.ar_ftm.1⟩), fun p => finite_sep.1 (sox_of_pax p), fun p => finite_sep.2 (sox_of_pax p)⟩
/-- **Π¹₁-CA₀ derives `fouSent`.** -/
theorem pi1_fou : Prv Kpi.PI1 fouSent := prv_iff.{0}.mpr fun 𝔐 m =>
  sat_imp.mp (fo_fou_aca.sound 𝔐 (Kpi.pi1_aca m)) ((Kpi.pi1_mp Uni.covc_fo_prv (Kpi.pi1_mp Uni.kt_covc_prv Kpi.pi1_kt)).sound 𝔐 m)
end LogicUnity.CrossRepo.WeakBase.FinSep
