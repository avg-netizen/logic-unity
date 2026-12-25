import LogicUnity.CrossRepo.RoadWeakBaseFinGamUp
import LogicUnity.CrossRepo.RoadWeakBaseFinGamSize
import LogicUnity.CrossRepo.RoadWeakBaseFinTapMain
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndSep

/-!
# WEAK BASE: the finite form for descents in M_Γ, and what it gives for the finite form of covering of recognized tapes

* **`smgSent`**: for each k there is n such that no sequence of n members of M_Γ descends in which the member number i has at most k + i symbols. A sentence without a set variable (`ar_smg`). `smg_sml_prv`: RCA₀ derives `smgSent ⟹ smlSent`.
* **`smg_of_flm`**, **`flm_smg_prv`**: RCA₀ derives `flmArSent ⟹ smgSent`: M_Γ goes into the terms in `Nt` (`Ntg.Qg`), the tapes of these terms have at most 2^(k'^(i+1)) rows (`rows_Qg`), and `pad_slow`.
* **`smg_tc_prv`**: RCA₀ derives `smgSent ⟹ Gts.SepK.Pit.tcPi1`, "S with transfinite induction along the system M_ℓ, for all formulas, derives no contradiction".
* `cap_qs`: only boundedly many members of M_Γ have at most m symbols. **`ml_sml_aca`**, `mg_smg_aca`: ACA₀ derives `mlSent ⟹ smlSent` and `mgSent ⟹ smgSent`. `smgSent_nat`: `smgSent` is true on ℕ.
* `tml_sml`: `TMl` (ACA₀, induction and transfinite induction along M_ℓ for all formulas) derives `smlSent`. `tml_smg`, `tml_flm`: it derives neither `smgSent` nor `flmArSent`.
* **`sml_flm`**: ACA₀ with induction for all formulas does not derive `smlSent ⟹ flmArSent`: the converse of `flm_sml_prv` fails. `sml_flm_pa`: nor does Peano arithmetic. `sml_flm_inf`: nor from the infinite forms `mlSent`, `covcSent` (covering of the canonical codes). `sml_ffm`: the same with the faster bound.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls ell)
open LogicUnity.CrossRepo.WeakBase.Ntg (Mg Mgs Gx GStep gx_iff sig_gx gam mg_iff mgs_iff ml_mg sig_mg sig_mgs Qg fn_Qg Qg_refl nt_Qg')
open LogicUnity.CrossRepo.WeakBase.Ftp.Tib (qs lz fn_qs fn_lz qs_ne lz_ne sy_s0 lz_zero Sml)
open LogicUnity.CrossRepo.WeakBase.Ftg.Tib (Smg)
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx)
open LogicUnity.CrossRepo.WeakBase.Gts.SepKG (TMl tml_not tml_mp tml_ml sox_tml)
open LogicUnity.CrossRepo.WeakBase.Gts.SepK.Pit (tcPi1 tru_tcPi1)
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### The sentence -/

noncomputable section
open Classical in
def aGx : Af (n := 2) (k := 0) fun 𝔐 _ v _ => Gx (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R k x => GStep R k x) (by unfold GStep gam; afr [AfF.mv, AfF.tm, AfF.op, AfF.ato, AfO.app2 Feq.Num.dST, AfO.app2 Feq.Num.dcE]) (fun _ _ _ x => x) (fun _ _ _ x => x + 1) (fun _ _ => .var 1) (fun _ _ => .add (.var 1) (.const _)) (fun _ _ => sig_gx) (fun _ _ _ _ => gx_iff) fun 𝔐 _ R R' k x h => by
    have g {q y : 𝔐.N} (hq : q ≤ 1) (l : y < x) : R q y ↔ R' q y := h q y l (hq.trans le_add_self) (l.le.trans le_self_add)
    have z : (0 : 𝔐.N) ≤ 1 := _root_.zero_le
    by_cases e : x = 0
    · simp [GStep, e]
    · rw [GStep, GStep, g z (t1_lt e), g z (t2_lt e), g le_rfl (t3_lt e), g z (ato_lt e), g le_rfl (tl_lt e)]
def aMg : Af (n := 1) (k := 0) fun 𝔐 _ v _ => Mg (v 0 : 𝔐.N) :=
  (Af.ap2 (P := fun 𝔐 _ k x => Gx k x) aGx .zero (.var 0)).cast fun 𝔐 _ v _ => by simp [Gx, one_ne.symm]
def aSmg : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Smg 𝔐 :=
  .all (R := fun 𝔐 _ _ k _ => ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Mg (ent s i) ∧ qs (ent s i) ≤ k + i) → ∃ i, i + 1 < n ∧ cE (ent s (i + 1)) (ent s i) ≠ .lt)
    (.ex (R := fun 𝔐 _ v n _ => ∀ s : 𝔐.N, (∀ i, i < n → Mg (ent s i) ∧ qs (ent s i) ≤ v 0 + i) → ∃ i, i + 1 < n ∧ cE (ent s (i + 1)) (ent s i) ≠ .lt)
      (.all (R := fun 𝔐 _ v s _ => (∀ i, i < v 0 → Mg (ent s i) ∧ qs (ent s i) ≤ v 1 + i) → ∃ i, i + 1 < v 0 ∧ cE (ent s (i + 1)) (ent s i) ≠ .lt)
        (.imp (.all (R := fun 𝔐 _ v i _ => i < v 1 → Mg (ent (v 0) i) ∧ qs (ent (v 0) i) ≤ v 2 + i)
            (.imp (.ltF (.var 0) (.var 2)) (.and (.ap1 (P := fun _ _ U => Mg U) aMg (.ent (.var 1) (.var 0)))
              (.leF (.app1 (F := fun _ _ U => qs U) aQs (.ent (.var 1) (.var 0))) (.add (.var 3) (.var 0))))))
          (.ex (R := fun 𝔐 _ v i _ => i + 1 < v 1 ∧ cE (ent (v 0) (i + 1)) (ent (v 0) i) ≠ .lt)
            (.and (.ltF (.add (.var 0) .one) (.var 2)) (.not (.ap2 (P := fun _ _ U V => cE U V = .lt) aMlLt (.ent (.var 1) (.add (.var 0) .one)) (.ent (.var 1) (.var 0)))))))))
/-- **The finite form for descents in M_Γ**, with at most k + i symbols for the member number i, as a sentence without a set variable. -/
def smgSent : Sentence := aSmg.φ
theorem ar_smg : Gtz.Ar smgSent = true := aSmg.ar
/-- **What `smgSent` says in a model of RCA₀.** -/
theorem tru_smgSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 smgSent ↔ Smg 𝔐 := aSmg.df.tru_iff 𝔐
end

/-- **RCA₀ derives `smgSent ⟹ smlSent`.** -/
theorem smg_sml_prv : Prv RCA (smgSent ⟹ smlSent) := Uni.prv_imp aSmg.df aSml.df fun 𝔐 _ w k => by
  obtain ⟨n, h⟩ := w k
  exact ⟨n, fun s hs => h s fun i l => ⟨ml_mg (hs i l).1, (hs i l).2⟩⟩

/-! ### From covering to M_Γ -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- In a finite descent each later member is below each earlier one. -/
theorem fin_down {n s : 𝔐.N} (bad : ∀ i, i + 1 < n → cE (ent s (i + 1)) (ent s i) = .lt) {i j : 𝔐.N} (l : i < j) (l' : j < n) : cE (ent s j) (ent s i) = .lt := by
  obtain ⟨d, rfl⟩ := exists_add_of_le ((succ_le _ _).mpr l)
  refine strong1 (R := fun m => i + 1 + m < n → cE (ent s (i + 1 + m)) (ent s i) = .lt) (by odd [OFn.sig, ofn_cE.app2]) (fun m ih lm => ?_) d l'
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · rw [_root_.add_zero] at lm ⊢; exact bad i lm
  · rw [← _root_.add_assoc] at lm ⊢
    exact cE_lt_trans (bad _ lm) (ih m (lt_succ_self m) ((lt_succ_self _).trans lm))
/-- **The finite form of covering for recognized tapes implies the finite form for descents in M_Γ**, in every model of RCA₀. -/
theorem smg_of_flm (w : Fnl.Flm 𝔐) : Smg 𝔐 := fun k => by
  obtain ⟨k', hk⟩ := rows_Qg k
  obtain ⟨n, hn⟩ := pad_slow w k'
  refine ⟨n, fun s hs => ?_⟩
  by_contra bad
  push Not at bad
  obtain ⟨i, j, l, l', e⟩ := hn (fun i => Qg (ent s i)) (by rdd [fn_Qg.app1]) fun i l => ⟨(nt_Qg' _).1, hk _ _ (hs i l).2⟩
  refine Qg_refl (hs i (l.trans l')).1 (hs j l').1 e ?_
  rw [cE_swap, fin_down bad l l']; rfl

/-! ### With arithmetical comprehension: from the infinite form to the finite form -/

/-- **The members of M_Γ with at most m symbols are bounded.** -/
theorem cap_qs : ∃ B : 𝔐.N → 𝔐.N, ∀ m u : 𝔐.N, Mg u → qs u ≤ m → u ≤ B m := by
  obtain ⟨B, hB, e⟩ := rec_one (𝔐 := 𝔐) (H := fun k s => if k = 0 then 0 else mv (ent s (pd k) + k) (ent s (pd k) + k) (ent s (pd k) + k) (ent s (pd k) + k) + tm (ent s (pd k) + k) 0 (ent s (pd k) + k)) (by unfold mv tm; tdd)
  have B1 (m : 𝔐.N) : B (m + 1) = mv (B m + (m + 1)) (B m + (m + 1)) (B m + (m + 1)) (B m + (m + 1)) + tm (B m + (m + 1)) 0 (B m + (m + 1)) := by
    obtain ⟨s, h, val⟩ := e (m + 1)
    rw [h, if_neg (succ_ne_zero _), pd_succ, val _ (lt_succ_self m)]
  have st (m : 𝔐.N) : B m ≤ B (m + 1) := by
    rw [B1]
    have := t1_lt (mv_ne (𝔐 := 𝔐) (B m + (m + 1)) (B m + (m + 1)) (B m + (m + 1)) (B m + (m + 1)))
    rw [t1_mv] at this; exact le_self_add.trans (this.le.trans le_self_add)
  have mo {m m' : 𝔐.N} (l : m ≤ m') : B m ≤ B m' := by
    obtain ⟨i, rfl⟩ := exists_add_of_le l
    refine strong1 (R := fun i => B m ≤ B (m + i)) (by gdd [hB.app1]) (fun i ih => ?_) i
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · rw [_root_.add_zero]
    · rw [← add_assoc]; exact (ih i (lt_succ_self i)).trans (st _)
  have key (u : 𝔐.N) : (Mg u → u ≤ B (qs u)) ∧ (Mgs u → u ≤ B (lz u)) := by
    refine strong1 (R := fun u => (Mg u → u ≤ B (qs u)) ∧ (Mgs u → u ≤ B (lz u))) (by gdd [hB.app1, fn_qs.app1, fn_lz.app1, sig_mg.ap1, sig_mgs.ap1]) (fun u ih => ?_) u
    by_cases u0 : u = 0
    · rw [u0]; exact ⟨fun _ => _root_.zero_le, fun _ => _root_.zero_le⟩
    constructor
    · intro h
      obtain ⟨e, -, h1, h2, h3⟩ := (mg_iff.mp h).resolve_left u0
      have g1 := (ih _ (t1_lt u0)).1 h1
      have g2 := (ih _ (t2_lt u0)).1 h2
      have g3 := (ih _ (t3_lt u0)).2 h3
      have q : qs u = (hd u + qs (t1 u) + qs (t2 u) + lz (t3 u)) + 1 := by rw [qs_ne u0]; ring
      have l0 : hd u ≤ hd u + qs (t1 u) + qs (t2 u) + lz (t3 u) := le_wit (qs (t1 u) + qs (t2 u) + lz (t3 u)) (by ring)
      have l1 : qs (t1 u) ≤ hd u + qs (t1 u) + qs (t2 u) + lz (t3 u) := le_wit (hd u + qs (t2 u) + lz (t3 u)) (by ring)
      have l2 : qs (t2 u) ≤ hd u + qs (t1 u) + qs (t2 u) + lz (t3 u) := le_wit (hd u + qs (t1 u) + lz (t3 u)) (by ring)
      have l3 : lz (t3 u) ≤ hd u + qs (t1 u) + qs (t2 u) + lz (t3 u) := le_wit (hd u + qs (t1 u) + qs (t2 u)) (by ring)
      rw [q, B1]
      generalize hd u + qs (t1 u) + qs (t2 u) + lz (t3 u) = m at *
      conv_lhs => rw [e]
      exact (cons_mono (l0.trans (le_self_add.trans le_add_self)) (cons_mono ((g1.trans (mo l1)).trans le_self_add) (cons_mono ((g2.trans (mo l2)).trans le_self_add) ((g3.trans (mo l3)).trans le_self_add)))).trans le_self_add
    · intro h
      obtain ⟨o0, e, -, h1, h2⟩ := (mgs_iff.mp h).resolve_left u0
      have g1 := (ih _ (ato_lt u0)).1 h1
      have g2 := (ih _ (tl_lt u0)).2 h2
      have q : lz u = (1 + qs (ato u) + lz (tl u)) + 1 := by rw [lz_ne u0]; ring
      have l1 : qs (ato u) ≤ 1 + qs (ato u) + lz (tl u) := le_wit (1 + lz (tl u)) (by ring)
      have l2 : lz (tl u) ≤ 1 + qs (ato u) + lz (tl u) := le_wit (1 + qs (ato u)) (by ring)
      have o : op u = ato u + 1 := by obtain ⟨a, ha⟩ := (zero_or_succ (op u)).resolve_left o0; rw [ato, ha, pd_succ]
      rw [q, B1]
      generalize 1 + qs (ato u) + lz (tl u) = m at *
      conv_lhs => rw [e, o]
      exact (cons_mono (cons_mono (add_le_add (g1.trans (mo l1)) le_add_self) le_rfl) ((g2.trans (mo l2)).trans le_self_add)).trans le_add_self
  exact ⟨B, fun m u h l => ((key u).1 h).trans (mo l)⟩
/-- A sequence of longer and longer finite descents gives an infinite one. -/
theorem fin_of_inf (A : SigmaCA 𝔐) {P : 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (sub : ∀ u, P u → Mg u)
    (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, P (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) :
    ∀ k : 𝔐.N, ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → P (ent s i) ∧ qs (ent s i) ≤ k + i) → ∃ i, i + 1 < n ∧ cE (ent s (i + 1)) (ent s i) ≠ .lt := fun k => by
  by_contra bad
  push Not at bad
  obtain ⟨B, hB⟩ := cap_qs (𝔐 := 𝔐)
  obtain ⟨F, f, h1, h2⟩ := Kpi.konig A (P := fun i u => P u ∧ qs u ≤ k + i) (C := fun u v => cE v u ≠ .lt) (by rdd [hP.ap1, fn_qs.app1]) (by odd [OFn.sig, ofn_cE.app2])
    (fun i => ⟨B (k + i), fun u a => hB _ u (sub u a.1) a.2⟩) fun n => by
      obtain ⟨s, a, b⟩ := bad n; exact ⟨s, a, fun i j l l' h => h (fin_down b l l')⟩
  exact w ⟨F, f, fun n => (h1 n).1, fun n => not_not.mp (h2 n (n + 1) (lt_succ_self n))⟩
end
/-- **ACA₀ derives `mlSent ⟹ smlSent`.** -/
theorem ml_sml_aca : Prv ACA (Uni.mlSent ⟹ smlSent) := prv_iff.{0}.mpr fun 𝔐 m => by
  obtain ⟨R, A⟩ := aca_iff.mp m
  exact sat_imp.mpr fun h => (tru_smlSent 𝔐).mpr (fin_of_inf A Cml.sig_ml (fun _ => ml_mg) ((Uni.tru_mlSent 𝔐).mp h))
/-- **ACA₀ derives `mgSent ⟹ smgSent`.** -/
theorem mg_smg_aca : Prv ACA (Uni.mgSent ⟹ smgSent) := prv_iff.{0}.mpr fun 𝔐 m => by
  obtain ⟨R, A⟩ := aca_iff.mp m
  exact sat_imp.mpr fun h => (tru_smgSent 𝔐).mpr (fin_of_inf A sig_mg (fun _ => id) ((Uni.tru_mgSent 𝔐).mp h))
/-- **`smgSent` is true on ℕ.** -/
theorem smgSent_nat : Tru standard smgSent :=
  sat_imp.mp (mg_smg_aca.sound standard fun χ h => Gts.SepKG.tml_nat χ (sox_tml (.inl h))) Std.mgSent_nat

/-! ### The strength -/

/-- **RCA₀ derives: the finite form of covering for recognized tapes implies the finite form for descents in M_Γ.** -/
theorem flm_smg_prv : Prv RCA (flmArSent ⟹ smgSent) := Uni.prv_imp Fnl.aFlm.df aSmg.df fun _ _ => smg_of_flm
/-- **RCA₀ derives: the finite form for descents in M_Γ implies that S with transfinite induction along M_ℓ derives no contradiction.** -/
theorem smg_tc_prv : Prv RCA (smgSent ⟹ tcPi1) := Fnf.Pit.prv_impl fun 𝔐 _ h => (tru_tcPi1 𝔐).mpr (Ftg.Tib.sep_con ((tru_smgSent 𝔐).mp h))
/-- **`TMl` does not derive `smgSent`.** -/
theorem tml_smg : ¬ Prv TMl smgSent := tml_not smg_tc_prv
/-- **`TMl` does not derive the finite form of covering for recognized tapes.** -/
theorem tml_flm : ¬ Prv TMl flmArSent := fun p => tml_smg (tml_mp flm_smg_prv p)
/-- **`TMl` derives `smlSent`.** -/
theorem tml_sml : Prv TMl smlSent := prv_iff.{0}.mpr fun 𝔐 M =>
  sat_imp.mp (ml_sml_aca.sound 𝔐 fun χ r => M χ (sox_tml (.inl r))) (tml_ml.sound 𝔐 M)
/-- What `TMl` derives does not give, over ACA₀ with induction for all formulas, what it does not derive. -/
theorem sep_tml {φ ψ : Sentence} (a : Prv TMl φ) (b : ¬ Prv TMl ψ) : ¬ Prv SOx (φ ⟹ ψ) := fun p =>
  b (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tml p).sound 𝔐 M) (a.sound 𝔐 M))
/-- **ACA₀ with induction for all formulas does not derive `smlSent ⟹ smgSent`.** -/
theorem sml_smg : ¬ Prv SOx (smlSent ⟹ smgSent) := sep_tml tml_sml tml_smg
/-- **ACA₀ with induction for all formulas does not derive that the finite form for descents in M_ℓ implies the finite form of covering for recognized tapes.** RCA₀ derives the converse (`flm_sml_prv`). -/
theorem sml_flm : ¬ Prv SOx (smlSent ⟹ flmArSent) := sep_tml tml_sml tml_flm
/-- The same with the faster bound 2^(k^(i+1)). -/
theorem sml_ffm : ¬ Prv SOx (smlSent ⟹ ffmArSent) := fun p => sml_flm (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr fun h =>
  sat_imp.mp (Fnl.ffmAr_flmAr_prv.sound 𝔐 fun χ r => M χ (.inl (.inl r))) (sat_imp.mp (p.sound 𝔐 M) h))
/-- **Nor from the infinite forms**: no sequence in M_ℓ descends; the covering of the canonical codes. -/
theorem sml_flm_inf : ¬ Prv SOx (Uni.mlSent ⟹ flmArSent) ∧ ¬ Prv SOx (Uni.covcSent ⟹ flmArSent) ∧ ¬ Prv SOx (Uni.covcSent ⟹ smgSent) :=
  ⟨sep_tml tml_ml tml_flm, sep_tml (tml_mp Uni.ml_covc tml_ml) tml_flm, sep_tml (tml_mp Uni.ml_covc tml_ml) tml_smg⟩
/-- **Peano arithmetic derives `flmArSent ⟹ smgSent` and `smgSent ⟹ smlSent`, and neither `smlSent ⟹ smgSent` nor `smlSent ⟹ flmArSent`.** -/
theorem sml_flm_pa : Prv Unprov.PAx (flmArSent ⟹ smgSent) ∧ Prv Unprov.PAx (smgSent ⟹ smlSent) ∧ ¬ Prv Unprov.PAx (smlSent ⟹ smgSent) ∧ ¬ Prv Unprov.PAx (smlSent ⟹ flmArSent) :=
  ⟨Unprov.cons_rca flm_smg_prv (Unprov.ar_and.mpr ⟨Fnl.ar_flm, ar_smg⟩), Unprov.cons_rca smg_sml_prv (Unprov.ar_and.mpr ⟨ar_smg, ar_sml⟩),
    fun p => sml_smg (FinSep.sox_of_pax p), fun p => sml_flm (FinSep.sox_of_pax p)⟩
end LogicUnity.CrossRepo.WeakBase.FinTap
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.flm_smg_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.smg_tc_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.smgSent_nat
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.sml_smg
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.sml_flm
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.sml_ffm
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.sml_flm_inf
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.sml_flm_pa
#print axioms LogicUnity.CrossRepo.WeakBase.Ftg.Tib.sep_con
