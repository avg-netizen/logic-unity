import LogicUnity.CrossRepo.DotCompilerNextBand
import LogicUnity.CrossRepo.RnRootsEpsBase
import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnGeneralKappaRecursion

/-! Global power-wrapper reflection removes the finite m premise of the
old epsilon-successor wall construction. The seed can be any positive
order-two code. -/
namespace LogicUnity.CrossRepo.DotCompilerNextWall

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnCanonicalValueLimit RnKappaIndex RnKappaRecursion RnCodedMinima
open RnCarlsonRecurrence RnGeneralCoreHierarchy RnGeneralKappaRecursion RnSerialCalibration
open RnTopPointUnconditional RnRootsEps
open DotCompilerSerialAll DotCompilerOmegaPower UnitNotationCompilerPowOmega
open DotCompilerInverse DotCompilerNextBand
open scoped Ordinal
abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

private theorem wrap_zeroEdge {c : ℕ} (hc : pattern 2 c) : HasZeroEdge (rootWrap c) := by
  refine ⟨1,by decide,by have h := hc.1; rw [wrap_size];omega,?_⟩
  exact root_edge c ⟨0,hc.1⟩

private theorem wrap_index {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c) :
    valueIndex (asValue (rootWrap c) (wrap_pattern hc)) =
      (ω : O)^valueIndex (asValue c hc) := by
  have hb := opow_lt_canonicalAnswer_two (valueIndex_lt_answer (asValue c hc))
  have hp := positiveTop_of_zeroEdge hc hz
  change PositiveTop c (asValue c hc).val at hp
  rw [←lhVal_valueIndex (asValue c hc)] at hp
  have eq : asValue (rootWrap c) (wrap_pattern hc) =
      ⟨lhVal ((ω : O)^valueIndex (asValue c hc)),lhVal_mem hb⟩ :=
    Subtype.ext (wrap_exact hc hb hp)
  rw [eq,valueIndex_lhVal hb]

private theorem shift_cover_reaching {c : ℕ} {κ L : O} (hκ : Min1 (rows 1) κ)
    (hL : rows 1 κ L) (w : Fin (size c) → O) (hw : covers rows 2 c w)
    (hp : ∀ i, 0 < w i) (hb : ∀ i, κ + w i ≤ L) :
    ∃ f : Fin (size (rootWrap c)) → O, covers rows 2 (rootWrap c) f ∧
      f (rootIndex c) = κ ∧ ∀ i, f (embed c i) = κ+w i := by
  let f (x : Fin (size (rootWrap c))) : O :=
    if h : x.val = 0 then κ
    else κ + w ⟨x.val-1, by have b : x.val < size c+1 := (by simpa only [wrap_size] using x.isLt); omega⟩
  have hf : StrictMono f := by
    intro x y h
    have hh : x.val < y.val := h
    have hn : y.val ≠ 0 := by omega
    by_cases hz : x.val = 0
    · simpa only [f,dif_pos hz,dif_neg hn] using lt_add_of_pos_right κ (hp ⟨y.val-1,by
        have b : y.val < size c+1 := (by simpa only [wrap_size] using y.isLt); omega⟩)
    · simp only [f,dif_neg hz,dif_neg hn]
      exact (add_lt_add_iff_left κ).2 (hw.1 (show x.val-1 < y.val-1 by omega))
  refine ⟨f,⟨hf,?_⟩,by simp only [f,rootIndex,dif_pos rfl],?_⟩
  · intro k hk x y e
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · exact hf.monotone (show x ≤ y from e)
    have hx : x.val < size c+1 := by simpa only [wrap_size] using x.isLt
    have hy : y.val < size c+1 := by simpa only [wrap_size] using y.isLt
    rcases (wrap_rel kp hk hx hy).1 e with he | ⟨rfl,hr⟩ | ⟨xp,yp,ex⟩
    · obtain rfl : x=y := Fin.ext he
      exact row_reflexive hR kp hk _
    · by_cases hy0 : y.val=0
      · obtain rfl : x=y := Fin.ext (hr.trans hy0.symm)
        exact row_reflexive hR (by decide) (by decide) _
      · simp only [f,dif_pos hr,dif_neg hy0]
        exact (laws hR).between hL le_self_add (hb _)
    · let i : Fin (size c) := ⟨x.val-1,by omega⟩
      let j : Fin (size c) := ⟨y.val-1,by omega⟩
      have hx0 : x.val ≠ 0 := by omega
      have hy0 : y.val ≠ 0 := by omega
      have e' := hw.2 k hk i j ex
      have ij : w i ≤ w j := presented_row_le hR hk e'
      have iso := min1_shift_iff hR hκ (hp i) ij
      simp only [f,dif_neg hx0,dif_neg hy0]
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact iso.1.2 e'
      · exact iso.2.2 e'
  · intro i
    simp only [f,embed,dif_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]

private theorem wrap_top_lt {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    {X κ : O} (hX : IsPrincipal (· + ·) X) (hκ : Min1 (rows 1) κ)
    (hκX : κ < X) (hr : rows 1 κ X) (ht : canonicalValue 2 c < X) :
    canonicalValue 2 (rootWrap c) < X := by
  obtain ⟨⟨w,hw,hp,hW⟩,_⟩ := positiveTop_of_zeroEdge hc hz
  have hb (i : Fin (size c)) : κ + w i < X := hX hκX ((hW.2 ⟨i,rfl⟩).trans_lt ht)
  obtain ⟨f,hf,f0,fi⟩ := shift_cover_reaching hκ hr w hw hp (fun i => (hb i).le)
  let j : Fin (size (rootWrap c)) :=
    ⟨size (rootWrap c)-1, Nat.sub_lt (wrap_pattern hc).1 Nat.one_pos⟩
  have hj : IsGreatest (Set.range f) (f j) := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hf.1.monotone (show i.val ≤ size (rootWrap c)-1 by have := i.isLt; omega)
  have hJ : f j < X := by
    have hh : j.val < size c+1 := by simpa only [wrap_size] using j.isLt
    by_cases h : j.val=0
    · have eq : j = rootIndex c := Fin.ext h
      rw [eq,f0]; exact hκX
    · let i : Fin (size c) := ⟨j.val-1,by omega⟩
      have eq : embed c i = j := Fin.ext (by change j.val-1+1=j.val;omega)
      rw [←eq,fi]
      exact hb i
  have spec := codeValue_valueIs hR (wrap_pattern hc)
  rw [codeValue_eq_canonical hR (wrap_pattern hc)] at spec
  exact (spec.2 ⟨f,hf,hj⟩).trans_lt hJ

def tower (c : ℕ) : ℕ → ℕ
  | 0 => c
  | n+1 => rootWrap (tower c n)

theorem tower_pattern {c : ℕ} (hc : pattern 2 c) : ∀ n, pattern 2 (tower c n)
  | 0 => hc
  | n+1 => wrap_pattern (tower_pattern hc n)

private theorem tower_zeroEdge {c : ℕ} (hc : pattern 2 c)
    (hz : HasZeroEdge c) : ∀ n, HasZeroEdge (tower c n)
  | 0 => hz
  | n+1 => wrap_zeroEdge (tower_pattern hc n)

theorem tower_index {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c) :
    ∀ n, valueIndex (asValue (tower c n) (tower_pattern hc n)) =
      (fun a : O => ω^a)^[n] (valueIndex (asValue c hc))
  | 0 => rfl
  | n+1 => by
    rw [Function.iterate_succ_apply']
    change valueIndex (asValue (rootWrap (tower c n)) (wrap_pattern (tower_pattern hc n))) = _
    rw [wrap_index (tower_pattern hc n) (tower_zeroEdge hc hz n), tower_index hc hz n]

/-- An additive principal above the seed but no larger than the next
power fixed point is an open wall: any predecessor would have to
lie above every translated iterated wrapper. -/
theorem openWall_of_positive_seed {c : ℕ} (hc : pattern 2 c)
    (hz : HasZeroEdge c) {X : O} (hX : IsPrincipal (· + ·) X)
    (ht : canonicalValue 2 c < X)
    (hlim : X ≤ nfp (fun a : O => ω^a) (valueIndex (asValue c hc))) :
    OpenWall rows X := by
  intro u hu y hy hry
  let κ := root (rows 1) X
  have hr := root_mem (laws hR) X
  have huX := (laws hR).between hry hu.le hy
  have hκX : κ < X := (root_le_of huX).trans_lt hu
  have hκ := root_min (laws hR) X
  have upper : ∀ n, canonicalValue 2 (tower c n) < X := by
    intro n
    induction n with
    | zero => exact ht
    | succ n ih =>
      exact wrap_top_lt (tower_pattern hc n) (tower_zeroEdge hc hz n) hX hκ hκX hr ih
  have hge : nfp (fun a : O => ω^a) (valueIndex (asValue c hc)) ≤ κ := by
    apply nfp_le
    intro n
    rw [←tower_index hc hz n]
    let vn := asValue (tower c n) (tower_pattern hc n)
    have hvn : vn.val < X := upper n
    have cap : vn.val < κ := by
      by_contra! hn
      exact canonical_hardWall hR vn κ hn X hvn hr
    exact (RnIndexCalibration.valueIndex_le_val vn).trans cap.le
  exact hκX.not_ge (hlim.trans hge)

noncomputable def seed : ℕ := addIsolatedTop 2 edgeCode
theorem seed_pattern : pattern 2 seed := addIsolatedTop_pattern edge_pattern

theorem seed_zeroEdge : HasZeroEdge seed := by
  have h0 : 0 < size edgeCode := edge_pattern.1
  have h1 : 1 < size edgeCode := by
    change 1 < size RnSigmaOmegaBound.sOmegaCode
    rw [RnSigmaOmegaBound.sOmegaCode_size]; decide
  refine ⟨1,by decide,by rw [seed,addIsolatedTop_size];omega,?_⟩
  apply (addIsolatedTop_rel_lt (by decide) (by decide) h0 h1).2
  exact (RnSigmaOmegaBound.sOmegaCode_first (by decide) (by decide)).2
    (Or.inr (Or.inl rfl))

theorem seed_index : valueIndex (asValue seed seed_pattern) = edge+1 := by
  have h := valueIndex_lt_answer (asValue edgeCode edge_pattern)
  have heal : edge < canonicalAnswer 2 := edge_index ▸ h
  have h1 := canonicalAnswer_add_one_lt heal
  have e : asValue seed seed_pattern = ⟨lhVal (edge+1),lhVal_mem h1⟩ := by
    apply Subtype.ext
    change canonicalValue 2 (addIsolatedTop 2 edgeCode) = lhVal (edge+1)
    calc canonicalValue 2 (addIsolatedTop 2 edgeCode) = canonicalValue 2 edgeCode+1 :=
          canonicalValue_addIsolatedTop_eq edge_pattern
       _ = lhVal edge + 1 := by
          rw [←edge_index, lhVal_valueIndex];rfl
       _ = lhVal (edge+1) := by
          simpa only [lhValN_two_eq] using (lhValN_succ heal).symm
  rw [e,valueIndex_lhVal h1]

theorem seed_top_lt : canonicalValue 2 seed < bandEnd := by
  have ee := RnSigmaExactUnconditional.nu_eq_eps_omega_omega
  change canonicalValue 2 edgeCode = edge*(ω+1)+ω+1 at ee
  change canonicalValue 2 (addIsolatedTop 2 edgeCode) < bandEnd
  rw [canonicalValue_addIsolatedTop_eq edge_pattern, ee]
  exact RnSigmaOmegaOmega.add_one_lt_epsilon
    (RnSigmaOmegaOmega.add_one_lt_epsilon
      (RnSigmaExactUnconditional.eps_ap _
        (RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ _)
        (omega0_lt_epsilon _)))

theorem seed_nfp : nfp (fun a : O => ω^a) (valueIndex (asValue seed seed_pattern)) = bandEnd := by
  rw [seed_index]
  have e := epsilon_succ_eq_nfp ((ω : O)^ω)
  rw [Order.succ_eq_add_one,Order.succ_eq_add_one] at e
  exact e.symm

theorem nextOpen {X : O} (hX : IsPrincipal (· + ·) X)
    (ht : canonicalValue 2 seed < X) (h : X ≤ bandEnd) : OpenWall rows X :=
  openWall_of_positive_seed seed_pattern seed_zeroEdge hX ht (seed_nfp.symm ▸ h)

theorem bandEnd_open : OpenWall rows bandEnd :=
  nextOpen (RnSigmaExactUnconditional.eps_ap _) seed_top_lt le_rfl

open RnSigmaExactUnconditional (eps_ap one_lt_eps)

private noncomputable def baseOffset : O := canonicalValue 2 seed + 1
private noncomputable def fWall (η : O) : O := ω ^ (baseOffset+η)

private theorem baseOffset_lt : baseOffset < bandEnd :=
  RnSigmaOmegaOmega.add_one_lt_epsilon seed_top_lt

private theorem seed_lt_fWall (η : O) : canonicalValue 2 seed < fWall η :=
  (lt_add_one _).trans_le (le_self_add.trans (right_le_opow _ one_lt_omega0))

private theorem fWall_lt {η : O} (h : η < bandEnd) : fWall η < bandEnd := by
  have h' := (opow_lt_opow_iff_right one_lt_omega0).2 (eps_ap _ baseOffset_lt h)
  rwa [omega0_opow_epsilon] at h'

private theorem fWall_ap (η : O) : IsPrincipal (· + ·) (fWall η) :=
  isPrincipal_add_omega0_opow _

private theorem fWall_one (η : O) : 1 < fWall η := by
  refine (Order.one_le_iff_pos.2 ?_).trans_lt (seed_lt_fWall η)
  change 0 < canonicalValue 2 (addIsolatedTop 2 edgeCode)
  rw [canonicalValue_addIsolatedTop_eq edge_pattern]
  exact zero_le.trans_lt (lt_add_one _)

private theorem fWall_mono : StrictMono fWall := fun _ _ h =>
  (opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left baseOffset).2 h)

private theorem le_fWall (η : O) : η ≤ fWall η :=
  le_add_self.trans (right_le_opow _ one_lt_omega0)

private theorem fWall_open {η : O} (h : η < bandEnd) : OpenWall rows (fWall η) :=
  nextOpen (fWall_ap η) (seed_lt_fWall η) (fWall_lt h).le

theorem fWall_reaches : ∀ η < bandEnd, ∀ d ≤ η, rows 1 (fWall η) (fWall η+d) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη
    have step : ∀ d < η, rows 1 (fWall η) (fWall η+(d+1)) := by
      intro d hd
      have hdE := hd.trans hη
      exact (reach_step hR (fWall_open hη) (fWall_ap η) (fWall_one η)
        (fWall_open hdE) ((zero_lt_one : (0:O)<1).trans (fWall_one d))
        (not_succ_of_principal (fWall_ap d) (fWall_one d)) (fWall_mono hd)
        (hd.trans_le (le_fWall η)) (ih d hd hdE)).2
    have lower : ∀ d < η, rows 1 (fWall η) (fWall η+d) := fun d hd =>
      RnUpperWitness.rows1_between' hR le_self_add
        ((add_le_add_iff_left _).2 le_self_add) (step d hd)
    intro d hd
    rcases hd.lt_or_eq with h | rfl
    · exact lower d h
    rcases eq_zero_or_pos d with rfl | hd0
    · simpa only [add_zero] using rows_refl hR one_pos (by decide) (fWall (0:O))
    by_cases hsucc : ∃ d', d'+1=d
    · obtain ⟨d',hd'⟩ := hsucc
      exact hd' ▸ step d' (hd' ▸ lt_add_one d')
    · exact RnUpperWitness.reach_closed_block hR
        (fun o ho => (Order.add_one_le_of_lt ho).lt_of_ne (fun e => hsucc ⟨o,e⟩)) hd0 lower

theorem bandEnd_reaches (d : O) (hd : d < bandEnd) :
    rows 1 bandEnd (bandEnd+d) := by
  have h := (reach_step hR bandEnd_open (eps_ap _) (one_lt_eps _)
    (fWall_open hd) ((zero_lt_one : (0:O)<1).trans (fWall_one d))
    (not_succ_of_principal (fWall_ap d) (fWall_one d)) (fWall_lt hd) hd
    (fWall_reaches d hd)).2
  exact RnUpperWitness.rows1_between' hR le_self_add
    ((add_le_add_iff_left _).2 le_self_add) h

#print axioms tower_index
#print axioms openWall_of_positive_seed
#print axioms seed_index
#print axioms seed_top_lt
#print axioms bandEnd_open
#print axioms bandEnd_reaches
end LogicUnity.CrossRepo.DotCompilerNextWall
