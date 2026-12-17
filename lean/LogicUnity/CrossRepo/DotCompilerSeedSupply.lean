import LogicUnity.CrossRepo.DotCompilerNextWall
import LogicUnity.CrossRepo.RnRootsEpsBase
import LogicUnity.CrossRepo.RnKappaIndexValue
import LogicUnity.CrossRepo.RnGeneralKappaRecursion

/-! Global power-wrapper reflection removes the finite m premise of the
old epsilon-successor wall construction. The seed can be any positive
order-two code. -/
namespace LogicUnity.CrossRepo.DotCompilerSeedSupply

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnCanonicalValueLimit RnKappaIndex RnKappaRecursion RnCodedMinima
open RnCarlsonRecurrence RnGeneralCoreHierarchy RnGeneralKappaRecursion RnSerialCalibration
open RnTopPointUnconditional RnRootsEps
open DotCompilerSerialAll DotCompilerOmegaPower UnitNotationCompilerPowOmega
open DotCompilerInverse DotCompilerNextBand DotCompilerNextWall
open scoped Ordinal
private abbrev O := Ordinal.{0}
private abbrev rows := RnWilken313.rows
private theorem hR : presents (· ≤ 2) false rows := RnWilken313.presents_rows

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

private theorem wrap_top_negative {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c)
    {X κ : O} (hX : IsPrincipal (· + ·) X) (hκ : Min1 (rows 1) κ)
    (hκX : κ < X) (hr : rows 1 κ (κ + canonicalValue 2 c))
    (ht : canonicalValue 2 c < X) :
    canonicalValue 2 (rootWrap c) < X := by
  obtain ⟨⟨w,hw,hp,hW⟩,_⟩ := positiveTop_of_zeroEdge hc hz
  have hb (i : Fin (size c)) : κ + w i < X := hX hκX ((hW.2 ⟨i,rfl⟩).trans_lt ht)
  obtain ⟨f,hf,f0,fi⟩ := shift_cover_reaching hκ hr w hw hp
    (fun i => (add_le_add_iff_left _).2 (hW.2 ⟨i,rfl⟩))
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


/-- A finite positive seed below an epsilon number whose index generates
that epsilon number by iterated powers. -/
structure SeedAt (c : ℕ) (α : O) : Prop where
  pat : pattern 2 c
  zeroEdge : HasZeroEdge c
  cap : canonicalValue 2 c < ε_ α
  fixed : nfp (fun a : O => ω^a) (valueIndex (asValue c pat)) = ε_ α

variable {c : ℕ} {α : O} (S : SeedAt c α)

private noncomputable def SeedAt.baseOffset (_S : SeedAt c α) : O := canonicalValue 2 c + 1
private noncomputable def SeedAt.fWall (S : SeedAt c α) (η : O) : O := ω ^ (S.baseOffset+η)

include S

private theorem SeedAt.nextOpen {X : O} (hX : IsPrincipal (· + ·) X)
    (ht : canonicalValue 2 c < X) (h : X ≤ ε_ α) : OpenWall rows X :=
  openWall_of_positive_seed S.pat S.zeroEdge hX ht (S.fixed.symm ▸ h)

theorem SeedAt.openAt : OpenWall rows (ε_ α) :=
  S.nextOpen (RnSigmaExactUnconditional.eps_ap _) S.cap le_rfl
open RnSigmaExactUnconditional (eps_ap one_lt_eps)

private theorem SeedAt.baseOffset_lt : S.baseOffset < (ε_ α) :=
  RnSigmaOmegaOmega.add_one_lt_epsilon S.cap

private theorem SeedAt.seed_lt_fWall (η : O) : canonicalValue 2 c < S.fWall η :=
  (lt_add_one _).trans_le (le_self_add.trans (right_le_opow _ one_lt_omega0))

private theorem SeedAt.fWall_lt {η : O} (h : η < (ε_ α)) : S.fWall η < (ε_ α) := by
  have h' := (opow_lt_opow_iff_right one_lt_omega0).2 (eps_ap _ S.baseOffset_lt h)
  rwa [omega0_opow_epsilon] at h'

private theorem SeedAt.fWall_ap (η : O) : IsPrincipal (· + ·) (S.fWall η) :=
  isPrincipal_add_omega0_opow _

private theorem SeedAt.fWall_one (η : O) : 1 < S.fWall η := by
  refine (Order.one_le_iff_pos.2 ?_).trans_lt (S.seed_lt_fWall η)
  by_contra! he
  have hz : canonicalValue 2 c = 0 := le_antisymm he zero_le
  obtain ⟨⟨w,hw,hpos,ht⟩,_⟩ := positiveTop_of_zeroEdge S.pat S.zeroEdge
  exact (hpos ⟨0,S.pat.1⟩).not_ge ((ht.2 ⟨_,rfl⟩).trans_eq hz)

private theorem SeedAt.fWall_mono : StrictMono S.fWall := fun _ _ h =>
  (opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left S.baseOffset).2 h)

private theorem SeedAt.le_fWall (η : O) : η ≤ S.fWall η :=
  le_add_self.trans (right_le_opow _ one_lt_omega0)

private theorem SeedAt.fWall_open {η : O} (h : η < (ε_ α)) : OpenWall rows (S.fWall η) :=
  S.nextOpen (S.fWall_ap η) (S.seed_lt_fWall η) (S.fWall_lt h).le

theorem SeedAt.fWall_reaches : ∀ η < (ε_ α), ∀ d ≤ η, rows 1 (S.fWall η) (S.fWall η+d) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη
    have step : ∀ d < η, rows 1 (S.fWall η) (S.fWall η+(d+1)) := by
      intro d hd
      have hdE := hd.trans hη
      exact (reach_step hR (S.fWall_open hη) (S.fWall_ap η) (S.fWall_one η)
        (S.fWall_open hdE) ((zero_lt_one : (0:O)<1).trans (S.fWall_one d))
        (not_succ_of_principal (S.fWall_ap d) (S.fWall_one d)) (S.fWall_mono hd)
        (hd.trans_le (S.le_fWall η)) (ih d hd hdE)).2
    have lower : ∀ d < η, rows 1 (S.fWall η) (S.fWall η+d) := fun d hd =>
      RnUpperWitness.rows1_between' hR le_self_add
        ((add_le_add_iff_left _).2 le_self_add) (step d hd)
    intro d hd
    rcases hd.lt_or_eq with h | rfl
    · exact lower d h
    rcases eq_zero_or_pos d with rfl | hd0
    · simpa only [add_zero] using rows_refl hR one_pos (by decide) (S.fWall (0:O))
    by_cases hsucc : ∃ d', d'+1=d
    · obtain ⟨d',hd'⟩ := hsucc
      exact hd' ▸ step d' (hd' ▸ lt_add_one d')
    · exact RnUpperWitness.reach_closed_block hR
        (fun o ho => (Order.add_one_le_of_lt ho).lt_of_ne (fun e => hsucc ⟨o,e⟩)) hd0 lower

theorem SeedAt.reaches (d : O) (hd : d < (ε_ α)) :
    rows 1 (ε_ α) ((ε_ α)+d) := by
  have h := (reach_step hR S.openAt (eps_ap _) (one_lt_eps _)
    (S.fWall_open hd) ((zero_lt_one : (0:O)<1).trans (S.fWall_one d))
    (not_succ_of_principal (S.fWall_ap d) (S.fWall_one d)) (S.fWall_lt hd) hd
    (S.fWall_reaches d hd)).2
  exact RnUpperWitness.rows1_between' hR le_self_add
    ((add_le_add_iff_left _).2 le_self_add) h

private theorem SeedAt.tower_zeroEdge : ∀ n, HasZeroEdge (tower c n)
  | 0 => S.zeroEdge
  | n+1 => by
    have hp := (tower_pattern S.pat n).1
    refine ⟨1,by decide,by rw [tower,wrap_size];omega,?_⟩
    exact root_edge (tower c n) ⟨0,hp⟩

theorem SeedAt.tower_top : ∀ n, canonicalValue 2 (tower c n) < (ε_ α) := by
  intro n
  induction n with
  | zero => exact S.cap
  | succ n ih =>
    let H := canonicalValue 2 (tower c n)
    let ρ := S.fWall H
    have hρ : Min1 (rows 1) ρ := fun s hs => S.fWall_open ih s hs ρ le_rfl
    exact wrap_top_negative (tower_pattern S.pat n) (S.tower_zeroEdge n)
      (eps_ap _) hρ (S.fWall_lt ih) (S.fWall_reaches H ih H le_rfl) ih

theorem SeedAt.cofinal_positive_codes {x : O} (hx : x < (ε_ α)) :
    ∃ c, pattern 2 c ∧ HasZeroEdge c ∧ x < canonicalValue 2 c ∧ canonicalValue 2 c < (ε_ α) := by
  rw [←S.fixed] at hx
  obtain ⟨n,hn⟩ := (lt_nfp_iff (f:=fun a : O => ω^a)).1 hx
  exact ⟨tower c n,tower_pattern S.pat n,S.tower_zeroEdge n,
    (hn.trans_eq (tower_index S.pat S.zeroEdge n).symm).trans_le
      (RnIndexCalibration.valueIndex_le_val _),S.tower_top n⟩

theorem SeedAt.principal_reacher (l : O) (hl : l < (ε_ α)) :
    ∃ δ, 0 < δ ∧ δ + l < (ε_ α) ∧ OpenWall rows δ ∧
      ∀ d ≤ l, rows 1 δ (δ+d) := by
  refine ⟨S.fWall l,zero_lt_one.trans (S.fWall_one l),eps_ap _ (S.fWall_lt hl) hl,
    S.fWall_open hl,S.fWall_reaches l hl⟩


#print axioms SeedAt.reaches
#print axioms SeedAt.tower_top
#print axioms SeedAt.cofinal_positive_codes
#print axioms SeedAt.principal_reacher
end LogicUnity.CrossRepo.DotCompilerSeedSupply
