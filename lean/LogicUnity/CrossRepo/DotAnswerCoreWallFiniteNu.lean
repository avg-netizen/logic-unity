import LogicUnity.CrossRepo.DotAnswerCoreWallChart

/-! A native finite-width bound at a limit of earlier ν-blocks. The proof
uses actual downward row-two reflection, with a row-one condition to
retain divisibility, instead of an assumed relative order reduction. -/
namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Proofs.N61 (canonicalAnswer)
open RnKappaIndex (laws)
open RnKappaRecursion
open RnCarlsonRow2Recurrence
open RnRowKComponents
open RnSerialCalibration (rows2_rows1 rows_le)
open RnCarlson2016BasicLemmasDeferred (rows2_imp_rel2Down)
open RnCarlsonRecurrence (exists_add_opow_last addIndecomp_opow_omega)

theorem dvd_step {κ x y : O} (kp : 0<κ) (dx : κ∣x) (dy : κ∣y) (lt : x<y) :
    x+κ≤y := by
  obtain ⟨p,rfl⟩ := dx
  obtain ⟨q,rfl⟩ := dy
  rw [←mul_add_one]
  exact mul_le_mul_right (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ kp).mp lt)) κ

theorem reflected_width_step {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α ξ : O} (hα : α<A) (he : (ω:O)^α=α)
    (hx : ξ≤muVal rows α) (n : ℕ)
    (prior : ∀ ζ<ξ,
      lh2 rows (nuVal rows α ζ) ≤ nuVal rows α ζ + kappaVal rows α * (n:O)) :
    lh2 rows (nuVal rows α ξ) ≤ nuVal rows α ξ + kappaVal rows α * ((n+1:ℕ):O) := by
  classical
  obtain ⟨α1,αi⟩ := admissible_epsilon he
  let κ := kappaVal rows α
  let ν := nuVal rows α ξ
  have κp : 0<κ := by
    rw [←kappaVal_zero hR]
    exact kappaVal_strictMono hR (zero_lt_one.trans α1) hα
  have νs := nuVal_mem_nuSet hR α1 hα αi hx
  have νd : κ ∣ ν := νs.2.1
  have widthdiv : κ ∣ lh2 rows ν := (nuVal_le_lh2_le_lhVal hR α1 hα αi hx).2.2
  by_contra no
  have hbad : ν + κ * ((n+2:ℕ):O) ≤ lh2 rows ν := by
    have dv : κ∣ ν+κ*((n+1:ℕ):O) := dvd_add νd (dvd_mul_right _ _)
    calc
      ν + κ * ((n+2:ℕ):O) = (ν + κ * ((n+1:ℕ):O)) + κ := by
        change ν+κ*((Nat.succ (n+1):ℕ):O) = _
        rw [Nat.cast_succ,mul_add_one,add_assoc]
      _ ≤ lh2 rows ν := dvd_step κp dv widthdiv (lt_of_not_ge no)
  let p (i : ℕ) : O := ν + κ * (i:O)
  let b := p (n+2)
  have p_mono : StrictMono p := by
    intro i j ij
    exact (add_lt_add_iff_left _).mpr ((mul_lt_mul_iff_right₀ κp).mpr (by exact_mod_cast ij))
  have p_zero : p 0=ν := by simp [p]
  have pd (i : ℕ) : κ∣p i := dvd_add νd (dvd_mul_right _ _)
  have pr (i : ℕ) (hi : i≤n+2) : rows 2 ν (p i) :=
    (rowTwo_nuVal_iff_mem_blockJ_dvd hR α1 hα αi hx).mpr
      ⟨⟨by change ν≤p i; rw [←p_zero]; exact p_mono.monotone (Nat.zero_le _), (p_mono.monotone hi).trans hbad⟩,pd i⟩
  have vb : rows 2 ν b := pr _ le_rfl
  let X : Finset O := {κ}
  let Y : Finset O := (Finset.range (n+2)).image p
  have νκ : κ<ν := by
    by_contra hl
    have heq : ν=κ := νs.1.1.antisymm' (le_of_not_gt hl)
    have hz : ξ=0 := by
      apply le_antisymm _ zero_le
      apply (nuVal_le_nuVal_iff hR α1 hα αi hx (zero_le)).mp
      rw [nuVal_zero hR α1 hα αi]; exact heq.le
    subst ξ
    rw [lh2_nuVal_zero hR α1 hα αi] at no
    exact no (heq.symm.trans_le le_self_add)
  have pmem {i : ℕ} (hi : i≤n+1) : p i∈Y :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  have vmem : ν∈Y := p_zero ▸ pmem (i:=0) (by omega)
  have yB : ∀ y∈Y, ν≤y ∧ y<b := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨p_zero ▸ p_mono.monotone (Nat.zero_le _), p_mono (Finset.mem_range.mp hi)⟩
  have dd := rows2_imp_rel2Down hR vb
  obtain ⟨f,hf,hfx,hfb,hside⟩ :=
    dd.2 X Y (by simpa [X] using νκ) yB
  let u := f ν
  have ku : κ<u := hfx κ (by simp [X]) ν vmem
  have uv : u<ν := hfb ν vmem
  have uR : rows 1 u ν := hside ν vmem (rows2_rows1 hR vb)
  have ud : κ∣u := dvd_of_rowOne_dvd hR α1 hα αi νd uR
  let r := rootK rows 2 u
  have ru : rows 2 r u := rootK_mem hR (by decide) (by decide) u
  have rle : r≤u := rows_le hR (by decide) ru
  have kr : κ≤r := by
    by_contra hn
    have rk : r<κ := lt_of_not_ge hn
    exact (kappaVal_spec hR hα).1 r rk
      ((laws hR).between (rows2_rows1 hR ru) rk.le ku.le)
  have rd : κ∣r := dvd_of_rowOne_dvd hR α1 hα αi ud (rows2_rows1 hR ru)
  have rm : r∈NuSet rows α := ⟨⟨kr,rle.trans (uv.le.trans νs.1.2)⟩,rd,
    rootK_minK hR (by decide) (by decide) u⟩
  obtain ⟨ζ,hζ,rζ⟩ := nuVal_surj hR α1 hα αi rm
  have zξ : ζ<ξ := (nuVal_lt_nuVal_iff hR α1 hα αi hζ hx).mp
    (rζ.symm ▸ rle.trans_lt uv)
  have img2 (i : ℕ) (hi : i≤n+1) : rows 2 u (f (p i)) :=
    hf.1.2.2 _ (Finset.mem_union_right _ vmem) _ (Finset.mem_union_right _ (pmem hi))
      (pr i (by omega))
  have imgD (i : ℕ) (hi : i≤n+1) : κ∣ f (p i) :=
    dvd_of_rowTwo_dvd hR α1 hα αi ud (img2 i hi)
  have inc : ∀ i≤n+1, u+κ*(i:O) ≤ f (p i) := by
    intro i
    induction i with
    | zero =>
        intro _
        simp [p_zero,u]
    | succ i ih =>
        intro hi
        have rp : f (p i) < f (p (i+1)) := hf.1.1 _
          (Finset.mem_union_right _ (pmem (by omega))) _
          (Finset.mem_union_right _ (pmem hi)) (p_mono (Nat.lt_succ_self i))
        have step := dvd_step κp (imgD i (by omega)) (imgD (i+1) hi) rp
        rw [Nat.cast_succ,mul_add_one,← add_assoc]
        exact (add_le_add_left (ih (by omega)) κ).trans step
  have hru : rows 2 r (f (p (n+1))) :=
    by
      obtain ⟨a,ha⟩ := (hR.2 2 (by decide) (by decide) _ _).mp ru
      obtain ⟨c,hc⟩ := (hR.2 2 (by decide) (by decide) _ _).mp (img2 _ le_rfl)
      exact (hR.2 2 (by decide) (by decide) _ _).mpr
        ⟨a.trans c,fun blocks len n p hs v hv =>
          (ha blocks len n p hs v hv).trans (hc blocks len n p hs v (fun i hi => (hv i hi).trans_le a))⟩
  have bound : f (p (n+1)) ≤ lh2 rows r :=
    (isLhK_two_lh2_of_mem_compI hR hα rm.1).2 _ hru
  rw [←rζ] at bound
  have source : r + κ*((n+1:ℕ):O) ≤ f (p (n+1)) :=
    (add_le_add_left rle _).trans (inc _ le_rfl)
  rw [←rζ] at source
  have h := source.trans (bound.trans (prior ζ zξ))
  have st : κ*(n:O) < κ*((n+1:ℕ):O) := (mul_lt_mul_iff_right₀ κp).mpr (by exact_mod_cast Nat.lt_succ_self n)
  exact ((add_lt_add_iff_left _).mpr st).not_ge h

#print axioms reflected_width_step
end LogicUnity.CrossRepo.DotAnswerCoreWall
