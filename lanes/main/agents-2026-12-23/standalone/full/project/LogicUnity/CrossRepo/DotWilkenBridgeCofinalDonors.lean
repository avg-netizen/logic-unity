-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors; 140 of 164 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenBridgeNativePairFold
import LogicUnity.CrossRepo.DotWilkenHeightGammaMu
import LogicUnity.CrossRepo.DotWilkenHeightGammaNativeMu

/-! # DotWilkenBridgeCofinalDonors

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors:
`small_mu_eventually_bounds_earlier_mu`, `gamma0_mu_match_of_cofinal_smaller_mu`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors

open Classical Ordinal OriginalProblems.Patterns

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnKappaIndex (laws)

open RnSerialCalibration (rows2_rows1 rows_le)

open DotWilkenHeight DotWilkenBridgeBlockFold DotWilkenBridgeNativeCellFold

open DotWilkenBridgeNativePairFold

/-- A small-μ epsilon cannot be approached cofinally by
epsilon components with strictly larger μ. Otherwise a finite
incompressible witness for its wall folds into an earlier
component while keeping the witness's lower part fixed. -/
theorem not_cofinally_beaten_mu {R : Rows} (hR : presents (·≤2) false R) {α : O}
    (aA : α<A) (ae : (ω:O)^α=α)
    (small : muVal R α≤α)
    (donors : ∀ z<α, ∃ β, z<β ∧ β<α ∧ (ω:O)^β=β ∧ muVal R α<muVal R β) : False := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ae
  have ap := zero_lt_one.trans a1
  let μ := muVal R α
  have μa : μ<α := small.lt_of_ne (epsilon_mu_ne_base hR aA ae)
  let L := lhVal α
  have Lc : L<coreBound := lhVal_lt_coreBound aA
  let K := kappaVal R α
  have Lge : K≤L := kappaVal_le_lhVal hR aA
  let X : Finset O := {L}
  have Xn : X.Nonempty := ⟨L,by simp [X]⟩
  obtain ⟨S,IS,XS,Ib⟩ := lemma_6_7 hR Xn
    (fun x hx=>by
      have e : x=L := by simpa [X] using hx
      exact e.symm ▸ Lc)
  have Lm : L∈S := XS (by simp [X])
  have kL : kIndex L=α := kIndex_lhVal hR aA
  have Sb (x : O) (hx : x∈S) : x≤L := by
    have bb := Ib x hx
    have Lidx : kIndex x≤α := by simpa [X,kL] using bb
    have xc := (kIndex_lt_canonicalAnswer_iff (x:=x)).1 (Lidx.trans_lt aA)
    rcases Lidx.lt_or_eq with l|e
    · exact (kIndex_spec_of_lt_coreBound xc).2.trans (lhVal_strictMono l aA).le
    · simpa only [e] using (kIndex_spec_of_lt_coreBound xc).2
  let H := {x : O // x∈S ∧ K≤x}
  have P (x : H) : ∃ ξ q r : O, ξ≤μ ∧ r<K ∧
      address R α ξ q r=x.val ∧ x.val∈blockJBar R α ξ := by
    obtain ⟨ξ,ξμ,M⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1
      (show x.val∈RnCarlsonRecurrence.CompI R α from ⟨x.2.2,Sb _ x.2.1⟩)
    let v := nuVal R α ξ
    let q := slot v (kappaVal R α) x.val
    let r := rem v (kappaVal R α) x.val
    have rm := rem_lt (x:=x.val) (v:=v) (zero_lt_one.trans (native_kappa_gt_one hR aA ae))
    exact ⟨ξ,q,r,ξμ,rm,slot_split (in_bar_lower M),M⟩
  choose ξ q r ξμ rlt E Hmem using P
  let residue (x : O) : O := if h : x∈S ∧ K≤x then r ⟨x,h⟩ else x
  let bound (x : O) : O := kIndex (residue x)
  have boundlt (x : O) (hx : x∈S) : bound x<α := by
    apply (lt_kappaVal_iff_kIndex_lt hR aA).1
    by_cases hx' : x∈S ∧ K≤x
    · simpa only [residue, dif_pos hx'] using rlt ⟨x,hx'⟩
    · simpa only [residue, dif_neg hx'] using (lt_of_not_ge (fun ax=>hx' ⟨hx,ax⟩) : x<K)
  let z : O := max μ (S.sup bound)
  have zlt : z<α := max_lt μa ((Finset.sup_lt_iff ap).2 boundlt)
  obtain ⟨β,zβ,βα,be,high⟩ := donors z zlt
  have bA := βα.trans aA
  obtain ⟨b1,bi⟩ := admissible_epsilon be
  have μb : μ<β := (le_max_left _ _).trans_lt zβ
  have bound_b (x : O) (hx : x∈S) : bound x<β :=
    ((Finset.le_sup (f:=bound) hx).trans (le_max_right _ _)).trans_lt zβ
  have rb (x : H) : r x<kappaVal R β := by
    apply (lt_kappaVal_iff_kIndex_lt hR bA).2
    simpa only [bound,residue,dif_pos x.2] using bound_b x.val x.2.1
  have ra (x : H) : r x<kappaVal R α := rlt x
  let F (x : H) : O := address R β (ξ x) (q x) (r x)
  have data (x : H) : q x<α ∧ q x<β ∧ F x∈blockJBar R β (ξ x) :=
    fold_block_address hR aA bA ae be μa μb high (ξμ x) (ra x) (rb x)
      ((E x).symm ▸ Hmem x)
  have Fcomp (x : H) : F x∈RnCarlsonRecurrence.CompI R β :=
    (mem_compI_iff_exists_blockJBar hR b1 bA bi).2 ⟨_,(ξμ x).trans high.le,(data x).2.2⟩
  have F_l (x : H) : kappaVal R β≤F x := (Fcomp x).1
  have F_u (x : H) : F x<K :=
    (Fcomp x).2.trans_lt (lhVal_lt_kappaVal_of_lt hR βα aA)
  have Fpair (x y : H) :
      (x.val<y.val ↔ F x<F y) ∧ (R 1 x.val y.val → R 1 (F x) (F y)) ∧
        (R 2 x.val y.val → R 2 (F x) (F y)) := by
    have H := fold_native_pair hR aA bA ae be (ξμ x) (ξμ y) ((ξμ x).trans high.le)
      ((ξμ y).trans high.le) (data x).1 (data x).2.1 (ra x) (ra y) (rb x) (rb y)
      ((E x).symm ▸ Hmem x) ((E y).symm ▸ Hmem y) (data x).2.2 (data y).2.2
    rwa [E x,E y] at H
  let G (x : O) : O := if h : x∈S ∧ K≤x then F ⟨x,h⟩ else x
  have Glo (x : O) (hx : x∈S) (xa : x<K) :
      G x=x ∧ x<kappaVal R β := by
    have no : ¬(x∈S ∧ K≤x) := fun h=>xa.not_ge h.2
    refine ⟨dif_neg no,(lt_kappaVal_iff_kIndex_lt hR bA).2 ?_⟩
    simpa only [bound,residue,dif_neg no] using bound_b x hx
  have Ghi (x : O) (hx : x∈S) (ax : K≤x) :
      G x=F ⟨x,⟨hx,ax⟩⟩ := dif_pos ⟨hx,ax⟩
  have Mα : RnKappaIndex.Min1 (R 1) K := (kappaVal_spec hR aA).1
  have no1 (x y : O) (xa : x<K) (ay : K≤y) : ¬R 1 x y :=
    fun h=>Mα x xa ((laws hR).between h xa.le ay)
  have gc : IsCovering R S G := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy xy
      rcases lt_or_ge x K with xa|ax <;> rcases lt_or_ge y K with ya|ay
      · simpa only [(Glo x hx xa).1,(Glo y hy ya).1] using xy
      · rw [(Glo x hx xa).1,Ghi _ hy ay]
        exact (Glo x hx xa).2.trans_le (F_l ⟨y,hy,ay⟩)
      · exact (xa_not_le xy ax ya).elim
      · rw [Ghi _ hx ax,Ghi _ hy ay]
        exact (Fpair ⟨x,hx,ax⟩ ⟨y,hy,ay⟩).1.1 xy
    · intro x hx y hy row
      rcases lt_or_ge x K with xa|ax <;> rcases lt_or_ge y K with ya|ay
      · simpa only [(Glo x hx xa).1,(Glo y hy ya).1] using row
      · exact (no1 x y xa ay row).elim
      · exact (ya.not_ge (ax.trans ((laws hR).le row))).elim
      · rw [Ghi _ hx ax,Ghi _ hy ay]
        exact (Fpair ⟨x,hx,ax⟩ ⟨y,hy,ay⟩).2.1 row
    · intro x hx y hy row
      rcases lt_or_ge x K with xa|ax <;> rcases lt_or_ge y K with ya|ay
      · simpa only [(Glo x hx xa).1,(Glo y hy ya).1] using row
      · exact (no1 x y xa ay (rows2_rows1 hR row)).elim
      · exact (ya.not_ge (ax.trans (rows_le hR (by decide) row))).elim
      · rw [Ghi _ hx ax,Ghi _ hy ay]
        exact (Fpair ⟨x,hx,ax⟩ ⟨y,hy,ay⟩).2.2 row
  have Gli : G L<K := (Ghi _ Lm Lge).symm ▸ F_u ⟨L,Lm,Lge⟩
  have bad : kIndex (G L)<α := (lt_kappaVal_iff_kIndex_lt hR aA).1 Gli
  have too : α≤kIndex (G L) := kL ▸ IS.2 G gc L Lm
  exact bad.not_ge too
where
  xa_not_le {x y α : O} (xy : x<y) (ax : α≤x) (ya : y<α) : False :=
    ya.not_ge (ax.trans xy.le)

/-- Tail bound for earlier ε components whenever the native μ at a
ε component is in its small regime. -/
theorem small_mu_eventually_bounds_earlier_mu {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aA : α<A) (ae : (ω:O)^α=α)
    (small : muVal R α≤α) :
    ∃ z<α, ∀ β, z<β → β<α → (ω:O)^β=β → muVal R β≤muVal R α := by
  by_contra! H
  exact not_cofinally_beaten_mu hR aA ae small H

theorem gamma0_mu_match_of_cofinal_smaller_mu {R : Rows} (hR : presents (·≤2) false R)
    (D : ∀ z m : O, z < Γ₀ → m < Γ₀ →
      ∃ β, z < β ∧ β < Γ₀ ∧ (ω:O)^β=β ∧ m < muVal R β) :
    muVal R (Γ₀:O) = Wilken2021.muBase 1 Γ₀ := by
  have ab := RnGammaZero.gamma0_lt_canonicalAnswer
  have ep := RnGammaZero.omega0_opow_gamma0
  have H : (Γ₀:O)<muVal R Γ₀ := by
    by_contra! small
    have strict := small.lt_of_ne (epsilon_mu_ne_base hR ab ep)
    exact not_cofinally_beaten_mu hR ab ep small
      (fun z za=>D z (muVal R Γ₀) za strict)
  rw [Wilken2021.muBase,Wilken2021.baseΩ_one,DotWilkenHeightGammaMu.gamma0_wilken_mu]
  exact (native_Gamma_wall_and_mu_of_self_exceeding hR H).2

end LogicUnity.CrossRepo.DotWilkenBridgeCofinalDonors
