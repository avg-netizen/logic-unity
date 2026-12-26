-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgePowerCopy; 115 of 136 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenBridgeNativePairFold
import LogicUnity.CrossRepo.DotWilkenBridgePowerTerminal

/-! # DotWilkenBridgePowerCopy

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgePowerCopy:
`power_tail_succ_of_cofinal_copy`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgePowerCopy

open Classical Ordinal OriginalProblems.Patterns

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnKappaIndex (laws)

open RnSerialCalibration (rows2_rows1 rows_le)

open DotWilkenHeight DotWilkenBridgeBlockFold DotWilkenBridgeNativeCellFold

open DotWilkenBridgeNativePairFold DotWilkenBridgePowerTerminal

/-- Same-μ donors give a positive-copy successor step. The old
reach is used only for points strictly below the new endpoint. -/
theorem same_mu_power_tail_pull {R : Rows} (hR : presents (·≤2) false R) {α η j : O}
    (aA : α<A) (ae : (ω:O)^α=α) (p : 0<η) (μ : muVal R α=(ω:O)^η)
    (small : (ω:O)^η<α) (jk : j<kappaVal R α)
    (reach : powerTail R α η j≤lhVal α)
    (cof : ∀ z<α, ∃ β, z<β ∧ β<α ∧ (ω:O)^β=β ∧ muVal R β=(ω:O)^η ∧
      powerTail R β η j≤lhVal β) :
    nativePull R (kappaVal R α) (powerTail R α η j+1) (fun _ _=>True) := by
  intro X Y Xlt Yband
  obtain ⟨a1,ai⟩ := admissible_epsilon ae
  have ap := zero_lt_one.trans a1
  let K := kappaVal R α
  let J := powerTail R α η j
  have Yspan (y : O) (hy : y∈Y) : y≤J := (Order.lt_add_one_iff).1 (Yband y hy).2
  let H := {y : O // y∈Y}
  have P (x : H) : ∃ ξ q r : O, ξ≤(ω:O)^η ∧ r<K ∧
      address R α ξ q r=x.val ∧ x.val∈blockJBar R α ξ := by
    obtain ⟨ξ,ξμ,M⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1
      (show x.val∈RnCarlsonRecurrence.CompI R α from
        ⟨(Yband _ x.2).1,(Yspan _ x.2).trans reach⟩)
    let v := nuVal R α ξ
    let q := slot v K x.val
    let r := rem v K x.val
    have rm := rem_lt (x:=x.val) (v:=v) (zero_lt_one.trans (native_kappa_gt_one hR aA ae))
    exact ⟨ξ,q,r,μ ▸ ξμ,rm,slot_split (in_bar_lower M),M⟩
  choose ξ q r ξω rlt E Hmem using P
  let residue (x : O) : O := if h : x∈Y then r ⟨x,h⟩ else x
  let bound (x : O) : O := kIndex (residue x)
  have boundlt (x : O) (hx : x∈X∪Y) : bound x<α := by
    apply (lt_kappaVal_iff_kIndex_lt hR aA).1
    by_cases hy : x∈Y
    · simpa only [residue, dif_pos hy] using rlt ⟨x,hy⟩
    · have hX := (Finset.mem_union.1 hx).resolve_right hy
      simpa only [residue, dif_neg hy] using Xlt x hX
  let z := max ((ω:O)^η) ((X∪Y).sup bound)
  have zlt : z<α := max_lt small ((Finset.sup_lt_iff ap).2 boundlt)
  obtain ⟨β,zβ,βα,be,Mb,db⟩ := cof z zlt
  have bA := βα.trans aA
  have sb : (ω:O)^η<β := (le_max_left _ _).trans_lt zβ
  obtain ⟨b1,bi⟩ := admissible_epsilon be
  have bound_b (x : O) (hx : x∈X∪Y) : bound x<β :=
    ((Finset.le_sup (f:=bound) hx).trans (le_max_right _ _)).trans_lt zβ
  have rb (x : H) : r x<kappaVal R β := by
    apply (lt_kappaVal_iff_kIndex_lt hR bA).2
    simpa only [bound,residue,dif_pos x.2] using bound_b x.val (Finset.mem_union_right _ x.2)
  let F (x : H) : O := address R β (ξ x) (q x) (r x)
  have data (x : H) : q x<α ∧ q x<β ∧ F x∈blockJBar R β (ξ x) :=
    power_tail_rebase_address hR aA bA ae be p μ Mb small sb (ξω x) (rb x) jk
      ((E x).symm ▸ Hmem x) ((E x).symm ▸ Yspan _ x.2) db
  have Fcomp (x : H) : F x∈RnCarlsonRecurrence.CompI R β :=
    (mem_compI_iff_exists_blockJBar hR b1 bA bi).2 ⟨_,Mb.symm ▸ ξω x,(data x).2.2⟩
  have F_l (x : H) : kappaVal R β≤F x := (Fcomp x).1
  have F_u (x : H) : F x<K :=
    (Fcomp x).2.trans_lt (lhVal_lt_kappaVal_of_lt hR βα aA)
  have Fpair (x y : H) :
      (x.val<y.val ↔ F x<F y) ∧ (R 1 x.val y.val → R 1 (F x) (F y)) ∧
        (R 2 x.val y.val → R 2 (F x) (F y)) := by
    have H := fold_native_pair hR aA bA ae be (μ.symm ▸ ξω x) (μ.symm ▸ ξω y)
      (Mb.symm ▸ ξω x) (Mb.symm ▸ ξω y) (data x).1 (data x).2.1 (rlt x) (rlt y) (rb x) (rb y)
      ((E x).symm ▸ Hmem x) ((E y).symm ▸ Hmem y) (data x).2.2 (data y).2.2
    rwa [E x,E y] at H
  let G (x : O) : O := if h : x∈Y then F ⟨x,h⟩ else x
  have Glo (x : O) (hx : x∈X) : G x=x ∧ x<kappaVal R β := by
    have no : x∉Y := fun hy => (Xlt x hx).not_ge (Yband x hy).1
    refine ⟨dif_neg no,(lt_kappaVal_iff_kIndex_lt hR bA).2 ?_⟩
    simpa only [bound,residue,dif_neg no] using bound_b x (Finset.mem_union_left _ hx)
  have Ghi (x : O) (hy : x∈Y) : G x=F ⟨x,hy⟩ := dif_pos hy
  have Mα : RnKappaIndex.Min1 (R 1) K := (kappaVal_spec hR aA).1
  have no1 (x y : O) (hx : x∈X) (hy : y∈Y) : ¬R 1 x y :=
    fun h=>Mα x (Xlt x hx) ((laws hR).between h (Xlt x hx).le (Yband y hy).1)
  have gc : IsCovering R (X∪Y) G := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy xy
      rcases Finset.mem_union.1 hx with hx|hx <;> rcases Finset.mem_union.1 hy with hy|hy
      · simpa only [(Glo x hx).1,(Glo y hy).1] using xy
      · rw [(Glo x hx).1,Ghi _ hy]
        exact (Glo x hx).2.trans_le (F_l ⟨y,hy⟩)
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans xy.le)).elim
      · rw [Ghi _ hx,Ghi _ hy]
        exact (Fpair ⟨x,hx⟩ ⟨y,hy⟩).1.1 xy
    · intro x hx y hy row
      rcases Finset.mem_union.1 hx with hx|hx <;> rcases Finset.mem_union.1 hy with hy|hy
      · simpa only [(Glo x hx).1,(Glo y hy).1] using row
      · exact (no1 x y hx hy row).elim
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans ((laws hR).le row))).elim
      · rw [Ghi _ hx,Ghi _ hy]
        exact (Fpair ⟨x,hx⟩ ⟨y,hy⟩).2.1 row
    · intro x hx y hy row
      rcases Finset.mem_union.1 hx with hx|hx <;> rcases Finset.mem_union.1 hy with hy|hy
      · simpa only [(Glo x hx).1,(Glo y hy).1] using row
      · exact (no1 x y hx hy (rows2_rows1 hR row)).elim
      · exact ((Xlt y hy).not_ge ((Yband x hx).1.trans (rows_le hR (by decide) row))).elim
      · rw [Ghi _ hx,Ghi _ hy]
        exact (Fpair ⟨x,hx⟩ ⟨y,hy⟩).2.2 row
  refine ⟨G,⟨gc,fun x hx=>(Glo x hx).1⟩,?_,?_,fun _ _=>trivial⟩
  · intro x hx y hy
    rw [Ghi _ hy]
    exact (Glo x hx).2.trans_le (F_l ⟨y,hy⟩)
  · intro y hy
    rw [Ghi _ hy]
    exact F_u ⟨y,hy⟩

theorem power_tail_succ_of_cofinal_copy {R : Rows} (hR : presents (·≤2) false R) {α η j : O}
    (aA : α<A) (ae : (ω:O)^α=α) (p : 0<η) (μ : muVal R α=(ω:O)^η)
    (small : (ω:O)^η<α) (jk : j<kappaVal R α)
    (reach : powerTail R α η j≤lhVal α)
    (cof : ∀ z<α, ∃ β, z<β ∧ β<α ∧ (ω:O)^β=β ∧ muVal R β=(ω:O)^η ∧
      powerTail R β η j≤lhVal β)
    (bc : powerTail R α η j+1<coreBound) : R 1 (kappaVal R α) (powerTail R α η j+1) := by
  have le : kappaVal R α≤powerTail R α η j+1 :=
    (Ordinal.le_mul_left _ ((opow_pos η omega0_pos).trans_le le_self_add)).trans
      (show kappaVal R α*((ω:O)^η+η)≤kappaVal R α*((ω:O)^η+η)+j+1 from le_self_add.trans le_self_add)
  refine ((RnCoreConverse313.clauses hR bc _).1).2 ⟨le,?_⟩
  exact (DotWilkenHeightPure.pull_one_first le).1
    (nativePull_iff.1 (same_mu_power_tail_pull hR aA ae p μ small jk reach cof))

end LogicUnity.CrossRepo.DotWilkenBridgePowerCopy
