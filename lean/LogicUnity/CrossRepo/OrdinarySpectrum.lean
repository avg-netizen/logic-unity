import LogicUnity.CrossRepo.CompressAtLimit
import LogicUnity.CrossRepo.BoundedImage

/-! The first proper second-row pair can be specified using only
finite extension tests in the ordinary additive one-row language. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {a b x y : O}

theorem first_pair_witness_cut (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    witnessedBelow R b ∩ Set.Iio a = Set.Iio firstIncomingLimit :=
  witnessedBelow_inter_Iio hR P (first_pair_unique_through_target hR P)
    (compress_first_pair hR P)

theorem first_pair_witness_support (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) (hx : x ∈ witnessedBelow R b)
    {i : EpsilonAtom} (hi : i ∈ (EpsTerm.code x).support) (ia : i.val < a) :
    i.val < firstIncomingLimit :=
  witnessedBelow_support_avoids_gap hR P (first_pair_unique_through_target hR P)
    (compress_first_pair hR P) hx hi ia

private theorem agree_iff (hR : presents (· ≤ 2) true R) (P : FirstStrictPair R 2 a b)
    {n : ℕ} {v w : ℕ → O} (hv : ∀ i<n,v i<b) (hw : ∀ i<n,w i<b) :
    AgreeMatrices R 2 true n v w ↔ AgreeMatrices Q 1 true n v w := by
  have low : ∀ j ≤ 1, ∀ x < b, ∀ y < b, R j x y ↔ Q j x y := by
    intro j hj x _ y hy
    interval_cases j
    · exact (hR.1 _ _).trans (hQ.1 _ _).symm
    · exact additive_agreement_to_target hR P y hy.le x
  have high : ∀ j, 1 < j → j ≤ 2 → ∀ x < b, ∀ y < b, R j x y ↔ x=y := by
    intro j lo hi x _ y yb
    have : j=2 := by omega
    subst j
    refine ⟨fun e=>?_,fun eq=>eq ▸ row_reflexive hR (by decide : 0<2) le_rfl _⟩
    exact (presented_row_le hR le_rfl e).eq_or_lt.resolve_right
      (fun lt=>yb.not_ge (P.2.2 _ _ lt e).2)
  have allow : ∀ j ≤ 1, j ≤ 2 ↔ j ≤ 1 := by intros; omega
  constructor
  · intro H p hp
    have eq := eraseAbove_eval (additive:=true) (fun j hj=>(allow j hj).symm)
      (fun j hj x hx y hy=>(low j hj x hx y hy).symm)
      (fun j hj hJ=>False.elim (hj.not_ge hJ)) p hp
    exact (eq v hv).trans ((H _ (eraseAbove_scope _ _ hp)).trans (eq w hw).symm)
  · intro H p hp
    have eq := eraseAbove_eval (additive:=true) allow low high p hp
    exact (eq v hv).trans ((H _ (eraseAbove_scope _ _ hp)).trans (eq w hw).symm)

/-- Both blocks are sampled strictly below the target. The second predicate
therefore contributes only equality, even at the first proper target. -/
theorem ordinary_spectrum_through_target (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) (xy : x≤y) (yb : y≤b) :
    Rewitness₂ R 2 true x y ↔ Rewitness₂ (canon (· ≤ 1) true) 1 true x y := by
  have eq (n m l : ℕ) (v : ℕ→O) (w : Fin m→O) (hv : ∀ i<n,v i<x) (hw : ∀ j,w j<y)
      (f : Fin m→O) (hf : ∀ j,f j<x) (u : Fin l→O) (hu : ∀ j,u j<x)
      (g : Fin l→O) (hg : ∀ j,g j<y) :=
    agree_iff hR P
      (push_below (push_below (fun i hi=>(hv i hi).trans_le (xy.trans yb))
        (fun j=>(hf j).trans_le (xy.trans yb))) (fun j=>(hu j).trans_le (xy.trans yb)))
      (push_below (push_below (fun i hi=>(hv i hi).trans_le (xy.trans yb))
        (fun j=>(hw j).trans_le yb)) (fun j=>(hg j).trans_le yb))
  constructor
  · intro H n m l v w hv hw
    obtain ⟨f,hf,F⟩ := H n m l v w hv hw
    refine ⟨f,hf,fun u hu=>?_⟩
    obtain ⟨g,hg,G⟩ := F u hu
    exact ⟨g,hg,(eq n m l v w hv hw f hf u hu g hg).mp G⟩
  · intro H n m l v w hv hw
    obtain ⟨f,hf,F⟩ := H n m l v w hv hw
    refine ⟨f,hf,fun u hu=>?_⟩
    obtain ⟨g,hg,G⟩ := F u hu
    exact ⟨g,hg,(eq n m l v w hv hw f hf u hu g hg).mpr G⟩

private theorem reach_of_spectrum (xy : x≤y) (H : Rewitness₂ Q 1 true x y) :
    Q 1 x y := by
  apply (rowOne_iff_rewitness hQ le_rfl x y).mpr
  refine ⟨xy,?_⟩
  intro n m v w hv hw
  obtain ⟨f,hf,F⟩ := H n m 0 v w hv hw
  obtain ⟨g,_,G⟩ := F Fin.elim0 (fun i=>i.elim0)
  have nil (z : Fin 0 → O) (s : ℕ→O) : push 0 z s=s := by
    funext i
    simp [push]
  rw [nil,nil,zero_add] at G
  exact ⟨f,hf,fun p hp=>(G p hp).symm⟩

/-- A response above the intermediate cut can be replaced by one below
it, since the first tuple is already below that cut. -/
theorem ordinary_spectrum_truncate {c : O} (xy : x≤y) (yc : Q 1 y c)
    (H : Rewitness₂ Q 1 true x c) : Rewitness₂ Q 1 true x y := by
  intro n m l v w hv hw
  obtain ⟨f,hf,F⟩ := H n m l v w hv (fun i=>(hw i).trans_le (presented_row_le hQ le_rfl yc))
  refine ⟨f,hf,fun u hu=>?_⟩
  obtain ⟨g,hg,G⟩ := F u hu
  obtain ⟨t,ht,T⟩ := rewitness_of_present_row hQ Nat.one_pos le_rfl yc
    (m+n) l (push m w v) g (push_below (fun i hi=>(hv i hi).trans_le xy) hw) hg
  exact ⟨t,ht,fun p hp=>(G p hp).trans (T p hp)⟩

/-- No index, endpoint or predicate from the two-row presentation occurs
in the defining set on the right of the least-pair calculation. -/
theorem first_pair_ordinary_least (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    IsLeast {p : O × O | p.1 < p.2 ∧ Rewitness₂ (canon (· ≤ 1) true) 1 true p.1 p.2}
      (a,b) := by
  refine ⟨⟨P.1,(ordinary_spectrum_through_target hR P P.1.le le_rfl).mp
    (rewitness₂_of_present_row hR le_rfl le_rfl P.2.1)⟩,?_⟩
  rintro ⟨x,y⟩ ⟨xy,H⟩
  change x<y at xy
  change Rewitness₂ Q 1 true x y at H
  have small {z : O} (xz : x<z) (zb : z≤b) (K : Rewitness₂ Q 1 true x z) :
      a≤x ∧ b≤z :=
    P.2.2 x z xz ((rowTwo_iff_extension_spectrum hR le_rfl x z).mpr
      ⟨(additive_agreement_to_target hR P z zb x).mpr (reach_of_spectrum xz.le K),
        (ordinary_spectrum_through_target hR P xz.le zb).mpr K⟩)
  rcases le_total y b with yb|by'
  · exact small xy yb H
  rcases lt_or_ge x b with xb|bx
  · have ub : b ∈ unboundedRowOne Q :=
      iv6_all_levels_eq_unbounded hQ ▸ first_additive_target_in_intersection hR P
    exact ⟨(small xb le_rfl (ordinary_spectrum_truncate xb.le (ub y by') H)).1,by'⟩
  exact ⟨P.1.le.trans bx,by'⟩

/-- The extension spectra use unrestricted ordinal tuples. Only the first
block of witnesses and the original parameters are cut off. -/
def GlobalExtensionTest (x y : O) : Prop :=
  ∀ (n m l : ℕ) (v : ℕ → O) (w : Fin m → O), (∀ i<n,v i<x) → (∀ j,w j<y) →
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ u : Fin l → O, ∃ g : Fin l → O,
        AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v))

private theorem global_reply {x : O} (ux : x∈unboundedRowOne Q)
    {n m : ℕ} {v : ℕ→O} (hv : ∀ i<n,v i<x) (w : Fin m→O) :
    ∃ f : Fin m→O, (∀ j,f j<x) ∧ AgreeMatrices Q 1 true (m+n) (push m w v) (push m f v) := by
  let z := succ (max x (Finset.univ.sup w))
  have xz : x≤z := (le_max_left _ _).trans (le_succ _)
  exact rewitness_of_present_row hQ Nat.one_pos le_rfl (ux z xz) n m v w hv
    (fun i=>lt_succ_of_le ((Finset.le_sup (f:=w) (Finset.mem_univ i)).trans (le_max_right _ _)))

theorem global_extension_test_iff (xy : x≤y) (X : x∈allEpsLevels (canon (· ≤ 1) true))
    (Y : y∈allEpsLevels (canon (· ≤ 1) true)) :
    GlobalExtensionTest x y ↔ Rewitness₂ (canon (· ≤ 1) true) 1 true x y := by
  have ux : x∈unboundedRowOne Q := iv6_all_levels_eq_unbounded hQ ▸ X
  have uy : y∈unboundedRowOne Q := iv6_all_levels_eq_unbounded hQ ▸ Y
  constructor
  · intro H n m l v w hv hw
    obtain ⟨f,hf,F⟩ := H n m l v w hv hw
    refine ⟨f,hf,fun u _=>?_⟩
    obtain ⟨g,G⟩ := F u
    obtain ⟨s,hs,A⟩ := global_reply uy (push_below (fun i hi=>(hv i hi).trans_le xy) hw) g
    exact ⟨s,hs,fun p hp=>(G p hp).trans (A p hp)⟩
  · intro H n m l v w hv hw
    obtain ⟨f,hf,F⟩ := H n m l v w hv hw
    refine ⟨f,hf,fun u=>?_⟩
    obtain ⟨s,hs,A⟩ := global_reply ux (push_below hv hf) u
    obtain ⟨g,_,G⟩ := F s hs
    exact ⟨g,fun p hp=>(A p hp).trans (G p hp)⟩

/-- A test using ordinary additive rows alone, with both bounds fixed
independently of the simultaneous second row. -/
theorem first_source_eq_limit_iff (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    a = firstIncomingLimit ↔ GlobalExtensionTest firstIncomingLimit
      (enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ ω)) := by
  let J := allEpsLevels Q
  have ub : ¬ BddAbove J := by
    rintro ⟨p,hp⟩
    obtain ⟨x,px,hx⟩ := iv6_intersection_unbounded hQ le_rfl p
    exact px.not_ge (hp hx)
  have E : firstIncomingLimit = enumOrd J ω := firstIncomingLimit_eq_enumOrd
  have L := E.trans_lt (enumOrd_strictMono ub (lt_succ ω))
  rw [global_extension_test_iff L.le firstIncomingLimit_mem (enumOrd_mem ub _)]
  have least := first_pair_ordinary_least hR P
  constructor
  · intro eq
    obtain ⟨i,hi,bi⟩ := first_additive_pair_enumOrd hR P
    have idx : i = (ω:O) := (enumOrd_strictMono ub).injective (hi.trans (eq.trans E))
    subst i
    rw [bi,←eq]
    exact least.1.2
  · intro H
    exact le_antisymm (least.2 (show (firstIncomingLimit,enumOrd J (succ ω)) ∈
      {p : O × O | p.1 < p.2 ∧ Rewitness₂ Q 1 true p.1 p.2} from ⟨L,H⟩)).1
      (first_additive_target_bounds hR P).1

theorem limit_witness_iff_first_source (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    firstIncomingLimit ∈ witnessedBelow R b ↔ a = firstIncomingLimit := by
  constructor
  · intro h
    refine ((first_additive_target_bounds hR P).1.eq_or_lt.resolve_right (fun lt=>?_)).symm
    have bad : firstIncomingLimit ∈ witnessedBelow R b ∩ Set.Iio a := ⟨h,lt⟩
    rw [first_pair_witness_cut hR P] at bad
    exact lt_irrefl firstIncomingLimit bad
  · intro eq
    obtain ⟨m,d,f,H,B,mem,_⟩ := first_pair_joint_witness hR P ∅ (by simp)
    rw [←eq]
    exact ⟨m,d,f,H,B,mem⟩
end LogicUnity.CrossRepo
