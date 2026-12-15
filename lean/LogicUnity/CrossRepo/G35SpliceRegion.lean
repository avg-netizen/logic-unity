import LogicUnity.CrossRepo.ReflectionTwoScaleExact
import LogicUnity.CrossRepo.ReflectionCriticalClip

/-! G35 limit splices inside the exactly classified two-scale region.

Closed-clip form. Every high elementary map between closed clips that
fixes below `a` and moves the interior point `a` sends it at or beyond
`edge = ω^(ω·3)+cutoff+cutoff`, whatever its target cap. Hence no member
of a coherent family with an interior first moved point, no overlapping
limit map and no suitable row has its shared pin below `edge`.

Also: the step-one cap colours `S^e_k` are empty at every cap
`e ≤ ω^(ω·3)`, so there the expanded open diagram is the plain one and
the high and low closed views coincide. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.G35SpliceRegion

open Ordinal Order
open TransfiniteWaveInduction (rho cutoff)
open TwoScaleCore (G)
open TwoScaleExact (exact_two_scale nonterminal_above_two_scale scale_bound)

abbrev O := Ordinal.{0}

/-- Upper end of the checked no-go: the classified cut plus two cutoff gaps. -/
noncomputable abbrev edge : O := ω^(((ω:O)+ω)+ω)+cutoff+cutoff

/-- A high closed map that fixes below `a` and moves the interior point
`a` has first image at or beyond `edge`. The target cap is unrestricted. -/
theorem moving_first_image_above {e c a : O} {high : Bool} (hh : high=true) (ae : a<e)
    (f : Map Fact e c high)
    (fixed : ∀ x : Point e, x.val<a → (f.fn x).val=x.val)
    (move : a<(f.fn ⟨a,ae.le⟩).val) : edge ≤ (f.fn ⟨a,ae.le⟩).val := by
  subst hh
  obtain ⟨b,eq,_,row⟩ := CriticalClip.balanced_clip ae f fixed move
  have h := nonterminal_above_two_scale row (c:=b+1) rfl
    (show 2+1<([a,a+1,b,b+1]:List O).length by simp)
  rw [← eq]
  exact lt_add_one_iff.mp h

/-- The G35 overlap (first image equal to the source cap) needs its
shared pin at or beyond `edge`. -/
theorem overlap_cap_above {e c a : O} {high : Bool} (hh : high=true) (ae : a<e)
    (f : Map Fact e c high)
    (fixed : ∀ x : Point e, x.val<a → (f.fn x).val=x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val=e) : edge ≤ e := by
  have h := moving_first_image_above hh ae f fixed (hit.symm ▸ ae)
  rwa [hit] at h

/-- Every suitable row has its roof strictly beyond `edge`. -/
theorem suitable_roof_above {xs : List O} {l : ℕ} {c : O} (fact : Fact xs l)
    (last : xs.getLast?=some c) (sz : xs.length=2*l+1) (l2 : 2≤l) : edge < c :=
  nonterminal_above_two_scale fact last (by omega)

/-- Every suitable row has its middle (shared) pin at or beyond `edge`. -/
theorem suitable_middle_above {xs : List O} {l : ℕ} (fact : Fact xs l)
    (sz : xs.length=2*l+1) (l2 : 2≤l) :
    ∃ e, xs[l]? = some e ∧ edge ≤ e := by
  obtain ⟨c,last⟩ : ∃ c, xs.getLast? = some c := by
    cases eq : xs.getLast? with
    | some c => exact ⟨c,rfl⟩
    | none => simp [List.getLast?_eq_none_iff.mp eq] at sz
  obtain ⟨⟨sorted,pos,fit⟩,_,a,e,first,cut,ec,f,pins⟩ :=
    (fact_iff_candidate last).1 fact
  have il : xs.length-1-l=l := by omega
  rw [il] at cut
  have af : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have i0 : 0 < xs.length := (List.getElem?_eq_some_iff.mp af).1
  have a0 : xs[0] = a := (List.getElem?_eq_some_iff.mp af).2
  have el : xs[l] = e := (List.getElem?_eq_some_iff.mp cut).2
  have ae : a < e := by
    rw [←a0,←el]
    exact List.pairwise_iff_getElem.mp sorted 0 l i0 fit pos
  have hit := pins.row 0 ⟨a,ae.le⟩ e af (by simpa using cut)
  exact ⟨e,cut,overlap_cap_above (bne_iff_ne.mpr (by omega)) ae f pins.fixed hit⟩

/-- The step-one cap colours are empty at every classified cap:
`S^e_k(x̄) ⟺ Fact [x̄,e] 1` never holds for `e ≤ ω^(ω·3)`. -/
theorem cap_colors_empty {e : O} (he : e ≤ G rho) (xs : List O)
    (last : xs.getLast?=some e) : ¬ Fact xs 1 := by
  intro f
  obtain ⟨_,_,two,_⟩ := (exact_two_scale e he xs 1 last).mp f
  omega

theorem cap_colors_empty' {e : O} (he : e ≤ ω^(((ω:O)+ω)+ω)) (xs : List O)
    (last : xs.getLast?=some e) : ¬ Fact xs 1 :=
  cap_colors_empty (scale_bound ▸ he) xs last

theorem no_step_one_inside {xs : List O} (inside : ∀ x∈xs, x ≤ G rho) : ¬ Fact xs 1 := by
  intro f
  cases h : xs.getLast? with
  | none =>
    unfold Fact at f
    simp [h] at f
  | some c => exact cap_colors_empty (inside c (List.mem_of_getLast? h)) xs h f

/-- At a classified cap the high closed view is the low closed view:
the expanded open diagram carries no extra information. -/
theorem views_agree {e : O} (he : e ≤ G rho) : view Fact e true = view Fact e false := by
  funext xs l
  apply propext
  unfold view
  apply and_congr_right
  intro f
  constructor
  · rintro (h|⟨_,rfl⟩)
    · exact Or.inl h
    · refine (no_step_one_inside (fun x hx => ?_) f).elim
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      exact w.prop.trans he
  · rintro (h|⟨h,_⟩)
    · exact Or.inl h
    · exact Bool.noConfusion h

#print axioms moving_first_image_above
#print axioms overlap_cap_above
#print axioms suitable_roof_above
#print axioms suitable_middle_above
#print axioms cap_colors_empty
#print axioms cap_colors_empty'
#print axioms views_agree

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.G35SpliceRegion
