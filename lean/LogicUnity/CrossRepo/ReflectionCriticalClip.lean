import LogicUnity.CrossRepo.ReflectionFirstTwoHeadInteraction
import LogicUnity.CrossRepo.ReflectionMultipleHeadLandmark

/-! Any genuinely moving high cap map clips to a four-pin balanced
row at the first moved point and its successor. This turns the
first conflict bound into a fixed initial segment, without
first-order names for each earlier ordinal. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CriticalClip

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open FirstTwoHeadInteraction (isPred pred_realize)
open MultipleHeadLandmark (first_move_strictly_after_conflict)
open CountableNativeCuts (MultipleHeads)
open WaveBoundary
abbrev O := Ordinal.{0}

theorem predecessor_iff {e : O} {x y : Point e} :
    (x<y ∧ ∀ z : Point e, z<y → z≤x) ↔ x.val+1=y.val := by
  constructor
  · rintro ⟨xy,upper⟩
    have l : x.val+1≤y.val := add_one_le_iff.mpr (show x.val<y.val from xy)
    by_contra! ne
    have lt := lt_of_le_of_ne l ne
    have nx := upper ⟨x.val+1,l.trans y.prop⟩ lt
    exact (not_le_of_gt (lt_add_one x.val)) (show x.val+1≤x.val from nx)
  · intro eq
    refine ⟨show x.val<y.val from (lt_add_one _).trans_eq eq,?_⟩
    intro z zy
    change z.val≤x.val
    exact lt_add_one_iff.mp ((show z.val<y.val from zy).trans_le eq.ge)

theorem successor_map {e c : O} {high : Bool} (f : Map Fact e c high)
    {x y : Point e} (h : x.val+1=y.val) :
    (f.fn x).val+1=(f.fn y).val := by
  letI : language.Structure (Point e) := structureOf (view Fact e high)
  letI : language.Structure (Point c) := structureOf (view Fact c high)
  let p : Bool → Point e := fun i => if i then y else x
  have m := f.map_formula isPred p
  have eq : f.fn ∘ p=(fun i : Bool => if i then f.fn y else f.fn x) := by
    funext i; cases i <;> rfl
  change isPred.Realize (f.fn ∘ p) ↔ isPred.Realize p at m
  rw [eq] at m
  change isPred.Realize (fun i => if i then f.fn y else f.fn x) ↔
    isPred.Realize (fun i => if i then y else x) at m
  rw [pred_realize,pred_realize,predecessor_iff,predecessor_iff] at m
  exact m.mpr h

theorem critical_limit {e c a : O} {high : Bool} (ae : a<e)
    (f : Map Fact e c high)
    (fix : ∀ x : Point e, x.val<a → (f.fn x).val=x.val)
    (move : a<(f.fn ⟨a,ae.le⟩).val) :
    IsSuccLimit a ∧ IsSuccLimit (f.fn ⟨a,ae.le⟩).val := by
  have ap : 0<a := by
    by_contra! z
    have a0 := le_antisymm z zero_le
    subst a
    exact (lt_irrefl _) (by simpa only [zero_fixed f] using move)
  have pre : ∀ z<a, z+1<a := by
    intro z za
    have za1 := add_one_le_iff.mpr za
    by_contra! zz
    let Z : Point e := ⟨z,za.le.trans ae.le⟩
    let A : Point e := ⟨a,ae.le⟩
    have hh : Z.val+1=A.val := le_antisymm za1 zz
    have tr := successor_map f hh
    rw [fix Z za] at tr
    exact (ne_of_lt move) (hh.symm.trans tr)
  have al : IsSuccLimit a := by
    apply isSuccLimit_iff_of_orderBot.mpr
    refine ⟨?_,isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    · exact ne_of_gt ap
    · intro z za
      simpa only [succ_eq_add_one] using pre z za
  letI : language.Structure (Point e) := structureOf (view Fact e high)
  letI : language.Structure (Point c) := structureOf (view Fact c high)
  let A : Point e := ⟨a,ae.le⟩
  have im : IsSuccLimit (f.fn A).val := by
    apply isSuccLimit_iff_of_orderBot.mpr
    refine ⟨ne_of_gt (ap.trans move),isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    intro z zc
    rw [succ_eq_add_one]
    have p : ¬ Holds FirstTwoHeadInteraction.hasPred (Empty.elim : Empty → Point e) A := by
      rw [FirstTwoHeadInteraction.hasPred_realize]
      rintro ⟨x,xa,max⟩
      have xl := pre x.val xa
      have contr := max ⟨x.val+1,xl.le.trans ae.le⟩ xl
      exact (not_le_of_gt (lt_add_one x.val)) contr
    have q := (map_test f FirstTwoHeadInteraction.hasPred A).not.mpr p
    by_contra! hi
    have eq : z+1=(f.fn A).val := le_antisymm (add_one_le_iff.mpr zc) hi
    apply q
    rw [FirstTwoHeadInteraction.hasPred_realize]
    refine ⟨⟨z,zc.le.trans (f.fn A).prop⟩,zc,?_⟩
    intro y yl
    change y.val≤z
    exact lt_add_one_iff.mp ((show y.val<(f.fn A).val from yl).trans_le eq.ge)
  exact ⟨al,im⟩

theorem balanced_clip {e c a : O} (ae : a<e)
    (f : Map Fact e c true)
    (fix : ∀ x : Point e, x.val<a → (f.fn x).val=x.val)
    (move : a<(f.fn ⟨a,ae.le⟩).val) :
    ∃ b, b=(f.fn ⟨a,ae.le⟩).val ∧ a+1<b ∧ Fact [a,a+1,b,b+1] 2 := by
  let a0 : Point e := ⟨a,ae.le⟩
  let a1 : Point e := ⟨a+1,add_one_le_iff.mpr ae⟩
  let b := (f.fn a0).val
  have lb := (critical_limit ae f fix move).2
  have gap : a+1<b := by
    have lt := lb.isSuccPrelimit.succ_lt move
    simpa only [succ_eq_add_one] using lt
  have bb : b+1=(f.fn a1).val := successor_map f (show a0.val+1=a1.val from rfl)
  let g := Clipping.restrictView f a1 true
  have cm : a1.val<(f.fn a1).val := gap.trans (lt_add_one _ |>.trans_eq bb)
  have last : ([a,a+1,b,(f.fn a1).val] : List O).getLast?=some (f.fn a1).val := rfl
  have w : Fact [a,a+1,b,(f.fn a1).val] 2 := by
    apply (fact_iff_candidate last).mpr
    change candidate Fact _ _ 2 true
    refine ⟨⟨by simp [lt_add_one a,gap,bb.symm, (lt_add_one a).trans gap,((lt_add_one a).trans gap).le],by decide,by simp⟩,
      by simp,a,a+1,rfl,rfl,cm,g,⟨?_,?_,?_⟩⟩
    · intro x h
      change (g.fn x).val=x.val
      rw [Clipping.restrictView_apply]
      exact fix (Clipping.liftPoint a1 x) h
    · intro i x y hx hy
      have ix := (List.getElem?_eq_some_iff.mp hy).1
      have ii : i<2 := by simp only [List.length_cons,List.length_nil] at ix; omega
      interval_cases i
      · have ex : x.val=a := (Option.some.inj hx).symm
        have ey : b=y := Option.some.inj hy
        have h : Clipping.liftPoint a1 x=a0 := Subtype.ext ex
        change (g.fn x).val=y
        rw [Clipping.restrictView_apply,h,←ey]
      · have ex : x.val=a+1 := (Option.some.inj hx).symm
        have ey : (f.fn a1).val=y := Option.some.inj hy
        have h : Clipping.liftPoint a1 x=a1 := Subtype.ext ex
        change (g.fn x).val=y
        rw [Clipping.restrictView_apply,h,←ey]
    · change (g.fn ⟨a1.val,(show a1.val≤a1.val from le_rfl)⟩).val=(f.fn a1).val
      rw [Clipping.restrictView_apply]
      rfl
  exact ⟨b,rfl,gap,bb.symm ▸ w⟩

theorem fixes_through_first_conflict {e c γ : O}
    (yes : MultipleHeads γ) (no : ∀ z<γ, ¬MultipleHeads z)
    (f : Map Fact e c true) :
    ∀ x : Point e, x.val<e → x.val≤γ → (f.fn x).val=x.val := by
  intro x xe xg
  by_contra! moved
  let Bad : Set O := {a | ∃ ae : a<e, (f.fn ⟨a,ae.le⟩).val≠a}
  obtain ⟨a,⟨ae,am⟩,least⟩ := (wellFounded_lt (α:=O)).has_min Bad ⟨x.val,xe,moved⟩
  have ag : a≤γ := by
    by_contra! ga
    exact least x.val ⟨xe,moved⟩ (xg.trans_lt ga)
  have fix (t : Point e) (ta : t.val<a) : (f.fn t).val=t.val := by
    by_contra! neq
    exact least t.val ⟨ta.trans ae,neq⟩ ta
  have shift : a<(f.fn ⟨a,ae.le⟩).val :=
    lt_of_le_of_ne (LimitSource.point_le_image f _) (Ne.symm am)
  obtain ⟨b,_,_,row⟩ := balanced_clip ae f fix shift
  have bound := first_move_strictly_after_conflict yes no row rfl rfl
    (show 2+1<([a,a+1,b,b+1]:List O).length by simp)
  exact (not_lt_of_ge ag) bound

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CriticalClip

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CriticalClip.balanced_clip
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CriticalClip.fixes_through_first_conflict
