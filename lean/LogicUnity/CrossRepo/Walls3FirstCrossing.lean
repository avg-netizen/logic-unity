import LogicUnity.CrossRepo.Walls3CoverRepair
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking

/-!
# The first crossing above a fixed source

The minima below are in the ambient ordinals. They need not be members
of the original finite diagram.
-/
namespace LogicUnity.CrossRepo.Walls3FirstCrossing

open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open RnSigmaBackAndForth Walls3CoverRepair Walls3IsominimalCore
open Walls3IsoCoreDownwardCofinal Walls3GlobalBoundBarrier Walls3PointwiseLeastIso

private abbrev O := Ordinal.{0}
variable {R : Rows} {a b w c z : O}

def Cross (R : Rows) (a z : O) : Prop :=
  ∃ w c, a < w ∧ w < c ∧ c < z ∧ ¬ R 3 a w ∧ R 3 a c ∧ R 2 w z

def CofinalTargets (R : Rows) (a u : O) : Prop :=
  ∀ d < u, ∃ t, d < t ∧ t < u ∧ R 3 a t

structure First (R : Rows) (a p w c z : O) : Prop where
  endpoint : IsLeast {v | Cross R a v} z
  middle : IsLeast {t | w < t ∧ R 3 a t} c
  order : a ≤ p ∧ p < w ∧ w < c ∧ c < z
  before : R 3 a p
  miss : ¬ R 3 a w
  pred₂ : IsGreatest {t | t < w ∧ R 2 t w} p
  next₂ : IsGreatest {t | t < z ∧ R 2 t z} w
  next₁ : IsGreatest {t | t < z ∧ R 1 t z} w
  noThird : ∀ t < z, ¬ R 3 t z
  left : CofinalTargets R a w
  right : CofinalTargets R a z
  gap : ∃ d < w, ∀ t, d < t → t < w → R 1 t w → ¬ R 3 a t

variable (h : presents (· ≤ 3) false R)
include h

private theorem cofinal (aw : a < w) (wc : w < c) (cz : c < z)
    (ac : R 3 a c) (wz : R 2 w z) :
    CofinalTargets R a w ∧ CofinalTargets R a z := by
  have hx : ∀ x ∈ ({a} : Finset O), x < w := by simpa
  have hy : ∀ x ∈ ({c} : Finset O), w ≤ x ∧ x < z := by simpa using And.intro wc.le cz
  constructor
  · intro d hd
    obtain ⟨Z,f,lo,fix,iso,_⟩ := wilken_lemma_21_12_part2 h (by decide) (by decide)
      (N := 3) (fun _ l => l) (wc.trans cz) wz _ _ hx hy d hd
    obtain ⟨t,mt,e⟩ := iso.surj c (by simp)
    have m := (Finset.mem_union.mp mt).resolve_left fun u =>
      (aw.trans wc).ne ((Finset.mem_singleton.mp u).symm.trans ((fix t u).symm.trans e))
    exact ⟨t,(lo t m).1,(lo t m).2,(iso.row_iff 3 le_rfl a (by simp) t mt).mpr
      (by rw [fix a (by simp), e]; exact ac)⟩
  · intro d hd
    obtain ⟨Z,f,lo,fix,iso⟩ := wilken_lemma_21_12_part1 h (by decide) (by decide)
      (N := 3) (fun _ l => l) (wc.trans cz) wz _ _ hx hy d hd
    have fa := fix a (by simp)
    have m := (Finset.mem_union.mp (iso.maps c (by simp))).resolve_left fun u =>
      (aw.trans wc).ne (iso.injOn (by simp) (by simp) (fa.trans (Finset.mem_singleton.mp u).symm))
    have r := (iso.row_iff 3 le_rfl a (by simp) c (by simp)).mp ac
    rw [fa] at r
    exact ⟨_,(lo _ m).1,(lo _ m).2,r⟩

/-- Above w, a first-row predecessor either ends the crossing earlier
or pulls the first third-row target back over the fixed pair a,w. -/
private theorem lastOne (aw : a < w) (wc : w < c) (cz : c < z) (miss : ¬ R 3 a w)
    (ac : R 3 a c) (wz : R 2 w z) (first : ∀ u < z, ¬ Cross R a u)
    (least : ∀ t, w < t → R 3 a t → c ≤ t) :
    IsGreatest {t | t < z ∧ R 1 t z} w := by
  refine ⟨⟨wc.trans cz,presented_row_down h (by decide) (by decide) (by decide) wz⟩,?_⟩
  intro u hu
  by_contra! wu
  rcases lt_or_ge c u with cu|uc
  · exact first u hu.1 ⟨w,c,aw,wc,cu,miss,ac,R3FirstLaws.row_succ_respects h one_pos
      (by decide) (by decide) wu.le wz hu.2⟩
  have bf := ((row1_iff_BFDown1 h (by decide) (N := 3) (fun _ l => l)).mp hu.2).2
    {a,w} (by simp [wu,aw.trans wu])
  rw [BFDown] at bf
  obtain ⟨Z,f,sub,bd,fix,iso⟩ := bf.2 {a,w,c} (by simp) (by simp [aw.trans (wc.trans cz),wc.trans cz,cz])
  rw [BFUp] at iso
  obtain ⟨t,mt,e⟩ := iso.surj c (by simp)
  have wt := (iso.lt_iff (sub (show w ∈ ({a,w} : Finset O) by simp)) mt).mpr
    (by rw [fix w (by simp),e]; exact wc)
  have at3 := (iso.row_iff 3 le_rfl a (sub (by simp)) t mt).mpr
    (by rw [fix a (by simp),e]; exact ac)
  exact (bd t mt).not_ge (uc.trans (least _ wt at3))

theorem normalize (ex : Cross R a b) :
    ∃ p w c z, z ≤ b ∧ First R a p w c z := by
  let S : Set O := {v | Cross R a v}
  have sn : S.Nonempty := ⟨b,ex⟩
  let z := Ordinal.lt_wf.min S sn
  have mz : IsLeast S z := ⟨Ordinal.lt_wf.min_mem S sn,
    fun _ m => le_of_not_gt (Ordinal.lt_wf.not_lt_min S m)⟩
  have first : ∀ u < z, ¬ Cross R a u := fun _ l e => l.not_ge (mz.2 e)
  obtain ⟨w,t,aw,wt,tz,miss,at3,wz⟩ := mz.1
  let T : Set O := {v | w < v ∧ R 3 a v}
  have tn : T.Nonempty := ⟨t,wt,at3⟩
  let c := Ordinal.lt_wf.min T tn
  have mc : IsLeast T c := ⟨Ordinal.lt_wf.min_mem T tn,
    fun _ m => le_of_not_gt (Ordinal.lt_wf.not_lt_min T m)⟩
  obtain ⟨wc,ac⟩ := mc.1
  have cz := (mc.2 (show t ∈ T from ⟨wt,at3⟩)).trans_lt tz
  have one := lastOne h aw wc cz miss ac wz first (fun _ l r => mc.2 ⟨l,r⟩)
  obtain ⟨left,right⟩ := cofinal h aw wc cz ac wz
  have all : ∀ q, a ≤ q → q < w → R 2 q w → R 3 a q := by
    intro q aq qw r
    rcases aq.eq_or_lt with e|l
    · subst q
      exact RnHardWall.rows_refl_of_allowed h (by decide) le_rfl _
    by_contra no
    obtain ⟨u,qu,uw,au⟩ := left q qw
    exact first w (wc.trans cz) ⟨q,u,l,qu,uw,no,au,r⟩
  have gap := Walls3GeneralCofinalReflection.rowsK_gap_of_not_rowsK_tail h le_rfl le_rfl aw miss
  have aw2 : R 2 a w := R3FirstLaws.row_succ_respects h one_pos (by decide) (by decide) aw.le
    (presented_row_down h (by decide) le_rfl (by decide) ac)
    (rowOne_between h (by decide) wc.le cz.le one.1.2)
  obtain ⟨p,pred⟩ := RnCarlsonWilkenTracking.exists_greatest_rowTwo_pred h (by decide)
    (by decide) ⟨a,aw,aw2⟩ (by
      intro cof
      obtain ⟨d,dw,no⟩ := gap
      obtain ⟨q,l,qw,r⟩ := cof _ (max_lt dw aw)
      exact no q ((le_max_left _ _).trans_lt l) qw
        (presented_row_down h (by decide) (by decide) (by decide) r)
        (all q ((le_max_right _ _).trans l.le) qw r))
  have ap := pred.2 (show a ∈ {u | u < w ∧ R 2 u w} from ⟨aw,aw2⟩)
  refine ⟨p,w,c,z,mz.2 ex,mz,mc,⟨ap,pred.1.1,wc,cz⟩,all p ap pred.1.1 pred.1.2,miss,pred,
    ⟨⟨wc.trans cz,wz⟩,fun _ m => one.2 ⟨m.1,presented_row_down h (by decide) (by decide)
      (by decide) m.2⟩⟩,one,?_,left,right,gap⟩
  intro u uz r
  obtain ⟨q,l,qz,q1⟩ := R3FirstLaws.third_target_rowOne_cofinal h (by decide) (by decide)
    (by decide) uz r w (wc.trans cz)
  exact l.not_ge (one.2 ⟨qz,q1⟩)


/-- No first-row edge starting strictly above the fixed parameter crosses z. -/
theorem barrier {p : O} (F : First R a p w c z) :
    ∀ u, a < u → u ≤ z → ∀ v, z < v → ¬ R 1 u v := by
  intro u au uz v zv r
  have aw := F.order.1.trans_lt F.order.2.1
  obtain ⟨wc,cz⟩ := F.order.2.2
  have bf := ((row1_iff_BFDown1 h (by decide) (N := 3) (fun _ l => l)).mp r).2
    {a} (by simpa)
  rw [BFDown] at bf
  obtain ⟨Z,f,sub,bd,fix,iso⟩ := bf.2 {a,w,c,z} (by simp)
    (by simp [au.trans_le uz |>.trans zv, wc.trans (cz.trans zv),cz.trans zv,zv])
  rw [BFUp] at iso
  obtain ⟨i,mi,ei⟩ := iso.surj w (by simp)
  obtain ⟨j,mj,ej⟩ := iso.surj c (by simp)
  obtain ⟨k,mk,ek⟩ := iso.surj z (by simp)
  have ma : a ∈ Z := sub (by simp)
  have ea : f a = a := fix a (by simp)
  apply ((bd k mk).trans_le uz).not_ge
  apply F.endpoint.2
  refine ⟨i,j,(iso.lt_iff ma mi).mpr ?_,(iso.lt_iff mi mj).mpr ?_,(iso.lt_iff mj mk).mpr ?_,
    fun t => F.miss ?_,(iso.row_iff 3 le_rfl _ ma _ mj).mpr ?_,
    (iso.row_iff 2 (by decide) _ mi _ mk).mpr ?_⟩
  · rwa [ea,ei]
  · rwa [ei,ej]
  · rwa [ej,ek]
  · simpa only [ea,ei] using (iso.row_iff 3 le_rfl _ ma _ mi).mp t
  · rw [ea,ej]; exact F.middle.1.2
  · rw [ei,ek]; exact F.next₂.1.2

open Proofs.N27 RnGeneralKappaRecursion RnGeneralCoreHierarchy Walls3AbsorptionIsoReflection
open scoped Ordinal

omit h in
/-- The original source and the new endpoint both lie in the absorbed band. -/
theorem walls3_first_crossing (no : ¬ HardWallConverseN 3) :
    let T := canon (· ≤ 3) false
    ∃ H < coreBoundN 3, IsLeastNonPosWall T 3 H ∧
      ∃ Y : Finset O, SignedTopMinimal T 3 Y H ∧
        (∀ y ∈ Y, prevWallSup T H * ω ≤ y) ∧
        ∃ g, Minimal T 3 Y g ∧ (∀ y ∈ Y, g y < prevWallSup T H) ∧
          IsIsoOnN T 2 Y g ∧ ∃ a ∈ Y, ∃ b ∈ Y, T 3 (g a) (g b) ∧
            Interleaved T Y a b ∧ ∃ p w c z, z ≤ H ∧ First T a p w c z := by
  intro T
  have pres : presents (· ≤ 3) false T := presents_canon _ _
  obtain ⟨H,lt,bad,Y,top,lo,⟨g,m,bd⟩,ob⟩ := walls3_obstruction no
  obtain ⟨exact2,a,ha,b,hb,edge,inter⟩ :=
    ob g m ((bd H top.1).trans (leastNonPosWall_sup_lt pres (by decide) bad))
  refine ⟨H,lt,bad,Y,top,lo,g,m,bd,exact2,a,ha,b,hb,edge,inter,?_⟩
  obtain ⟨w,_,c,_,z,hz,ab,bw,wc,cz,_,_,ac,wz,_,_,miss,_⟩ := inter
  obtain ⟨p,i,j,k,le,F⟩ := normalize pres
    (show Cross T a z from ⟨w,c,ab.trans_le bw,wc,cz,miss,ac,wz⟩)
  exact ⟨p,i,j,k,le.trans (top.2.1 z hz),F⟩

end LogicUnity.CrossRepo.Walls3FirstCrossing

#print axioms LogicUnity.CrossRepo.Walls3FirstCrossing.normalize
#print axioms LogicUnity.CrossRepo.Walls3FirstCrossing.barrier
#print axioms LogicUnity.CrossRepo.Walls3FirstCrossing.walls3_first_crossing
