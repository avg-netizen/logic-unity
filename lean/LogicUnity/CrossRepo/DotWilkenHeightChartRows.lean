import LogicUnity.CrossRepo.DotWilkenHeightPullBack
import LogicUnity.CrossRepo.DotWilkenHeightPullForward
import LogicUnity.CrossRepo.DotWilkenHeightPure
import LogicUnity.CrossRepo.RnSignedCore313

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1 rel2 Pull proper_rel1_dvd)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnCarlson2016BasicLemmasDeferred (CoversFixed rows1_imp_rel1)
open RnSerialCalibration (rows_le)
open Alexander313.Carlson (coreBound FirstCondition LinkedCondition)

def nativePull (rows : Rows) (a b : O) (side : O → O → Prop) : Prop :=
  ∀ X Y : Finset O, (∀ x∈X,x<a) → (∀ y∈Y,a≤y ∧ y<b) →
    ∃ f : O→O, CoversFixed rows X Y f ∧
      (∀ x∈X,∀ y∈Y,x<f y) ∧ (∀ y∈Y,f y<a) ∧ ∀ y∈Y,side y (f y)

theorem nativePull_iff {rows : Rows} {a b : O} {side : O → O → Prop} :
    nativePull rows a b side ↔ Pull 1 (rows 1) (rows 2) a b side := by
  constructor
  · intro h X Y x y _
    obtain ⟨f,⟨hf,fx⟩,sep,bd,lk⟩ := h X Y x y
    exact ⟨f,DotWilkenHeightPure.cover_one.2
      ⟨hf.1,fun i hi j hj=>⟨hf.2.1 i hi j hj,hf.2.2 i hi j hj⟩,fx⟩,sep,bd,lk⟩
  · intro h X Y x y
    obtain ⟨f,hf,sep,bd,lk⟩ := h X Y x y (DotWilkenHeightPure.closed_one _)
    obtain ⟨m,rows,fx⟩ := DotWilkenHeightPure.cover_one.1 hf
    exact ⟨f,⟨⟨m,fun i hi j hj=>(rows i hi j hj).1,fun i hi j hj=>(rows i hi j hj).2⟩,fx⟩,sep,bd,lk⟩

theorem chart_first_column {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (bc : liftChart rows α (nuVal rows α ξ) b<coreBound)
    (H : BelowAgreement rows α (nuVal rows α ξ) b) :
    rel1 α a b ↔ rows 1 (liftChart rows α (nuVal rows α ξ) a)
      (liftChart rows α (nuVal rows α ξ) b) := by
  have L := (chart_strictMono (v:=nuVal rows α ξ) hR aa ep) ab
  constructor
  · intro r
    have P := (DotAnswerCoreWall.rel1_spec.1 r).2
    have P' : nativePull rows (liftChart rows α (nuVal rows α ξ) a)
        (liftChart rows α (nuVal rows α ξ) b) (fun _ _=>True) :=
      relative_pull_expands hR aa ep ξμ pa ab bJ H P (fun _ _ _ _ _ _ _ _ _ _=>trivial)
    exact ((RnCoreConverse313.clauses hR bc _).1).2
      ⟨L.le,(DotWilkenHeightPure.pull_one_first L.le).1 (nativePull_iff.1 P')⟩
  · intro r
    have P := (rows1_imp_rel1 hR r).2
    exact DotAnswerCoreWall.rel1_spec.2 ⟨ab.le,native_pull_projects hR aa ep ξμ pa ab bJ r H
      (fun X Y x y=>by
        obtain ⟨f,h,gt,bd⟩ := P X Y x y
        exact ⟨f,h,gt,bd,fun _ _=>trivial⟩)
      (nativeSide:=fun _ _=>True) (fun _ _ _ _ _ _ _ _ _=>trivial)⟩

theorem chart_linked_column {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (bc : liftChart rows α (nuVal rows α ξ) b<coreBound)
    (H : BelowAgreement rows α (nuVal rows α ξ) b) :
    Pull α (rel1 α) (rel2 α) a b (fun y z => rel1 α y b → rel1 α z a) ↔
    nativePull rows (liftChart rows α (nuVal rows α ξ) a)
      (liftChart rows α (nuVal rows α ξ) b)
      (fun y z => rows 1 y (liftChart rows α (nuVal rows α ξ) b) →
        rows 1 z (liftChart rows α (nuVal rows α ξ) a)) := by
  let v := nuVal rows α ξ
  let l := liftChart rows α v
  let low := lowerChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  have vl : v<l a := (chart_zero rows hR).symm.trans_lt (m pa)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have dv := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  constructor
  · intro P
    apply relative_pull_expands hR aa ep ξμ pa ab bJ H P (nativeSide:=fun y z=>rows 1 y (l b) → rows 1 z (l a))
    intro y z t u ay yb tp ta exactMap h zrow
    have yd := native_source_dvd_of_reach_lift hR aa ep dv (vl.le.trans ay) yb zrow
    obtain ⟨ez,et⟩ := exactMap yd
    have zz : a≤z := m.le_iff_le.mp (ez ▸ ay)
    have zb : z<b := m.lt_iff_lt.mp (ez ▸ yb)
    have zp := pa.trans_le zz
    have rr := (chart_first_column hR aa ep ξμ zp zb bJ bc H).2 (ez ▸ zrow)
    have rt := (H.first t a tp (ta.trans ab) ab).1 (h rr)
    exact et ▸ rt
  · intro P
    have P0 : nativePull rows (l a) (l b) (fun _ _=>True) := by
      intro X Y x y
      obtain ⟨f,h,sep,bd,_⟩ := P X Y x y
      exact ⟨f,h,sep,bd,fun _ _=>trivial⟩
    have r : rows 1 (l a) (l b) := ((RnCoreConverse313.clauses hR bc _).1).2
      ⟨(m ab).le, (DotWilkenHeightPure.pull_one_first (m ab).le).1 (nativePull_iff.1 P0)⟩
    apply native_pull_projects hR aa ep ξμ pa ab bJ r H (nativeSide:=fun y z=>rows 1 y (l b) → rows 1 z (l a)) P
    intro y z t ay yb zp za exactMap h rr
    have yp := pa.trans_le ay
    have rn := (chart_first_column hR aa ep ξμ yp yb bJ bc H).1 rr
    have yd := proper_rel1_dvd (zero_lt_one.trans a1) yb rr
    rw [←exactMap yd] at h
    exact (H.first z a zp (za.trans ab) ab).2 (h rn)

#print axioms chart_first_column
#print axioms chart_linked_column
end LogicUnity.CrossRepo.DotWilkenHeight
