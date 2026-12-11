import LogicUnity.CrossRepo.ProtectedCoefficientReflection

/-! Separate the ordinal carry argument from the finite-copy geometry.
A source phase is a Veblen phase; taking limits of a powered coefficient
is a normal enumeration range, with fixed points at successor cuts. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

structure SourceOffsetChart (R : Rows) (floor : O) (top buffer : O→O→O) : Prop where
  normal : ∀ {a : O}, (ω : O)^a=a → IsNormal (fun u=>top u a)
  low : ∀ {a : O}, (ω : O)^a=a → floor<a → ∀ u, a≤top u a
  bufferLow : ∀ {a u : O}, (ω : O)^a=a → floor<a → u<a → a≤buffer u a
  bufferIff : ∀ {a u : O}, (ω : O)^a=a → floor<a → u<a →
    (R 1 a (buffer u a) ↔ R 1 a (top u a))
  carry : ∀ {a u : O}, (ω : O)^a=a → floor<a → u<a →
    buffer u a+a=top (u+1) a
  step : ∀ {a u r : O}, (ω : O)^a=a → max floor u<a → r<a →
    (R 1 a (buffer u a+(r+1)) ↔
      ∀ p<a, ∃ e, p<e ∧ e<a ∧ max floor u<e ∧ r<e ∧ (ω : O)^e=e ∧
        R 1 e (buffer u e+r))

private theorem chart_start_limit {start u : O} (st : start=0 ∨ start=1) (lu : IsSuccLimit u) :
    start+u=u := by
  rcases st with rfl|rfl
  · exact zero_add u
  · exact one_add_of_omega0_le (omega0_le_of_isSuccLimit lu)

private theorem chart_start_le_succ {start : O} (st : start=0 ∨ start=1) (u : O) :
    start+u ≤ Order.succ u := by
  rw [Order.succ_eq_add_one]
  rcases st with rfl|rfl
  · rw [zero_add]; exact le_self_add
  · by_cases uo : ω≤u
    · rw [one_add_of_omega0_le uo]; exact le_self_add
    · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge uo)
      exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

theorem SourceOffsetChart.phase (hR : presents (· ≤ 1) true R)
    {floor : O} {top buffer : O→O→O} (C : SourceOffsetChart R floor top buffer)
    {f : O→O} (N : IsNormal f) {start : O} (st : start=0 ∨ start=1)
    (eps : ∀ u i, (ω : O)^(veblenWith f (start+u) i)=veblenWith f (start+u) i)
    (base : ∀ {a : O}, (ω : O)^a=a → floor<a →
      (R 1 a (top 0 a) ↔ a∈Set.range (veblenWith f start))) :
    ∀ u a : O, (ω : O)^a=a → floor<a → u≤a →
      (R 1 a (top u a) ↔ a∈Set.range (veblenWith f (start+u))) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea fa ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · simpa only [add_zero] using base ea fa
    · have qa := (Order.lt_succ q).trans_le ua
      have Model : CofinalEndpoint R (buffer q) (veblenWith f (start+q)) (max floor q) :=
        ⟨isNormal_veblenWith N _,eps q,
          fun e m=>C.bufferLow e ((le_max_left _ _).trans_lt m) ((le_max_right _ _).trans_lt m),
          fun {b} e m=>(C.bufferIff e ((le_max_left _ _).trans_lt m) ((le_max_right _ _).trans_lt m)).trans
            (ih q (Order.lt_succ _) b e ((le_max_left _ _).trans_lt m) ((le_max_right _ _).trans_lt m).le),
          fun e m r=>C.step e m r⟩
      have E := Model.whole_source hR ea (max_lt fa qa)
      rw [C.carry ea fa qa] at E
      rw [Order.succ_eq_add_one,←add_assoc,veblenWith_add_one N,mem_range_deriv (isNormal_veblenWith N _)]
      exact E
    · let M := C.normal ea
      rw [chart_start_limit st lim,mem_range_veblenWith N lim.ne_bot]
      constructor
      · intro reach j ju
        have js := lim.isSuccPrelimit.succ_lt ju
        have Rj := rowOne_between hR le_rfl (C.low ea fa (Order.succ j)) (M.monotone js.le) reach
        have rg := (ih _ js a ea fa (js.le.trans ua)).mp Rj
        have jt : j<start+Order.succ j := (Order.lt_succ j).trans_le le_add_self
        exact (mem_range_veblenWith N (zero_le.trans_lt jt).ne').mp rg j jt
      · intro fixed
        have limM := M.map_isSuccLimit lim
        have strict := (C.low ea fa 0).trans_lt (M.strictMono lim.bot_lt)
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h=>limM.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bu
        obtain ⟨q,qu,bq⟩ := (M.lt_iff_exists_lt lim).mp bu
        let t := max 1 q
        have tu : t<u := max_lt (Ordinal.one_lt_of_isSuccLimit lim) qu
        have tp : 0<t := zero_lt_one.trans_le (le_max_left _ _)
        have rg : a∈Set.range (veblenWith f (start+t)) :=
          (mem_range_veblenWith N (tp.trans_le le_add_self).ne').mpr
            (fun j jt=>fixed j (jt.trans ((chart_start_le_succ st t).trans_lt (lim.isSuccPrelimit.succ_lt tu))))
        have h := (ih t tu a ea fa (tu.le.trans ua)).mpr rg
        exact rowOne_between hR le_rfl ab (bq.le.trans (M.monotone (le_max_right _ _))) h

noncomputable def coefficientTest (S : (O→O)→(O→O)) (f : O→O) (c a : O) : Prop :=
  if IsSuccLimit c then a∈Set.range (Lv S f c) else Lv S f c a=a

private theorem coeff_not_limit_succ (q : O) : ¬IsSuccLimit (Order.succ q) :=
  fun lim=>(lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ q))

theorem coefficientTest_succ (S : (O→O)→(O→O)) (f : O→O) (q a : O) :
    coefficientTest S f (q+1) a ↔ S (Lv S f q) a=a := by
  have non := coeff_not_limit_succ q
  rw [Order.succ_eq_add_one] at non
  simp only [coefficientTest,if_neg non,Lv_succ]

/-- A parametric carry step and a first boundary are enough to
identify every ordinal coefficient of a strictly continuous chart. -/
theorem ordinal_coefficient_chart_schema (hR : presents (· ≤ 1) true R)
    {S : (O→O)→(O→O)} {f : O→O}
    (stageNormal : ∀ c, IsNormal (Lv S f c))
    (stepFix : ∀ j a, S (Lv S f j) a=a → Lv S f j a=a)
    {floor : O} {Y : O→O→O}
    (normal : ∀ {a : O}, (ω : O)^a=a → IsNormal (fun c=>Y c a))
    (low : ∀ {a : O}, (ω : O)^a=a → floor<a → ∀ {c : O}, 0<c → a≤Y c a)
    (seed : ∀ {a : O}, (ω : O)^a=a → floor<a →
      (R 1 a (Y 1 a) ↔ S f a=a))
    (step : ∀ {c : O}, 0<c →
      (∀ {a : O}, (ω : O)^a=a → floor<a → c<a →
        (R 1 a (Y c a) ↔ coefficientTest S f c a)) →
      ∀ {a : O}, (ω : O)^a=a → floor<a → c<a →
        (R 1 a (Y (c+1) a) ↔ S (Lv S f c) a=a)) :
    ∀ c : O, 0<c → ∀ a : O, (ω : O)^a=a → floor<a → c≤a →
      (R 1 a (Y c a) ↔ coefficientTest S f c a) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro cp a ea fa ca
    rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl|⟨q,rfl⟩|lim
    · exact (lt_irrefl _ cp).elim
    · have qa := (Order.lt_succ q).trans_le ca
      rw [Order.succ_eq_add_one,coefficientTest_succ]
      by_cases qz : q=0
      · subst q
        rw [zero_add,Lv_zero]
        exact seed ea fa
      · have qp := pos_of_ne_zero qz
        exact step qp (fun {b} eb fb qb=>ih q (Order.lt_succ q) qp b eb fb qb.le) ea fa qa
    · have rangeLimit : a∈Set.range (Lv S f c) ↔ ∀ j<c, Lv S f j a=a := by
        rw [Lv_limit _ _ lim,mem_range_derivFamily (fun j : Set.Iio c=>stageNormal j.1)]
        exact Subtype.forall
      rw [coefficientTest,if_pos lim,rangeLimit]
      let M := normal ea
      constructor
      · intro reach j jc
        have js := lim.isSuccPrelimit.succ_lt jc
        have reachJ := rowOne_between hR le_rfl (low ea fa (zero_le.trans_lt (Order.lt_succ j))) (M.monotone js.le) reach
        have E := (ih (Order.succ j) js (zero_le.trans_lt (Order.lt_succ j)) a ea fa
          (js.le.trans ca)).mp reachJ
        rw [Order.succ_eq_add_one,coefficientTest_succ] at E
        exact stepFix j a E
      · intro fixed
        have lm := M.map_isSuccLimit lim
        have strict := (low ea fa zero_lt_one).trans_lt (M.strictMono (Ordinal.one_lt_of_isSuccLimit lim))
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bc
        obtain ⟨q,qc,bq⟩ := (M.lt_iff_exists_lt lim).mp bc
        let t := max 1 q
        have tc : t<c := max_lt (Ordinal.one_lt_of_isSuccLimit lim) qc
        have tp : 0<t := zero_lt_one.trans_le (le_max_left _ _)
        have r := (ih t tc tp a ea fa (tc.le.trans ca)).mpr (by
          by_cases tl : IsSuccLimit t
          · rw [coefficientTest,if_pos tl]
            exact ⟨a,fixed t tc⟩
          · rw [coefficientTest,if_neg tl]
            exact fixed t tc)
        exact rowOne_between hR le_rfl ab (bq.le.trans (M.monotone (le_max_right _ _))) r

/-- A parametric carry step and a first boundary are enough to
identify every ordinal coefficient of a strictly continuous chart. -/
theorem ordinal_coefficient_chart (hR : presents (· ≤ 1) true R)
    {S T : (O→O)→(O→O)} {f g : O→O} (G : Good S T) (cal : Calibrates f g)
    {floor : O} {Y : O→O→O}
    (normal : ∀ {a : O}, (ω : O)^a=a → IsNormal (fun c=>Y c a))
    (low : ∀ {a : O}, (ω : O)^a=a → floor<a → ∀ {c : O}, 0<c → a≤Y c a)
    (seed : ∀ {a : O}, (ω : O)^a=a → floor<a →
      (R 1 a (Y 1 a) ↔ S f a=a))
    (step : ∀ {c : O}, 0<c →
      (∀ {a : O}, (ω : O)^a=a → floor<a → c<a →
        (R 1 a (Y c a) ↔ coefficientTest S f c a)) →
      ∀ {a : O}, (ω : O)^a=a → floor<a → c<a →
        (R 1 a (Y (c+1) a) ↔ S (Lv S f c) a=a)) :
    ∀ c : O, 0<c → ∀ a : O, (ω : O)^a=a → floor<a → c≤a →
      (R 1 a (Y c a) ↔ coefficientTest S f c a) := by
  apply ordinal_coefficient_chart_schema hR (fun c=>(calibrationG G cal c).1.normal) ?_
    normal low seed step
  intro j a h
  have E : Lv S f (j+1) a=a := (Lv_succ S f j).symm ▸ h
  exact (calibrationG G cal (j+1)).2.2 a E j le_self_add

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.SourceOffsetChart.phase
#print axioms LogicUnity.CrossRepo.ordinal_coefficient_chart
