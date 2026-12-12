import LogicUnity.CrossRepo.RawNumericLeaves
import LogicUnity.CrossRepo.RawCallOrder

/-! A paid call stops at the first actual successor. The
ordinary transfinite height of this compressed call graph
is the literal raw rank, on the full accessibility domain. -/
namespace LogicUnity.CrossRepo.RawPaidHeight

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawCallOrder

inductive PaidEnd : Pat → Pat → Prop
  | paid {p : Pat} : case p=.successor → PaidEnd p.dropLast p
  | unpaid {p r q : Pat} : case p≠.successor → StepR rawStep r p → PaidEnd q r → PaidEnd q p

def payablePath : Pat → List ℕ → Option Pat
  | _,[] => none
  | p,[i] => if case p=.successor then rawStep p i else none
  | p,i::j::is => if case p=.successor then none else
      (rawStep p i).bind (fun q=>payablePath q (j::is))

theorem paid_has_path {q p : Pat} (h : PaidEnd q p) : ∃ w,payablePath p w=some q := by
  induction h with
  | @paid p h => exact ⟨[0],by simp [payablePath,h,rawStep]⟩
  | @unpaid p r q no step edge ih =>
    obtain ⟨i,move⟩ := step
    obtain ⟨ws,e⟩ := ih
    cases ws with
    | nil => simp [payablePath] at e
    | cons j rest => exact ⟨i::j::rest,by simp [payablePath,no,move,e]⟩

theorem path_paid : ∀ (p q : Pat) (w : List ℕ),payablePath p w=some q → PaidEnd q p
  | p,q,[],h => by simp [payablePath] at h
  | p,q,[i],h => by
    simp only [payablePath] at h
    by_cases c : case p=.successor
    · by_cases z : i=0
      · have eq : p.dropLast=q := by simpa [c,rawStep,z] using h
        exact eq ▸ PaidEnd.paid c
      · simp [c,rawStep,z] at h
    · simp [c] at h
  | p,q,i::j::is,h => by
    by_cases c : case p=.successor
    · simp [payablePath,c] at h
    · cases mv : rawStep p i with
      | none => simp [payablePath,c,mv] at h
      | some r =>
        have e : payablePath r (j::is)=some q := by simpa [payablePath,c,mv] using h
        exact .unpaid c ⟨i,mv⟩ (path_paid r q (j::is) e)

theorem paid_iff_replay {q p : Pat} : PaidEnd q p ↔ ∃ w,payablePath p w=some q :=
  ⟨paid_has_path,fun ⟨w,e⟩=>path_paid p q w e⟩

theorem paid_at_successor {p q : Pat} (h : case p=.successor) :
    PaidEnd q p ↔ q=p.dropLast := by
  constructor
  · intro edge
    cases edge with
    | paid _ => rfl
    | unpaid c _ _ => exact (c h).elim
  · rintro rfl
    exact .paid h

theorem paid_at_other {p q : Pat} (h : case p≠.successor) :
    PaidEnd q p ↔ ∃ r,StepR rawStep r p ∧ PaidEnd q r := by
  constructor
  · intro edge
    cases edge with
    | paid c => exact (h c).elim
    | unpaid _ mv e => exact ⟨_,mv,e⟩
  · rintro ⟨r,step,e⟩
    exact .unpaid h step e

theorem paid_one_child {p r q : Pat} (no : case p≠.successor)
    (only : ∀ x,StepR rawStep x p ↔ x=r) :
    PaidEnd q p ↔ PaidEnd q r := by
  rw [paid_at_other no]
  simp only [only]
  constructor
  · rintro ⟨x,rfl,h⟩
    exact h
  · intro h
    exact ⟨r,rfl,h⟩

noncomputable def weighted (p : Pat) : Ordinal.{0} :=
  ⨆ q : {q // PaidEnd q p},value q.1+1

theorem weighted_congr {p r : Pat} (h : ∀ q,PaidEnd q p ↔ PaidEnd q r) :
    weighted p=weighted r := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨q,e⟩
    exact Ordinal.le_iSup _ (⟨q,(h q).mp e⟩ : {q // PaidEnd q r})
  · apply Ordinal.iSup_le
    rintro ⟨q,e⟩
    exact Ordinal.le_iSup _ (⟨q,(h q).mpr e⟩ : {q // PaidEnd q p})

theorem rank_weighted {p : Pat} {α : Ordinal.{0}} (h : HasRankRaw p α) :
    α=weighted p := by
  induction h with
  | @zero p c =>
    apply le_antisymm zero_le
    apply Ordinal.iSup_le
    rintro ⟨q,hq⟩
    obtain ⟨r,⟨i,e⟩,_⟩ := (paid_at_other (by simp [c])).mp hq
    simp [rawStep,c] at e
  | @succ p a c child ih =>
    have actual := value_eq child
    apply le_antisymm
    · simpa only [weighted,actual] using
        (Ordinal.le_iSup (fun q : {q // PaidEnd q p}=>value q.1+1) ⟨p.dropLast,PaidEnd.paid c⟩)
    · apply Ordinal.iSup_le
      rintro ⟨q,hq⟩
      have q' := (paid_at_successor c).mp hq
      change value q+1≤a+1
      rw [q',actual]
  | @del p a c child ih =>
    rw [ih]
    symm
    apply weighted_congr
    intro q
    apply paid_one_child (by simp [c])
    intro x
    constructor
    · rintro ⟨i,e⟩
      by_cases z : i=0
      · exact (by simpa [rawStep,c,z] using e : p.dropLast=x).symm
      · simp [rawStep,c,z] at e
    · rintro rfl
      exact ⟨0,by simp [rawStep,c]⟩
  | @trans p r a c m child ih =>
    rw [ih]
    symm
    apply weighted_congr
    intro q
    apply paid_one_child (by simp [c])
    intro x
    constructor
    · rintro ⟨i,e⟩
      by_cases z : i=0
      · exact (by simpa [rawStep,c,m,z] using e : r=x).symm
      · simp [rawStep,c,z] at e
    · rintro rfl
      exact ⟨0,by simp [rawStep,c,m]⟩
  | @lim p f R c e all ih =>
    have union (q : Pat) : PaidEnd q p ↔ ∃ m,PaidEnd q (R m) := by
      rw [paid_at_other (by simp [c])]
      constructor
      · rintro ⟨r,⟨m,er⟩,hr⟩
        have eq : R m=r := by simpa [rawStep,c,e m] using er
        exact ⟨m,eq.symm ▸ hr⟩
      · rintro ⟨m,hr⟩
        exact ⟨R m,⟨m,by simpa [rawStep,c] using e m⟩,hr⟩
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro m
      rw [ih m]
      apply Ordinal.iSup_le
      rintro ⟨q,hq⟩
      exact Ordinal.le_iSup _ (⟨q,(union q).mpr ⟨m,hq⟩⟩ : {q // PaidEnd q p})
    · apply Ordinal.iSup_le
      rintro ⟨q,hq⟩
      obtain ⟨m,child⟩ := (union q).mp hq
      have lo := Ordinal.le_iSup (fun t : {t // PaidEnd t (R m)}=>value t.1+1) ⟨q,child⟩
      exact (lo.trans_eq (ih m).symm).trans (Ordinal.le_iSup f m)

theorem compressed_accessible {p : Pat} (h : Acc (StepR rawStep) p) : Acc PaidEnd p := by
  induction h with
  | intro p calls ih =>
    refine .intro _ ?_
    intro q move
    cases move with
    | paid c => exact ih _ ⟨0,by simp [rawStep,c]⟩
    | unpaid _ step rest => exact (ih _ step).inv rest

theorem raw_rank_compresses {p : Pat} {α : Ordinal.{0}} (h : HasRankRaw p α) :
    Acc PaidEnd p ∧ α=weighted p :=
  ⟨compressed_accessible (raw_calls_accessible h),rank_weighted h⟩

theorem raw_step_ranked {p q : Pat} (move : StepR rawStep q p) (h : Ranked p) : Ranked q := by
  obtain ⟨i,e⟩ := move
  obtain ⟨a,r⟩ := h
  cases r with
  | zero c => simp [rawStep,c] at e
  | del c child =>
    by_cases z : i=0
    · have k : p.dropLast=q := by simpa [rawStep,c,z] using e
      exact ⟨_,k ▸ child⟩
    · simp [rawStep,c,z] at e
  | succ c child =>
    by_cases z : i=0
    · have k : p.dropLast=q := by simpa [rawStep,c,z] using e
      exact ⟨_,k ▸ child⟩
    · simp [rawStep,c,z] at e
  | trans c m child =>
    by_cases z : i=0
    · simp only [rawStep,c,z,if_true] at e
      rw [m] at e
      exact ⟨_,Option.some.inj e ▸ child⟩
    · simp [rawStep,c,z] at e
  | lim f R c expand all =>
    have eq : R i=q := by simpa [rawStep,c,expand i] using e
    exact ⟨f i,eq ▸ all i⟩

theorem paid_ranked_endpoint {q p : Pat} (endPoint : PaidEnd q p) (r : Ranked p) : Ranked q := by
  induction endPoint with
  | paid c => exact raw_step_ranked ⟨0,by simp [rawStep,c]⟩ r
  | unpaid _ step _ ih => exact ih (raw_step_ranked step r)

inductive Height : Pat → Ordinal.{0} → Prop
  | node (p : Pat) (f : {q // PaidEnd q p}→Ordinal.{0})
      (all : ∀ q,Height q.1 (f q)) : Height p (⨆ q,f q+1)

theorem height_on_accessible {p : Pat} (ac : Acc PaidEnd p) :
    ∀ {α},HasRankRaw p α → Height p α := by
  induction ac with
  | intro p _ ih =>
    intro α r
    rw [rank_weighted r]
    exact .node p (fun q=>value q.1) (fun q=>ih q.1 q.2 (value_rank (paid_ranked_endpoint q.2 ⟨α,r⟩)))

theorem height_of_raw_rank {p : Pat} {α : Ordinal.{0}} (r : HasRankRaw p α) : Height p α :=
  height_on_accessible (raw_rank_compresses r).1 r

theorem height_unique {p : Pat} {α β : Ordinal.{0}} (h : Height p α) (other : Height p β) :
    α=β := by
  induction h generalizing β with
  | node p f _ ih =>
    cases other with
    | node _ g all =>
      have eq : f=g := funext fun q=>ih q (all q)
      rw [eq]

theorem height_iff_on_ranked {p : Pat} {α : Ordinal.{0}} (existsRank : Ranked p) :
    Height p α ↔ HasRankRaw p α := by
  constructor
  · intro h
    obtain ⟨b,r⟩ := existsRank
    exact (height_unique (height_of_raw_rank r) h) ▸ r
  · exact height_of_raw_rank

end LogicUnity.CrossRepo.RawPaidHeight

#print axioms LogicUnity.CrossRepo.RawPaidHeight.paid_iff_replay
#print axioms LogicUnity.CrossRepo.RawPaidHeight.raw_rank_compresses
#print axioms LogicUnity.CrossRepo.RawPaidHeight.height_of_raw_rank
#print axioms LogicUnity.CrossRepo.RawPaidHeight.height_iff_on_ranked
