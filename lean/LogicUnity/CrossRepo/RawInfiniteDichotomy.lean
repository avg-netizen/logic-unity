import LogicUnity.CrossRepo.RawPersistentPrefix
import LogicUnity.CrossRepo.RawLiteralReach
import Mathlib.Data.Fintype.Pigeonhole

/-! A general raw obstruction has one of two forms:
a reachable literal cycle, or a path of lengths tending
to infinity with an infinite, eventually fixed spine.
This makes no large-cardinal or rank assumptions. -/
namespace LogicUnity.CrossRepo.RawInfiniteDichotomy

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder RawLiteralReach
open LogicUnity.CrossRepo.RawBLPWellFormed RawPersistentPrefix RawMacroLeaves

private abbrev SizedList (α : Type) (b : ℕ) := {l : List α // l.length≤b}

private theorem finite_list_size (α : Type) [Finite α] (b : ℕ) :
    Finite (SizedList α b) := by
  classical
  letI := Fintype.ofFinite α
  let f (X : SizedList α b) (i : Fin b) : Option α := X.val[i.val]?
  apply Finite.of_injective f
  intro X Y h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i<b
  · exact congrFun h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (by have := X.property; omega),
      List.getElem?_eq_none (by have := Y.property; omega)]

private abbrev FinRow (b : ℕ) := SizedList (Fin (b+2)) (b+2) × Fin (b+3)

private def encodeRow {b i : ℕ} {r : Row×ℕ} (h : RowAt (i+1) r) (small : i<b) : FinRow b :=
  (⟨r.1.attach.map fun x=>⟨x.val,by have := h.entry_le x.property; omega⟩,by
    have size := width_bound h
    simp only [List.length_map,List.length_attach]
    omega⟩,⟨r.2,by have := h.step_fits; have := width_bound h; omega⟩)

private def decodeRow {b : ℕ} (r : FinRow b) : Row×ℕ := (r.1.val.map Fin.val,r.2.val)

private theorem decode_encode {b i : ℕ} {r : Row×ℕ} (h : RowAt (i+1) r) (small : i<b) :
    decodeRow (encodeRow h small)=r := by
  simp [decodeRow,encodeRow,List.map_map,Function.comp_def]

abbrev Short (b : ℕ) := {P : Pat // Valid P ∧ P.length≤b}

theorem short_finite (b : ℕ) : Finite (Short b) := by
  classical
  letI : Finite (SizedList (Fin (b+2)) (b+2)) := finite_list_size _ _
  letI := Fintype.ofFinite (SizedList (Fin (b+2)) (b+2))
  let f (P : Short b) (i : Fin b) : Option (FinRow b) :=
    if hi : i.val<P.val.length then
      some (encodeRow (P.property.1.rows _ hi) i.isLt) else none
  have reads (P : Short b) (i : Fin b) : (f P i).map decodeRow=P.val[i.val]? := by
    by_cases hi : i.val<P.val.length
    · simp [f,hi,decode_encode]
    · simp [f,hi,List.getElem?_eq_none (by omega : P.val.length≤i.val)]
  apply Finite.of_injective f
  intro P Q same
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i<b
  · exact (reads P ⟨i,hi⟩).symm.trans
      ((congrArg (Option.map decodeRow) (congrFun same ⟨i,hi⟩)).trans (reads Q ⟨i,hi⟩))
  · rw [List.getElem?_eq_none (by have h := P.property.2; omega),
      List.getElem?_eq_none (by have h := Q.property.2; omega)]

def Grows (w : ℕ→Pat) : Prop := ∀ k,∃ n,∀ m,n≤m → k<(w m).length

theorem chain_reaches (w : ℕ→Pat) (step : ∀ n,StepR rawStep (w (n+1)) (w n))
    {i j : ℕ} (h : i≤j) : Reaches (w i) (w j) := by
  induction j,h using Nat.le_induction with
  | base => exact .refl _
  | succ j _ path => exact path.trans (.call (step j))

theorem repeated_state (w : ℕ→Pat) (good : ∀ n,Valid (w n)) (notGrow : ¬Grows w) :
    ∃ i j,i<j ∧ w i=w j := by
  classical
  unfold Grows at notGrow
  push Not at notGrow
  obtain ⟨b,many⟩ := notGrow
  choose visit after small using many
  let ix : ℕ→ℕ := Nat.rec (visit 0) (fun _ prev=>visit (prev+1))
  have inc : StrictMono ix := strictMono_nat_of_lt_succ (fun n=>after (ix n+1))
  have fit (n : ℕ) : (w (ix n)).length≤b := by
    cases n with
    | zero => exact small 0
    | succ n => exact small (ix n+1)
  letI : Finite (Short b) := short_finite b
  let f (n : ℕ) : Short b := ⟨w (ix n),good _,fit n⟩
  obtain ⟨i,j,diff,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have eq := congrArg Subtype.val e
  rcases lt_or_gt_of_ne diff with h|h
  · exact ⟨ix i,ix j,inc h,eq⟩
  · exact ⟨ix j,ix i,inc h,eq.symm⟩

def CycleFrom (P : Pat) : Prop :=
  ∃ Q,Reaches P Q ∧ TransGen (StepR rawStep) Q Q

def SpineFrom (P : Pat) : Prop :=
  ∃ (w : ℕ→Pat) (s : ℕ→Row×ℕ),w 0=P ∧ Grows w ∧
    (∀ n,StepR rawStep (w (n+1)) (w n)) ∧
    (∀ i,RowAt (i+1) (s i)) ∧
    ∀ k,∃ N,∀ n,N≤n→(w n).take k=List.ofFn (fun i : Fin k=>s i)

theorem failure_split {P : Pat} (wellFormed : Valid P) (failure : ¬Ranked P) :
    CycleFrom P ∨ SpineFrom P := by
  have noAcc : ¬Acc (StepR rawStep) P :=
    fun good=>failure (ranked_iff_acc wellFormed |>.mpr good)
  obtain ⟨w,start,step⟩ := not_acc_iff_exists_descending_chain.mp noAcc
  have good (n : ℕ) : Valid (w n) := by
    induction n with
    | zero => exact start.symm ▸ wellFormed
    | succ n ih =>
      obtain ⟨i,h⟩ := step n
      exact raw_call_valid ih h
  by_cases growth : Grows w
  · obtain ⟨s,rows,steady⟩ := infinite_spine w good step growth
    exact .inr ⟨w,s,start,growth,step,rows,steady⟩
  · obtain ⟨i,j,lt,eq⟩ := repeated_state w good growth
    have front : Reaches P (w i) := start ▸ chain_reaches w step (Nat.zero_le i)
    have run (k : ℕ) : TransGen (StepR rawStep) (w (i+1+k)) (w i) := by
      induction k with
      | zero => exact TransGen.single (step i)
      | succ k ih => exact TransGen.head (step (i+1+k)) ih
    have loop : TransGen (StepR rawStep) (w j) (w i) := by
      simpa only [show i+1+(j-(i+1))=j by omega] using run (j-(i+1))
    exact .inl ⟨w i,front,by simpa only [←eq] using loop⟩

private theorem acc_descendant {P Q : Pat} (path : Reaches P Q) :
    Acc (StepR rawStep) P → Acc (StepR rawStep) Q := by
  induction path with
  | refl => exact id
  | tail _ edge ih => exact fun root=>ih (root.inv edge)

private theorem acc_irrefl {α : Type*} {R : α→α→Prop} {x : α} (h : Acc R x) :
    ¬R x x := by
  induction h with
  | intro y _ ih => exact fun loop=>ih y loop loop

theorem ranked_iff_no_obstruction {P : Pat} (good : Valid P) :
    Ranked P ↔ ¬CycleFrom P ∧ ¬SpineFrom P := by
  constructor
  · intro ok
    refine ⟨?_,?_⟩
    · rintro ⟨Q,path,loop⟩
      have A := acc_descendant path ((ranked_iff_acc good).mp ok)
      exact acc_irrefl A.transGen loop
    · rintro ⟨w,s,h,_,step,_,_⟩
      exact (not_acc_iff_exists_descending_chain.mpr ⟨w,h,step⟩) ((ranked_iff_acc good).mp ok)
  · rintro ⟨noCycle,noSpine⟩
    by_contra fail
    exact (failure_split good fail).elim noCycle noSpine

end LogicUnity.CrossRepo.RawInfiniteDichotomy

#print axioms LogicUnity.CrossRepo.RawInfiniteDichotomy.ranked_iff_no_obstruction
