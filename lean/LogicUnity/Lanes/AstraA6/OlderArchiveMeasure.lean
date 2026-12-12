import LogicUnity.Lanes.AstraA6.OlderBlockMeasure

/-! A numerical count of raw rows is not a measure of archive returns.
This abstract stack measure instead charges each archived mixed word
and stem run by its continuation priority. Establishing this measure
does not by itself interpret all raw branch shapes. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal Order
open scoped Ordinal

private abbrev O := Ordinal.{0}

structure ArchiveMark where
  word : List ℕ
  stems : ℕ

noncomputable def ArchiveMark.priority (a : ArchiveMark) : O :=
  ω*pairWordMeasure a.word+(a.stems:O)

noncomputable def ArchiveMark.storedWeight (a : ArchiveMark) : O :=
  ω^a.priority

noncomputable def ArchiveMark.activeWeight (a : ArchiveMark) : O :=
  ω^(a.priority+1)

noncomputable def archiveScore : List ArchiveMark→O
  | []=>0
  | a::as=>a.storedWeight+archiveScore as

noncomputable def archiveStateScore (stack : List ArchiveMark) (active : ArchiveMark) : O :=
  archiveScore stack+active.activeWeight

theorem ArchiveMark.priority_stem (w : List ℕ) (k : ℕ) :
    (ArchiveMark.mk w k).priority<(ArchiveMark.mk w (k+1)).priority := by
  unfold ArchiveMark.priority
  apply (isNormal_add_right _).strictMono
  exact_mod_cast (Nat.lt_succ_self k)

theorem ArchiveMark.priority_word {a b : ArchiveMark}
    (h : pairWordMeasure a.word<pairWordMeasure b.word) : a.priority<b.priority := by
  have sm : pairWordMeasure a.word+1≤pairWordMeasure b.word := by
    rwa [←Order.succ_eq_add_one,Order.succ_le_iff]
  have low : ω*pairWordMeasure a.word+(a.stems:O)<ω*pairWordMeasure a.word+ω :=
    (isNormal_add_right _).strictMono (natCast_lt_omega0 _)
  have up : ω*pairWordMeasure a.word+ω≤ω*pairWordMeasure b.word := by
    simpa only [mul_add,mul_one] using (isNormal_mul_right omega0_pos).monotone sm
  exact low.trans_le (up.trans le_self_add)

theorem archiveScore_append (x y : List ArchiveMark) :
    archiveScore (x++y)=archiveScore x+archiveScore y := by
  induction x with
  | nil=>simp [archiveScore]
  | cons a x ih=>simp [archiveScore,ih,add_assoc]

theorem archiveScore_replicate (a : ArchiveMark) (q : ℕ) :
    archiveScore (List.replicate q a)=a.storedWeight*(q:O) := by
  induction q with
  | zero=>simp [archiveScore]
  | succ q ih=>
    rw [List.replicate_succ,archiveScore,ih,Nat.cast_succ]
    have C : (q:O)+1=1+(q:O) := by exact_mod_cast (Nat.add_comm q 1)
    rw [C,mul_add,mul_one]

theorem ArchiveMark.active_le_stored {a b : ArchiveMark} (lt : a.priority<b.priority) :
    a.activeWeight≤b.storedWeight := by
  apply (isNormal_opow one_lt_omega0).monotone
  rwa [←Order.succ_eq_add_one,Order.succ_le_iff]

/-- A positive expansion may archive arbitrarily many copies of its
active label, provided its next active continuation has lower priority. -/
theorem archive_push_decreases (stack : List ArchiveMark) (a b : ArchiveMark) (q : ℕ)
    (lt : b.priority<a.priority) :
    archiveStateScore (stack++List.replicate q a) b<archiveStateScore stack a := by
  unfold archiveStateScore
  rw [archiveScore_append,archiveScore_replicate,add_assoc]
  apply (isNormal_add_right _).strictMono
  have E : a.storedWeight*(q:O)+a.storedWeight=a.storedWeight*((q+1:ℕ):O) := by
    rw [Nat.cast_succ,mul_add,mul_one]
  have L : a.storedWeight*(q:O)+b.activeWeight≤a.storedWeight*((q+1:ℕ):O) := by
    rw [←E]
    exact (isNormal_add_right _).monotone (ArchiveMark.active_le_stored lt)
  have H : 0<a.storedWeight := opow_pos _ omega0_pos
  have U : a.storedWeight*((q+1:ℕ):O)<a.activeWeight := by
    rw [ArchiveMark.activeWeight,←Order.succ_eq_add_one a.priority,opow_succ,←ArchiveMark.storedWeight]
    exact (isNormal_mul_right H).strictMono (natCast_lt_omega0 _)
  exact L.trans_lt U

/-- Popping returns the active continuation stored by the archived
instruction, again at strictly lower priority than its original label. -/
theorem archive_pop_decreases (stack : List ArchiveMark) (top before after : ArchiveMark)
    (lt : after.priority<top.priority) :
    archiveStateScore stack after<archiveStateScore (stack++[top]) before := by
  unfold archiveStateScore
  rw [archiveScore_append]
  change archiveScore stack+after.activeWeight<archiveScore stack+(top.storedWeight+0)+before.activeWeight
  rw [add_zero,add_assoc]
  apply (isNormal_add_right _).strictMono
  exact (ArchiveMark.active_le_stored lt).trans_lt
    (lt_add_of_pos_right _ (opow_pos _ omega0_pos))

structure StemArchiveIndex where
  stored : List ℕ
  live : ℕ

noncomputable def StemArchiveIndex.measure (x : StemArchiveIndex) : O :=
  archiveStateScore (x.stored.map (ArchiveMark.mk [])) (ArchiveMark.mk [] x.live)

inductive StemArchiveIndex.Below : StemArchiveIndex → StemArchiveIndex → Prop
  | push (w : List ℕ) (k q : ℕ) :
      Below ⟨w++List.replicate q (k+1), k⟩ ⟨w,k+1⟩
  | pop (w : List ℕ) (k : ℕ) :
      Below ⟨w,k⟩ ⟨w++[k+1],0⟩

theorem StemArchiveIndex.below_lt {x y : StemArchiveIndex} (h : x.Below y) :
    x.measure<y.measure := by
  cases h with
  | push w k q=>
    simpa only [StemArchiveIndex.measure,List.map_append,List.map_replicate] using
      archive_push_decreases (w.map (ArchiveMark.mk [])) ⟨[],k+1⟩ ⟨[],k⟩ q
        (ArchiveMark.priority_stem [] k)
  | pop w k=>
    simpa only [StemArchiveIndex.measure,List.map_append,List.map_cons,List.map_nil] using
      archive_pop_decreases (w.map (ArchiveMark.mk [])) ⟨[],k+1⟩ ⟨[],0⟩ ⟨[],k⟩
        (ArchiveMark.priority_stem [] k)

theorem StemArchiveIndex.below_wf : WellFounded StemArchiveIndex.Below :=
  (InvImage.wf StemArchiveIndex.measure wellFounded_lt).mono (fun _ _ h=>StemArchiveIndex.below_lt h)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.archive_push_decreases
#print axioms LogicUnity.Lanes.AstraA6.archive_pop_decreases

#print axioms LogicUnity.Lanes.AstraA6.StemArchiveIndex.below_wf
