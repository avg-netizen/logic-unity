import LogicUnity.Lanes.AstraA6.OlderArchiveMeasure

/-! A zero-pair return can introduce arbitrarily many live stems.
Its stored mark must be more expensive than any pure stem mark.
This module checks the combined ordinal descent; raw realizations
are separate. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal
open scoped Ordinal

inductive ZeroStemEntry
  | zeroPair
  | stems (k : ℕ)
  deriving DecidableEq

def ZeroStemEntry.mark : ZeroStemEntry→ArchiveMark
  | .zeroPair=>⟨[0],0⟩
  | .stems k=>⟨[],k+1⟩

structure ZeroStemIndex where
  stored : List ZeroStemEntry
  live : ℕ

noncomputable def ZeroStemIndex.measure (x : ZeroStemIndex) : Ordinal.{0} :=
  archiveStateScore (x.stored.map ZeroStemEntry.mark) (ArchiveMark.mk [] x.live)

inductive ZeroStemIndex.Below : ZeroStemIndex→ZeroStemIndex→Prop
  | push (w : List ZeroStemEntry) (k q : ℕ) :
      Below ⟨w++List.replicate q (.stems k),k⟩ ⟨w,k+1⟩
  | popStem (w : List ZeroStemEntry) (k : ℕ) :
      Below ⟨w,k⟩ ⟨w++[.stems k],0⟩
  | popZero (w : List ZeroStemEntry) (k : ℕ) :
      Below ⟨w,k⟩ ⟨w++[.zeroPair],0⟩

theorem ZeroStemIndex.below_lt {x y : ZeroStemIndex} (h : x.Below y) :
    x.measure<y.measure := by
  cases h with
  | push w k q=>
    simpa only [ZeroStemIndex.measure,ZeroStemEntry.mark,List.map_append,List.map_replicate] using
      archive_push_decreases (w.map ZeroStemEntry.mark) ⟨[],k+1⟩ ⟨[],k⟩ q
        (ArchiveMark.priority_stem [] k)
  | popStem w k=>
    simpa only [ZeroStemIndex.measure,ZeroStemEntry.mark,List.map_append,List.map_cons,List.map_nil] using
      archive_pop_decreases (w.map ZeroStemEntry.mark) ⟨[],k+1⟩ ⟨[],0⟩ ⟨[],k⟩
        (ArchiveMark.priority_stem [] k)
  | popZero w k=>
    have lower : pairWordMeasure []<pairWordMeasure [0] := by simp [pairWordMeasure]
    have H : (ArchiveMark.mk [] k).priority<(ArchiveMark.mk [0] 0).priority :=
      ArchiveMark.priority_word lower
    simpa only [ZeroStemIndex.measure,ZeroStemEntry.mark,List.map_append,List.map_cons,List.map_nil] using
      archive_pop_decreases (w.map ZeroStemEntry.mark) ⟨[0],0⟩ ⟨[],0⟩ ⟨[],k⟩ H

theorem ZeroStemIndex.below_wf : WellFounded ZeroStemIndex.Below :=
  (InvImage.wf ZeroStemIndex.measure wellFounded_lt).mono (fun _ _ h=>ZeroStemIndex.below_lt h)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.ZeroStemIndex.below_wf
