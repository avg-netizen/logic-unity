import LogicUnity.Lanes.AstraA6.OlderArchiveMeasure

/-! For a general archive, a mixed-word replacement strictly lowers
priority even if the new live stem count is arbitrarily large. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal
open scoped Ordinal

def ArchiveMark.Proper (m : ArchiveMark) : Prop :=
  m.word≠[] ∨ 0<m.stems

theorem ArchiveMark.word_replace_lower (w tail : List ℕ) (r k : ℕ)
    (small : ∀ i∈tail,i<r) :
    (ArchiveMark.mk (w++tail) k).priority<(ArchiveMark.mk (w++[r]) 0).priority :=
  ArchiveMark.priority_word (pairWordMeasure_replacement_lt w tail r small)

structure MixedArchiveIndex where
  stored : List ArchiveMark
  live : ArchiveMark

noncomputable def MixedArchiveIndex.measure (x : MixedArchiveIndex) : Ordinal.{0} :=
  archiveStateScore x.stored x.live

inductive MixedArchiveIndex.Below : MixedArchiveIndex→MixedArchiveIndex→Prop
  | pushStem (stack : List ArchiveMark) (w : List ℕ) (k q : ℕ) :
      Below ⟨stack++List.replicate q ⟨w,k+1⟩,⟨w,k⟩⟩ ⟨stack,⟨w,k+1⟩⟩
  | pushOuter (stack : List ArchiveMark) (w tail : List ℕ) (r k q : ℕ)
      (small : ∀ i∈tail,i<r) :
      Below ⟨stack++List.replicate q ⟨w++[r],0⟩,⟨w++tail,k⟩⟩ ⟨stack,⟨w++[r],0⟩⟩
  | popStem (stack : List ArchiveMark) (w : List ℕ) (k : ℕ) :
      Below ⟨stack,⟨w,k⟩⟩ ⟨stack++[⟨w,k+1⟩],⟨[],0⟩⟩
  | popOuter (stack : List ArchiveMark) (w tail : List ℕ) (r k : ℕ)
      (small : ∀ i∈tail,i<r) :
      Below ⟨stack,⟨w++tail,k⟩⟩ ⟨stack++[⟨w++[r],0⟩],⟨[],0⟩⟩

theorem MixedArchiveIndex.below_lt {x y : MixedArchiveIndex} (e : x.Below y) :
    x.measure<y.measure := by
  cases e with
  | pushStem stack w k q =>
    exact archive_push_decreases stack ⟨w,k+1⟩ ⟨w,k⟩ q (ArchiveMark.priority_stem w k)
  | pushOuter stack w tail r k q small =>
    exact archive_push_decreases stack ⟨w++[r],0⟩ ⟨w++tail,k⟩ q
      (ArchiveMark.word_replace_lower w tail r k small)
  | popStem stack w k =>
    exact archive_pop_decreases stack ⟨w,k+1⟩ ⟨[],0⟩ ⟨w,k⟩ (ArchiveMark.priority_stem w k)
  | popOuter stack w tail r k small =>
    exact archive_pop_decreases stack ⟨w++[r],0⟩ ⟨[],0⟩ ⟨w++tail,k⟩
      (ArchiveMark.word_replace_lower w tail r k small)

theorem MixedArchiveIndex.below_wf : WellFounded MixedArchiveIndex.Below :=
  (InvImage.wf MixedArchiveIndex.measure wellFounded_lt).mono (fun _ _ e=>MixedArchiveIndex.below_lt e)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.MixedArchiveIndex.below_wf
