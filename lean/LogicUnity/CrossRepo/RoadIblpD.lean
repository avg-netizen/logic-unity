import LogicUnity.CrossRepo.RoadIblpRank

/-! Every tape covers itself; the tape D. -/
namespace LogicUnity.CrossRepo.RoadIblpD

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy RoadIblpCall RoadIblpLimit RoadIblpRank

theorem cov_self {T : Diagram} (tp : Tape T) : Cov id T T := by
  refine ⟨strictMono_id, rfl, rfl, le_rfl, fun v a b => ⟨fun m h => h, fun x y h => h, fun md m hm => ⟨{v}, ?_⟩⟩⟩
  have sh := (tp.fine v a b).shape
  refine ⟨mem_singleton_self v, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro R h; rw [mem_singleton.mp h]; simp only [id]; omega
  · intro R h; rw [mem_singleton.mp h]; exact hm
  · rintro R h x y ⟨x', y', p, _, rfl, rfl⟩; rw [mem_singleton.mp h]; exact p
  · intro G g R h _; rw [mem_singleton.mp h, mem_singleton.mp g]; exact sh.pivot_pair
  · intro G g R h l; rw [mem_singleton.mp h, mem_singleton.mp g] at l; omega
  · intro R h; rw [mem_singleton.mp h]; exact md.1
  · intro R h; rw [mem_singleton.mp h]
    exact .inl ⟨rfl, md.2, fun R' h' => (mem_singleton.mp h').le⟩

/-- a tape for which the outside facts hold is accessible -/
theorem self_acc {T : Diagram} (F : Facts T) (tp : Tape T) : Acc Call T :=
  covered_acc F tp ⟨id, T, .here, cov_self tp⟩

/-- the tape D = (0,1,2)(0,1,2,3)(0,1,2,3,4)(2,3,4,5)(2,3,4,5,6)(4,5,6,7), without the last entries -/
def D : Diagram := [⟨{0,1}, 1, ∅⟩, ⟨{0,1,2}, 1, ∅⟩, ⟨{0,1,2,3}, 2, ∅⟩, ⟨{2,3,4}, 1, ∅⟩, ⟨{2,3,4,5}, 2, ∅⟩, ⟨{4,5,6}, 1, ∅⟩]

theorem D_tape : Tape D := by
  constructor
  · intro v a b
    have b : v ≤ 6 := b
    interval_cases v <;>
      exact ⟨⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩, by unfold Plump; decide⟩
  · refine marks_fine fun v a b => ?_
    have b : v ≤ 6 := b
    interval_cases v <;> rfl

/-- **D.** -/
theorem D_acc (F : Facts D) : Acc Call D := self_acc F D_tape

end LogicUnity.CrossRepo.RoadIblpD
