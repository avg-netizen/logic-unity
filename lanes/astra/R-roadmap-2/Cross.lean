import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.BOPathSuccessorSearch
import LogicUnity.CrossRepo.BOPathProjectionDichotomy

namespace LogicUnity.CrossRepo.RoadmapCross
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above.Product PointerCover.Stack BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}

def family (T : ℕ → Pat) (n : ℕ) : Pat :=
  stem ++ (factorRows ++ largeRows (lifted T n) (slot factorRows))

variable {T : ℕ → Pat} {F : O → O} (g : Jumps T F)

theorem grow (T : ℕ → Pat) (n : ℕ) : family T n <+: family T (n+1) := by
  unfold family
  rw [show lifted T (n+1) = largeRows (lifted T n) from Function.iterate_succ_apply' _ _ _]
  generalize largeRows (lifted T n) = S
  unfold largeRows capStep movePosition BOPath.Above.Product.attach
  simp only [List.append_assoc]
  exact ⟨_,by simp only [List.append_assoc]; rfl⟩

theorem ordered {n m : ℕ} (h : n ≤ m) : family T n <+: family T m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (grow _ _)

theorem nested (n m : ℕ) : Nested (family T n) (family T m) :=
  (le_total n m).imp ordered ordered

include g in
theorem dataAt (n : ℕ) :
    Ready (family T n) ∧ HasRankRaw (family T n) (ceilingAt (stage F n)) := by
  have h := (support g n).large.step factor_block core_power (by decide)
  exact ⟨⟨h.root.valid,h.root.stable,h.root.ranked⟩,h.rank⟩

def accepts (T : ℕ → Pat) (i : ℕ × ℕ) : Bool := live (family T i.1) i.2
def ltName (T : ℕ → Pat) (i j : ℕ × ℕ) : Bool :=
  let x := BOPath.Notation.pathOf i.2
  let y := BOPath.Notation.pathOf j.2
  scan (x.length + y.length) (family T i.1) (family T j.1) x y

def denotes (T : ℕ → Pat) (i : ℕ × ℕ) (a : O) := names (family T i.1) i.2 a

include g in
theorem domain (i : ℕ × ℕ) : accepts T i = true ↔ ∃ a, denotes T i a :=
  (dataAt g i.1).1.live_iff

include g in
theorem comparison {i j : ℕ × ℕ} {a b : O} (p : denotes T i a) (q : denotes T j b) :
    ltName T i j = true ↔ a < b :=
  Successor.scan_iff (dataAt g i.1).1 (dataAt g j.1).1 (nested _ _) p q le_rfl

include g in
theorem spectrum (a : O) : (∃ i, denotes T i a) ↔ a < height F := by
  rw [PointerCover.Stack.height,Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨⟨n,k⟩,v⟩
    exact ⟨n,(named (dataAt g n).2).mp ⟨k,v⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨k,w⟩ := (named (dataAt g n).2).mpr h
    exact ⟨(n,k),w⟩

include g in
theorem stable_bound : height F ≤ BOPath.Projection.stableSup := by
  apply Ordinal.iSup_le
  intro n
  obtain ⟨r,h⟩ := dataAt g n
  exact (BOPath.Projection.below_stable r.valid r.stable h).le

#print axioms domain
#print axioms comparison
#print axioms spectrum
#print axioms stable_bound
end LogicUnity.CrossRepo.RoadmapCross
