import LogicUnity.CrossRepo.RealizeCompletionReverseProof
import LogicUnity.CrossRepo.RealizeCompletionRepair

/-! Reading of A-R2442 to A-R2444: the statement in plain terms, and what holds for charts that are *least* and not only minimal. -/
set_option autoImplicit false
namespace WitnessRead
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RealizeCompletion
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed LaverFBridge
open RealizeTapeRecognition RealizeQiTrace
open AppDyadicCritical (Leveled)
open RoadmapFront (MinimalChart front exact_front)

/-- Pointwise ≤ for lists of the same length. -/
abbrev Le (xs ys : List ℕ) := List.Forall₂ (· ≤ ·) xs ys

/-- A chart below all charts of the tape. -/
def LeastChart (P : Pat) (xs : List ℕ) := Admitted P xs ∧ ∀ ys, Admitted P ys → Le xs ys

/-- The counterexample without `front`, `Step` and `target`: a valid tape, a suitable row with a request, a minimal chart of the full completion, and
a chart of the old tape strictly below its projection. -/
theorem plain (H : Leveled) : ∃ (P : Pat) (k : ℕ) (h : k < P.length), Valid P ∧ suitable P[k].1 = true ∧ requests P k ≠ [] ∧
    ∃ zs, MinimalChart (fullcomp P (k+1)) zs ∧ Admitted P (project P k zs) ∧
      ∃ ys, Admitted P ys ∧ Le ys (project P k zs) ∧ ys ≠ project P k zs := by
  obtain ⟨P,k,s,zs,m,n⟩ := ReverseExample.reverse_false H
  have c := (exact_front H).mp m
  have a := s.projected H c.1
  obtain ⟨ys,f,le⟩ := front_below H a
  exact ⟨P,k,s.fit,s.valid,s.suit,s.active,zs,c,a,ys,((exact_front H).mp f).1,le,fun e => n (e ▸ f)⟩

/-- **For least charts the reverse direction holds**: a least chart of a completion projects to a least chart. -/
theorem least_projects (H : Leveled) {P : Pat} {k : ℕ} (s : Step P k) {zs : List ℕ}
    (l : LeastChart (fullcomp P (k+1)) zs) : LeastChart P (project P k zs) := by
  refine ⟨s.projected H l.1,fun xs a => ?_⟩
  obtain ⟨ms,m,le⟩ := front_below H a
  obtain ⟨ys,f,e⟩ := s.front_onto m
  have g := (exact_front H).mp f
  have q : zs = ys := g.2 zs l.1 (l.2 ys g.1)
  rw [q,e]
  exact le

/-- So the tape of the counterexample has a completion without a least chart. -/
theorem none_least (H : Leveled) : ∃ (P : Pat) (k : ℕ), Step P k ∧ ¬ ∃ zs, LeastChart (fullcomp P (k+1)) zs := by
  obtain ⟨P,k,s,zs,m,n⟩ := ReverseExample.reverse_false H
  refine ⟨P,k,s,fun ⟨ws,l⟩ => n ?_⟩
  have g := (exact_front H).mp m
  have q : ws = zs := g.2 ws l.1 (l.2 zs g.1)
  subst q
  have p := least_projects H s l
  exact (exact_front H).mpr ⟨p.1,fun ys a d => by
    have b := p.2 ys a
    exact List.forall₂_eq_eq_eq ▸ (List.forall₂_iff_get.mpr ⟨d.length_eq,fun i h h' =>
      le_antisymm ((List.forall₂_iff_get.mp d).2 i h h') ((List.forall₂_iff_get.mp b).2 i h' h)⟩)⟩

-- the completed row on a small case, against the text of the definition: row 4 of a tape with one request
#eval requests ReverseExample.tape 38
#eval (ReverseExample.tape.length, (fullcomp ReverseExample.tape 39).drop 37)
#eval ReverseExample.tape.drop 33
end WitnessRead
#print axioms WitnessRead.plain
#print axioms WitnessRead.least_projects
#print axioms WitnessRead.none_least
#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.obstruction
