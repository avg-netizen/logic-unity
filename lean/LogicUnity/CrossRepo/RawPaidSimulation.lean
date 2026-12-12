import LogicUnity.CrossRepo.RawRankBound

/-! Rank comparison does not require two literal charts to
use the same branch numbers. At a limit the simulated
chart's children may be sent to any children of the other
chart. Matching all paid cases gives a rank upper bound;
matching both ways gives exact raw-rank equivalence. -/
namespace LogicUnity.CrossRepo.RawPaidSimulation

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawRankBound

structure Simulation (R : Pat→Pat→Prop) : Prop where
  case_eq : ∀ {P Q},R P Q→case P=case Q
  drop : ∀ {P Q},R P Q→(case Q=.del ∨ case Q=.successor)→R P.dropLast Q.dropLast
  transient : ∀ {P Q T},R P Q→case Q=.M→M Q=some T→∃ S,M P=some S ∧ R S T
  opening : ∀ {P Q},R P Q→case Q=.limit→∀ m,∃ n S T,
    E P (m+1)=some S ∧ E Q (n+1)=some T ∧ R S T

theorem Simulation.upper {R : Pat→Pat→Prop} (S : Simulation R)
    {P Q : Pat} {α : Ordinal.{0}} (aligned : R P Q) (rank : HasRankRaw Q α) :
    Bounded α P := by
  induction rank generalizing P with
  | zero c =>
    exact ⟨0,.zero ((S.case_eq aligned).trans c),le_rfl⟩
  | del c child ih =>
    obtain ⟨a,h,le⟩ := ih (S.drop aligned (Or.inl c))
    exact ⟨a,.del ((S.case_eq aligned).trans c) h,le⟩
  | succ c child ih =>
    obtain ⟨a,h,le⟩ := ih (S.drop aligned (Or.inr c))
    refine ⟨a+1,.succ ((S.case_eq aligned).trans c) h,?_⟩
    gcongr
  | trans c move child ih =>
    obtain ⟨P',image,next⟩ := S.transient aligned c move
    obtain ⟨a,h,le⟩ := ih next
    exact ⟨a,.trans ((S.case_eq aligned).trans c) image h,le⟩
  | lim f T c move child ih =>
    apply bound_openings ((S.case_eq aligned).trans c)
    intro m
    obtain ⟨n,P',Q',arm,arm',next⟩ := S.opening aligned c m
    have eq : T n=Q' := Option.some.inj ((move n).symm.trans arm')
    rw [←eq] at next
    obtain ⟨a,h,le⟩ := ih n next
    exact ⟨P',arm,⟨a,h,le.trans (Ordinal.le_iSup f n)⟩⟩

theorem exact_of_two {R : Pat→Pat→Prop} (left : Simulation R)
    (right : Simulation (fun P Q=>R Q P))
    {P Q : Pat} (related : R P Q) {α : Ordinal.{0}} :
    HasRankRaw P α↔HasRankRaw Q α := by
  constructor
  · intro p
    obtain ⟨β,q,b⟩ := right.upper related p
    obtain ⟨γ,p',c⟩ := left.upper related q
    have eq : γ=α := hasRankRaw_unique p' p
    exact (le_antisymm b (eq ▸ c)) ▸ q
  · intro q
    obtain ⟨β,p,b⟩ := left.upper related q
    obtain ⟨γ,q',c⟩ := right.upper related p
    have eq : γ=α := hasRankRaw_unique q' q
    exact (le_antisymm b (eq ▸ c)) ▸ p

end LogicUnity.CrossRepo.RawPaidSimulation

#print axioms LogicUnity.CrossRepo.RawPaidSimulation.exact_of_two
