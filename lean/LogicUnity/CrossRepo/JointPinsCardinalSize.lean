import LogicUnity.CrossRepo.JointPinsCardinalRoom

/-!
# Bounded initial intervals of full cardinality

Code the part of each subset of the base lying below a variable cut.
Normality ensures that the codes at each cut are bounded in the base.
The resulting unary values distinguish all subsets and lie in one
bounded interval strictly below the first omitted seed.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

abbrev Parts (b : Ω) := {A : Set Ω // A ⊆ Set.Iio b}

theorem parts_constant (M : NormalMeasure Ω) (b : Ω) (f : Ω → Parts b) :
    ∃ t, {a | f a = t} ∈ M.U := by
  let B := {i : Ω | {a | i ∈ (f a).val} ∈ M.U}
  have h : B ⊆ Set.Iio b := by
    intro i hi
    obtain ⟨a,m⟩ := M.U.nonempty_of_mem hi
    exact (f a).property m
  let H (i : Ω) := {a | i ∈ (f a).val ↔ i ∈ B}
  have u (i : Ω) : H i ∈ M.U := by
    rcases M.U.mem_or_compl_mem {a | i ∈ (f a).val} with e|e
    · exact Filter.mem_of_superset e fun a m => ⟨fun _ => e,fun _ => m⟩
    have n : i ∉ B := Ultrafilter.compl_mem_iff_notMem.mp e
    exact Filter.mem_of_superset e fun _ m => iff_of_false m n
  refine ⟨⟨B,h⟩,Filter.mem_of_superset (M.U.inter_mem (M.tail b) (M.diag H u)) ?_⟩
  rintro a ⟨l,v⟩
  change f a = ⟨B,h⟩
  apply Subtype.ext
  ext i
  rcases lt_or_ge i b with e|e
  · exact v i (e.trans l)
  exact iff_of_false (fun m => e.not_gt ((f a).property m)) (fun m => e.not_gt (h m))

theorem bounded_codes (M : NormalMeasure Ω) (b : Ω) :
    ∃ (e : Parts b ↪ Ω) (u : Ω), ∀ q, e q < u := by
  classical
  have l : #(Parts b) < #Ω := by
    by_contra! h
    obtain ⟨f⟩ := h
    obtain ⟨t,v⟩ := parts_constant M b f
    obtain ⟨a,i⟩ := M.U.nonempty_of_mem v
    obtain ⟨d,j',e⟩ := M.above v a
    exact e.ne (f.injective (Eq.trans i (Eq.symm j')))
  obtain ⟨e⟩ := l.le
  refine ⟨e,?_⟩
  by_contra! h
  choose f hf using h
  obtain ⟨t,v⟩ := parts_constant M b f
  obtain ⟨a,i,r⟩ := M.above v (e t)
  exact r.not_ge ((hf a).trans_eq (congrArg e i))

theorem below_unary {p : I} (l : p < s 1) :
    ∃ f, unaryAt M 0 f = p := by
  obtain ⟨F,rfl⟩ := exists_arity_le_of_lt_seed M l
  refine ⟨fun a => F (fun _ => a),?_⟩
  exact congrArg (cls M 1) (funext fun xs => congrArg F (funext fun i => by
    rw [show i = Fin.last 0 from Subsingleton.elim _ _]))

theorem unary_eq {f g : Ω → Ω} :
    unaryAt M 0 f = unaryAt M 0 g ↔ {a | f a = g a} ∈ M.U :=
  cls_eq (M:=M) (N:=1) (g:=fun w => f (w (Fin.last 0))) (h:=fun w => g (w (Fin.last 0)))

variable (M)

theorem large_interval :
    ∃ t < s 1, #(Set.Iio t) = 2 ^ #Ω := by
  classical
  haveI := infinite_base M
  choose e c h using bounded_codes M
  let t := unaryAt M 0 c
  have l : t < s 1 := unaryAt_lt_nextSeed M 0 c
  let init (A : Set Ω) (a : Ω) : Parts a := ⟨A ∩ Set.Iio a,Set.inter_subset_right⟩
  let f (A : Set Ω) (a : Ω) := e a (init A a)
  let v (A : Set Ω) : Set.Iio t := ⟨unaryAt M 0 (f A),unary_lt.mpr
    (Filter.mem_of_superset Filter.univ_mem fun a _ => h a _)⟩
  have inj : Function.Injective v := by
    intro A B u
    have q := unary_eq.mp (congrArg Subtype.val u :
      unaryAt M 0 (f A) = unaryAt M 0 (f B))
    ext i
    obtain ⟨a,m,w⟩ := M.above q i
    have r : A ∩ Set.Iio a = B ∩ Set.Iio a := congrArg Subtype.val ((e a).injective m)
    exact ⟨fun z => (show i ∈ B ∩ Set.Iio a from r ▸ (show i ∈ A ∩ Set.Iio a from ⟨z,w⟩)).1,
      fun z => (show i ∈ A ∩ Set.Iio a from r.symm ▸ (show i ∈ B ∩ Set.Iio a from ⟨z,w⟩)).1⟩
  refine ⟨t,l,le_antisymm ?_ ?_⟩
  · have sub : Set.Iio t ⊆ Set.range (unaryAt M 0) := by
      intro p hp
      exact below_unary (lt_trans hp l)
    rw [← power_self_eq (aleph0_le_mk Ω),power_def]
    exact (mk_le_mk_of_subset sub).trans mk_range_le
  rw [← mk_set]
  exact mk_le_of_injective inj

/-- One bounded interval of size 2^κ can be fixed on the input side
before the arbitrary high tests are supplied. -/
theorem large_signed :
    ∃ t < s 1, #(Set.Iio t) = 2 ^ #Ω ∧
      ∀ F : Set I, #F ≤ #Ω → Signed (Set.Iio t ∪ F) := by
  obtain ⟨t,l,m⟩ := large_interval M
  refine ⟨t,l,m,fun F b => ?_⟩
  obtain ⟨r,e,d⟩ := (thin_small b).with_lower (b.trans_lt (seed_cof_lower M)) l
  exact ⟨r,d,e⟩

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.parts_constant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.bounded_codes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.large_interval
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.large_signed
