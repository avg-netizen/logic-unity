import LogicUnity.Lanes.AstraA9.TapeReduce

namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawRelativeClosure RawUnderExact RawCallOrder
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower (Safe)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
variable {P Q : Pat}

def twins := eight++[face 0 1 2 3 5 7 9]

def restart := eight++[w5 0 1 2 9,w4 2 9 10,w6 0 1 2 9 11,
    seven 0 1 2 9 11 12,w6 0 1 2 11 13,face 0 1 2 9 11 13 14]

def inner := restart.dropLast++[w4 11 13 14,w5 11 13 14 15,w4 14 15 16,
    w6 11 13 14 15 17,seven 11 13 14 15 17 18,w6 11 13 14 17 19]

def inside := inner++[face 11 13 14 15 17 19 20]

private theorem crop (u : Under post P) (n : ℕ)
    (e : (rawStep P 0).map (List.take n)=some Q) (b : base <+: Q) : Under post Q := by
  obtain ⟨Y,h,rfl⟩ := Option.map_eq_some_iff.mp e
  exact .pre (.step u ⟨0,h⟩) (List.take_prefix ..) b

theorem twins_under : Under post twins := by
  have a : Under post (eight++[w5 5 7 8 9]) :=
    .pre .self (List.prefix_append ..) (by decide)
  have b : Under post (eight++[w6 0 1 2 8 9]) := .step a ⟨0,by decide⟩
  exact .step b ⟨0,by decide⟩

theorem twins_live : Live twins (.level 5 7 8) ∧ Live twins (.level 5 7 9) :=
  ⟨eight_book.2.add (by decide),.fresh rfl .faceLevel⟩

theorem no_push_twins (l : Two.Param.Level Two.Param.ground)
    (m : Two.Param.Level Two.Param.ground.push) (prev : m.prev=l)
    (c : l.c=8) : m.h≠5 := by
  have h : m.prev.c<m.h := m.hh
  rw [prev,c] at h
  omega

theorem return_three : Under post (eight++[w6 0 1 2 3 9]) := by
  have a : Under post (eight++[w4 5 7 9]) := .step twins_under ⟨0,by decide⟩
  have b : Under post (eight++[w6 0 1 2 7 9]) := crop a 9 (by decide) (by decide)
  have c : Under post (eight++[w6 0 1 2 5 9]) := crop b 9 (by decide) (by decide)
  have d : Under post (eight++[w6 0 1 2 3 9]) := crop c 9 (by decide) (by decide)
  exact d

theorem restart_under : Under post restart := .step return_three ⟨0,by decide⟩

theorem inside_under : Under post inside := .step restart_under ⟨0,by decide⟩

theorem inside_read :
    Raw.case inside=.M ∧ span inner 14 15=[w4 11 13 14] ∧
    M inside=some (inner++[w4 17 19 20]) ∧
    span inner 19 20=[w6 11 13 14 17 19] ∧
    M (inner++[w4 17 19 20])=some (inner++[w6 11 13 14 19 20]) := by
  decide

/-- No one choice of the external name handles both 11 and 13. -/
theorem two_external (h : ℕ) : ¬ Safe h 14 (span inner 14 15) := by
  rw [inside_read.2.1]
  intro s
  have a := (s _ (List.mem_singleton_self _)).1
  have := a 11 (by decide)
  have := a 13 (by decide)
  omega

/-- The second interval passes Clear in place but cannot be a ground block.
Its first three names need the earlier context. -/
theorem receiver :
    Two.Param.Clear 17 19 (span inner 19 20) ∧
    ¬ Two.Param.Block Two.Param.ground () 17 19 (span inner 19 20) := by
  rw [inside_read.2.2.2.1]
  constructor
  · simp [Two.Param.Clear,w6,suitable]
  intro q
  have a := Two.Param.ground_safe q (by decide) (by decide)
  have h := (a _ (List.mem_singleton_self _)).1 14 (by decide)
  omega

theorem second_gap : ¬ Two.Param.Clear 3 5 (span six 5 7) := by
  intro q
  have h := (q (seven 0 1 2 3 5 6) (by decide)).2 (by decide)
  exact absurd h (by decide)

def saved : Two.Param.Level Two.Param.ground :=
  ⟨(),11,13,14,by decide,by decide,by decide⟩

theorem pushed_receiver :
    Two.Param.Block Two.Param.ground.push saved 17 19 (span inner 19 20) := by
  rw [inside_read.2.2.2.1]
  exact Two.Param.node Two.Param.ground_persistent saved 17 19

/-- Both higher double clauses can read a whole copy of the first eight
rows minus the first row. -/
def longBase := restart++[w5 0 1 2 15,w4 2 15 16,w6 0 1 2 15 17,
    seven 0 1 2 15 17 18,w6 0 1 2 17 19,face 0 1 2 15 17 19 20]

def longFacePrefix := longBase.dropLast++Two.body 17 19 20 eight++
    [w5 17 19 20 27,w4 20 27 28,w6 17 19 20 27 29,seven 17 19 20 27 29 30,w6 17 19 20 29 31]

def longCapPrefix := eight++[w5 0 1 2 9,w4 2 9 10,w5 0 1 2 11,w6 0 1 2 11 12]++
    Two.body 11 12 13 eight++[w5 11 12 13 20,w6 11 12 13 20 21]

theorem long_face :
    let X := longFacePrefix++[face 17 19 20 27 29 31 32]
    Under post X ∧ Raw.case X=.M ∧ M X=some (longFacePrefix++Two.body 29 31 32 eight) := by
  have u : Under post longBase := by
    have e : (rawStep (eight++[w6 0 1 2 3 9]) 1).map (List.take 20)=some longBase := by decide
    obtain ⟨Y,h,d⟩ := Option.map_eq_some_iff.mp e
    exact .pre (.step return_three ⟨1,h⟩) (d ▸ List.take_prefix ..) (by decide)
  exact ⟨.step u ⟨0,by decide⟩,by decide,by decide⟩

theorem long_cap :
    let X := longCapPrefix++[seven 11 12 13 20 21 22]
    Under post X ∧ Raw.case X=.M ∧ M X=some (longCapPrefix++Two.body 20 21 22 eight) := by
  have p : Under post (eight++[w5 0 1 2 9,w4 2 9 10,w6 0 1 2 9 11]) :=
    .pre restart_under (by decide) (by decide)
  have q : Under post (eight++[w5 0 1 2 9,w4 2 9 10,w5 0 1 2 11,w4 2 11 12]) :=
    .step p ⟨0,by decide⟩
  have z : Under post (eight++[w5 0 1 2 9,w4 2 9 10,w5 0 1 2 11,w6 0 1 2 11 12,
      seven 0 1 2 11 12 13]) := .step q ⟨0,by decide⟩
  have y : Under post (longCapPrefix.dropLast++[w4 13 20 21]) := .step z ⟨0,by decide⟩
  exact ⟨.step y ⟨0,by decide⟩,by decide,by decide⟩

end LogicUnity.Lanes.AstraA9.Tape
