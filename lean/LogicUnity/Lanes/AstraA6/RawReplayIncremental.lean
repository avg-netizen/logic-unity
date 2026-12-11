import LogicUnity.Lanes.AstraA6.RawReplayFastPath

/-! A checked replay needs no repeat certification of the stable
old prefix. New rows are checked at their actual positions only. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

def ReplayLocallyChecked (P : Pat) : Prop :=
  ∀ i<P.length, replayLocalAt P i=true

theorem replayLocalAt_prefix {P Q : Pat} (h : P<+:Q) {i : ℕ} (ip : i<P.length) :
    replayLocalAt Q i=replayLocalAt P i := by
  obtain ⟨B,rfl⟩ := h
  unfold replayLocalAt
  rw [List.getD_append _ _ _ _ ip]
  let r := P.getD i ([],0)
  let hi := r.1.getD r.2 0
  change (!suitable r.1 || decide (hi≤r.1.getD (r.2-1) 0 ∨
    (hi ≤ i + 1) ∧ fromEnd ((P++B).getD (hi-1) ([],0)).1 3≤r.1.getD (r.2-1) 0))=_
  by_cases hp : (hi ≤ i + 1)
  · rw [List.getD_append _ _ _ _ (by omega : hi-1<P.length)]
  · change _ = (!suitable r.1 || decide (hi≤r.1.getD (r.2-1) 0 ∨
      (hi ≤ i + 1) ∧ fromEnd (P.getD (hi-1) ([],0)).1 3≤r.1.getD (r.2-1) 0))
    simp [hp]

def replayNewLocalChecks (base : ℕ) (Q : Pat) : Bool :=
  (List.range (Q.length-base)).all (fun i=>replayLocalAt Q (base+i))

theorem replayNewLocalChecks_sound {P Q C : Pat} (pc : P<+:C) (qc : Q<+:C)
    (old : ReplayLocallyChecked P) (new : replayNewLocalChecks P.length Q=true) :
    ReplayLocallyChecked Q := by
  intro i iq
  by_cases ip : i<P.length
  · rw [←replayLocalAt_prefix qc iq,replayLocalAt_prefix pc ip]
    exact old i ip
  · let j := i-P.length
    have jlen : j<Q.length-P.length := by dsimp [j]; omega
    have h := List.all_eq_true.mp new j (List.mem_range.mpr jlen)
    change replayLocalAt Q (P.length+j)=true at h
    rw [show P.length+j=i by dsimp [j]; omega] at h
    exact h

structure RawReplayFrame where
  before : Pat
  last : Row × ℕ
  deriving Repr

def RawReplayFrame.raw (F : RawReplayFrame) : Pat := F.before++[F.last]

def RawReplayFrame.Good (F : RawReplayFrame) : Prop := ReplayLocallyChecked F.before

/-- Only checks new prefix rows after copying and completion; a
failed guard produces no claim for that step. -/
def RawReplayFrame.step (F : RawReplayFrame) : Option RawReplayFrame := do
  let B ← replayCopiedSuffix F.before F.last
  if Raw.kind F.raw≠.M then none else
    let Q := replayCompleteSuffix F.before B
    let T ← Q.getLast?
    let P := Q.dropLast
    if replayNewLocalChecks F.before.length P then some ⟨P,T⟩ else none

theorem RawReplayFrame.step_sound {F G : RawReplayFrame} (good : F.Good)
    (sg : F.step=some G) :
    G.Good ∧ Raw.case F.raw=.M ∧ M F.raw=some G.raw := by
  unfold step at sg
  obtain ⟨B,cb,sg⟩ := Option.bind_eq_some_iff.mp sg
  by_cases kind : Raw.kind F.raw=.M
  · have notne : ¬(Raw.kind F.raw ≠ .M) := fun h=>h kind
    rw [if_neg notne] at sg
    let Q := replayCompleteSuffix F.before B
    change (Q.getLast?.bind fun T=>if replayNewLocalChecks F.before.length Q.dropLast then
      some ⟨Q.dropLast,T⟩ else none)=some G at sg
    obtain ⟨T,last,sg⟩ := Option.bind_eq_some_iff.mp sg
    by_cases new : replayNewLocalChecks F.before.length Q.dropLast=true
    · simp only [new,if_true,Option.some.injEq] at sg
      subst G
      have qc := List.dropLast_prefix Q
      have pc := replay_complete_suffix_prefix F.before B
      have rawQ : Q.dropLast++[T]=Q := List.dropLast_append_getLast? T (by simp [last])
      have cpy : copied F.raw=some (F.before++B) := by
        rw [raw,replay_copied_suffix_agrees,cb,Option.map_some]
      have nz : F.raw.length≠2 := by
        intro eq
        simp [copied,eq] at cpy
      refine ⟨replayNewLocalChecks_sound pc qc good new,?_,?_⟩
      · simp [Raw.case,nz,cpy,kind]
      · change M (F.before++[F.last])=some (Q.dropLast++[T])
        rw [←replay_stable_move_agrees _ _ (replay_local_checks_stable _ good)]
        rw [rawQ]
        change replayStableMove F.before F.last=some (replayCompleteSuffix F.before B)
        simp only [replayStableMove,cb,Option.map_some]
    · simp [new] at sg
  · simp [kind] at sg

def RawReplayFrame.run : ℕ → RawReplayFrame → Option RawReplayFrame
  | 0,F=>some F
  | n+1,F=>F.step.bind (run n)

theorem RawReplayFrame.run_sound {n : ℕ} {F G : RawReplayFrame} (good : F.Good)
    (H : F.run n=some G) : G.Good ∧ moves n F.raw=some G.raw := by
  induction n generalizing F G with
  | zero=>
    change some F=some G at H
    obtain rfl := Option.some.inj H
    exact ⟨good,rfl⟩
  | succ n ih=>
    change F.step.bind (run n)=some G at H
    obtain ⟨U,step,run⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨gu,ks,mu⟩ := step_sound good step
    obtain ⟨gg,eq⟩ := ih gu run
    exact ⟨gg,by rw [moves,ks,if_pos rfl,mu,Option.bind_some,eq]⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.RawReplayFrame.run_sound
