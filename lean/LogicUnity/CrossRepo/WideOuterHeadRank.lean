import LogicUnity.CrossRepo.WideOuterHeadBody

/-! A completed outer word is discharged by an ordinal sum.
Any last capsule of size q releases only capsules of smaller
size and single first rows. A terminal condition is required
only for reachable copies of the same bare body. -/
namespace LogicUnity.CrossRepo.WideOuterHeadRank

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideOuterHeadTail WideOuterHeadPhase WideOuterHeadBody
open LogicUnity.CrossRepo.WideNativeCapsulePhase WideNativeCapsuleCopies WideNativeCapsuleCountdown
open LogicUnity.CrossRepo.WideNativeHeadFan (replicas replica_even)
open LogicUnity.CrossRepo.WideNativeEmptyLead
open LogicUnity.CrossRepo.WideNativeEmptyDescent (short_finish)
open LogicUnity.CrossRepo.WideHeadRowTrace
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideNativePortReduction (ranked_openings replay_ranked)
open LogicUnity.CrossRepo.RawNumericLeaves RawMacroLeaves RawLiteralReach RawBLPWellFormed
open LogicUnity.CrossRepo.RawCallOrder (StepR rawStep)
open LogicUnity.CrossRepo.WideNativeWordBudget

theorem reaches_valid {P Q : Pat} (path : Reaches P Q) (v : Valid P) : Valid Q := by
  induction path with
  | refl => exact v
  | tail _ edge ih =>
    obtain ⟨i,e⟩ := edge
    exact ih (raw_call_valid v e)

def phase {h d : ℕ} (C : Body h d) (w : List Symbol) : Phase h d :=
  let P := C.prefix++C.H.tape (C.prefix.length+1) w
  let j := P.length+1
  let r := firstRow C.H.s C.H.t C.H.a j
  have keep : C.prefix<+:(P++[r]) := (List.prefix_append ..).trans (List.prefix_append ..)
  have st : Stable P := tape_stable C.stable C.H (C.prefix.length+1) w
  { prefixRows := P
    a := C.H.a
    j := j
    s := C.H.s
    t := C.H.t
    g := C.H.g
    l := C.H.l
    p := C.H.p
    old := C.H.old
    ordered := by
      have eq := C.addr
      have pos := C.nonempty
      simp only [j,P,Body.prefix,List.length_append]
      omega
    addr := rfl
    firstOrder := C.H.firstOrder
    firstBelow := C.H.firstBelow
    leadOrder := C.H.leadOrder
    leadCut := C.H.leadCut
    leadBelow := C.H.leadBelow
    stable := stable_even_suffix st (rows_even C.H j .first)
    baseFirst := C.valid.starts.trans keep
    firstTrace := C.first.extend keep
    leadTrace := C.lead.extend keep }

theorem phase_head {h d : ℕ} (C : Body h d) (w : List Symbol) : phaseHead (phase C w)=C.H := by
  cases C
  rfl

theorem phase_built {h d : ℕ} (C : Body h d) (w : List Symbol) :
    BuiltOn (phase C w) (phase C w).prefixRows [] := by simp [BuiltOn,Head.tape]

theorem phase_j {h d : ℕ} (C : Body h d) (w : List Symbol) :
    (phase C w).j=C.prefix.length+1+width w := by
  change (C.prefix++C.H.tape (C.prefix.length+1) w).length+1=_
  rw [List.length_append,tape_length]
  omega

theorem opened_snoc {h d : ℕ} (C : Body h d) (w : List Symbol) (x : Symbol) :
    C.prefix++C.H.tape (C.prefix.length+1) (w++[x]) =
      (phase C w).prefixRows++C.H.rows (phase C w).j x := by
  rw [tape_append,phase_j]
  simp only [Head.tape,List.append_nil]
  rw [←List.append_assoc]
  rfl

theorem opened_first {h d : ℕ} (C : Body h d) (w : List Symbol) :
    Replay d (C.prefix++C.H.tape (C.prefix.length+1) (w++[.first])) (C.state w) := by
  let F := phase C w
  have keep : C.prefix<+:F.prefixRows := List.prefix_append ..
  have st : Stable F.prefixRows := tape_stable C.stable C.H (C.prefix.length+1) w
  have run := (C.first.extend keep).peel C.H.a F.j (by have := C.H.old; omega)
    st (C.valid.starts.trans keep)
  rw [opened_snoc]
  change Replay d (F.prefixRows++[firstRow C.H.s C.H.t C.H.a F.j]) (C.state w)
  have eq : F.prefixRows++[nodeRow C.H.a F.j]=C.state w := by
    unfold Body.state gate
    rw [show F.j=C.prefix.length+width w+1 by have := phase_j C w; change F.j=_ at this; omega]
    rfl
  rwa [eq] at run

theorem opened_capsule_zero {h d : ℕ} (C : Body h d) (w : List Symbol) :
    Replay (h+d+2) (C.prefix++C.H.tape (C.prefix.length+1) (w++[.capsule 0]))
      (headTarget (phase C w)) := by
  let F := phase C w
  have first := lead_to_short F.leadTrace F.a F.j (F.j+1) F.stable F.baseFirst
  have second := short_finish F.history F.stable F.baseFirst
  have e : C.prefix++C.H.tape (C.prefix.length+1) (w++[.capsule 0])=F.firstPrefix++[F.stem] := by
    rw [opened_snoc]
    simp only [Head.rows,replicas,List.append_nil,Phase.firstPrefix,Phase.first,Phase.stem,
      F,phase,List.append_assoc]
    rfl
  rw [e,←show h+1+(d+1)=h+d+2 by omega]
  exact first.append second

theorem opened_capsule_succ {h d : ℕ} (C : Body h d) (w : List Symbol) (q : ℕ) :
    Replay d (C.prefix++C.H.tape (C.prefix.length+1) (w++[.capsule (q+1)]))
      ((phase C w).pattern q) := by
  let F := phase C w
  have pre := F.first_kept q
  have r := (F.firstTrace.extend pre).peel F.j (F.j+2+q) (by have := F.ordered; omega)
    (F.band_stable q) (F.baseFirst.trans pre)
  have e : C.prefix++C.H.tape (C.prefix.length+1) (w++[.capsule (q+1)])=
      (F.prefixRows++F.band q)++[firstRow F.s F.t F.j (F.j+2+q)] := by
    rw [opened_snoc]
    simp only [Head.rows,Phase.band,Phase.first,Phase.stem,replicas,List.append_assoc]
    rfl
  rw [e]
  exact r

def BareTargets {h d : ℕ} (C : Body h d) (origin : Pat) : Prop :=
  ∀ D : Body h d,C.reads D→Reaches origin (D.state [])→Ranked (D.state [])

theorem ranked_from_bare {h d : ℕ} (C : Body h d) {origin : Pat} (valid : Valid origin)
    (targets : BareTargets C origin) :
    ∀ D : Body h d,∀ w,C.reads D→Reaches origin (D.state w)→Ranked (D.state w) := by
  have all : ∀ U : Body h d×List Symbol,
      C.reads U.1→Reaches origin (U.1.state U.2)→Ranked (U.1.state U.2) := by
    apply induction_on_word (fun U : Body h d×List Symbol=>U.2.map Symbol.weight)
    rintro ⟨D,w⟩ less originD path
    change C.reads D at originD
    change Reaches origin (D.state w) at path
    change Ranked (D.state w)
    cases w using List.reverseRecOn with
    | nil => exact targets D originD path
    | append_singleton w x _ =>
      apply ranked_openings (D.limit (w++[x]))
      intro m
      obtain ⟨V,read,e⟩ := outer_open D (w++[x]) (reaches_valid path valid) m
      have sourceV := Body.reads_trans originD read
      have progressed := path.trans (Reaches.openAt (D.limit (w++[x])) e)
      have narrower (z : List Symbol) (sz : ∀ y∈z,y.weight<x.weight)
          (pathV : Reaches origin (V.state (w++z))) : Ranked (V.state (w++z)) := by
        apply less (V,w++z) _ sourceV pathV
        simp only [List.map_append,List.map_singleton]
        apply Replaces.last
        intro k hk
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
        exact sz y hy
      cases x with
      | first =>
        have r := opened_first V w
        have pathV := progressed.trans (replay_reaches r)
        have endRank := narrower [] (by simp) (by simpa only [List.append_nil] using pathV)
        exact ⟨_,e,replay_ranked r (by simpa only [List.append_nil] using endRank)⟩
      | capsule q =>
        let F := phase V w
        have t (B : ℕ) (below : B<q+1) : OuterTargets (phaseHead F) F.prefixRows B origin := by
          intro z sz reach
          have shape : gate (phaseHead F) F.prefixRows z=V.state (w++z) := by
            rw [show phaseHead F=V.H from phase_head V w,Body.state,gate_append]
            rfl
          rw [shape] at reach ⊢
          exact narrower z (fun y hy=>(sz y hy).trans_lt below) reach
        cases q with
        | zero =>
          have r := opened_capsule_zero V w
          have child := target_ranked (phase_built V w) (by simp [WideOuterHeadPhase.Small]) (t 0 (by decide))
            (progressed.trans (replay_reaches r))
          exact ⟨_,e,replay_ranked r child⟩
        | succ q =>
          have r := opened_capsule_succ V w q
          have child := phase_ranked_from_tails q F [] (phase_built V w) (by simp [WideOuterHeadPhase.Small])
            (le_rfl : q+1≤q+1) (t (q+1) (by omega)) (progressed.trans (replay_reaches r))
          exact ⟨_,e,replay_ranked r child⟩
  exact fun D w=>all (D,w)

end LogicUnity.CrossRepo.WideOuterHeadRank

#print axioms LogicUnity.CrossRepo.WideOuterHeadRank.ranked_from_bare
