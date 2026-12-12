import LogicUnity.CrossRepo.WideOuterHeadTail

/-! Follow the true nested openings at the most recent
capsule. Each surviving copy is recorded in the outer word.
The inner phase can be discharged using only outer targets
with a bounded maximum new capsule size. -/
namespace LogicUnity.CrossRepo.WideOuterHeadPhase

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCapsulePhase WideNativeCapsuleCopies WideNativeCapsuleCountdown
open LogicUnity.CrossRepo.WideNativeHeadFan (replicas replica_even replica_length first_fan)
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.WideNativeArchiveCarrier (lead)
open LogicUnity.CrossRepo.WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideOuterHeadTail
open LogicUnity.CrossRepo.WideNativePortReduction (ranked_openings replay_ranked)
open LogicUnity.CrossRepo.RawNumericLeaves RawMacroLeaves RawLiteralReach
open LogicUnity.CrossRepo.WideHeadRowTrace

theorem tape_first (H : Head) (j n : ℕ) :
    H.tape j (List.replicate n .first)=replicas H.s H.t H.a j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tape_replicate_snoc,ih,replicas]
    simp [Head.rows,Symbol.width]

def BuiltOn {h d : ℕ} (F : Phase h d) (P : Pat) (w : List Symbol) : Prop :=
  F.prefixRows=P++(phaseHead F).tape (P.length+1) w

theorem BuiltOn.slot {h d : ℕ} {F : Phase h d} {P : Pat} {w : List Symbol} (on : BuiltOn F P w) :
    F.j=P.length+1+width w := by
  have l := F.addr
  rw [on,List.length_append,tape_length] at l
  omega

theorem BuiltOn.copy {h d : ℕ} {F : Phase h d} {P : Pat} {w : List Symbol} (on : BuiltOn F P w)
    (q b : ℕ) :
    BuiltOn (F.copy q b) P (w++List.replicate b (.capsule q)) := by
  unfold BuiltOn
  rw [phase_prefix,phaseHead_copy,tape_append,←on.slot,on,List.append_assoc]

theorem target_is_limit {h d : ℕ} (F : Phase h d) : case (headTarget F)=.limit := by
  obtain ⟨D,e⟩ := F.baseFirst
  have pos : F.j≠0 := by have := F.ordered; omega
  unfold headTarget
  change base++D=F.firstPrefix at e
  rw [←e,case_node]
  simp [pos]

theorem target_opens {h d : ℕ} {F : Phase h d} {P : Pat} {w : List Symbol}
    (on : BuiltOn F P w) (m : ℕ) :
    let z := List.replicate (WideNativePortWarmLanding.copies m) Symbol.first
    ∃ Q,E (headTarget F) (m+1)=some Q ∧ Replay d Q (gate (phaseHead F) P (w++z)) := by
  let b := WideNativePortWarmLanding.copies m
  have pos : 0<b := by
    unfold b WideNativePortWarmLanding.copies
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  have len : F.firstPrefix.length=F.j := by
    simp only [Phase.firstPrefix,List.length_append,List.length_singleton,F.addr]
  have ⟨e,_⟩ := first_fan F.firstOrder F.firstBelow F.ordered len F.first_present m
  let R := F.firstPrefix++replicas F.s F.t F.a (F.j+1) (b-1)
  have stable : Stable R := stable_even_suffix F.stable (replica_even _ _ _ _ _)
  have pre : F.firstPrefix<+:R := List.prefix_append ..
  have peel := (F.firstTrace.extend pre).peel F.a (F.j+b)
    (by have := F.old; omega) stable (F.baseFirst.trans pre)
  change E (headTarget F) (m+1)=some (R++[firstRow F.s F.t F.a (F.j+b)]) at e
  refine ⟨_,e,?_⟩
  have joined : R=P++(phaseHead F).tape (P.length+1) (w++List.replicate b .first) := by
    rw [tape_append,←on.slot,tape_first]
    change (F.prefixRows++[firstRow F.s F.t F.a F.j])++replicas F.s F.t F.a (F.j+1) (b-1)=_
    conv_rhs => rw [←List.append_assoc]
    have shape : F.prefixRows=P++(phaseHead F).tape (P.length+1) w := on
    rw [←shape,List.append_assoc]
    congr 1
    conv_rhs => rw [show b=(b-1)+1 by omega]
    exact (WideNativeHeadFan.replicas_front _ _ _ _ _).symm
  have widthSum : width (w++List.replicate b .first)=width w+b := by simp [width,Symbol.width]
  unfold gate
  rw [←joined,widthSum,show P.length+(width w+b)+1=F.j+b by have := on.slot; omega]
  exact peel

def Small (B : ℕ) (w : List Symbol) : Prop := ∀ x∈w,x.weight≤B

theorem small_repeat {x : Symbol} {B : ℕ} (hx : x.weight≤B) (n : ℕ) :
    Small B (List.replicate n x) := by
  intro y hy
  have defn := List.eq_of_mem_replicate hy
  rwa [defn]

theorem small_append {u v : List Symbol} {B : ℕ} (a : Small B u) (b : Small B v) : Small B (u++v) := by
  intro x hx
  rcases List.mem_append.mp hx with e|e
  · exact a x e
  · exact b x e

def OuterTargets (H : Head) (P : Pat) (B : ℕ) (root : Pat) : Prop :=
  ∀ w,Small B w→Reaches root (gate H P w)→Ranked (gate H P w)

theorem target_ranked {P origin : Pat} {B h d : ℕ} {F : Phase h d} {w : List Symbol}
    (on : BuiltOn F P w) (steps : Small B w)
    (ranked : OuterTargets (phaseHead F) P B origin) (path : Reaches origin (headTarget F)) :
    Ranked (headTarget F) := by
  apply ranked_openings (target_is_limit F)
  intro m
  obtain ⟨Q,e,run⟩ := target_opens on m
  have actual := (path.trans (Reaches.openAt (target_is_limit F) e)).trans (replay_reaches run)
  exact ⟨Q,e,replay_ranked run (ranked _ (small_append steps (small_repeat (Nat.zero_le B) _)) actual)⟩

theorem phase_ranked_from_tails {P origin : Pat} {B h d : ℕ} :
    ∀ q (F : Phase h d) (w : List Symbol),BuiltOn F P w→Small B w→q+1≤B→
      OuterTargets (phaseHead F) P B origin→Reaches origin (F.pattern q)→Ranked (F.pattern q)
  | 0,F,w,on,steps,fits,ranked,path => by
    apply ranked_openings (F.is_limit 0)
    intro m
    let b := WideNativePortWarmLanding.copies m
    obtain ⟨Q,e,run⟩ := zero_child F m
    have actual := (path.trans (Reaches.openAt (F.is_limit 0) e)).trans (replay_reaches run)
    have target := target_ranked (on.copy 0 b)
      (small_append steps (small_repeat fits b)) (by simpa only [phaseHead_copy] using ranked) actual
    exact ⟨Q,e,replay_ranked run target⟩
  | q+1,F,w,on,steps,fits,ranked,path => by
    apply ranked_openings (F.is_limit (q+1))
    intro m
    let b := WideNativePortWarmLanding.copies m
    obtain ⟨Q,e,run⟩ := positive_child F q m
    have actual := (path.trans (Reaches.openAt (F.is_limit (q+1)) e)).trans (replay_reaches run)
    have all := phase_ranked_from_tails q (F.copy (q+1) b) _ (on.copy (q+1) b)
      (small_append steps (small_repeat fits b)) (by omega)
      (by simpa only [phaseHead_copy] using ranked) actual
    exact ⟨Q,e,replay_ranked run all⟩

end LogicUnity.CrossRepo.WideOuterHeadPhase
