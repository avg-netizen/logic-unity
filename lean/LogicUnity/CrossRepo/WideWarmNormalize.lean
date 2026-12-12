import LogicUnity.CrossRepo.WideWarmBottom

/-! The complete second literal normalization of the wide
seed, for every positive sibling path and original width. -/
namespace LogicUnity.CrossRepo.WideWarmNormalize

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmRun WideWarmSweep WideWarmBottom
open LogicUnity.CrossRepo.WideWarmBottomSource WideWarmExit WideMixedLimit WideNormalizationTrace
open LogicUnity.CrossRepo.WideSiblingDrain WideNextFrame WideNextLimit WideCompletionWord
open LogicUnity.CrossRepo.WideArchive (Slice)

structure MixedShape (Q : Pat) where
  prefixRows : Pat
  u : ℕ
  v : ℕ
  lastOwner : ℕ
  start : ℕ
  lo : 3<u
  uv : u<v
  older : v+2<lastOwner
  before : lastOwner<start
  start_at : prefixRows.length+1=start
  stable : Stable prefixRows
  base_in_prefix : base<+:prefixRows
  native : (⟨v,[([0,1,2,u,v,v+1],3)]⟩ : Slice).Present prefixRows
  windowData : BottomWindow prefixRows lastOwner start
  base_in_older : base<+:windowData.older
  native_older : (⟨v,[([0,1,2,u,v,v+1],3)]⟩ : Slice).Present windowData.older
  shape : Q=mixedLimit prefixRows u v lastOwner start

theorem actual_to_mixed (m l : ℕ) (x : Choices (2^(l+1))) :
    let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
    ∃ Q, Replay (7*2^m) T.pattern Q ∧ case Q=.limit ∧ Nonempty (MixedShape Q) := by
  let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
  let r := 2^m-1
  have rr : r+1=2^m := by dsimp [r]; have := Nat.two_pow_pos m; omega
  have k : 2*r=2^(m+1)-2 := by rw [pow_succ]; omega
  obtain ⟨P,D,u,v,p,q,ulo,uv,_,pq,qu,pv,vb,_,ready,older,tail,W⟩ :=
    actual_bottom_source m l x
  let C := initialSite T.older u v T.owner (2*r) T.owner_at uv vb ready
  have shape : C.pattern=T.pattern := by
    rw [initial_pattern,Frame.pattern,WideLimitPair.children,List.append_nil,W,k]
  have early : Replay (2*(2*r)+1) T.pattern (C.final (2*r)) := shape ▸ C.run (2*r)
  obtain ⟨e,F,a,c,anchor,st,addr,ac,pf,sweep⟩ :=
    even_sweep_to_bottom r C (by simp [C,initialSite]) (by simp [C,initialSite])
  have pt : T.older<+:F := (List.prefix_append ..).trans pf
  have sourcep : (P++LogicUnity.CrossRepo.WideCompletionRibbon.evenRows [3,p,q] u v++D)++
      [LogicUnity.CrossRepo.WideCallerRank.retainedHead u v T.owner]<+:F := by
    rw [←older]
    exact pf
  obtain ⟨carry,stop⟩ := source_in_prefix P D F u v p q T.owner pv (older ▸ T.owner_at) sourcep
  have begin : e=false → a=T.owner+1 := anchor.1
  have late : e=true → T.owner+1<a := anchor.2
  obtain ⟨G,a',c',K,olderPrefix,st',addr',lo',ac',pair⟩ :=
    bottom_pair F D u v p q T.owner a c e ulo uv pq qu vb begin late ac addr st tail carry stop
  have E : bottom C e F a c=(F++evens [u,v,v+1] [v+2,v+3] a c)++
      [WideWarmTall.tallRequest u v (botSpine v T.owner e) a c (WideWarmEven.parityPad e)] :=
    bot_of_site C e F a c T.owner rfl rfl rfl
  have pair' := E.symm ▸ pair
  have baseK := T.base_in_older.trans (pt.trans olderPrefix)
  have ke : K.older<+:G := ⟨K.window,K.shape.symm⟩
  have baseG := baseK.trans ke
  obtain ⟨old0,old1⟩ := retains_two_rows P D u v p q pv
  have readK := (older.symm ▸ old0).extend (pt.trans olderPrefix)
  have read0 := readK.extend ke
  have read1 := (older.symm ▸ old1).extend ((pt.trans olderPrefix).trans ke)
  obtain ⟨exit,lim⟩ := bottom_replay G u v a' c' addr' ulo uv lo' ac' baseG st' read0 read1
  refine ⟨mixedLimit G u v a' c',?_,lim,⟨⟨G,u,v,a',c',ulo,uv,lo',ac',addr',st',baseG,read0,K,baseK,readK,rfl⟩⟩⟩
  have full := ((early.append sweep).append pair').append exit
  rwa [show (2*(2*r)+1)+3*r+2+4=7*2^m by omega] at full

noncomputable def drained (m l : ℕ) (x : Choices (2^(l+1))) : Pat :=
  (drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x).pattern

def runChoices : (n : ℕ) → Choices n → Pat → Option Pat
  | 0,_,Q => some Q
  | n+1,x,Q => (E Q (x.1+1)).bind (runChoices n x.2)

theorem runChoices_eq :
    ∀ (n : ℕ) (F : Frame n) (x : Choices n),
      runChoices n x F.pattern=some (drain n F x).pattern
  | 0,_,_ => rfl
  | n+1,F,x => by
    rw [runChoices,F.next_E,Option.bind_some]
    exact runChoices_eq n (F.next (x.1+1)) x.2

def drained? (m l : ℕ) (x : Choices (2^(l+1))) : Option Pat :=
  (E (nextLimit m) (l+1)).bind (runChoices _ x)

theorem drained_eq (m l : ℕ) (x : Choices (2^(l+1))) :
    drained? m l x=some (drained m l x) := by
  let F := nextFrame m
  have eq := (Classical.choose_spec (nextLimit_frame m)).1
  change nextLimit m=WideLimitPair.paired (F.older++F.window) F.owner F.childAt at eq
  have pre : (F.older++F.window).length+1=F.childAt := by
    have := F.owner_at
    have := F.window_at
    simp only [List.length_append]
    omega
  have step : E (nextLimit m) (l+1)=some (F.withCount (2^(l+1))).pattern := by
    rw [eq]
    exact WideLimitPair.first_E _ _ _ _ pre F.window_nonempty
      (by have := F.owner_large; have := F.window_nonempty; omega)
  rw [drained?,step,Option.bind_some,runChoices_eq]
  rfl

def mixedNext? (m l : ℕ) (x : Choices (2^(l+1))) : Option Pat :=
  (drained? m l x).bind (normalize (7*2^m))

def mixedNext (m l : ℕ) (x : Choices (2^(l+1))) : Pat :=
  (mixedNext? m l x).getD base

theorem mixedNext_spec (m l : ℕ) (x : Choices (2^(l+1))) :
    Replay (7*2^m) (drained m l x) (mixedNext m l x) ∧
      case (mixedNext m l x)=.limit ∧ Nonempty (MixedShape (mixedNext m l x)) := by
  obtain ⟨Q,replay,lim,shape⟩ := actual_to_mixed m l x
  have eq : mixedNext m l x=Q := by
    have r : Replay (7*2^m) (drained m l x) Q := replay
    rw [mixedNext,mixedNext?,drained_eq,Option.bind_some,normalize_eq r]
    rfl
  exact eq.symm ▸ ⟨replay,lim,shape⟩

theorem seed_rank_iff_mixed :
    (∃ α, HasRankRaw seed α) ↔
      ∀ m l : ℕ, ∀ x : Choices (2^(l+1)), ∃ α, HasRankRaw (mixedNext m l x) α := by
  rw [seed_rank_iff_drained_frames]
  constructor
  · intro all m l x
    obtain ⟨a,ha⟩ := all m l x
    exact ⟨a,(mixedNext_spec m l x).1.rank_iff.mp ha⟩
  · intro all m l x
    obtain ⟨a,ha⟩ := all m l x
    exact ⟨a,(mixedNext_spec m l x).1.rank_iff.mpr ha⟩

end LogicUnity.CrossRepo.WideWarmNormalize

#print axioms LogicUnity.CrossRepo.WideWarmNormalize.actual_to_mixed
#print axioms LogicUnity.CrossRepo.WideWarmNormalize.seed_rank_iff_mixed

#print axioms LogicUnity.CrossRepo.WideWarmNormalize.drained_eq
