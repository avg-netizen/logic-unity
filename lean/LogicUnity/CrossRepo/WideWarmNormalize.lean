import LogicUnity.CrossRepo.WideRenewedWarm
import LogicUnity.CrossRepo.WideHeadHistory
import LogicUnity.CrossRepo.WideArchiveMap

/-! The complete second literal normalization of the wide
seed, for every positive sibling path and original width. -/
namespace LogicUnity.CrossRepo.WideWarmNormalize

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmRun WideWarmSweep WideWarmBottom
open LogicUnity.CrossRepo.WideWarmBottomSource WideWarmExit WideMixedLimit WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmLastArchive WideRenewedWarm WideHeadHistory WideCoreDeletion
open LogicUnity.CrossRepo.WideSiblingDrain WideNextFrame WideNextLimit WideCompletionWord
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideArchiveMap WideArchiveWord
open LogicUnity.CrossRepo.WidePacketWord (rows span)

structure RenewalShape {G : Pat} {p c : ℕ} (K : BottomWindow G p c) where
  u : ℕ
  v : ℕ
  site : ℕ
  words : ℕ
  prefixRows : Pat
  ordered : u<v
  positive : 0<u
  evenWords : ∃ r, words=2*r
  before : v+2<p
  parent_before : p<site
  low : K.low=v+2
  coreHead : CoreHead K.older u
  archiveWord : List ℕ
  word_order : archiveWord.Pairwise (·≥·)
  prefix_word : prefixRows=[core coreHead.p coreHead.q u v p]++rows u v p words (p+1) archiveWord
  prefix_head : ∃ rest : Pat,prefixRows=[core coreHead.p coreHead.q u v p]++rest
  prefix_nonempty : prefixRows≠[]
  prefix_names : ∀ r∈prefixRows,∀ x∈r.1,NamedAt u v p x ∧ x≤site
  tail_at : site+(3*words+6)=c
  tail : K.window=prefixRows++warmAt u v p site words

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
  renewal : RenewalShape windowData
  base_in_older : base<+:windowData.older
  native_older : (⟨v,[([0,1,2,u,v,v+1],3)]⟩ : Slice).Present windowData.older
  native_history : History windowData.older u v 0
  renewal_history : History windowData.older renewal.u renewal.v 1
  original_link : ∃ (P F : Pat) (b : ℕ),P.length+1=v ∧ b<u ∧
    (P++WideCompletionRibbon.evenRows [3,b] u v)<+:F ∧ F.length+1=renewal.v ∧
    v+3<renewal.u ∧ windowData.older=F++evens [u,v,v+1] [v+2,v+3] renewal.u renewal.v ∧
    (b=9+3*(renewal.words+1) ∧ WideCompletionSecond.oldPrefix (renewal.words+1)<+:P)
  shape : Q=mixedLimit prefixRows u v lastOwner start

theorem actual_to_mixed_exact (m l : ℕ) (x : Choices (2^(l+1))) :
    let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
    ∃ Q, Replay (7*2^m) T.pattern Q ∧ case Q=.limit ∧ (∃ K : MixedShape Q,K.renewal.words=2^(m+1)-2 ∧
      siblingWord (2^(l+1)) x=K.renewal.archiveWord++[0]) := by
  let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
  let r := 2^m-1
  have rr : r+1=2^m := by dsimp [r]; have := Nat.two_pow_pos m; omega
  have k : 2*r=2^(m+1)-2 := by rw [pow_succ]; omega
  obtain ⟨P,D,u,v,p,q,ar,ulo,uv,_,pq,qu,pv,vl,oldend,_,ready,old,origOwner,origWin,missing,
    older_warm,sharpTail,sourceTail,W,nativeId,nativePrefix⟩ := actual_last_archived m l x
  let V := D++warm u v ar (2^(m+1)-2)
  have vb : v+3<T.owner := by
    change ar+3*(2^(m+1)-2)+6=T.owner at oldend
    omega
  have older : T.older=P++LogicUnity.CrossRepo.WideCompletionRibbon.evenRows [3,p,q] u v++V := by
    rw [older_warm,old,List.append_assoc (P++LogicUnity.CrossRepo.WideCompletionRibbon.evenRows [3,p,q] u v)]
  have tail : Tail u v T.owner V := sourceTail
  let C := initialSite T.older u v T.owner (2*r) T.owner_at uv vb ready
  have shape : C.pattern=T.pattern := by
    rw [initial_pattern,Frame.pattern,WideLimitPair.children,List.append_nil,W,k]
  have early : Replay (2*(2*r)+1) T.pattern (C.final (2*r)) := shape ▸ C.run (2*r)
  obtain ⟨e,F,a,c,anchor,st,addr,ac,pf,sweep⟩ :=
    even_sweep_to_bottom r C (by simp [C,initialSite]) (by simp [C,initialSite])
  have pt : T.older<+:F := (List.prefix_append ..).trans pf
  have sourcep : (P++LogicUnity.CrossRepo.WideCompletionRibbon.evenRows [3,p,q] u v++V)++
      [LogicUnity.CrossRepo.WideCallerRank.retainedHead u v T.owner]<+:F := by
    rw [←older]
    exact pf
  obtain ⟨carry,stop⟩ := source_in_prefix P V F u v p q T.owner pv (older ▸ T.owner_at) sourcep
  have begin : e=false → a=T.owner+1 := anchor.1
  have late : e=true → T.owner+1<a := anchor.2
  obtain ⟨G,a',c',K,ap,cp,kl,windowMap,eqOlder,olderPrefix,st',addr',lo',ac',pair⟩ :=
    bottom_pair F V u v p q T.owner a c e ulo uv pq qu vb begin late ac addr st tail carry stop
  have E : bottom C e F a c=(F++evens [u,v,v+1] [v+2,v+3] a c)++
      [WideWarmTall.tallRequest u v (botSpine v T.owner e) a c (WideWarmEven.parityPad e)] :=
    bot_of_site C e F a c T.owner rfl rfl rfl
  have pair' := E.symm ▸ pair
  have baseK := T.base_in_older.trans (pt.trans olderPrefix)
  have ke : K.older<+:G := ⟨K.window,K.shape.symm⟩
  have baseG := baseK.trans ke
  obtain ⟨old0,old1⟩ := retains_two_rows P V u v p q pv
  have readK := (older.symm ▸ old0).extend (pt.trans olderPrefix)
  have read0 := readK.extend ke
  have readK1 := (older.symm ▸ old1).extend (pt.trans olderPrefix)
  have read1 := readK1.extend ke
  obtain ⟨exit,lim⟩ := bottom_replay G u v a' c' addr' ulo uv lo' ac' baseG st' read0 read1
  let f := WideWarmTall.relocate u v (botSpine v T.owner e) a c (WideWarmEven.parityPad e)
  let w0 := ([row3 u v p q]++D).map (mapRow f)
  let a0 := c+3+ar-(v+3)
  have ord := bottom_ordered e uv vb begin late ac
  have warmMap := warmAt_bottom_map u v T.owner a c ar (2^(m+1)-2) e uv vl begin ord
  have tailEq : K.window=w0++warmAt a c a' a0 (2^(m+1)-2) := by
    calc
      K.window=([row3 u v p q]++V).map (mapRow f) := windowMap
      _ = w0++(warm u v ar (2^(m+1)-2)).map (mapRow f) := by
        simp [w0,V,List.append_assoc]
      _ = _ := by
        rw [warmMap]
        change w0++warmAt a c (c+3) a0 (2^(m+1)-2)=_
        exact congrArg (fun p=>w0++warmAt a c p a0 (2^(m+1)-2)) ap.symm
  obtain ⟨rd,_,own⟩ := bottom_cuts u v T.owner a c e begin
  obtain ⟨fu,fv,fv1,fv2⟩ := bottom_images e ord
  have fband (z : ℕ) (hz : v+3≤z) : f z=c+3+z-(v+3) := by
    change (if z<u then z else if z<fromEnd
        (WideWarmTall.tall u v (botSpine v T.owner e) a c (WideWarmEven.parityPad e))
        (WideWarmTall.step (botSpine v T.owner e)+2) then _
      else fromEnd (WideWarmTall.tall u v (botSpine v T.owner e) a c (WideWarmEven.parityPad e)) 2+z-
        fromEnd (WideWarmTall.tall u v (botSpine v T.owner e) a c (WideWarmEven.parityPad e))
          (WideWarmTall.step (botSpine v T.owner e)+2))=_
    rw [if_neg (by omega : ¬z<u),rd,if_neg (by omega : ¬z<v+3),own]
  have input (s : Row×ℕ) (hs : s∈[row3 u v p q]++D) (z : ℕ) (hz : z∈s.1) :
      Names u v z ∧ z≤ar := by
    rcases List.mem_append.mp hs with h|h
    · obtain rfl := List.mem_singleton.mp h
      simp only [row3,WideCompletionRibbon.evenRow,WideCompletionRibbon.head,List.take_of_length_le
        (by simp : ([3,p,q] : List ℕ).length≤3),List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false,List.mem_range',Nat.one_mul] at hz
      unfold Names
      rcases hz with h|⟨i,hi,rfl⟩ <;> omega
    · exact sharpTail.entries _ h _ hz
  have named : ∀ rr∈w0,∀ z∈rr.1,NamedAt a c a' z ∧ z≤a0 := by
    intro rr hr z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨nm,bd⟩ := input t ht x hx
    change f u=a at fu
    change f v=c at fv
    change f (v+1)=c+1 at fv1
    change f (v+2)=c+2 at fv2
    unfold Names at nm
    unfold NamedAt
    rw [ap]
    dsimp only [a0]
    rcases nm with small|rfl|rfl|rfl|rfl|large
    · have fx : f x=x := if_pos small
      rw [fx]
      have old : v<a := by
        cases e
        · rw [begin rfl]
          omega
        · have := late rfl
          omega
      omega
    · rw [fu]; omega
    · rw [fv]; omega
    · rw [fv1]; omega
    · rw [fv2]; omega
    · rw [fband _ large]; omega
  have pOld : P<+:T.older := by
    rw [older]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  have coreLess : q<a := by
    cases e
    · rw [begin rfl]; omega
    · have := late rfl; omega
  let H : CoreHead K.older a := ⟨p,q,pq,coreLess,missing.extend (pOld.trans (pt.trans olderPrefix))⟩
  have nativeHead : row3 u v p q=core p q u v (v+3) := by
    simp [row3,WideCompletionRibbon.evenRow,WideCompletionRibbon.head,core,List.range'_succ]
  have a0image : f (v+3)=a' := by rw [fband _ le_rfl,ap]; omega
  have a1image : f (v+3+1)=a'+1 := by rw [fband _ (by omega),ap]; omega
  have newHead : mapRow f (row3 u v p q)=core p q a c a' := by
    rw [nativeHead]
    exact core_rehead f p q u v (v+3) a c a' (fun _ hl=>if_pos hl) ulo pq qu
      fu fv fv1 fv2 a0image a1image
  let F0 := nextFrame m
  let k0 := 2^(m+1)-2
  have initialAddress : v+3<F0.owner := by change F0.owner=v+4 at origOwner; omega
  have gen (n : ℕ) (pos : 0<n) (path : Choices n)
      (form : (drain n (F0.withCount n) path).older=F0.older++D++warm u v ar k0)
      (endpos : ar+(3*k0+6)=(drain n (F0.withCount n) path).owner) :
      ∃ w,siblingWord n path=w++[0] ∧ ar=F0.owner+span k0 w ∧
        D=rows u v (v+3) k0 F0.owner w := by
    cases n with
    | zero => omega
    | succ n =>
      exact drained_prefix_word n (F0.withCount (n+1)) path u v k0 ar D
        uv initialAddress origWin form endpos
  obtain ⟨ww,wordEq,_,dw⟩ := gen _ (Nat.two_pow_pos _) x older_warm oldend
  have sorted : ww.Pairwise (·≥·) := by
    have hs := (siblingWord_ordered (2^(l+1)) x).1
    rw [wordEq] at hs
    exact (List.pairwise_append.mp hs).1
  let HM : HeadMap f u v (v+3) a c a' :=
    ⟨fun _ h=>if_pos h,fu,fv,fv1,fv2,fun i=>by rw [fband _ (by omega),ap]; omega⟩
  have preword : w0=[core p q a c a']++rows a c a' k0 (a'+1) ww := by
    change ([row3 u v p q]++D).map (mapRow f)=_
    rw [nativeHead,dw,origOwner]
    exact HM.core_and_rows ulo p q k0 pq qu (by omega) (by rw [ap]; omega) ww
  let renewal : RenewalShape K := {
    u := a
    v := c
    site := a0
    words := 2^(m+1)-2
    prefixRows := w0
    ordered := ac
    positive := by
      cases e
      · rw [begin rfl]; omega
      · have := late rfl; omega
    evenWords := ⟨r,k.symm⟩
    before := by rw [ap]; omega
    parent_before := by rw [ap]; dsimp only [a0]; omega
    low := kl
    coreHead := H
    archiveWord := ww
    word_order := sorted
    prefix_word := preword
    prefix_head := ⟨D.map (mapRow f),by simp only [w0,List.map_append,List.map_singleton,newHead,H]⟩
    prefix_nonempty := by simp [w0]
    prefix_names := named
    tail_at := by
      change ar+3*(2^(m+1)-2)+6=T.owner at oldend
      dsimp only [a0]
      rw [cp]
      omega
    tail := tailEq
  }
  have hist : History K.older u v 0 := .native ulo uv readK readK1
  have childHist : History K.older a c 1 := by
    have pairK := eqOlder.symm ▸ pair_at F u v a c (v+3) addr
    have above : v+2<a := by
      cases e
      · rw [begin rfl]; omega
      · have := late rfl; omega
    exact .shifted hist above ac pairK
  have originalLink : ∃ (P F : Pat) (b : ℕ),P.length+1=v ∧ b<u ∧
      (P++WideCompletionRibbon.evenRows [3,b] u v)<+:F ∧ F.length+1=renewal.v ∧
      v+3<renewal.u ∧ K.older=F++evens [u,v,v+1] [v+2,v+3] renewal.u renewal.v ∧
      (b=9+3*(renewal.words+1) ∧ WideCompletionSecond.oldPrefix (renewal.words+1)<+:P) := by
    have extended : WideCompletionRibbon.evenRows [3,p,q] u v=
        WideCompletionRibbon.evenRows [3,p] u v++[row3 u v p q] := by
      simp [WideCompletionRibbon.evenRows,List.range_succ,WideCompletionRibbon.evenRow,WideCompletionRibbon.head,row3]
    have start : (P++WideCompletionRibbon.evenRows [3,p] u v)<+:T.older := by
      refine ⟨[row3 u v p q]++V,?_⟩
      rw [older,extended]
      simp only [List.append_assoc]
    refine ⟨P,F,p,pv,pq.trans qu,start.trans pt,addr,?_,eqOlder,⟨nativeId,nativePrefix⟩⟩
    change v+3<a
    cases e
    · rw [begin rfl]; omega
    · have := late rfl; omega
  refine ⟨mixedLimit G u v a' c',?_,lim,
    ⟨⟨G,u,v,a',c',ulo,uv,lo',ac',addr',st',baseG,read0,K,renewal,baseK,readK,
      hist,childHist,originalLink,rfl⟩,rfl,wordEq⟩⟩
  have full := ((early.append sweep).append pair').append exit
  rwa [show (2*(2*r)+1)+3*r+2+4=7*2^m by omega] at full

theorem actual_to_mixed (m l : ℕ) (x : Choices (2^(l+1))) :
    let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
    ∃ Q, Replay (7*2^m) T.pattern Q ∧ case Q=.limit ∧ Nonempty (MixedShape Q) := by
  obtain ⟨Q,run,lim,K,_,_⟩ := actual_to_mixed_exact m l x
  exact ⟨Q,run,lim,⟨K⟩⟩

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

theorem mixedNext_spec_exact (m l : ℕ) (x : Choices (2^(l+1))) :
    Replay (7*2^m) (drained m l x) (mixedNext m l x) ∧
      case (mixedNext m l x)=.limit ∧ (∃ K : MixedShape (mixedNext m l x),K.renewal.words=2^(m+1)-2 ∧
      siblingWord (2^(l+1)) x=K.renewal.archiveWord++[0]) := by
  obtain ⟨Q,replay,lim,K,width,word⟩ := actual_to_mixed_exact m l x
  have eq : mixedNext m l x=Q := by
    have r : Replay (7*2^m) (drained m l x) Q := replay
    rw [mixedNext,mixedNext?,drained_eq,Option.bind_some,normalize_eq r]
    rfl
  exact eq.symm ▸ ⟨replay,lim,K,width,word⟩

theorem mixedNext_spec (m l : ℕ) (x : Choices (2^(l+1))) :
    Replay (7*2^m) (drained m l x) (mixedNext m l x) ∧
      case (mixedNext m l x)=.limit ∧ Nonempty (MixedShape (mixedNext m l x)) := by
  obtain ⟨run,lim,K,_,_⟩ := mixedNext_spec_exact m l x
  exact ⟨run,lim,⟨K⟩⟩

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
