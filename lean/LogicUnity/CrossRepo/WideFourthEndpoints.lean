import LogicUnity.CrossRepo.WideWindowX
import LogicUnity.CrossRepo.WidePackedX
import LogicUnity.CrossRepo.WideArchiveLastLabel
import LogicUnity.CrossRepo.WideLastXArchive
import LogicUnity.CrossRepo.WideReturnedStore
import LogicUnity.CrossRepo.WideStoreDrain

/-! Keep the actual number of old words, making both the
third mixed limit and its zero-X descendants executable. -/
namespace LogicUnity.CrossRepo.WideFourthEndpoints

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmRun WideWarmBottom WideWarmExit WideHeadHistory
open LogicUnity.CrossRepo.WideXDrain WideXEndpoints WideNormalizationTrace
open LogicUnity.CrossRepo.WideRenewedBottom WideThirdNormalize WideRenewalCarry WideWindowX
open LogicUnity.CrossRepo.WideNextLimit WideCompletionWord
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.WidePackedX WidePackedWord WideArchiveWord WideArchiveLastLabel
open LogicUnity.CrossRepo.WideBareRibbon WideBareBandBuild WideLastXArchive WideReturnedOrigin WideCarriedBand WideBandOrigin
open LogicUnity.CrossRepo.WideReturnedStore WideCarriedStore WideStoreDrain WideArchiveStore
open LogicUnity.CrossRepo.WideArchiveTailKind (lastChoice)

def thirdMixed? (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z : ℕ) : Option Pat :=
  (E (coldNext m l x j y) (z+1)).bind (normalize (7*2^m+2))

def thirdMixed (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z : ℕ) : Pat := (thirdMixed? m l x j y z).getD base

theorem thirdMixed_spec_store (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z : ℕ) :
    ∃ (k : ℕ) (C : HeadSite k) (T : Returned C),
      k=2^(m+1)-2 ∧ History T.window.older C.u C.v 1 ∧ base<+:T.window.older ∧
      T.newDepth=2 ∧ siblingWord (2^(l+1)) x=T.packing.word++[0] ∧ E (coldNext m l x j y) (z+1)=some C.pattern ∧
      Replay (7*2^m+2) C.pattern (thirdMixed m l x j y z) ∧
      thirdMixed? m l x j y z=some (mixedLimit T.prefixRows C.u C.v T.a T.c) ∧
      (∃ D : Store k T.window.older T.newU T.newV T.a T.newDepth,D.linked ∧ D.good) := by
  obtain ⟨u,v,F,R,eq,exactWidth,originalWord,⟨B⟩⟩ := actual_cold_with_store m l x j y
  obtain ⟨r,C,T,split,history,b,word,depth,e,run,O⟩ := reopened_with_store B z
  have count : 7*r+9=7*2^m+2 := by
    rw [pow_succ] at exactWidth
    have := Nat.two_pow_pos m
    omega
  have replay : Replay (7*2^m+2) C.pattern (mixedLimit T.prefixRows C.u C.v T.a T.c) := count ▸ run
  have e' : E (coldNext m l x j y) (z+1)=some C.pattern := eq.symm ▸ e
  have actual : thirdMixed? m l x j y z=some (mixedLimit T.prefixRows C.u C.v T.a T.c) := by
    rw [thirdMixed?,e',Option.bind_some,normalize_eq replay]
  have mixedEq : thirdMixed m l x j y z=mixedLimit T.prefixRows C.u C.v T.a T.c := by
    rw [thirdMixed,actual]; rfl
  exact ⟨R.words,C,T,exactWidth,history,b,depth,by rw [word]; exact originalWord,
    e',mixedEq.symm ▸ replay,actual,O⟩

theorem thirdMixed_spec_origin (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z : ℕ) :
    ∃ (k : ℕ) (C : HeadSite k) (T : Returned C),
      k=2^(m+1)-2 ∧ History T.window.older C.u C.v 1 ∧ base<+:T.window.older ∧
      T.newDepth=2 ∧ siblingWord (2^(l+1)) x=T.packing.word++[0] ∧ E (coldNext m l x j y) (z+1)=some C.pattern ∧
      Replay (7*2^m+2) C.pattern (thirdMixed m l x j y z) ∧
      thirdMixed? m l x j y z=some (mixedLimit T.prefixRows C.u C.v T.a T.c) ∧
      Nonempty (Origin T.band) := by
  obtain ⟨k,C,T,a,b,c,d,e,f,g,h,⟨D,ok,_⟩⟩ := thirdMixed_spec_store m l x j y z
  obtain ⟨O⟩ := WideStoreDrain.Store.origin D ok
  have proof : Nonempty (Origin T.band) :=
    ⟨O.extend T.band ⟨[],by simp⟩⟩
  exact ⟨k,C,T,a,b,c,d,e,f,g,h,proof⟩

theorem thirdMixed_spec (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z : ℕ) :
    ∃ (k : ℕ) (C : HeadSite k) (T : Returned C),
      k=2^(m+1)-2 ∧ History T.window.older C.u C.v 1 ∧ base<+:T.window.older ∧
      T.newDepth=2 ∧ siblingWord (2^(l+1)) x=T.packing.word++[0] ∧ E (coldNext m l x j y) (z+1)=some C.pattern ∧
      Replay (7*2^m+2) C.pattern (thirdMixed m l x j y z) ∧
      thirdMixed? m l x j y z=some (mixedLimit T.prefixRows C.u C.v T.a T.c) := by
  obtain ⟨k,C,T,a,b,c,d,e,f,g,h,_⟩ := thirdMixed_spec_origin m l x j y z
  exact ⟨k,C,T,a,b,c,d,e,f,g,h⟩

def fourthCold? (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z t : ℕ) (w : Choices (2^(t+1)-1)) : Option Pat :=
  (((E (thirdMixed m l x j y z) (t+1)).bind (normalize 2))).bind (runXAt 1 _ w)

def fourthCold (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z t : ℕ) (w : Choices (2^(t+1)-1)) : Pat := (fourthCold? m l x j y z t w).getD base

theorem fourthCold_eq (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z : ℕ) {k : ℕ} {C : HeadSite k} (T : Returned C)
    (h : History T.window.older C.u C.v 1) (b : base<+:T.window.older)
    (mix : thirdMixed m l x j y z=mixedLimit T.prefixRows C.u C.v T.a T.c)
    (t : ℕ) (w : Choices (2^(t+1)-1)) :
    fourthCold? m l x j y z t w=some (xDrain _ (frameOfWindow T.window h T.older b _) w).pattern := by
  rw [fourthCold?,mix]
  exact frame_drains_after_open T.window h T.older b t w

theorem fourthCold_is_limit (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z t : ℕ) (w : Choices (2^(t+1)-1)) : case (fourthCold m l x j y z t w)=.limit := by
  obtain ⟨k,C,T,_,h,b,_,_,_,_,em⟩ := thirdMixed_spec m l x j y z
  have mix : thirdMixed m l x j y z=mixedLimit T.prefixRows C.u C.v T.a T.c := by
    rw [thirdMixed,em]; rfl
  rw [fourthCold,fourthCold_eq m l x j y z T h b mix t w]
  exact (xDrain _ _ _).is_limit

theorem fourthCold_word_store (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z t : ℕ) (w : Choices (2^(t+1)-1)) :
    ∃ V : ColdWord (fourthCold m l x j y z t w) (2^(m+1)-2) 2,
      siblingWord (2^(l+1)) x=V.packed.word++[0] ∧
      (∃ ws,V.packed.word=ws++[if lastChoice (2^(l+1)) x=0 then 1 else 0]) ∧
      (∃ D : Store (2^(m+1)-2) V.older V.u V.v V.owner 2,D.linked ∧ D.good) ∧
      (∃ X : EndX V.older V.u V.v V.owner (2^(m+1)-2) 2,X.packing.word=V.packed.word) := by
  obtain ⟨k,C,T,width,h,b,hd,word,_,_,em,⟨D,ok,good⟩⟩ := thirdMixed_spec_store m l x j y z
  let n := 2^(t+1)-1
  let F := frameOfWindow T.window h T.older b n
  let G := xDrain n F w
  let W : Packed F.older F.window T.newU T.newV F.owner k 2 := hd ▸ T.packing
  let X := packDrain n F W w
  let V := coldOfFrame G X
  have reader : C.v+1<T.newU := by
    have := T.aboveParent
    have hp := C.parent_large
    omega
  let D₂ : Store k F.older T.newU T.newV F.owner 2 :=
    Eq.mp (congrArg (Store k F.older T.newU T.newV F.owner) hd) D
  have linked : D₂.linked := (WideStoreDrain.Store.depth_cast D hd).mpr ok
  have sound : D₂.good := (WideStoreDrain.Store.good_depth_cast D hd).mpr good
  let lower : Store k V.older V.u V.v V.owner 2 := drainStore n F W D₂ reader w
  have mix : thirdMixed m l x j y z=mixedLimit T.prefixRows C.u C.v T.a T.c := by
    rw [thirdMixed,em]; rfl
  have pat : fourthCold m l x j y z t w=G.pattern := by
    rw [fourthCold,fourthCold_eq m l x j y z T h b mix t w]; rfl
  have sameWord : W.word=T.packing.word := Packed.castDepth_word T.packing hd
  have words : siblingWord (2^(l+1)) x=V.packed.word++[0] := by
    change siblingWord (2^(l+1)) x=(packDrain n F W w).word++[0]
    rw [packDrain_word,sameWord]
    exact word
  have last (n : ℕ) (big : 2≤n) (x : Choices n) : ∃ ws,
      siblingWord n x=ws++[if lastChoice n x=0 then 1 else 0,0] := by
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n => exact siblingWord_last_two n x
  have big : 2≤2^(l+1) := by rw [pow_succ]; have := Nat.two_pow_pos l; omega
  obtain ⟨ws,final⟩ := last _ big x
  have tail : V.packed.word=ws++[if lastChoice (2^(l+1)) x=0 then 1 else 0] := by
    apply List.append_left_injective [0]
    simpa [List.append_assoc] using words.symm.trans final
  have wk : ∃ V : ColdWord G.pattern k 2,
      siblingWord (2^(l+1)) x=V.packed.word++[0] ∧
      (∃ ws,V.packed.word=ws++[if lastChoice (2^(l+1)) x=0 then 1 else 0]) ∧
      (∃ D : Store k V.older V.u V.v V.owner 2,D.linked ∧ D.good) ∧
      (∃ X : EndX V.older V.u V.v V.owner k 2,X.packing.word=V.packed.word) := by
    have pos : 0<n := by dsimp [n]; rw [pow_succ]; have := Nat.two_pow_pos t; omega
    have nonempty : W.word≠[] := by
      intro e
      have len := congrArg List.length tail
      change ((packDrain n F W w).word).length=_ at len
      rw [packDrain_word,e] at len
      simp at len
    exact ⟨V,words,⟨ws,tail⟩,⟨lower,drain_linked n F W D₂ reader w linked,
      drain_good n F W D₂ reader w linked sound nonempty⟩,drain_lastX_pos pos F W T.band reader w⟩
  exact pat.symm ▸ (width ▸ wk)

theorem fourthCold_word_origin (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z t : ℕ) (w : Choices (2^(t+1)-1)) :
    ∃ V : ColdWord (fourthCold m l x j y z t w) (2^(m+1)-2) 2,
      siblingWord (2^(l+1)) x=V.packed.word++[0] ∧
      (∃ ws,V.packed.word=ws++[if lastChoice (2^(l+1)) x=0 then 1 else 0]) ∧
      (∃ B : Band V.older V.u V.v V.owner,Nonempty (Origin B)) ∧
      (∃ X : EndX V.older V.u V.v V.owner (2^(m+1)-2) 2,X.packing.word=V.packed.word) := by
  obtain ⟨V,e,w',⟨D,ok,_⟩,X⟩ := fourthCold_word_store m l x j y z t w
  exact ⟨V,e,w',⟨D.band,WideStoreDrain.Store.origin D ok⟩,X⟩

theorem fourthCold_word_withX (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z t : ℕ) (w : Choices (2^(t+1)-1)) :
    ∃ V : ColdWord (fourthCold m l x j y z t w) (2^(m+1)-2) 2,
      siblingWord (2^(l+1)) x=V.packed.word++[0] ∧
      (∃ ws,V.packed.word=ws++[if lastChoice (2^(l+1)) x=0 then 1 else 0]) ∧
      Nonempty (Band V.older V.u V.v V.owner) ∧
      (∃ X : EndX V.older V.u V.v V.owner (2^(m+1)-2) 2,X.packing.word=V.packed.word) := by
  obtain ⟨V,a,b,⟨B,_⟩,X⟩ := fourthCold_word_origin m l x j y z t w
  exact ⟨V,a,b,⟨B⟩,X⟩

theorem fourthCold_word (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z t : ℕ) (w : Choices (2^(t+1)-1)) :
    ∃ V : ColdWord (fourthCold m l x j y z t w) (2^(m+1)-2) 2,
      siblingWord (2^(l+1)) x=V.packed.word++[0] ∧
      (∃ ws,V.packed.word=ws++[if lastChoice (2^(l+1)) x=0 then 1 else 0]) ∧
      Nonempty (Band V.older V.u V.v V.owner) := by
  obtain ⟨V,e,last,B,_⟩ := fourthCold_word_withX m l x j y z t w
  exact ⟨V,e,last,B⟩

theorem thirdMixed_rank_iff (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1))
    (z : ℕ) :
    (∃ α,HasRankRaw (thirdMixed m l x j y z) α) ↔
      ∀ t : ℕ,∀ w : Choices (2^(t+1)-1), ∃ α,HasRankRaw (fourthCold m l x j y z t w) α := by
  obtain ⟨k,C,T,_,h,b,_,_,_,_,em⟩ := thirdMixed_spec m l x j y z
  have mix : thirdMixed m l x j y z=mixedLimit T.prefixRows C.u C.v T.a T.c := by
    rw [thirdMixed,em]; rfl
  have reveal (t : ℕ) (w : Choices (2^(t+1)-1)) :
      fourthCold m l x j y z t w=(xDrain _ (frameOfWindow T.window h T.older b _) w).pattern := by
    rw [fourthCold,fourthCold_eq m l x j y z T h b mix t w]; rfl
  simpa only [←mix,←reveal] using mixed_rank_iff_all_cold T.window h T.older b

theorem seed_rank_iff_fourth_cold :
    (∃ α,HasRankRaw seed α) ↔
      ∀ m l : ℕ,∀ x : Choices (2^(l+1)),∀ j : ℕ,∀ y : Choices (2^(j+1)-1),
      ∀ z t : ℕ,∀ w : Choices (2^(t+1)-1), ∃ α,HasRankRaw (fourthCold m l x j y z t w) α := by
  rw [seed_rank_iff_cold]
  have local_rank (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :
      (∃ α,HasRankRaw (coldNext m l x j y) α) ↔
        ∀ z : ℕ,∃ α,HasRankRaw (thirdMixed m l x j y z) α := by
    classical
    have data (z : ℕ) : ∃ Q, E (coldNext m l x j y) (z+1)=some Q ∧
        Replay (7*2^m+2) Q (thirdMixed m l x j y z) := by
      obtain ⟨_,C,_,_,_,_,_,_,e,run,_⟩ := thirdMixed_spec m l x j y z
      exact ⟨C.pattern,e,run⟩
    choose Q e run using data
    have exactRank {α : Ordinal.{0}} : HasRankRaw (coldNext m l x j y) α ↔
        ∃ f : ℕ→Ordinal.{0},(∀ z,HasRankRaw (thirdMixed m l x j y z) (f z)) ∧ α=⨆ z,f z :=
      limit_rank_iff_replay (coldNext_limit m l x j y) e run
    constructor
    · rintro ⟨α,h⟩ z
      obtain ⟨f,hf,_⟩ := exactRank.mp h
      exact ⟨f z,hf z⟩
    · intro all
      choose f hf using all
      exact ⟨⨆ z,f z,exactRank.mpr ⟨f,hf,rfl⟩⟩
  exact ⟨fun h m l x j y z=>(thirdMixed_rank_iff m l x j y z).mp
      ((local_rank m l x j y).mp (h m l x j y) z),
    fun h m l x j y=>(local_rank m l x j y).mpr
      (fun z=>(thirdMixed_rank_iff m l x j y z).mpr (h m l x j y z))⟩

end LogicUnity.CrossRepo.WideFourthEndpoints

#print axioms LogicUnity.CrossRepo.WideFourthEndpoints.thirdMixed_spec
#print axioms LogicUnity.CrossRepo.WideFourthEndpoints.fourthCold_is_limit
#print axioms LogicUnity.CrossRepo.WideFourthEndpoints.fourthCold_word
#print axioms LogicUnity.CrossRepo.WideFourthEndpoints.seed_rank_iff_fourth_cold
