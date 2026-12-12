import LogicUnity.CrossRepo.WideNativeBand
import LogicUnity.CrossRepo.WideRenewalReplay

/-! The source below an actual carried cold owner is a
typed band, including its original native seed link. -/
namespace LogicUnity.CrossRepo.WideCarriedBand

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideRenewalCarry WideRenewalReplay WideWarmNormalize WideXEndpoints WideXDrain
open LogicUnity.CrossRepo.WideBareRibbon WideBareBandBuild WideBandOrigin WideNativeBand
open LogicUnity.CrossRepo.WidePackedWord WidePackedX WidePacketWord WideRenewedWarm WideCoreDeletion
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

def Carried.pack {s t n : ℕ} {F : XFrame s t n} (R : Carried F) :
    Packed F.older F.window R.lowU R.lowV F.owner R.words 1 := by
  have atTail : R.site=F.owner+1+span R.words R.archiveWord := by
    have h := Carried.preWarm_at R
    rw [R.pre_word,List.length_append,List.length_singleton,rows_length] at h
    omega
  refine ⟨R.history,R.before,R.coreHead,R.archiveWord++[0],?_,?_⟩
  · apply List.pairwise_append.mpr
    exact ⟨R.word_order,by simp,by intro a ha b hb; simp at hb; omega⟩
  · rw [R.tail,R.pre_word,rows_append,←List.append_assoc,atTail]
    simp [rows,packet,WideLimitPair.children]

structure CarriedBand {s t n : ℕ} {F : XFrame s t n} (R : Carried F) where
  band : Band F.older R.lowU R.lowV F.owner
  origin : Origin band
  oldReader : t+1<R.lowU

def CarriedBand.next {s t n : ℕ} {F : XFrame s t (n+1)} {R : Carried F}
    (B : CarriedBand R) (m : ℕ) : CarriedBand (R.next m) := by
  let new := append_layout F B.band (Carried.pack R) (Or.inl B.oldReader) (XFrame.cutCount m)
  exact ⟨new,B.origin.extend new (List.prefix_append ..),B.oldReader⟩

def drainBand {s t : ℕ} :
    ∀ (n : ℕ) (F : XFrame s t n) (R : Carried F) (B : CarriedBand R) (x : Choices n),
      CarriedBand (carryDrain n F R x)
  | 0,_,_,B,_ => B
  | n+1,F,R,B,x => drainBand n (F.next x.1) (R.next x.1) (B.next x.1) x.2

theorem initial_band {Q : Pat} (K : MixedShape Q) (n : ℕ) :
    Nonempty (CarriedBand (initiallyCarried K n)) := by
  obtain ⟨B,_,⟨O⟩⟩ := starting_origin K
  obtain ⟨_,_,_,_,_,_,above,_,_⟩ := K.original_link
  exact ⟨⟨B,O,by change K.v+1<K.renewal.u; omega⟩⟩

theorem actual_cold_carries_band (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :
    ∃ (u v : ℕ) (F : XFrame u v 0) (R : Carried F),
      coldNext m l x j y=F.pattern ∧ R.words=2^(m+1)-2 ∧
      WideArchiveWord.siblingWord (2^(l+1)) x=R.archiveWord++[0] ∧ Nonempty (CarriedBand R) := by
  obtain ⟨_,_,K,width,word⟩ := mixedNext_spec_exact m l x
  let n := 2^(j+1)-1
  let F := xFrame K n
  let R := initiallyCarried K n
  obtain ⟨B⟩ := initial_band K n
  refine ⟨K.u,K.v,xDrain n F y,carryDrain n F R y,coldNext_eq m l x j y K,
    (carryDrain_words n _ _ y).trans width,?_,⟨drainBand n F R B y⟩⟩
  rw [carryDrain_archiveWord]
  exact word

end LogicUnity.CrossRepo.WideCarriedBand

#print axioms LogicUnity.CrossRepo.WideCarriedBand.actual_cold_carries_band
