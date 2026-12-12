import LogicUnity.CrossRepo.WideStoreCoherence
import LogicUnity.CrossRepo.WideCarriedBand

/-! Source-backed archive construction for the actual
early branch family, from its native read through
all earlier X copies. -/
namespace LogicUnity.CrossRepo.WideCarriedStore

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideArchiveStore WideArchiveFrame WideBandOrigin WideBareBandBuild
open LogicUnity.CrossRepo.WideNativeBand WideCarriedBand WideRenewalCarry WideWarmNormalize
open LogicUnity.CrossRepo.WideWarmRibbon WideCompletionRibbon WideHeadHistory WideXDrain WideXEndpoints
open LogicUnity.CrossRepo.WidePackedWord WideBareRibbon
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

structure CarriedStore {s t n : ℕ} {F : XFrame s t n} (R : Carried F) where
  store : Store R.words F.older R.lowU R.lowV F.owner 1
  linked : store.linked
  good : store.good
  olderReader : t+1<R.lowU

def CarriedStore.next {s t n : ℕ} {F : XFrame s t (n+1)} {R : Carried F}
    (V : CarriedStore R) (m : ℕ) : CarriedStore (R.next m) :=
  ⟨archiveBlocks F (Carried.pack R) V.store (Or.inl V.olderReader) (Or.inr V.olderReader)
    (XFrame.cutCount m),archive_linked F (Carried.pack R) V.store (Or.inl V.olderReader)
      (Or.inr V.olderReader) V.linked (XFrame.cutCount m),
    archive_good F (Carried.pack R) V.store (Or.inl V.olderReader) (Or.inr V.olderReader)
      V.good V.linked (by change R.archiveWord++[0]≠[]; simp) (XFrame.cutCount m),V.olderReader⟩

def storeDrain {s t : ℕ} :
    ∀ (n : ℕ) (F : XFrame s t n) (R : Carried F) (V : CarriedStore R) (x : Choices n),
      CarriedStore (carryDrain n F R x)
  | 0,_,_,V,_ => V
  | n+1,F,R,V,x => storeDrain n (F.next x.1) (R.next x.1) (V.next x.1) x.2

theorem starting_store {Q : Pat} (K : MixedShape Q) (n : ℕ) :
    Nonempty (CarriedStore (initiallyCarried K n)) := by
  obtain ⟨P,F,b,addr,low,pre,atF,deep,shape,leftAt,literal⟩ := K.original_link
  let B := nativeBand P K.u K.v b addr K.lo K.uv low
  let N : Native (P++evenRows [3,b] K.u K.v) K.u K.v (K.v+3) :=
    ⟨P,b,addr,K.lo,K.uv,low,rfl,rfl,K.renewal.words+1,leftAt,literal,by
      obtain ⟨r,eq⟩ := K.renewal.evenWords
      exact ⟨r,by omega⟩⟩
  let S : Store K.renewal.words (P++evenRows [3,b] K.u K.v) K.u K.v (K.v+3) 0 := .native B N
  have hi : K.v+2<K.v+3 := by omega
  have child := K.renewal_history.addresses.2
  let O := init B pre atF K.lo K.uv hi deep child
  let current := band_seed F K.u K.v (K.v+3) K.renewal.u K.renewal.v atF K.uv hi deep child
  let D : Store K.renewal.words (F++evens [K.u,K.v,K.v+1] [K.v+2,K.v+3] K.renewal.u K.renewal.v)
      K.renewal.u K.renewal.v (K.renewal.v+3) 1 := .seed current O rfl S
  have cut : K.lastOwner=K.renewal.v+3 := by
    have h := K.windowData.owner_at
    rw [shape,List.length_append,WideHeadCompletion.evens_length] at h
    simp only [List.length_cons,List.length_nil] at h
    omega
  let T := Eq.mp (congrArg₂ (fun U p=>Store K.renewal.words U K.renewal.u K.renewal.v p 1)
    shape.symm cut.symm) D
  have link : T.linked := (Store.linked_cast D shape.symm cut.symm).mpr trivial
  have good : T.good := (Store.good_cast D shape.symm cut.symm).mpr trivial
  exact ⟨⟨T,link,good,by change K.v+1<K.renewal.u; omega⟩⟩

theorem actual_cold_with_store (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :
    ∃ (u v : ℕ) (F : XFrame u v 0) (R : Carried F),
      coldNext m l x j y=F.pattern ∧ R.words=2^(m+1)-2 ∧
      WideArchiveWord.siblingWord (2^(l+1)) x=R.archiveWord++[0] ∧ Nonempty (CarriedStore R) := by
  obtain ⟨_,_,K,width,word⟩ := mixedNext_spec_exact m l x
  let n := 2^(j+1)-1
  let F := xFrame K n
  let R := initiallyCarried K n
  obtain ⟨D⟩ := starting_store K n
  refine ⟨K.u,K.v,xDrain n F y,carryDrain n F R y,coldNext_eq m l x j y K,
    (carryDrain_words n _ _ y).trans width,?_,⟨storeDrain n F R D y⟩⟩
  rw [carryDrain_archiveWord]
  exact word

end LogicUnity.CrossRepo.WideCarriedStore

#print axioms LogicUnity.CrossRepo.WideCarriedStore.starting_store
#print axioms LogicUnity.CrossRepo.WideCarriedStore.actual_cold_with_store
