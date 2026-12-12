import LogicUnity.CrossRepo.WideXEndpoints

/-! Each full-window shift preserves the first-row predecessor
and renews the same archive tail, though it can move the owner
away from the low three-column head. -/
namespace LogicUnity.CrossRepo.WideRenewalCarry

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideRenewedWarm WideWarmNormalize WideXEndpoints WideXDrain
open LogicUnity.CrossRepo.WideWarmBottom WideSiblingDrain WideHeadHistory WideCoreDeletion
open LogicUnity.CrossRepo.WideWarmBottomSource (NamedAt named_shift)
open LogicUnity.CrossRepo.WideArchiveMap WideArchiveWord
open LogicUnity.CrossRepo.WidePacketWord (rows)

structure Carried {u v n : ℕ} (F : XFrame u v n) where
  lowU : ℕ
  lowV : ℕ
  site : ℕ
  words : ℕ
  preWarm : Pat
  ordered : lowU<lowV
  positive : 0<lowU
  evenWords : ∃ r, words=2*r
  history : History F.older lowU lowV 1
  before : lowV+2<F.owner
  parent_before : F.owner<site
  coreHead : CoreHead F.older lowU
  archiveWord : List ℕ
  word_order : archiveWord.Pairwise (·≥·)
  pre_word : preWarm=[core coreHead.p coreHead.q lowU lowV F.owner]++
    rows lowU lowV F.owner words (F.owner+1) archiveWord
  pre_head : ∃ rest : Pat,preWarm=[core coreHead.p coreHead.q lowU lowV F.owner]++rest
  pre_nonempty : preWarm≠[]
  pre_names : ∀ r∈preWarm,∀ x∈r.1,NamedAt lowU lowV F.owner x ∧ x≤site
  tail_at : site+(3*words+6)=F.start
  tail : F.window=preWarm++warmAt lowU lowV F.owner site words
  predecessor : completionPredecessor (F.older++F.window) F.owner=lowV+2
  anchors : ∀ r∈F.window,suitable r.1=true →
    r.2<r.1.length ∧ r.1.getD r.2 0=F.owner ∧ r.1.getD (r.2-1) 0=lowV+2

theorem pred_at_first (P W : Pat) (a : ℕ) (own : P.length+1=a) :
    completionPredecessor (P++W) a=fromEnd (W.getD 0 ([],0)).1 3 := by
  unfold completionPredecessor
  rw [List.getD_append_right _ _ _ _ (by omega),show a-1-P.length=0 by omega]

theorem pred_lower_shift (P P' W : Pat) (a low d : ℕ)
    (h : P.length+1=a) (h' : P'.length+1=a+d) (apos : 0<a) (lo : low<a)
    (old : completionPredecessor (P++W) a=low) :
    completionPredecessor (P'++W.map (mapRow (sh a d))) (a+d)=low := by
  have z : sh a d 0=0 := by simp [sh,apos]
  have r0 : mapRow (sh a d) ([],0)=([],0) := rfl
  rw [pred_at_first _ _ _ h',←r0,List.getD_map]
  have eq : fromEnd ((mapRow (sh a d) (W.getD 0 ([],0))).1) 3=
      sh a d (fromEnd (W.getD 0 ([],0)).1 3) := by
    simp only [mapRow,fromEnd,List.length_map]
    conv_lhs => enter [3]; rw [←z]
    rw [List.getD_map]
  rw [eq,←pred_at_first _ _ _ h,old]
  simp [sh,lo]

theorem rowFields_shift (r : Row×ℕ) (a d lo : ℕ) (apos : 0<a) (loPre : lo<a)
    (fields : r.1.getD r.2 0=a ∧ r.1.getD (r.2-1) 0=lo) :
    let q := mapRow (sh a d) r
    q.1.getD q.2 0=a+d ∧ q.1.getD (q.2-1) 0=lo := by
  have z : sh a d 0=0 := by simp [sh,apos]
  have eq (j : ℕ) : (r.1.map (sh a d)).getD j 0=sh a d (r.1.getD j 0) := by
    conv_lhs => enter [3]; rw [←z]
    rw [List.getD_map]
  change (r.1.map (sh a d)).getD r.2 0=a+d ∧ (r.1.map (sh a d)).getD (r.2-1) 0=lo
  rw [eq,eq,fields.1,fields.2]
  simp [sh,loPre]

def Carried.next {u v n : ℕ} {F : XFrame u v (n+1)} (R : Carried F) (m : ℕ) :
    Carried (F.next m) where
  lowU := R.lowU
  lowV := R.lowV
  site := R.site+F.shiftBy m
  words := R.words
  preWarm := R.preWarm.map (mapRow (sh F.owner (F.shiftBy m)))
  ordered := R.ordered
  positive := R.positive
  evenWords := R.evenWords
  history := R.history.extend (List.prefix_append ..)
  before := by change R.lowV+2<F.owner+_; have := R.before; omega
  parent_before := Nat.add_lt_add_right R.parent_before _
  coreHead := R.coreHead.extend (List.prefix_append ..)
  archiveWord := R.archiveWord
  word_order := R.word_order
  pre_word := by
    rw [R.pre_word]
    exact (shift_map R.lowU R.lowV F.owner (F.shiftBy m) R.ordered R.before).core_and_rows
      R.history.addresses.1 R.coreHead.p R.coreHead.q R.words R.coreHead.ordered
      R.coreHead.older (by have := R.before; omega) (by have := R.before; omega) R.archiveWord
  pre_head := by
    obtain ⟨S,eq⟩ := R.pre_head
    refine ⟨S.map (mapRow (sh F.owner (F.shiftBy m))),?_⟩
    rw [eq,List.map_append,List.map_singleton,core_shift _ _ _ _ _ _
      R.coreHead.ordered R.coreHead.older R.ordered R.before]
    rfl
  pre_nonempty := by simp [R.pre_nonempty]
  pre_names := by
    intro r hr x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have h := R.pre_names s hs z hz
    exact named_shift R.ordered R.before h.1 h.2
  tail_at := by change R.site+F.shiftBy m+(3*R.words+6)=F.start+F.shiftBy m; have := R.tail_at; omega
  tail := by
    change F.window.map (mapRow (sh F.owner (F.shiftBy m)))=_
    rw [R.tail,List.map_append,
      warmAt_shift _ _ _ _ _ _ _ R.ordered R.before le_rfl R.parent_before.le]
    rfl
  predecessor := by
    exact pred_lower_shift F.older (F.next m).older F.window F.owner (R.lowV+2) (F.shiftBy m)
      F.owner_at (F.next m).owner_at (by have := R.before; omega) R.before R.predecessor
  anchors := by
    intro r hr fit
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
    have h := R.anchors old ho (by simpa [mapRow,suitable] using fit)
    exact ⟨by simpa only [mapRow,List.length_map] using h.1,
      rowFields_shift old F.owner (F.shiftBy m) (R.lowV+2) (by have := R.before; omega) R.before h.2⟩

def carryDrain {u v : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n) (R : Carried F) (x : Choices n), Carried (xDrain n F x)
  | 0,_,seed,_ => seed
  | n+1,F,R,x => carryDrain n (F.next x.1) (R.next x.1) x.2

theorem carryDrain_words {u v : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n) (R : Carried F) (x : Choices n),
      (carryDrain n F R x).words=R.words
  | 0,_,_,_ => rfl
  | n+1,F,R,x => carryDrain_words n (F.next x.1) (R.next x.1) x.2

theorem carryDrain_archiveWord {u v : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n) (R : Carried F) (x : Choices n),
      (carryDrain n F R x).archiveWord=R.archiveWord
  | 0,_,_,_ => rfl
  | n+1,F,R,x => carryDrain_archiveWord n (F.next x.1) (R.next x.1) x.2

def initiallyCarried {Q : Pat} (K : MixedShape Q) (n : ℕ) : Carried (xFrame K n) where
  lowU := K.renewal.u
  lowV := K.renewal.v
  site := K.renewal.site
  words := K.renewal.words
  preWarm := K.renewal.prefixRows
  ordered := K.renewal.ordered
  positive := K.renewal.positive
  evenWords := K.renewal.evenWords
  history := K.renewal_history
  before := K.renewal.before
  parent_before := K.renewal.parent_before
  coreHead := K.renewal.coreHead
  archiveWord := K.renewal.archiveWord
  word_order := K.renewal.word_order
  pre_word := K.renewal.prefix_word
  pre_head := K.renewal.prefix_head
  pre_nonempty := K.renewal.prefix_nonempty
  pre_names := K.renewal.prefix_names
  tail_at := K.renewal.tail_at
  tail := K.renewal.tail
  predecessor := K.windowData.predecessor.trans K.renewal.low
  anchors := by
    intro r hr fit
    have h := K.windowData.anchors r hr fit
    exact ⟨h.1,h.2.1,h.2.2.trans K.renewal.low⟩

theorem actual_cold_carries_exact (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :
    ∃ (u v : ℕ) (F : XFrame u v 0) (R : Carried F), coldNext m l x j y=F.pattern ∧
      R.words=2^(m+1)-2 ∧ siblingWord (2^(l+1)) x=R.archiveWord++[0] := by
  obtain ⟨_,_,K,width,word⟩ := mixedNext_spec_exact m l x
  let n := 2^(j+1)-1
  exact ⟨K.u,K.v,xDrain n (xFrame K n) y,carryDrain n (xFrame K n) (initiallyCarried K n) y,
    coldNext_eq m l x j y K,(carryDrain_words n _ _ y).trans width,by
      rw [carryDrain_archiveWord]
      exact word⟩

theorem actual_cold_carries (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ) (y : Choices (2^(j+1)-1)) :
    ∃ (u v : ℕ) (F : XFrame u v 0), coldNext m l x j y=F.pattern ∧ Nonempty (Carried F) := by
  obtain ⟨K⟩ := (mixedNext_spec m l x).2.2
  let n := 2^(j+1)-1
  exact ⟨K.u,K.v,xDrain n (xFrame K n) y,coldNext_eq m l x j y K,
    ⟨carryDrain n (xFrame K n) (initiallyCarried K n) y⟩⟩

end LogicUnity.CrossRepo.WideRenewalCarry

#print axioms LogicUnity.CrossRepo.WideRenewalCarry.Carried.next
#print axioms LogicUnity.CrossRepo.WideRenewalCarry.actual_cold_carries
