import LogicUnity.CrossRepo.WideBareWarmReadMap

/-! Uniform return from the warm-only bottom: the new
moving band is one atom followed by the exact count of
preceding warm copies, with no completion gain. -/
namespace LogicUnity.CrossRepo.WideBareWarmRead

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmSource WideBareWarmReadMap WideBareWarmFan
open LogicUnity.CrossRepo.WideNativeBottomSource WideNativeBottomReturn
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideWarmRun WideWarmSweep
open LogicUnity.CrossRepo.WideWarmTall WideWarmEven WideWarmExit WideHeadHistory
open LogicUnity.CrossRepo.WideNormalizationTrace WideCompletionWord
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)

theorem blocks_odd (u v p H k q : ℕ) :
    ∀ r∈blocks u v p H k q,suitable r.1=true →
      ∃ j : ℕ,j<q ∧ r=oddHead [u,v,v+1] [] p (H+(3*k+5)*j+1) := by
  induction q with
  | zero => simp [blocks]
  | succ q ih =>
    intro r hr suit
    rw [blocks] at hr
    rcases List.mem_append.mp hr with h|h
    · obtain ⟨j,lt,eq⟩ := ih r h suit
      exact ⟨j,by omega,eq⟩
    · exact ⟨q,Nat.lt_succ_self _,bareWarm_only_odd _ _ _ _ _ r h suit⟩

def newPrefix {k : ℕ} (C : Chart k) (P : Pat) (a c : ℕ) : Pat :=
  P++evens [C.u,C.v,C.v+1] [C.v+2] a c

theorem image_predecessor {k : ℕ} {C : Chart k} (S : Stamp C) (P D : Pat) (q a c : ℕ)
    (len : P.length+1=c) :
    completionPredecessor ((newPrefix C P a c++result S q a c)++D) (c+2)=c+1 := by
  let Q := newPrefix C P a c
  have ix : Q.length+1=c+2 := by
    simp only [Q,newPrefix,List.length_append,evens_length,List.length_cons,List.length_nil]
    omega
  unfold completionPredecessor
  simp only [result,List.append_assoc]
  change fromEnd ((Q++([atom S.s S.t S.p S.h a c]++(blocks a c (c+2) (c+3) k q++D))).getD (c+2-1) ([],0)).1 3=c+1
  rw [List.getD_append_right _ _ _ _ (by omega),show c+2-1-Q.length=0 by omega]
  rfl

theorem result_local {k : ℕ} {C : Chart k} (S : Stamp C) (P D : Pat) (q a c : ℕ)
    (len : P.length+1=c) :
    ∀ r∈result S q a c,suitable r.1=true →
      Local ((newPrefix C P a c++result S q a c)++D) r := by
  intro r hr fit
  simp only [result,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|arch
  · simp [atom,evenHead,suitable] at fit
  · obtain ⟨j,_,rfl⟩ := blocks_odd _ _ _ _ _ _ r arch fit
    change (c+2≤c+1) ∨
      (c+2-1<((newPrefix C P a c++result S q a c)++D).length ∧
        completionPredecessor ((newPrefix C P a c++result S q a c)++D) (c+2)≤c+1)
    rw [image_predecessor S P D q a c len]
    have qlen : (newPrefix C P a c).length+1=c+2 := by
      simp only [newPrefix,List.length_append,evens_length,List.length_cons,List.length_nil]
      omega
    simp only [List.length_append,result_length]
    exact Or.inr ⟨by omega,le_rfl⟩

theorem raw_bottom {k : ℕ} {C : Chart k} (S : Stamp C) (q : ℕ)
    (e : Bool) (P : Pat) (a c : ℕ) (early : e=false → a=(C.copy q).owner+1)
    (late : e=true → (C.copy q).owner+1<a)
    (st : Stable P) (len : P.length+1=c) (ac : a<c) (keep : (C.copy q).site.preRows<+:P) :
    let T := newPrefix C P a c++result S q a c
    Replay 1 (bottom (C.copy q).site e P a c)
      (T++[firstRow a c (c+2) (destination c k q)]) ∧ Stable T := by
  let b := (C.copy q).owner
  let w := spine C.v b e
  let pad := parityPad e
  let f := relocate C.u C.v w a c pad
  let Q := newPrefix C P a c
  let R := result S q a c
  let X := firstRow a c (c+2) (destination c k q)
  have shape : bottom (C.copy q).site e P a c=Q++[tallRequest C.u C.v w a c pad] := by
    simp [bottom,bottomSpine,Chart.site,Chart.copy,newPrefix,Q,w,pad,b,spine]
  have small : pad≤1 := by cases e <;> decide
  have ord := ordered e C.head_order (C.copy q).owner_gap early late ac
  obtain ⟨lo,hi,own⟩ := cuts C.u C.v b a c e early
  have size : Q.length≠1 := by simp [Q,newPrefix,evens_length]
  have src : (carried S q).Present Q := (carried_present S q).extend
    (keep.trans (List.prefix_append ..))
  have bounds : ∀ r∈(carried S q).rows,∀ x∈r.1,
      x≤(carried S q).stop ∧ (C.u≤x → x<(carried S q).start → x∈tall C.u C.v w a c pad) := by
    intro r hr x hx
    obtain ⟨bnd,names⟩ := carried_entries S q r hr x hx
    refine ⟨bnd,fun low high=>?_⟩
    rcases names low high with rfl|rfl|rfl <;> simp [tall,head]
  have copied := tall_slice_copied Q (carried S q) C.u C.v w a c pad small ord src
    lo.symm ((carried_stop S q).trans hi.symm) size bounds
  have stQ : Stable Q := stable_even_suffix st (evens_unsuitable _ _ _ _ rfl)
  have img : (carried S q).rows.map (mapRow f)=R++[X] := carried_image S q a c e early late ac
  have loc : ∀ r∈(carried S q).rows.map (mapRow f),suitable r.1=true →
      Local (Q++(carried S q).rows.map (mapRow f)) r := by
    rw [img]
    intro r hr fit
    rcases List.mem_append.mp hr with h|h
    · rw [←List.append_assoc]
      exact result_local S P [X] q a c len r h fit
    · obtain rfl := List.mem_singleton.mp h
      simp [X,firstRow,X_head,suitable] at fit
  have mv := tall_slice_M Q (carried S q) C.u C.v w a c pad small ord src
    lo.symm ((carried_stop S q).trans hi.symm) size bounds stQ loc
  have lengths : (tall C.u C.v w a c pad).length≠6 ∧ (tall C.u C.v w a c pad).length≠5 := by
    cases e <;> simp [tall_length,w,spine,pad,parityPad,step]
  have dispatch := case_of_copy size copied (fun h=>lengths.1 h.2.1) lengths.2
  rw [img,←List.append_assoc] at mv
  exact ⟨shape.symm ▸ Replay.transient dispatch mv (.done _),
    stable_append_local stQ (by simpa only [List.append_nil] using result_local S P [] q a c len)⟩

def nextLimit {k : ℕ} {C : Chart k} (S : Stamp C) (P : Pat) (q a c : ℕ) : Pat :=
  (newPrefix C P a c++result S q a c)++[nodeRow (c+2) (destination c k q)]

theorem return_limit {k : ℕ} {C : Chart k} (S : Stamp C) (q : ℕ)
    (e : Bool) (P : Pat) (a c : ℕ) (early : e=false → a=(C.copy q).owner+1)
    (late : e=true → (C.copy q).owner+1<a)
    (st : Stable P) (len : P.length+1=c) (ac : a<c) (keep : (C.copy q).site.preRows<+:P) :
    Replay (S.d+4) (bottom (C.copy q).site e P a c) (nextLimit S P q a c) ∧
      case (nextLimit S P q a c)=.limit := by
  let U := newPrefix C P a c
  let R := result S q a c
  let Q := U++R
  let h := c+2
  let j := destination c k q
  have cP : C.older<+:P := (((List.prefix_append C.older _).trans (List.prefix_append _ _))).trans keep
  have qPre : P<+:Q := (List.prefix_append ..).trans (List.prefix_append ..)
  have baseQ := C.base_in_older.trans (cP.trans qPre)
  have big : Q.length≠1 := by have b := baseQ.length_le; simp [base] at b; omega
  have order : C.v+2<a := by
    have k : C.v+2<(C.copy q).owner := (C.copy q).owner_gap
    have al : (C.copy q).owner+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
    omega
  have uPos : C.u≠0 := by have := S.head_older; omega
  have arPos : a≠0 := by omega
  have outer : (⟨c,[firstRow C.u C.v a c]⟩ : Slice).Present Q := by
    have first : (⟨c,[firstRow C.u C.v a c]⟩ : Slice).Present U := by
      refine ⟨P,[evenHead [C.u,C.v,C.v+1] [C.v+2] a c 1],len,?_⟩
      simp [U,newPrefix,evens,evenHead,firstRow,X_head,List.range_succ,List.range']
    exact first.extend (List.prefix_append ..)
  have inner : (⟨C.v,[firstRow S.s S.t C.u C.v]⟩ : Slice).Present Q := by
    have first := first_ribbon (u:=S.s) (v:=S.t) (p:=S.p) (H:=S.h) (a:=C.u) S.addr
    exact (S.shape.symm ▸ first).extend (cP.trans qPre)
  have old : S.preRows<+:Q := by
    apply List.IsPrefix.trans _ (cP.trans qPre)
    rw [S.shape]
    exact List.prefix_append ..
  obtain ⟨launch,stable⟩ := raw_bottom S q e P a c early late st len ac keep
  change Stable Q at stable
  change Replay 1 _ (Q++[firstRow a c h j]) at launch
  have c0 : copied (Q++[firstRow a c h j])=some (Q++[firstRow C.u C.v h j]) :=
    one_copy (i:=c) rfl rfl (by decide : 5≤6) big outer (first_peel C.head_order order ac) rfl
  have c1 : copied (Q++[firstRow C.u C.v h j])=some (Q++[firstRow S.s S.t h j]) :=
    one_copy (i:=C.v) rfl rfl (by decide : 5≤6) big inner
      (first_peel S.headHistory.addresses.2 S.head_older C.head_order) rfl
  have peel0 := step_from_copy big stable c0 (by simp [firstRow,X_head,suitable])
    (by simp [firstRow,X_head,arPos]) (by simp [firstRow,X_head])
  have peel1 := step_from_copy big stable c1 (by simp [firstRow,X_head,suitable])
    (by simp [firstRow,X_head,uPos]) (by simp [firstRow,X_head])
  have finish := (S.headHistory.extend old).first_return h j (by dsimp [h]; omega) big stable
  have all := ((launch.append peel0).append peel1).append finish
  refine ⟨?_,?_⟩
  · rw [show S.d+4=1+1+1+(S.d+1) by omega]
    exact all
  · obtain ⟨T,eq⟩ := baseQ
    change case (Q++[nodeRow h j])=.limit
    rw [←eq,case_node]
    simp [h]

theorem child_return {r : ℕ} {C : Chart (2*r)} (S : Stamp C) (m : ℕ) :
    ∃ P a c B, E C.pattern (m+1)=some B ∧
      Replay (7*r+S.d+5) B (nextLimit S P (Chart.extra m) a c) ∧
      case (nextLimit S P (Chart.extra m) a c)=.limit := by
  obtain ⟨B,e,P,a,c,child,early,late,st,len,ac,keep,sweep⟩ := C.open_sweep m
  obtain ⟨ret,cl⟩ := return_limit S (Chart.extra m) e P a c early late st len ac keep
  have all := sweep.append ret
  rw [show 7*r+1+(S.d+4)=7*r+S.d+5 by omega] at all
  exact ⟨P,a,c,B,child,all,cl⟩

end LogicUnity.CrossRepo.WideBareWarmRead

#print axioms LogicUnity.CrossRepo.WideBareWarmRead.raw_bottom
#print axioms LogicUnity.CrossRepo.WideBareWarmRead.return_limit
#print axioms LogicUnity.CrossRepo.WideBareWarmRead.child_return
