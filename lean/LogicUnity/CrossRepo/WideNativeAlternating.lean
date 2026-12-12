import LogicUnity.CrossRepo.WideWarmSweep
import LogicUnity.CrossRepo.WideNativeSecondReplay

/-! The native echo lands on the already checked warm alternation.
This file identifies the literal tape, not just its lengths. -/
namespace LogicUnity.CrossRepo.WideNativeAlternating

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransferComplete WideNativeTransferReplay
open LogicUnity.CrossRepo.WideNativeTransfer WideNativeEchoSource WideNativeEchoReplay
open LogicUnity.CrossRepo.WideNativeEchoComplete WideNativeEchoCopy WideNativeSecondSource
open LogicUnity.CrossRepo.WideCompletionWord WideXDrain WideNormalizationTrace WideWarmExit
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmRun WideWarmSweep
open LogicUnity.CrossRepo.WideAlternatingSeam (Y Z Z_case predecessor_append)

private def relabel (u v a n x : ℕ) : ℕ :=
  bump (a+3+3*n) (relocate v a n (nativeAt u v a x))

theorem shift_ge {u v a n : ℕ} (va : v+1<a) {x : ℕ} (hx : 5≤x) :
    relabel u v a n x=a+3+3*n+x-3 := by
  unfold relabel nativeAt
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  unfold relocate
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  unfold bump
  rw [if_pos (by omega)]
  omega

theorem repeatWord_eq (m : ℕ) : repeatWord m=tape_head 0 1 2 3 4 5 m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [repeatWord_succ,tape_head,WideCompletionWord.body,ih]
    simp only [word_head,X_head,Y,Z,nodeRow,wideRequest,show (4:ℕ)≠0 by decide,if_false,
      List.append_assoc,List.cons_append,List.nil_append]
    have h₁ : 5+3*k+1=6+3*k := by omega
    have h₂ : 5+3*k+2=7+3*k := by omega
    simp only [h₂,h₁,show 6+3*k-1=5+3*k by omega,show 6+3*k+1=7+3*k by omega]

theorem bump_words {u v a : ℕ} (uv : u<v) (va : v+1<a) (n m : ℕ) :
    (repeatWord m).map (mapRow (relabel u v a n)) =
      tape_head u v (a+1) (echoLo a n) (a+3+3*n) (a+5+3*n) m := by
  let F := relabel u v a n
  have r0 : F 0=u := by
    simp [F,relabel,nativeAt,relocate,bump,show u<v+1 by omega,show ¬a+3+3*n<u by omega]
  have r1 : F 1=v := by
    simp [F,relabel,nativeAt,relocate,bump,show ¬a+3+3*n<v by omega]
  have r2 : F 2=a+1 := by
    simp [F,relabel,nativeAt,relocate,bump,show ¬a+3+3*n<a+1 by omega]
  have r3 : F 3=echoLo a n := by
    simp [F,relabel,nativeAt,relocate,bump,echoLo,show ¬a<v+1 by omega,
      show a≠v+1 by omega,show ¬a+3+3*n<a+2+3*n by omega]
  have r4 : F 4=a+3+3*n := by
    have e : a+4-3=a+1 := by omega
    simp [F,relabel,nativeAt,relocate,bump,e,show ¬a+1<v+1 by omega,show a+1≠v+1 by omega,
      show a≠v by omega]
  have general (k : ℕ) : F (5+k)=a+5+3*n+k := by
    rw [show F (5+k)=a+3+3*n+(5+k)-3 from shift_ge va (by omega)]
    omega
  change (repeatWord m).map (mapRow F)=_
  rw [repeatWord_eq,tape_head_map (j':=a+5+3*n) (fun i _=>general i),r0,r1,r2,r3,r4]

theorem bumped_tape {u v a : ℕ} (uv : u<v) (va : v+1<a) (n : ℕ) :
    bumped u v a n=tape_head u v (a+1) (echoLo a n) (a+3+3*n) (a+5+3*n) n := by
  unfold bumped rest
  rw [List.map_map,List.map_map,←bump_words uv va n n]
  apply List.map_congr_left
  intro r hr
  simp only [mapRow,List.map_map,Function.comp_apply,relabel]
  rfl

theorem echo_tape {u v a : ℕ} (uv : u<v) (va : v+1<a) (k : ℕ) :
    echoShift u v a (k+1) =
      tape_head u v (echoLo a (k+1)) (echoHi a (k+1)) (echoHi a (k+1)+1)
        (echoHi a (k+1)+4) k ++
      pair_head u v (echoLo a (k+1)) (echoHi a (k+1)) (echoHi a (k+1)+1)
        (echoHi a (k+1)+4+3*k) := by
  let n := k+1
  let H := echoLo a n
  let L := echoHi a n
  let f := fun x=>bump (L+2) (echoRename a n x)
  have h : H=a+2+3*n := rfl
  have l : L=a+4+6*n := rfl
  have fu : f u=u := by
    simp [f,echoRename,bump,show u≤a by omega,show ¬L+2<u by omega]
  have fv : f v=v := by
    simp [f,echoRename,bump,show v≤a by omega,show ¬L+2<v by omega]
  have fp : f (a+1)=H := by
    simp [f,echoRename,bump,show ¬L+2<echoLo a n by change ¬L+2<H; omega,H]
  have atH (i : ℕ) : echoRename a n (H+i)=L+i := by
    unfold echoRename
    rw [if_neg (by omega),if_neg (by omega)]
    change L+(H+i)-H=L+i
    omega
  have fH : f H=L := by
    have h0 : echoRename a n H=L := by simpa only [Nat.add_zero] using atH 0
    simp [f,h0,bump]
  have fJ : f (a+3+3*n)=L+1 := by
    have e : a+3+3*n=H+1 := by omega
    rw [e]
    simp [f,atH,bump,show ¬L+2<L+1 by omega]
  have fa (i : ℕ) : f (a+5+3*n+i)=L+4+i := by
    have e : a+5+3*n+i=H+(3+i) := by omega
    rw [e]
    simp [f,atH,bump,show L+2<L+(3+i) by omega]
    omega
  unfold echoShift echoed
  rw [bumped_tape uv va,tape_head,word_head,List.dropLast_append_of_ne_nil (by simp : [_ , _, _]≠[])]
  change ((tape_head u v (a+1) H (a+3+3*n) (a+5+3*n) k++
      pair_head u v (a+1) H (a+3+3*n) (a+5+3*n+3*k)).map
      (mapRow (echoRename a n))).map (mapRow (bump (L+2)))=_
  have comp : (mapRow (bump (L+2)) ∘ mapRow (echoRename a n))=mapRow f := by
    funext r
    simp only [Function.comp_apply,mapRow,List.map_map,f]
    rfl
  simp only [List.map_map,comp,List.map_append]
  rw [tape_head_map (j':=L+4) (fun i _=>fa i),pair_head_map (j':=L+4+3*k)
    (fun i _=>by simpa only [Nat.add_assoc] using fa (3*k+i)),fu,fv,fp,fH,fJ]

def preRows {u v : ℕ} (F : XFrame u v 0) (n : ℕ) : Pat :=
  (corrected F n).dropLast++[firstRow u v (echoLo F.owner n) (echoHi F.owner n)]

theorem pre_length {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) : (preRows F n).length=echoHi F.owner n := by
  simp [preRows,corrected_length F form]
  have h : 0<echoHi F.owner n := by unfold echoHi; omega
  omega

def site {u v : ℕ} (F : XFrame u v 0) {k : ℕ}
    (form : F.window=bodyAt u v F.owner (k+1)) : HeadSite k where
  u := u
  v := v
  head_increases := F.head_order
  preRows := preRows F (k+1)
  spine := [F.owner+1]
  parent := echoLo F.owner (k+1)
  seam := echoHi F.owner (k+1)
  start := echoHi F.owner (k+1)+1
  start_at := by rw [pre_length F form]
  parent_large := by have := F.owner_lo; unfold echoLo; omega
  parent_before := by unfold echoLo echoHi; omega
  seam_before := Nat.lt_succ_self _
  older := by intro a ha; have := List.mem_singleton.mp ha; unfold echoLo; omega
  small := by change F.owner+1<echoLo F.owner (k+1); unfold echoLo; omega
  stable := stable_even_suffix (corrected_stable F form (by omega))
    (by simp [firstRow,X_head,suitable])
  pred := by change completionPredecessor (preRows F (k+1)) (echoLo F.owner (k+1))=F.owner+1; exact echo_low_pred F form (by omega) _

theorem echo_is_site {u v : ℕ} (F : XFrame u v 0) {k : ℕ}
    (form : F.window=bodyAt u v F.owner (k+1)) :
    echoOut F (k+1)=(site F form).pattern := by
  let a := F.owner
  let n := k+1
  let H := echoLo a n
  let L := echoHi a n
  have front : echoFront u v a n++echoPromoted u v a n=
      [firstRow u v H L]++ribbonHead [u,v,v+1] [a+1] H (L+1) := by
    simp [firstRow,X_head,echoFront,echoPromoted,ribbonHead,evens,evenHead,oddHead,
      List.range_succ,List.range',H,L,Nat.add_assoc]
  have last : WideHeadEven.endY [a+1] (L+1) k=L+5+3*k := by simp [WideHeadEven.endY]; omega
  change ((corrected F n).dropLast++echoFront u v a n++echoPromoted u v a n)++
     echoShift u v a n=_
  rw [List.append_assoc (List.dropLast _),front,echo_tape F.head_order F.owner_lo]
  unfold HeadSite.pattern HeadSite.cut WideHeadEven.cutY WideHeadEven.readY
  change _ = (preRows F n++(ribbonHead [u,v,v+1] [a+1] H (L+1)++
    tape_head u v H L (L+1) (L+1+[a+1].length+2) k)++[
       X_head u v H (L+1) (L+1+[a+1].length+2+3*k)])++
    [Y H L (L+1) (WideHeadEven.endY [a+1] (L+1) k)]
  simp only [preRows,pair_head,List.length_cons,List.length_nil,last,List.append_assoc,Nat.zero_add]
  have d : L+1+1+2=L+4 := by omega
  have e : L+4+3*k+1=L+5+3*k := by omega
  rw [d,e]
  rfl

theorem alternate {u v : ℕ} (F : XFrame u v 0) {k : ℕ}
    (form : F.window=bodyAt u v F.owner (k+1)) :
    Replay (2*k+1) (echoOut F (k+1)) ((site F form).final k) := by
  rw [echo_is_site F form]
  exact HeadSite.run k (site F form)

theorem alternate_rank_iff {u v : ℕ} (F : XFrame u v 0) {k : ℕ}
    (form : F.window=bodyAt u v F.owner (k+1)) {α : Ordinal.{0}} :
    HasRankRaw (echoOut F (k+1)) α ↔ HasRankRaw ((site F form).final k) α :=
  (alternate F form).rank_iff

theorem echo_step {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (pos : 0<n) :
    Replay 1 (corrected F n) (echoOut F n) := by
  have move := echo_M F form pos
  have dispatched : case (corrected F n)=.M := by
    rw [echo_shape F form pos,echoRequest]
    change case (_++[Z (F.owner+1) (echoLo F.owner n) (echoHi F.owner n)])=.M
    apply Z_case
    · have len := corrected_length F form
      rw [echo_shape F form pos,echoRequest] at len
      change (_++[Z (F.owner+1) (echoLo F.owner n) (echoHi F.owner n)]).length=_ at len
      rw [len]
      unfold echoHi
      omega
    · intro bad
      rw [echo_shape F form pos,echoRequest] at move
      change copied (_++[Z (F.owner+1) (echoLo F.owner n) (echoHi F.owner n)])=none at bad
      change M (_++[Z (F.owner+1) (echoLo F.owner n) (echoHi F.owner n)])=_ at move
      rw [M,bad] at move
      cases move
  exact .transient dispatched move (.done _)

theorem site_sweep {u v : ℕ} (F : XFrame u v 0) {r : ℕ}
    (form : F.window=bodyAt u v F.owner (2*r+1)) :
    let C := site F form
    ∃ e P a c, AnchorBottom C e a ∧ Stable P ∧ P.length+1=c ∧ a<c ∧
      (preRows F (2*r+1))<+:P ∧
      Replay (7*r+3) F.prefixRows (bottom C e P a c) := by
  let C := site F form
  have order : C.spine.Pairwise (·<·) := by simp [C,site]
  have above : ∀ x∈C.spine,C.v+1<x := by
    intro x hx
    have id : x=F.owner+1 := List.mem_singleton.mp hx
    have va := F.owner_lo
    change v+1<x
    omega
  obtain ⟨e,P,a,c,h,st,len,ac,keep,last⟩ := even_sweep_to_bottom r C order above
  have initial := transfer_replay F form
  have echo := echo_step F form (by omega)
  have all := ((initial.append echo).append (alternate F form)).append last
  refine ⟨e,P,a,c,h,st,len,ac,keep,?_⟩
  rwa [show 1+1+(2*(2*r)+1)+3*r=7*r+3 by omega] at all

end LogicUnity.CrossRepo.WideNativeAlternating

#print axioms LogicUnity.CrossRepo.WideNativeAlternating.alternate
#print axioms LogicUnity.CrossRepo.WideNativeAlternating.alternate_rank_iff
#print axioms LogicUnity.CrossRepo.WideNativeAlternating.site_sweep
