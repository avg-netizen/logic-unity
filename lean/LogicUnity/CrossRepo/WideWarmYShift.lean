import LogicUnity.CrossRepo.WideWarmBareLate
import LogicUnity.CrossRepo.WideCroppedHeadHistory

/-! A stable Y-site transfers to an affine copy of its
active suffix. All queried older names are genuinely
in the retained prefix, rather than taken on faith. -/
namespace LogicUnity.CrossRepo.WideWarmYShift

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideHeadEven WideHeadOdd
open LogicUnity.CrossRepo.WideAlternatingSeam WideWarmSweep WideWarmBareLate WideWarmSweepSource
open LogicUnity.CrossRepo.WideOuterHeadBody WideOuterHeadTail WideCroppedHeadHistory
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.RawBLPWellFormed WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmPair (shiftedPrefix)

def tail {k : ℕ} (S : HeadSite k) : Pat :=
  WideHeadEven.readY S.u S.v S.spine S.parent S.seam S.start k++
    [X_head S.u S.v S.parent S.start (S.start+S.spine.length+2+3*k)]

def y {k : ℕ} (S : HeadSite k) : Row×ℕ :=
  Y S.parent S.seam S.start (endY S.spine S.start k)

theorem cut_tail {k : ℕ} (S : HeadSite k) : S.cut=S.preRows++tail S := by
  simp [HeadSite.cut,WideHeadEven.cutY,tail,List.append_assoc]

theorem pattern_tail {k : ℕ} (S : HeadSite k) : S.pattern=(S.preRows++tail S)++[y S] := by
  rw [HeadSite.pattern,cut_tail]
  rfl

theorem pre_stable {h d : ℕ} (D : Body h d) : Stable D.pre := by
  have e : D.pre<+:D.prefix := List.prefix_append ..
  have n : 2≤D.pre.length := by have := D.addr; have := D.H.old; omega
  have b := shorter_prefix D.valid.starts e (by change 2≤D.pre.length; exact n)
  exact stable_prefix e (D.valid.prefix b e) D.valid D.stable

theorem pre_take {h d : ℕ} (D : Body h d) : D.pre=D.prefix.take (D.H.a-1) := by
  have a := D.addr
  rw [←a,Nat.add_sub_cancel,Body.prefix,List.take_left]

theorem block_drop {h d : ℕ} (D : Body h d) : D.block=D.prefix.drop (D.H.a-1) := by
  have a := D.addr
  rw [←a,Nat.add_sub_cancel,Body.prefix,List.drop_left]

theorem linked_predecessor {P Q : Pat} (kept : P<+:Q) {x : ℕ} (pos : 0<x) (fit : x≤P.length) :
    completionPredecessor Q x=completionPredecessor P x := predecessor_prefix kept pos fit

def remade {k : ℕ} (S : HeadSite k) (Q : Pat) (b c : ℕ)
    (ready : Stable Q) (addr : Q.length+1=c) (p_b : S.parent<b) (b_c : b<c)
    (pred : completionPredecessor Q S.parent=completionPredecessor S.preRows S.parent) :
    HeadSite k := {
  S with
    preRows := Q
    seam := b
    start := c
    start_at := addr
    parent_before := p_b
    seam_before := b_c
    stable := ready
    pred := pred.trans S.pred
}

theorem tail_shift {k : ℕ} (S : HeadSite k) {cut e : ℕ}
    (old : S.parent<cut) (fit : cut≤S.start) {T : HeadSite k}
    (hu : T.u=S.u) (hv : T.v=S.v) (hp : T.parent=S.parent) (hw : T.spine=S.spine)
    (hb : T.seam=sh cut e S.seam) (hc : T.start=S.start+e) :
    (tail S).map (mapRow (sh cut e))=tail T := by
  let f := sh cut e
  have uv := S.head_increases
  have vp := S.parent_large
  have oldFix (x : ℕ) (low : x<cut) : f x=x := if_pos low
  have new (x : ℕ) : f (S.start+x)=S.start+e+x := by
    change (if S.start+x<cut then S.start+x else S.start+x+e)=_
    rw [if_neg (by omega)]
    omega
  have u : f S.u=S.u := oldFix _ (by omega)
  have v : f S.v=S.v := oldFix _ (by omega)
  have q : f (S.v+1)=S.v+1 := oldFix _ (by omega)
  have p : f S.parent=S.parent := oldFix _ old
  have w : S.spine.map f=S.spine :=
    (List.map_congr_left (fun x hx=>oldFix x ((S.older x hx).trans old))).trans (List.map_id _)
  have M : (WideHeadEven.readY S.u S.v S.spine S.parent S.seam S.start k).map (mapRow f)=
      WideHeadEven.readY S.u S.v S.spine S.parent (f S.seam) (S.start+e) k := by
    unfold WideHeadEven.readY
    rw [List.map_append,ribbonHead_map (c':=S.start+e) (fun a _=>new a),w,p]
    rw [tape_head_map (j':=S.start+e+S.spine.length+2)
      (fun a _=>by simpa only [Nat.add_assoc] using new (S.spine.length+2+a)),u,v,p]
    simp only [List.map_cons,List.map_nil,u,v,q,show f S.start=S.start+e by simpa only [Nat.add_zero] using new 0]
  unfold tail
  rw [List.map_append,List.map_singleton,M,hu,hv,hp,hw,hb,hc]
  have f0 : f (S.start+S.spine.length+2+3*k)=S.start+e+S.spine.length+2+3*k := by
    simpa only [Nat.add_assoc] using new (S.spine.length+2+3*k)
  have f1 : f (S.start+S.spine.length+2+3*k+1)=S.start+e+S.spine.length+2+3*k+1 := by
    simpa only [Nat.add_assoc] using new (S.spine.length+2+3*k+1)
  have fC : f S.start=S.start+e := by simpa only [Nat.add_zero] using new 0
  change _++[mapRow f (X_head S.u S.v S.parent S.start (S.start+S.spine.length+2+3*k))]=_
  simp only [mapRow,X_head,List.map_cons,List.map_nil,u,v,p,fC,f0,f1]
  rfl

theorem y_shift {k : ℕ} (S : HeadSite k) {cut e : ℕ}
    (old : S.parent<cut) (fit : cut≤S.start) {T : HeadSite k}
    (hp : T.parent=S.parent) (hw : T.spine=S.spine)
    (hb : T.seam=sh cut e S.seam) (hc : T.start=S.start+e) :
    mapRow (sh cut e) (y S)=y T := by
  let N := endY S.spine S.start k
  have h : sh cut e S.parent=S.parent := if_pos old
  have aff (n : ℕ) (n0 : S.start≤n) : sh cut e n=n+e := if_neg (not_lt.mpr (fit.trans n0))
  have b : S.start≤N-1 := by dsimp only [N,endY]; omega
  have fa := aff S.start le_rfl
  have f0 := aff (N-1) b
  have f1 := aff N (by omega)
  have f2 := aff (N+1) (by omega)
  have sum : endY S.spine (S.start+e) k=N+e := by simp [N,endY,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  unfold y
  rw [hp,hw,hb,hc,sum]
  change mapRow (sh cut e) (Y S.parent S.seam S.start N)=Y S.parent (sh cut e S.seam) (S.start+e) (N+e)
  simp only [Y,mapRow,List.map_cons,List.map_nil,h,fa,f0,f1,f2,
    show N-1+e=N+e-1 by omega,show N+1+e=N+e+1 by omega]

theorem late_to_bottom {F : Pat} {r : ℕ} (S : HeadSite (2*r+1)) (e : Bool) (J : Frame F)
    (ready : Ready F S) (ok : AnchorOK S e J.anchor) :
    let T := lateSite S e J ready ok
    ∃ b P a c,AnchorBottom T b a ∧ Stable P ∧ P.length+1=c ∧ a<c ∧ T.preRows<+:P ∧
      Replay (7*r+1) (shiftedPrefix S e J.preRows J.anchor J.start) (bottom T b P a c) := by
  let T := lateSite S e J ready ok
  have eq : T.spine=List.range' (J.start+2) S.middleSpine.length := spine_images S e J ready ok
  have order : T.spine.Pairwise (·<·) := eq.symm ▸ List.pairwise_lt_range' 1
  have above : ∀ x∈T.spine,T.v+1<x := by
    intro x hx
    rw [eq] at hx
    obtain ⟨a,lt,e⟩ := List.mem_range'.mp hx
    change J.start+1<x
    omega
  obtain ⟨b,P,a,c,h,s,l,ac,pre,run⟩ := even_sweep_to_bottom r T order above
  refine ⟨b,P,a,c,h,s,l,ac,pre,?_⟩
  have raw := (late_replay S e J ready ok).append run
  rwa [show 2*(2*r)+1+3*r=7*r+1 by omega] at raw

end LogicUnity.CrossRepo.WideWarmYShift
