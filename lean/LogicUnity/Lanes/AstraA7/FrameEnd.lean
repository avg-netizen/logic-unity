import LogicUnity.Lanes.AstraA7.OpenFrame
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks)
open RawReplicaSweep


variable {a b c k : ℕ} {U : Pat}

def past (U : Pat) (a b k : ℕ) := U++[pt a b]++batch a b [] k
def endAt (b k : ℕ) := b+1+k

private theorem to_pair {Z : Pat} (v : Valid (Z++[face a b c])) (s : Stable Z)
    (_ha : 3<a) :
    case (Z++[face a b c])=.M ∧
    M (Z++[face a b c])=some (Z++[Stages.pair a b c]) := by
  have z : Z.length≠1 := by
    have := v.starts.length_le
    change 2≤_ at this
    have lc : c=Z.length+1 := (rowAt_last v).own
    have inc := (rowAt_last v).increasing
    simp [face,Increasing,List.pairwise_cons] at inc;omega
  have cp : copied (Z++[face a b c])=some (Z++[Stages.pair a b c]) := by
    obtain ⟨D,rfl⟩ := (v.dropLast (by simp;have := v.base_len; simp at this;omega)).starts
      |> fun h => (show base<+:Z by simpa using h)
    apply copied_block (pre:=[([0,1,2],1)]) (blk:=[([0,1,2,3],1)]) (mid:=D)
      (t:=[0,1,2,3,a,b,c,c+1]) (l:=4) (by simp) rfl rfl (by simp;omega)
    simp [optMap,ap,apEntry,fromEnd,Stages.pair,show c+3-2=c+1 by omega]
  constructor
  · rw [Raw.case,if_neg (by simp;omega),cp,if_neg (by simp)]
    unfold face
    rw [kind_concat z]
    simp
  simpa [Packets.attach,Packets.faces,Stages.pair,suitable] using Packets.M_attach v s cp

private theorem empty_shape (a b k : ℕ) (ha : 3<a) :
    ∀ r∈pt a b :: batch a b [] k, suitable r.1=false ∧
      ∀ x∈r.1,x≤a ∨ b≤x := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · simp [pt,suitable];omega
  induction k with
  | zero => simp [batch] at hr
  | succ k ih =>
    rw [batch,List.mem_append] at hr
    rcases hr with hr|hr
    · exact ih (List.mem_cons_of_mem _ hr) hr
    simp [cell,rows] at hr
    subst r
    simp [face,suitable];omega

theorem close (h : Ready U a b [] k) :
    let Z := past U a b k
    let n := endAt b k
    let Y := Z++[pt b n]++batch b n [] k
    moves 2 (run U a b [] k)=some Y ∧ Valid Y ∧ Stable Y := by
  intro Z n Y
  have ha := h.low
  have ab := h.lt
  have ad := h.addr
  have eq : run U a b [] k=Z++[face a b n] := by
    rw [run,batch]
    simp [Z,past,n,endAt,cell,rows]
  have v := h.v
  have s := h.s
  rw [eq] at v s
  have st := stable_prefix v s (List.prefix_append ..)
  obtain ⟨ca,ma⟩ := to_pair v st ha
  have vp := M_valid v ma
  let t := Stages.pair a b n
  let S := pt a b :: batch a b [] k
  have l : S.length=n-b := by simp [S,n,endAt];omega
  have split : Z=U++S := by simp [Z,past,S]
  have vz := vp.prefix (List.prefix_of_prefix_length_le vp.starts (List.prefix_append ..)
    (by change 2≤Z.length;rw [split,List.length_append];omega)) (List.prefix_append ..)
  have bounds := valid_suffix_bounds vz split ad
  have cp : copied (Z++[t])=some Y := by
    have im : Y=Z++S.map (mapRow (action a b n b)) := by
      unfold S;rw [image ha ab];simp [Y]
    rw [im,split]
    suffices hh : copied (U++S++[]++[t])=some (U++S++[]++S.map (mapRow (action a b n b))) by
      simpa only [List.append_nil] using hh
    apply copied_block (pre:=U) (blk:=S) (mid:=[]) (t:=[a,b,n,n+1]) (l:=1)
      (by simp) ad l (by simp;omega)
    apply optMap_eq_map
    intro r hr
    rw [ap_of_entries (g:=action a b n b) (by simp [fromEnd];omega) (by
      intro x hx
      have := bounds _ hr _ hx
      have bn : b<n := by unfold n endAt;omega
      have dom := (empty_shape a b k ha _ hr).2 _ hx
      rcases lt_trichotomy x a with lo|rfl|hi
      · simp [apEntry,fromEnd,action,lo,show ¬n<x by omega]
      · simp [apEntry,fromEnd,action,ab,show ¬n<x by omega]
      · simp [apEntry,fromEnd,action,not_lt.mpr hi.le,show ¬n<x by omega,show ¬x<b by omega]
        omega)]
    rfl
  change Valid (Z++[t]) at vp
  have cb := high_case vp (show 3≤hd t from ha.le) (fits_of_copy vp ha.le (by simp [cp]))
  have mb := Five.scheduled vp st cp (by
    intro r hr su
    have se : spanRows Z t=S := by
      rw [spanRows,split,show cutLo t-1=U.length by change b-1=_;omega,
        List.drop_left,show cutHi t-cutLo t=S.length from l.symm,List.take_length]
    rw [se] at hr
    simp [(empty_shape a b k ha _ hr).1] at su)
  refine ⟨?_,M_valid vp mb,RawStableSweep.M_stabilizes vp mb⟩
  rw [eq,moves,if_pos ca,ma,Option.bind_some,moves,if_pos cb,mb];rfl

#print axioms close
end LogicUnity.Lanes.AstraA7.Resumption.Frames
