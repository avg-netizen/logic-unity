import LogicUnity.Lanes.AstraA7.OrbitWorld
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open RawPairWords (att)
theorem root_copy {j : ℕ} {Z : Pat} (a : Clear h b D) (hh : 2<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[row h b c j .root])) (s : Stable (Z++[row h b c j .root])) :
    Branch (Z++[row h b c j .root]) (fun _=>Z++D.map (mapRow (action h b j c))) := by
  let r := row h b c j .root
  let f := action h b j c
  obtain ⟨T,rfl⟩ := pre
  let Z := U++D++T
  change Valid (Z++[r]) at v
  change Stable (Z++[r]) at s
  change Branch (Z++[r]) (fun _=>Z++D.map (mapRow f))
  have st := stable_prefix v s (List.prefix_append ..)
  have head : 3≤hd r := hh
  have span : spanRows Z r=D := by
    rw [spanRows,show cutLo r=b by rfl,show cutHi r=c by rfl]
    unfold Z
    rw [show b-1=U.length by omega,List.append_assoc,List.drop_left,
      show c-b=D.length by omega,List.take_left]
  have sub : U++D<+:Z++[r] := (List.prefix_append ..).trans (List.prefix_append ..)
  have pre : base<+:U++D := List.prefix_of_prefix_length_le v.starts sub
    (by change 2≤_;rw [List.length_append];omega)
  have bounds := valid_suffix_bounds (v.prefix pre sub) (U:=U) (B:=D) rfl ad
  have ok (e) (he : e∈D) (x) (hx : x∈e.1) : apEntry r.1 r.2 x=some (f x) := by
    have bound : x≤c := by have := bounds _ he _ hx;omega
    have dom := (a _ he).1 _ hx
    rcases lt_trichotomy x h with lo|rfl|hi
    · simp [r,row,apEntry,fromEnd,f,action,lo,show ¬c<x by omega]
    · simp [r,row,apEntry,fromEnd,f,action,hb,show ¬c<x by omega]
    · simp [r,row,apEntry,fromEnd,f,action,not_lt.mpr hi.le,show ¬c<x by omega,show ¬x<b by omega]
      omega
  have fit : Fits r (spanRows Z r) := by
    rw [span]
    exact fun e he x hx=>⟨_,ok _ he _ hx⟩
  have cp := copied_of_fits v head fit
  have m := Five.scheduled v st cp (by
    intro e he su mv
    rw [span] at he
    have z := (a _ he).2 su
    have lo : gapHi e<b := mv.2
    omega)
  have em : (spanRows Z r).map (mapRow (act r))=D.map (mapRow f) := by
    rw [span]
    apply List.map_congr_left
    intro e he
    exact Prod.ext (List.map_congr_left (fun x hx=>act_eq (rowAt_last v) (ok _ he _ hx))) rfl
  rw [em] at m
  have ca := high_case v head fit
  refine ⟨fun _=>.single ⟨0,by erw [rawStep,ca];exact m⟩,?_⟩
  simp only [forall_const]
  exact exists_congr fun _=>AstraA6.moves_rank_iff (k:=1)
    (by erw [moves,if_pos ca,m];rfl)


theorem point_copy {j : ℕ} {Z : Pat} (a : Clear h b D) (hh : 2<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[pointRow h b c i j])) (s : Stable (Z++[pointRow h b c i j])) :
    Branch (Z++[pointRow h b c i j]) (fun _=>Z++D.map (mapRow (action h b j i))) := by
  let r := pointRow h b c i j
  let f := action h b j i
  obtain ⟨T,rfl⟩ := pre
  let Z := U++D++T
  change Valid (Z++[r]) at v
  change Stable (Z++[r]) at s
  change Branch (Z++[r]) (fun _=>Z++D.map (mapRow f))
  have st := stable_prefix v s (List.prefix_append ..)
  have head : 3≤hd r := hh
  have span : spanRows Z r=D := by
    rw [spanRows,show cutLo r=b by rfl,show cutHi r=c by rfl]
    unfold Z
    rw [show b-1=U.length by omega,List.append_assoc,List.drop_left,
      show c-b=D.length by omega,List.take_left]
  have sub : U++D<+:Z++[r] := (List.prefix_append ..).trans (List.prefix_append ..)
  have pre : base<+:U++D := List.prefix_of_prefix_length_le v.starts sub
    (by change 2≤_;rw [List.length_append];omega)
  have bounds := valid_suffix_bounds (v.prefix pre sub) (U:=U) (B:=D) rfl ad
  have ok (e) (he : e∈D) (x) (hx : x∈e.1) : apEntry r.1 r.2 x=some (f x) := by
    have bound : x≤c := by have := bounds _ he _ hx;omega
    have dom := (a _ he).1 _ hx
    rcases lt_trichotomy x h with lo|rfl|hi
    · simp [r,pointRow,apEntry,fromEnd,f,action,lo,show ¬c<x by omega]
    · simp [r,pointRow,apEntry,fromEnd,f,action,hb,show ¬c<x by omega]
    · simp [r,pointRow,apEntry,fromEnd,f,action,not_lt.mpr hi.le,show ¬c<x by omega,show ¬x<b by omega]
      omega
  have fit : Fits r (spanRows Z r) := by
    rw [span]
    exact fun e he x hx=>⟨_,ok _ he _ hx⟩
  have cp := copied_of_fits v head fit
  have m := Five.scheduled v st cp (by
    intro e he su mv
    rw [span] at he
    have z := (a _ he).2 su
    have lo : gapHi e<b := mv.2
    omega)
  have em : (spanRows Z r).map (mapRow (act r))=D.map (mapRow f) := by
    rw [span]
    apply List.map_congr_left
    intro e he
    exact Prod.ext (List.map_congr_left (fun x hx=>act_eq (rowAt_last v) (ok _ he _ hx))) rfl
  rw [em] at m
  have ca := high_case v head fit
  refine ⟨fun _=>.single ⟨0,by erw [rawStep,ca];exact m⟩,?_⟩
  simp only [forall_const]
  exact exists_congr fun _=>AstraA6.moves_rank_iff (k:=1)
    (by erw [moves,if_pos ca,m];rfl)



theorem leading_call (y : Clear h b D) (k : 0<D.length) (hh : 2<h) (hb : h<b) (ad : U.length+1=b)
    (eq : b+D.length=c) (v : Valid (U++D++[Stages.pair h b c])) (s : Stable (U++D)) :
    Branch (U++D++[Stages.pair h b c]) (fun _=>U++D++tr (action h b c b) D) := by
  let t := Stages.pair h b c
  have head : 3≤hd t := hh
  have span : spanRows (U++D) t=D := by
    rw [spanRows,show cutLo t-1=U.length by change b-1=_;omega,List.drop_left,
      show cutHi t-cutLo t=D.length by change c-b=_;omega,List.take_length]
  have p := List.prefix_append (U++D) [t]
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts p
    (by change 2≤_;rw [List.length_append];omega)) p
  have bd := valid_suffix_bounds w rfl ad
  have cp : copied (U++D++[t])=some (U++D++tr (action h b c b) D) := by
    rw [copied_form v head,span]
    suffices e : optMap (remap t) D=some (tr (action h b c b) D) by rw [e];rfl
    apply optMap_eq_map
    intro r hr
    unfold remap t Stages.pair
    simp only [RawPairEncoding.ap_pair (show b≠0 by omega)]
    rw [optMap_eq_map (g:=action h b c b) (by
      intro x hx
      have a := (y _ hr).1 _ hx
      rw [RawPairEncoding.apEntry_pair_keep hb (by omega) (by have := bd r hr x hx;omega)
        (by omega)]
      unfold att action
      split_ifs <;> simp;omega)]
    rfl
  have cb := high_case v head (fits_of_copy v head (by erw [cp];simp))
  have mb := Five.scheduled v s cp (by
    intro r hr su mv
    rw [span] at hr
    exact False.elim ((not_lt.mpr ((y _ hr).2 su)) mv.2))
  exact ⟨fun _=>.single ⟨0,by erw [rawStep,cb];exact mb⟩,
    by simp only [forall_const];exact transRank cb mb⟩


theorem read (hb : 2<b) (ad : U.length+1=b) (v : Valid (U++(D++[pt b i]))) :
    Branch (U++(D++[pt b i])) (fun m=>U++copies b D (2^(m+1))) := by
  rw [←List.append_assoc] at v ⊢
  apply limit_branch
  intro m
  erw [(node_run (p:=b) hb v m).2,show b-1=U.length by omega,List.take_left,List.drop_left]


#print axioms root_copy
#print axioms point_copy
#print axioms leading_call
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
