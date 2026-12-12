import LogicUnity.Lanes.AstraA8.Insert

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

theorem Flex.block (g : Flex p W) (lo : 3≤p) (le : p≤W.length)
    {S : ℕ→Prop} {k : ℕ} (v : Test (repOp (W.take (p-1)) (W.drop (p-1)) S k) (W.drop (p-1)))
    (s : Six ((repOp (W.take (p-1)) (W.drop (p-1)) S k).out (W.drop (p-1)))) :
    A ((repOp (W.take (p-1)) (W.drop (p-1)) S k).out (W.drop (p-1))) := by
  let o := repOp (W.take (p-1)) (W.drop (p-1)) S k
  let d := (W.drop (p-1)).length*k
  have h : (W.take (p-1)).length+1=p := by rw [List.length_take];omega
  have l : p+d-1=o.K.length := by
    simp only [o,repOp,List.length_append,RawTransientClosure.copies_len,d];omega
  have f : o.f=sh p d := by simp only [o,repOp,h,d]
  apply g d _ _ s
  · change A ((o.K++_).take _)
    rw [l,List.take_left];exact v.start
  refine ⟨(List.prefix_append _ _).trans (List.prefix_append ..),?_,?_⟩
  · change (o.K++(W.drop _).map _).length=_
    rw [List.length_append,List.length_map,List.length_drop];omega
  change (o.K++(W.drop _).map (mapRow o.f)).drop _=_
  rw [l,List.drop_left,f]

theorem Flex.simple (g : Flex p W) (lo : 3≤p) (eq : src q=p)
    (kind : hd q=p ∨ hd q<3) (f : Failure W q) : False := by
  rcases f.nice with ⟨i,j,rfl⟩|⟨a,i,j,pa,rfl⟩|⟨hi,_⟩
  · change 2=p at eq;omega
  · change a=p at eq;subst a
    obtain ⟨k,X,_,go,test,pre,fail⟩ := limit_split (S:=fun _=>True) pa f.pre f.six.1
      (clean_pre f.six.2.1 (List.prefix_append ..)) f.start f.fail
      (fun _ _ _ _=>trivial) (by intros;trivial) (by intros;trivial)
    exact fail (g.block lo (node_run pa f.six.1 0).1 test
      (six_closed.pre (six_step f.six go) pre test.target.starts))
  rw [src,if_neg (by omega)] at eq
  have e : hd q=cutLo q := by omega
  have b := cuts (rowAt_last f.six.1)
  obtain ⟨_,s,no⟩ := f.copy hi
  rw [triple_output (c:=p-1) f.six.1 hi e,eq] at s no
  apply no
  apply g.block lo (by omega) _ s
  have bh : base<+:W.take (p-1) := List.prefix_of_prefix_length_le f.pre.starts
    (List.take_prefix ..) (by rw [List.length_take]; change 2≤_;omega)
  apply rep_test bh (by rw [List.take_append_drop];exact f.pre)
    (by rw [List.take_append_drop];exact clean_pre f.six.2.1 (List.prefix_append ..))
    (by rw [List.take_append_drop];exact f.start)
    (by intro _ _ _ _;unfold band;omega) (by intro _ _;unfold band;omega)
    (by intro _ _;unfold band;omega)
  · rw [rep_first,List.take_append_drop];exact f.start
  · rw [←rep_out (S:=band (p-1) p)];exact s.1

/-- A missing name below the lower cut blocks a high exit. -/
theorem Failure.blocked (f : Failure W q) (hi : 3≤hd q) {x : ℕ}
    (m : t∈W.drop (cutLo q-1)) (u : fromEnd t.1 2<cutHi q) (mx : x∈t.1)
    (l : hd q≤x) (b : x<cutLo q) (miss : x∉q.1) : False := by
  have fit := bad_fit f.six.1 f.pre f.start f.fail hi
  have mem : t∈spanRows W q := by
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
    rw [List.getElem_drop,(f.pre.rows _ _).own] at u
    have e := List.getElem_mem (l:=spanRows W q) (n:=j)
      (by rw [spanRows,List.length_take];omega)
    simpa only [spanRows,List.getElem_take] using e
  obtain ⟨_,e⟩ := fit t mem x mx
  have := cuts (rowAt_last f.six.1)
  unfold apEntry at e
  erw [if_neg (show ¬cutHi q<x by omega),if_neg (by change ¬x<hd q;omega),
    if_pos b,if_neg miss] at e
  contradiction

theorem Link.image (l : Link o V t W q) {x : ℕ} (m : x∈q.1) :
    ∃ z, o.S z ∧ o.f z=x := by
  obtain ⟨_,_,_,u,_,_,_,s,_,_,_,_,_,rfl,_⟩ := l
  obtain ⟨z,h,e⟩ := List.mem_map.mp m
  exact ⟨z,s u (by simp) _ h,e⟩

/-- Pair reattachment over a flexible suffix. A shifted copy still
meets an old occurrence of the moved name. -/
theorem Flex.pair (g : Flex p W) (lo : 3≤c) (lt : c<p) (early : Earlier c)
    (eq : src q=p) (head : hd q=c) (len : q.1.length=4) (f : Failure W q) : False := by
  have hi : 3≤hd q := by omega
  rw [src,if_neg (by omega)] at eq
  have u := rowAt_last f.six.1
  have b := cuts u
  have le : p≤W.length := by omega
  obtain ⟨v,s,bad⟩ := f.copy hi
  obtain ⟨d,K,B,t,Y,r,i,test,_,l,fail,_,g'⟩ := peak v s bad (by omega : 3≤p) le g
  have witness : ∃ z∈W.drop (p-1), c∈z.1 := by
    obtain ⟨Y',r',⟨z,link,lt',same,_⟩,_⟩ := pair_tie f hi len (by rwa [head])
    have m := link.1
    have dom : Dom q (src z) := by
      obtain ⟨_,uz⟩ := row_mem f.pre (sub_span m)
      exact v.supported _ m _ (src_mem uz)
    obtain ⟨a,e⟩ := dom lt'
    have h : hd q≤src z := by
      by_contra! h
      have fix := act_eq u (x:=src z) (y:=src z) (by
        unfold apEntry;erw [if_neg (show ¬cutHi q<src z by omega),if_pos h])
      omega
    have clear := pair_clear f.six.1 f.pre f.start f.fail hi len
    obtain ⟨_,uz⟩ := row_mem f.pre (sub_span m)
    have mz := List.mem_of_mem_take m
    have m' := src_mem uz
    have := clear _ mz _ m'
    rw [eq] at mz
    exact ⟨_,mz,by rwa [←show src z=c by omega]⟩
  obtain ⟨pre,se,_,_⟩ := l.data
  have lk : K.length=W.length+d := i.len
  have gap (x : ℕ) (m : x∈r.1) : x<c ∨ x=p+d ∨ K.length<x := by
    obtain ⟨z,dz,rfl⟩ := l.image m
    change Dom q z at dz
    change sh p d (act q z)<c ∨ sh p d (act q z)=p+d ∨ K.length<sh p d (act q z)
    by_cases low : z<cutLo q
    · rcases (Five.short_image u len.le dz low).eq_or_lt with a|a
      · rw [a,eq,sh,if_neg (by omega)];omega
      obtain ⟨fix,h⟩ := external u a dz le_rfl
      rw [fix,sh,if_pos (by omega)];omega
    rw [(act_ren u hi).shift _ (by omega),sh,if_neg (by omega)];omega
  have ur := rowAt_last fail.six.1
  have sr : src r=p+d := by
    have cap := test.ren.low (test.supported t l.1 _ (src_mem
      (row_mem test.valid (List.mem_append_right _ l.1)).choose_spec)) l.2.1
    rw [←se] at cap
    change src r≤K.length at cap
    have := gap _ (src_mem ur)
    by_contra! ne
    exact early _ (by omega) _ fail.bad
  apply g'.simple (by omega) sr _ fail
  by_cases high : 3≤hd r
  · left
    have he := hd_src ur
    rw [src,if_neg (by omega)] at he
    have hh := gap _ (head_mem ur)
    rw [src,if_neg (by omega)] at sr
    have br := cuts ur
    have gt := gap (cutHi r) (end_mem (by omega) (by have := ur.step_fits;omega))
    by_contra ne
    obtain ⟨z,m,hz⟩ := witness
    have mk : mapRow (sh p d) z∈K.drop (p+d-1) := by
      rw [i.tailEq];exact List.mem_map_of_mem m
    have h' : c∈(mapRow (sh p d) z).1 := by
      exact List.mem_map.mpr ⟨c,hz,if_pos lt⟩
    change K<+:Y at pre
    have zle := (Five.addr (fail.pre.prefix (show base<+:K from test.right) pre) (List.mem_of_mem_drop mk)).2.1
    change K<+:Y at pre
    have my : mapRow (sh p d) z∈Y.drop (cutLo r-1) := by
      obtain ⟨L,rfl⟩ := pre
      rw [sr,List.drop_append_of_le_length (by omega)]
      exact List.mem_append_left _ mk
    exact fail.blocked high my (by omega) h' (by omega) (by omega)
      (fun m=>by have := gap _ m;omega)
  exact .inr (by omega)

#print axioms Flex.pair
end LogicUnity.Lanes.AstraA8.Transform
