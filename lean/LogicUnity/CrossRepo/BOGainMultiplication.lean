import LogicUnity.CrossRepo.RawPayloadOverlap

/-! The fixed compact BO limit is not just one of two
possible ordinal values for BO. A literal chain through
the 5-, 4- and 3-pointer prefixes of the compact stages
forces the next gain to dominate the previous gain times
omega. It settles the series alternative independently
of any identification of the resulting ordinal with μ. -/
namespace LogicUnity.CrossRepo.BOGainMultiplication

open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawStableFrontier RawCallOrder RawMacroLeaves RawLiteralReach
open RawStablePrefixAccess RawRankCutCertificates RawAncestrySignatures
open BlockAmplification RawReplicaSweep RawFrozenSuffixCopy RawIsolatedProduct BOGainLimit BOGainSeriesValue
open scoped Ordinal

private abbrev O := Ordinal.{0}

def atCut (n : ℕ) := (compact n).length+1
def stub (j : ℕ) : Row×ℕ := ([3,4,j,j+1],1)
def part (n a : ℕ) := compact n++[nodeRow a (atCut n)]
private def rootPart (n : ℕ) := compact n++[rooted (atCut n)]
private def stem3 : Pat := base++[rt 3]
def stem4 : Pat := stem3++[pt 3 4]

private theorem compact_seam (n : ℕ) :
    compact n=stem4++[stub 5]++pairs 6 n := by
  simp only [compact,BOGainLimit.seed,stem4,stem3,stub,List.append_assoc,List.cons_append,List.nil_append]

private theorem cut_ge (n : ℕ) : 6≤atCut n := by
  simp only [atCut,compact_seam,List.length_append,List.length_singleton,stem4,stem3,
    show base.length=2 from rfl]
  omega

private theorem next_eq (n : ℕ) :
    compact (n+1)=rootPart n++[([5,atCut n,atCut n+1,atCut n+2],1)] := by
  have e : atCut n=6+2*n := by
    simp only [atCut,compact,BOGainLimit.seed,List.length_append,List.length_cons,List.length_nil]
    have l (m : ℕ) : (pairs 6 m).length=2*m := by
      induction m with
      | zero => rfl
      | succ m ih => simp [pairs,BOGainLimit.pair,ih];omega
    rw [l]
    change base.length+3+2*n+1=6+2*n
    rw [show base.length=2 from rfl];omega
  simp only [compact,pairs,BOGainLimit.pair,rootPart,e,List.append_assoc,List.cons_append,List.nil_append]

private theorem part_case (n : ℕ) {a : ℕ} (ha : 0<a) : Raw.case (part n a)=.limit := by
  obtain ⟨D,d⟩ := (compact_valid n).starts
  unfold part
  rw [←d,case_node,if_neg (by omega)]

private theorem part_stable (n a : ℕ) (ha : 0<a) : Stable (part n a) :=
  stable_append_unsuitable (compact_stable n) (by simp [nodeRow,show a≠0 by omega,suitable])

private theorem root_copy (n : ℕ) :
    copied (rootPart n)=some (part n 5) := by
  let j := atCut n
  let D := [stub 5]++pairs 6 n
  have ge := cut_ge n
  have old : compact n=stem3++[pt 3 4]++D := by
    simp only [compact_seam,stem4,D,List.append_assoc]
  have cp : optMap (remap (rooted j)) [pt 3 4]=some [pt 5 j] := by
    simp [optMap,remap,ap,apEntry,fromEnd,List.getD,rooted,pt]
  unfold rootPart part
  rw [old]
  change copied (stem3++[pt 3 4]++D++[rooted j])=
    some (stem3++[pt 3 4]++D++[pt 5 j])
  exact copied_block (pre:=stem3) (blk:=[pt 3 4]) (mid:=D) (t:=(rooted j).1) (l:=2)
    (by change 4≤5;decide) rfl rfl (by simp [stem3,base];omega) cp

private theorem root_move (n : ℕ) :
    Raw.case (rootPart n)=.M ∧ M (rootPart n)=some (part n 5) := by
  have cp := root_copy n
  have ge := cut_ge n
  have c : Raw.case (rootPart n)=.M := by
    rw [Raw.case,if_neg (by simp only [rootPart,List.length_append,List.length_singleton];dsimp [atCut] at ge;omega),
      cp,if_neg (by simp)]
    unfold rootPart rooted
    rw [kind_concat (by dsimp [atCut] at ge;omega)]
    simp
  exact ⟨c,M_of_triv cp (by simpa only [List.append_nil] using part_stable n 5 (by decide) [])⟩

private theorem part_E1 (n : ℕ) {a : ℕ} (lo : 0<a) (hi : a<atCut n) :
    E (part n a) 1=some (compact n++tr (sh a (atCut n-a)) ((compact n).drop (a-1))) := by
  have p : a≤(compact n).length := by dsimp [atCut] at hi;omega
  have e := affine_Estep (compact_valid n) lo p
  unfold part E
  simp only [List.getLast?_concat,List.dropLast_concat,nodeRow,if_neg (show a≠0 by omega),
    List.length_cons,List.length_nil,fromEnd,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
    show 6-3=3 by decide,Option.getD_some,Eiter,Option.bind_some,Option.bind_eq_bind]
  change ((Estep a (compact n)).bind some)=_
  dsimp only at e
  rw [e,Option.bind_some]
  have sz : ((compact n).drop (a-1)).length=atCut n-a := by
    rw [List.length_drop]
    dsimp [atCut]
    omega
  rw [sz]
  rfl

private theorem first_open_prefix (n : ℕ) :
    ∃ Q,E (part n 5) 1=some Q ∧ (compact n++[stub (atCut n)])<+:Q := by
  have ge := cut_ge n
  have e := part_E1 n (by decide : 0<5) (by omega : 5<atCut n)
  refine ⟨_,e,?_⟩
  have tail : (compact n).drop (5-1)=[stub 5]++pairs 6 n := by
    rw [compact_seam,List.append_assoc]
    change (stem4++([stub 5]++pairs 6 n)).drop stem4.length=_
    exact List.drop_left
  rw [tail,tr_add]
  have move : tr (sh 5 (atCut n-5)) [stub 5]=[stub (atCut n)] := by
    simp [tr,stub,mapRow,sh]
    omega
  rw [move,←List.append_assoc]
  exact List.prefix_append ..

private def bridgeMap (j x : ℕ) : ℕ :=
  if x<3 then x else if x=3 then 4 else x+(j-4)

private theorem bridge_entry {j x : ℕ} (lo : 5≤j) (hi : x≤j) :
    apEntry (stub j).1 1 x=some (bridgeMap j x) := by
  unfold apEntry stub fromEnd bridgeMap
  simp only [List.getD_cons_zero,List.length_cons,List.length_nil,List.getD_cons_succ,
    show 4-(1+1)=2 by decide,show 4-(1+2)=1 by decide,show 4-2=2 by decide,List.headD_cons]
  split_ifs <;> (try simp_all) <;> omega

private theorem bridge_copy_at {T : Pat} (v : Valid (stem4++T)) :
    let P := stem4++T
    let j := P.length+1
    copied (P++[stub j])=some (P++tr (bridgeMap j) (P.drop 3)) := by
  let P := stem4++T
  let j := P.length+1
  let D := [pt 3 4]++T
  have ge : 5≤j := by simp [j,P,stem4,stem3,base]
  have de : P=stem3++D := by simp only [P,stem4,D,List.append_assoc]
  have pre : stem3.length+1=4 := rfl
  have vd : Valid (stem3++D) := de ▸ v
  have bound := valid_suffix_bounds vd rfl pre
  have tail : P.drop 3=D := by rw [de];change (stem3++D).drop stem3.length=D;exact List.drop_left
  have endD : D.length=j-4 := by
    have e := congrArg List.length de
    simp only [List.length_append,show stem3.length=3 from rfl] at e
    dsimp [j,atCut];omega
  have opt : optMap (remap (stub j)) D=some (tr (bridgeMap j) D) := by
    apply optMap_eq_map
    intro t m
    unfold remap
    change Option.map (fun w=>(w,t.2)) (ap t.1 (stub j).1 1)=_
    rw [ap_of_entries (g:=bridgeMap j) (t:=(stub j).1) (l:=1) (by change ¬(4<3 ∨ 4=0);decide)
      (fun x hx=>bridge_entry ge (by have := bound t m x hx;omega))]
    rfl
  change copied (P++[stub j])=some (P++tr (bridgeMap j) (P.drop 3))
  rw [tail,de]
  have out := copied_block (pre:=stem3) (blk:=D) (mid:=[]) (t:=(stub j).1) (l:=1)
    (by change 3≤4;decide) rfl endD (by simp [stem3,base];omega) opt
  simpa only [List.append_nil,stub,j] using out

private theorem stable_of_copy_prefix {P C U : Pat}
    (copy : copied P=some C) (keep : U<+:C) (stable : Stable U) :
    ∃ Q,M P=some Q ∧ U<+:Q := by
  let ks := (List.range C.length).reverse.filter (fun k=>suitable (C.getD k ([],0)).1)
  refine ⟨ks.foldl (fun X k=>fullcomp X (k+1)) C,by simp only [M,copy,Option.map_some,ks],?_⟩
  apply protected_fold_prefix stable keep
  intro j mem inside
  have good := (List.mem_filter.mp mem).2
  have jj : j<C.length := inside.trans_le keep.length_le
  rw [List.getD_eq_getElem _ _ jj] at good
  rw [List.getD_eq_getElem _ _ inside,keep.getElem inside]
  exact good

theorem bridge_move_at {T : Pat} (v : Valid (stem4++T)) (s : Stable (stem4++T)) :
    let P := stem4++T
    let j := P.length+1
    ∃ Q,Raw.case (P++[stub j])=.M ∧
      M (P++[stub j])=some Q ∧ P++[nodeRow 4 j]<+:Q := by
  let P := stem4++T
  let j := P.length+1
  have ge : 5≤j := by simp [j,P,stem4,stem3,base]
  have cp := bridge_copy_at v
  have dc : P.drop 3=[pt 3 4]++T := by
    simp only [P,stem4,List.append_assoc]
    change (stem3++([pt 3 4]++T)).drop stem3.length=_
    exact List.drop_left
  have fx : tr (bridgeMap j) [pt 3 4]=[pt 4 j] := by
    simp [tr,pt,mapRow,bridgeMap]
    omega
  have keep : P++[nodeRow 4 j]<+:P++tr (bridgeMap j) (P.drop 3) := by
    rw [dc,tr_add,fx]
    change P++[pt 4 j]<+:P++([pt 4 j]++tr (bridgeMap j) T)
    rw [←List.append_assoc]
    exact List.prefix_append ..
  have stable : Stable (P++[nodeRow 4 j]) :=
    stable_append_unsuitable s (by simp [nodeRow,suitable])
  obtain ⟨Q,m,q⟩ := stable_of_copy_prefix cp keep stable
  have kind : Raw.case (P++[stub j])=.M := by
    rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton];have e : P.length+1=j := rfl;omega),
      cp,if_neg (by simp)]
    unfold stub
    rw [kind_concat (by have e : P.length+1=j := rfl;omega)]
    simp
  exact ⟨Q,kind,m,q⟩

private theorem bridge_move (n : ℕ) :
    ∃ Q,Raw.case (compact n++[stub (atCut n)])=.M ∧
      M (compact n++[stub (atCut n)])=some Q ∧ part n 4<+:Q := by
  have e : compact n=stem4++([stub 5]++pairs 6 n) := by rw [compact_seam,List.append_assoc]
  have f := bridge_move_at (T:=[stub 5]++pairs 6 n) (e ▸ compact_valid n) (e ▸ compact_stable n)
  dsimp only at f
  simpa only [part,atCut,←e] using f

private theorem second_open_prefix (n : ℕ) :
    ∃ Q,E (part n 4) 1=some Q ∧ part n 3<+:Q := by
  have ge := cut_ge n
  have e := part_E1 n (by decide : 0<4) (by omega : 4<atCut n)
  refine ⟨_,e,?_⟩
  have tail : (compact n).drop (4-1)=[pt 3 4]++([stub 5]++pairs 6 n) := by
    simp only [compact_seam,stem4,List.append_assoc]
    change (stem3++([pt 3 4]++([stub 5]++pairs 6 n))).drop stem3.length=_
    exact List.drop_left
  rw [tail,tr_add]
  have move : tr (sh 4 (atCut n-4)) [pt 3 4]=[pt 3 (atCut n)] := by
    simp [tr,pt,mapRow,sh]
    omega
  rw [move,←List.append_assoc]
  exact List.prefix_append ..

private theorem part3_rank (n : ℕ) :
    HasRankRaw (part (n+1) 3) (BOCutSeries.gain (n+1)*ω) := by
  let D := BOErasedGain.transplanted (Floor.bare (n+1))
  have e : base++D=compact (n+1) := compact_eq _
  have pos : 0<D.length := by simp [D,BOErasedGain.transplanted]
  have p : omegaPointer D=part (n+1) 3 := by
    simp only [omegaPointer,part,atCut,e]
  rw [←p]
  exact omega_pointer_rank pos (e.symm ▸ compact_valid _) (e.symm ▸ compact_stable _)
    (BOErasedGain.transplanted_isolated _) (e.symm ▸ BOGainLimit.compact_rank n)

theorem below_fifth (n : ℕ) : Below (part n 5) (compact (n+1)) := by
  let P := compact n
  let j := atCut n
  have lo : ∀ {D : Pat},2≤(P++D).length := by have := (compact_valid n).base_len; simp only [List.length_append,P];omega
  have rootKeep : rootPart n<+:compact (n+1) := by rw [next_eq n];exact List.prefix_append ..
  have root : Below (rootPart n) (compact (n+1)) :=
    below_prefix (stable_prefix (compact_valid _) (compact_stable _) rootKeep)
      (lo (D:=[rooted j])) rootKeep
  have one : Below (part n 5) (rootPart n) :=
    below_M (root_move n).1 (root_move n).2
  intro α hr
  exact (Below.comp one root) hr

theorem below_fourth (n : ℕ) : Below (part n 4) (compact (n+1)) := by
  let P := compact n
  let j := atCut n
  have lo : ∀ {D : Pat},2≤(P++D).length := by have := (compact_valid n).base_len; simp only [List.length_append,P];omega
  obtain ⟨Q,e,pre⟩ := first_open_prefix n
  have two : Below (P++[stub j]) (part n 5) := Below.comp
    (below_prefix (stable_append_unsuitable (compact_stable n) (by change suitable [3,4,j,j+1]=false;simp [suitable])) lo pre)
    (below_E 0 (part_case n (by decide : 0<5)) e)
  obtain ⟨S,c,m,keep⟩ := bridge_move n
  have three : Below (part n 4) (P++[stub j]) := Below.comp
    (below_prefix (part_stable n 4 (by decide)) lo keep) (below_M c m)
  intro α hr
  exact (Below.comp three (Below.comp two (below_fifth n))) hr

private theorem below_ribbon (n : ℕ) : Below (part n 3) (compact (n+1)) := by
  obtain ⟨T,f,keep⟩ := second_open_prefix n
  have lo : 2≤(part n 3).length := by
    have v := (compact_valid n).base_len
    simp only [part,List.length_append,List.length_singleton]
    omega
  have four : Below (part n 3) (part n 4) := Below.comp
    (below_prefix (part_stable n 3 (by decide)) lo keep)
    (below_E 0 (part_case n (by decide : 0<4)) f)
  intro α hr
  exact (Below.comp four (below_fourth n)) hr

theorem gain_mul_omega_le_next (n : ℕ) :
    BOCutSeries.gain (n+1)*ω ≤ BOCutSeries.gain (n+2) := by
  obtain ⟨a,le,hr⟩ := below_ribbon (n+1) (BOGainLimit.compact_rank (n+1))
  rwa [hasRankRaw_unique hr (part3_rank n)] at le

theorem gain_double_strict (n : ℕ) :
    BOCutSeries.gain n + BOCutSeries.gain n < ν := by
  have above (k : ℕ) : BOCutSeries.gain (k+1)+BOCutSeries.gain (k+1)<ν := by
    let d := BOCutSeries.gain (k+1)
    have pos : 0<d := BOCutSeries.gain_positive _
    have lt : d*(2:O)<d*ω :=
      (Ordinal.isNormal_mul_right pos).strictMono (by exact_mod_cast (Ordinal.natCast_lt_omega0 2))
    have two : d*(2:O)=d+d := by rw [show (2:O)=1+1 by norm_num,mul_add_one,mul_one]
    have n1 : BOCutSeries.gain (k+2) ≤ ν := Ordinal.le_iSup (fun m=>BOCutSeries.gain (m+1)) (k+1)
    exact (two ▸ lt).trans_le ((gain_mul_omega_le_next k).trans n1)
  cases n with
  | zero => exact (add_le_add BOGainSeriesValue.early_lt.le BOGainSeriesValue.early_lt.le).trans_lt (above 0)
  | succ n => exact above n

theorem bo_has_compact_rank : HasRankRaw Named.bo ν := by
  classical
  have no : ¬∃ n,ν ≤ BOCutSeries.gain n+BOCutSeries.gain n := by
    rintro ⟨n,contra⟩
    exact (gain_double_strict n).not_ge contra
  simpa only [if_neg no] using BOGainSeriesValue.exact_bo_rank

theorem gain_strict_below_compact_limit (n : ℕ) : BOCutSeries.gain n<ν :=
  (le_self_add : BOCutSeries.gain n≤BOCutSeries.gain n+BOCutSeries.gain n).trans_lt
    (gain_double_strict n)

theorem compact_limit_closed_mul_omega {x : O} (hx : x<ν) : x*ω<ν := by
  have e : ∃ k,x<BOCutSeries.gain (k+1) := by
    by_contra! no
    exact hx.not_ge (Ordinal.iSup_le no)
  obtain ⟨k,hk⟩ := e
  exact ((mul_le_mul_left hk.le ω).trans (gain_mul_omega_le_next k)).trans_lt
    (gain_strict_below_compact_limit (k+2))

theorem bo_rank_iff_same_as_gain_limit (a : O) :
    HasRankRaw Named.bo a ↔ HasRankRaw gainLimit a := by
  constructor
  · intro h
    exact hasRankRaw_unique bo_has_compact_rank h ▸ BOGainSeriesValue.compact_rank
  · intro h
    exact hasRankRaw_unique BOGainSeriesValue.compact_rank h ▸ bo_has_compact_rank

#print axioms gain_mul_omega_le_next
#print axioms bo_has_compact_rank
end LogicUnity.CrossRepo.BOGainMultiplication
