import LogicUnity.CrossRepo.RawDoubleOverlapReplay
import LogicUnity.CrossRepo.RawIsolatedProduct
import LogicUnity.CrossRepo.RawThreePairFirst

/-! The non-native width-eight/step-three pairs admit
an exact recursive rank calculation. After two M moves,
the shortened family reappears both in the old prefix
and over a fresh column receiver. -/
namespace LogicUnity.CrossRepo.RawDoubleOverlapPairs
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawFrozenSuffixCopy RawIsolatedProduct RawThreePairFirst RawReplicaSweep
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA6.BlockAmplification
open scoped Ordinal

private abbrev O := Ordinal.{0}
abbrev R := Row×ℕ
variable {U Z : Pat} {h b j : ℕ} {n : ℕ}

def wide (h b j : ℕ) : R := ([0,1,2,h,b,j,j+1,j+2],3)
def narrowed (h b j : ℕ) : R := ([h,b,j,j+1,j+2],2)
def pair (h b j : ℕ) : Pat := [rt j,wide h b j]

def pairs (h b k : ℕ) : ℕ→Pat
  | 0 => []
  | n+1 => pairs h b k n ++ pair h b (k+2*n)

def run (U : Pat) (n : ℕ) : Pat :=
  let h := U.length+1
  let b := h+1
  U++[rt h,pt h b]++pairs h b (b+1) n

@[simp] theorem pairs_len (h b k n : ℕ) : (pairs h b k n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih,pair];omega

private theorem base_frame_eq (U : Pat) :
    run U 0=U++[rt (U.length+1),pt (U.length+1) (U.length+2)] := by simp [run,pairs]

private theorem put_root_valid (v : Valid U) : Valid (U++[rt (U.length+1)]) := by
  have b := v.base_len
  apply valid_snoc v
  refine ⟨?_,by change 3≤5;decide,rfl,rfl,by change StepAllowed 5 2;simp [StepAllowed]⟩
  simp [rt,Increasing,List.pairwise_cons]
  omega

private theorem put_pointer_valid (v : Valid U) (pos : 3 ≤ h) (lt : h < U.length+1) :
    Valid (U++[pt h (U.length+1)]) := by
  apply valid_snoc v
  refine ⟨?_,by change 3≤6;decide,rfl,rfl,by change StepAllowed 6 3;simp [StepAllowed]⟩
  simp [pt,Increasing,List.pairwise_cons]
  omega

private theorem base_lookup {P : Pat} (v : Valid P) :
    P.getD 1 ([],0)=([0,1,2,3],1) := by
  obtain ⟨D,eq⟩ := v.starts
  rw [←eq,List.getD_append _ _ _ _ (by decide : 1 < base.length)]
  rfl

private theorem stable_tail' {U T : Pat} (v : Valid (U++T)) (s : Stable U)
    (tail : ∀ r∈T,suitable r.1=true → ∃ j,r=rt j) : Stable (U++T) := by
  intro D r mem su
  rcases List.mem_append.mp mem with old|new
  · simpa only [List.append_assoc] using s (T++D) r old su
  obtain ⟨j,rfl⟩ := tail _ new su
  have atBase : ((U++T)++D).getD 1 ([],0)=([0,1,2,3],1) := by
    rw [List.getD_append _ _ _ _ (by have := v.base_len;omega)]
    exact base_lookup v
  exact triv_root _ atBase j

private theorem full_eq {U : Pat} (n : ℕ) :
    run U (n+1)=run U n++pair (U.length+1) (U.length+2) ((run U n).length+1) := by
  simp only [run,pairs,List.length_append,List.length_cons,List.length_nil,pairs_len]
  have e : U.length+1+1+1+2*n=U.length+2+2*n+1 := by omega
  rw [e]
  simp only [List.append_assoc]

theorem run_valid_stable (v : Valid U) (s : Stable U) (n : ℕ) :
    Valid (run U n) ∧ Stable (run U n) := by
  induction n with
  | zero =>
    have vv := put_pointer_valid (put_root_valid v) (by have := v.base_len;omega : 3≤U.length+1)
      (by simp : U.length+1 < (U++[rt (U.length+1)]).length+1)
    have vu : Valid (run U 0) := by simpa [base_frame_eq,List.append_assoc] using vv
    refine ⟨vu,?_⟩
    rw [base_frame_eq]
    apply stable_tail' ((base_frame_eq U) ▸ vu) s
    intro r m su
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨_,rfl⟩
    · simp [pt,suitable] at su
  | succ n ih =>
    let P := run U n
    let h := U.length+1
    let b := h+1
    let j := P.length+1
    have known : h < b ∧ 3≤h ∧ b < j := by
      have := v.base_len
      simp only [P,run,List.length_append,List.length_cons,List.length_nil,pairs_len,h,b,j]
      omega
    have pv := put_root_valid ih.1
    have ww : RowAt ((P++[rt j]).length+1) (wide h b j) := by
      refine ⟨?_,by change 3≤8;decide,?_,?_,by change StepAllowed 8 3;simp [StepAllowed]⟩
      · simp [wide,Increasing,List.pairwise_cons]
        omega
      · simp [wide,fromEnd,j]
      · simp [wide,fromEnd,j]
    have vv := valid_snoc pv ww
    have equal : run U (n+1)=P++[rt j,wide h b j] := full_eq n
    have vq : Valid (P++[rt j,wide h b j]) := by simpa only [P,j,List.append_assoc,List.singleton_append] using vv
    refine ⟨equal.symm ▸ vq,equal.symm ▸ stable_tail' vq ih.2 ?_⟩
    intro r m su
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨_,rfl⟩
    · simp [wide,suitable] at su

private theorem kind_of_copy {Z Q : Pat} {r : R}
    (sz : 2≤Z.length) (big : r.1.length=8 ∨ r.1.length=5 ∧ 0 < r.1.headD 0)
    (cp : copied (Z++[r])=some Q) : Raw.case (Z++[r])=.M := by
  rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton];omega),
    cp,if_neg (by simp)]
  obtain ⟨s,k⟩ := r
  rw [kind_concat (by omega)]
  rcases big with e|⟨e,pos⟩
  · change s.length=8 at e
    simp [e]
  · change s.length=5 at e
    change 0 < s.headD 0 at pos
    simp [e]
    intro h
    cases s with
    | nil => simp at pos
    | cons a s =>
      have fst := congrArg (fun x : Row=>x.headD 0) h
      have az : a=0 := by simpa [List.take] using fst
      simpa [az] using pos

private theorem wide_to_narrowed (hh : 3≤h) (hb : b=h+1) (bj : b < j)
    (p : Z.length=j) (atH : Z.getD (h-1) ([],0)=rt h)
    (atJ : Z.getD (j-1) ([],0)=rt j)
    (v : Valid (Z++[wide h b j])) (s : Stable Z) :
    Raw.case (Z++[wide h b j])=.M ∧ M (Z++[wide h b j])=some (Z++[narrowed h b j]) := by
  let A := Z.take (h-1)
  let B := (Z.drop h)
  have prof : Z=A++[rt h]++B := by
    have take := List.take_succ_eq_append_getElem (l:=Z) (i:=h-1) (by omega)
    rw [←List.getD_eq_getElem _ _ (by omega),atH,show h-1+1=h by omega] at take
    rw [←take]
    exact (List.take_append_drop ..).symm
  have pin : A.length+1=h := by simp [A,List.length_take];omega
  have apc : optMap (remap (wide h b j)) [rt h]=some [narrowed h b j] := by
    simp [optMap,remap,ap,apEntry,fromEnd,List.getD,wide,narrowed,rt,
      show h≠0 by omega,show 0 < h by omega,show 1 < h by omega,show 2 < h by omega,
      show ¬b < h by omega,show ¬b < 2 by omega,show ¬b < 1 by omega,
      show ¬b < 0 by omega,show ¬h < 0 by omega,show ¬h < 1 by omega,show ¬h < 2 by omega,hb]
    omega
  have nz : A.length+[rt h].length+B.length≠1 := by
    have l := congrArg List.length prof
    simp only [List.length_append] at l
    omega
  have cp : copied (Z++[wide h b j])=some (Z++[narrowed h b j]) := by
    rw [prof]
    exact copied_block (by change 5≤8;decide) pin (by change 1=b-h;omega)
      nz apc
  have st : Stable (Z++[narrowed h b j]) := by
    intro D r m su
    rcases List.mem_append.mp m with old|new
    · simpa only [List.append_assoc] using s ([narrowed h b j]++D) r old su
    obtain rfl := List.mem_singleton.mp new
    have eq : predecessor ((Z++[narrowed h b j])++D) j=2 := by
      unfold predecessor
      rw [List.append_assoc,List.getD_append _ _ _ _ (by omega),atJ]
      rfl
    exact triv_of_predecessor (r:=narrowed h b j) (by change b < j;exact bj)
      (by change predecessor ((Z++[narrowed h b j])++D) j≤b;rw [eq];omega)
  exact ⟨kind_of_copy (by omega) (.inl rfl) cp,M_of_triv cp (by simpa only [List.append_nil] using st [])⟩

private theorem narrowed_entry (hh : 3≤h) (hb : b=h+1) (bj : b < j) {x : ℕ} (bound : x≤j) :
    apEntry (narrowed h b j).1 2 x=some (sh h (j-h) x) := by
  by_cases small : x < h
  · simp [narrowed,apEntry,fromEnd,List.getD,small,sh,not_lt.mpr bound]
  by_cases atH : x=h
  · subst x
    simp [narrowed,apEntry,fromEnd,List.getD,sh,
      show ¬j < h by omega,show h < b by omega]
    omega
  have above : ¬x < b := by omega
  simp [narrowed,apEntry,fromEnd,List.getD,sh,not_lt.mpr bound,small,above]
  omega

private theorem pairs_relocate (hh : 3≤h) (hb : h≤b) (hk : h≤j) (d n : ℕ) :
    tr (sh h d) (pairs h b j n)=pairs (h+d) (b+d) (j+d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,pairs,tr_add,ih]
    congr 1
    simp [pair,rt,wide,tr,mapRow,sh,show 0 < h by omega,show 1 < h by omega,show 2 < h by omega,
      show ¬b < h by omega,show ¬j+2*n < h by omega,show ¬j+2*n+1 < h by omega,
      show ¬j+2*n+2 < h by omega]
    all_goals omega

/-- Exactly two rank-neutral reads return the same
family, with one fewer pair, over its preceding
prefix. Neither M step performs extra completion. -/
theorem run_returns (v : Valid U) (s : Stable U) (n : ℕ) :
    mChain 2 (run U (n+1))=some (run (run U n) n) := by
  let P := run U n
  let j := P.length+1
  let h := U.length+1
  let b := h+1
  let Z := P++[rt j]
  let A := U++[rt h]
  let D := [pt h b]++pairs h b (b+1) n
  let f := sh h (j-h)
  let r := narrowed h b j
  have hh : 3≤h := by have := v.base_len;omega
  have pj : P.length+1=j := rfl
  have Zj : Z.length=j := by simp [Z];omega
  have eq : run U (n+1)=Z++[wide h b j] := by
    rw [full_eq n]
    simp only [Z,P,j,h,b,pair,List.append_assoc,List.cons_append,List.nil_append]
  have vp := (run_valid_stable v s n).1
  have sp := (run_valid_stable v s n).2
  have va := (run_valid_stable v s (n+1)).1
  rw [eq] at va
  have stZ : Stable Z := stable_tail' (put_root_valid vp) sp (by
    intro r mem _; obtain rfl := List.mem_singleton.mp mem;exact ⟨_,rfl⟩)
  have PB : P=A++D := by simp only [P,A,D,run,h,b,List.append_assoc,List.cons_append,List.nil_append]
  have aL : A.length+1=b := by simp [A,h,b]
  have dL : D.length=j-b := by simp [j,P,run,D,h,b];omega
  have bj : b < j := by
    have pos : 0 < D.length := by simp [D]
    omega
  have href : Z.getD (h-1) ([],0)=rt h := by
    dsimp only [Z]
    rw [PB,List.append_assoc A D]
    change ((U++[rt h])++(D++[rt j])).getD (h-1) ([],0)=_
    rw [List.append_assoc U [rt h],show h-1=U.length by simp [h],
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have jref : Z.getD (j-1) ([],0)=rt j := by
    dsimp only [Z]
    rw [show j-1=P.length by simp [j],List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  obtain ⟨c₁,m₁⟩ := wide_to_narrowed hh rfl bj Zj href jref va stZ
  have vd := M_valid va m₁
  have src : Valid (A++D) := PB ▸ vp
  have bd := valid_suffix_bounds src rfl aL
  have transD : tr f D=[pt j (j+1)]++pairs j (j+1) (j+2) n := by
    have A0 : j-h+h=j := by omega
    have R := pairs_relocate hh (by omega : h≤b) (by omega : h≤b+1) (j-h) n
    have h0 : h+(j-h)=j := by omega
    have h1 : b+(j-h)=j+1 := by omega
    have h2 : b+1+(j-h)=j+2 := by omega
    rw [h0,h1,h2] at R
    change tr f ([pt h b]++pairs h b (b+1) n)=_
    rw [tr_add,show tr f (pairs h b (b+1) n)=_ from R]
    simp [tr,pt,mapRow,f,sh,show 0 < h by omega,show 1 < h by omega,show 2 < h by omega,
      show ¬b < h by omega,show ¬b+1 < h by omega,h0,h1,h2]
  have cp : copied (Z++[r])=some (run P n) := by
    have opt : optMap (remap r) D=some (tr f D) := by
      apply optMap_eq_map
      intro t m
      unfold remap
      change Option.map (fun w=>(w,t.2)) (ap t.1 (narrowed h b j).1 2)=_
      rw [ap_of_entries (g:=f) (by change ¬(5 < 4 ∨ b=0);omega) (fun a q=>narrowed_entry hh rfl bj (by have := bd t m a q;omega))]
      rfl
    have e : Z=A++D++[rt j] := by dsimp only [Z];rw [PB]
    have nz : A.length+D.length+[rt j].length≠1 := by simp only [List.length_singleton];omega
    have c := copied_block (show 4≤(narrowed h b j).1.length by change 4≤5;decide) aL
      (by change D.length=j-b;exact dL) nz opt
    change copied ((A++D++[rt j])++[r])=some ((A++D++[rt j])++tr f D) at c
    rw [←e,transD] at c
    simpa only [Z,run,j,List.append_assoc,List.cons_append,List.nil_append] using c
  have st := (run_valid_stable vp sp n).2
  have c₂ := kind_of_copy (by omega : 2≤Z.length) (Or.inr ⟨rfl,by change 0 < h;omega⟩) cp
  have m₂ := M_of_triv cp (by simpa only [List.append_nil] using st [])
  rw [eq,mChain,if_pos c₁,m₁,Option.bind_some,mChain,if_pos c₂,m₂,Option.bind_some,mChain]

theorem zero_pairs_rank {β : O} (v : Valid U) (s : Stable U) (rr : HasRankRaw U β) :
    HasRankRaw (run U 0) (β+ω) := by
  let F : Pat := [rt 3,pt 3 4]
  have vf : Valid (base++F) := valid_iff_syntax.mpr (by decide)
  have iso : Isolated F := by
    intro t m
    simp only [F,List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl|rfl
    · exact Shell.root (z:=[3,4]) rfl (by simp [High])
    · exact Shell.node (z:=[3,4,5]) rfl (by simp [High])
  have rw0 : HasRankRaw (base++[rt 3]) 1 := by
    have h : HasRankRaw (base++[rt 3]) (0+1) := .succ (by decide) (.zero (by decide))
    simpa using h
  have omegaRank : HasRankRaw (base++F) ω := by
    have h := omega_pointer_rank (D:=[rt 3]) (by decide)
      (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
      (fun t m=>iso _ (List.mem_append_left [pt 3 4] m)) rw0
    simpa [F,omegaPointer,nodeRow,pt,base,List.append_assoc] using h
  have eq : inflate U F=run U 0 := by
    have lg := v.base_len
    rw [base_frame_eq]
    simp [inflate,Lift,F,rt,pt,mapRow,sh]
    omega
  rw [←eq]
  exact add_isolated v s vf iso rr omegaRank

theorem run_exact_rank (n : ℕ) {β : O} (v : Valid U) (s : Stable U) (rr : HasRankRaw U β) :
    HasRankRaw (run U n) (β+ω*((2^n:ℕ):O)) := by
  induction n generalizing U β with
  | zero => simpa using zero_pairs_rank v s rr
  | succ n ih =>
    have before := ih v s rr
    obtain ⟨w,t⟩ := run_valid_stable v s n
    have after := ih w t before
    apply (rank_mChain (run_returns v s n)).mpr
    have dbl : ((2^(n+1):ℕ):O)=((2^n:ℕ):O)+((2^n:ℕ):O) := by
      rw [←Nat.cast_add,pow_succ];congr 1;omega
    rw [dbl,mul_add,←add_assoc]
    exact after

#print axioms run_returns
#print axioms run_exact_rank

#print axioms wide_to_narrowed
end LogicUnity.CrossRepo.RawDoubleOverlapPairs
