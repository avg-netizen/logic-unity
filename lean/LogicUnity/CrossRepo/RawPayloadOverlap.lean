import LogicUnity.CrossRepo.RawMixedWidthOverlap

/-! A movable buffer can carry an arbitrary isolated literal
payload of known rank. The two-M return moves that actual
payload with a mixed-width word of double overlaps. Its
ordinal contribution is not inferred from width or step. -/
namespace LogicUnity.CrossRepo.RawPayloadOverlap
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawReplicaSweep RawThreePairFirst
open LogicUnity.Lanes.AstraA7.Resumption LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open scoped Ordinal
private abbrev O := Ordinal.{0}
abbrev R := Row×ℕ
variable {U Z : Pat} {q w h b j : ℕ}



structure OrdinalBuffer (q : ℕ) (γ : O) where
  rows : ℕ → Pat
  size : ℕ
  fit : q-1 ≤ size
  length_rows : ∀ b,(rows b).length=size
  move_rows : ∀ {a b d},3≤a → a≤b → tr (sh a d) (rows b)=rows (b+d)
  attach : ∀ {U β}, Valid U → Stable U → HasRankRaw U β →
    Valid (U++rows (U.length+1)) ∧ Stable (U++rows (U.length+1)) ∧
      HasRankRaw (U++rows (U.length+1)) (β+γ)

variable {γ : O} {B : OrdinalBuffer q γ}

def run (B : OrdinalBuffer q γ) (U : Pat) (W : List ℕ) : Pat :=
  let h := U.length+1
  let b := h+1
  U++[RawParametricOverlap.mark q h]++B.rows b++RawMixedWidthOverlap.pairs q h b (b+B.size) W

theorem run_len (B : OrdinalBuffer q γ) (U : Pat) (W : List ℕ) :
    (run B U W).length=U.length+1+B.size+2*W.length := by
  simp only [run,List.length_append,List.length_singleton,B.length_rows,RawMixedWidthOverlap.pairs_len]

private theorem full_eq (B : OrdinalBuffer q γ) (U : Pat) (W : List ℕ) :
    run B U (W++[w])=run B U W++RawMixedWidthOverlap.pair q w (U.length+1) (U.length+2) ((run B U W).length+1) := by
  rw [run_len]
  have eq : U.length+1+1+B.size+2*W.length=U.length+1+B.size+2*W.length+1 := by omega
  simp only [run,RawMixedWidthOverlap.pairs_append,List.append_assoc,eq,RawMixedWidthOverlap.pairs,List.append_nil]

private theorem zero_state (a : RawParametricOverlap.ready q U) (v : Valid U) (s : Stable U) {β : O} (r : HasRankRaw U β) :
    Valid (run B U []) ∧ Stable (run B U []) ∧ HasRankRaw (run B U []) (β+γ) := by
  obtain ⟨v',s',r'⟩ := RawParametricOverlap.mark_state v s a r
  simpa only [run,RawMixedWidthOverlap.pairs,List.append_nil,List.length_append,List.length_singleton] using B.attach v' s' r'
private theorem extend_state (a : RawParametricOverlap.ready q U) {W : List ℕ} (ok : RawMixedWidthOverlap.widthOK q w)
    (v : Valid (run B U W)) (s : Stable (run B U W)) :
    Valid (run B U (W++[w])) ∧ Stable (run B U (W++[w])) := by
  let P := run B U W
  let j := P.length+1
  let h := U.length+1
  let b := h+1
  have au : RawParametricOverlap.ready q P := by
    simpa only [P,run,List.append_assoc] using
      (RawParametricOverlap.ready_append a ([RawParametricOverlap.mark q h]++B.rows b++RawMixedWidthOverlap.pairs q h b (b+B.size) W))
  have validZ := valid_snoc v (RawParametricOverlap.mark_at (j:=j) au.1
    (by have := au.2.1;change _<P.length+1;omega))
  have stableZ := RawParametricOverlap.mark_keep au s
  have len : (P++[RawParametricOverlap.mark q j]).length+1=j+1 := by simp [j]
  have fit : b+(w-3)<j := by
    have l := run_len B U W
    have := a.1
    have := ok.2
    have := B.fit
    dsimp [b,h,j,P]
    omega
  have row := RawMixedWidthOverlap.ribbon_at ok (by have := a.2.1;change _<U.length+1;omega : q<h) (rfl : h+1=b) fit
  rw [full_eq B U W]
  change Valid (P++[RawParametricOverlap.mark q j,RawMixedWidthOverlap.ribbon q w h b j]) ∧ Stable (P++[RawParametricOverlap.mark q j,RawMixedWidthOverlap.ribbon q w h b j])
  rw [←List.singleton_append,←List.append_assoc]
  exact ⟨valid_snoc validZ (len.symm ▸ row),
    stable_append_unsuitable stableZ (by
      unfold suitable
      rw [RawMixedWidthOverlap.ribbon_len ok]
      simp)⟩
theorem run_returns (a : RawParametricOverlap.ready q U) {W : List ℕ}
    (ok : RawMixedWidthOverlap.WordOK q W) (tail : RawMixedWidthOverlap.widthOK q w)
    (v : Valid (run B U W)) (s : Stable (run B U W))
    (vv : Valid (run B U (W++[w]))) (out : Stable (run B (run B U W) W)) :
    mChain 2 (run B U (W++[w]))=some (run B (run B U W) W) := by
  let P := run B U W
  let j := P.length+1
  let h := U.length+1
  let b := h+1
  let Z := P++[RawParametricOverlap.mark q j]
  let A := U++[RawParametricOverlap.mark q h]
  let D := B.rows b++RawMixedWidthOverlap.pairs q h b (b+B.size) W
  let f := sh h (j-h)
  let r := RawDoubleOverlapPairs.narrowed h b j
  have qh : q<h := by have := a.2.1;dsimp [h];omega
  have hh : 3≤h := by have := a.1;omega
  have pj : P.length+1=j := rfl
  have Zj : Z.length=j := by simp [Z];omega
  have eq : run B U (W++[w])=Z++[RawMixedWidthOverlap.ribbon q w h b j] := by
    rw [full_eq B U W]
    simp only [Z,P,j,h,b,RawMixedWidthOverlap.pair,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq] at vv
  have PB : P=A++D := by simp only [P,A,D,run,h,b,List.append_assoc,List.cons_append,List.nil_append]
  have ar : RawParametricOverlap.ready q P := by
    rw [PB]
    exact RawParametricOverlap.ready_append (RawParametricOverlap.ready_append a _) _
  have stZ : Stable Z := RawParametricOverlap.mark_keep ar s
  have aL : A.length+1=b := by simp [A,h,b]
  have dL : D.length=j-b := by
    have sz := congrArg List.length PB
    simp only [List.length_append] at sz
    have bl : A.length+1=b := aL
    dsimp [j]
    omega
  have fit : b+(w-3)<j := by
    have l := run_len B U W
    have := a.1
    have := tail.2
    have := B.fit
    dsimp [b,h,j,P]
    omega
  have bj : b<j := by omega
  have href : Z.getD (h-1) ([],0)=RawParametricOverlap.mark q h := by
    dsimp only [Z]
    rw [PB,List.append_assoc A D]
    change ((U++[RawParametricOverlap.mark q h])++(D++[RawParametricOverlap.mark q j])).getD (h-1) ([],0)=_
    rw [List.append_assoc U [RawParametricOverlap.mark q h],show h-1=U.length by simp [h],
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have jref : Z.getD (j-1) ([],0)=RawParametricOverlap.mark q j := by
    dsimp only [Z]
    rw [show j-1=P.length by simp [j],List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  obtain ⟨c₁,m₁⟩ := RawMixedWidthOverlap.wide_first vv stZ tail qh (rfl : h+1=b) fit Zj href jref
  have src : Valid (A++D) := PB ▸ v
  have bd := valid_suffix_bounds src rfl aL
  have transD : tr f D=B.rows (j+1)++RawMixedWidthOverlap.pairs q j (j+1) (j+1+B.size) W := by
    have h0 : h+(j-h)=j := by omega
    have h1 : b+(j-h)=j+1 := by omega
    have h2 : b+B.size+(j-h)=j+1+B.size := by omega
    change tr (sh h (j-h)) (B.rows b++RawMixedWidthOverlap.pairs q h b (b+B.size) W)=_
    rw [tr_add,B.move_rows hh (by omega),RawMixedWidthOverlap.pairs_high ok qh le_rfl (by omega) (by omega),
      h0,h1,h2]
  have cp : copied (Z++[r])=some (run B P W) := by
    have opt : optMap (remap r) D=some (tr f D) := by
      apply optMap_eq_map
      intro t m
      unfold remap
      change Option.map (fun w=>(w,t.2)) (ap t.1 (RawDoubleOverlapPairs.narrowed h b j).1 2)=_
      rw [ap_of_entries (g:=f) (t:=(RawDoubleOverlapPairs.narrowed h b j).1) (l:=2) (by change ¬(5 < 4 ∨ b=0);omega)
        (fun x hx=>RawParametricOverlap.narrow_entry hh rfl bj (by have := bd t m x hx;omega))]
      rfl
    have e : Z=A++D++[RawParametricOverlap.mark q j] := by dsimp only [Z];rw [PB]
    have nz : A.length+D.length+[RawParametricOverlap.mark q j].length≠1 := by simp only [List.length_singleton];omega
    have c := copied_block (t:=r.1) (l:=2) (show 4≤r.1.length by change 4≤5;decide) aL
      (by change D.length=j-b;exact dL) nz opt
    change copied ((A++D++[RawParametricOverlap.mark q j])++[r])=some ((A++D++[RawParametricOverlap.mark q j])++tr f D) at c
    rw [←e,transD] at c
    simpa only [Z,run,j,List.append_assoc,List.cons_append,List.nil_append] using c
  have c₂ : Raw.case (Z++[r])=.M := by
    rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton];omega),
      cp,if_neg (by simp)]
    change kind (Z++[([h,b,j,j+1,j+2],2)])=.M
    rw [kind_concat (by omega)]
    simp [show h≠0 by omega]
  have m₂ := M_of_triv cp (by simpa only [List.append_nil] using out [])
  rw [eq,mChain,if_pos c₁,m₁,Option.bind_some,mChain,if_pos c₂,m₂,Option.bind_some,mChain]


theorem run_exact (a : RawParametricOverlap.ready q U) (v : Valid U) (s : Stable U) {β : O} (rr : HasRankRaw U β)
    (W : List ℕ) (ok : RawMixedWidthOverlap.WordOK q W) :
    Valid (run B U W) ∧ Stable (run B U W) ∧ HasRankRaw (run B U W) (β+γ*((2^W.length:ℕ):O)) := by
  induction W using List.reverseRecOn generalizing U β with
  | nil =>
    simpa using (zero_state (B:=B) a v s rr)
  | append_singleton W w ih =>
    have pre : RawMixedWidthOverlap.WordOK q W := fun x hx=>ok x (List.mem_append_left _ hx)
    have tail : RawMixedWidthOverlap.widthOK q w := ok w (by simp)
    obtain ⟨vp,sp,rp⟩ := ih a v s rr pre
    have ap : RawParametricOverlap.ready q (run B U W) := by
      rw [run]
      exact RawParametricOverlap.ready_append (RawParametricOverlap.ready_append (RawParametricOverlap.ready_append a _) _) _
    obtain ⟨_,so,ro⟩ := ih ap vp sp rp pre
    obtain ⟨vn,sn⟩ := extend_state a tail vp sp
    refine ⟨vn,sn,(rank_mChain (run_returns a pre tail vp sp vn so)).mpr ?_⟩
    rw [List.length_append,List.length_singleton]
    have dbl : ((2^(W.length+1):ℕ):O)=((2^W.length:ℕ):O)+((2^W.length:ℕ):O) := by
      rw [←Nat.cast_add,pow_succ];congr 1;omega
    rw [dbl,mul_add,←add_assoc]
    exact ro

#print axioms run_returns
#print axioms run_exact
def boundary (B : OrdinalBuffer q γ) (U : Pat) (W : List ℕ) : Pat :=
  run B U W++[nodeRow (U.length+1+1+B.size) ((run B U W).length+1)]

private theorem copies_pairs (a : RawParametricOverlap.ready q U) {W : List ℕ} (ok : RawMixedWidthOverlap.WordOK q W) (n : ℕ) :
    let h := U.length+1
    let b := h+1
    let k := b+B.size
    copies k (RawMixedWidthOverlap.pairs q h b k W) n=RawMixedWidthOverlap.pairs q h b k (RawMixedWidthOverlap.repeatWord W n) := by
  intro h b k
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RawMixedWidthOverlap.repeatWord,RawMixedWidthOverlap.pairs_append,RawTransientClosure.copies,ih,RawMixedWidthOverlap.pairs_len,RawMixedWidthOverlap.repeat_length]
    congr 1
    have qlt : q<k := by have := a.2.1;dsimp [k,h,b];omega
    have hlt : h<k := by have := a.1;have := a.2.1;dsimp [k,h,b];omega
    have blt : b+(q-3)<k := by have := a.1;have := B.fit;dsimp [b,k];omega
    calc
      _ = RawMixedWidthOverlap.pairs q h b (k+(2*W.length)*n) W := RawMixedWidthOverlap.pairs_low ok qlt hlt blt le_rfl
      _ = _ := by rw [Nat.mul_assoc]

private theorem boundary_shape (a : RawParametricOverlap.ready q U) (v : Valid U) (s : Stable U) {β : O} {W : List ℕ}
    (r : HasRankRaw U β) (ok : RawMixedWidthOverlap.WordOK q W) (nonempty : W≠[]) :
    Valid (boundary B U W) ∧ Stable (boundary B U W) ∧ Raw.case (boundary B U W)=.limit := by
  let Y := run B U W
  let k := U.length+1+1+B.size
  have ad : 3≤k := by have := a.1;have := a.2.1;dsimp [k];omega
  have yf : k≤Y.length := by
    have := List.length_pos_of_ne_nil nonempty
    dsimp [Y,k]
    rw [run_len B U W];omega
  obtain ⟨yv,ys,yr⟩ := run_exact a v s r W ok
  have row : RowAt (Y.length+1) (nodeRow k (Y.length+1)) := by
    rw [nodeRow,if_neg (by omega)]
    refine ⟨?_,by change 3≤6;decide,rfl,rfl,by change StepAllowed 6 3;simp [StepAllowed]⟩
    simp [Increasing,List.pairwise_cons]
    omega
  refine ⟨valid_snoc yv row,stable_append_unsuitable ys ?_,?_⟩
  · simp [nodeRow,show k≠0 by omega,suitable]
  · obtain ⟨F,e⟩ := yv.starts
    change base++F=Y at e
    change Raw.case (Y++[nodeRow k (Y.length+1)])=.limit
    rw [←e,case_node,if_neg (by omega)]

theorem boundary_expand (a : RawParametricOverlap.ready q U) (v : Valid U) (s : Stable U) {β : O} {W : List ℕ}
    (r : HasRankRaw U β) (ok : RawMixedWidthOverlap.WordOK q W) (nonempty : W≠[]) (m : ℕ) :
    rawStep (boundary B U W) m=some (run B U (RawMixedWidthOverlap.repeatWord W (2^(m+1)))) := by
  let Y := run B U W
  let h := U.length+1
  let b := h+1
  let k := b+B.size
  have eq : boundary B U W=Y++[nodeRow k (Y.length+1)] := by
    have f : U.length+1+1+B.size=k := by rfl
    simp only [boundary,Y,f]
  obtain ⟨bv,_,bc⟩ := boundary_shape a v s r ok nonempty
  have ad : 3≤k := by have := a.1;have := a.2.1;dsimp [k,h,b];omega
  have yf : k≤Y.length := by
    have := List.length_pos_of_ne_nil nonempty
    dsimp [Y,k,h,b]
    rw [run_len B U W];omega
  have e := node_step (eq ▸ bv) ad yf m
  have pre : Y=run B U []++RawMixedWidthOverlap.pairs q h b k W := by
    simp only [Y,run,RawMixedWidthOverlap.pairs,List.nil_append,List.append_nil,h,b,k]
  have atPre : (run B U []).length=k-1 := by
    rw [run_len B U []]
    dsimp [k,h,b]
    omega
  have prefixEq : Y.take (k-1)=run B U [] := by
    rw [pre]
    exact List.take_left' atPre
  have tailEq : Y.drop (k-1)=RawMixedWidthOverlap.pairs q h b k W := by
    rw [pre]
    exact List.drop_left' atPre
  rw [←eq,prefixEq,tailEq,copies_pairs (B:=B) a ok] at e
  simpa only [run,RawMixedWidthOverlap.pairs,List.append_nil,h,b,k] using e

theorem boundary_rank (a : RawParametricOverlap.ready q U) (v : Valid U) (s : Stable U) {β : O} {W : List ℕ}
    (r : HasRankRaw U β) (ok : RawMixedWidthOverlap.WordOK q W) (nonempty : W≠[]) :
    Valid (boundary B U W) ∧ Stable (boundary B U W) ∧ HasRankRaw (boundary B U W) (β+γ*ω) := by
  obtain ⟨valid,stable,kind⟩ := boundary_shape a v s r ok nonempty
  refine ⟨valid,stable,?_⟩
  let f (m : ℕ) : O := β+γ*((2^(W.length*(2^(m+1))):ℕ):O)
  have proof (m : ℕ) : HasRankRaw (run B U (RawMixedWidthOverlap.repeatWord W (2^(m+1)))) (f m) := by
    simpa only [RawMixedWidthOverlap.repeat_length,f] using
      (run_exact a v s r _ (RawMixedWidthOverlap.repeat_OK ok (2^(m+1)))).2.2
  have cofinal : (⨆ m,f m)=β+γ*ω := by
    have core : (⨆ m : ℕ,γ*((2^(W.length*(2^(m+1))):ℕ):O))=γ*ω := by
      rw [←iSup_mul_natCast]
      apply le_antisymm
      · exact Ordinal.iSup_le fun m=>Ordinal.le_iSup (fun k : ℕ=>γ*(k:O)) (2^(W.length*(2^(m+1))))
      · apply Ordinal.iSup_le
        intro k
        have wpos : 1≤W.length := List.length_pos_of_ne_nil nonempty
        have d : 2^(k+1) ≤ W.length*(2^(k+1)) := by
          simpa using (Nat.mul_le_mul_right (2^(k+1)) wpos)
        have bound : k ≤ 2^(W.length*(2^(k+1))) :=
          (Nat.lt_two_pow_self (n:=k)).le.trans <|
            (Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=k+1);omega))
        exact (mul_le_mul_right (by exact_mod_cast bound) γ).trans
          (Ordinal.le_iSup (fun m : ℕ=>γ*((2^(W.length*(2^(m+1))):ℕ):O)) k)
    have bounded : BddAbove (Set.range fun m : ℕ=>γ*((2^(W.length*(2^(m+1))):ℕ):O)) := by
      refine ⟨γ*ω,?_⟩
      rintro _ ⟨m,rfl⟩
      rw [←iSup_mul_natCast]
      exact Ordinal.le_iSup _ (2^(W.length*(2^(m+1))))
    rw [←core,(Ordinal.isNormal_add_right β).map_iSup bounded]
  rw [←cofinal]
  exact .lim f (fun m=>run B U (RawMixedWidthOverlap.repeatWord W (2^(m+1)))) kind
    (fun m=>by simpa only [rawStep,kind] using boundary_expand (B:=B) a v s r ok nonempty m) proof


theorem width_occurs (B : OrdinalBuffer q γ) (U : Pat) {W : List ℕ}
    (ok : RawMixedWidthOverlap.WordOK q W) (m : w∈W) :
    ∃ r∈boundary B U W,r.1.length=2*w+2 ∧ r.2=w := by
  obtain ⟨j,mem⟩ := RawMixedWidthOverlap.pair_present (q:=q) (k:=U.length+2+B.size)
    (h:=U.length+1) (b:=U.length+2) m
  exact ⟨_,List.mem_append_left _ (List.mem_append_right _ mem),RawMixedWidthOverlap.ribbon_len (ok _ m),rfl⟩

open RawFrozenSuffixCopy RawIsolatedProduct

private theorem fillers_shift {a d i n : ℕ} (lo : 0<a) (hi : a ≤ i) :
    tr (sh a d) (RawParametricOverlap.fillers i n)=RawParametricOverlap.fillers (i+d) n := by
  unfold RawParametricOverlap.fillers
  rw [←RawParametricOverlap.shift_range_high hi (n:=n) (d:=d)]
  simp only [tr,List.map_map]
  apply List.map_congr_left
  intro x m
  obtain ⟨k,_,rfl⟩ := List.mem_range'.mp m
  have h0 : ¬i+k<a := by omega
  have h1 : ¬i+k+1<a := by omega
  simp [RawParametricOverlap.inert,mapRow,sh,lo,h0,h1]
  omega

def ofIsolated (q : ℕ) {D : Pat} {γ : O}
    (v : Valid (base++D)) (s : Stable (base++D)) (i : Isolated D)
    (r : HasRankRaw (base++D) γ) : OrdinalBuffer q γ where
  rows b := Lift (b-3) D++RawParametricOverlap.fillers (b+D.length) (q-1)
  size := D.length+(q-1)
  fit := by omega
  length_rows b := by simp [Lift,RawParametricOverlap.fillers]
  move_rows := by
    intro a b d ha hab
    have fs : sh a d ∘ sh 3 (b-3)=sh 3 (b+d-3) := by
      funext x
      unfold Function.comp sh
      split_ifs <;> omega
    have ls : tr (sh a d) (Lift (b-3) D)=Lift (b+d-3) D := by
      change tr (sh a d) (tr (sh 3 (b-3)) D)=_
      rw [tr_comp,fs]
      rfl
    rw [tr_add,ls,fillers_shift (by omega : 0<a) (by omega : a≤b+D.length),
      show b+D.length+d=b+d+D.length by omega]
  attach := by
    intro U β u su ru
    let P := inflate U D
    have len := u.base_len
    have ke : base<+:U := u.starts
    have ps : Stable P := stable_after_copy v s ke su
    have pv : Valid P := inflate_valid u v
    have pr : HasRankRaw P (β+γ) := add_isolated u su v i ru r
    have e : U++(Lift ((U.length+1)-3) D++RawParametricOverlap.fillers (U.length+1+D.length) (q-1))=
        P++RawParametricOverlap.fillers (P.length+1) (q-1) := by
      simp only [P,inflate,List.append_assoc,List.length_append,Lift,List.length_map]
      have f : U.length+1-3=U.length-2 := by omega
      rw [f,show U.length+1+D.length=U.length+D.length+1 by omega]
    change Valid (U++(Lift ((U.length+1)-3) D++RawParametricOverlap.fillers (U.length+1+D.length) (q-1))) ∧
      Stable (U++(Lift ((U.length+1)-3) D++RawParametricOverlap.fillers (U.length+1+D.length) (q-1))) ∧
      HasRankRaw (U++(Lift ((U.length+1)-3) D++RawParametricOverlap.fillers (U.length+1+D.length) (q-1))) (β+γ)
    rw [e]
    exact RawParametricOverlap.fill_exact pv ps pr (q-1)

theorem literal_payload_product {D : Pat} (v : Valid (base++D)) (s : Stable (base++D))
    (i : Isolated D) (r : HasRankRaw (base++D) γ) (lo : 3≤q) {W : List ℕ}
    (ok : RawMixedWidthOverlap.WordOK q W) (nonempty : W≠[]) :
    let P := boundary (ofIsolated q v s i r) (RawParametricOverlap.prepared q) W
    Valid P ∧ Stable P ∧ HasRankRaw P (γ*ω) := by
  intro P
  obtain ⟨a,u,su,ru⟩ := RawParametricOverlap.prepared_exact (q:=q) lo
  simpa only [zero_add,P] using
    (boundary_rank (B:=ofIsolated q v s i r) a u su ru ok nonempty)

theorem bo_gain_payload_product (lo : 3≤q) {W : List ℕ}
    (ok : RawMixedWidthOverlap.WordOK q W) (nonempty : W≠[]) :
    ∃ P,Valid P ∧ Stable P ∧ HasRankRaw P (BOGainSeriesValue.ν*ω) ∧
      ∀ w∈W,∃ row∈P,row.1.length=2*w+2 ∧ row.2=w := by
  let D := BOLiteralRankAlternatives.gainBody
  have v : Valid (base++D) := valid_iff_syntax.mpr (by decide)
  have s : Stable (base++D) := by
    change Stable (base++BOLiteralRankAlternatives.gainBody)
    rw [BOLiteralRankAlternatives.body_eq,BOGainLimit.gainLimit]
    exact stable_append_unsuitable (BOGainLimit.compact_stable 1) (by decide)
  have r : HasRankRaw (base++D) BOGainSeriesValue.ν :=
    BOLiteralRankAlternatives.body_eq.symm ▸ BOGainSeriesValue.compact_rank
  obtain ⟨valid,stable,rank⟩ := literal_payload_product v s
    BOLiteralRankAlternatives.body_isolated r lo ok nonempty
  exact ⟨_,valid,stable,rank,fun _ m=>width_occurs _ _ ok m⟩

#print axioms literal_payload_product
#print axioms bo_gain_payload_product

end LogicUnity.CrossRepo.RawPayloadOverlap
