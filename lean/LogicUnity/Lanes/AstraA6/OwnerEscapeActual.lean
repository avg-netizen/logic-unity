import LogicUnity.Lanes.AstraA6.OwnerEscapeNormalization

/-! Attach the retained-width template to the original BO boundary,
not to a surrogate pattern. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA6.BlockAmplification

def windowTemplate (i w : ℕ) : EscapeTemplate := none :: List.replicate w (some i)

theorem templateFits_append (i : ℕ) (t u : EscapeTemplate) :
    TemplateFits i (t++u) ↔ TemplateFits i t ∧ TemplateFits (i+t.length) u := by
  induction t generalizing i with
  | nil=>simp [TemplateFits]
  | cons x xs ih=>
    have H : i+1+xs.length=i+(xs.length+1) := by omega
    cases x <;> simp only [List.cons_append,TemplateFits,ih,H,List.length_cons,and_assoc]

private theorem replicate_template_fits (i k w : ℕ) (ip : 0 < i) (ik : i < k) :
    TemplateFits k (List.replicate w (some i)) := by
  induction w generalizing k with
  | zero=>trivial
  | succ w ih=>
    rw [List.replicate_succ,TemplateFits]
    exact ⟨ip,ik,ih (k+1) (by omega)⟩

theorem windowTemplate_fits {i : ℕ} (ip : 0 < i) (w : ℕ) :
    TemplateFits i (windowTemplate i w) := replicate_template_fits i (i+1) w ip (by omega)

theorem windowTemplate_rows (a i w : ℕ) :
    templateRows a (a+1) (a+2) i (windowTemplate i w)=ownerWindow a (a+2+i) w := by
  have P (w : ℕ) :
      templateRows a (a+1) (a+2) (i+1) (List.replicate w (some i)) =
        (List.range w).map (fun j=>windowSix a (a+2+i) (a+2+i+1+j)) := by
    induction w with
    | zero=>rfl
    | succ w ih=>
      rw [List.replicate_succ',
        templateRows_append,ih,List.range_succ,List.map_append,List.length_replicate]
      simp only [templateRows,templateRow,windowSix,List.map_cons,List.map_nil]
      rw [show a+2+(i+1+w)=a+2+i+1+w by omega]
  simp only [windowTemplate,templateRows,templateRow,escapeRollFive,ownerWindow,windowFive,P]

theorem OwnerSuffix.template {a : ℕ} {U : Pat} (S : OwnerSuffix a U) :
    ∃ pre t, pre.length=a+1 ∧ TemplateFits 1 t ∧ U=pre++templateBlock a (a+1) (a+2) t := by
  induction S with
  | @anchor pre len=>
    exact ⟨pre,[],len,trivial,rfl⟩
  | @window P _ w ih=>
    obtain ⟨pre,t,plen,fit,eq⟩ := ih
    let i := 1+t.length
    have pEq : P.length+1=a+2+i := by rw [eq]; simp [i]; omega
    refine ⟨pre,t++windowTemplate i w,plen,?_,?_⟩
    · exact (templateFits_append 1 t _).mpr ⟨fit,windowTemplate_fits (i:=i) (by dsimp [i]; omega) w⟩
    · rw [pEq,←windowTemplate_rows,eq]
      simp only [templateBlock,templateRows_append,List.cons_append,List.append_assoc,i]

private theorem templateBlock_shift {a w : ℕ} (aw : a+2≤w) (t : EscapeTemplate) (s : ℕ) :
    (templateBlock a (a+1) w t).map (mapRow (sh (a+2) s))=
       templateBlock a (a+1) (w+s) t := by
  have A : sh (a+2) s a=a := by simp [sh,show a<a+2 by omega]
  have B : sh (a+2) s (a+1)=a+1 := by simp [sh,show a+1<a+2 by omega]
  have C (i : ℕ) : sh (a+2) s (w+i)=w+s+i := by
    simp [sh,show ¬w+i<a+2 by omega]
    omega
  have C0 : sh (a+2) s w=w+s := by simpa only [Nat.add_zero] using C 0
  have row (i : ℕ) (x : Option ℕ) :
    mapRow (sh (a+2) s) (templateRow a (a+1) w i x)=templateRow a (a+1) (w+s) i x := by
    cases x <;> simp only [templateRow,escapeRollFive,mapRow,List.map_cons,List.map_nil,
      A,B,C0,Nat.add_assoc,C]
  have rows (i : ℕ) : (templateRows a (a+1) w i t).map (mapRow (sh (a+2) s))=
      templateRows a (a+1) (w+s) i t := by
    induction t generalizing i with
    | nil=>rfl
    | cons x xs ih=>simp only [templateRows,List.map_cons,row,ih]
  simp only [templateBlock,List.map_cons,mapRow,A,B,C0,C,List.map_nil,rows]

theorem escapedBlocks_template (a : ℕ) (t : EscapeTemplate) (k : ℕ) :
    escapedBlocks (a+2) (templateBlock a (a+1) (a+2) t) k=
      templateBlocks a (a+1) (a+2) t k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [escapedBlocks,templateBlocks,ih,templateBlock_shift le_rfl,templateBlock_length]

private theorem ownerWindowBoundary_parts {a n : ℕ} (w : ℕ) :
    ∀ {U : Pat} {p : ℕ}, OwnerWindowPrefix U a p (n+1) → ∀ c : WindowChoices w,
      ∃ V : Pat, OwnerSuffix a V ∧ Stable (V.take a) ∧ TerminalOwnerChain V a (n+1) ∧
        (∃ xs, V=([0,1,2],1)::xs) ∧
        EndBound (V++[windowFive a (V.length+1)]) ∧
        ownerWindowBoundary a w U p c=
          (V++[windowFive a (V.length+1)])++[nodeRow (a+2) (V.length+2)] := by
  induction w with
  | zero=>
    intro U p ctx m
    let t := 2^(m+1)-1
    let k := t-1
    let V := U++ownerWindows a p 0 k
    have tp : 0<t := by
      have pos : 0<2^m := by positivity
      dsimp [t]
      rw [pow_succ]
      omega
    have tk : t=k+1 := by dsimp [k]; omega
    have vlen : V.length+1=p+k := by
      have lu := ctx.length_eq
      simp [V]; omega
    have Ho : OwnerSuffix a V := ctx.ownerSuffix.windows ctx.length_eq 0 k
    have al := ctx.anchor_in
    have p0 : a+2 < p := by have := ctx.length_eq; omega
    have st : Stable (V.take a) := by
      dsimp [V]
      rw [List.take_append_of_le_length (by omega)]
      exact ctx.ownerHeadStable
    have hb := ownerWindows_endBound ctx.endBound ctx.length_eq p0 0 (k+1)
    have W : U++ownerWindows a p 0 (k+1)=V++[windowFive a (V.length+1)] := by
      rw [ownerWindows,vlen]
      simp [V,ownerWindow,List.append_assoc]
    rw [W] at hb
    have starts : ∃ xs, V=([0,1,2],1)::xs := by
      obtain ⟨xs,e⟩ := ctx.starts
      exact ⟨xs++ownerWindows a p 0 k,by simp [V,e]⟩
    refine ⟨V,Ho,st,ctx.chain.append _,starts,hb,?_⟩
    change U++ownerWindows a p 0 t++[nodeRow (a+2) (p+t)]=_
    rw [tk,W,show p+(k+1)=V.length+2 by omega]
  | succ w ih=>
    intro U p ctx c
    exact ih (owner_window_positive_step ctx w c.1).1 c.2

private theorem ownerWindowBoundary_actual_data {a n : ℕ} (w : ℕ) {U : Pat} {p : ℕ}
    (ctx : OwnerWindowPrefix U a p (n+1)) (c : WindowChoices w) :
    ∃ (pre : Pat) (d : ℕ) (t : EscapeTemplate),
      pre.length=a ∧ d+2<a ∧ Stable pre ∧ TerminalOwnerChain pre d n ∧
      TemplateFits 1 (t++[none]) ∧ (∃ xs, pre=([0,1,2],1)::xs) ∧
      ∀ m, E (ownerWindowBoundary a w U p c) m=
        some (pre++[escapeLink d a (a+1)]++
          templateBlocks a (a+1) (a+2) (t++[none]) (2^m)) := by
  obtain ⟨V,VS,Vstable,Vchain,Vstart,hb,b⟩ := ownerWindowBoundary_parts w ctx c
  obtain ⟨pre0,t,len0,fit,Veq⟩ := VS.template
  cases Vchain with
  | @link _ d _ da row dchain =>
    obtain ⟨pre,mid,plen,eq⟩ := row
    let L : Pat := pre++[escapeLink d a (a+1)]
    have lenL : L.length=a+1 := by simp [L,plen]
    have eqL : V=L++mid := eq
    have Ltake : L=V.take (a+1) := by
      rw [eqL,←lenL,List.take_left]
    have pretake : pre=V.take a := by
      rw [eq,List.append_assoc,←plen,List.take_left]
    have equal : pre0=L := by
      rw [Ltake,Veq,←len0,List.take_left]
    have ht : TemplateFits 1 (t++[none]) := (templateFits_append 1 t [none]).mpr ⟨fit,trivial⟩
    have dpre : TerminalOwnerChain pre d n :=
      TerminalOwnerChain.cut (by rw [←List.append_assoc,←eq]; exact dchain) (by omega)
    have starts : ∃ xs, pre=([0,1,2],1)::xs := by
      obtain ⟨xs,e⟩ := Vstart
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      refine ⟨xs.take l,?_⟩
      rw [pretake,e,hl,List.take_succ_cons]
    refine ⟨pre,d,t,plen,da,pretake.symm ▸ Vstable,dpre,ht,starts,?_⟩
    intro m
    let P := V++[windowFive a (V.length+1)]
    have Ple : a+2≤P.length := by simp [P,Veq,len0]; omega
    have Pdecomp : P=L++templateBlock a (a+1) (a+2) (t++[none]) := by
      have j : V.length+1=a+2+(1+t.length) := by simp [Veq,len0]; omega
      change V++[windowFive a (V.length+1)]=_
      rw [j,Veq,equal,templateBlock_snoc,List.append_assoc] <;> rfl
    have exp := E_escaped_owner (j:=V.length+2) Ple hb (by omega : 0<a) m
    rw [b]
    refine exp.trans (congrArg some ?_)
    unfold escapedOwnerChild
    rw [Pdecomp,←lenL,List.take_left,List.drop_left,lenL,escapedBlocks_template]


/-- The triangular raw M computation holds for the actual BO owner
boundaries, uniformly in the preceding width choices and E index.
Here B is the length of one full escaped suffix block. -/
theorem ownerWindowBoundary_moves_after_E {a n : ℕ} (w : ℕ) {U : Pat} {p : ℕ}
    (ctx : OwnerWindowPrefix U a p (n+1)) (c : WindowChoices w) :
    ∃ B : ℕ, 2≤B ∧ ∃ q : ℕ→Pat, ∀ m,
      (E (ownerWindowBoundary a w U p c) m).bind (moves (2^m+n))=some (q m) ∧
      Raw.case (q m)=.limit ∧ (q m).length=a+1+B*escapeTriangle (2^m) := by
  obtain ⟨pre,d,t,plen,da,st,ch,fit,starts,Eeq⟩ := ownerWindowBoundary_actual_data w ctx c
  refine ⟨t.length+2,by omega,fun m=>escapeNormalized pre d a (a+1) t (2^m-1),fun m=>?_⟩
  let k := 2^m-1
  have pos : 0<2^m := by positivity
  have K : k+1=2^m := by dsimp [k]; omega
  have N : k+n+1=2^m+n := by omega
  refine ⟨?_,escapeNormalized_case t k starts (by omega),?_⟩
  · have M := moves_escape_normalized t fit k (pre:=pre) (h:=a) (v:=a+1)
      da (by omega) (by omega) st ch
    rw [Eeq,Option.bind_some,←N,←K]
    exact M
  · change (escapeNormalized pre d a (a+1) t k).length=_
    rw [escapeNormalized_length t k (by omega : pre.length+1=a+1),K]

theorem firstLimitOwnerBoundary_moves_after_E (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) :
    ∃ B : ℕ, 2≤B ∧ ∃ q : ℕ→Pat, ∀ j,
      (E (firstLimitOwnerBoundary n m c) j).bind (moves (2^j+n))=some (q j) ∧
      Raw.case (q j)=.limit ∧ (q j).length=(n+1)*(n+1+4)+1+B*escapeTriangle (2^j) := by
  unfold firstLimitOwnerBoundary
  exact ownerWindowBoundary_moves_after_E _ (Classical.choose_spec (first_limit_child_opens_window n m)).1 c

noncomputable def firstLimitNormalizedEscapeChild (n m : ℕ)
    (c : WindowChoices (windowWidthIndex m)) (j : ℕ) : Pat :=
  Classical.choose (Classical.choose_spec (firstLimitOwnerBoundary_moves_after_E n m c)).2 j

theorem firstLimitNormalizedEscapeChild_moves (n m : ℕ)
    (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    moves (2^j+n) (firstLimitEscapedChild n m c j)=some (firstLimitNormalizedEscapeChild n m c j) := by
  have H := Classical.choose_spec (firstLimitOwnerBoundary_expansion n m c)
  have Eeq : E (firstLimitOwnerBoundary n m c) j=some (firstLimitEscapedChild n m c j) :=
    H.2.2.2.2 j
  have mov := (Classical.choose_spec (Classical.choose_spec
    (firstLimitOwnerBoundary_moves_after_E n m c)).2 j).1
  rw [Eeq,Option.bind_some] at mov
  exact mov

theorem firstLimitNormalizedEscapeChild_case (n m : ℕ)
    (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    Raw.case (firstLimitNormalizedEscapeChild n m c j)=.limit :=
  (Classical.choose_spec (Classical.choose_spec (firstLimitOwnerBoundary_moves_after_E n m c)).2 j).2.1

/-- Exact remaining rank problem: all the next normalized limits. -/
theorem bo_rank_iff_normalized_escape_children :
    (∃ α, HasRankRaw Named.bo α) ↔
      ∀ n m (c : WindowChoices (windowWidthIndex m)) (j : ℕ),
        ∃ α, HasRankRaw (firstLimitNormalizedEscapeChild n m c (j+1)) α := by
  rw [bo_rank_iff_expanded_owner_children]
  constructor
  · intro H n m c j
    obtain ⟨α,r⟩ := H n m c j
    exact ⟨α,(moves_rank_iff (firstLimitNormalizedEscapeChild_moves n m c (j+1))).mp r⟩
  · intro H n m c j
    obtain ⟨α,r⟩ := H n m c j
    exact ⟨α,(moves_rank_iff (firstLimitNormalizedEscapeChild_moves n m c (j+1))).mpr r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.OwnerSuffix.template
#print axioms LogicUnity.Lanes.AstraA6.escapedBlocks_template

#print axioms LogicUnity.Lanes.AstraA6.firstLimitOwnerBoundary_moves_after_E

#print axioms LogicUnity.Lanes.AstraA6.bo_rank_iff_normalized_escape_children
