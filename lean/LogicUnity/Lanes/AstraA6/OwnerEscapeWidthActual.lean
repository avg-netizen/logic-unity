import LogicUnity.Lanes.AstraA6.OwnerEscapeBoundedWidth

/-! For the original BO children, the word is the literal history
of narrowing windows. Their rank question reduces to the owner
returns of the reachable empty words, with no surrogate sites. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

private theorem templateRow_inj (h v w i : ℕ) :
    Function.Injective (templateRow h v w i) := by
  intro p q eq
  cases p with
  | none =>
    cases q with
    | none=>rfl
    | some q=>simp [templateRow,escapeRollFive] at eq
  | some p =>
    cases q with
    | none=>simp [templateRow,escapeRollFive] at eq
    | some q=>
      have H := congrArg (fun z : Row × ℕ=>z.1.getD 3 0) eq
      have eq : w+p=w+q := H
      congr 1 <;> omega

private theorem templateRows_inj (h v w : ℕ) (u : EscapeTemplate) :
    ∀ (i : ℕ) (t : EscapeTemplate), templateRows h v w i u=templateRows h v w i t → u=t := by
  induction u with
  | nil=>
    intro i t e
    have len := congrArg List.length e
    simp only [templateRows_length,List.length_nil] at len
    exact List.length_eq_zero_iff.mp len.symm |>.symm
  | cons x u ih=>
    intro i t e
    cases t with
    | nil=>simp [templateRows] at e
    | cons y t=>
      simp only [templateRows,List.cons.injEq] at e
      exact congrArg₂ List.cons (templateRow_inj h v w i e.1) (ih (i+1) t e.2)

theorem templateBlock_inj (h v w : ℕ) : Function.Injective (templateBlock h v w) := by
  intro u t e
  simp only [templateBlock,List.cons.injEq,true_and] at e
  exact templateRows_inj h v w u 1 t e

private theorem ownerWindowBoundary_actual_width_word {a n : ℕ} (w : ℕ) {U : Pat} {p : ℕ}
    (ctx : OwnerWindowPrefix U a p (n+1)) (c : WindowChoices w) :
    ∃ (pre : Pat) (d : ℕ) (ws : List ℕ),
      pre.length=a ∧ d+2<a ∧ Stable pre ∧ TerminalOwnerChain pre d n ∧
      (∃ xs, pre=([0,1,2],1)::xs) ∧
      EndBound (pre++[escapeLink d a (a+1)]++templateBlock a (a+1) (a+2) (widthWord 1 ws++[none])) ∧
      ∀ m, E (ownerWindowBoundary a w U p c) m=
        some (pre++[escapeLink d a (a+1)]++
          templateBlocks a (a+1) (a+2) (widthWord 1 ws++[none]) (2^m)) := by
  obtain ⟨pre,d,t,plen,dh,st,ch,fit,starts,expand⟩ := ownerWindowBoundary_actual_data w ctx c
  obtain ⟨V,VS,_,_,_,hb,b⟩ := ownerWindowBoundary_parts w ctx c
  obtain ⟨pre0,ws,len0,Veq⟩ := VS.width_word
  have exp0 := expand 0
  rw [b,E_concat] at exp0
  dsimp only [Eiter] at exp0
  have exact0 : V++[windowFive a (V.length+1)]=
      (pre++[escapeLink d a (a+1)])++templateBlock a (a+1) (a+2) (t++[none]) := by
    simpa only [Nat.pow_zero,templateBlocks,List.append_nil,List.nil_append,Nat.mul_zero,Nat.add_zero,
      Option.some.injEq] using exp0
  have j : V.length+1=a+2+(1+(widthWord 1 ws).length) := by simp [Veq,len0]; omega
  have P : V++[windowFive a (V.length+1)]=pre0++templateBlock a (a+1) (a+2) (widthWord 1 ws++[none]) := by
    rw [j,Veq,templateBlock_snoc,List.append_assoc]
    rfl
  have eq := P.symm.trans exact0
  have h := congrArg (List.drop (a+1)) eq
  have len : (pre++[escapeLink d a (a+1)]).length=a+1 := by simp [plen]
  have H₁ : (pre0++templateBlock a (a+1) (a+2) (widthWord 1 ws++[none])).drop (a+1)=
      templateBlock a (a+1) (a+2) (widthWord 1 ws++[none]) := by
    rw [←len0,List.drop_left]
  have H₂ : ((pre++[escapeLink d a (a+1)])++templateBlock a (a+1) (a+2) (t++[none])).drop (a+1)=
      templateBlock a (a+1) (a+2) (t++[none]) := by
    conv_lhs =>
      arg 1
      rw [←len]
    exact List.drop_left
  have e := H₁.symm.trans (h.trans H₂)
  have same : widthWord 1 ws=t := List.append_cancel_right ((templateBlock_inj a (a+1) (a+2)) e)
  have B : EndBound (pre++[escapeLink d a (a+1)]++
      templateBlock a (a+1) (a+2) (widthWord 1 ws++[none])) := by
    rw [same,←exact0]
    exact hb
  exact ⟨pre,d,ws,plen,dh,st,ch,starts,B,by rw [same]; exact expand⟩

theorem firstLimitNormalizedEscapeChild_width_site_with_provenance (n m : ℕ) (c : WindowChoices (windowWidthIndex m))
    (j : ℕ) : ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c j=X.1.pattern (widthWord 1 X.2) ∧
      (0<j → EndBound X.1.pre ∧
        ∃ u : EscapeSite d n, X.1=u.advance (widthWord 1 X.2) 1) := by
  let a := (n+1)*(n+1+4)
  let w := windowWidthIndex m
  let U := Classical.choose (first_limit_child_opens_window n m)
  have ctx : OwnerWindowPrefix U a (a+3) (n+1) :=
    (Classical.choose_spec (first_limit_child_opens_window n m)).1
  obtain ⟨pre,d,ws,plen,dh,st,ch,starts,hb,eq⟩ :=
    ownerWindowBoundary_actual_width_word w ctx c
  let s : EscapeSite d n := ⟨pre,a,a+1,dh,by omega,by omega,st,ch,starts⟩
  let t := widthWord 1 ws
  let k := 2^j-1
  have pos : 0<2^j := by positivity
  have K : k+1=2^j := by dsimp [k]; omega
  have N : k+n+1=2^j+n := by omega
  have old := Classical.choose_spec (firstLimitOwnerBoundary_expansion n m c)
  have left : E (firstLimitOwnerBoundary n m c) j=some (firstLimitEscapedChild n m c j) := old.2.2.2.2 j
  have right : E (firstLimitOwnerBoundary n m c) j=
      some (s.pre++[escapeLink d s.h s.v]++templateBlocks s.h s.v (s.v+1) (t++[none]) (2^j)) := eq j
  have ec := Option.some.inj (left.symm.trans right)
  have move := firstLimitNormalizedEscapeChild_moves n m c j
  rw [ec,←N,←K] at move
  have fit : TemplateFits 1 (t++[none]) :=
    (templateFits_append 1 t [none]).mpr ⟨widthWord_fit (by decide) ws,trivial⟩
  have norm := moves_escape_normalized t fit k s.dh s.hv s.size s.stable s.chain
  refine ⟨d,(s.after t k,ws),(Option.some.inj (move.symm.trans norm)).trans (s.after_eq t k).symm,?_⟩
  intro jp
  have kp : 0<k := by
    have H : 2≤(2:ℕ)^j := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j)
    dsimp [k]
    omega
  obtain ⟨u,uk⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  refine ⟨?_,?_⟩
  · change EndBound (s.after t k).pre
    have ft := ((templateFits_append 1 t [none]).mp fit).1
    have sourceCeiling : ∀ z∈s.pre, ∀ x∈z.1, x≤s.v+(t.length+2)+1 := by
      intro z hz x hx
      have W := hb z (List.mem_append_left _ (List.mem_append_left _ hz)) x hx
      simp only [List.length_append,List.length_singleton,templateBlock_length,plen] at W
      dsimp [s,t]
      omega
    rw [uk,EscapeSite.after]
    apply (s.advance t (u+1)).after_endBound t u ft
    apply s.advance_endBound_of_ceiling t (u+1) ft
    intro z hz x hx
    apply (sourceCeiling z hz x hx).trans
    change s.v+(t.length+2)+1≤s.v+(t.length+2)*(u+1+1)
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  · change ∃ u : EscapeSite d n, s.after t k=u.advance t 1
    have final (q : ℕ) (z : EscapeSite d n) : ∃ u : EscapeSite d n, z.after t (q+1)=u.advance t 1 := by
      induction q generalizing z with
      | zero=>exact ⟨z,rfl⟩
      | succ q ih=>exact ih (z.advance t (q+2))
    rw [uk]
    exact final u s

theorem firstLimitNormalizedEscapeChild_width_site_with_bound (n m : ℕ) (c : WindowChoices (windowWidthIndex m))
    (j : ℕ) : ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c j=X.1.pattern (widthWord 1 X.2) ∧
      (0<j → EndBound X.1.pre) := by
  obtain ⟨d,X,e,P⟩ := firstLimitNormalizedEscapeChild_width_site_with_provenance n m c j
  exact ⟨d,X,e,fun h=>(P h).1⟩

theorem firstLimitNormalizedEscapeChild_width_site (n m : ℕ) (c : WindowChoices (windowWidthIndex m))
    (j : ℕ) : ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c j=X.1.pattern (widthWord 1 X.2) := by
  obtain ⟨d,X,H,_⟩ := firstLimitNormalizedEscapeChild_width_site_with_bound n m c j
  exact ⟨d,X,H⟩

/-- The original BO rank exists exactly when the older owner-pivot
returns of all reachable empty width sites have ranks. -/
theorem bo_rank_iff_reachable_owner_returns :
    (∃ α, HasRankRaw Named.bo α) ↔
      ∀ n m (c : WindowChoices (windowWidthIndex m)) j,
        ∃ (d : ℕ) (X : WidthState d n),
          firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
          ∀ Y, WidthPath X Y → Y.2=[] → ∀ k l : ℕ,
            ∃ α, HasRankRaw ((Y.1.afterAnchor (2^(k+1)-1)).linkReturn (l+1)) α := by
  rw [bo_rank_iff_normalized_escape_children]
  constructor
  · intro H n m c j
    obtain ⟨d,X,eq⟩ := firstLimitNormalizedEscapeChild_width_site n m c (j+1)
    have h : WidthRanked X := by
      obtain ⟨α,r⟩ := H n m c j
      exact ⟨α,eq ▸ r⟩
    refine ⟨d,X,eq,fun Y path empty=>?_⟩
    have y := (width_rank_iff_reachable_empty X).mp h Y path empty
    unfold WidthRanked at y
    rw [empty] at y
    exact Y.1.empty_rank_iff_link_returns.mp y
  · intro H n m c j
    obtain ⟨d,X,eq,out⟩ := H n m c j
    have h := (width_rank_iff_reachable_empty X).mpr (fun Y path e=>by
      have yr := Y.1.empty_rank_iff_link_returns.mpr (out Y path e)
      unfold WidthRanked
      rwa [e])
    obtain ⟨α,r⟩ := h
    exact ⟨α,eq.symm ▸ r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.bo_rank_iff_reachable_owner_returns
