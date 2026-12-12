import LogicUnity.CrossRepo.RawPointerAccessible
import LogicUnity.CrossRepo.RawCompleteReduction

/-! Limit rows never obstruct rank existence, on arbitrary complete
patterns. Two accessible tails over one context can be placed in
sequence; a transient row met on the way is discharged by a one-row
closure hypothesis. General I-1 is therefore equivalent to that
hypothesis: appending one transient row to a ranked complete pattern
gives a ranked pattern. -/
namespace LogicUnity.CrossRepo.RawTransientClosure

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy
open LogicUnity.CrossRepo.RawCallOrder RawMacroLeaves RawStableFrontier RawStablePrefixAccess
open LogicUnity.CrossRepo.RawCompleteReduction RawPointerAccessible

/-- Ranked complete patterns are closed under appending one transient row. -/
def TransientClosure : Prop :=
  ∀ P,Valid P→Stable P→Raw.case P=.M→Ranked P.dropLast→Ranked P

def copies (a : ℕ) (B : Pat) : ℕ→Pat
  | 0 => []
  | k+1 => copies a B k++B.map (mapRow (sh a (B.length*k)))

theorem copies_len (a : ℕ) (B : Pat) (k : ℕ) : (copies a B k).length=B.length*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies,List.length_append,List.length_map,ih,Nat.mul_succ]

theorem layout_copies (a : ℕ) (B : Pat) (pos : 0<B.length)
    (bd : ∀ r∈B,∀ x∈r.1,x≤ a+B.length) (k : ℕ) :
    (suffixLayout a B pos bd).blocks a k=copies a B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Layout.blocks,ih,copies]
    simp only [suffixLayout,Nat.add_sub_cancel_left]

theorem mapRow_zero (a : ℕ) (r : Row×ℕ) : mapRow (sh a 0) r=r := by
  have id : r.1.map (sh a 0)=r.1 :=
    (List.map_congr_left (fun x _=>sh_zero a x)).trans (List.map_id r.1)
  simp only [mapRow,id]

theorem copies_one (a : ℕ) (B : Pat) : copies a B 1=B := by
  have id : B.map (mapRow (sh a (B.length*0)))=B := by
    rw [Nat.mul_zero]
    exact (List.map_congr_left (fun r _=>mapRow_zero a r)).trans (List.map_id B)
  rw [copies,copies,id,List.nil_append]

theorem copies_map {c p d : ℕ} (cp : c≤ p) (B : Pat) (k : ℕ) :
    copies (p+d) (B.map (mapRow (sh c d))) k=(copies p B k).map (mapRow (sh c d)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [copies,ih,List.map_append,List.map_map,List.length_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x _
    exact sh_comm cp

theorem rowAt_shift {c d j : ℕ} {r : Row×ℕ} (h : RowAt j r) (cj : c≤ j) :
    RowAt (j+d) (mapRow (sh c d) r) := by
  have two : 2≤ r.1.length := by have := h.nontrivial; omega
  refine ⟨?_,by simpa only [mapRow,List.length_map] using h.nontrivial,?_,?_,
    by simpa only [mapRow,List.length_map] using h.step⟩
  · exact List.Pairwise.map _ (fun x y xy=>shift_mono c d xy) h.increasing
  · change fromEnd (r.1.map (sh c d)) 2=j+d
    rw [fromEnd_map _ _ (by omega) two,h.own]
    unfold sh; rw [if_neg (by omega)]
  · change fromEnd (r.1.map (sh c d)) 1=j+d+1
    rw [fromEnd_map _ _ (by omega) (by omega),h.next]
    unfold sh; rw [if_neg (by omega)]; omega

theorem valid_concat {H U V : Pat} (vU : Valid (H++U)) (vV : Valid (H++V)) :
    Valid (H++U++V.map (mapRow (sh (H.length+1) U.length))) := by
  refine ⟨vU.starts.trans (List.prefix_append ..),?_⟩
  intro i fit
  by_cases old : i<(H++U).length
  · rw [List.getElem_append_left old]
    exact vU.rows i old
  · rw [List.getElem_append_right (by omega),List.getElem_map]
    simp only [List.length_append,List.length_map] at fit old ⊢
    have idx : H.length+(i-(H.length+U.length))<(H++V).length := by
      simp only [List.length_append]; omega
    have row := vV.rows _ idx
    rw [List.getElem_append_right (by omega)] at row
    simp only [Nat.add_sub_cancel_left] at row
    have moved := rowAt_shift (c:=H.length+1) (d:=U.length) row (by omega)
    rwa [show H.length+(i-(H.length+U.length))+1+U.length=i+1 by omega] at moved

theorem stable_concat {H U V : Pat} (vV : Valid (H++V)) (sV : Stable (H++V))
    (sU : Stable (H++U)) : Stable (H++U++V.map (mapRow (sh (H.length+1) U.length))) := by
  have := stable_after_copy vV sV (List.prefix_append H U) sU
  rwa [show (H++U).length-H.length=U.length by simp] at this

/-- A valid limit pattern ends in a node row above the base. -/
theorem limit_node {X : Pat} (v : Valid X) (lim : Raw.case X=.limit) :
    ∃ Y a,X=Y++[nodeRow a (Y.length+1)] ∧ 3≤ a ∧ a≤ Y.length := by
  have size : 2<X.length := by
    have b := v.base_len
    by_contra h
    have eq : X.length=2 := by omega
    simp [Raw.case,eq] at lim
  have idx : X.length-1<X.length := by omega
  let r := X[X.length-1]
  have e : X.getLast?=some r := by rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem idx]
  have R : RowAt X.length r := by convert v.rows (X.length-1) idx using 1 <;> omega
  have shape : r.1.take 3=[0,1,2] ∧ r.1.length=6 ∧ r.2=3 := by
    unfold Raw.case at lim
    rw [if_neg (by omega)] at lim
    split at lim
    · contradiction
    unfold kind at lim
    rw [if_neg (by omega),e] at lim
    change (if r.1.take 3=[0,1,2] ∧ r.1.length=6 ∧ r.2=3 then Case.limit
      else if r.1.take 3=[0,1,2] ∧ r.1.length=5 then Case.successor else Case.M)=Case.limit at lim
    split at lim
    · assumption
    · split at lim <;> contradiction
  have whole : X=X.dropLast++[r] := (List.dropLast_append_getLast? r (by rw [e]; simp)).symm
  have len : X.dropLast.length+1=X.length := by rw [List.length_dropLast]; omega
  obtain ⟨s,l⟩ := r
  obtain ⟨tk,sl,rfl⟩ : s.take 3=[0,1,2] ∧ s.length=6 ∧ l=3 := shape
  have inc : Increasing s := R.increasing
  have own : fromEnd s 2=X.length := R.own
  have next : fromEnd s 1=X.length+1 := R.next
  rcases s with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨x3,_|⟨x4,_|⟨x5,_|⟨x6,s⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at sl <;> try omega
  simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at tk
  obtain ⟨rfl,rfl,rfl⟩ := tk
  have o : x4=X.length := own
  have nx : x5=X.length+1 := next
  have inc' : 2<x3 ∧ x3<x4 := by
    simp only [Increasing,List.pairwise_cons] at inc
    exact ⟨inc.2.2.1 x3 (by simp),inc.2.2.2.1 x4 (by simp)⟩
  refine ⟨X.dropLast,x3,?_,by omega,by omega⟩
  have node : nodeRow x3 (X.dropLast.length+1)=(([0,1,2,x3,x4,x5] : Row),3) := by
    simp only [nodeRow,if_neg (show x3≠0 by omega),len,o,nx]
  rw [node]
  exact whole

/-- The limit calls on a pattern ending in a node row. -/
theorem node_step {Y : Pat} {a : ℕ} (v : Valid (Y++[nodeRow a (Y.length+1)]))
    (a3 : 3≤ a) (aY : a≤ Y.length) (m : ℕ) :
    rawStep (Y++[nodeRow a (Y.length+1)]) m=
      some (Y.take (a-1)++copies a (Y.drop (a-1)) (2^(m+1))) := by
  have size : 2<(Y++[nodeRow a (Y.length+1)]).length := by
    simp only [List.length_append,List.length_singleton]; omega
  have vY : Valid Y := by
    have := v.dropLast size
    rwa [List.dropLast_concat] at this
  obtain ⟨T,eT⟩ := vY.starts
  have lim : Raw.case (Y++[nodeRow a (Y.length+1)])=.limit := by
    rw [←eT,case_node,if_neg (by omega)]
  have split : Y=Y.take (a-1)++Y.drop (a-1) := (List.take_append_drop ..).symm
  have atU : (Y.take (a-1)).length+1=a := by rw [List.length_take]; omega
  have pos : 0<(Y.drop (a-1)).length := by rw [List.length_drop]; omega
  have bd := valid_suffix_bounds vY split atU
  have run := E_suffix atU a3 pos bd (Y.length+1) (m+1)
  rw [←split] at run
  simp only [rawStep,lim,run,layout_copies]

/-- Repeating one tail, given the concatenation property of its context. -/
theorem iterate (H : Pat)
    (cat : ∀ U V : Pat,Valid (H++U)→Stable (H++U)→Valid (H++V)→Stable (H++V)→
      Acc (StepR rawStep) (H++U)→Acc (StepR rawStep) (H++V)→
      Acc (StepR rawStep) (H++U++V.map (mapRow (sh (H.length+1) U.length))))
    (X : Pat) (v : Valid (H++X)) (s : Stable (H++X)) (a : Acc (StepR rawStep) (H++X)) (k : ℕ) :
    Valid (H++copies (H.length+1) X (k+1)) ∧ Stable (H++copies (H.length+1) X (k+1)) ∧
      Acc (StepR rawStep) (H++copies (H.length+1) X (k+1)) := by
  induction k with
  | zero => rw [copies_one]; exact ⟨v,s,a⟩
  | succ k ih =>
    obtain ⟨vk,sk,ak⟩ := ih
    have shape : H++copies (H.length+1) X (k+1+1)=
        H++copies (H.length+1) X (k+1)++
          X.map (mapRow (sh (H.length+1) (copies (H.length+1) X (k+1)).length)) := by
      rw [copies_len,List.append_assoc]; rfl
    rw [shape]
    exact ⟨valid_concat vk v,stable_concat v s sk,cat _ X vk sk v s ak a⟩

theorem limit_children {Y : Pat} {a : ℕ} (vY : Valid Y) (sY : Stable Y)
    (aY : Acc (StepR rawStep) Y) (le : a≤ Y.length)
    (cat : ∀ U V : Pat,Valid (Y.take (a-1)++U)→Stable (Y.take (a-1)++U)→
      Valid (Y.take (a-1)++V)→Stable (Y.take (a-1)++V)→
      Acc (StepR rawStep) (Y.take (a-1)++U)→Acc (StepR rawStep) (Y.take (a-1)++V)→
      Acc (StepR rawStep) (Y.take (a-1)++U++
        V.map (mapRow (sh ((Y.take (a-1)).length+1) U.length))))
    (a1 : 1≤ a) (m : ℕ) :
    Acc (StepR rawStep) (Y.take (a-1)++copies a (Y.drop (a-1)) (2^(m+1))) := by
  obtain ⟨k,hk⟩ : ∃ k,2^(m+1)=k+1 := ⟨2^(m+1)-1,by have := Nat.one_le_two_pow (n:=m+1); omega⟩
  have len : (Y.take (a-1)).length+1=a := by rw [List.length_take]; omega
  have whole : Y.take (a-1)++Y.drop (a-1)=Y := List.take_append_drop ..
  have := (iterate (Y.take (a-1)) cat (Y.drop (a-1)) (whole.symm ▸ vY) (whole.symm ▸ sY)
    (whole.symm ▸ aY) k).2.2
  rwa [len,←hk] at this

theorem step_zero {X z : Pat} {m : ℕ} (c : Raw.case X=.zero) (h : rawStep X m=some z) : False := by
  simp [rawStep,c] at h

theorem step_del {X z : Pat} {m : ℕ} (c : Raw.case X=.del) (h : rawStep X m=some z) :
    z=X.dropLast :=
  ((show m=0 ∧ X.dropLast=z by simpa [rawStep,c] using h).2).symm

theorem step_succ {X z : Pat} {m : ℕ} (c : Raw.case X=.successor) (h : rawStep X m=some z) :
    z=X.dropLast :=
  ((show m=0 ∧ X.dropLast=z by simpa [rawStep,c] using h).2).symm

theorem nil_or_last (l : Pat) : l=[] ∨ ∃ L b,l=L++[b] := by
  rcases List.eq_nil_or_concat l with h|⟨L,b,h⟩
  · exact .inl h
  · exact .inr ⟨L,b,by simpa using h⟩

theorem sh_small {c d x : ℕ} (h : sh c d x<c) : sh c d x=x := by
  unfold sh at h ⊢; split_ifs at h ⊢ <;> omega

/-- Concatenation over a context that contains the base. -/
theorem concat (hyp : TransientClosure) (n : ℕ) : ∀ H : Pat,H.length=n→base<+:H→
    ∀ U V : Pat,Valid (H++U)→Stable (H++U)→Valid (H++V)→Stable (H++V)→
    Acc (StepR rawStep) (H++U)→Acc (StepR rawStep) (H++V)→
    Acc (StepR rawStep) (H++U++V.map (mapRow (sh (n+1) U.length))) := by
  induction n using Nat.strong_induction_on with
  | h n outer =>
    intro H hn bH
    have n2 : 2≤ n := by have := bH.length_le; simpa [base,hn] using this
    have inner : ∀ x,Acc (TransGen (StepR rawStep)) x→∀ V,x=H++V→Valid x→Stable x→
        ∀ U,Valid (H++U)→Stable (H++U)→Acc (StepR rawStep) (H++U)→
          Acc (StepR rawStep) (H++U++V.map (mapRow (sh (n+1) U.length))) := by
      intro x hx
      induction hx with
      | intro x hacc ih =>
        intro V e vx sx U vU sU aU
        have ax : Acc (StepR rawStep) x := acc_transGen_iff.mp (Acc.intro x hacc)
        rcases nil_or_last V with rfl|⟨V₀,t,rfl⟩
        · simpa using aU
        · subst e
          have fit : (H++V₀).length<(H++(V₀++[t])).length := by simp
          have tk : (H++(V₀++[t])).take (H++V₀).length=H++V₀ := by
            rw [←List.append_assoc,List.take_left]
          have strict := complete_proper_prefix_strict vx sx ((ranked_iff_acc vx).mpr ax)
            (k:=(H++V₀).length) (by simp only [List.length_append]; omega) fit
          rw [tk] at strict
          have pfx : H++V₀<+:H++(V₀++[t]) := by
            rw [←List.append_assoc]; exact List.prefix_append ..
          have vpre : Valid (H++V₀) := vx.prefix (bH.trans (List.prefix_append ..)) pfx
          have spre : Stable (H++V₀) := stable_prefix vx sx pfx
          have apre := ih _ strict V₀ rfl vpre spre U vU sU aU
          have vX := valid_concat vU vx
          have sX := stable_concat vx sx sU
          rw [hn] at vX sX
          rw [List.map_append,List.map_singleton,←List.append_assoc] at vX sX ⊢
          have vZ : Valid (H++U++V₀.map (mapRow (sh (n+1) U.length))) := by
            have := valid_concat vU vpre; rwa [hn] at this
          refine Acc.intro _ ?_
          rintro z ⟨m,hz⟩
          cases cX : Raw.case (H++U++V₀.map (mapRow (sh (n+1) U.length))++
              [mapRow (sh (n+1) U.length) t]) with
          | zero => exact (step_zero cX hz).elim
          | del =>
            obtain rfl := step_del cX hz
            rw [List.dropLast_concat]; exact apre
          | successor =>
            obtain rfl := step_succ cX hz
            rw [List.dropLast_concat]; exact apre
          | M =>
            have rk := hyp _ vX sX cX (by
              rw [List.dropLast_concat]; exact (ranked_iff_acc vZ).mpr apre)
            exact ((ranked_iff_acc vX).mp rk).inv ⟨m,hz⟩
          | limit =>
            obtain ⟨Y,a',eq,a3,aY⟩ := limit_node vX cX
            have lenEq : (H++U++V₀.map (mapRow (sh (n+1) U.length))).length=Y.length := by
              have := congrArg List.length eq
              simpa only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using this
            obtain ⟨rfl,rowEq⟩ := List.append_inj eq lenEq
            have rowEq : mapRow (sh (n+1) U.length) t=nodeRow a'
                ((H++U++V₀.map (mapRow (sh (n+1) U.length))).length+1) :=
              List.singleton_inj.mp rowEq
            have run := node_step (eq ▸ vX) a3 aY m
            rw [←rowEq,hz] at run
            obtain rfl := Option.some.inj run
            have sZ : Stable (H++U++V₀.map (mapRow (sh (n+1) U.length))) := by
              have := stable_concat vpre spre sU; rwa [hn] at this
            by_cases ext : a'≤ n
            · -- the source lies in the context
              have tH : (H++U++V₀.map (mapRow (sh (n+1) U.length))).take (a'-1)=H.take (a'-1) := by
                rw [List.append_assoc,List.take_append_of_le_length (by omega)]
              have lt : (H.take (a'-1)).length<n := by rw [List.length_take]; omega
              have bH₀ : base<+:H.take (a'-1) :=
                List.prefix_of_prefix_length_le bH (List.take_prefix ..)
                  (by rw [List.length_take]; simp [base]; omega)
              have cat := outer _ lt (H.take (a'-1)) rfl bH₀
              exact limit_children vZ sZ apre aY (by rw [tH]; exact cat) (by omega) m
            · -- the source lies in the tail
              obtain ⟨s,l⟩ := t
              have sl : s.length=6 ∧ l=3 := by
                have := rowEq
                simp only [mapRow,nodeRow,if_neg (show a'≠0 by omega),Prod.mk.injEq] at this
                have h6 := congrArg List.length this.1
                simp only [List.length_map,List.length_cons,List.length_nil] at h6
                exact ⟨h6,this.2⟩
              obtain ⟨sl,rfl⟩ := sl
              rcases s with _|⟨y0,_|⟨y1,_|⟨y2,_|⟨y3,_|⟨y4,_|⟨y5,_|⟨y6,s⟩⟩⟩⟩⟩⟩⟩ <;>
                simp only [List.length_cons,List.length_nil] at sl <;> try omega
              simp only [mapRow,nodeRow,if_neg (show a'≠0 by omega),Prod.mk.injEq,List.map_cons,
                List.map_nil,List.cons.injEq,and_true,List.length_append,List.length_map] at rowEq
              obtain ⟨e0,e1,e2,e3,e4,e5⟩ := rowEq
              have z0 : y0=0 := (sh_small (by omega)).symm.trans e0
              have z1 : y1=1 := (sh_small (by omega)).symm.trans e1
              have z2 : y2=2 := (sh_small (by omega)).symm.trans e2
              have z3 : n+1≤ y3 ∧ y3+U.length=a' := by
                unfold sh at e3; split_ifs at e3 <;> omega
              have z4 : y4=(H++V₀).length+1 := by
                simp only [List.length_append]
                unfold sh at e4; split_ifs at e4 <;> omega
              have z5 : y5=(H++V₀).length+1+1 := by
                simp only [List.length_append]
                unfold sh at e5; split_ifs at e5 <;> omega
              have node : (([y0,y1,y2,y3,y4,y5] : Row),3)=nodeRow y3 ((H++V₀).length+1) := by
                simp only [nodeRow,if_neg (show y3≠0 by omega),z0,z1,z2,z4,z5]
              rw [node,←List.append_assoc] at vx sx ih
              have aV : y3≤(H++V₀).length := by
                simp only [List.length_append,List.length_map] at aY ⊢; omega
              have hy := node_step vx (by omega) aV m
              have tk : (H++V₀).take (y3-1)=H++V₀.take (y3-1-n) := by
                rw [List.take_append,List.take_of_length_le (by omega),hn]
              have dr : (H++V₀).drop (y3-1)=V₀.drop (y3-1-n) := by
                rw [List.drop_append,List.drop_of_length_le (by omega),hn,List.nil_append]
              rw [tk,dr] at hy
              have step := ih _ (TransGen.single ⟨m,hy⟩) _ (List.append_assoc ..)
                (raw_call_valid vx hy) (raw_stable vx sx ⟨m,hy⟩) U vU sU aU
              rw [List.map_append,←copies_map (by omega : n+1≤ y3)] at step
              have shape : (H++U++V₀.map (mapRow (sh (n+1) U.length))).take (a'-1)=
                  H++U++(V₀.take (y3-1-n)).map (mapRow (sh (n+1) U.length)) := by
                rw [List.take_append,List.take_of_length_le (by simp; omega),List.map_take]
                congr 2
                simp; omega
              have shape' : (H++U++V₀.map (mapRow (sh (n+1) U.length))).drop (a'-1)=
                  (V₀.drop (y3-1-n)).map (mapRow (sh (n+1) U.length)) := by
                rw [List.drop_append,List.drop_of_length_le (by simp; omega),List.map_drop,
                  List.nil_append]
                congr 1
                simp; omega
              rw [shape,shape',←z3.2]
              simpa [List.append_assoc] using step
    intro U V vU sU vV sV aU aV
    exact inner _ (acc_transGen_iff.mpr aV) V rfl vV sV U vU sU aU

/-- Under the closure hypothesis every valid complete pattern has a rank. -/
theorem complete_ranked (hyp : TransientClosure) : ∀ P,Valid P→Stable P→Ranked P := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intro v; have := v.base_len; simp at this
  | append_singleton Q t ih =>
    intro v st
    apply (ranked_iff_acc v).mpr
    by_cases small : Q.length<2
    · have two : (Q++[t]).length=2 := by
        have := v.base_len
        simp only [List.length_append,List.length_singleton] at this ⊢; omega
      exact Acc.intro _ (by rintro z ⟨m,hz⟩; simp [rawStep,Raw.case,two] at hz)
    · have size : 2<(Q++[t]).length := by
        simp only [List.length_append,List.length_singleton]; omega
      have vQ : Valid Q := by have := v.dropLast size; rwa [List.dropLast_concat] at this
      have sQ : Stable Q := stable_prefix v st (List.prefix_append ..)
      have aQ := (ranked_iff_acc vQ).mp (ih vQ sQ)
      refine Acc.intro _ ?_
      rintro z ⟨m,hz⟩
      cases c : Raw.case (Q++[t]) with
      | zero => exact (step_zero c hz).elim
      | del =>
        obtain rfl := step_del c hz
        rw [List.dropLast_concat]; exact aQ
      | successor =>
        obtain rfl := step_succ c hz
        rw [List.dropLast_concat]; exact aQ
      | M =>
        have rk := hyp _ v st c (by rw [List.dropLast_concat]; exact ih vQ sQ)
        exact ((ranked_iff_acc v).mp rk).inv ⟨m,hz⟩
      | limit =>
        obtain ⟨Y,a,eq,a3,aY⟩ := limit_node v c
        have lenEq : Q.length=Y.length := by
          have := congrArg List.length eq
          simpa only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using this
        obtain ⟨rfl,rowEq⟩ := List.append_inj eq lenEq
        have run := node_step (eq ▸ v) a3 aY m
        rw [←List.singleton_inj.mp rowEq,hz] at run
        obtain rfl := Option.some.inj run
        have bH₀ : base<+:Q.take (a-1) :=
          List.prefix_of_prefix_length_le vQ.starts (List.take_prefix ..)
            (by rw [List.length_take]; simp [base]; omega)
        exact limit_children vQ sQ aQ aY
          (concat hyp _ (Q.take (a-1)) rfl bH₀) (by omega) m

/-- General I-1 is exactly closure of ranked complete patterns under one transient row. -/
theorem general_i1_iff_transientClosure : (∀ P,Valid P→Ranked P) ↔ TransientClosure :=
  ⟨fun all P v _ _ _=>all P v,fun h=>general_i1_iff_complete.mpr (complete_ranked h)⟩

/-- A failure of general I-1 has a ranked complete pattern whose extension by
one transient row is unranked. -/
theorem failure_has_transient_frontier (fail : ¬ ∀ P,Valid P→Ranked P) :
    ∃ P,Valid P ∧ Stable P ∧ Raw.case P=.M ∧ Ranked P.dropLast ∧ ¬ Ranked P := by
  by_contra none
  refine fail (general_i1_iff_transientClosure.mpr ?_)
  intro P v s c r
  by_contra bad
  exact none ⟨P,v,s,c,r,bad⟩

end LogicUnity.CrossRepo.RawTransientClosure

#print axioms LogicUnity.CrossRepo.RawTransientClosure.general_i1_iff_transientClosure
#print axioms LogicUnity.CrossRepo.RawTransientClosure.failure_has_transient_frontier
