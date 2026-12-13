import LogicUnity.CrossRepo.RawTransientClosure
import LogicUnity.CrossRepo.RawLimitCofinal

/-! Transient closure relative to a class. Let K be a class of patterns
closed under raw calls and under prefixes that contain the base. If
every valid complete transient member of K is ranked as soon as its
strict prefix is, then every valid complete member of K is ranked.

For K all patterns this is `RawTransientClosure.complete_ranked`. The
relative form lets a proof about one pattern work inside the class of
its own descendants and their prefixes, where every strict prefix of
the pattern at hand may be assumed ranked. Every pattern the
concatenation argument produces is a raw child, or a prefix of a raw
child, of a member, so no closure of K under concatenation is needed. -/
namespace LogicUnity.CrossRepo.RawRelativeClosure

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy
open LogicUnity.CrossRepo.RawCallOrder RawMacroLeaves RawStableFrontier RawStablePrefixAccess
open LogicUnity.CrossRepo.RawCompleteReduction RawPointerAccessible RawTransientClosure
open LogicUnity.CrossRepo.RawLimitCofinal

/-- Closed under raw calls and under prefixes containing the base. -/
structure CallClosed (K : Pat→Prop) : Prop where
  pre : ∀ {P Q},K Q→P<+:Q→base<+:P→K P
  step : ∀ {P Q},K P→StepR rawStep Q P→K Q

/-- Transient closure inside the class. -/
def RelClosure (K : Pat→Prop) : Prop :=
  ∀ P,K P→Valid P→Stable P→Raw.case P=.M→Ranked P.dropLast→Ranked P

theorem iterateK {K : Pat→Prop} (cl : CallClosed K) (H : Pat) (bH : base<+:H) (X : Pat) (N : ℕ)
    (top : K (H++copies (H.length+1) X (N+1)))
    (cat : ∀ U V : Pat,K (H++U++V.map (mapRow (sh (H.length+1) U.length)))→
      Valid (H++U)→Stable (H++U)→Valid (H++V)→Stable (H++V)→
      Acc (StepR rawStep) (H++U)→Acc (StepR rawStep) (H++V)→
      Acc (StepR rawStep) (H++U++V.map (mapRow (sh (H.length+1) U.length))))
    (v : Valid (H++X)) (s : Stable (H++X)) (a : Acc (StepR rawStep) (H++X)) :
    ∀ k,k≤ N→Valid (H++copies (H.length+1) X (k+1)) ∧ Stable (H++copies (H.length+1) X (k+1)) ∧
      Acc (StepR rawStep) (H++copies (H.length+1) X (k+1)) := by
  intro k
  induction k with
  | zero => intro _; rw [copies_one]; exact ⟨v,s,a⟩
  | succ k ih =>
    intro le
    obtain ⟨vk,sk,ak⟩ := ih (by omega)
    have shape : H++copies (H.length+1) X (k+1+1)=
        H++copies (H.length+1) X (k+1)++
          X.map (mapRow (sh (H.length+1) (copies (H.length+1) X (k+1)).length)) := by
      rw [copies_len,List.append_assoc]; rfl
    have mem : K (H++copies (H.length+1) X (k+1+1)) :=
      cl.pre top ((List.prefix_append_right_inj _).mpr (copies_prefix _ _ (by omega)))
        (bH.trans (List.prefix_append ..))
    rw [shape] at mem ⊢
    exact ⟨valid_concat vk v,stable_concat v s sk,cat _ X mem vk sk v s ak a⟩

theorem limit_childrenK {K : Pat→Prop} (cl : CallClosed K) {Y : Pat} {a : ℕ} (vY : Valid Y)
    (sY : Stable Y) (aY : Acc (StepR rawStep) Y) (le : a≤ Y.length) (m : ℕ)
    (bY : base<+:Y.take (a-1))
    (kz : K (Y.take (a-1)++copies a (Y.drop (a-1)) (2^(m+1))))
    (cat : ∀ U V : Pat,K (Y.take (a-1)++U++V.map (mapRow (sh ((Y.take (a-1)).length+1) U.length)))→
      Valid (Y.take (a-1)++U)→Stable (Y.take (a-1)++U)→
      Valid (Y.take (a-1)++V)→Stable (Y.take (a-1)++V)→
      Acc (StepR rawStep) (Y.take (a-1)++U)→Acc (StepR rawStep) (Y.take (a-1)++V)→
      Acc (StepR rawStep) (Y.take (a-1)++U++
        V.map (mapRow (sh ((Y.take (a-1)).length+1) U.length))))
    (a1 : 1≤ a) :
    Acc (StepR rawStep) (Y.take (a-1)++copies a (Y.drop (a-1)) (2^(m+1))) := by
  obtain ⟨k,hk⟩ : ∃ k,2^(m+1)=k+1 := ⟨2^(m+1)-1,by have := Nat.one_le_two_pow (n:=m+1); omega⟩
  have len : (Y.take (a-1)).length+1=a := by rw [List.length_take]; omega
  have whole : Y.take (a-1)++Y.drop (a-1)=Y := List.take_append_drop ..
  rw [hk] at kz ⊢
  have := (iterateK cl (Y.take (a-1)) bY (Y.drop (a-1)) k (by rw [len]; exact kz) cat
    (whole.symm ▸ vY) (whole.symm ▸ sY) (whole.symm ▸ aY) k le_rfl).2.2
  rwa [len] at this

/-- Concatenation over a context that contains the base. -/
theorem concatK {K : Pat→Prop} (cl : CallClosed K) (hyp : RelClosure K) (n : ℕ) :
    ∀ H : Pat,H.length=n→base<+:H→
    ∀ U V : Pat,K (H++U++V.map (mapRow (sh (n+1) U.length)))→Valid (H++U)→Stable (H++U)→Valid (H++V)→Stable (H++V)→
    Acc (StepR rawStep) (H++U)→Acc (StepR rawStep) (H++V)→
    Acc (StepR rawStep) (H++U++V.map (mapRow (sh (n+1) U.length))) := by
  induction n using Nat.strong_induction_on with
  | h n outer =>
    intro H hn bH
    have n2 : 2≤ n := by have := bH.length_le; simpa [base,hn] using this
    have inner : ∀ x,Acc (TransGen (StepR rawStep)) x→∀ V,x=H++V→Valid x→Stable x→
        ∀ U,K (H++U++V.map (mapRow (sh (n+1) U.length)))→
          Valid (H++U)→Stable (H++U)→Acc (StepR rawStep) (H++U)→
          Acc (StepR rawStep) (H++U++V.map (mapRow (sh (n+1) U.length))) := by
      intro x hx
      induction hx with
      | intro x hacc ih =>
        intro V e vx sx U kX vU sU aU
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
          have kpre : K (H++U++V₀.map (mapRow (sh (n+1) U.length))) := by
            refine cl.pre kX ?_ ((bH.trans (List.prefix_append ..)).trans (List.prefix_append ..))
            rw [List.map_append,←List.append_assoc]; exact List.prefix_append ..
          have apre := ih _ strict V₀ rfl vpre spre U kpre vU sU aU
          have vX := valid_concat vU vx
          have sX := stable_concat vx sx sU
          rw [hn] at vX sX
          rw [List.map_append,List.map_singleton,←List.append_assoc] at vX sX kX ⊢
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
            have rk := hyp _ kX vX sX cX (by
              rw [List.dropLast_concat]; exact (ranked_iff_acc vZ).mpr apre)
            exact ((ranked_iff_acc vX).mp rk).inv ⟨m,hz⟩
          | limit =>
            have kz : K z := cl.step kX ⟨m,hz⟩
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
              exact limit_childrenK cl vZ sZ apre aY m (by rw [tH]; exact bH₀) kz
                (by rw [tH]; exact cat) (by omega)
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
              have eqform : (H++U++V₀.map (mapRow (sh (n+1) U.length))).take (a'-1)++
                  copies a' ((H++U++V₀.map (mapRow (sh (n+1) U.length))).drop (a'-1)) (2^(m+1))=
                  H++U++(V₀.take (y3-1-n)++copies y3 (V₀.drop (y3-1-n)) (2^(m+1))).map
                    (mapRow (sh (n+1) U.length)) := by
                rw [shape,shape',←z3.2,List.map_append,←copies_map (by omega : n+1≤ y3)]
                simp [List.append_assoc]
              rw [eqform] at kz ⊢
              exact ih _ (TransGen.single ⟨m,hy⟩) _ (List.append_assoc ..)
                (raw_call_valid vx hy) (raw_stable vx sx ⟨m,hy⟩) U kz vU sU aU
    intro U V kX vU sU vV sV aU aV
    exact inner _ (acc_transGen_iff.mpr aV) V rfl vV sV U kX vU sU aU

/-- Under the closure hypothesis every valid complete pattern has a rank. -/
theorem relative_ranked {K : Pat→Prop} (cl : CallClosed K) (hyp : RelClosure K) :
    ∀ P,K P→Valid P→Stable P→Ranked P := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intro _ v; have := v.base_len; simp at this
  | append_singleton Q t ih =>
    intro kP v st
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
      have kQ : K Q := cl.pre kP (List.prefix_append ..) vQ.starts
      have aQ := (ranked_iff_acc vQ).mp (ih kQ vQ sQ)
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
        have rk := hyp _ kP v st c (by rw [List.dropLast_concat]; exact ih kQ vQ sQ)
        exact ((ranked_iff_acc v).mp rk).inv ⟨m,hz⟩
      | limit =>
        have kz : K z := cl.step kP ⟨m,hz⟩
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
        exact limit_childrenK cl vQ sQ aQ aY m bH₀ kz
          (concatK cl hyp _ (Q.take (a-1)) rfl bH₀) (by omega)


/-- A valid complete unranked member has a transient frontier in the class. -/
theorem relative_frontier {K : Pat→Prop} (cl : CallClosed K) {P : Pat} (kP : K P)
    (v : Valid P) (s : Stable P) (bad : ¬ Ranked P) :
    ∃ X,K X ∧ Valid X ∧ Stable X ∧ Raw.case X=.M ∧ Ranked X.dropLast ∧ ¬ Ranked X := by
  by_contra none
  refine bad (relative_ranked cl ?_ P kP v s)
  intro X kX vX sX c r
  by_contra no
  exact none ⟨X,kX,vX,sX,c,r,no⟩

/-- The class generated by one pattern: its raw descendants and their prefixes. -/
inductive Under (P : Pat) : Pat→Prop
  | self : Under P P
  | pre {Y Z} : Under P Y→Z<+:Y→base<+:Z→Under P Z
  | step {Y Z} : Under P Y→StepR rawStep Z Y→Under P Z

theorem under_closed (P : Pat) : CallClosed (Under P) :=
  ⟨fun k p b=>.pre k p b,fun k s=>.step k s⟩

/-- To rank one valid complete pattern it suffices to rank the transient patterns
below it whose strict prefix is already ranked. -/
theorem ranked_of_under {P : Pat} (v : Valid P) (s : Stable P)
    (hyp : ∀ X,Under P X→Valid X→Stable X→Raw.case X=.M→Ranked X.dropLast→Ranked X) :
    Ranked P :=
  relative_ranked (under_closed P) hyp P .self v s

/-- An unranked valid complete pattern has, among its descendants and their prefixes,
a ranked pattern with one unranked transient row on top. -/
theorem frontier_under {P : Pat} (v : Valid P) (s : Stable P) (bad : ¬ Ranked P) :
    ∃ X,Under P X ∧ Valid X ∧ Stable X ∧ Raw.case X=.M ∧ Ranked X.dropLast ∧ ¬ Ranked X :=
  relative_frontier (under_closed P) .self v s bad

end LogicUnity.CrossRepo.RawRelativeClosure

#print axioms LogicUnity.CrossRepo.RawRelativeClosure.relative_ranked
#print axioms LogicUnity.CrossRepo.RawRelativeClosure.ranked_of_under
#print axioms LogicUnity.CrossRepo.RawRelativeClosure.frontier_under
