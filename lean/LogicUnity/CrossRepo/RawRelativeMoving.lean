import LogicUnity.CrossRepo.RawRelativeClosure
import LogicUnity.CrossRepo.RawAffineTransient

/-! The relative closure theorem for moving rows only. Inside a class
closed under raw calls and base-containing prefixes, the closure
hypothesis is needed only for transient rows that are not affine. -/
namespace LogicUnity.CrossRepo.RawRelativeMoving

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy
open LogicUnity.CrossRepo.RawCallOrder RawMacroLeaves RawStableFrontier RawStablePrefixAccess
open LogicUnity.CrossRepo.RawCompleteReduction RawPointerAccessible RawTransientClosure
open LogicUnity.CrossRepo.RawLimitCofinal RawRelativeClosure RawAffineTransient

/-- Closure inside the class for transient rows that move a reference. -/
def RelMoving (K : Pat→Prop) : Prop :=
  ∀ P,K P→Valid P→Stable P→Raw.case P=.M→¬ Affine P→Ranked P.dropLast→Ranked P

theorem child_accK {K : Pat→Prop} {Z : Pat} {r : Row×ℕ} (kz : K (child Z r)) (vZ : Valid Z)
    (sZ : Stable Z) (aZ : Acc (StepR rawStep) Z) (c3 : 3≤ cutLo r) (cd : cutLo r<cutHi r)
    (dZ : cutHi r≤ Z.length+1)
    (cat : ∀ U V : Pat,
      K (Z.take (cutLo r-1)++U++V.map (mapRow (sh ((Z.take (cutLo r-1)).length+1) U.length)))→
      Valid (Z.take (cutLo r-1)++U)→Stable (Z.take (cutLo r-1)++U)→
      Valid (Z.take (cutLo r-1)++V)→Stable (Z.take (cutLo r-1)++V)→
      Acc (StepR rawStep) (Z.take (cutLo r-1)++U)→Acc (StepR rawStep) (Z.take (cutLo r-1)++V)→
      Acc (StepR rawStep) (Z.take (cutLo r-1)++U++
        V.map (mapRow (sh ((Z.take (cutLo r-1)).length+1) U.length)))) :
    Acc (StepR rawStep) (child Z r) := by
  have len : (Z.take (cutLo r-1)).length+1=cutLo r := by rw [List.length_take]; omega
  have whole : Z.take (cutLo r-1)++Z.drop (cutLo r-1)=Z := List.take_append_drop ..
  have pre : Z.take (cutLo r-1)++spanRows Z r=Z.take (cutHi r-1) := by
    unfold spanRows
    rw [←List.take_add]
    congr 1
    omega
  have bH : base<+:Z.take (cutHi r-1) :=
    List.prefix_of_prefix_length_le vZ.starts (List.take_prefix ..) (by
      simp only [List.length_take,base,List.length_cons,List.length_nil]
      omega)
  have vV : Valid (Z.take (cutHi r-1)) := vZ.prefix bH (List.take_prefix ..)
  have sV : Stable (Z.take (cutHi r-1)) := stable_prefix vZ sZ (List.take_prefix ..)
  have aV : Acc (StepR rawStep) (Z.take (cutHi r-1)) := by
    by_cases full : Z.length≤ cutHi r-1
    · rw [List.take_of_length_le full]; exact aZ
    · have strict := complete_proper_prefix_strict vZ sZ ((ranked_iff_acc vZ).mpr aZ)
        (k:=cutHi r-1) (by omega) (by omega)
      exact acc_transGen_iff.mp ((acc_transGen_iff.mpr aZ).inv strict)
  have key : Z.take (cutLo r-1)++Z.drop (cutLo r-1)++(spanRows Z r).map
      (mapRow (sh ((Z.take (cutLo r-1)).length+1) (Z.drop (cutLo r-1)).length))=child Z r := by
    rw [whole,len,List.length_drop,show Z.length-(cutLo r-1)=Z.length+1-cutLo r by omega]
    rfl
  have := cat (Z.drop (cutLo r-1)) (spanRows Z r) (key ▸ kz) (whole.symm ▸ vZ) (whole.symm ▸ sZ)
    (pre.symm ▸ vV) (pre.symm ▸ sV) (whole.symm ▸ aZ) (pre.symm ▸ aV)
  rwa [key] at this

theorem concatM {K : Pat→Prop} (cl : CallClosed K) (hyp : RelMoving K) (n : ℕ) :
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
          have sZ : Stable (H++U++V₀.map (mapRow (sh (n+1) U.length))) := by
            have := stable_concat vpre spre sU; rwa [hn] at this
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
            have kz : K z := cl.step kX ⟨m,hz⟩
            by_cases aff : Affine (H++U++V₀.map (mapRow (sh (n+1) U.length))++
                [mapRow (sh (n+1) U.length) t])
            · subst hn
              obtain ⟨c3,affX⟩ := (affine_snoc vX).mp aff
              have bd := cuts (rowAt_last vX)
              obtain rfl := step_M cX (affine_M vX sX c3 affX) hz
              by_cases ext : cutLo (mapRow (sh (H.length+1) U.length) t)≤ H.length
              · -- the copied interval starts in the context
                have tH : (H++U++V₀.map (mapRow (sh (H.length+1) U.length))).take
                    (cutLo (mapRow (sh (H.length+1) U.length) t)-1)=
                    H.take (cutLo (mapRow (sh (H.length+1) U.length) t)-1) := by
                  rw [List.append_assoc,List.take_append_of_le_length (by omega)]
                have lt : (H.take (cutLo (mapRow (sh (H.length+1) U.length) t)-1)).length<
                    H.length := by rw [List.length_take]; omega
                have bH₀ : base<+:H.take (cutLo (mapRow (sh (H.length+1) U.length) t)-1) :=
                  List.prefix_of_prefix_length_le bH (List.take_prefix ..)
                    (by rw [List.length_take]; simp [base]; omega)
                have cat := outer _ lt (H.take (cutLo (mapRow (sh (H.length+1) U.length) t)-1))
                  rfl bH₀
                exact child_accK kz vZ sZ apre c3 bd.1 bd.2 (by rw [tH]; exact cat)
              · -- the copied interval lies in the tail
                rw [←List.append_assoc] at vx sx ih
                obtain ⟨hy,shape⟩ := internal_affine bH vx sx vX cX aff (by omega)
                rw [shape] at kz ⊢
                exact ih _ (TransGen.single ⟨0,hy⟩)
                  (V₀++(spanRows (H++V₀) t).map
                    (mapRow (sh (cutLo t) ((H++V₀).length+1-cutLo t))))
                  (List.append_assoc ..) (raw_call_valid vx hy) (raw_stable vx sx ⟨0,hy⟩)
                  U kz vU sU aU
            · have rk := hyp _ kX vX sX cX aff (by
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

/-- Inside the class, closure for moving rows gives a rank for every valid complete member. -/
theorem relative_moving {K : Pat→Prop} (cl : CallClosed K) (hyp : RelMoving K) :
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
        have kz : K z := cl.step kP ⟨m,hz⟩
        by_cases aff : Affine (Q++[t])
        · obtain ⟨c3,affQ⟩ := (affine_snoc v).mp aff
          have bd := cuts (rowAt_last v)
          obtain rfl := step_M c (affine_M v st c3 affQ) hz
          have bH₀ : base<+:Q.take (cutLo t-1) :=
            List.prefix_of_prefix_length_le vQ.starts (List.take_prefix ..)
              (by rw [List.length_take]; simp [base]; omega)
          exact child_accK kz vQ sQ aQ c3 bd.1 bd.2 (concatM cl hyp _ (Q.take (cutLo t-1)) rfl bH₀)
        · have rk := hyp _ kP v st c aff (by rw [List.dropLast_concat]; exact ih kQ vQ sQ)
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
          (concatM cl hyp _ (Q.take (a-1)) rfl bH₀) (by omega)

theorem moving_under {P : Pat} (v : Valid P) (s : Stable P)
    (hyp : ∀ X,Under P X→Valid X→Stable X→Raw.case X=.M→¬ Affine X→Ranked X.dropLast→Ranked X) :
    Ranked P :=
  relative_moving (under_closed P) hyp P .self v s

/-- An unranked valid complete pattern has, among its descendants and their prefixes,
a ranked pattern with one unranked transient row on top that moves a reference. -/
theorem moving_frontier_under {P : Pat} (v : Valid P) (s : Stable P) (bad : ¬ Ranked P) :
    ∃ X,Under P X ∧ Valid X ∧ Stable X ∧ Raw.case X=.M ∧ ¬ Affine X ∧ Ranked X.dropLast ∧
      ¬ Ranked X := by
  by_contra none
  refine bad (moving_under v s ?_)
  intro X kX vX sX c a r
  by_contra no
  exact none ⟨X,kX,vX,sX,c,a,r,no⟩

end LogicUnity.CrossRepo.RawRelativeMoving

#print axioms LogicUnity.CrossRepo.RawRelativeMoving.relative_moving
#print axioms LogicUnity.CrossRepo.RawRelativeMoving.moving_under
#print axioms LogicUnity.CrossRepo.RawRelativeMoving.moving_frontier_under
