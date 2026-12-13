import LogicUnity.Lanes.AstraA8.HistoryInternalClear
import LogicUnity.Lanes.AstraA8.HistoryProfileInternalAnyM

/-! Iterate internal completion-aware M transport by raw accessibility,
not by bounding the history length or the number of completion rows.
A sequence staying in this region cannot run forever. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {H K B Y : Pat} {L : ℕ→Prop} {f : ℕ→ℕ}

/-- Pops in the appended part are allowed. A non-pop must be an internal M or a canonical internal limit. -/
def FullInternalStep (K Y X : Pat) : Prop :=
  ∃ C t, X=K++C++[t] ∧ StepR rawStep Y X ∧
    (Y=K++C ∨
      (K.length<cutLo t ∧ Raw.case X=.M) ∨
      (∃ p a b, K.length<p ∧ t=([0,1,2,p,a,b],3)))

theorem limit_shape {Z : Pat} {t : R} (len : 2≤Z.length)
    (cs : Raw.case (Z++[t])=.limit) : ∃ p a b, t=([0,1,2,p,a,b],3) := by
  have k : Raw.kind (Z++[t])=.limit := by
    unfold Raw.case at cs
    split at cs
    · contradiction
    split at cs
    · contradiction
    exact cs
  obtain ⟨s,n⟩ := t
  rw [kind_concat (by omega)] at k
  split at k
  · rename_i yes
    have eq : s=[0,1,2]++s.drop 3 := by rw [←yes.1,List.take_append_drop]
    have l3 : (s.drop 3).length=3 := by rw [List.length_drop,yes.2.1]
    obtain ⟨p,T,e,l2⟩ := List.length_eq_succ_iff.mp l3
    obtain ⟨a,U,e',l1⟩ := List.length_eq_succ_iff.mp l2
    obtain ⟨b,V,e'',l0⟩ := List.length_eq_succ_iff.mp l1
    have z : V=[] := List.length_eq_zero_iff.mp l0
    rw [←e,←e',←e'',z] at eq
    exact ⟨p,a,b,by rw [eq,yes.2.2];rfl⟩
  split at k <;> contradiction

/-- In a valid tape any literal limit with an internal source is one
of the canonical internal-limit steps. -/
theorem limit_in_full_region {C : Pat} {t : R} (len : 2≤K.length)
    (cs : Raw.case (K++C++[t])=.limit) (inner : K.length<src t)
    (step : StepR rawStep Y (K++C++[t])) : FullInternalStep K Y (K++C++[t]) := by
  obtain ⟨p,a,b,rfl⟩ := limit_shape (Z:=K++C) (by rw [List.length_append];omega) cs
  exact ⟨C,_,rfl,step,.inr (.inr ⟨p,a,b,inner,rfl⟩)⟩

/-- For this target tape, only an internal M continuation checks
the exact routes in its ordinary copy. Pops and internal E require
no predecessor certificates. -/
def LocalRoutes (H K : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) (X : Pat) : Prop :=
  ∀ B r, X=K++B.map (mapRow f)++[mapRow f r] → Raw.case X=.M →
    K.length<cutLo (mapRow f r) → OnRows L (B++[r]) → Valid (H++B++[r]) →
    ∀ U, copied (H++B++[r])=some (H++U) → Valid (H++U) →
      Valid (K++U.map (mapRow f)) → OnRows L U → DemandedRoutes H K L f U

theorem local_routes_of_archive (F : Ren H.length K.length L f)
    (old : ArchiveMap H K f L) (X : Pat) : LocalRoutes H K L f X := by
  intro B r form cs inner on v U cp u v' support
  exact demanded_of_archive F old u v' support

/-- The first loss of native Clear through a mirrored internal
step must have an actual completion packet after the ordinary copy. -/
def InternalPacketLoss (H V D : Pat) (Γ : List ℕ) (p : ℕ) : Prop :=
  ∃ U, Raw.case (H++V)=.M ∧ copied (H++V)=some (H++U) ∧
    Clear Γ p U ∧ M (H++V)=some (H++D) ∧
    ∃ t∈U, suitable t.1=true ∧ names (H++U) t≠[]

theorem full_internal_counterpart_by_routes_with_clear (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (checked : LocalRoutes H K L f (K++B.map (mapRow f)))
    (on : OnRows L B) (rank : Ranked (H++B)) (st : FullInternalStep K Y (K++B.map (mapRow f))) :
    ∃ D, Y=K++D.map (mapRow f) ∧
      TransGen (StepR rawStep) (H++D) (H++B) ∧
      Valid (H++D) ∧ Stable (H++D) ∧ Valid Y ∧ OnRows L D ∧
      ∀ (Γ : List ℕ) (p : ℕ), H.length+1=p → Clear Γ p B →
        Clear Γ p D ∨ InternalPacketLoss H B D Γ p := by
  obtain ⟨C,t,eq,step,alt⟩ := st
  rcases RawTransientClosure.nil_or_last B with rfl|⟨V,r,rfl⟩
  · have size := congrArg List.length eq
    simp at size
  have eq' : V.map (mapRow f)++[mapRow f r]=C++[t] := by
    apply List.append_cancel_left (as:=K)
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using eq
  obtain ⟨cEq,tEq⟩ := List.append_inj eq' (by
    have := congrArg List.length eq'
    simp only [List.length_append,List.length_singleton] at this
    omega)
  have et : mapRow f r=t := by simpa using tEq
  subst t C
  have v' : Valid (H++V++[r]) := by simpa only [List.append_assoc] using v
  have w' : Valid (K++V.map (mapRow f)++[mapRow f r]) := by
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using w
  have wY := raw_call_valid w step.choose_spec
  rcases alt with pop|(⟨inside,cs⟩|⟨p,a,b,inside,form⟩)
  · have b : base<+:H++V := List.prefix_of_prefix_length_le v'.starts (List.prefix_append ..)
      (by change 2≤(H++V).length;rw [List.length_append];have := F.baseLen;omega)
    have below := RawStablePrefixAccess.complete_proper_prefix_strict v source rank b.length_le
      (by rw [←List.append_assoc,List.length_append];simp)
    rw [←List.append_assoc,List.take_left] at below
    refine ⟨V,pop,by simpa only [List.append_assoc] using below,v'.prefix b (List.prefix_append ..),
      RawStableFrontier.stable_prefix v source (by rw [←List.append_assoc];exact List.prefix_append ..),
      wY,(fun q m=>on q (List.mem_append_left _ m)),?_⟩
    exact fun Γ p _ old=>.inl (old.pre (List.prefix_append ..))
  · have cs' : Raw.case (K++V.map (mapRow f)++[mapRow f r])=.M := by
      simpa only [List.map_append,List.map_singleton,List.append_assoc] using cs
    have notNone : copied (K++V.map (mapRow f)++[mapRow f r])≠none := by
      intro absent
      unfold Raw.case at cs'
      split at cs'
      · contradiction
      simp at cs'
    have fit := fits_of_copy_pos w' (by omega) (by
      rw [List.length_append];have := F.baseLen;have := F.le;omega) notNone
    have rrow := rowAt_last v'
    have native : H.length<cutLo r := by
      by_contra! low
      have support := on _ (by simp) _ (end_mem (by omega) rrow.step_fits)
      change K.length<fromEnd (r.1.map f) (r.2+2) at inside
      rw [F.last] at inside
      exact inside.not_ge (F.low support low)
    have guard := checked V r (by simp only [List.map_append,List.map_singleton,List.append_assoc])
      (by simpa only [List.map_append,List.map_singleton,List.append_assoc] using cs') inside on v'
    obtain ⟨D,run,run',cover⟩ := internal_M_by_routes F v' w' left right on native fit guard
    have nfit := (F.mirror v' on native fit).1
    have cp := copied_of_fits_pos v' (by have := F.baseLen;omega)
      (by rw [List.length_append];have := F.baseLen;omega) nfit
    have targetKind : Raw.kind (K++V.map (mapRow f)++[mapRow f r])=.M := by
      unfold Raw.case at cs'
      split at cs'
      · contradiction
      exact cs'
    have nativeKind := (kind_map F (on _ (by simp))).symm.trans targetKind
    have cn : Raw.case (H++V++[r])=.M := by
      unfold Raw.case
      rw [if_neg (by simp only [List.length_append,List.length_singleton];have := F.baseLen;omega),
        cp,if_neg (by simp),nativeKind]
    have stepN : StepR rawStep (H++D) (H++V++[r]) :=
      ⟨0,by rw [rawStep,cn];simpa using run⟩
    obtain ⟨j,hj⟩ := step
    have raw : rawStep (K++V.map (mapRow f)++[mapRow f r]) j=some Y := by
      simpa only [List.map_append,List.map_singleton,List.append_assoc] using hj
    refine ⟨D,step_M cs' run' raw,?_,M_valid v' run,RawStableSweep.M_stabilizes v' run,wY,cover,?_⟩
    · rw [←List.append_assoc]
      exact .single stepN
    intro Γ p pin old
    let U := V++(spanRows (H++V) r).map (mapRow (act r))
    have pc : copied (H++V++[r])=some (H++U) := by
      simpa only [U,List.append_assoc] using cp
    have clearU : Clear Γ p U := internal_ordinary_clear v' pin old F.baseLen native nfit
    by_cases ok : Clear Γ p D
    · exact .inl ok
    right
    have diff : finish (H++U)≠H++U := by
      intro same
      have out := (finish_copy v' pc).1
      rw [same,run,Option.some.injEq,List.append_cancel_left_eq] at out
      exact ok (out.symm ▸ clearU)
    refine ⟨U,?_,?_,clearU,?_,changed_finish_has_appended_packet (copied_valid v' pc) left diff⟩
    · simpa only [List.append_assoc] using cn
    · simpa only [List.append_assoc] using pc
    · simpa only [List.append_assoc] using run
  · obtain ⟨x,y,z,formNative,fx,fy,fz⟩ := Ren.unmap_limit F (on _ (by simp)) form
    have l : H.length<x := by
      by_contra! notInside
      have h := F.low (on r (by simp) x (by rw [formNative];simp)) notInside
      omega
    obtain ⟨j,hj⟩ := step
    have vN : Valid (H++V++[([0,1,2,x,y,z],3)]) := by rwa [←formNative]
    have vT : Valid (K++V.map (mapRow f)++[([0,1,2,f x,f y,f z],3)]) := by rwa [fx,fy,fz,←form]
    obtain ⟨D,nat,seen,cover⟩ := internal_limit_pair F vN vT
      (fun t mt=>on _ (List.mem_append_left _ mt)) l (n:=j)
    rw [fx,fy,fz,←form] at seen
    rw [←formNative] at nat
    have e : Y=K++D.map (mapRow f) := by
      rw [List.map_append,List.map_singleton,←List.append_assoc,seen] at hj
      exact (Option.some.inj hj).symm
    have go : StepR rawStep (H++D) (H++V++[r]) := ⟨j,nat⟩
    refine ⟨D,e,?_,raw_call_valid v' nat,RawStableFrontier.raw_stable v' (by
      simpa only [List.append_assoc] using source) go,wY,cover,?_⟩
    · rw [←List.append_assoc]
      exact .single go
    intro Γ i link old
    left
    have jHigh : 3≤x := by have := F.baseLen;omega
    have iden := (node_run (i:=y) (j:=z) jHigh vN j).2
    rw [lay l] at iden
    rw [formNative,iden,Option.some.injEq,List.append_cancel_left_eq] at nat
    rw [←nat]
    exact internal_limit_clear vN link l (old.pre (List.prefix_append ..))

theorem full_internal_counterpart_by_routes (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (checked : LocalRoutes H K L f (K++B.map (mapRow f)))
    (on : OnRows L B) (rank : Ranked (H++B)) (st : FullInternalStep K Y (K++B.map (mapRow f))) :
    ∃ D, Y=K++D.map (mapRow f) ∧
      TransGen (StepR rawStep) (H++D) (H++B) ∧
      Valid (H++D) ∧ Stable (H++D) ∧ Valid Y ∧ OnRows L D := by
  obtain ⟨D,e,p,valid,stable,ok,supported,_⟩ :=
    full_internal_counterpart_by_routes_with_clear F v w source left right checked on rank st
  exact ⟨D,e,p,valid,stable,ok,supported⟩

theorem full_internal_counterpart (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) (st : FullInternalStep K Y (K++B.map (mapRow f))) :
    ∃ D, Y=K++D.map (mapRow f) ∧
      TransGen (StepR rawStep) (H++D) (H++B) ∧
      Valid (H++D) ∧ Stable (H++D) ∧ Valid Y ∧ OnRows L D :=
  full_internal_counterpart_by_routes F v w source left right (local_routes_of_archive F old _)
    on rank st

/-- Well-foundedness of the whole internal region relative to an
accessible native donor. This permits any number of transported
completion sweeps, interspersed with pops of the written suffix. -/
theorem full_internal_accessible (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) :
    Acc (FullInternalStep K) (K++B.map (mapRow f)) := by
  have go : ∀ X, Acc (TransGen (StepR rawStep)) X →
    ∀ D, X=H++D → Valid X → Stable X → Valid (K++D.map (mapRow f)) →
    OnRows L D → Acc (FullInternalStep K) (K++D.map (mapRow f)) := by
    intro X h
    induction h with
    | intro X ax ih =>
      intro D eq valid source out cover
      subst X
      have ranked := (ranked_iff_acc valid).mpr (acc_transGen_iff.mp (.intro _ ax))
      refine Acc.intro _ ?_
      intro Y st
      obtain ⟨T,rfl,lt,v,s,w,sup⟩  := full_internal_counterpart F old valid out source left right cover ranked st
      exact ih _ lt T rfl v s w sup
  exact go _ (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)) B rfl v source w on

#print axioms limit_shape
#print axioms limit_in_full_region
#print axioms full_internal_counterpart_by_routes
#print axioms full_internal_counterpart
#print axioms full_internal_accessible
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
