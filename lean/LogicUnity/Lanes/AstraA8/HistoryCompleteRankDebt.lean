import LogicUnity.Lanes.AstraA8.HistoryRewindDemand
import LogicUnity.Lanes.AstraA8.HistoryPaidMovingReturn
import LogicUnity.Lanes.AstraA8.HistoryDemandedAccess

/-! Minimize a failed *universal stable block*, not a failure in one
receiving tape. This keeps the proper native prefix fully paid
through its actual reindexing, even in the completed calculus. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure
variable {Γ : List ℕ} {H W : Pat} {p : ℕ}

def CompleteTest (Γ : List ℕ) (p : ℕ) (V : Pat) : Prop :=
  ∃ B g K, B<+:V ∧ SparseMove Γ p B g ∧ K.length+1=g p ∧
    Real Complete (Γ.map g) K ∧ Complete (K++B.map (mapRow g)) ∧ ¬A (K++B.map (mapRow g))

theorem complete_block_failure :
    ¬Block Complete Γ p W ↔ ¬Clear Γ p W ∨ CompleteTest Γ p W := by
  constructor
  · intro b
    by_cases h : Clear Γ p W
    · right
      by_contra no
      apply b
      refine ⟨h,?_⟩
      intro B pre g move K pin world form
      by_contra failed
      exact no ⟨B,g,K,pre,move,pin,world,form,failed⟩
    exact .inl h
  rintro (u|⟨B,g,K,pre,move,pin,w,s,a⟩) good
  · exact u good.1
  exact a (good.2 _ pre _ move _ pin w s)

def FailureAt (H : Pat) (Γ : List ℕ) (p : ℕ) (V : Pat) : Prop :=
  Complete (H++V) ∧ Clear Γ p V ∧ ¬Block Complete Γ p V

/-- Names in a supported counterpart were already admitted. The only
possible new Clear defect is that an originally free nonsource has
become the actual external source of a generated row. -/
theorem complete_counterpart_promotes_source {V B : Pat}
    (old : Clear Γ p V) (on : OnRows (Names Γ p V) B) (failed : ¬Clear Γ p B) :
    ∃ t∈B, 3≤src t ∧ src t<p ∧ src t∉Γ ∧ (∀ k∈Γ,k<src t) ∧
      ∃ r∈V,src t∈r.1 ∧ src t≠src r := by
  by_contra no
  apply failed
  intro t m x mx
  rcases on t m x mx with low|saved|inside|⟨r,mr,mem⟩
  · exact .inl low
  · exact .inr (.inl saved)
  · exact .inr (.inr (.inl inside))
  rcases old r mr x mem with low|saved|inside|free
  · exact .inl low
  · exact .inr (.inl saved)
  · exact .inr (.inr (.inl inside))
  by_cases small : x≤2
  · exact .inl small
  by_cases high : p≤x
  · exact .inr (.inr (.inl high))
  refine .inr (.inr (.inr ⟨free.1,?_⟩))
  intro e
  subst x
  exact no ⟨t,m,by omega,by omega,fun h=>Nat.lt_irrefl _ (free.1 _ h),
    free.1,r,mr,mem,free.2⟩

/-- Strict ranked native descendants that remain Clear already carry
universal certificates. A later rebind can use this invariant on
any newly paired child, not just the first internal comparison. -/
def NativeMinimalClear (H : Pat) (Γ : List ℕ) (p : ℕ) (V : Pat) : Prop :=
  ∀ D,TransGen (StepR rawStep) (H++D) (H++V) →
    Complete (H++D) → Clear Γ p D → Block Complete Γ p D

def FirstCompleteExit (H K : Pat) (Γ : List ℕ) (p : ℕ) (g : ℕ→ℕ)
    (V : Pat) (t : R) (X Y : Pat) : Prop :=
  (Raw.case X=.M ∧ cutLo t≤K.length ∧
    (hd t<3 ∨ (cutLo t∈Γ.map g ∧ ¬Affine X))) ∨
  RouteFailure H K (Names Γ p V) g X ∨
  ∃ B, Y=K++B.map (mapRow g) ∧ TransGen (StepR rawStep) (H++B) (H++V) ∧
    Complete (H++B) ∧ InternalPacketLoss H V B Γ p ∧ ∃ t∈B,3≤src t ∧ src t<p ∧ src t∉Γ ∧
      (∀ k∈Γ,k<src t) ∧ ∃ r∈V,src t∈r.1 ∧ src t≠src r

/-- If a complete suffix fails a universal rank test after it passes
Clear, a minimal failing descendant has every proper native prefix
paid. Its actual first unranked child either reads below the cut,
exhibits a mismatched completion route, or promotes a formerly free old name to an external
source in a strict native counterpart. No finite-depth cap
or fixed receiving context is used in the minimization. -/
theorem minimize_complete_block (link : H.length+1=p) (lo : 3≤p)
    (s : Complete (H++W)) (rank : A (H++W))
    (clear : Clear Γ p W) (fail : ¬Block Complete Γ p W)
    (past : Real Complete Γ H) :
    ∃ (C : Pat) (r : R) (g : ℕ→ℕ) (K Y : Pat),
      let V := C++[r]
      let X := K++V.map (mapRow g)
      ReflTransGen (StepR rawStep) (H++V) (H++W) ∧
      TransGen (StepR rawStep) (H++C) (H++W) ∧
      Complete (H++V) ∧ Real Complete Γ (H++C) ∧ Block Complete Γ p C ∧
      NativeMinimalClear H Γ p V ∧ SparseMove Γ p V g ∧ K.length+1=g p ∧ Real Complete (Γ.map g) K ∧
      Real Complete (Γ.map g) (K++C.map (mapRow g)) ∧ Complete X ∧ ¬A X ∧
      StepR rawStep Y X ∧ ¬A Y ∧ FirstCompleteExit H K Γ p g V (mapRow g r) X Y := by
  let Bad (X : Pat) := ∃ V,X=H++V ∧ FailureAt H Γ p V
  have existsBad : Bad (H++W) := ⟨W,rfl,s,clear,fail⟩
  obtain ⟨X,path,acc,⟨V,form,v,c,b⟩,minim⟩ :=
    Unbounded.minimal_trans (R:=TransGen (StepR rawStep)) (fun e f=>e.trans f)
      (acc_transGen_iff.mpr rank) existsBad
  subst X
  have trail : ReflTransGen (StepR rawStep) (H++V) (H++W) :=
    path.elim (fun e=> e ▸ .refl) TransGen.to_reflTransGen
  have accessible := acc_transGen_iff.mp acc
  have vRank := (ranked_iff_acc v.1).mpr accessible
  have left := RawStableFrontier.stable_prefix v.1 v.2 (List.prefix_append H V)
  have baseH : base<+:H := List.prefix_of_prefix_length_le v.1.starts (List.prefix_append ..) past.base.1
  have paid (B : Pat) (lt : TransGen (StepR rawStep) (H++B) (H++V))
      (z : Complete (H++B)) (q : Clear Γ p B) : Block Complete Γ p B := by
    by_contra unpaid
    exact minim _ lt ⟨B,rfl,z,q,unpaid⟩
  have pre_paid (B : Pat) (pre : B<+:V) (lr : B.length<V.length) :
      Complete (H++B) ∧ Block Complete Γ p B ∧ TransGen (StepR rawStep) (H++B) (H++V) := by
    have sub := (List.prefix_append_right_inj H).mpr pre
    have syn := complete_policy.pre v sub (baseH.trans (List.prefix_append ..))
    have lt := RawStablePrefixAccess.complete_proper_prefix_strict (k:=(H++B).length) v.1 v.2 vRank (by
      rw [List.length_append];have := past.base.1;omega) (by simp [lr])
    have e : (H++V).take (H++B).length=H++B := (List.prefix_iff_eq_take.mp sub).symm
    rw [e] at lt
    exact ⟨syn,paid B lt syn (c.pre pre),lt⟩
  obtain ⟨B,g,K,pre,f,pin,recv,test,bad⟩ := (complete_block_failure.mp b).resolve_left (fun no=>no c)
  have same : B=V := by
    by_contra ne
    have small : B.length<V.length := by
      rcases pre.length_le.eq_or_lt with eq|lt
      · exact (ne (pre.eq_of_length_le eq.ge)).elim
      exact lt
    exact bad ((pre_paid B pre small).2.1.2 B List.prefix_rfl g f K pin recv test)
  subst B
  rcases nil_or_last V with rfl|⟨C,r,rfl⟩
  · exact (bad (by simpa using recv.base.2)).elim
  let V := C++[r]
  let O := K++V.map (mapRow g)
  have hC : C<+:V := List.prefix_append ..
  obtain ⟨preS,block,lt⟩ := pre_paid C hC (by simp)
  have fC : SparseMove Γ p C g := f.pre hC
  have oldWorld : Real Complete Γ (H++C) := past.extend complete_policy (link.symm ▸ block) preS
  have receivePre : K++C.map (mapRow g)<+:O := by
    unfold O V
    rw [List.map_append,List.map_singleton,←List.append_assoc]
    exact List.prefix_append ..
  have baseK : base<+:K := List.prefix_of_prefix_length_le test.1.starts (List.prefix_append ..) recv.base.1
  have recvS := complete_policy.pre test receivePre (baseK.trans (List.prefix_append ..))
  have recvWorld := recv.extend complete_policy (by rw [pin];exact block.map fC) recvS
  have strict : TransGen (StepR rawStep) (H++C) (H++W) := by
    rcases reflTransGen_iff_eq_or_transGen.mp trail with same|step
    · rwa [same]
    exact lt.trans step
  have edge : ∃ Y,StepR rawStep Y O ∧ ¬A Y := by
    by_contra no
    apply bad
    refine Acc.intro _ ?_
    intro Y step
    by_contra failed
    exact no ⟨Y,step,failed⟩
  obtain ⟨Y,sp,failed⟩ := edge
  refine ⟨C,r,g,K,Y,trail,strict,v,oldWorld,block,paid,f,pin,recv,recvWorld,test,bad,sp,failed,?_⟩
  have FR : Ren H.length K.length (Names Γ p V) g := by
    rw [show H.length=p-1 by omega,show K.length=g p-1 by omega]
    exact f.ren
  by_cases inner : FullInternalStep K Y O
  · by_cases guard : LocalRoutes H K (Names Γ p V) g O
    · obtain ⟨B,e,prior,vB,sB,vY,on,transition⟩ :=
        full_internal_counterpart_by_routes_with_clear FR v.1 test.1 v.2 left
          (RawStableFrontier.stable_prefix test.1 test.2 (List.prefix_append ..)) guard
          (fun t m x mx=>.inr (.inr (.inr ⟨t,m,mx⟩))) vRank inner
      have syn : Complete (H++B) := ⟨vB,sB⟩
      have failure : ¬Clear Γ p B := by
        intro clearB
        have shift := Unbounded.payment_shift_inherit f on
        have accept : Complete (K++B.map (mapRow g)) :=
          ⟨e ▸ vY,e ▸ RawStableFrontier.raw_stable test.1 test.2 sp⟩
        exact failed (e.symm ▸ (paid B prior syn clearB).2 B List.prefix_rfl g shift K pin recv accept)
      exact .inr (.inr ⟨B,e,prior,syn,(transition Γ p link c).resolve_left failure,complete_counterpart_promotes_source c on failure⟩)
    exact .inr (.inl (route_failure_of_not_local guard))
  have form : O=K++C.map (mapRow g)++[mapRow g r] := by
    simp only [O,V,List.map_append,List.map_singleton,List.append_assoc]
  have rightV : Valid (K++C.map (mapRow g)++[mapRow g r]) := form ▸ test.1
  have rightS : Stable (K++C.map (mapRow g)++[mapRow g r]) := form ▸ test.2
  have badO : ¬A O := bad
  have failureRank : ¬Ranked (K++C.map (mapRow g)++[mapRow g r]) :=
    fun rank=>badO (form.symm ▸ (ranked_iff_acc rightV).mp rank)
  have savedExit (low : src (mapRow g r)≤K.length) (big : 3≤src (mapRow g r)) :
      src (mapRow g r)∈Γ.map g := by
    have nativeV : Valid (H++C++[r]) := by simpa only [List.append_assoc] using v.1
    have native := rowAt_last nativeV
    have name {x : ℕ} (h : x∈r.1) : Names Γ p V x :=
      .inr (.inr (.inr ⟨r,by simp [V],h⟩))
    have e := FR.src r (name (head_mem native))
    have lo' : src r<p := by
      by_contra! above
      have gt : H.length<src r := by omega
      rw [e,FR.shift _ gt] at low
      have := FR.le
      omega
    rcases c r (by simp) (src r) (src_mem native) with small|old|later|free
    · rw [e,FR.fix _ small] at big
      omega
    · rw [e];exact List.mem_map_of_mem old
    · omega
    exact (free.2 rfl).elim
  change FirstCompleteExit H K Γ p g V (mapRow g r) O Y
  rw [form] at inner sp ⊢
  have len : 2≤(K++C.map (mapRow g)).length := recvWorld.base.1
  rcases outside_reads_old recv.base.1 sp inner with ⟨cs,old⟩|⟨cs,ex⟩
  · apply Or.inl
    refine ⟨cs,old,?_⟩
    by_cases hi : 3≤hd (mapRow g r)
    · have e : src (mapRow g r)=cutLo (mapRow g r) := if_neg (by omega)
      have mark := savedExit (e.symm ▸ old) (by
        rw [e];exact hi.trans (head_le_cut (rowAt_last rightV).increasing (rowAt_last rightV).step_fits))
      rw [e] at mark
      exact .inr ⟨mark,(recvWorld.external_failure_moves rightV rightS failureRank (.inl ⟨cs,mark⟩)).2⟩
    exact .inl (by omega)
  have lo' : 3≤src (mapRow g r) := by
    obtain ⟨j,a,b,e⟩ := limit_shape len cs
    have rr := rowAt_last rightV
    rw [e] at rr ⊢
    have ord := rr.increasing
    simp only [Increasing,List.pairwise_cons] at ord
    have h : 2<j := ord.2.2.1 j (by simp)
    change 3≤j
    omega
  have mustM := (recvWorld.external_failure_moves rightV rightS failureRank
    (.inr ⟨cs,savedExit ex lo'⟩)).1
  rw [cs] at mustM
  contradiction

#print axioms minimize_complete_block
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
