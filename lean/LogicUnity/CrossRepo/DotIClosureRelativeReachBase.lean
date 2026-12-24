import LogicUnity.CrossRepo.DotIClosureSignedSpliceRankActual
import LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen

namespace LogicUnity.CrossRepo.DotIClosureRelativeReach
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreReachMaxAndMinimalScreen
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {p q r d z b c a : Ω} {xs : List Ω} {l : ℕ}

include reg in
/-- Unlike the old reachMax restricted to the first core, the exact
bounded-reach condition is global. A failure of Reach is a finite
positive-copy obstruction, hence its first failure is a successor. -/
theorem not_core_iff_stop : ¬ PosCoreI p ↔ ∃ q,p<q ∧ ¬Reach p q := by
  classical
  constructor
  · intro N
    unfold PosCoreI at N
    push Not at N
    obtain ⟨F,N⟩ := N
    obtain ⟨q,Q⟩:=reg (↑(insert p F) : Set Ω) (Finset.finite_toSet _).countable
    have pq : p<q:=Q p (by simp)
    refine ⟨q,pq,fun R=>?_⟩
    obtain ⟨f,J,B⟩:=R.2 F (fun z hz=>Q z (by simp [hz]))
    obtain ⟨z,hz,Z⟩:=N f J;exact (B z hz).not_ge Z
  · rintro ⟨q,pq,N⟩ C
    exact N ⟨pq.le,Local.of_covers C⟩

theorem reachBound_global_mem (N : ¬PosCoreI p) :
    p<reachBound reg p ∧ ¬Reach p (reachBound reg p) := by
  obtain ⟨q,pq,L⟩:=(not_core_iff_stop reg).mp N
  have ne : ({q : Ω | p≤q ∧ ¬Reach p q}).Nonempty:=⟨q,pq.le,L⟩
  unfold reachBound
  rw [dif_pos ne]
  have H:=WellFounded.min_mem wellFounded_lt _ ne
  exact ⟨H.1.lt_of_ne (fun e=>H.2 (e ▸ ⟨le_rfl,Local.of_le le_rfl⟩)),H.2⟩

theorem reachBound_global_le (N : ¬PosCoreI p) (pq : p≤q) (L : ¬Reach p q) :
    reachBound reg p≤q := by
  have ne : ({q : Ω | p≤q ∧ ¬Reach p q}).Nonempty:=⟨q,pq,L⟩
  unfold reachBound
  rw [dif_pos ne]
  exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt {q : Ω | p≤q ∧ ¬Reach p q} ⟨pq,L⟩)

theorem global_reach_iff (N : ¬PosCoreI p) :
    Reach p q ↔ p≤q ∧ q<reachBound reg p := by
  constructor
  · intro R
    refine ⟨R.1,lt_of_not_ge fun B=>(reachBound_global_mem reg N).2
      (R.trim (reachBound_global_mem reg N).1.le B)⟩
  · rintro ⟨P,Q⟩
    by_contra L
    exact Q.not_ge (reachBound_global_le reg N P L)

theorem exists_global_reachMax (N : ¬PosCoreI p) :
    ∃ H,IsGreatest {q : Ω | Reach p q} H ∧ H⋖reachBound reg p := by
  obtain ⟨lt,stop⟩:=reachBound_global_mem reg N
  obtain ⟨H,hH,pH,Z⟩:=stop_bound lt stop
  have R:Reach p H:=(global_reach_iff reg N).mpr ⟨pH,hH⟩
  exact ⟨H,⟨R,fun z hz=>le_of_not_gt fun t=>Z z t hz⟩,hH,
    fun z hz zB=>Z z hz ((global_reach_iff reg N).mpr ⟨pH.trans hz.le,zB⟩)⟩

/-- A global noncore interval cannot contain any positive core, and
its every internal head's proper rows are confined to the interval. -/
theorem core_of_reach_core (R : Reach p q) (Q : PosCoreI q) : PosCoreI p := by
  intro F
  obtain ⟨f,J,B⟩:=Q F
  obtain ⟨g,K,D⟩:=R.2 (F.image f) (by
    intro z hz;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz;exact B _ hy)
  have sub (z) (hz:z∈F): f z∈F.image f:=Finset.mem_image_of_mem _ hz
  exact ⟨g∘f,posCopy_comp R.1 J sub K,fun _ hz=>D _ (sub _ hz)⟩

theorem relative_wall (N : ¬PosCoreI p) (pr : p≤r) (rB : r<reachBound reg p) :
    ¬PosCoreI r ∧ ¬Reach r (reachBound reg p) ∧ Safe r (reachBound reg p) := by
  have R:Reach p r:=(global_reach_iff reg N).mpr ⟨pr,rB⟩
  have T:¬Reach r (reachBound reg p):=fun T=>(reachBound_global_mem reg N).2 (R.trans T)
  exact ⟨fun C=>N (core_of_reach_core R C),T,safe_of_stop rB.le T⟩

theorem global_laminar (N : ¬PosCoreI p) (pr : p≤r) (rB : r<reachBound reg p) :
    reachBound reg r≤reachBound reg p := by
  obtain ⟨N',T,_⟩:=relative_wall reg N pr rB
  exact reachBound_global_le reg N' rB.le T

theorem bound_strictly_before_core (N : ¬PosCoreI p) (pd:p<d) (C:PosCoreI d) :
    reachBound reg p<d := by
  have T:¬Reach p d:=fun R=>N (core_of_reach_core R C)
  obtain ⟨H,Hd,pH,B⟩:=stop_bound pd T
  obtain ⟨f,J,L⟩:=C ({H,d} : Finset Ω)
  have fix:f H=H:=J.2.1 H (by simp) Hd
  have k:H<f d:=fix ▸ J.1 H (by simp) d (by simp) Hd
  exact (reachBound_global_le reg N (pH.trans k.le) (B _ k)).trans_lt (L _ (by simp))

#print axioms not_core_iff_stop
#print axioms reachBound_global_mem
#print axioms global_reach_iff
#print axioms exists_global_reachMax
#print axioms core_of_reach_core
#print axioms relative_wall
#print axioms global_laminar
#print axioms bound_strictly_before_core
end LogicUnity.CrossRepo.DotIClosureRelativeReach
