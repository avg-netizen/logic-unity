import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostDescent
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence
open DotWallsPositiveCode RoadWalls3EpsLaw Walls3GlobalBoundBarrier Walls3LaneMin1Source
open RnCarlsonRecurrence (exists_add_opow_last)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {n:ℕ}
local notation "R" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

theorem postMarker_failure {r:ℕ} {i:O} (fix:veblen ω i=i) (N:¬PostMarker r i):
    ∃ a < r,PostMarker a i∧¬PostMarker (a+1) i:=by
  induction r with
  | zero=>exact False.elim (N (by simpa [PostMarker] using fix))
  | succ r ih=>
    by_cases H:PostMarker r i
    · exact ⟨r,by omega,H,N⟩
    · obtain ⟨a,ar,mark,no⟩:=ih H
      exact ⟨a,by omega,mark,no⟩

theorem no_post_glued (hn:2≤n) (r:ℕ) {d b i:O} (db:d≤b) (bi:b < i) (iB:i < I)
    (levelExact:∀ l < r,∀ m j:O,j < I→m < j→(∀ t < j,w t∈canonicalRange n)→
      MarkDepth (PostMarker l) m j→¬MarkDepth (PostMarker l) (m+1) j→w j=postPeriodCap (k j) (l+1)+w m)
    (lowerExact:∀ m < d,∀ j < I,m < j→(∀ t < j,w t∈canonicalRange n)→
      MarkDepth (PostMarker r) m j→¬MarkDepth (PostMarker r) (m+1) j→w j=postPeriodCap (k j) (r+1)+w m)
    (earlier:∀ j < i,w j∈canonicalRange n)
    (gap:∀ j,b < j→j < i→¬MarkDepth (PostMarker r) d j)
    {q p:ℕ} {D:PosDemand n q} {E:PosDemand n p}
    (hD:IsPosMinOf R n q D (w b)) (hE:IsPosMinOf R n p E (w d)) :
    ∀ t x z, (∃ j < i,t≤w j) → ¬ PostGlued R n q p D E (r+1) x z t := by
  have one:1≤n:=by omega
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have hC:=coreBoundN_add_indecomp one
  have L1:=rowsN_laws1 hR one
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro x z ex T
    obtain ⟨j,⟨ji,zj⟩,jmin⟩:∃ j,(j < i∧t≤w j)∧∀ a < j,¬(a < i∧t≤w a):=by
      let J:Set O:={j|j < i∧t≤w j}
      have ne:J.Nonempty:=by obtain ⟨j,a,b⟩:=ex;exact ⟨j,a,b⟩
      exact ⟨sInf J,csInf_mem ne,fun a ha m=>(notMem_of_lt_csInf' ha) m⟩
    have before:∀ a < j,w a < t:=fun a aj=>lt_of_not_ge (fun h=>jmin a aj ⟨aj.trans ji,h⟩)
    have jB:=ji.trans iB
    have R1:=T.2.2
    have xz:=T.bounds.1
    have zt:=T.bounds.2
    obtain ⟨y,c,xy,yc,two,oneP⟩:=T.1.p3
    obtain ⟨u,sat,x0,uz⟩:=T.1.first_demand
    have bj:b < j:=by
      by_contra! le
      refine ((hD.2 u sat).trans_lt (uz.trans_le zt)).not_ge (zj.trans ?_)
      rcases le.lt_or_eq with l|rfl
      · exact (lhB_strictMono l (bi.trans iB)).le
      · exact le_rfl
    obtain ⟨γ,α,ej,pj⟩:=exists_add_opow_last j (zero_le.trans_lt bj)
    have γj:γ≤j:=by rw [ej];exact le_self_add
    have pB:=pj.trans_lt jB
    rcases lt_or_ge γ (ω^α) with l|l
    · have jp:j=ω^α:=by rw [ej];exact Ordinal.add_of_omega0_opow_le (by simpa using l) le_rfl
      by_cases eps:ω^j=j
      · -- At isolated epsilon roofs every continued nested pair shifts back.
        have lim:=eps_limit eps
        have zK:k j≤t:=by
          rw [←iSup_lhB_eq_kappaB_limit hR one lim jB]
          exact ciSup_le' fun a=>(before a.1 a.2).le
        have Kx:k j≤x:=by
          by_contra! low
          exact (kappaB_spec hR one jB).1 x low (L1.between R1 low.le zK)
        have prev:∀ t < j,w t∈canonicalRange n:=fun t tj=>earlier t (tj.trans ji)
        let span:=PostGlued.as_span (q:=q) (p:=p) (D:=D) (E:=E) hR hn (r+1)
        have rescue:∃ x' z' t',t'< k j∧PostGlued R n q p D E (r+1) x' z' t' := by
          by_cases fix:ε_ j=j
          · by_cases common:CommonMarker j
            · by_cases fixed:veblen ω j=j
              · by_cases mark:PostMarker r j
                · obtain ⟨m,md,Hm,Nm⟩:=markDepth_below mark (gap j bj ji)
                  have mj:m < j:=md.trans_le db |>.trans bj
                  have formula:w j=postPeriodCap (k j) (r+1)+w m:=lowerExact m md j jB mj prev Hm Nm
                  exact post_next_inside hn r jB prev mark le_rfl (lhB_lt_kappaB_of_lt hR one mj jB)
                    (Or.inr (lhB_strictMono md (db.trans_lt (bi.trans iB)))) hE T (zj.trans_eq formula)
                · obtain ⟨l,lr,lmark,lno⟩:=postMarker_failure fixed mark
                  have NS:¬MarkDepth (PostMarker l) j j:=fun hh=>lno (postMarker_self.1 hh)
                  obtain ⟨m,mj,Hm,Nm⟩:=markDepth_below lmark NS
                  have formula:w j=postPeriodCap (k j) (l+1)+w m:=levelExact l lr m j jB mj prev Hm Nm
                  exact post_next_inside hn l jB prev lmark (by omega) (lhB_lt_kappaB_of_lt hR one mj jB)
                    (Or.inl (by omega)) hE T (zj.trans_eq formula)
              · have NS:¬MarkDepth CommonMarker j j:=fun hh=>fixed (commonMarker_self.1 hh)
                obtain ⟨m,mj,Hm,Nm⟩:=markDepth_below common NS
                have formula:w j=limitCap (k j)+w m:=(common_depth_exact hn m mj jB prev Hm Nm).1
                exact (limit_periods_of_common_fixed hn jB prev common).post_inside (by omega) (lhB_lt_kappaB_of_lt hR one mj jB) hE T (zj.trans_eq formula)
            · obtain ⟨r',fail⟩:∃ r',¬FiniteMarker r' j:=not_forall.mp common
              obtain ⟨l,lr,lmark,lno⟩:=finiteMarker_failure fix fail
              have NS:¬MarkDepth (FiniteMarker l) j j:=fun hh=>lno (finiteMarker_self.1 hh)
              obtain ⟨m,mj,Hm,Nm⟩:=markDepth_below lmark NS
              have formula:w j=finitePeriod (k j) (l+1)+w m:=(finite_stage_depth_exact hn l m mj jB prev Hm Nm).1
              have geom:∀ a≤l,ForkPeriod R n (k j) (w j) (finitePeriod (k j) a) (a+1):=
                fun a ha=>finite_period_supply hn a j jB prev (finiteMarker_down ha lmark)
              obtain ⟨x',t',tl,⟨z',U⟩⟩:=span.finite_next_inside l geom (lhB_lt_kappaB_of_lt hR one mj jB)
                (show ∃ z,PostGlued R n q p D E (r+1) x z t from ⟨z,T⟩) (zj.trans_eq formula)
              exact ⟨x',z',t',tl,U⟩
          · have notSelf:¬TransDepth j j:=fun h=>fix (self_depth_epsilon_fixed h)
            obtain ⟨m,mj,Hm,Nm⟩:=transDepth_below eps notSelf
            have formula:w j=k j*ω+k j+w m:=(transDepth_roof_exact hn m mj jB prev Hm Nm).1
            obtain ⟨x',t',tl,⟨z',U⟩⟩:=span.base_inside (epsilon_base hn jB eps prev)
              (lhB_lt_kappaB_of_lt hR one mj jB)
              (show ∃ z,PostGlued R n q p D E (r+1) x z t from ⟨z,T⟩) Kx (zj.trans_eq formula)
            exact ⟨x',z',t',tl,U⟩
        obtain ⟨x',z',t',tl,T'⟩:=rescue
        have tsmall:t'< t:=tl.trans_le zK
        rw [←iSup_lhB_eq_kappaB_limit hR one lim jB] at tl
        obtain ⟨a,ha⟩:=Ordinal.lt_iSup_iff.mp tl
        exact ih t' tsmall x' z' ⟨a.1,a.2.trans ji,ha.le⟩ T'
      have αj:α < j:=by
        refine lt_of_le_of_ne (by rw [jp];exact Ordinal.right_le_opow _ Ordinal.one_lt_omega0) fun e=>?_
        exact eps (by rw [←e] at jp ⊢;exact jp.symm)
      have recu:=secondRecurrenceN_of_mem_canonicalRange_below hn α (by rwa [←jp]) (fun t ht=>earlier t (ht.trans_lt (αj.trans ji)))
      rw [←jp] at recu
      have zK:k j≤t:=by
        rcases eq_zero_or_pos α with rfl|α0
        · have j1:j=1:=by simpa using jp
          have k0:w 0=0:=lhB_zero hR one hC.1
          have k1:k j≤1:=by
            have spec:=kappaB_spec hR one jB
            by_contra! c
            have w1:HardWall R 1:=by
              have h:=add_one_mem_posMinSet hR one (zero_mem_posMinSet hR one)
              rw [zero_add] at h
              exact signedMinSet_subset_hardWall hR one (posMinSet_subset_signedMinSet R n h)
            have l1:1 < w j:=c.trans_le (L1.le spec.2.1)
            obtain ⟨a,aB,ea⟩:=exists_index_of_mem_wallsBelow (rows:=R) (B:=C) ⟨l1.trans (lhB_lt_B jB),w1⟩
            have aj:a < j:=by
              by_contra! no
              rcases no.lt_or_eq with h|rfl
              · exact (lhB_strictMono h aB).not_gt (ea ▸ l1)
              · exact l1.ne ea.symm
            have az:a=0:=Order.lt_one_iff.1 (j1 ▸ aj)
            rw [az,k0] at ea;exact zero_ne_one ea
          exact k1.trans (Order.one_le_iff_pos.2 (zero_le.trans_lt (xz.trans_le zt)))
        · have lim:Order.IsSuccLimit j:=by rw [jp];exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 α0.ne'
          rw [←iSup_lhB_eq_kappaB_limit hR one lim jB]
          exact ciSup_le' fun a=>(before a.1 a.2).le
      have spec:Min1 (R 1) (k j):=(kappaB_spec hR one jB).1
      have xK:k j < x:=by
        rcases lt_trichotomy x (k j) with low|eq|high
        · exact False.elim (spec x low (L1.between R1 low.le zK))
        · exact False.elim (not_min1_of_rowTwo hR hn xy two (eq ▸ spec))
        · exact high
      have small:t-k j≤w α:=by
        rw [←Ordinal.add_sub_cancel_of_le zK,recu] at zj
        exact (add_le_add_iff_left _).1 zj
      have zlt:t-k j < t:=small.trans_lt ((lhB_lt_kappaB_of_lt hR one αj jB).trans_le zK)
      exact ih _ zlt _ _ ⟨α,αj.trans ji,small⟩ (PostGlued.shift_min hR hn T spec xK)
    · have p0:0 < ω^α:=Ordinal.opow_pos α Ordinal.omega0_pos
      have γl:γ < j:=by
        conv_rhs => rw [ej]
        exact lt_add_of_pos_right _ p0
      have γB:=γl.trans jB
      have wall:=lhB_wall γB
      have γz:=before γ γl
      have γx:w γ < x:=by by_contra! no;exact wall x no t γz R1
      have e:=lhB_add hR hn hC γB pB
      have small:t-w γ≤w (ω^α):=by
        rw [ej,e,←Ordinal.add_sub_cancel_of_le γz.le] at zj
        exact (add_le_add_iff_left _).1 zj
      have le:w (ω^α)≤w γ:=by
        rcases l.lt_or_eq with h|h
        · exact (lhB_strictMono h γB).le
        · rw [h]
      exact ih _ ((small.trans le).trans_lt γz) _ _ ⟨ω^α,pj.trans_lt ji,small⟩ (PostGlued.shift_wall hR hn T wall γx.le)

#print axioms no_post_glued
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
