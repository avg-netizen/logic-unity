import LogicUnity.CrossRepo.DotWalls3EpsilonRoofLimitBuilder
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
noncomputable def limitTarget (L:O):O:=limitRoot L+L*ω
namespace LimitPeriods
local notation "Q" => limitRoot L
local notation "M" => limitTarget L
theorem Q_lt_M (B:LimitPeriods R n L H):Q < M:=lt_add_of_pos_right _ (mul_pos B.base.pos omega0_pos)
theorem M_limit (B:LimitPeriods R n L H):Order.IsSuccLimit M:=by
  exact (isNormal_add_right Q).map_isSuccLimit ((isNormal_mul_right B.base.pos).map_isSuccLimit isSuccLimit_omega0)
theorem cap_lt (B:LimitPeriods R n L H) (m:ℕ):Q+L*(m:O)< M:=
  (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ B.base.pos).2 (natCast_lt_omega0 m))
theorem cap_cofinal (B:LimitPeriods R n L H) {x:O} (h:x < M):∃ m:ℕ,0 < m∧x < Q+L*(m:O):=by
  rcases lt_or_ge x Q with low|high
  · exact ⟨1,by decide,low.trans_le le_self_add⟩
  obtain ⟨a,rfl⟩:=exists_add_of_le high
  have al:a < L*ω:=(add_lt_add_iff_left _).1 h
  obtain ⟨m,hm⟩:=lt_mul_nat al
  refine ⟨m,?_ ,(add_lt_add_iff_left _).2 hm⟩
  by_contra! no
  have e:m=0:=by omega
  simpa [e] using hm
theorem M_rowTwo (B:LimitPeriods R n L H):R 2 Q M:=by
  apply R3FirstLaws.rowTwo_closed B.base.hR B.base.n1 B.base.hn (B.Q_lt_M) B.M_limit
  intro x hx
  obtain ⟨m,mp,hm⟩:=B.cap_cofinal hx
  exact ⟨Q+L*(m:O),hm,B.cap_lt m,B.all_targets m mp⟩
theorem MH (B:LimitPeriods R n L H):M≤H:=(B.builder 0).Qbound (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.M_rowTwo)

theorem cap_dead (B:LimitPeriods R n L H) {m:ℕ} (mp:0 < m) {y:O} (hy:Q+L*(m:O)< y):
    ¬R 1 (Q+L*(m:O)) y:=by
  intro T
  exact (B.all_frames m).stop m mp le_rfl ((rowsN_laws1 B.base.hR B.base.n1).between T le_self_add (Order.add_one_le_of_lt hy))

theorem inner_dead (B:LimitPeriods R n L H) {x y:O} (qx:Q < x) (xm:x < M) (my:M≤y):¬R 1 x y:=by
  intro T
  obtain ⟨m,mp,hm⟩:=B.cap_cofinal xm
  exact (B.builder m).closed_inner_no_reach (B.all_frames m) qx hm
    ((rowsN_laws1 B.base.hR B.base.n1).between T hm.le ((B.cap_lt m).le.trans my))

theorem target_unique (B:LimitPeriods R n L H) {m:ℕ} (mp:0 < m)
    {x:O} (h:x < Q+L*(m:O)):R 2 x (Q+L*(m:O))↔x=Q:=by
  constructor
  · intro T
    rcases lt_trichotomy x Q with low|eq|high
    · exact False.elim (B.incoming x low _ le_self_add T)
    · exact eq
    · exact False.elim ((B.builder m).closed_inner_no_reach (B.all_frames m) high h
        (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn T))
  · rintro rfl;exact B.all_targets m mp

theorem M_unique (B:LimitPeriods R n L H) {x:O} (h:x < M):R 2 x M↔x=Q:=by
  constructor
  · intro T
    rcases lt_trichotomy x Q with low|eq|high
    · exact False.elim (B.incoming x low _ B.Q_lt_M.le T)
    · exact eq
    · exact False.elim (B.inner_dead high h le_rfl (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn T))
  · rintro rfl;exact B.M_rowTwo

theorem M_succ (B:LimitPeriods R n L H):R 1 M (M+1):=by
  classical
  apply (rows1_iff_isoReflects B.base.hR B.base.n1 le_self_add).mpr
  intro X Y xM yM
  have allX:∃ m:ℕ,0 < m∧∀ x∈X,x < Q+L*(m:O):=by
    induction X using Finset.induction_on with
    | empty=>exact ⟨1,by decide,by simp⟩
    | @insert a X _ ih=>
      obtain ⟨m,mp,hm⟩:=ih (fun t ht=>xM t (Finset.mem_insert_of_mem ht))
      obtain ⟨k,kp,hk⟩:=B.cap_cofinal (xM a (Finset.mem_insert_self _ _))
      refine ⟨max m k,mp.trans_le (le_max_left _ _),fun t ht=>?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hk.trans_le ((add_le_add_iff_left _).2 (mul_le_mul_right (by exact_mod_cast le_max_right m k) L))
      · exact (hm t ht).trans_le ((add_le_add_iff_left _).2 (mul_le_mul_right (by exact_mod_cast le_max_left m k) L))
  obtain ⟨m,mp,hm⟩:=allX
  let P:=Q+L*(m:O)
  let f (x:O):=if x < M then x else P
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xM x hx)
  have yf:∀ y∈Y,f y=P:=fun y hy=>if_neg (yM y hy).1.not_gt
  have ye:∀ y∈Y,y=M:=fun y hy=>le_antisymm (Order.lt_add_one_iff.mp (yM y hy).2) (yM y hy).1
  refine ⟨f,iso_of_pairs B.base.hR ?_,xf,fun y hy=>yf y hy ▸ B.cap_lt m⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xf _ hx,xf _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xf _ hx,yf _ hy,ye _ hy]
      refine ⟨hm _ hx,fun j j1 jn=>?_⟩
      rcases lt_trichotomy x Q with low|eq|high
      · exact CrossProfile.all (H':=H) B.base.hR B.base.hn B.profile B.profile low low le_self_add B.Q_lt_M.le
          ((B.cap_lt m).le.trans B.MH) B.MH j1 jn
      · subst x
        rcases j1.eq_or_lt with rfl|jr
        · exact iff_of_true (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn (B.all_targets m mp))
            (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.M_rowTwo)
        rcases (show 2≤j by omega).eq_or_lt with rfl|j3
        · exact iff_of_true (B.all_targets m mp) B.M_rowTwo
        · exact iff_of_false ((B.builder m).no3 (by omega) jn (by exact (hm Q hx))) ((B.builder m).no3 (by omega) jn B.Q_lt_M)
      · exact iff_of_false (fun T=>(B.builder m).closed_inner_no_reach (B.all_frames m) high (hm _ hx)
            (rowsN_mono B.base.hR le_rfl j1 jn T))
          (fun T=>B.inner_dead high (xM x hx) le_rfl (rowsN_mono B.base.hR le_rfl j1 jn T))
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yM x hx).1.trans_lt xy).not_gt (xM y hy))
    · exact False.elim (xy.ne ((ye x hx).trans (ye y hy).symm))

theorem M_sharp (B:LimitPeriods R n L H) {z:O} (hz:M+1 < z):¬R 1 M z:=by
  classical
  intro T
  obtain ⟨f,iso,fix,small⟩:=(rows1_iff_isoReflects B.base.hR B.base.n1 (le_self_add.trans hz.le)).mp T {Q} {M,M+1}
    (fun x hx=>by rw [Finset.mem_singleton.mp hx];exact B.Q_lt_M)
    (fun x hx=>by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨le_rfl,(lt_add_one _).trans hz⟩
      rw [Finset.mem_singleton.mp hx]
      exact ⟨le_self_add,hz⟩)
  have qmem:Q∈({Q}:Finset O)∪{M,M+1}:=Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have mmem:M∈({Q}:Finset O)∪{M,M+1}:=Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have smem:M+1∈({Q}:Finset O)∪{M,M+1}:=Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have qfix:=fix Q (Finset.mem_singleton_self _)
  have ms: f M < M:=small _ (Finset.mem_insert_self _ _)
  have qm:Q < f M:=by simpa only [qfix] using iso.1 qmem mmem B.Q_lt_M
  have mv:f M < f (M+1):=iso.1 mmem smem (lt_add_one _)
  have r2:R 2 Q (f M):=by simpa only [qfix] using (iso.2 _ qmem _ mmem 2 (by decide) B.base.hn).2 B.M_rowTwo
  have r1:R 1 (f M) (f (M+1)):=(iso.2 _ mmem _ smem 1 le_rfl B.base.n1).2 B.M_succ
  obtain ⟨a,ea⟩:=exists_add_of_le qm.le
  have ap:0 < a:=by simpa [ea] using qm
  have al:a < L*ω:=(add_lt_add_iff_left _).1 (ea ▸ ms)
  obtain ⟨k,kp,eq⟩:=B.finite_targets_only ap al (ea ▸ r2)
  have e:f M=Q+L*(k:O):=by rw [ea,eq]
  exact B.cap_dead kp (e ▸ mv) (e ▸ r1)

#print axioms M_rowTwo
#print axioms M_unique
#print axioms M_succ
#print axioms M_sharp
end LimitPeriods
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
