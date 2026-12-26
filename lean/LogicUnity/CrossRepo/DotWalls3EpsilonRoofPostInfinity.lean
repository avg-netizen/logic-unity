import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondBuilder
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H Q:O}
/-- All finite post-P3 tails at one root give the next
limit peak, independent of the source of the templates. -/
structure PostInfinity (R:Rows) (n:ℕ) (L H Q:O):Prop where
  all:∀ m:ℕ,PostGeometry R n L H Q m
noncomputable def secondWidth (L:O):O:=L*ω+1+L*ω

namespace PostInfinity
local notation "N" => Q+secondWidth L
local notation "C0" => Q+postWidth L 0
theorem peak (B:PostInfinity R n L H Q):InfiniteFork R n L H Q:=(B.all 0).peak
theorem base (B:PostInfinity R n L H Q):Base R n L:=B.peak.base
theorem cap_lt (B:PostInfinity R n L H Q) (m:ℕ):Q+postWidth L m < N:=by
  unfold postWidth secondWidth
  exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ B.base.pos).2 (natCast_lt_omega0 m)))
theorem cap_mono (B:PostInfinity R n L H Q):StrictMono (fun m:ℕ=>Q+postWidth L m):=by
  intro a b ab
  exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ B.base.pos).2 (by exact_mod_cast ab)))
theorem C0_lt (B:PostInfinity R n L H Q):C0 < N:=B.cap_lt 0
theorem Q_lt (B:PostInfinity R n L H Q):Q < N:=le_self_add.trans_lt B.C0_lt
theorem N_limit (B:PostInfinity R n L H Q):Order.IsSuccLimit N:=by
  unfold secondWidth
  rw [←add_assoc]
  exact (isNormal_add_right _).map_isSuccLimit ((isNormal_mul_right B.base.pos).map_isSuccLimit isSuccLimit_omega0)
theorem cap_cofinal (B:PostInfinity R n L H Q) {x:O} (h:x < N):∃ m:ℕ,0 < m∧x < Q+postWidth L m:=by
  rcases lt_or_ge x C0 with low|high
  · exact ⟨1,by decide,low.trans_le (B.cap_mono.monotone (by omega))⟩
  obtain ⟨a,rfl⟩:=exists_add_of_le high
  have al:a < L*ω:=(add_lt_add_iff_left C0).1 (by simpa [secondWidth,postWidth,add_assoc] using h)
  obtain ⟨m,hm⟩:=lt_mul_nat al
  refine ⟨m,?_,?_⟩
  · by_contra! no
    have e:m=0:=by omega
    simpa [e] using hm
  · simpa [postWidth,add_assoc] using (add_lt_add_iff_left C0).2 hm
theorem N_rowTwo (B:PostInfinity R n L H Q):R 2 Q N:=by
  apply R3FirstLaws.rowTwo_closed B.base.hR B.base.n1 B.base.hn B.Q_lt B.N_limit
  intro x hx
  obtain ⟨m,mp,hm⟩:=B.cap_cofinal hx
  exact ⟨_,hm,B.cap_lt m,(B.all m).targets m mp le_rfl⟩
theorem NH (B:PostInfinity R n L H Q):N≤H:=
  (B.peak.builder 0).Qbound (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.N_rowTwo)

theorem after_targets (B:PostInfinity R n L H Q) {y:O} (ay:C0 < y) (yn:y < N)
    (rel:R 2 Q y):∃ k:ℕ,0 < k∧y=Q+postWidth L k:=by
  obtain ⟨m,mp,hm⟩:=B.cap_cofinal yn
  obtain ⟨k,kp,km,eq⟩:=(B.all m).after_targets ay hm.le rel
  exact ⟨k,kp,eq⟩
theorem cap_dead (B:PostInfinity R n L H Q) (m:ℕ) {y:O} (hy:Q+postWidth L m < y):
    ¬R 1 (Q+postWidth L m) y:=by
  have hp:0<postWidth L m:=by unfold postWidth;exact (zero_le.trans_lt (lt_add_one (L*ω))).trans_le le_self_add
  exact ((B.all m).stems m le_rfl).outside _ (lt_add_of_pos_right _ hp) le_rfl _ hy

theorem inner_dead (B:PostInfinity R n L H Q) {x y:O} (qx:Q < x) (xn:x < N) (ny:N≤y):¬R 1 x y:=by
  obtain ⟨m,mp,hm⟩:=B.cap_cofinal xn
  exact ((B.all m).stems m le_rfl).outside x qx hm.le y ((B.cap_lt m).trans_le ny)

theorem N_unique (B:PostInfinity R n L H Q) {x:O} (h:x < N):R 2 x N↔x=Q:=by
  constructor
  · intro T
    rcases lt_trichotomy x Q with low|eq|high
    · exact False.elim (B.peak.incoming x low _ B.Q_lt.le T)
    · exact eq
    · exact False.elim (B.inner_dead high h le_rfl (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn T))
  · rintro rfl;exact B.N_rowTwo

theorem N_succ (B:PostInfinity R n L H Q):R 1 N (N+1):=by
  classical
  apply (rows1_iff_isoReflects B.base.hR B.base.n1 le_self_add).mpr
  intro X Y xN yN
  have allX:∃ m:ℕ,∀ x∈X,x < Q+postWidth L m:=by
    induction X using Finset.induction_on with
    | empty=>exact ⟨0,by simp⟩
    | @insert a X _ ih=>
      obtain ⟨m,hm⟩:=ih (fun t ht=>xN t (Finset.mem_insert_of_mem ht))
      obtain ⟨k,kp,hk⟩:=B.cap_cofinal (xN a (Finset.mem_insert_self _ _))
      refine ⟨max m k,fun t ht=>?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hk.trans_le (B.cap_mono.monotone (le_max_right _ _))
      · exact (hm t ht).trans_le (B.cap_mono.monotone (le_max_left _ _))
  obtain ⟨m,hm⟩:=allX
  let T:=Q+postWidth L (m+1)
  have mT:Q+postWidth L m < T:=B.cap_mono (Nat.lt_succ_self m)
  let f (x:O):=if x < N then x else T
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xN x hx)
  have yf:∀ y∈Y,f y=T:=fun y hy=>if_neg (yN y hy).1.not_gt
  have ye:∀ y∈Y,y=N:=fun y hy=>le_antisymm (Order.lt_add_one_iff.mp (yN y hy).2) (yN y hy).1
  refine ⟨f,iso_of_pairs B.base.hR ?_,xf,fun y hy=>yf y hy ▸ B.cap_lt (m+1)⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xf _ hx,xf _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xf _ hx,yf _ hy,ye _ hy]
      refine ⟨(hm _ hx).trans mT,fun j j1 jn=>?_⟩
      rcases lt_trichotomy x Q with low|eq|high
      · exact CrossProfile.all (H':=H) B.base.hR B.base.hn B.peak.profile B.peak.profile low low le_self_add B.Q_lt.le ((B.cap_lt _).le.trans B.NH) B.NH j1 jn
      · subst x
        have rel: R 2 Q T:=(B.all (m+1)).targets _ (by omega) le_rfl
        rcases j1.eq_or_lt with rfl|jr
        · exact iff_of_true (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn rel)
            (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.N_rowTwo)
        rcases (show 2≤j by omega).eq_or_lt with rfl|j3
        · exact iff_of_true rel B.N_rowTwo
        · exact iff_of_false ((B.peak.builder 0).no3 (by omega) jn ((hm Q hx).trans mT)) ((B.peak.builder 0).no3 (by omega) jn B.Q_lt)
      · exact iff_of_false (fun rel=>((B.all m).stems m le_rfl).outside _ high (hm _ hx).le _ mT
          (rowsN_mono B.base.hR le_rfl j1 jn rel))
          (fun rel=>B.inner_dead high (xN _ hx) le_rfl (rowsN_mono B.base.hR le_rfl j1 jn rel))
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yN x hx).1.trans_lt xy).not_gt (xN y hy))
    · exact False.elim (xy.ne ((ye x hx).trans (ye y hy).symm))

theorem N_sharp (B:PostInfinity R n L H Q) {z:O} (hz:N+1 < z):¬R 1 N z:=by
  classical
  intro rel
  obtain ⟨f,iso,fix,small⟩:=(rows1_iff_isoReflects B.base.hR B.base.n1 (le_self_add.trans hz.le)).mp rel {Q,C0} {N,N+1}
    (fun x hx=>by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact B.Q_lt
      rw [Finset.mem_singleton.mp hx];exact B.C0_lt)
    (fun x hx=>by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨le_rfl,(lt_add_one _).trans hz⟩
      rw [Finset.mem_singleton.mp hx];exact ⟨le_self_add,hz⟩)
  have qmem:Q∈({Q,C0}:Finset O)∪{N,N+1}:=Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have cmem:C0∈({Q,C0}:Finset O)∪{N,N+1}:=Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have nmem:N∈({Q,C0}:Finset O)∪{N,N+1}:=Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have smem:N+1∈({Q,C0}:Finset O)∪{N,N+1}:=Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have qfix:=fix Q (Finset.mem_insert_self _ _)
  have cfix:=fix C0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ns:f N < N:=small _ (Finset.mem_insert_self _ _)
  have cn:C0 < f N:=by simpa only [cfix] using iso.1 cmem nmem B.C0_lt
  have nv:f N < f (N+1):=iso.1 nmem smem (lt_add_one _)
  have r2:R 2 Q (f N):=by simpa only [qfix] using (iso.2 _ qmem _ nmem 2 (by decide) B.base.hn).2 B.N_rowTwo
  have r1:R 1 (f N) (f (N+1)):=(iso.2 _ nmem _ smem 1 le_rfl B.base.n1).2 B.N_succ
  obtain ⟨k,kp,e⟩:=B.after_targets cn ns r2
  exact B.cap_dead k (e ▸ nv) (e ▸ r1)

#print axioms N_rowTwo
#print axioms N_succ
#print axioms N_sharp
end PostInfinity
theorem SecondPeriods.infinity (B:SecondPeriods R n L H):PostInfinity R n L H (secondRoot L):=⟨B.post_geometry⟩
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
