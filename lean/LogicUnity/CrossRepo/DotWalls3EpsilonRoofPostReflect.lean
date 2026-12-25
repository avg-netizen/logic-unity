import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostCompare
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open scoped Ordinal
variable {R:Rows} {n r:ℕ} {L H P s:O}
namespace PostPeriod
theorem reflect_tail (B:PostPeriod R n L H P r) (sL:s < L)
    (reach:R 1 (P*ω) (nextCap L P r+s))
    (cof:∀ b < L,∃ K J T,b < K∧PostPeriod R n K J T r∧s < K∧
      R 1 (T*ω) (nextCap K T r+s)∧nextCap K T r+s < L):
    R 1 (P*ω) (nextCap L P r+s+1):=by
  classical
  let Q:=P*ω
  let Cap:=nextCap L P r
  have Hbound:Cap+s≤H:=((B.period.infinite_fork B.ordinary).builder 0).Qbound reach
  apply (rows1_iff_isoReflects B.period.base.hR B.period.base.n1
    (le_self_add.trans (le_self_add.trans le_self_add))).mpr
  intro X Y xQ yQ
  have allX:∃ k:ℕ,∀ x∈X,x < P*(k:O):=by
    induction X using Finset.induction_on with
    | empty=>exact ⟨0,by simp⟩
    | @insert a X _ ih=>
      obtain ⟨k,hk⟩:=ih (fun t ht=>xQ t (Finset.mem_insert_of_mem ht))
      obtain ⟨j,hj⟩:=lt_mul_nat (xQ a (Finset.mem_insert_self _ _))
      refine ⟨max k j,fun t ht=>?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hj.trans_le (mul_le_mul_right (by exact_mod_cast le_max_right k j) P)
      · exact (hk t ht).trans_le (mul_le_mul_right (by exact_mod_cast le_max_left k j) P)
  obtain ⟨k,hk⟩:=allX
  let Z:=P*(k:O)
  have code_exists:∀ y∈Y,∃ u:PostSite,PostSite.fits L (r+1) s u∧PostSite.point Q L u=y:=
    fun y hy=>PostSite.site_of_point B.next_full (yQ y hy).1 (Order.lt_add_one_iff.mp (yQ y hy).2)
  let code (y:O):PostSite:=if h:y∈Y then Classical.choose (code_exists y h) else .peak
  have fit:∀ y∈Y,PostSite.fits L (r+1) s (code y):=by
    intro y hy
    simp only [code,dif_pos hy];exact (Classical.choose_spec (code_exists y hy)).1
  have ev:∀ y∈Y,PostSite.point Q L (code y)=y:=by
    intro y hy
    simp only [code,dif_pos hy];exact (Classical.choose_spec (code_exists y hy)).2
  let S:=insert 0 (Y.image fun y=>PostSite.offset (code y))
  have SL:∀ t∈S,t < L:=by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact B.period.base.pos
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ht
    exact PostSite.offset_lt B.period.base sL (fit y hy)
  have sne:S.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨K,J,T,bK,D,sK,reK,capK⟩:=cof (S.max' sne) (SL _ (Finset.max'_mem _ sne))
  have fitK:∀ y∈Y,PostSite.fits K (r+1) s (code y):=fun y hy=>PostSite.fit_transfer (fit y hy)
    ((Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))).trans_lt bK)
  have pointK:∀ y∈Y,PostSite.point (T*ω) K (code y)< L:=fun y hy=>(PostSite.upper D.next_full (fitK y hy)).trans_lt capK
  let f (x:O):=if x < Q then x else Z+PostSite.point (T*ω) K (code x)
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xQ x hx)
  have yf:∀ y∈Y,f y=Z+PostSite.point (T*ω) K (code y):=fun y hy=>if_neg (yQ y hy).1.not_gt
  have fQ:∀ y∈Y,f y < Q:=by
    intro y hy;rw [yf y hy];exact ((add_lt_add_iff_left _).2 ((pointK y hy).trans_le B.period.LP)).trans_le (by rw [←mul_succ_right P k];exact (B.period.period_lt _).le)
  have fp:∀ y∈Y,Z < f y:=by
    intro y hy;rw [yf y hy];exact lt_add_of_pos_right _ (((D.period.infinite_fork D.ordinary).builder 0).pos.trans_le (PostSite.lower _))
  have yH:∀ y∈Y,y≤H:=fun y hy=>(Order.lt_add_one_iff.mp (yQ y hy).2).trans Hbound
  refine ⟨f,iso_of_pairs B.period.base.hR ?_,xf,fQ⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xf _ hx,xf _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xf _ hx]
      refine ⟨(hk _ hx).trans (fp _ hy),fun j j1 jn=>?_⟩
      rcases j1.eq_or_lt with rfl|jr
      · have equiv: R 1 x (f y)↔R 1 x H:=
          ⟨fun rel=>B.period.cross_mul k x (hk _ hx) _ (fp _ hy) rel,
           fun rel=>(rowsN_laws1 B.period.base.hR B.period.base.n1).between rel ((hk _ hx).trans (fp _ hy)).le ((fQ _ hy).le.trans B.period.omega_bound)⟩
        exact equiv.trans (B.period.omega_profile.one _ (xQ _ hx) _ (yQ _ hy).1 (yH _ hy)).symm
      · have no:¬R 2 x (f y):=B.period.cut_mul k x (hk x hx) _ (fp y hy)
        exact iff_of_false (fun T=>no (rowsN_mono B.period.base.hR (by decide) (by omega) jn T))
          (fun T=>B.period.omega_cut x (xQ _ hx) y (yQ _ hy).1 (rowsN_mono B.period.base.hR (by decide) (by omega) jn T))
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yQ x hx).1.trans_lt xy).not_gt (xQ y hy))
    · rw [yf _ hx,yf _ hy]
      have h:PostSite.point Q L (code x)< PostSite.point Q L (code y):=by rwa [ev x hx,ev y hy]
      obtain ⟨lt,cmp⟩:=PostSite.compare B.next_full D.next_full reach reK (fit x hx) (fit y hy) (fitK x hx) (fitK y hy) h
      have ex:PostSite.point (P*ω) L (code x)=x:=ev x hx
      have ey:PostSite.point (P*ω) L (code y)=y:=ev y hy
      exact ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>(B.period.shift_mul k lt.le j1 jn).trans (by simpa only [ex,ey] using cmp j j1 jn)⟩

#print axioms reflect_tail
end PostPeriod
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
