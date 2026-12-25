import LogicUnity.CrossRepo.DotWalls3EpsilonRoofLimitSites
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H s:O}
namespace LimitPeriods
theorem reflect_tail (B:LimitPeriods R n L H) (sL:s < L)
    (reach:R 1 (limitRoot L) (limitCap L+s))
    (cof:∀ b < L,∃ K J,b < K∧LimitPeriods R n K J∧s < K∧
      R 1 (limitRoot K) (limitCap K+s)∧limitCap K+s < L):
    R 1 (limitRoot L) (limitCap L+s+1):=by
  classical
  let Q:=limitRoot L
  let Cap:=limitCap L
  have Hbound:Cap+s≤H:=(B.builder 0).Qbound reach
  apply (rows1_iff_isoReflects B.base.hR B.base.n1
    (B.Q_lt_M.le.trans (le_self_add.trans (le_self_add.trans le_self_add)))).mpr
  intro X Y xQ yQ
  have allX:∃ k:ℕ,∀ x∈X,x < finitePeriod L k:=by
    induction X using Finset.induction_on with
    | empty=>exact ⟨0,by simp⟩
    | @insert a X _ ih=>
      obtain ⟨k,hk⟩:=ih (fun t ht=>xQ t (Finset.mem_insert_of_mem ht))
      obtain ⟨j,hj⟩:=B.cofinal (xQ a (Finset.mem_insert_self _ _))
      refine ⟨max k j,fun t ht=>?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hj.trans_le (B.strictMono.monotone (le_max_right _ _))
      · exact (hk t ht).trans_le (B.strictMono.monotone (le_max_left _ _))
  obtain ⟨k,hk⟩:=allX
  let P:=finitePeriod L k
  have Period:Period R n L H P:=(B.all k).period
  have code_exists:∀ y∈Y,∃ u:LimitSite,LimitSite.fits L s u∧LimitSite.point L u=y:=
    fun y hy=>LimitSite.site_of_point B (yQ y hy).1 (Order.lt_add_one_iff.mp (yQ y hy).2)
  let code (y:O):LimitSite:=if h:y∈Y then Classical.choose (code_exists y h) else .peak
  have fit:∀ y∈Y,LimitSite.fits L s (code y):=by
    intro y hy
    simp only [code,dif_pos hy];exact (Classical.choose_spec (code_exists y hy)).1
  have ev:∀ y∈Y,LimitSite.point L (code y)=y:=by
    intro y hy
    simp only [code,dif_pos hy];exact (Classical.choose_spec (code_exists y hy)).2
  let S:=insert 0 (Y.image fun y=>LimitSite.offset (code y))
  have SL:∀ t∈S,t < L:=by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact B.base.pos
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ht
    exact LimitSite.offset_lt B sL (fit y hy)
  have sne:S.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨K,J,bK,D,sK,reK,capK⟩:=cof (S.max' sne) (SL _ (Finset.max'_mem _ sne))
  have fitK:∀ y∈Y,LimitSite.fits K s (code y):=fun y hy=>LimitSite.fit_transfer (fit y hy)
    ((Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))).trans_lt bK)
  have pointK:∀ y∈Y,LimitSite.point K (code y)< L:=fun y hy=>(LimitSite.upper D (fitK y hy)).trans_lt capK
  let f (x:O):=if x < Q then x else P+LimitSite.point K (code x)
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xQ x hx)
  have yf:∀ y∈Y,f y=P+LimitSite.point K (code y):=fun y hy=>if_neg (yQ y hy).1.not_gt
  have fQ:∀ y∈Y,f y < Q:=by
    intro y hy;rw [yf y hy];exact B.add_lt (B.period_lt k) ((pointK y hy).trans B.LQ)
  have fp:∀ y∈Y,P < f y:=by
    intro y hy;rw [yf y hy];exact lt_add_of_pos_right _ (D.pos.trans_le (LimitSite.lower D _))
  have yH:∀ y∈Y,y≤H:=fun y hy=>(Order.lt_add_one_iff.mp (yQ y hy).2).trans Hbound
  refine ⟨f,iso_of_pairs B.base.hR ?_,xf,fQ⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xf _ hx,xf _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xf _ hx]
      refine ⟨(hk _ hx).trans (fp _ hy),fun j j1 jn=>?_⟩
      rcases j1.eq_or_lt with rfl|jr
      · have equiv: R 1 x (f y)↔R 1 x H:=
          ⟨fun rel=>Period.reaches x (hk _ hx) ((rowsN_laws1 B.base.hR B.base.n1).between rel (hk _ hx).le (fp _ hy).le),
           fun rel=>(rowsN_laws1 B.base.hR B.base.n1).between rel ((hk _ hx).trans (fp _ hy)).le ((fQ _ hy).le.trans B.QH)⟩
        exact equiv.trans (B.profile.one _ (xQ _ hx) _ (yQ _ hy).1 (yH _ hy)).symm
      · have no:¬R 2 x (f y):=by
          intro T
          have py:=fp y hy
          have ey:P+(f y-P)=f y:=Ordinal.add_sub_cancel_of_le py.le
          exact Period.cut (f y-P+1) x (hk x hx).le _ py (by rw [←add_assoc,ey];exact lt_add_one _) T
        exact iff_of_false (fun T=>no (rowsN_mono B.base.hR (by decide) (by omega) jn T))
          (fun T=>B.incoming x (xQ _ hx) y (yQ _ hy).1 (rowsN_mono B.base.hR (by decide) (by omega) jn T))
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yQ x hx).1.trans_lt xy).not_gt (xQ y hy))
    · rw [yf _ hx,yf _ hy]
      have h:LimitSite.point L (code x)< LimitSite.point L (code y):=by rwa [ev x hx,ev y hy]
      obtain ⟨lt,cmp⟩:=LimitSite.compare B D reach reK (fit x hx) (fit y hy) (fitK x hx) (fitK y hy) h
      exact ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>(Period.shift _ _ lt.le j j1 jn).trans (by simpa only [ev x hx,ev y hy] using cmp j j1 jn)⟩

#print axioms reflect_tail
end LimitPeriods
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
