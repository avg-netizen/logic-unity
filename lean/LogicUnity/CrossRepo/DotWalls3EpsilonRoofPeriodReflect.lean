import LogicUnity.CrossRepo.DotWalls3EpsilonRoofZSelfAbsorb
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open scoped Ordinal
variable {R:Rows} {n r:ℕ} {L H P A:O}
namespace FullAnchor
theorem frame_of_tailreach (hR:presents (·≤n) false R) (hn:2≤n)
    (F:FullAnchor R n L H A r) {s:O} (reach:R 1 A (A+L*(r:O)+s)):
    MultiFrame R n L A r (s+1):=by
  refine ⟨?_,F.closed.targets,fun b bp _ T=>F.only b bp T,F.closed.no3,F.closed.stop,F.closed.shift,?_⟩
  · intro b hb
    have le:b≤L*(r:O)+s:=Order.lt_add_one_iff.mp (by simpa only [add_assoc] using hb)
    exact (rowsN_laws1 hR (by omega)).between reach le_self_add (by simpa only [add_assoc] using (add_le_add_iff_left A).2 le)
  · exact fun a b ab bd guard j j1 jn=>F.tail a b ab guard j j1 jn

theorem point_compare {K A' d:O} (hR:presents (·≤n) false R) (hn:2≤n)
    (B:Base R n L) (C:Base R n K) (F:MultiFrame R n L A r d) (G:MultiFrame R n K A' r d)
    {u v:MultiFrame.Code} (uL:MultiFrame.fits L r d u) (vL:MultiFrame.fits L r d v)
    (uK:MultiFrame.fits K r d u) (vK:MultiFrame.fits K r d v)
    (uv:MultiFrame.point A L u<MultiFrame.point A L v):
    MultiFrame.point A' K u<MultiFrame.point A' K v∧∀ j,1≤j→j≤n→
      (R j (MultiFrame.point A' K u) (MultiFrame.point A' K v)↔R j (MultiFrame.point A L u) (MultiFrame.point A L v)):=by
  have e:MultiFrame.Earlier u v:=(MultiFrame.off_lt_iff B.pos uL vL).1
    ((add_lt_add_iff_left _).1 (by simpa only [MultiFrame.point_eq] using uv))
  refine ⟨?_,fun j j1 jn=>?_⟩
  · rw [MultiFrame.point_eq,MultiFrame.point_eq]
    exact (add_lt_add_iff_left _).2 ((MultiFrame.off_lt_iff C.pos uK vK).2 e)
  · exact (MultiFrame.frame_edge hR hn C.pos C.m G uK vK e j1 jn).trans
      (MultiFrame.frame_edge hR hn B.pos B.m F uL vL e j1 jn).symm
end FullAnchor

namespace ForkPeriod
theorem reflect_tail (B:ForkPeriod R n L H P r) {s:O} (sL:s<L)
    (reach:R 1 (P*ω) (nextCap L P r+s))
    (cof:∀ b<L,∃ K J T,b<K∧ForkPeriod R n K J T r∧s<K∧
      R 1 (T*ω) (nextCap K T r+s)∧nextCap K T r+s<L):
    R 1 (P*ω) (nextCap L P r+s+1):=by
  classical
  let Q:=P*ω
  let Cap:=nextCap L P r
  have F:=B.next_anchor.frame_of_tailreach B.period.base.hR B.period.base.hn reach
  have Hbound:Cap+s≤H:=B.builder.Qbound reach
  apply (rows1_iff_isoReflects B.period.base.hR B.period.base.n1 (le_self_add.trans (le_self_add.trans le_self_add))).mpr
  intro X Y xQ yQ
  have allX:∃ k:ℕ,∀ x∈X,x<P*(k:O):=by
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
  have code_exists:∀ y∈Y,∃ u:MultiFrame.Code,MultiFrame.fits L (r+1) (s+1) u∧MultiFrame.point Q L u=y:=by
    intro y hy
    have eq:=Ordinal.add_sub_cancel_of_le (yQ y hy).1
    have off:y-Q<L*((r+1:ℕ):O)+(s+1):=(add_lt_add_iff_left Q).1 (by
      rw [eq,←add_assoc];simpa only [nextCap,add_assoc] using (yQ y hy).2)
    obtain ⟨u,uf,ue⟩:=MultiFrame.code_of_offset B.period.base.pos off
    exact ⟨u,uf,by rw [MultiFrame.point_eq,ue,eq]⟩
  let code (y:O):MultiFrame.Code:=if h:y∈Y then Classical.choose (code_exists y h) else (0,0)
  have fit:∀ y∈Y,MultiFrame.fits L (r+1) (s+1) (code y):=by
    intro y hy
    simp only [code,dif_pos hy];exact (Classical.choose_spec (code_exists y hy)).1
  have ev:∀ y∈Y,MultiFrame.point Q L (code y)=y:=by
    intro y hy
    simp only [code,dif_pos hy];exact (Classical.choose_spec (code_exists y hy)).2
  let S:=insert 0 (Y.image fun y=>(code y).2)
  have SL:∀ t∈S,t<L:=by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact B.period.base.pos
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ht
    have fy:=fit y hy
    rcases fy.1.lt_or_eq with low|eq
    · exact fy.2.1 low
    · exact (Order.lt_add_one_iff.mp (fy.2.2 eq)).trans_lt sL
  have sne:S.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨K,J,T,bK,D,sK,reK,capK⟩:=cof (S.max' sne) (SL _ (Finset.max'_mem _ sne))
  have G:=D.next_anchor.frame_of_tailreach D.period.base.hR D.period.base.hn reK
  have fitK:∀ y∈Y,MultiFrame.fits K (r+1) (s+1) (code y):=by
    intro y hy
    have f:=fit y hy
    exact ⟨f.1,fun _=>(Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))).trans_lt bK,f.2.2⟩
  have pointK:∀ y∈Y,MultiFrame.point (T*ω) K (code y)<L:=by
    intro y hy
    have off:=MultiFrame.off_upper (fitK y hy)
    have le:(MultiFrame.off K (code y))≤K*((r+1:ℕ):O)+s:=Order.lt_add_one_iff.mp (by simpa only [add_assoc] using off)
    exact (by rw [MultiFrame.point_eq];exact ((add_le_add_iff_left _).2 le).trans_eq (add_assoc _ _ _).symm :
      MultiFrame.point (T*ω) K (code y)≤nextCap K T r+s) |>.trans_lt capK
  let f (x:O):=if x<Q then x else Z+MultiFrame.point (T*ω) K (code x)
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xQ x hx)
  have yf:∀ y∈Y,f y=Z+MultiFrame.point (T*ω) K (code y):=fun y hy=>if_neg (yQ y hy).1.not_gt
  have fQ:∀ y∈Y,f y<Q:=by
    intro y hy
    rw [yf y hy]
    have small:MultiFrame.point (T*ω) K (code y)<P:=(pointK y hy).trans_le B.period.LP
    exact ((add_lt_add_iff_left _).2 small).trans_le (by rw [←mul_succ_right P k];exact (B.period.period_lt _).le)
  have fZ:∀ y∈Y,Z<f y:=by
    intro y hy
    rw [yf y hy]
    exact lt_add_of_pos_right _ (D.builder.pos.trans_le (le_self_add.trans le_self_add))
  have yH:∀ y∈Y,y≤H:=fun y hy=>(Order.lt_add_one_iff.mp (yQ y hy).2).trans Hbound
  refine ⟨f,iso_of_pairs B.period.base.hR ?_,xf,fQ⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xf _ hx,xf _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xf _ hx]
      refine ⟨(hk _ hx).trans (fZ _ hy),fun j j1 jn=>?_⟩
      rcases j1.eq_or_lt with rfl|jr
      · constructor
        · intro T
          exact (rowsN_laws1 B.period.base.hR B.period.base.n1).between (B.period.cross_mul k x (hk _ hx) _ (fZ _ hy).le T) xy.le (yH y hy)
        · intro T
          exact (rowsN_laws1 B.period.base.hR B.period.base.n1).between (B.period.cross_mul k x (hk _ hx) _ ((B.period.period_lt k).le.trans (yQ y hy).1) T)
            ((hk _ hx).trans (fZ _ hy)).le ((fQ _ hy).le.trans B.period.omega_bound)
      · exact iff_of_false (fun T=>B.period.cut_mul k x (hk _ hx) _ (fZ _ hy) (rowsN_mono B.period.base.hR (by decide) (by omega) jn T))
          (fun T=>B.period.omega_cut x (xQ _ hx) y (yQ _ hy).1 (rowsN_mono B.period.base.hR (by decide) (by omega) jn T))
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yQ x hx).1.trans_lt xy).not_gt (xQ y hy))
    · rw [yf _ hx,yf _ hy]
      have h:MultiFrame.point Q L (code x)<MultiFrame.point Q L (code y):=by rwa [ev x hx,ev y hy]
      obtain ⟨lt,cmp⟩:=FullAnchor.point_compare B.period.base.hR B.period.base.hn B.period.base D.period.base F G (fit x hx) (fit y hy) (fitK x hx) (fitK y hy) h
      have ex:MultiFrame.point (P*ω) L (code x)=x:=ev x hx
      have ey:MultiFrame.point (P*ω) L (code y)=y:=ev y hy
      exact ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>(B.period.shift_mul k lt.le j1 jn).trans (by simpa only [ex,ey] using cmp j j1 jn)⟩

#print axioms reflect_tail
end ForkPeriod
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
