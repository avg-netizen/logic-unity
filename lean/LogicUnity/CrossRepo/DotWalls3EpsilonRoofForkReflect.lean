import LogicUnity.CrossRepo.DotWalls3EpsilonRoofForkCoords
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω
local notation "Fcap" => Q+L+L

theorem reflect_fork_tail (B:LongBase R n L H) (s:O) (sL:s < L)
    (reach:R 1 Q (Fcap+s))
    (cof:∀ b < L,∃ K J,b < K∧LongBase R n K J∧s < K∧
      R 1 (ForkCoord.root K) (ForkCoord.root K+K+K+s)∧ForkCoord.root K+K+K+s < L):
    R 1 Q (Fcap+s+1) := by
  classical
  have fbound:Fcap+s≤H:=B.greatest _ (rowsN_trans B.base.hR le_rfl B.base.n1
    ((rowsN_laws1 B.base.hR B.base.n1).between B.one (B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left P omega0_pos))) B.long) reach)
  apply (rows1_iff_isoReflects B.base.hR B.base.n1 (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))).mpr
  intro X Y xQ yQ
  have allX:∃ m:ℕ,∀ x∈X,x < P*(m:O):=by
    induction X using Finset.induction_on with
    | empty=>exact ⟨0,by simp⟩
    | @insert a X _ ih=>
      obtain ⟨m,hm⟩:=ih (fun t ht=>xQ t (Finset.mem_insert_of_mem ht))
      obtain ⟨k,hk⟩:=lt_mul_nat (xQ a (Finset.mem_insert_self _ _))
      refine ⟨max m k,fun t ht=>?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hk.trans_le (mul_le_mul_right (by exact_mod_cast le_max_right m k) P)
      · exact (hm t ht).trans_le (mul_le_mul_right (by exact_mod_cast le_max_left m k) P)
  obtain ⟨m,hm⟩:=allX
  let A:=P*(m:O)
  let code (y:O):ForkCoord:=if h:y∈Y then Classical.choose (ForkCoord.site_of_point (yQ y h).1 (Order.lt_add_one_iff.mp (yQ y h).2)) else .after 0
  have fit:∀ y∈Y,ForkCoord.fits L s (code y):=by
    intro y h;simp only [code,dif_pos h];exact (Classical.choose_spec (ForkCoord.site_of_point (yQ y h).1 (Order.lt_add_one_iff.mp (yQ y h).2))).1
  have ev:∀ y∈Y,ForkCoord.atBase L (code y)=y:=by
    intro y h;simp only [code,dif_pos h];exact (Classical.choose_spec (ForkCoord.site_of_point (yQ y h).1 (Order.lt_add_one_iff.mp (yQ y h).2))).2
  let S:=insert 0 (Y.image (ForkCoord.offset ∘ code))
  have SL:∀ t∈S,t < L:=by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact B.base.pos
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ht
    exact ForkCoord.offset_lt sL (fit y hy)
  have sne:S.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨K,J,bK,D,sK,rK,KL⟩:=cof (S.max' sne) (SL _ (Finset.max'_mem _ sne))
  have fitK:∀ y∈Y,ForkCoord.fits K s (code y):=fun y h=>ForkCoord.fit_transfer (fit y h)
    ((Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (ForkCoord.offset ∘ code) h))).trans_lt bK)
  have offPos:∀ y∈Y,0 < ForkCoord.atBase K (code y):=fun y _=>D.pos.trans ((by simpa [ForkCoord.root] using D.period_lt 1 : (K*ω+K)<ForkCoord.root K).trans_le (ForkCoord.lower (u:=code y)))
  have offLt:∀ y∈Y,ForkCoord.atBase K (code y) < L:=fun y hy=>(ForkCoord.upper (fitK y hy)).trans_lt KL
  let f (x:O):=if x < Q then x else A+ForkCoord.atBase K (code x)
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xQ x hx)
  have yf:∀ y∈Y,f y=A+ForkCoord.atBase K (code y):=fun y hy=>if_neg (yQ y hy).1.not_gt
  have fQ:∀ y∈Y,f y < Q:=by
    intro y hy;rw [yf y hy]
    exact B.periodic_add_lt m ((offLt y hy).trans (B.base.L_lt_top.trans_le (le_self_add.trans (Ordinal.le_mul_left P omega0_pos))))
  have yH:∀ y∈Y,y≤H:=fun y hy=>(Order.lt_add_one_iff.mp (yQ y hy).2).trans fbound
  refine ⟨f,iso_of_pairs B.base.hR ?_,xf,fQ⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xf _ hx,xf _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xf _ hx]
      have ym:A < f y:=by rw [yf _ hy];exact lt_add_of_pos_right _ (offPos y hy)
      refine ⟨(hm _ hx).trans ym,fun j j1 jn=>?_⟩
      rcases j1.eq_or_lt with rfl|jr
      · constructor
        · intro T
          exact (rowsN_laws1 B.base.hR B.base.n1).between (B.period_cross m x (hm _ hx) _ ym.le T) xy.le (yH y hy)
        · intro T
          exact (rowsN_laws1 B.base.hR B.base.n1).between (B.period_cross m x (hm _ hx) _ ((B.period_lt m).le.trans (yQ y hy).1) T)
            ((hm _ hx).trans ym).le ((fQ _ hy).le.trans B.long)
      · exact iff_of_false (fun T=>cap_mult_cut B.base m x (hm _ hx) _ ym (rowsN_mono B.base.hR (by decide) (by omega) jn T))
          (fun T=>cap_omega_cut B.base x (xQ _ hx) y (yQ _ hy).1 (rowsN_mono B.base.hR (by decide) (by omega) jn T))
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yQ x hx).1.trans_lt xy).not_gt (xQ y hy))
    · rw [yf _ hx,yf _ hy]
      have h:ForkCoord.atBase L (code x) < ForkCoord.atBase L (code y):=by rwa [ev x hx,ev y hy]
      obtain ⟨lt,C⟩:=ForkCoord.compare B D reach rK (fit x hx) (fit y hy) (fitK x hx) (fitK y hy) h
      refine ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>?_⟩
      exact (cap_shift_mul B.base m lt.le j1 jn).trans (by simpa only [ev x hx,ev y hy] using C j j1 jn)

#print axioms reflect_fork_tail
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
