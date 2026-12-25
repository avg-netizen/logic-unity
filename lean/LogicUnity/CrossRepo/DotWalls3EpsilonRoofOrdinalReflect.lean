import LogicUnity.CrossRepo.DotWalls3EpsilonRoofOrdinalTail
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source Walls3LocalizedIsoReflection
open RnGeneralCoreHierarchy RnGeneralKappaRecursion
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal

variable {R:Rows} {n:ℕ} {L:O}

theorem reflect_ordinal_tail (B:Base R n L) (s:O) (sL:s<L)
    (reach:R 1 (L*ω) (L*ω+L+s))
    (cof:∀ b < L,∃ K,b<K∧Base R n K∧s<K∧R 1 (K*ω) (K*ω+K+s)∧K*ω+K+s<L) :
    R 1 (L*ω) (L*ω+L+s+1) := by
  classical
  apply (rows1_iff_isoReflects B.hR B.n1 (le_self_add.trans (le_self_add.trans le_self_add))).mpr
  intro X Y xL yL
  have allX:∃ m:ℕ,∀ x∈X,x<L*((m+1:ℕ):O):=by
    induction X using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a X _ ih =>
      obtain ⟨m,hm⟩:=ih (fun x h=>xL x (Finset.mem_insert_of_mem h))
      obtain ⟨k,hk⟩:=lt_mul_nat (xL a (Finset.mem_insert_self _ _))
      refine ⟨max m k,fun x h=>?_⟩
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hk.trans_le (B.mul_mono (by omega))
      · exact (hm x h).trans_le (B.mul_mono (by omega))
  obtain ⟨m,hm⟩:=allX
  let A:=L*((m+1:ℕ):O)
  have Ale:A<L*ω:=B.mul_lt (m+1)
  let code (y:O):TailCoord:=if h:y∈Y then Classical.choose (TailCoord.site_of_point (s:=s) (yL y h).1 (Order.lt_add_one_iff.mp (yL y h).2)) else .after 0
  have fit:∀ y∈Y,TailCoord.fits L s (code y):=by
    intro y h; simp only [code,dif_pos h]; exact (Classical.choose_spec (TailCoord.site_of_point (s:=s) (yL y h).1 (Order.lt_add_one_iff.mp (yL y h).2))).1
  have ev:∀ y∈Y,TailCoord.atBase L (code y)=y:=by
    intro y h; simp only [code,dif_pos h]; exact (Classical.choose_spec (TailCoord.site_of_point (s:=s) (yL y h).1 (Order.lt_add_one_iff.mp (yL y h).2))).2
  let S:=insert 0 (Y.image (TailCoord.offset ∘ code))
  have SL:∀ t∈S,t<L:=by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact B.pos
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ht
    exact TailCoord.offset_lt sL (fit y hy)
  have sne:S.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨K,bK,D,sK,reachK,KL⟩:=cof (S.max' sne) (SL _ (Finset.max'_mem _ sne))
  have fitK:∀ y∈Y,TailCoord.fits K s (code y):=fun y h=>TailCoord.fit_transfer (fit y h)
    ((Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (TailCoord.offset ∘ code) h))).trans_lt bK)
  have offPos:∀ y∈Y,0<TailCoord.atBase K (code y):=fun y _=>D.pos.trans_le (D.L_lt_top.le.trans (TailCoord.lower (u:=code y)))
  have offLt:∀ y∈Y,TailCoord.atBase K (code y)<L:=fun y hy=>(TailCoord.upper (fitK y hy)).trans_lt KL
  let f (x:O):=if x<L*ω then x else A+TailCoord.atBase K (code x)
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xL x hx)
  have yf:∀ y∈Y,f y=A+TailCoord.atBase K (code y):=fun y hy=>if_neg ((yL y hy).1.not_gt)
  have yfLt:∀ y∈Y,f y<L*ω:=fun y hy=>by rw [yf y hy];exact B.add_lt_top ((offLt y hy).trans B.L_lt_top)
  have hb:∀ z,L≤z→z<L*ω+L+s+1→R 1 L z:=fun _ h z=> (rowsN_laws1 B.hR B.n1).between (rowsN_trans B.hR le_rfl B.n1 B.reach_top reach) h (Order.lt_add_one_iff.mp z)
  refine ⟨f,iso_of_pairs B.hR ?_,xf,yfLt⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xf _ hx,xf _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xf _ hx]
      refine ⟨(hm x hx).trans_le (by rw [yf _ hy];exact le_self_add),fun j j1 jn=>?_⟩
      exact B.const_all hb (k:=m+1) (hm x hx)
        (by rw [yf _ hy];exact le_self_add) (Ale.le.trans (yL y hy).1)
        ((yfLt y hy).trans_le (le_self_add.trans le_self_add) |>.trans (lt_add_one _)) (yL y hy).2 j1 jn
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yL x hx).1.trans_lt xy).not_gt (xL y hy))
    · rw [yf _ hx,yf _ hy]
      have h:TailCoord.atBase L (code x)<TailCoord.atBase L (code y):=by rwa [ev x hx,ev y hy]
      obtain ⟨lt,E⟩:=TailCoord.compare B D sL sK reach reachK (fit x hx) (fit y hy) (fitK x hx) (fitK y hy) h
      refine ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>?_⟩
      exact (B.up (m+1) (offPos x hx) lt.le j1 jn).trans (by simpa only [ev x hx,ev y hy] using E j j1 jn)


#print axioms reflect_ordinal_tail
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
