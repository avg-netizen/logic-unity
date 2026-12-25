import LogicUnity.CrossRepo.DotWalls3EpsilonRoofReflection
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source Walls3LocalizedIsoReflection
open RnGeneralCoreHierarchy RnGeneralKappaRecursion
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal

variable {R:Rows} {n:ℕ} {L:O}

theorem reflect_tail_after_cap (B:Base R n L)
    (cof:∀ b < L,∃ K,b<K∧Base R n K∧K*ω+K<L) :
    R 1 (L*ω) (L*ω+L+1) := by
  classical
  apply (rows1_iff_isoReflects B.hR B.n1 (le_self_add.trans le_self_add)).mpr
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
  let s (y:O):Site:=if h:y∈Y then Classical.choose (Site.site_of_point B (B.L_lt_top.le.trans (yL y h).1) (Order.lt_add_one_iff.mp (yL y h).2)) else .cap
  have fit:∀ y∈Y,Site.fits L (s y):=by
    intro y h; simp only [s,dif_pos h]; exact (Classical.choose_spec (Site.site_of_point B (B.L_lt_top.le.trans (yL y h).1) (Order.lt_add_one_iff.mp (yL y h).2))).1
  have ev:∀ y∈Y,Site.atBase L (s y)=y:=by
    intro y h; simp only [s,dif_pos h]; exact (Classical.choose_spec (Site.site_of_point B (B.L_lt_top.le.trans (yL y h).1) (Order.lt_add_one_iff.mp (yL y h).2))).2
  let S:=insert 0 (Y.image (Site.offset ∘ s))
  have SL:∀ t∈S,t<L:=by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact B.pos
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ht
    exact Site.offset_lt B.pos (fit y hy)
  have sne:S.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨K,bK,D,KL⟩:=cof (S.max' sne) (SL _ (Finset.max'_mem _ sne))
  have fitK:∀ y∈Y,Site.fits K (s y):=fun y h=>Site.fits_of_offset_lt
    ((Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (Site.offset ∘ s) h))).trans_lt bK)
  have offPos:∀ y∈Y,0<Site.atBase K (s y):=fun y _=>D.pos.trans_le (Site.lower D)
  have offLt:∀ y∈Y,Site.atBase K (s y)<L:=fun y hy=>(Site.upper D (fitK y hy)).trans_lt KL
  let f (x:O):=if x<L*ω then x else A+Site.atBase K (s x)
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xL x hx)
  have yf:∀ y∈Y,f y=A+Site.atBase K (s y):=fun y hy=>if_neg ((yL y hy).1.not_gt)
  have yfLt:∀ y∈Y,f y<L*ω:=fun y hy=>by rw [yf y hy];exact B.add_lt_top ((offLt y hy).trans B.L_lt_top)
  have hb:∀ z,L≤z→z<L*ω+L+1→R 1 L z:=fun _ h z=> (rowsN_laws1 B.hR B.n1).between B.rowOne_top h (Order.lt_add_one_iff.mp z)
  refine ⟨f,iso_of_pairs B.hR ?_,xf,yfLt⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xf _ hx,xf _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xf _ hx]
      refine ⟨(hm x hx).trans_le (by rw [yf _ hy];exact le_self_add),fun j j1 jn=>?_⟩
      exact B.const_all hb (k:=m+1) (hm x hx)
        (by rw [yf _ hy];exact le_self_add) (Ale.le.trans (yL y hy).1)
        ((yfLt y hy).trans_le le_self_add |>.trans (lt_add_one _)) (yL y hy).2 j1 jn
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yL x hx).1.trans_lt xy).not_gt (xL y hy))
    · rw [yf _ hx,yf _ hy]
      have h:Site.atBase L (s x)<Site.atBase L (s y):=by rwa [ev x hx,ev y hy]
      obtain ⟨lt,E⟩:=Site.site_pair_compare B D (fit x hx) (fit y hy) (fitK x hx) (fitK y hy) h
      refine ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>?_⟩
      exact (B.up (m+1) (offPos x hx) lt.le j1 jn).trans (by simpa only [ev x hx,ev y hy] using E j j1 jn)

theorem cap_no_successor (B:Base R n L):¬ R 1 (L*ω+L) (L*ω+L+1) := by
  intro T
  obtain ⟨f,iso,fix,small⟩:=
    (rows1_iff_isoReflects B.hR B.n1 le_self_add).mp T {L*ω} {L*ω+L}
    (fun x hx=>by rw [Finset.mem_singleton.mp hx];exact lt_add_of_pos_right _ B.pos)
    (fun x hx=>by rw [Finset.mem_singleton.mp hx];exact ⟨le_rfl,lt_add_one _⟩)
  have fx:=fix _ (Finset.mem_singleton_self _)
  have s:=small _ (Finset.mem_singleton_self _)
  have e:=iso.1 (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (lt_add_of_pos_right (L*ω) B.pos)
  have rel: R 2 (L*ω) (f (L*ω+L)):=by
    have Q := (iso.2 _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) 2 (by decide) B.hn).mpr B.rowTwo_top
    simpa only [fx] using Q
  rw [fx] at e
  obtain ⟨a,eq⟩:=exists_add_of_le e.le
  have a0:0<a:=by simpa [eq] using e
  have al:a<L:=(add_lt_add_iff_left _).mp (eq ▸ s)
  exact B.no_short a a0 al (eq ▸ rel)

variable {i:O}
local notation "C" => coreBoundN n
local notation "S" => canon (·≤n) false
local notation "I" => thetaB S C
local notation "w" => lhB S C
local notation "k" => kappaB S C

theorem limit_epsilon_tail_reach (hn:2≤n) (hi:i<I) (e:ω^i=i)
    (earlier:∀ j < i,w j∈canonicalRange n)
    (lim:∀ b < i,∃ j,b < j∧j < i∧ω^j=j):
    S 1 (k i*ω) (k i*ω+k i+1) :=
  reflect_tail_after_cap (epsilon_base hn hi e earlier) (cofinal_epsilon_bases hn hi e earlier lim)

#print axioms reflect_tail_after_cap
#print axioms cap_no_successor
#print axioms limit_epsilon_tail_reach
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
