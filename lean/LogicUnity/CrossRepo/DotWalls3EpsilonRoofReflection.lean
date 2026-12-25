import LogicUnity.CrossRepo.DotWalls3EpsilonRoofCompare
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source Walls3LocalizedIsoReflection
open RnGeneralCoreHierarchy RnGeneralKappaRecursion
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal

namespace Site
def offset:Site→O
  | .finite _ a | .tail a => a
  | .cap => 0
theorem offset_lt {L:O} (p:0<L) {u:Site} (h:fits L u):offset u<L:=by
  cases u <;> first | exact h | exact p
theorem fits_of_offset_lt {L:O} {u:Site} (h:offset u<L):fits L u:=by
  cases u <;> first | exact h | trivial
end Site

variable {R:Rows} {n:ℕ} {L K:O}

theorem no_cross_min1 (B:Base R n L) {x y:O} (xl:x<L) (ly:L≤y)
    {j:ℕ} (j1:1≤j) (jn:j≤n) : ¬ R j x y :=
  fun T=>B.m x xl ((rowsN_laws1 B.hR B.n1).between
    (rowsN_mono B.hR le_rfl j1 jn T) xl.le ly)

/-- Exact signed reflection of the whole closed roof band, not
just its positive demands: earlier bases cofinal in L with
their own closed cap below L permit a single finite copy
fixing arbitrary old parameters. -/
theorem reflect_after_cap (B:Base R n L)
    (cof:∀ b < L,∃ K,b<K∧Base R n K∧K*ω+K<L) :
    R 1 L (L*ω+L+1) := by
  classical
  apply (rows1_iff_isoReflects B.hR B.n1 (B.L_lt_top.le.trans (le_self_add.trans le_self_add))).mpr
  intro X Y xL yL
  let s (y:O):Site:=if h:y∈Y then Classical.choose (Site.site_of_point B (yL y h).1 (Order.lt_add_one_iff.mp (yL y h).2)) else .cap
  have fit:∀ y∈Y,Site.fits L (s y):=by
    intro y h; simp only [s,dif_pos h]; exact (Classical.choose_spec (Site.site_of_point B (yL y h).1 (Order.lt_add_one_iff.mp (yL y h).2))).1
  have ev:∀ y∈Y,Site.atBase L (s y)=y:=by
    intro y h; simp only [s,dif_pos h]; exact (Classical.choose_spec (Site.site_of_point B (yL y h).1 (Order.lt_add_one_iff.mp (yL y h).2))).2
  let S:=insert 0 (X∪Y.image (Site.offset ∘ s))
  have SL:∀ t∈S,t<L:=by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact B.pos
    rcases Finset.mem_union.mp ht with ht|ht
    · exact xL t ht
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ht
    exact Site.offset_lt B.pos (fit y hy)
  have sne:S.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨K,bK,D,KL⟩:=cof (S.max' sne) (SL _ (Finset.max'_mem _ sne))
  have old:∀ x∈X,x<K:=fun x h=>(Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))).trans_lt bK
  have fitK:∀ y∈Y,Site.fits K (s y):=fun y h=> Site.fits_of_offset_lt
    ((Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem (Site.offset ∘ s) h)))).trans_lt bK)
  let f (x:O):=if x<L then x else Site.atBase K (s x)
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xL x hx)
  have yf:∀ y∈Y,f y=Site.atBase K (s y):=fun y hy=>if_neg ((yL y hy).1.not_gt)
  refine ⟨f,iso_of_pairs B.hR ?_,xf,fun y hy=>?_⟩
  · intro x hx y hy xy
    rcases Finset.mem_union.mp hx with hx|hx
    · rcases Finset.mem_union.mp hy with hy|hy
      · rw [xf _ hx,xf _ hy]; exact ⟨xy,fun _ _ _=>Iff.rfl⟩
      · rw [xf _ hx,yf _ hy]
        have l:=Site.lower D (u:=s y)
        refine ⟨(old x hx).trans_le l,fun j j1 jn=>?_⟩
        exact iff_of_false (no_cross_min1 D (old x hx) l j1 jn) (no_cross_min1 B (xL x hx) (yL y hy).1 j1 jn)
    · rcases Finset.mem_union.mp hy with hy|hy
      · exact False.elim (((yL x hx).1.trans_lt xy).not_gt (xL y hy))
      · rw [yf _ hx,yf _ hy]
        have A:Site.atBase L (s x)<Site.atBase L (s y):=by rwa [ev x hx,ev y hy]
        simpa only [ev x hx,ev y hy] using Site.site_pair_compare B D (fit x hx) (fit y hy) (fitK x hx) (fitK y hy) A
  · rw [yf _ hy]
    exact (Site.upper D (fitK y hy)).trans_lt KL

variable {i:O}
local notation "C" => coreBoundN n
local notation "S" => canon (·≤n) false
local notation "I" => thetaB S C
local notation "w" => lhB S C
local notation "k" => kappaB S C

theorem cofinal_epsilon_bases (hn:2≤n) (hi:i < I) (e:ω^i=i)
    (earlier:∀ j < i,w j∈canonicalRange n)
    (lim:∀ b < i,∃ j,b < j∧j < i∧ω^j=j) :
    ∀ b < k i,∃ K,b<K∧Base S n K∧K*ω+K<k i := by
  have hR:presents (· ≤ n) false S:=presents_canon _ _
  have one:1≤n:=by omega
  intro b bk
  rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit e) hi] at bk
  obtain ⟨a,ba⟩:=Ordinal.lt_iSup_iff.mp bk
  obtain ⟨j,aj,ji,ej⟩:=lim a.1 a.2
  have jj:=ji.trans hi
  have pe:∀ t < j,w t∈canonicalRange n:=fun t tj=>earlier t (tj.trans ji)
  exact ⟨k j,ba.trans (lhB_lt_kappaB_of_lt hR one aj jj),
    epsilon_base hn jj ej pe,(epsilon_roof_lower hn jj ej pe).trans_lt (lhB_lt_kappaB_of_lt hR one ji hi)⟩

theorem limit_epsilon_roof_strict (hn:2≤n) (hi:i < I) (e:ω^i=i)
    (earlier:∀ j < i,w j∈canonicalRange n)
    (lim:∀ b < i,∃ j,b < j∧j < i∧ω^j=j) :
    k i*ω+k i<w i := by
  have hR:presents (· ≤ n) false S:=presents_canon _ _
  have one:1≤n:=by omega
  have r:=reflect_after_cap (epsilon_base hn hi e earlier) (cofinal_epsilon_bases hn hi e earlier lim)
  exact (lt_add_one _).trans_le ((kappaB_spec hR one hi).2.2 r)

#print axioms reflect_after_cap
#print axioms cofinal_epsilon_bases
#print axioms limit_epsilon_roof_strict
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
