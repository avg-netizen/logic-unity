import LogicUnity.CrossRepo.OneRowCore

/-! The sharp largest coordinate needed by a signed witness. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {a b : O}

/-- Membership witnessed by a single minimal realization bounded by B. -/
def witnessedBelow (R : Rows) (B : O) : Set O :=
  {x | ∃ m d, ∃ f : Fin m → O, SignedMinimal R 2 true d f ∧
    (∀ j, f j ≤ B) ∧ x ∈ Set.range f}

/-- All previously witnessed coordinates can be fixed at once, retaining
the ceiling and a single minimal realization for the whole image. -/
theorem bounded_core_copy (R : Rows) (b : O) (S : Finset O) (sb : ∀ x∈S, x≤b) :
    ∃ g, CoreCopy R 2 S g ∧ (∀ x∈S, x∈witnessedBelow R b → g x=x) ∧
      ∃ m d, ∃ f : Fin m → O, SignedMinimal R 2 true d f ∧
        (∀ j, f j ≤ b) ∧ ∀ x∈S, g x ∈ Set.range f := by
  have support (x : O) : ∃ T : Finset O, (∀ y∈T,y≤b) ∧
      (x∈witnessedBelow R b → ∀ g, CoreCopy R 2 T g → g x=x) := by
    by_cases hx : x ∈ witnessedBelow R b
    · obtain ⟨m,d,f,H,B,i,rfl⟩ := hx
      refine ⟨Finset.univ.image f,?_,fun _ g cp=>congrFun (cp.fixes H
        (fun j=>Finset.mem_image_of_mem _ (Finset.mem_univ j))) i⟩
      intro y hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact B j
    · exact ⟨∅,by simp,fun k=>(hx k).elim⟩
  choose T bound fixed using support
  let U := S ∪ S.biUnion T
  have su : S ⊆ U := Finset.subset_union_left
  have ub (y : O) (hy : y∈U) : y≤b := by
    rcases Finset.mem_union.mp hy with h|h
    · exact sb y h
    obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp h
    exact bound x _ h
  obtain ⟨g,cp,m,d,f,H,B,M⟩ := signed_sample_bounded R 2 U ub
  refine ⟨g,cp.restrict su,?_,m,d,f,H,B,fun x hx=>M _ (su hx)⟩
  intro x hx w
  exact fixed x w g (cp.restrict (fun y hy=>Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩)))

private theorem place (R : Rows) (b : O) (S : Finset O) (sb : ∀ x∈S, x≤b) :
    ∃ g, CoreCopy R 2 S g ∧ (∀ x∈S, x∈witnessedBelow R b → g x=x) ∧
      ∀ x∈S, g x ∈ witnessedBelow R b := by
  obtain ⟨g,cp,K,m,d,f,H,B,M⟩ := bounded_core_copy R b S sb
  exact ⟨g,cp,K,fun x hx=>⟨m,d,f,H,B,M x hx⟩⟩

private theorem fixed_pair (P : FirstStrictPair R 2 a b)
    {S : Finset O} {g : O→O} (cp : CoreCopy R 2 S g) (ha : a∈S) (hb : b∈S) :
    g a=a ∧ g b=b := by
  have H := P.2.2 _ _ (cp.mono ha hb P.1) ((cp.row 2 le_rfl a ha b hb).mp P.2.1)
  exact ⟨(cp.down _ ha).antisymm H.1,(cp.down _ hb).antisymm H.2⟩

/-- The first missing coordinate with this witness bound would already
be a positive limit of ordinary unbounded sources. -/
theorem witnessed_initial (hR : presents (· ≤ 2) true R) (P : FirstStrictPair R 2 a b) :
    Set.Iio firstIncomingLimit ⊆ witnessedBelow R b := by
  have top : b ∈ witnessedBelow R b := by
    obtain ⟨g,cp,_,M⟩ := place R b {a,b} (by simp [P.1.le])
    have h := M b (by simp)
    rw [(fixed_pair P cp (by simp) (by simp)).2] at h
    exact h
  intro z hz
  by_contra no
  obtain ⟨x,⟨xl,miss⟩,H⟩ := wellFounded_lt.has_min
    {x : O | x<firstIncomingLimit ∧ x∉witnessedBelow R b} ⟨z,hz,no⟩
  have old (u : O) (ux : u<x) : u∈witnessedBelow R b :=
    by_contra (fun k=>H u ⟨ux.trans xl,k⟩ ux)
  have xb := (xl.trans_le (first_additive_target_bounds hR P).1).trans P.1
  obtain ⟨y,⟨my,xy⟩,L⟩ := wellFounded_lt.has_min (witnessedBelow R b ∩ Set.Ioi x) ⟨b,top,xb⟩
  change x < y at xy
  have yb : y≤b := le_of_not_gt (L b ⟨top,xb⟩)
  have gap (u : O) (uy : u<y) (mu : u∈witnessedBelow R b) : u<x :=
    lt_of_le_of_ne (le_of_not_gt (fun xu=>L u ⟨mu,xu⟩ uy)) (fun e=>miss (e ▸ mu))
  have hit : R 1 x y := by
    apply (rowOne_iff_finiteCopy hR (by decide) _ _).mpr
    refine ⟨xy.le,?_⟩
    intro S B
    obtain ⟨g,cp,F,M⟩ := place R b S (fun u hu=>(B u hu).le.trans yb)
    refine ⟨g,fun u hu=>gap _ ((cp.down _ hu).trans_lt (B _ hu)) (M _ hu),
      fun u hu ux=>F u hu (old u ux),?_,cp.row,fun _=>cp.add⟩
    intro u hu v hv
    exact ⟨fun h=>cp.mono.monotoneOn hu hv h,
      fun h=>le_of_not_gt (fun l=>h.not_gt (cp.mono hv hu l))⟩
  have C (p : O) (px : p<x) : ∃ u<x, p<u ∧ Q 1 u x := by
    have pb := px.le.trans xb.le
    obtain ⟨g,cp,F,M⟩ := place R b {p,x,y} (by simp [pb,xb.le,yb])
    have gx := gap _ ((cp.down x (by simp)).trans_lt xy) (M x (by simp))
    have lo := cp.mono (by simp) (by simp) px
    rw [F p (by simp) (old p px)] at lo
    have e := (cp.row 1 (by decide) x (by simp) y (by simp)).mp hit
    rw [F y (by simp) my] at e
    exact ⟨_,gx,lo,(additive_agreement_to_target hR P x xb.le _).mp
      (rowOne_between hR (by decide) gx.le xy.le e)⟩
  have principal := rowOne_strict_principal hR (by decide) xy hit
  have eps : (ω:O)^x=x := by
    apply level_zero_limit_closed Q x (positive_of_strict_rowOne hR (by decide) xy hit)
    intro p px
    obtain ⟨u,ux,pu,e⟩ := C p px
    exact ⟨u,ux,pu,(rowOne_double_iff hQ (zero_le.trans_lt pu)).mp
      (rowOne_between hQ le_rfl le_self_add (principal ux ux).le e)⟩
  exact xl.not_ge (firstIncomingLimit_least.2 ⟨eps,C⟩)

/-- Any finite selection from the initial interval and both endpoints
of the first proper pair occur together with no coordinates above b. -/
theorem first_pair_joint_witness (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) (S : Finset O) (small : ∀ x∈S, x<firstIncomingLimit) :
    ∃ m d, ∃ f : Fin m → O, SignedMinimal R 2 true d f ∧ (∀ j, f j ≤ b) ∧
      a ∈ Set.range f ∧ b ∈ Set.range f ∧ ∀ x∈S, x∈Set.range f := by
  have B (x : O) (hx : x∈insert a (insert b S)) : x≤b := by
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact P.1.le
    · rfl
    · exact ((small x hx).le.trans (first_additive_target_bounds hR P).1).trans P.1.le
  obtain ⟨g,cp,K,m,d,f,H,small',M⟩ := bounded_core_copy R b _ B
  obtain ⟨fa,fb⟩ := fixed_pair P cp (by simp) (by simp)
  refine ⟨m,d,f,H,small',fa ▸ M a (by simp),fb ▸ M b (by simp),?_⟩
  intro x hx
  have mem : x∈insert a (insert b S) := by simp [hx]
  exact K x mem (witnessed_initial hR P (small x hx)) ▸ M x mem

/-- The least possible upper bound is constant throughout the new interval. -/
theorem first_pair_least_height (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) {x : O}
    (mx : epsilonIntersectionMin ≤ x) (xl : x < firstIncomingLimit) :
    IsLeast {B | x ∈ witnessedBelow R B} b := by
  refine ⟨witnessed_initial hR P xl,?_⟩
  rintro B ⟨m,d,f,H,L,i,rfl⟩
  by_contra! small
  have h := minimal_through_target hR P H (fun j=>(L j).trans small.le)
  have none : ¬ ∃ u v, f u < f v ∧ R 2 (f u) (f v) := by
    rintro ⟨u,v,uv,e⟩
    exact small.not_ge ((P.2.2 _ _ uv e).2.trans (L v))
  exact mx.not_gt (h.mpr none i)
end LogicUnity.CrossRepo
