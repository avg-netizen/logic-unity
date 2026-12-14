import LogicUnity.CrossRepo.ReflectionSmallHull
import LogicUnity.CrossRepo.ReflectionCondensation
import Mathlib.Data.Finset.Sort

/-! Finite Skolem operations for both signs of ternary condensation and
the pinned positive-diagram sampling requirement. No model of membership
and no truth predicate for an infinite diagram are used. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

open Cardinal Set

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

private abbrev Profile := Σ n : ℕ, Finset (Fin n × Fin n × Fin n) × Finset (Fin n)
private abbrev Op := Bool ⊕ Profile

private def ClosedList (A : Set Ω) (f : Op → List Ω → Finset Ω) : Prop :=
  ∀ i L, (∀ x ∈ L, x ∈ A) → ∀ y ∈ f i L, y ∈ A

private def Bad (a b c : Ω) (F : Finset Ω) : Prop :=
  (∀ x ∈ F, x < c) ∧ ∀ h, ¬ Response T a b c F h

private theorem exists_bad {a b c : Ω} (ab : a < b) (bc : b < c) (bad : ¬ T a b c) :
    ∃ F, Bad a b c F := by
  by_contra H
  apply bad
  refine (unfold_T ..).2 ⟨ab,bc,?_⟩
  intro F lt
  by_contra f
  exact H ⟨F,lt,fun h hh => f ⟨h,hh⟩⟩

private def Matches (p : Profile) (L : List Ω) (g : Fin p.1 → Ω) : Prop :=
  StrictMono g ∧ (∀ i ∈ p.2.2, L[i.val]? = some (g i)) ∧
  ∀ t ∈ p.2.1, T (g t.1) (g t.2.1) (g t.2.2)

open Classical in
private noncomputable def operation : Op → List Ω → Finset Ω
  | .inl true, a :: b :: c :: xs =>
    if yes : ∃ h, Response T a b c xs.toFinset h then xs.toFinset.image yes.choose else ∅
  | .inl false, a :: b :: c :: _ =>
    if no : ∃ F, Bad a b c F then no.choose else ∅
  | .inl _, _ => ∅
  | .inr p, L =>
    if haveMatch : ∃ g, Matches p L g then Finset.univ.image haveMatch.choose else ∅

private def incVal (A : Set Ω) : A ↪ Ω := ⟨Subtype.val, Subtype.val_injective⟩

private theorem closed_of_operations {A : Set Ω} (ok : ClosedList A operation) : Closed A := by
  classical
  constructor
  · intro a b c fact F before
    let H := F.map (incVal A)
    have all (x : Ω) (hx : x ∈ H) : x ∈ A := by
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
      exact u.prop
    have below (x : Ω) (hx : x ∈ H) : x < c.val := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      exact before u hu
    have yes : ∃ h, Response T a.val b.val c.val H h := (unfold_T ..).1 fact |>.2.2 H below
    let L := a.val :: b.val :: c.val :: H.toList
    have p : ∀ x ∈ L, x ∈ A := by
      intro x hx
      simp only [L,List.mem_cons,Finset.mem_toList] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact a.prop
      · exact b.prop
      · exact c.prop
      · exact all x hx
    refine ⟨yes.choose,yes.choose_spec,?_⟩
    intro x hx
    apply ok (.inl true) L p
    simpa only [L, operation, Finset.toList_toFinset, dif_pos yes] using
      Finset.mem_image.mpr ⟨x.val,Finset.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩
  · intro a b c ab bc bad
    have no := exists_bad (a := a.val) (b := b.val) (c := c.val) ab bc bad
    let L := [a.val,b.val,c.val]
    have p : ∀ x ∈ L, x ∈ A := by
      intro x hx
      simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [a.prop,b.prop,c.prop]
    have inside (x : Ω) (hx : x ∈ no.choose) : x ∈ A :=
      ok (.inl false) L p x (by simpa only [L, operation, dif_pos no] using hx)
    let F := no.choose.preimage (incVal A) (incVal A).injective.injOn
    have eq : F.map (incVal A) = no.choose := by
      ext x
      constructor
      · intro hx
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_preimage.mp hu
      · intro hx
        exact Finset.mem_map.mpr ⟨⟨x,inside x hx⟩,Finset.mem_preimage.mpr hx,rfl⟩
    refine ⟨F,fun x hx => no.choose_spec.1 _ (Finset.mem_preimage.mp hx),?_⟩
    change ∀ h, ¬ Response T a.val b.val c.val (F.map (incVal A)) h
    rw [eq]
    exact no.choose_spec.2

private theorem samplesAll_of_operations {A : Set Ω} (ok : ClosedList A operation)
    {b : Ω} (hb : b ∈ A) :
    ∀ (F G : Finset Ω), G ⊆ F → (∀ x∈G,x∈A) →
      ∃ h : Ω → Ω, (∀ x∈F,h x∈A) ∧ (∀ x∈F,∀ y∈F,x<y → h x<h y) ∧
        (∀ x∈G,h x=x) ∧ ∀ x∈F,∀ y∈F,∀ z∈F,T x y z → T (h x) (h y) (h z) := by
  classical
  intro F G incl pin
  let e := F.orderIsoOfFin rfl
  let v (i : Fin F.card) := (e i).val
  let V := Finset.univ.filter (fun t : Fin F.card × Fin F.card × Fin F.card =>
    T (v t.1) (v t.2.1) (v t.2.2))
  let W := Finset.univ.filter (fun i : Fin F.card => v i ∈ G)
  let p : Profile := ⟨F.card,V,W⟩
  let args (i : Fin F.card) := if v i ∈ G then v i else b
  let L := List.ofFn args
  have atL (i : Fin F.card) : L[i.val]? = some (args i) := by
    rw [List.getElem?_eq_getElem (by simp [L])]
    simp [L]
  have has : ∃ (g : Fin F.card → Ω), Matches p L g := by
    refine ⟨v,e.strictMono,?_ ,?_⟩
    · intro i hi
      have h : v i ∈ G := (Finset.mem_filter.mp hi).2
      simpa [args,h] using atL i
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
  have inp : ∀ x ∈ L, x ∈ A := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    by_cases h : v i ∈ G
    · simpa [args,h] using pin _ h
    · simpa [args,h] using hb
  let g := has.choose
  have good := has.choose_spec
  have out (i : Fin F.card) : g i ∈ A :=
    ok (.inr p) L inp (g i) (by
      rw [operation, dif_pos has]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let h (x : Ω) := if hx : x ∈ F then g (e.symm ⟨x,hx⟩) else x
  have eh (x : Ω) (hx : x ∈ F) : h x = g (e.symm ⟨x,hx⟩) := dif_pos hx
  have ev (x : Ω) (hx : x ∈ F) : v (e.symm ⟨x,hx⟩) = x :=
    congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨h,?_ ,?_ ,?_ ,?_⟩
  · intro x hx
    rw [eh x hx]
    exact out _
  · intro x hx y hy xy
    rw [eh x hx,eh y hy]
    exact good.1 (e.symm.strictMono xy)
  · intro x hx
    have xf := incl hx
    let i := e.symm ⟨x,xf⟩
    have wp : i ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [i,ev]⟩
    have hw := good.2.1 i wp
    rw [atL,show args i = x by simp [args,i,ev,hx]] at hw
    exact (eh x xf).trans (Option.some.inj hw).symm
  · intro x hx y hy z hz fact
    let t : Fin F.card × Fin F.card × Fin F.card :=
      (e.symm ⟨x,hx⟩,e.symm ⟨y,hy⟩,e.symm ⟨z,hz⟩)
    have vt : t ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [t,ev]⟩
    have ans := good.2.2 t vt
    simpa only [eh _ hx,eh _ hy,eh _ hz,t] using ans

private theorem samples_of_operations {A : Set Ω} (ok : ClosedList A operation)
    {b : Ω} (hb : b ∈ A) (cap : Ω) : Samples A cap :=
  fun F G _ incl pin => samplesAll_of_operations ok hb F G incl pin

/-- A countable finitary algebra suffices for exact ternary truth and
cap-inclusive positive sampling. Cardinal bounds for a closed set
are not used; this also applies to a tall Chang-shaped hull. -/
theorem countable_ternary_operations :
    ∃ f : ℕ → List Ω → Finset Ω, ∀ A : Set Ω, A.Nonempty →
      (∀ i L,(∀ x∈L,x∈A) → ∀ y∈f i L,y∈A) →
      Closed A ∧
      ∀ (F G : Finset Ω), G ⊆ F → (∀ x∈G,x∈A) →
        ∃ h : Ω → Ω, (∀ x∈F,h x∈A) ∧ (∀ x∈F,∀ y∈F,x<y → h x<h y) ∧
          (∀ x∈G,h x=x) ∧ ∀ x∈F,∀ y∈F,∀ z∈F,T x y z → T (h x) (h y) (h z) := by
  obtain ⟨enumerate,surj⟩ := exists_surjective_nat Op
  refine ⟨operation ∘ enumerate,?_⟩
  rintro A ⟨b,hb⟩ closed
  have pos : ClosedList A operation := by
    intro o L all y response
    obtain ⟨k,rfl⟩ := surj o
    exact closed k L all _ response
  exact ⟨closed_of_operations pos,samplesAll_of_operations pos hb⟩

/-- Small ternary suborder containing any small seed and seated below a regular cut.
It retains exact finite-reflection truth and all pinned positive tests. -/
theorem exists_ternary_hull {b : Ω} {B : Set Ω} {c : Cardinal.{u}}
    (reg : c.IsRegular) (unc : ℵ₀ < c) (loc : ∀ x < b, #(Iio x) < c)
    (seed : #B < c) (hb : b ∈ B) :
    ∃ A : Set Ω, B ⊆ A ∧ #A < c ∧ Closed A ∧ (∀ cap, Samples A cap) ∧
      (∀ x ∈ A, x < b → ∀ y < x, y ∈ A) := by
  classical
  have opSmall : #(ULift.{u} Op) ≤ ℵ₀ := mk_le_aleph0
  obtain ⟨A, z, lt, operations, down⟩ :=
    ReflectionSmallHull.exists_small_hull (fun (i : ULift.{u} Op) => operation i.down) reg unc opSmall loc seed
  have closure : ClosedList A operation := fun i => operations ⟨i⟩
  exact ⟨A,z,lt,closed_of_operations closure,samples_of_operations closure (z hb),down⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.exists_ternary_hull
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.countable_ternary_operations
