import LogicUnity.CrossRepo.ReflectionCountableNativeCuts
import LogicUnity.CrossRepo.ReflectionDiagramEvenHull

/-! The published disjoint two-row countable hull already contains
a genuine moving row. Transport its carrier to a countable ordinal
and check local virtual/native agreement there. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CountableNativeMotion

open Ordinal Order Cardinal Set
open DiagramVirtual (induced induced_canonical closed_downward fact_iso pullback)
open CountableNativeCuts (Ω MultipleHeads)
abbrev O := Ordinal.{0}

theorem point_countable {a : O} (aΩ : a<Ω) : Countable (Point a) := by
  have cr : Countable (Set.Iio a) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp aΩ)
  letI := cr
  classical
  let enc : Point a → Option (Set.Iio a) := fun x =>
    if h : x.val<a then some ⟨x.val,h⟩ else none
  apply Function.Injective.countable (f:=enc)
  intro x y eq
  apply Subtype.ext
  by_cases hx : x.val<a <;> by_cases hy : y.val<a
  · simpa [enc,hx,hy,Subtype.ext_iff] using eq
  · simp [enc,hx,hy] at eq
  · simp [enc,hx,hy] at eq
  · exact (le_antisymm x.prop (le_of_not_gt hx)).trans (le_antisymm y.prop (le_of_not_gt hy)).symm

theorem local_candidate_eq (R : Data O) {c : O} (cΩ : c<Ω) (xs : List O)
    (l : ℕ) (mode : Bool) :
    DiagramVirtual.Candidate R c xs l mode = candidate R c xs l mode := by
  apply propext
  constructor
  · rintro ⟨sh,sz,a,e,ha,he,ec,w⟩
    letI := point_countable (ec.trans cΩ)
    exact ⟨sh,sz,a,e,ha,he,ec,(DiagramVirtual.test_iff_witness _ _ _ _ _).mp w⟩
  · rintro ⟨sh,sz,a,e,ha,he,ec,w⟩
    letI := point_countable (ec.trans cΩ)
    exact ⟨sh,sz,a,e,ha,he,ec,(DiagramVirtual.test_iff_witness _ _ _ _ _).mpr w⟩

theorem local_steps_eq {c : O} (cΩ : c<Ω) (prev : ∀ d<c, Data O) :
    DiagramVirtual.Step c prev=step c prev := by
  have ea : DiagramVirtual.Early c prev=early c prev := by
    funext xs
    exact local_candidate_eq _ cΩ _ _ _
  have eb : DiagramVirtual.AfterEarly c prev=afterEarly c prev := by
    funext xs l
    rw [DiagramVirtual.AfterEarly,afterEarly,ea]
  funext xs l
  simp only [DiagramVirtual.Step,step,local_candidate_eq _ cΩ,ea,eb]

theorem local_atTop_eq {c : O} (cΩ : c<Ω) : DiagramVirtual.AtTop c=atTop c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    rw [DiagramVirtual.unfold_atTop,unfold_atTop,local_steps_eq cΩ]
    congr 1
    funext z zc
    exact ih z zc (zc.trans cΩ)

theorem local_native_iff {c : O} (cΩ : c<Ω) {xs : List O} (last : xs.getLast?=some c)
    (l : ℕ) : DiagramVirtual.Fact xs l ↔ Fact xs l := by
  simp only [DiagramVirtual.Fact,Fact,last,local_atTop_eq cΩ]

/-- Any countable well-order, even a large-universe subtype, has an
order-isomorphic initial section below the first uncountable ordinal. -/
theorem ordinal_chart {X : Type 1} [LinearOrder X] [WellFoundedLT X] [Countable X] :
    ∃ o<Ω, Nonempty (X ≃o Set.Iio o) := by
  letI : Small.{0} X := Countable.toSmall X
  let Y := Shrink.{0} X
  let f : Y ≃ X := (equivShrink X).symm
  letI : LinearOrder Y := LinearOrder.lift' f f.injective
  letI : WellFoundedLT Y := ⟨InvImage.wf f wellFounded_lt⟩
  letI : Countable Y := Function.Injective.countable f.injective
  let c := typeLT Y
  have cc : c<Ω := by
    apply Cardinal.lt_omega_iff_card_lt.mpr
    rw [card_type]
    exact Cardinal.lt_aleph_one_iff.mpr (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
  let e : Y ≃o X := ⟨f,by intro _ _; rfl⟩
  let j : Set.Iio c ≃o Y := OrderIso.ofRelIsoLT (Ordinal.enum (· < · : Y → Y → Prop))
  exact ⟨c,cc,⟨e.symm.trans j.symm⟩⟩

theorem native_of_countable_row {X : Type 1} [LinearOrder X] [WellFoundedLT X] [Countable X]
    {xs : List X} {l : ℕ} (h : Fact xs l) (nonempty : xs ≠ []) :
    ∃ zs : List O, zs.length=xs.length ∧ Fact zs l ∧
      ∃ c<Ω, zs.getLast?=some c := by
  obtain ⟨o,oΩ,⟨e⟩⟩ := ordinal_chart (X:=X)
  have q : DiagramVirtual.Fact (xs.map e) l := by
    have hh : DiagramVirtual.Fact (Ω:=X) xs l := (DiagramVirtual.fact_eq (Ω:=X)).symm ▸ h
    have iso := fact_iso e
    have er : pullback e DiagramVirtual.Fact xs l := iso.symm ▸ hh
    exact er
  have init : induced (DiagramVirtual.Fact (Ω:=O)) (Set.Iio o) = DiagramVirtual.Fact :=
    induced_canonical (closed_downward (DiagramVirtual.Fact (Ω:=O))
      (fun _ hx _ lt => lt.trans hx))
  let zs := xs.map (fun x => (e x).val)
  have v : DiagramVirtual.Fact zs l := by
    have ff : induced (DiagramVirtual.Fact (Ω:=O)) (Set.Iio o) (xs.map e) l := init.symm ▸ q
    simpa only [induced,List.map_map,Function.comp_def] using ff
  obtain ⟨z,zl⟩ : ∃ z, xs.getLast?=some z := Option.isSome_iff_exists.mp (by simpa using nonempty)
  have last : zs.getLast?=some (e z).val := by simp only [zs,List.getLast?_map,zl,Option.map_some]
  have cz := (e z).prop.trans oΩ
  exact ⟨zs,by simp [zs],(local_native_iff cz last _).mp v,(e z).val,cz,last⟩

/-- An actual countable native nonterminal row exists without large
cardinal assumptions. The two-by-two balanced hull (not an overlap)
already gives a four-entry step-two witness. -/
theorem exists_countable_moving_row :
    ∃ a x b c : O, c<Ω ∧ Fact [a,x,b,c] 2 := by
  obtain ⟨B,bc,L,R,ll,rr,_,f⟩ := DiagramVirtual.exists_even_fact 1 (by decide)
  letI := bc
  have size : (L++R).length=4 := by rw [List.length_append,ll,rr]
  have ne : L++R ≠ [] := by intro e; rw [e] at size; contradiction
  obtain ⟨zs,len,row,c,cz,cl⟩ := native_of_countable_row f ne
  rw [size] at len
  rcases zs with _|⟨a,_|⟨x,_|⟨b,_|⟨y,ys⟩⟩⟩⟩
  all_goals try (simp at len)
  have emp : ys=[] := by
    apply List.length_eq_zero_iff.mp
    simpa using len
  subst ys
  have e : y=c := Option.some.inj cl
  exact ⟨a,x,b,y,e.trans_lt cz,row⟩

def MovingRoof (c : O) : Prop :=
  ∃ xs l, xs.getLast?=some c ∧ Fact xs l ∧ l+1<xs.length

theorem first_countable_moving_roof :
    ∃ c<Ω, MovingRoof c ∧ (∀ z<c, ¬MovingRoof z) ∧
      ∃ d<c, TripleLimitSource.triple<d ∧ MultipleHeads d := by
  obtain ⟨a,x,b,z,zΩ,f⟩ := exists_countable_moving_row
  obtain ⟨c,hc,least⟩ := (wellFounded_lt (α:=O)).has_min
    {c | c<Ω ∧ MovingRoof c} ⟨z,zΩ,[a,x,b,z],2,rfl,f,by change 3 < 4; decide⟩
  have earlier (d : O) (dc : d<c) : ¬MovingRoof d :=
    fun g => least d ⟨dc.trans hc.1,g⟩ dc
  refine ⟨c,hc.1,hc.2,earlier,?_⟩
  obtain ⟨xs,l,last,f,wide⟩ := hc.2
  obtain ⟨d,hd⟩ : ∃ d, xs.head?=some d := by
    cases xs with
    | nil => simp at wide
    | cons x xs => exact ⟨x,rfl⟩
  obtain ⟨dp,dc,co⟩ := WaveBoundary.nonterminal_head_cofinal f hd last wide
  obtain ⟨a,x,_,ax,xd,g⟩ := co 0 dp
  obtain ⟨b,y,ab,_,_,h⟩ := co a (ax.trans xd)
  have mul : MultipleHeads d := ⟨a,x,b,y,ne_of_lt ab,g,h⟩
  have lo : TripleLimitSource.triple<d := by
    by_contra! dt
    rcases lt_or_eq_of_le dt with lt|rfl
    · exact (ne_of_lt ab) (ExceptionalScaleCore.unique_at (PostInfiniteUniform.exact_below_triple lt) g h)
    · have pg := (AdjoinTripleCap.exact_first_triple_limit rfl).mp g
      have ph := (AdjoinTripleCap.exact_first_triple_limit rfl).mp h
      exact (ne_of_lt ab) (Option.some.inj (pg.2.2.2.trans ph.2.2.2.symm))
  exact ⟨d,dc,lo,mul⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CountableNativeMotion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CountableNativeMotion.exists_countable_moving_row

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.CountableNativeMotion.first_countable_moving_roof
