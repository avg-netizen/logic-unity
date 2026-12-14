import LogicUnity.CrossRepo.ReflectionDiagramFirstFact
import LogicUnity.CrossRepo.ReflectionDiagramCriticalGap

/-! The first canonical roof's whole row core, not just a witness
for one width. Every active row here is terminal-only excess.
All intermediate pins are passive at this first roof. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open FirstOrder FirstOrder.Language DiagramLanguage ReflectionCompletion.ShapedFacts
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The one pure-order fact left after the first-cap rows are
stripped of their intermediate addresses. -/
def BareCap (a c : Ω) : Prop :=
  ∃ f : Bare a c, (∀ x : Point a, x.val<a → (bareFn f x).val=x.val) ∧
    (bareFn f ⟨a,le_rfl⟩).val=c

private theorem first_view_empty {c d : Ω} (B : NoEarlyJump c) (le : d≤c) :
    view Fact d true=EmptyRows (Point d) := by
  funext xs l
  apply propext
  constructor
  · intro h
    obtain ⟨fact,screen⟩ := h
    cases last : (xs.map Subtype.val).getLast? with
    | none => unfold Fact at fact; rw [last] at fact; exact fact
    | some t =>
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? last)
      rcases screen with strict | ⟨_,one⟩
      · exact no_fact_before B last (Or.inl ((strict x hx).trans_le le)) fact
      · rcases lt_or_eq_of_le (x.prop.trans le) with lt | eq
        · exact no_fact_before B last (Or.inl lt) fact
        · exact no_fact_before B last (Or.inr ⟨eq,one⟩) fact
  · exact False.elim

theorem fact_at_first_cap_iff {a c : Ω} (B : NoEarlyJump c)
    {xs : List Ω} {l : ℕ} (head : xs.head?=some a) (last : xs.getLast?=some c) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧ a<c ∧ BareCap a c := by
  constructor
  · intro fact
    obtain ⟨⟨inc,pos,fit⟩,enough,a',e,head',source,ec,f,pins⟩ :=
      (fact_iff_candidate last).1 fact
    have ea : a'=a := Option.some.inj (head'.symm.trans head)
    subst a'
    let u := xs.length-1-l
    change xs[u]?=some e at source
    have uf : u<xs.length := by dsimp [u]; omega
    have hu : xs[u]=e := Option.some.inj ((List.getElem?_eq_getElem uf).symm.trans source)
    have zero : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
    have xa : xs[0]=a := (List.getElem?_eq_some_iff.mp zero).2
    have ae : a≤e := by
      rcases Nat.eq_zero_or_pos u with eq | lt
      · have h := congrArg (fun i => xs[i]?) eq
        exact (Option.some.inj (source.symm.trans (h.trans zero))).ge
      · rw [← xa,← hu]
        exact (List.pairwise_iff_getElem.mp inc 0 u (by omega) uf lt).le
    let p : Point e := ⟨a,ae⟩
    let b : Bare e c := forgetFacts f
    have hit : (bareFn b p).val=xs[l] :=
      pins.row 0 p _ zero (by simp only [Nat.zero_add,List.getElem?_eq_getElem fit])
    have moved : a<(bareFn b p).val := by
      rw [hit,← xa]
      exact List.pairwise_iff_getElem.mp inc 0 l (by omega) fit pos
    have bound : c≤xs[l] := hit ▸ B e c ec le_rfl b p moved
    have atLast : xs[xs.length-1]'(by omega)=c := (List.getElem?_eq_some_iff.mp (by
      simpa only [List.getLast?_eq_getElem?] using last)).2
    have len : xs.length=l+1 := by
      by_contra bad
      have lt : l<xs.length-1 := by omega
      have test := List.pairwise_iff_getElem.mp inc l (xs.length-1) fit (by omega) lt
      rw [atLast] at test
      exact (not_lt_of_ge bound) test
    have eq : u=0 := by dsimp [u]; omega
    have et : e=a := Option.some.inj (source.symm.trans
      ((congrArg (fun i => xs[i]?) eq).trans zero))
    clear ae p b hit moved bound hu
    subst e
    exact ⟨inc,len,by omega,ec,⟨forgetFacts f,pins.fixed,pins.cap⟩⟩
  · rintro ⟨inc,len,l2,ac,f,fixed,cap⟩
    have lt : l<xs.length := by omega
    have hs : xs.length-1-l=0 := by omega
    have high : (l != 1)=true := bne_iff_ne.mpr (by omega)
    apply (fact_iff_candidate last).2
    rw [high]
    refine ⟨⟨inc,by omega,lt⟩,by omega,a,a,head,?_,ac,?_⟩
    · rwa [hs,←List.head?_eq_getElem?]
    · unfold Witness
      rw [first_view_empty B ac.le,first_view_empty B le_rfl]
      refine ⟨f,fixed,?_,cap⟩
      intro i x y p q
      have fit := (List.getElem?_eq_some_iff.mp q).1
      have iz : i=0 := by omega
      subst i
      have xe : x=⟨a,le_rfl⟩ := by
        apply Subtype.ext
        apply Option.some.inj (p.symm.trans _)
        rwa [←List.head?_eq_getElem?]
      have ye : y=c := by
        apply Option.some.inj
        rw [List.getLast?_eq_getElem?,show xs.length-1=l by omega] at last
        exact (by simpa only [Nat.zero_add] using (show xs[l]?=some y by simpa only [Nat.zero_add] using q).symm.trans last)
      rw [xe,ye]
      exact cap

/-- A protected earlier boundary and a later critical source leave
two whole omega^omega intervals before the first moved image.
The arithmetic bound is independent of all row predicates. -/
theorem critical_two_gaps {d e c u : Ordinal.{0}} {high : Bool}
    (f : Map Fact e c high) (du : d<u) (ue : u≤e)
    (move : u<(f.fn ⟨u,ue⟩).val)
    (fixed : ∀ x : Point e, x.val<u → (f.fn x).val=x.val) :
    d+Ordinal.omega0^(Ordinal.omega0 : Ordinal)+Ordinal.omega0^(Ordinal.omega0 : Ordinal) ≤
      (f.fn ⟨u,ue⟩).val := by
  have left := critical_source_has_gap f ue move fixed d du
  exact (add_le_add_left left (Ordinal.omega0^(Ordinal.omega0 : Ordinal))).trans
    (critical_image_gap f ue move fixed)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.fact_at_first_cap_iff

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.critical_two_gaps
