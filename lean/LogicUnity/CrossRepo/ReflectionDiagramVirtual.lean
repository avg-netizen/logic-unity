import LogicUnity.CrossRepo.ReflectionDiagramRecursion
import LogicUnity.CrossRepo.ReflectionDiagramElementaryGame

/-! The canonical two-phase diagram defined by a ground game, even on an
uncountable ordinal. The game agrees with the original elementary-map
recursion on countable carriers. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

open ReflectionCompletion.ShapedFacts DiagramGame DiagramElementaryGame DiagramRecursion

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Fixed initial cut, the finite row pins, and the endpoint. -/
def allowed {e c : Ω} (a : Ω) (xs : List Ω) (l : ℕ) (x : Point e) (y : Point c) : Prop :=
  (x.val < a → y.val = x.val) ∧
  (∀ i z, xs[i]? = some x.val → xs[i+l]? = some z → y.val = z) ∧
  (x.val = e → y.val = c)

noncomputable def request {e c : Ω} (R₀ : Data (Point e)) (R₁ : Data (Point c))
    (a : Ω) (xs : List Ω) (l : ℕ) : Arena (Position (Point e) (Point c)) (Point e) (Point c) :=
  @arena DiagramLanguage.language (Point e) (Point c)
    (DiagramLanguage.structureOf R₀) (DiagramLanguage.structureOf R₁) (allowed a xs l)

def Test {e c : Ω} (R₀ : Data (Point e)) (R₁ : Data (Point c))
    (a : Ω) (xs : List Ω) (l : ℕ) : Prop := ¬ Losing (request R₀ R₁ a xs l) []

omit [WellFoundedLT Ω] in
theorem test_iff_witness {e c : Ω} [Countable (Point e)]
    (R₀ : Data (Point e)) (R₁ : Data (Point c)) (a : Ω) (xs : List Ω) (l : ℕ) :
    Test R₀ R₁ a xs l ↔ Witness R₀ R₁ a xs l := by
  letI : Nonempty (Point e) := ⟨⟨e,le_rfl⟩⟩
  letI := DiagramLanguage.structureOf R₀
  letI := DiagramLanguage.structureOf R₁
  rw [Test,request,not_losing_iff_map]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,fun x => (h x).1,fun i x z => (h x).2.1 i z,(h ⟨e,le_rfl⟩).2.2 rfl⟩
  · rintro ⟨f,h⟩
    refine ⟨f,fun x => ⟨h.fixed x,fun i z => h.row i x z,?_⟩⟩
    intro hx
    obtain rfl : x = ⟨e,le_rfl⟩ := Subtype.ext hx
    exact h.cap

def Candidate (R : Data Ω) (c : Ω) (xs : List Ω) (l : ℕ) (high : Bool) : Prop :=
  Shape xs l ∧ 3 ≤ xs.length ∧
  ∃ a e, xs.head? = some a ∧ xs[xs.length - 1 - l]? = some e ∧ e < c ∧
    Test (view R e high) (view R c high) a xs l

omit [WellFoundedLT Ω] in
theorem candidate_eq [Countable Ω] (R : Data Ω) (c : Ω) (xs : List Ω) (l : ℕ) (high : Bool) :
    Candidate R c xs l high = candidate R c xs l high := by
  simp only [Candidate,candidate,test_iff_witness]

def Early (c : Ω) (prev : ∀ d < c, Data Ω) (xs : List Ω) : Prop :=
  Candidate (older c prev) c xs 1 false

def AfterEarly (c : Ω) (prev : ∀ d < c, Data Ω) : Data Ω :=
  fun xs l => older c prev xs l ∨ (xs.getLast? = some c ∧ l = 1 ∧ Early c prev xs)

def Step (c : Ω) (prev : ∀ d < c, Data Ω) : Data Ω :=
  fun xs l => if l = 1 then Early c prev xs else Candidate (AfterEarly c prev) c xs l true

noncomputable def AtTop (c : Ω) : Data Ω := wellFounded_lt.fix Step c

def Fact : Data Ω := fun xs l => match xs.getLast? with
  | none => False
  | some c => AtTop c xs l

theorem unfold_atTop (c : Ω) : AtTop c = Step c (fun d _ => AtTop d) :=
  wellFounded_lt.fix_eq _ _

omit [WellFoundedLT Ω] in
theorem step_eq [Countable Ω] {c : Ω} (prev : ∀ d < c, Data Ω) :
    Step c prev = DiagramRecursion.step c prev := by
  have early_eq : Early c prev = DiagramRecursion.early c prev := by
    funext xs
    exact candidate_eq (older c prev) c xs 1 false
  have after_eq : AfterEarly c prev = afterEarly c prev := by
    funext xs l
    rw [AfterEarly, afterEarly, early_eq]
  funext xs l
  simp only [Step,DiagramRecursion.step,candidate_eq,early_eq,after_eq]

/-- The unconditional full diagram used by the Lean certificate adapters
is exactly the virtual diagram on a countable order. -/
theorem fact_eq [Countable Ω] : Fact (Ω := Ω) = DiagramRecursion.Fact := by
  have all (c : Ω) : AtTop c = DiagramRecursion.atTop c := by
    induction c using WellFoundedLT.induction with
    | ind c ih =>
      rw [unfold_atTop,DiagramRecursion.unfold_atTop,step_eq]
      congr 1
      funext d h
      exact ih d h
  funext xs l
  cases hx : xs.getLast? with
  | none => simp [Fact,DiagramRecursion.Fact,hx]
  | some d => simp [Fact,DiagramRecursion.Fact,hx,all d]

theorem virtual_older_iff {c : Ω} {xs : List Ω} {l : ℕ}
    (below : ∀ t, xs.getLast? = some t → t < c) :
    older c (fun d _ => AtTop d) xs l ↔ Fact xs l := by
  unfold older Fact
  cases hx : xs.getLast? with
  | none => simp
  | some d =>
    have dh := below d hx
    exact ⟨by rintro ⟨t,eq,lt,f⟩; cases eq; exact f,
      fun f => ⟨d,rfl,dh,f⟩⟩

theorem virtual_afterEarly_iff {c : Ω} {xs : List Ω} {l : ℕ}
    (bound : ∀ t, xs.getLast? = some t → t < c ∨ t = c ∧ l = 1) :
    AfterEarly c (fun d _ => AtTop d) xs l ↔ Fact xs l := by
  cases hx : xs.getLast? with
  | none => simp [AfterEarly,older,Fact,hx]
  | some d =>
    rcases bound d hx with lt | ⟨rfl,rfl⟩
    · rw [AfterEarly,virtual_older_iff (by intro t h; rw [hx] at h; cases h; exact lt)]
      simp [hx,ne_of_lt lt]
    · have eqFact : Fact xs 1 ↔ Early d (fun d _ => AtTop d) xs := by
        unfold Fact
        rw [hx]
        change AtTop d xs 1 ↔ _
        rw [unfold_atTop, Step, if_pos rfl]
      rw [eqFact]
      simp [AfterEarly, older, hx]

omit [WellFoundedLT Ω] in
private theorem last_bound {d : Ω} {xs : List (Point d)} {t : Ω}
    (h : (xs.map Subtype.val).getLast? = some t) : t ≤ d := by
  have mem := List.mem_of_getLast? h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
  exact w.prop

omit [WellFoundedLT Ω] in
private theorem last_lt {d : Ω} {xs : List (Point d)} {t : Ω}
    (inside : ∀ x ∈ xs, x.val < d)
    (h : (xs.map Subtype.val).getLast? = some t) : t < d := by
  have mem := List.mem_of_getLast? h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  exact inside w hw

/-- At each view in the recursion the interpreted predicate agrees
with the globally defined fact, with exactly that view's mask. -/
theorem virtual_older_view_at {e c : Ω} (lt : e < c) (high : Bool) :
    view (older c (fun d _ => AtTop d)) e high = view Fact e high := by
  funext xs l
  unfold view
  rw [virtual_older_iff (fun _ h => (last_bound h).trans_lt lt)]

theorem virtual_low_view_at (c : Ω) :
    view (older c (fun d _ => AtTop d)) c false = view Fact c false := by
  funext xs l
  apply propext
  simp only [view, Bool.false_eq_true, false_and, or_false]
  apply and_congr_left
  intro inside
  exact virtual_older_iff (fun _ h => last_lt inside h)

theorem virtual_high_view_at {e c : Ω} (le : e ≤ c) (high : Bool) :
    view (AfterEarly c (fun d _ => AtTop d)) e high = view Fact e high := by
  funext xs l
  apply propext
  unfold view
  apply and_congr_left
  intro mask
  apply virtual_afterEarly_iff
  intro t ht
  rcases mask with small | ⟨_,rfl⟩
  · exact Or.inl ((last_lt small ht).trans_le le)
  · rcases lt_or_eq_of_le ((last_bound ht).trans le) with lt | eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq,rfl⟩

/-- Every globally true fact has a pinned elementary map of the
globally interpreted (but clipped) views. -/
theorem virtual_fact_iff_candidate {xs : List Ω} {c : Ω} {l : ℕ}
    (endp : xs.getLast? = some c) :
    Fact xs l ↔ Candidate Fact c xs l (l != 1) := by
  classical
  unfold Fact
  rw [endp]
  change AtTop c xs l ↔ _
  rw [unfold_atTop, Step]
  by_cases one : l = 1
  · subst l
    simp only [Early]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply exists_congr
    intro a
    apply exists_congr
    intro e
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply and_congr_right
    intro he
    rw [virtual_older_view_at he,virtual_low_view_at c]
    rfl
  · simp only [if_neg one, bne_iff_ne.mpr one]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply exists_congr
    intro a
    apply exists_congr
    intro e
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply and_congr_right
    intro he
    rw [virtual_high_view_at he.le,virtual_high_view_at le_rfl]
    rfl

omit [WellFoundedLT Ω] in
/-- Exact agreement on the phases earlier than the next candidate. -/
private theorem same_view {R S : Data Ω} {e c : Ω} {high : Bool} (ec : e ≤ c)
    (old : ∀ xs l d, xs.getLast? = some d → d < c → (R xs l ↔ S xs l))
    (low : high = true → ∀ xs, xs.getLast? = some c → (R xs 1 ↔ S xs 1))
    (empty : ∀ l, R [] l ↔ S [] l) :
    view R e high = view S e high := by
  funext xs l
  apply propext
  unfold view
  apply and_congr_left
  intro visible
  let ys := xs.map Subtype.val
  cases h : ys.getLast? with
  | none =>
    have nil : ys = [] := List.getLast?_eq_none_iff.mp h
    rw [show xs.map Subtype.val = [] from nil]
    exact empty l
  | some d =>
    rcases visible with cut | ⟨high',rfl⟩
    · exact old _ _ _ h ((last_lt cut h).trans_le ec)
    · rcases lt_or_eq_of_le ((last_bound h).trans ec) with lt | rfl
      · exact old _ _ _ h lt
      · exact low high' _ h

/-- The coupled lower-top / same-top step-one rule determines the entire
virtual diagram, even on an uncountable order. -/
theorem unique {R : Data Ω} (empty : ∀ l, ¬ R [] l)
    (rule : ∀ xs c l, xs.getLast? = some c → (R xs l ↔ Candidate R c xs l (l != 1))) :
    R = Fact := by
  have empty_agree (l : ℕ) : R [] l ↔ Fact (Ω := Ω) [] l := by
    simp [empty,Fact]
  have all (c : Ω) : ∀ xs l, xs.getLast? = some c → (R xs l ↔ Fact xs l) := by
    induction c using WellFoundedLT.induction with
    | ind c ih =>
      have old xs l d (h : xs.getLast? = some d) (dc : d < c) := ih d dc xs l h
      have cmp (xs : List Ω) (l : ℕ) (low : (l != 1) = true →
          ∀ ys, ys.getLast? = some c → (R ys 1 ↔ Fact ys 1)) :
          Candidate R c xs l (l != 1) ↔ Candidate Fact c xs l (l != 1) := by
        unfold Candidate
        apply and_congr_right
        intro _
        apply and_congr_right
        intro _
        apply exists_congr
        intro a
        apply exists_congr
        intro e
        apply and_congr_right
        intro _
        apply and_congr_right
        intro _
        apply and_congr_right
        intro ec
        rw [same_view ec.le old low empty_agree,same_view le_rfl old low empty_agree]
      have atOne (xs : List Ω) (h : xs.getLast? = some c) : R xs 1 ↔ Fact xs 1 :=
        (rule xs c 1 h).trans ((cmp xs 1 (by simp)).trans (virtual_fact_iff_candidate h).symm)
      intro xs l h
      exact (rule xs c l h).trans ((cmp xs l (fun _ => atOne)).trans
        (virtual_fact_iff_candidate h).symm)
  funext xs l
  apply propext
  cases h : xs.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp h]
    exact empty_agree l
  | some c => exact all c xs l h

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.test_iff_witness
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.fact_eq

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.virtual_fact_iff_candidate

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramVirtual.unique
