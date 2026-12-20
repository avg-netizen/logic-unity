import LogicUnity.CrossRepo.ImageCoreCofinalLiftSupport

/-!
# A uniform alternative for a missing signed type

Take the whole upper tail above one fixed signed core. If a signed
diagram is missing below D, then either every finite diagram from
that tail already occurs positively strictly before the missing
diagram's roof, or the same positive test occurs in arbitrarily late
reached intervals below D whose lower terminal tests differ from
those at D. The discrepancy can be exhibited by finite data.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open ImageCoreEscapeBandAndSignedLimit
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

def Earlier (reg : Reg Ω) (d p : Ω) (H : Finset Ω) : Prop :=
  ∃ f, PosCopy (botI reg) H f ∧ ∀ y ∈ H, d ≤ f y ∧ f y < p

def TraceGap (d e : Ω) : Prop :=
  ∃ H A : Finset Ω, A ⊆ H ∧ Through H A ∧ ¬ (Echo d H A ↔ Echo e H A)

theorem traceGap_iff : TraceGap d e ↔ ¬ (TraceLe d e ∧ TraceLe e d) := by
  constructor
  · rintro ⟨H,A,s,t,g⟩ ⟨u,v⟩
    exact g ⟨u _ _ s t,v _ _ s t⟩
  intro h
  by_contra k
  apply h
  exact ⟨fun H A s t g => by_contra fun z => k ⟨H,A,s,t,fun e => z (e.mp g)⟩,
    fun H A s t g => by_contra fun z => k ⟨H,A,s,t,fun e => z (e.mpr g)⟩⟩

theorem TraceGap.contact (j : TraceGap d e) : Contact d ∨ Contact e := by
  by_contra! k
  exact (traceGap_iff.mp j) ⟨traceLe_of_no_contact k.1,traceLe_of_no_contact k.2⟩

theorem positive_earlier (s : Stopped r) (v : Reach r q) (j : TraceLe D r) (k : TraceLe r D)
    (inside : ∀ x ∈ G, D ≤ x ∧ x ≤ p) (up : D ≤ p) (no : NoSignedCopyIn reg b D G)
    (lo : b < r) (hi : q < D) (pos : PosCopy (botI reg) H h)
    (fit : ∀ x ∈ H, r ≤ h x ∧ h x ≤ q) :
    Earlier reg D p H := by
  have reach : Reach D p := ⟨up,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  obtain ⟨z,l,f,g,w⟩ := missing_longer reg ((least_blocks reg).stopped reg) s
    reach v j k inside no lo hi
  have sub (x) (i : x ∈ H) := Finset.mem_image_of_mem h i
  have m (x) (i : x ∈ H.image h) : r ≤ x ∧ x ≤ q := by
    obtain ⟨a,t,rfl⟩ := Finset.mem_image.mp i
    exact fit _ t
  refine ⟨_,posCopy_comp le_rfl pos sub (posCopy_of_copy (w.copy reg k j m)),?_⟩
  intro y i
  have e := w.out _ (fit _ i).1 (fit _ i).2
  exact ⟨e.1,e.2.trans_lt l⟩

def DifferentIntervals (reg : Reg Ω) (d : Ω) (H : Finset Ω) : Prop :=
  ∀ x < d, ∃ r q, x < r ∧ Stopped r ∧ Reach r q ∧ q < d ∧ TraceGap d r ∧
    ∃ f, PosCopy (botI reg) H f ∧ ∀ y ∈ H, r ≤ f y ∧ f y ≤ q

theorem comparison_or_gap (inside : ∀ x ∈ G, D ≤ x ∧ x ≤ p)
    (up : D ≤ p) (bd : b < D) (no : NoSignedCopyIn reg b D G)
    (m : ∀ x < D, ∃ r q, x < r ∧ Stopped r ∧ Reach r q ∧ q < D ∧
      ∃ f, PosCopy (botI reg) H f ∧ ∀ y ∈ H, r ≤ f y ∧ f y ≤ q) :
    Earlier reg D p H ∨ DifferentIntervals reg D H := by
  by_cases early : Earlier reg D p H
  · exact .inl early
  right
  intro x l
  obtain ⟨r,q,t,s,v,a,h,j,k⟩ := m _ (max_lt l bd)
  refine ⟨r,q,(max_lt_iff.mp t).1,s,v,a,traceGap_iff.mpr ?_,h,j,k⟩
  exact fun k' => early (positive_earlier reg s v k'.1 k'.2 inside up no
    (max_lt_iff.mp t).2 a j k)

theorem supported_or_gap (inside : ∀ x ∈ G, D ≤ x ∧ x ≤ p)
    (up : D ≤ p) (bd : b < D) (no : NoSignedCopyIn reg b D G) (m : Supported D H) :
    Earlier reg D p H ∨ DifferentIntervals reg D H :=
  comparison_or_gap reg inside up bd no (fun _ => m.place reg)

theorem tail_dichotomy :
    ∃ a : Ω, D < a ∧ CoreI a ∧ (Set.Iio a).Countable ∧
      ∀ p, D ≤ p → ∀ G : Finset Ω, (∀ x ∈ G, D ≤ x ∧ x ≤ p) →
      ∀ b < D, NoSignedCopyIn reg b D G →
      (∀ H : Finset Ω, (∀ y ∈ H, a ≤ y) → Earlier reg D p H) ∨
      ∃ H : Finset Ω, (∀ y ∈ H, a ≤ y) ∧ ¬Earlier reg D p H ∧ DifferentIntervals reg D H := by
  obtain ⟨a,l,c,t,m⟩ := common_intervals reg
  refine ⟨a,l,c,t,?_⟩
  intro p up G inside b bd no
  by_cases v : ∀ H : Finset Ω, (∀ y ∈ H, a ≤ y) → Earlier reg D p H
  · exact .inl v
  push Not at v
  obtain ⟨H,s,k⟩ := v
  exact .inr ⟨H,s,k,(comparison_or_gap reg inside up bd no (m H s)).resolve_left k⟩

/-- A single finite positive challenge with no earlier realization
suffices to copy every signed diagram ending at or below p. -/
theorem signed_below (up : D ≤ p) (m : Supported D H)
    (late : ¬Earlier reg D p H) (same : ¬DifferentIntervals reg D H)
    (inside : ∀ x ∈ G, D ≤ x ∧ x ≤ p) (bd : b < D) :
    ∃ f, Copy (botI reg) G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  by_contra k
  exact same ((supported_or_gap reg inside up bd
    (fun f t j => k ⟨f,t,j⟩) m).resolve_left late)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.traceGap_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.supported_or_gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tail_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_below

