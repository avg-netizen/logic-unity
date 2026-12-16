import LogicUnity.CrossRepo.ReflectionDiagramSuitableCore
import LogicUnity.CrossRepo.ReflectionDiagramExcessObstruction
import LogicUnity.CrossRepo.ReflectionCriticalClip

namespace LogicUnity.CrossRepo.G35MembershipHullHeight

open Ordinal Order Set
open ReflectionCertificates.DiagramRecursion

abbrev O := Ordinal.{0}

/-- Canonical ordinal comparison obtained by collapsing two nested
sets. No elementarity is assumed just from having these order isomorphisms. -/
noncomputable def nestedTransport {A B : Set O} {α β : O}
    (ab : A ⊆ B) (a : A ≃o Set.Iio α) (b : B ≃o Set.Iio β) :
    Set.Iio α ↪o Set.Iio β where
  toFun x := b ⟨(a.symm x).val,ab (a.symm x).prop⟩
  inj' := by
    intro x y h
    apply a.symm.injective
    exact Subtype.ext (congrArg (fun z : B => z.val) (b.injective h))
  map_rel_iff' := by
    intro x y
    exact b.le_iff_le.trans a.symm.le_iff_le

theorem pasted_pin {A B : Set O} {α β : O}
    (ab : A ⊆ B) (a : A ≃o Set.Iio α) (b : B ≃o Set.Iio β)
    {w : O} (hw : w ∈ A) :
    nestedTransport ab a b (a ⟨w,hw⟩) = b ⟨w,ab hw⟩ := by
  simp [nestedTransport]

/-- An increasing map between ordinal initial segments is extensive,
even without elementarity. -/
theorem ordinal_transport_extensive {α β : O} (j : Set.Iio α ↪o Set.Iio β)
    (x : Set.Iio α) : x.val ≤ (j x).val := by
  have key : ∀ u : O, ∀ hu : u < α, u ≤ (j ⟨u,hu⟩).val := by
    intro u
    induction u using Ordinal.lt_wf.induction with
    | _ u ih =>
      intro hu
      by_contra! less
      let y : Set.Iio α := ⟨(j ⟨u,hu⟩).val,less.trans hu⟩
      have p : y < (⟨u,hu⟩ : Set.Iio α) := less
      have le := ih y.val less y.prop
      have lt : (j y).val < y.val := j.strictMono p
      exact le.not_gt lt
  exact key x.val x.prop

/-- The first moved image can lie in the source iff the source height
passes that named pin. If not, no moved image lies anywhere in the source. -/
theorem incidence_iff {α β : O} (j : Set.Iio α ↪o Set.Iio β)
    {a b : O} (ha : a < α) (pin : (j ⟨a,ha⟩).val = b) :
    (∃ x : Set.Iio α, a ≤ x.val ∧ (j x).val < α) ↔ b < α := by
  constructor
  · rintro ⟨x,hx,hi⟩
    have hm : (j ⟨a,ha⟩).val ≤ (j x).val := j.monotone (show (⟨a,ha⟩ : Set.Iio α) ≤ x from hx)
    rw [pin] at hm
    exact hm.trans_lt hi
  · intro bα
    exact ⟨⟨a,ha⟩,le_rfl,pin.symm ▸ bα⟩

/-- Named-hull barrier persists under all further increasing ordinal
transports, not just one truncation. -/
theorem compound_no_incidence {α β γ : O}
    (j : Set.Iio α ↪o Set.Iio β) (k : Set.Iio β ↪o Set.Iio γ)
    {a b : O} (ha : a < α) (pin : (j ⟨a,ha⟩).val = b) (named : α ≤ b)
    {x : Set.Iio α} (hx : a ≤ x.val) :
    α ≤ (k (j x)).val := by
  have h₁ : b ≤ (j x).val := pin ▸ (j.monotone (show (⟨a,ha⟩ : Set.Iio α) ≤ x from hx))
  exact named.trans (h₁.trans (ordinal_transport_extensive k (j x)))

/-- Hypothesis supplied by a membership-elementary comparison when
the capped canonical diagram definitions are absolute. This is not
a consequence of mere ordinal order-preservation. -/
def HasHighCaps {α β : O} (j : Set.Iio α ↪o Set.Iio β) : Prop :=
  ∀ z : Set.Iio α, ∃ g : Map Fact z.val (j z).val true,
    ∀ x : Point z.val, (g.fn x).val = (j ⟨x.val,(show x.val ≤ z.val from x.prop).trans_lt z.prop⟩).val

theorem suitable_if_height_crosses {α β a b : O} (j : Set.Iio α ↪o Set.Iio β)
    (ha : a < α) (ab : a < b) (bα : b < α)
    (fix : ∀ x : Set.Iio α, x.val < a → (j x).val = x.val)
    (pin : (j ⟨a,ha⟩).val = b) (hc : HasHighCaps j) :
    Fact [a,a+1,b,b+1,(j ⟨b,bα⟩).val] 2 := by
  obtain ⟨g,hg⟩ := hc ⟨b,bα⟩
  have bJ : (j ⟨a,ha⟩).val < (j ⟨b,bα⟩).val := j.strictMono
    (show (⟨a,ha⟩ : Set.Iio α) < ⟨b,bα⟩ from ab)
  rw [pin] at bJ
  exact suitable_five_of_one_overlap ab bJ g
    (fun x hx => (hg x).trans (fix _ hx))
    ((hg ⟨a,ab.le⟩).trans pin) (hg ⟨b,show b ≤ b from le_rfl⟩)

/-- If the source height is a limit, internal overlap also gives the
spare successor, hence the normalized six-point excess fact. -/
theorem excess_if_height_crosses {α β a b : O} (j : Set.Iio α ↪o Set.Iio β)
    (lim : IsSuccLimit α) (ha : a < α) (ab : a < b) (bα : b < α)
    (fix : ∀ x : Set.Iio α, x.val < a → (j x).val = x.val)
    (pin : (j ⟨a,ha⟩).val = b) (hc : HasHighCaps j) :
    Fact [a,a+1,b,b+1,(j ⟨b,bα⟩).val,(j ⟨b,bα⟩).val+1] 2 := by
  have next : b+1 < α := by simpa only [succ_eq_add_one] using lim.succ_lt bα
  obtain ⟨g,hg⟩ := hc ⟨b+1,next⟩
  have hit : (g.fn ⟨a,ab.le.trans le_self_add⟩).val = b :=
    (hg _).trans pin
  have h : Fact [a,a+1,b,b+1,(g.fn ⟨b,show b ≤ b+1 from le_self_add⟩).val,
      (g.fn ⟨b,show b ≤ b+1 from le_self_add⟩).val+1] 2 :=
    excess_six_exact ab (lt_add_one b) g (fun x hx => (hg x).trans (fix _ hx)) hit
  simpa only [hg ⟨b,show b ≤ b+1 from le_self_add⟩] using h

/-- Even a named *cover* of the earlier hull suffices. This version
needs only an order embedding of the old ordinal part into the cover's
collapsed order type. -/
theorem covered_height_le {α η : O} (cover : Set.Iio α ↪o Set.Iio η) : α ≤ η := by
  by_contra! lt
  let x : Set.Iio α := ⟨η,lt⟩
  exact (not_le_of_gt (cover x).prop) (ordinal_transport_extensive cover x)

theorem named_cover_blocks {α β η a b : O}
    (j : Set.Iio α ↪o Set.Iio β) (cover : Set.Iio α ↪o Set.Iio η)
    (ηb : η ≤ b) (ha : a < α) (pin : (j ⟨a,ha⟩).val = b) :
    ¬ ∃ x : Set.Iio α, a ≤ x.val ∧ (j x).val < α :=
  fun h => ((incidence_iff j ha pin).1 h).not_ge ((covered_height_le cover).trans ηb)

end LogicUnity.CrossRepo.G35MembershipHullHeight

#print axioms LogicUnity.CrossRepo.G35MembershipHullHeight.pasted_pin
#print axioms LogicUnity.CrossRepo.G35MembershipHullHeight.ordinal_transport_extensive
#print axioms LogicUnity.CrossRepo.G35MembershipHullHeight.incidence_iff
#print axioms LogicUnity.CrossRepo.G35MembershipHullHeight.compound_no_incidence
#print axioms LogicUnity.CrossRepo.G35MembershipHullHeight.suitable_if_height_crosses
#print axioms LogicUnity.CrossRepo.G35MembershipHullHeight.excess_if_height_crosses
#print axioms LogicUnity.CrossRepo.G35MembershipHullHeight.named_cover_blocks

