import LogicUnity.CrossRepo.WindowPowerCharts
import LogicUnity.CrossRepo.WindowEnumerated

/-! Any enumerated linear order can be the predecessor order of one
named cut, even with exactly preserved individually signed-minimal
reflection charts at every finite width. The input order is not assumed
well founded. -/
namespace LogicUnity.CrossRepo.Window.Enumerated
open Ordinal OriginalProblems.Patterns Proofs.N61
open LogicUnity.CrossRepo.Window.Machine

variable {α : Type} [LinearOrder α]

namespace Atlas
variable (A : Atlas α)

def code (x : Site A.size) : α := A.read x.1 x.2

theorem code_read_at (x : Site A.size) {w : ℕ} (le : x.1 ≤ w) :
    A.read w ⟨A.machine.address x w,A.coherent.address_valid x le⟩ = A.code x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  have eq : A.machine.address x (x.1+m) = (A.embed x.1 m x.2).val := by
    simp only [address,Nat.add_sub_cancel_left]
    exact A.lift_eq _ _ _
  exact (congrArg (A.read (x.1+m)) (Fin.ext eq)).trans (A.read_embed _ _ _)

theorem precedes_code (x y : Site A.size) :
    A.machine.Before x y ↔ A.code x < A.code y := by
  let w := max x.1 y.1
  have hx : x.1 ≤ w := le_max_left _ _
  have hy : y.1 ≤ w := le_max_right _ _
  rw [A.coherent.before_iff_at hx hy,← A.code_read_at x hx,← A.code_read_at y hy]
  change (⟨A.machine.address x w,A.coherent.address_valid x hx⟩ : Fin (A.size w)) <
    ⟨A.machine.address y w,A.coherent.address_valid y hy⟩ ↔ _
  exact ((A.read w).lt_iff_lt).symm

theorem read_accessible (sur : Function.Surjective A.code) (x : Site A.size) :
    Acc (· < ·) (A.code x) ↔ Acc A.machine.Before x := by
  constructor
  · intro h
    suffices ∀ a, Acc (· < ·) a → ∀ y, a = A.code y → Acc A.machine.Before y from
      this _ h _ rfl
    intro a ha
    induction ha with
    | intro a _ ih =>
      rintro y rfl
      exact .intro y (fun t ht => ih _ ((A.precedes_code t y).1 ht) _ rfl)
  · intro h
    induction h with
    | intro x _ ih =>
      refine .intro _ ?_
      intro a ha
      obtain ⟨t,rfl⟩ := sur a
      exact ih _ ((A.precedes_code t x).2 ha)

end Atlas

/-- A named last code, present from stage zero; all later codes are the
enumerated input's points, with no assumption on their order type. -/
def topAtlas (enum : ℕ → α) : Atlas (WithTop α) :=
  ofEnumeration {⊤} fun n => (enum n : WithTop α)

theorem topAtlas_code_onto {enum : ℕ → α} (sur : Function.Surjective enum) :
    Function.Surjective (topAtlas enum).code := by
  intro a
  have mem : a ∈ ({⊤} : Finset (WithTop α)) ∨
      a ∈ Set.range (fun n => (enum n : WithTop α)) := by
    induction a using WithTop.recTopCoe with
    | top => exact Or.inl (Finset.mem_singleton_self _)
    | coe a =>
      obtain ⟨n,rfl⟩ := sur a
      exact Or.inr ⟨n,rfl⟩
  obtain ⟨n,h⟩ := (mem_ever _ _ a).2 mem
  exact ⟨⟨n,(topAtlas enum).slot n h⟩,(topAtlas enum).read_slot n h⟩

private def topSite (enum : ℕ → α) : Site (topAtlas enum).size :=
  ⟨0,⟨0,by simp [Atlas.size,topAtlas,ofEnumeration,accumulated]⟩⟩

private theorem topCode (enum : ℕ → α) : (topAtlas enum).code (topSite enum) = ⊤ :=
  Finset.mem_singleton.mp ((topAtlas enum).read_mem 0 (topSite enum).2)

private theorem top_acc_iff :
    Acc (· < · : WithTop α → WithTop α → Prop) ⊤ ↔ WellFounded (· < · : α → α → Prop) := by
  have sub {a : α} (h : Acc (· < · : WithTop α → WithTop α → Prop) (a : WithTop α)) :
      Acc (· < ·) a := by
    suffices ∀ x : WithTop α, Acc (· < ·) x → ∀ y : α, (y : WithTop α) = x → Acc (· < ·) y from
      this _ h a rfl
    intro x hx
    induction hx with
    | intro x _ ih =>
      rintro a rfl
      exact .intro a (fun b hb => ih (b : WithTop α) (WithTop.coe_lt_coe.2 hb) b rfl)
  constructor
  · intro h
    exact ⟨fun a => sub (h.inv (WithTop.coe_lt_top a))⟩
  · intro h
    have place (a : α) : Acc (· < · : WithTop α → WithTop α → Prop) (a : WithTop α) := by
      induction a using h.induction with
      | h a ih =>
        refine .intro _ ?_
        intro y hy
        induction y using WithTop.recTopCoe with
        | top => exact (not_lt_of_ge le_top hy).elim
        | coe y => exact ih y (WithTop.coe_lt_coe.1 hy)
    refine .intro _ ?_
    intro y hy
    induction y using WithTop.recTopCoe with
    | top => exact (lt_irrefl _ hy).elim
    | coe y => exact place y

/-- The rank problem for this single fixed initial cut is exactly
well-foundedness of the input order. All its finite signed tables
are independently minimal and every relocation is signed exact. -/
theorem coded_top_iff (enum : ℕ → α) (sur : Function.Surjective enum) :
    (∃ a, (topAtlas enum).machine.Rank (.cut 0 0) a) ↔ WellFounded (· < · : α → α → Prop) := by
  have h := (topAtlas enum).coherent.rank_iff_before (topSite enum)
  change (∃ a, (topAtlas enum).machine.Rank (.cut 0 0) a) ↔ _ at h
  rw [h, ← (topAtlas enum).read_accessible (topAtlas_code_onto sur),topCode,top_acc_iff]

/-- For a well-order, the initial code has rank exactly its order type,
not merely some rank bounded by a supplied ordinal. -/
noncomputable def typeValue [WellFoundedLT α] : WithTop α ↪o Ordinal.{0} :=
  OrderEmbedding.ofStrictMono
    (WithTop.recTopCoe (Ordinal.type (· < · : α → α → Prop))
      (Ordinal.typein (· < · : α → α → Prop))) (by
    intro x y h
    induction x using WithTop.recTopCoe with
    | top => exact (not_lt_of_ge le_top h).elim
    | coe a =>
      induction y using WithTop.recTopCoe with
      | top => exact Ordinal.typein_lt_type _ _
      | coe b => exact (Ordinal.typein_lt_typein _).2 (WithTop.coe_lt_coe.1 h))

theorem coded_top_exact (enum : ℕ → α) (sur : Function.Surjective enum)
    [WellFoundedLT α] :
    (topAtlas enum).machine.Rank (.cut 0 0) (Ordinal.type (· < · : α → α → Prop)) := by
  let A := topAtlas enum
  let x := topSite enum
  have eq : typeValue (A.read x.1 x.2) = Ordinal.type (· < · : α → α → Prop) := by
    change typeValue (A.code x) = _
    rw [topCode]
    rfl
  have r := A.rank_of_cover (typeValue (α := α)) x.1 x.2 (by
    intro b hb
    rw [eq] at hb
    obtain ⟨a,e⟩ := Ordinal.typein_surj (· < · : α → α → Prop) hb
    obtain ⟨y,ey⟩ := topAtlas_code_onto sur (a : WithTop α)
    refine ⟨y.1,y.2,?_⟩
    change typeValue (A.code y) = b
    rw [ey]
    exact e)
  rwa [eq] at r

theorem signed_order_encoding {R : Rows} (hR : presents (· ≤ 1) true R)
    (enum : ℕ → α) (sur : Function.Surjective enum) :
    let A := topAtlas enum
    (∀ n, SignedMinimal R 1 true (signedDiagram R 1 true (powerChart (A.size n)))
      (powerChart (A.size n))) ∧ PowerExact A.machine R A.coherent ∧
    ((∃ a, A.machine.Rank (.cut 0 0) a) ↔ WellFounded (· < · : α → α → Prop)) :=
  ⟨fun _ => powerChart_minimal R _, (topAtlas enum).coherent.power_exact hR,
    coded_top_iff enum sur⟩

end LogicUnity.CrossRepo.Window.Enumerated
