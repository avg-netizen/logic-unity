import LogicUnity.CrossRepo.JointPinsCardinalPositions

/-!
# Intrinsic suborders and the signs of the recovered map

For an isomorphism out of a reflecting hull, the signed diagram is
equivalent to membership of its target in the existing Carrier class.
Hence the same position test works for bare order and for all signs.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

open PairSlots (Reflect)
open Products (Carrier)
variable {H B : Set (IterUlt M)} {r : IterUlt M → IterUlt M}

theorem suborder_iff (v : Reflect H) :
    DiagramOn H r ↔ Elementary (r ∘ (Subtype.val : H → I)) ∧
      ∀ n (x y : ℕ → H), E n x y ↔
        E n (r ∘ Subtype.val ∘ x) (r ∘ Subtype.val ∘ y) := by
  classical
  constructor
  · intro d
    refine ⟨?_,?_⟩
    · intro φ x
      exact (d.formulas φ (Subtype.val ∘ x) (fun i _ => (x i).property)).symm.trans
        (v.incl φ x)
    intro n x y
    exact (v.rows n x y).trans (d.rows n _ _
      (fun i _ => ⟨(x i).property,(y i).property⟩))
  rintro ⟨t,h⟩
  let f (x : I) : H := if m : x ∈ H then ⟨x,m⟩ else v.point 0
  have u (x : I) (m : x ∈ H) : (f x).val = x := by simp [f,m]
  constructor
  · intro φ x m
    let a := f ∘ x
    have ex (i) (l : i < bd φ) : (a i).val = x i := u _ (m i l)
    exact (sat_congr φ (v:=Subtype.val ∘ a) (w:=x) ex).symm.trans
      ((v.incl φ a).trans ((t φ a).symm.trans
        (sat_congr φ fun i l => congrArg r (ex i l))))
  intro n x y m
  let a := f ∘ x
  let b := f ∘ y
  have ex (i) (l : i ≤ n) : (a i).val = x i := u _ (m i l).1
  have ey (i) (l : i ≤ n) : (b i).val = y i := u _ (m i l).2
  have l := (v.rows n a b).symm.trans (h n a b)
  exact ⟨fun w => (l.mp (E.congr w (fun i t' => (ex i t').symm)
      (fun i t' => (ey i t').symm))).congr
      (fun i t' => congrArg r (ex i t')) (fun i t' => congrArg r (ey i t')),
    fun w => (l.mpr (E.congr w (fun i t' => congrArg r (ex i t').symm)
      (fun i t' => congrArg r (ey i t').symm))).congr ex ey⟩

theorem iso_carrier_iff (v : Reflect H) (e : H ≃o B)
    (eq : ∀ x : H, r x.val = (e x).val) : DiagramOn H r ↔ Carrier B := by
  have upH (x : H) : ∃ y, x < y := by
    obtain ⟨n,l⟩ := v.cofinal x
    exact ⟨_,l⟩
  have upB (x : B) : ∃ y, x < y := by
    obtain ⟨z,rfl⟩ := e.surjective x
    obtain ⟨u,l⟩ := upH z
    exact ⟨_,e.strictMono l⟩
  have E₁ : (Subtype.val : B → I) = (r ∘ Subtype.val) ∘ e.symm := by
    funext z
    exact (congrArg Subtype.val (e.apply_symm_apply z).symm).trans (eq _).symm
  have E₂ : r ∘ (Subtype.val : H → I) = Subtype.val ∘ e := funext eq
  rw [suborder_iff v]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · rw [E₁]
      exact a.comp (Products.iso_elementary e.symm upB)
    intro n x y
    rw [E₁]
    exact (Products.iso_rows e.symm n x y).trans (b _ _ _)
  intro w
  refine ⟨?_,?_⟩
  · rw [E₂]
    exact w.incl.comp (Products.iso_elementary e upH)
  intro n x y
  change E n x y ↔ E n ((r ∘ Subtype.val) ∘ x) ((r ∘ Subtype.val) ∘ y)
  rw [E₂]
  exact (Products.iso_rows e n x y).trans (w.pins n _ _)

theorem range_iso (m : StrictMonoOn r H) :
    ∃ (B : Set I) (e : H ≃o B), ∀ x : H, r x.val = (e x).val := by
  let f (x : H) := r x.val
  have t : StrictMono f := fun _ _ l => m (Subtype.property _) (Subtype.property _) l
  exact ⟨Set.range f,t.orderIso f,fun _ => rfl⟩

theorem observed_iso (v : Reflect H) (e : H ≃o B)
    (eq : ∀ x : H, r x.val = (e x).val)
    (w : ∀ z, k z ∈ H → r (k z) = prescribed M z) :
    ∃ b : Set.MapsTo (prescribed M) H B, observed b = requested v := by
  have l (x : H) : (e (source v x)).val = prescribed M x.val :=
    (eq _).symm.trans (w _ (source v x).property)
  have b : Set.MapsTo (prescribed M) H B := by
    intro x hx
    exact (l ⟨x,hx⟩) ▸ (e (source v ⟨x,hx⟩)).property
  exact ⟨b,(matched_iff v b).mpr ⟨e,fun x => Subtype.ext (l x)⟩⟩

theorem order_positions (v : Reflect H) :
    GapTest H ↔ requested v ∈ positions H (fun _ => True) := by
  constructor
  · rintro ⟨r,m,w⟩
    obtain ⟨B,e,t⟩ := range_iso m
    obtain ⟨b,h⟩ := observed_iso v e t w
    exact ⟨B,b,trivial,h⟩
  rintro ⟨B,b,_,h⟩
  obtain ⟨e,t⟩ := (matched_iff v b).mp h
  obtain ⟨r,w,_,m⟩ := extend_iso v b e t
  exact ⟨r,m,fun z _ => w z⟩

theorem signed_positions (v : Reflect H) :
    Signed H ↔ requested v ∈ positions H Carrier := by
  constructor
  · rintro ⟨r,d,w⟩
    have m : StrictMonoOn r H := fun _ a _ b => (d.order a b).mp
    obtain ⟨B,e,t⟩ := range_iso m
    obtain ⟨b,h⟩ := observed_iso v e t (fun z _ => w z)
    exact ⟨B,b,(iso_carrier_iff v e t).mp d,h⟩
  rintro ⟨B,b,c,h⟩
  obtain ⟨e,t⟩ := (matched_iff v b).mp h
  obtain ⟨r,w,q,_⟩ := extend_iso v b e t
  exact ⟨r,(iso_carrier_iff v e q).mpr c,w⟩

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.suborder_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.iso_carrier_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.observed_iso
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.order_positions
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.signed_positions
