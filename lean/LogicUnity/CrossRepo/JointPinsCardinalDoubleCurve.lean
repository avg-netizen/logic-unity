import LogicUnity.CrossRepo.JointPinsCardinalDoubleCut

/-!
# A common cofinal scale below each upper unary value

The increasing map from the measured order lifts at slot i to
a strictly increasing map on the entire interval below seed i.
Both the domain and the output are natural under all shifts.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Double
open Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}
variable {a b d t : IterUlt M} {k m : ℕ}
open Full.Thin (trim)
variable {B : Columns.Tails Ω}

def Curve (z : I) (u : Ω → Ω → Ω) :=
  StrictMono (fun a => unaryAt M 0 (u a)) ∧
    (∀ a, unaryAt M 0 (u a) < z) ∧ ∀ x < z, ∃ a, x < unaryAt M 0 (u a)

theorem Gap.curve (v : Gap z t) : ∃ u, Curve z u := by
  obtain ⟨f,h,l,k⟩ := v.limit
  choose u p using fun a => below_unary ((l a).trans v.band.2)
  refine ⟨u,?_,fun a => (p a).trans_lt (l a),?_⟩
  · exact fun a b m => ((p a).trans_lt (h m)).trans_eq (p b).symm
  intro x m
  obtain ⟨a,d⟩ := k _ m
  exact ⟨a,d.trans_eq (p a).symm⟩

open Classical in
noncomputable def graph (z : I) :=
  if h : ∃ u, Curve z u then h.choose else fun (_ : Ω) => id

theorem Gap.graph (v : Gap z t) : Curve z (Double.graph z) := by
  rw [Double.graph,dif_pos v.curve]
  exact v.curve.choose_spec

noncomputable def run (z : I) (i : ℕ) (x : I) :=
  AnySlot.lift (fun b a _ => graph z a b) i x x

theorem read (z : I) (i : ℕ) (x : I) :
    AE M {w | val (run z i x) w = graph z (val x w) (w i)} :=
  AnySlot.read (fun b a _ => graph z a b) i x x

theorem natural (a : StrictMono p) (z : I) (i : ℕ) (x : I) :
    shift M _ a (run z i x) = run z (p i) (shift M _ a x) := by
  apply (eq_iff_ae _ _).mpr
  refine (((val_shift a (run z i x)).inter (ae_comp a (read z i x))).inter
    ((val_shift a x).inter (read z (p i) (shift M _ a x)))).mono ?_
  rintro w ⟨⟨l,u⟩,d,k⟩
  exact (Eq.trans l u).trans (Eq.trans k (congrArg (fun v => graph z v (w (p i))) d)).symm

theorem Gap.mono (v : Gap z t) (l : x < y) (k : y < s i) : run z i x < run z i y := by
  have q : {a | ∀ b < a, ∀ d < a, b < d → Double.graph z b a < Double.graph z d a} ∈ M.U := by
    apply M.diag
    intro b
    apply M.diag
    intro d
    by_cases m : b < d
    · exact Filter.mem_of_superset (unary_lt.mp (v.graph.1 m)) fun _ h _ => h
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ h => (m h).elim
  apply (lt_iff_ae _ _).mpr
  refine (((read z i x).inter (read z i y)).inter
    (((lt_iff_ae _ _).mp l).inter (((lt_iff_ae _ _).mp k).inter
      ((val_seed i).inter (Full.Thin.ae_coord q i))))).mono ?_
  rintro w ⟨⟨d,r⟩,a,b,h,p⟩
  change val (s i) w = w i at h
  simp only [Set.mem_setOf_eq,h] at p
  have e := b.trans_eq h
  exact d.trans_lt ((p _ (a.trans e) _ e a).trans_eq (Eq.symm r))

theorem Gap.under (v : Gap z t) (k : x < s i) : run z i x < line i z := by
  obtain ⟨f,r⟩ := below_unary v.band.2
  have q : {a | ∀ b < a, Double.graph z b a < f a} ∈ M.U :=
    M.diag _ (fun b => unary_lt.mp ((v.graph.2.1 b).trans_eq r.symm))
  rw [←r,line_unary,r]
  apply (lt_iff_ae _ _).mpr
  refine (((read z i x).inter (unary_value M i f)).inter
    (((lt_iff_ae _ _).mp k).inter ((val_seed i).inter (Full.Thin.ae_coord q i)))).mono ?_
  rintro w ⟨⟨d,r⟩,a,h,p⟩
  change val (s i) w = w i at h
  simp only [Set.mem_setOf_eq,h] at p
  exact d.trans_lt ((p _ (a.trans_eq h)).trans_eq (Eq.symm r))

end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Curve
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.curve
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.graph
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.read
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.under
