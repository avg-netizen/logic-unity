import LogicUnity.CrossRepo.RoadCrossRootInitial

/-!
# Ordinal coefficients as finite lists of literal blocks

For any amount below the rank of the budget block, each leading power
can be chosen with an initial row in place. The power just chosen
provides the smaller budget for the remainder.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}

abbrev Digits := List (Pat × ℕ)

inductive Fits : Pat → Digits → O → Prop
  | nil (B : Pat) : Fits B [] 0
  | cons {B X : Pat} {x y : O} {k : ℕ} {t : Digits} :
      Block X x → InPlace B (initial X) → Fits X t y →
      Fits B ((X,k)::t) (x*(k:O)+y)

theorem digits_exist (b₀ : Block B b) (l : x<b) : ∃ t, Fits B t x := by
  induction x using WellFoundedLT.induction generalizing B b with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl|nz
    · exact ⟨[],.nil _⟩
    let q : O := (ω:O)^(Ordinal.log ω x)
    have e : q < b := (opow_log_le_self _ nz).trans_lt l
    obtain ⟨X,h,d⟩ := carries b₀ e
    have p : q≠0 := (opow_pos _ omega0_pos).ne'
    obtain ⟨t,a⟩ := ih (x%q) (mod_opow_log_lt_self _ nz) h (Ordinal.mod_lt x p)
    obtain ⟨k,r⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have eq : q * (k:O) + x%q = x := by rw [←r];exact Ordinal.div_add_mod x q
    exact ⟨(X,k)::t,eq ▸ Fits.cons (k:=k) h d a⟩

def ready (U : Pat) := U ++ [stub (slot U)]

def fronted (U : Pat) := [nodeRow 3 4] <+: U

theorem fronted.extend (h : fronted U) (V : Pat) : fronted (U++V) :=
  List.IsPrefix.trans h (List.prefix_append ..)

theorem ready_initial (h : Block U a) (f : fronted U) : InPlace (ready U) (initial U) := by
  have l : 0<U.length := List.IsPrefix.length_le f
  have e : InPlace (U++[nodeRow 4 (slot U)]) (initial U) := by
    obtain ⟨V,rfl⟩ := f
    exact inplace_root h (.refl _)
  refine inplace_stub h l (.pre ?_ e)
  rw [show (4:ℕ)=3+1 from rfl,←layer_root U (by omega : 1≤U.length)]
  exact layer_mono f

theorem ready_prefix (s : Segment T) (l : 0<U.length) :
    ready U <+: U++T (slot U) := by
  obtain ⟨R,r⟩ := s.head _ (slot_gt l)
  rw [ready,r]
  exact (List.prefix_append_right_inj _).mpr ⟨R,rfl⟩

theorem placed_inplace (s : Advances T F) (h : Block U (F α)) (l : 0<U.length)
    (r : Block B b) (d : InPlace B X) :
    InPlace (U++Product.placed T B (slot U)) (U++Product.placed T X (slot U)) := by
  rw [place_at,place_at]
  exact InPlace.layered (s.step h l) d r

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.digits_exist
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fronted.extend
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.ready_initial
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.ready_prefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.placed_inplace
