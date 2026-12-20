import LogicUnity.CrossRepo.BOPathSeriesUniform
import LogicUnity.CrossRepo.BOPathProductScheme

/-!
# Exact order and exponent range for the second tower
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

open Above (tape power top)
open Above.Product (tower ceiling)
open Alexander313.Carlson (coreBound)
open Ordinal

theorem tower_pr : Primrec tower := by
  have h := fst.comp (nat_iterate (Primrec.id (α:=ℕ))
    (const (BOLiteralRankAlternatives.gainBody,4)) (turn_pr.comp snd).to₂)
  exact (list_append.comp (const base) h).of_eq fun n => by rw [count];rfl

theorem powers : Chain tower Above.Product.height := by
  refine ⟨tower_pr,fun n=>(Above.Product.stage n).root,fun n=>(Above.Product.stage n).rank,?_,?_⟩
  · intro m n l
    obtain ⟨U,e⟩ := Above.climb_prefix BOLiteralRankAlternatives.gainBody 4 l
    exact ⟨U,by rw [tower,tower,List.append_assoc,e]⟩
  intro m n l
  simp only [tower,List.length_append,Above.climb_len]
  omega

abbrev nextOrder := precedes tower

instance expanded : IsWellOrder ℕ nextOrder := powers.well

theorem next_pr : PrimrecRel nextOrder := powers.precedes_pr

theorem lift_eq (x : O) : (ω:O)^(coreBound*x) = coreBound^x := by
  rw [opow_mul,core_fixed]

theorem ceiling_eq : (ω:O)^top = ceiling := lift_eq _

theorem sum_heights : (⨆ n, Above.Product.height n)=ceiling := by
  unfold Above.Product.height ceiling
  rw [←Above.sup_power,(isNormal_opow Above.Product.strong).map_iSup bddAbove_of_small]

theorem next_type : Ordinal.type nextOrder = coreBound^(ε₀:O) :=
  powers.exact_type.trans sum_heights

theorem next_range : (∃ i,Ordinal.typein nextOrder i=(ω:O)^a) ↔ a < top := by
  have r : (∃ i,powers.val i=(ω:O)^a) ↔ (ω:O)^a < ⨆ n,Above.Product.height n :=
    ⟨by rintro ⟨i,e⟩;rw [←e];exact powers.val_lt _,powers.onto⟩
  simp only [powers.exact_pos,r,sum_heights,←ceiling_eq,(isNormal_opow one_lt_omega0).strictMono.lt_iff_lt]

theorem raises (n : ℕ) : (ω:O)^Above.size n ≤ Above.Product.height n :=
  (lift_eq _).le


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.tower_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.powers
#print axioms LogicUnity.CrossRepo.BOPath.Series.next_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.lift_eq
#print axioms LogicUnity.CrossRepo.BOPath.Series.ceiling_eq
#print axioms LogicUnity.CrossRepo.BOPath.Series.sum_heights
#print axioms LogicUnity.CrossRepo.BOPath.Series.next_type
#print axioms LogicUnity.CrossRepo.BOPath.Series.next_range
#print axioms LogicUnity.CrossRepo.BOPath.Series.raises
