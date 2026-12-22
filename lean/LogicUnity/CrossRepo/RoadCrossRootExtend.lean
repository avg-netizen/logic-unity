import LogicUnity.CrossRepo.RoadCrossRootSmallPower

/-!
# A stub supports all smaller right factors

A diagonal first gives two copies of the whole block at pointer four.
In the second copy, descend in place to the required factor while
retaining its initial row.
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
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}

theorem ready_twice (h : Block U a) (f : fronted U) : InPlace (ready U) (product U U) := by
  have l : 0<U.length := List.IsPrefix.length_le f
  have m : InPlace (U++[nodeRow 4 (slot U)]) (product U U) := by
    have e := fourth_copy h l 2
    rw [show (2:ℕ) = 1+1 by decide,RawTransientClosure.copies,copies_one,Nat.mul_one] at e
    exact e
  refine inplace_stub h l (.pre ?_ m)
  rw [show (4:ℕ)=3+1 from rfl,←layer_root U (by omega : 1≤U.length)]
  exact layer_mono f

theorem ready_factor (h : Block U a) (f : fronted U) (d : InPlace U (initial X)) :
    InPlace (ready U) (initial (product U X)) := by
  have u := InPlace.layered (pivot:=0) h d h
  rw [layer_mul,initial_product] at u
  exact (ready_twice h f).trans u

theorem factor_front : fronted factorRows := ⟨_,rfl⟩

theorem front_of_factor (h : factorRows <+: U) : fronted U :=
  List.IsPrefix.trans factor_front h

theorem pb_factor (T : ℕ → Pat) (n : ℕ) : factorRows <+: pb T n := List.prefix_append ..

def countIn (X : Pat) : Digits → Digits
  | [] => [(X,1)]
  | (Y,k)::t => if X=Y then (X,k+1)::t else (X,1)::(Y,k)::t

def NonemptyDigits (ds : Digits) := ∀ p∈ds, 0<p.2

theorem nonempty_count (X : Pat) (h : NonemptyDigits ds) : NonemptyDigits (countIn X ds) := by
  rcases ds with _|⟨⟨Y,k⟩,t⟩
  · simp [countIn,NonemptyDigits]
  simp only [NonemptyDigits,List.mem_cons,forall_eq_or_imp] at h
  simp only [countIn,NonemptyDigits]
  split <;> simp [h.1] <;> exact fun a b w=>h.2 (a,b) w

theorem Fits.count {x y : O} (r : Fits B ds y) (pos : NonemptyDigits ds)
    (h : Block B b) (v : Block X x) (d : InPlace B (initial X)) (l : y<x*ω) :
    Fits B (countIn X ds) (x+y) := by
  cases r with
  | nil =>
    simpa only [countIn,Nat.cast_one,mul_one] using Fits.cons (k:=1) v d (.nil X)
  | @cons _ Y a z k t p i j =>
    have kpos : 0<k := pos (Y,k) (by simp)
    have lower : a ≤ a*(k:O) := by
      simpa using mul_le_mul_right (show (1:O) ≤ (k:O) by exact_mod_cast kpos) a
    have lt := lower.trans_lt (le_self_add.trans_lt l)
    have le : a ≤ x := by
      obtain ⟨ξ,rfl⟩ := (RankLinked.ofBlock v).power
      obtain ⟨η,rfl⟩ := (RankLinked.ofBlock p).power
      rw [←opow_add_one] at lt
      have m := (isNormal_opow one_lt_omega0).strictMono
      exact m.monotone (Order.lt_succ_iff.mp (m.lt_iff_lt.mp lt))
    rcases le.eq_or_lt with rfl|w
    · obtain rfl := initial_unique h v p d i
      rw [countIn,if_pos rfl,←add_assoc,
        show a+a*(k:O) = a*((k+1:ℕ):O) from by
          rw [Nat.cast_succ,←Nat.cast_one (R:=O),←Nat.cast_add,Nat.add_comm,Nat.cast_add,mul_add,Nat.cast_one,mul_one] ]
      exact .cons p i j
    have ne : X≠Y := by rintro rfl; exact w.ne (hasRankRaw_unique p.rank v.rank)
    rw [countIn,if_neg ne]
    have q := Fits.cons (k:=1) v d (Fits.cons (k:=k) p (initial_below h v p d.forget i w) j)
    simpa only [Nat.cast_one,mul_one] using q

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.ready_twice
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.ready_factor
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.factor_front
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.front_of_factor
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pb_factor
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.nonempty_count
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.count
