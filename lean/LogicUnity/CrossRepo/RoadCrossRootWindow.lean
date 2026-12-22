import LogicUnity.CrossRepo.RoadCrossRootEmit

/-!
# The whole interval of indices over a reading base

Use the index 1+x on the base to get index x on the image. No
assumption about absorption of one by x is needed.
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

def windowTape (T : ℕ → Pat) (B V W : Pat) (ds : Digits) : Pat :=
  emitDigits (inscribe (atBlock V) W T) B ds

theorem index_ready (g : Jumps T F) (hV : Block V a) (hW : Block W b)
    (hB : Block B z) (f : fronted B) (e : (ω:O)^z = z)
    (dW : InPlace B (initial W))
    (lo : a ≤ z) (hi : z < nextOf (level a F b) a) {ds : Digits} (r : Fits B ds (1+x)) :
    Block (windowTape T B V W ds) (sectionAfter F a b x) ∧
    InPlace (B++Product.withReader (atBlock V) T (slot B)) (ready (windowTape T B V W ds)) := by
  have l : 0<B.length := List.IsPrefix.length_le f
  have hS := free_base g hV hW hB e l lo hi
  have a0 : Block B (pre z (sectionAfter F a b) 0) := by rw [pre_zero];exact hB
  have adv := free_advances g hV hW e lo hi
  obtain ⟨p,d⟩ := r.emit adv a0 l hB
  rw [zero_add,pre_add] at p
  refine ⟨p,?_⟩
  have hBc := (hV.position.atOne g).step hB e l
  obtain ⟨up,mm,_⟩ := coeff_M g hB e l hV
  rw [reader_eq]
  refine .upper (W:=layer (slot (B++T (slot B))-3)
    (B++Product.attach (atBlock V) T (slot B)) B) up ?_ ?_
  · rw [as_layer,←List.append_assoc]
    exact mm
  refine (InPlace.layered hBc dW hB).trans ?_
  rw [←inscribe_layer]
  refine (index_inplace g hB l hV hS).trans ?_
  rw [place_at] at d
  exact d

theorem window_spec (g : Jumps T F) (hV : Block V a)
    (dV : InPlace (pb T n) (initial V)) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (initial W)) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) {ds : Digits}
    (r : Fits (seqB T V n j) ds (1+x)) :
    Block (windowTape T (seqB T V n j) V W ds) (sectionAfter F a b x) ∧
    InPlace (pb T (n+1)) (ready (windowTape T (seqB T V n j) V W ds)) := by
  have f : fronted (seqB T V n j) := by obtain ⟨_,e⟩ := seqB_root T V n j;exact ⟨_,e.symm⟩
  obtain ⟨h,d⟩ := index_ready g hV hW (seqB_block g hV n j) f (rB_eps g a n j)
    dW (ha.le.trans (rB_ge g a n j)) hi r
  refine ⟨h,(seqB_inplace g hV n dV j).trans ?_⟩
  rw [seqB_succ g hV]
  exact d

theorem one_add_lt_eps (e : (ω:O)^z=z) (h : x<z) : 1+x<z := by
  have d := epsilon_ge e
  rcases lt_or_ge x ω with l|l
  · exact ((isNormal_add_right 1).strictMono l).trans_le (one_add_omega0.trans_le d)
  rwa [Ordinal.one_add_of_omega0_le l]

theorem window_exists (g : Jumps T F) (hV : Block V a)
    (dV : InPlace (pb T n) (initial V)) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (initial W)) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) (hx : x < rB F a n j) :
    ∃ ds, Fits (seqB T V n j) ds (1+x) ∧
      Block (windowTape T (seqB T V n j) V W ds) (sectionAfter F a b x) ∧
      InPlace (pb T (n+1)) (ready (windowTape T (seqB T V n j) V W ds)) := by
  obtain ⟨ds,r⟩ := digits_exist (seqB_block g hV n j) (one_add_lt_eps (rB_eps g a n j) hx)
  exact ⟨ds,r,window_spec g hV dV hW dW ha hi r⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.index_ready
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.window_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.one_add_lt_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.window_exists
