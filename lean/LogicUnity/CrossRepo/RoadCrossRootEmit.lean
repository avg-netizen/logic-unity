import LogicUnity.CrossRepo.RoadCrossRootDigits

/-!
# Reading a finite list of ordinal digits below one index block

One more shifted copy supplies the incoming block for the recursive
call. The final spare copy supplies a stub over the exact endpoint.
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

def emitDigits (T : ℕ → Pat) : Pat → Digits → Pat
  | U, [] => U
  | U, (X,k)::ds =>
    emitDigits T (Product.sequence U (Product.placed T X (slot U)) k) ds

theorem digit_prefix (T : ℕ → Pat) (U : Pat) (ds : Digits) :
    U <+: emitDigits T U ds := by
  induction ds generalizing U with
  | nil => exact List.prefix_refl _
  | cons hd ds ih =>
    obtain ⟨X,k⟩ := hd
    exact List.IsPrefix.trans (List.prefix_append ..) (ih (Product.sequence U
      (Product.placed T X (slot U)) k))

theorem digit_step (s : Advances T F) (h : Block U (F α)) (l : 0<U.length)
    (r : Block B b) (v : Block X x) (d : InPlace B (initial X)) (k : ℕ) :
    let W := Product.sequence U (Product.placed T X (slot U)) k
    Block W (F (α+x*(k:O))) ∧ 0<W.length ∧ InPlace (U++Product.placed T B (slot U))
      (W++Product.placed T X (slot W)) := by
  have seg := s.toSegment.placed X
  refine ⟨seg.repeat_rank (s.index v) h l k,
    by simp only [Product.sequence,List.length_append];omega,?_⟩
  have down := placed_inplace s h l r d
  rw [initial,placed_first _ _ _ (s.pos (slot_gt l))] at down
  refine down.trans (inplace_close (s.index v h l) (seg.pos (slot_gt l)) l k ?_)
  refine .pre ?_ (.refl _)
  have u : k+1 ≤ 2^(k+1) := (Nat.lt_two_pow_self (n:=k+1)).le
  have w := sequence_mono (U:=U) (V:=Product.placed T X (slot U)) u
  rw [seg.repeat_step l k] at w
  exact w

theorem Fits.emit {ds : Digits} (f : Fits B ds x) (s : Advances T F)
    (h : Block U (F α)) (l : 0<U.length) (r : Block B b) :
    Block (emitDigits T U ds) (F (α+x)) ∧
      InPlace (U++Product.placed T B (slot U)) (ready (emitDigits T U ds)) := by
  induction f generalizing U α b with
  | nil B =>
    rw [emitDigits,add_zero]
    exact ⟨h,.pre (ready_prefix (s.toSegment.placed B) l) (.refl _)⟩
  | @cons B X x y k ds v d f ih =>
    obtain ⟨p,m,z⟩ := digit_step s h l r v d k
    obtain ⟨u,w⟩ := ih p m v
    rw [emitDigits,←add_assoc]
    exact ⟨u,z.trans w⟩

theorem Fits.place {ds : Digits} (f : Fits B ds x) (s : Advances T F)
    (h : Block U (F α)) (a : fronted U) (r : Block B b) :
    Block (emitDigits T U ds) (F (α+x)) ∧
      InPlace (U++Product.placed T B (slot U)) (initial (emitDigits T U ds)) := by
  obtain ⟨p,d⟩ := f.emit s h (List.IsPrefix.length_le a) r
  exact ⟨p,d.trans (ready_initial p (List.IsPrefix.trans a (digit_prefix ..)))⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.digit_prefix
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.digit_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.emit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.place
