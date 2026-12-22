import LogicUnity.CrossRepo.RoadCrossRootTest

/-!
# Preserving the next full instruction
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
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}

structure Base (U : Pat) (z : O) : Prop where
  block : Block U z
  factor : factorRows <+: U
  eps : (ω:O)^z=z

theorem Base.front (p : Base U z) : fronted U := front_of_factor p.factor
theorem Base.len (p : Base U z) : 0<U.length := List.IsPrefix.length_le p.front
theorem Base.large (p : Base U z) : ω≤z := epsilon_ge p.eps

structure Spare (E : Pat) (T : ℕ → Pat) (U : Pat) (z : O)  : Prop extends Base U z where
  free : InPlace E (U++T (slot U))

theorem Spare.here (p : Spare E T U z) (s : Segment T) : Here E U z :=
  ⟨p.block,p.free.trans (.pre (ready_prefix s p.len) (ready_initial p.block p.front))⟩

theorem Spare.shorten (p : Spare E T U z) (l : S (slot U) <+: T (slot U)) :
    Spare E S U z := ⟨p.toBase,p.free.trans (.pre ((List.prefix_append_right_inj _).mpr l)
    (.refl _))⟩

theorem Fits.spare (f : Fits B ds x) (s : Advances T F)
    (h : Block U (F α)) (l : 0<U.length) (r : Block B b) :
    Block (emitDigits T U ds) (F (α+x)) ∧
      InPlace (U++Product.placed T B (slot U))
        (emitDigits T U ds ++ T (slot (emitDigits T U ds))) := by
  induction f generalizing U α b with
  | nil B =>
    rw [emitDigits,add_zero]
    exact ⟨h,.pre ((List.prefix_append_right_inj _).mpr (List.prefix_append ..)) (.refl _)⟩
  | @cons B X x y k ds v d f ih =>
    obtain ⟨p,m,z⟩ := digit_step s h l r v d k
    obtain ⟨u,w⟩ := ih p m v
    rw [emitDigits,←add_assoc]
    exact ⟨u,z.trans w⟩

theorem Spare.copies (p : Spare E (capStep T) U z) (s : Segment T)
    (q : Block (U++T (slot U)) a) (k : ℕ) :
    InPlace E (Product.sequence U (T (slot U)) k ++
      T (slot (Product.sequence U (T (slot U)) k))) := by
  have d := p.free
  rw [cap_eq] at d
  rw [←s.repeat_step p.len k]
  exact d.trans (inplace_close q (s.pos (slot_gt p.len)) p.len k
    (.pre (sequence_mono (Nat.lt_two_pow_self (n:=k+1)).le) (.refl _)))

theorem Spare.feed_emit (p : Spare E (feed T) U (F α)) (s : Advances T F)
    (e : EpsilonRange F) (f : Fits U ds x) :
    Spare E T (emitDigits T U ds) (F (α+x)) := by
  obtain ⟨h,d⟩ := f.spare s p.block p.len p.block
  refine ⟨⟨h,List.IsPrefix.trans p.factor (digit_prefix ..),e _⟩,p.free.trans ?_⟩
  rw [place_at] at d
  rw [feed,←List.append_assoc,←slot_add]
  exact inplace_back p.block (s.step p.block p.len) p.len (s.pos (slot_gt p.len)) d

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Base.front
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Base.len
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Base.large
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Spare.here
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Spare.shorten
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Fits.spare
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Spare.copies
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Spare.feed_emit
