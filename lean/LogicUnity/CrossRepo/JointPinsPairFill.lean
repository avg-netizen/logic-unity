import LogicUnity.CrossRepo.JointPinsPairGround

/-!
# Simultaneous ordered evaluation of the paired blocks
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)


noncomputable def fill (g : Ω → Ω → Ω → Ω) (t : ℕ → Ω) :=
  fold t (fun n _ _ => g (t n))

@[simp] theorem fill_base (g : Ω → Ω → Ω → Ω) (t : ℕ → Ω) (n : ℕ) :
    fill g t (P n) = t n := fold_base _ _ _

theorem fill_tag (g : Ω → Ω → Ω → Ω) (t : ℕ → Ω) (h : Pair a b) (l : b < P n) :
    fill g t (tag n a b) = g (t n) (fill g t a) (fill g t b) := fold_tag _ _ h l

theorem fill_lift (g : Ω → Ω → Ω → Ω) (t : ℕ → Ω) (u : StrictMono q) :
    fill g t ∘ lift q = fill g (t ∘ q) := by
  funext i
  induction i using PairSlots.induction with
  | base n => simp
  | node n a b h l x y =>
    rw [Function.comp_apply,lift_tag _ h l,fill_tag _ _ (lift_pair u h) (lift_lt u l),
      fill_tag _ _ h l,←x,←y]
    rfl

theorem depends (g : Ω → Ω → Ω → Ω) {t z : ℕ → Ω} (i : ℕ)
    (h : ∀ j ∈ deps i, t j = z j) : fill g t i = fill g z i := by
  induction i using PairSlots.induction with
  | base n => rw [fill_base,fill_base];exact h n (by simp)
  | node n a b w l x y =>
    rw [deps_tag w l,Finset.forall_mem_insert,Finset.forall_mem_union] at h
    rw [fill_tag _ t w l,fill_tag _ z w l,h.1,x h.2.1,y h.2.2]

theorem bounded {x : Ω} (u : ClosedAt g x) (v : ∀ j < n, t j < x) (i : ℕ)
    (l : i < P n) : fill g t i < x := by
  induction i using PairSlots.induction with
  | base j => rw [fill_base];exact v _ (inc.lt_iff_lt.mp l)
  | node m a b h r y z =>
    have f := (below h r).trans l
    rw [fill_tag _ _ h r]
    exact u _ (v _ ((before h r _).mp l)) _ (y (h.lt.trans f)) _ (z f)

variable {D : Set Ω}

structure Prefix (g : Ω → Ω → Ω → Ω) (t : ℕ → Ω) (n : ℕ) : Prop where
  closed : ∀ i < n, ClosedAt g (t i)
  inc : ∀ i j, i < j → j < n → t i < t j

namespace Prefix
variable (v : Prefix g t n)
include v

theorem lower {m : ℕ} (l : m < n) (h : i < P m) : fill g t i < t m :=
  bounded (v.closed _ l) (fun _ u => v.inc _ _ u l) _ h

variable (u : Ground g D)
include u

theorem above (l : level i < n) : t (level i) ≤ fill g t i := by
  rcases decompose i with ⟨m,rfl⟩|⟨m,a,b,h,w,rfl⟩
  · simp
  rw [level_tag h w] at l ⊢
  rw [fill_tag _ _ h w]
  exact (u.high (v.lower l (h.lt.trans w)) (v.lower l w)).le

theorem mem (l : level i < n) (z : ∀ j < n, t j ∈ D) : fill g t i ∈ D := by
  rcases decompose i with ⟨m,rfl⟩|⟨m,a,b,h,w,rfl⟩
  · rw [fill_base]
    rw [level_base] at l
    exact z _ l
  rw [level_tag h w] at l
  rw [fill_tag _ _ h w]
  exact u.mem (v.lower l (h.lt.trans w)) (v.lower l w)

theorem strict (i j : ℕ) (h : i < j) (l : level j < n) : fill g t i < fill g t j := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    rcases (level_mono h.le).eq_or_lt with e|e
    · rcases decompose j with ⟨m,rfl⟩|⟨m,c,d,y,z,rfl⟩
      · exact ((lt_base.mp h).ne (e.trans (level_base _))).elim
      rw [level_tag y z] at l e
      rw [fill_tag _ _ y z]
      have w := (limits i).1
      rw [e] at w
      rcases cases_band w (h.trans (band y z).2) with rfl|⟨a,b,p,q,rfl⟩
      · rw [fill_base]
        exact u.high (v.lower l (y.lt.trans z)) (v.lower l z)
      rw [fill_tag _ _ p q]
      apply u.lex (v.lower l (p.lt.trans q)) (v.lower l q) (v.lower l (y.lt.trans z)) (v.lower l z)
      rcases (compare p q y z).mp h with r|⟨rfl,r⟩
      · exact Or.inl (ih c (y.lt.trans (below y z)) _ r
          ((lt_base.mp (y.lt.trans z)).trans l))
      exact Or.inr ⟨rfl,ih d (below y z) _ r ((lt_base.mp z).trans l)⟩
    exact (v.lower l (lt_base.mpr e)).trans_le (v.above u l)

end Prefix


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.fill_lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.depends
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Prefix.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Prefix.mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Prefix.strict
