import LogicUnity.CrossRepo.JointPinsProductRead
import LogicUnity.CrossRepo.RealizeQiSource

/-!
# The prescribed positive products in every pointed embedding algebra

These equalities hold as elements of the algebra, even if the algebra
is not assumed extensional.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Products
universe u v
variable {X : Type u} [LinearOrder X] {s : ℕ → X} {f : Name → X → X}
  {a b c : Name}
open LogicUnity.TrackA LaverFBridge RealizeQiSource
namespace Abstract
variable [WellFoundedLT X] {B : EmbeddingAlgebra X} (z : B.A) {i n : ℕ}
local notation "ax" => kappa B z
local notation "J" => uWord B z


def prev (i : ℕ) := B.app (J (i+1)) (J i)
def name : Name → B.A
  | .j i => J i
  | .r i => prev z i

theorem jj (h : i ≤ n) : B.app (J i) (J n) = J (n+1) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rcases n with _|n
    · omega
    change B.app (B.app z (J i)) (B.app z (J n)) = _
    rw [←B.ld,ih (by omega)]
    rfl

theorem jr (h : i ≤ n) : B.app (J i) (prev z n) = prev z (n+1) := by
  rw [prev,B.ld,jj z (show i ≤ n+1 by omega),jj z h]
  rfl

theorem rj (h : i+2 ≤ n) : B.app (prev z i) (J n) = J (n+1) := by
  rcases n with _|n
  · omega
  have t := jj z (show i+1 ≤ n by omega)
  calc
    _ = B.app (prev z i) (B.app (J (i+1)) (J n)) := congrArg _ t.symm
    _ = B.app (J (i+1)) (B.app (J i) (J n)) := (B.ld _ _ _).symm
    _ = _ := by rw [jj z (show i ≤ n by omega),jj z (show i+1 ≤ n+1 by omega)]

theorem rr (h : i+2 ≤ n) : B.app (prev z i) (prev z n) = prev z (n+1) := by
  change B.app (prev z i) (B.app (J (n+1)) (J n)) = _
  rw [B.ld,rj z (show i+2 ≤ n+1 by omega),rj z h]
  rfl

theorem diagonal (i : ℕ) : B.app (prev z i) (prev z i) = J (i+2) := by
  rw [prev,←B.ld,jj z le_rfl,jj z le_rfl]

theorem positive (e : a.prod b = some c) :
    B.app (name z a) (name z b) = name z c := by
  cases a with
  | j i =>
    cases b with
    | j n =>
      rw [Name.prod] at e
      split_ifs at e with l h
      · cases e;exact jj z l
      · subst i;cases e;rfl
    | r n =>
      rw [Name.prod] at e
      split at e
      · cases e;exact jr z ‹_›
      contradiction
  | r i =>
    cases b with
    | j n =>
      rw [Name.prod] at e
      split at e
      · cases e;exact rj z ‹_›
      contradiction
    | r n =>
      rw [Name.prod] at e
      split_ifs at e with l h
      · cases e;exact rr z l
      · subst i;cases e;exact diagonal z _

theorem crit (a : Name) : B.crit (name z a) = ax a.cut := by
  cases a with
  | j n => exact crit_uWord B z n
  | r n =>
    change B.crit (B.app (J (n+1)) (J n)) = ax n
    rw [B.crit_app,crit_uWord,orbit_shift,if_pos (Nat.lt_succ_self _)]

end Abstract


end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.jj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.jr
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.rj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.rr
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.diagonal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.positive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.crit
