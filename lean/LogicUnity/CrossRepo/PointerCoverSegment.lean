import LogicUnity.CrossRepo.PointerCoverMoving
import LogicUnity.CrossRepo.BOPathIndexGamma

/-!
# Variable-width copies above a common stem
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}
open BOPath.Above.Product
variable {U V : Pat} {F : K → K} {T : ℕ → Pat}

/-- A family of blocks can be read uniformly above U if each letter
advances the same normal index by its own weight, at every prefix. -/
structure Reading (U : Pat) (D : ℕ → Pat) (d : ℕ) (r : ℕ → K) (F : K → K) : Prop where
  full : Full d D
  initial : Product.Block U (F 0)
  normal : Order.IsNormal F
  letter : ∀ p < d, ∀ {V : Pat} {x : K}, Product.Block (U++V) (F x) →
    Product.Block ((U++V) ++ BOPath.Above.liftAt (slot U) V.length (D p)) (F (x + r p))

def build (U : Pat) (D : ℕ → Pat) (d : ℕ) (w : Word) := U ++ body (slot U) D d w

theorem build_zero (U : Pat) (D : ℕ → Pat) (d : ℕ) : build U D d [] = U :=
  List.append_nil U

theorem build_cat (U : Pat) (D : ℕ → Pat) (d : ℕ) (s t : Word) :
    build U D d (s++t) = build U D d s ++ write (slot U) D d s t := by
  rw [build,body_cat,← List.append_assoc];rfl

theorem build_slot (U : Pat) (D : ℕ → Pat) (d : ℕ) (w : Word) :
    slot (build U D d w) = slot U + width D d w := by
  rw [build,slot_eq,slot_eq,List.length_append,body_len,Nat.add_assoc]

theorem build_link (U : Pat) (D : ℕ → Pat) (d : ℕ) (s t : Word) :
    build U D d ((s++t)++[d+s.length]) =
      closeAt (build U D d s) (write (slot U) D d s t) := by
  rw [closeAt,←build_cat,build_slot,build_slot,build,body_snoc,
    emit,if_neg (by omega : ¬ d+s.length<d),addr,Nat.add_sub_cancel_left,
    List.take_left,←List.append_assoc];rfl

theorem build_copies (U : Pat) (h : Full d D) (s t : Word) (n : ℕ) :
    build U D d (s++RawPointerWords.blocks (d+s.length) t n) =
      Product.sequence (build U D d s) (write (slot U) D d s t) n := by
  rw [build_cat,write_copies h (by rw [slot_eq];omega),Product.sequence,build_slot]

theorem Reading.atom (h : Reading U D d r F) (l : p < d)
    (b : Product.Block (build U D d w) (F (amount r d w))) :
    Product.Block (build U D d (w++[p])) (F (amount r d (w++[p]))) := by
  rw [amount_atom _ _ l,build,body_snoc,emit,if_pos l,←List.append_assoc,←body_len D d w (o:=slot U)]
  exact h.letter p l b

theorem Reading.link (h : Reading U D d r F) (l : 0<t.length)
    (b : Product.Block (build U D d (s++t)) (F (amount r d (s++t))))
    (k : ∀ m : ℕ, let w := s++RawPointerWords.blocks (d+s.length) t (2^(m+1))
      Product.Block (build U D d w) (F (amount r d w))) :
    Product.Block (build U D d ((s++t)++[d+s.length])) (F (amount r d ((s++t)++[d+s.length]))) := by
  rw [build_link,amount_copy _ _ _ l,h.normal.map_iSup Ordinal.bddAbove_of_small]
  rw [build_cat] at b
  refine b.close (by rw [write_len];exact width_pos h.full l) ?_
  intro m
  rw [←build_copies _ h.full]
  exact k m

#print axioms build_link
#print axioms build_copies
#print axioms Reading.atom
#print axioms Reading.link

end
end LogicUnity.CrossRepo.PointerCover.Stack
