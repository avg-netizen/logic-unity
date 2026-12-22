import LogicUnity.CrossRepo.PointerCoverSegment

/-!
# Arbitrary index words for a normal advancing segment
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

def reads (U : Pat) (D : ℕ → Pat) (d : ℕ) (r : ℕ → K) (F : K → K) (w : Word) (_ : K) :=
  ∀ u, lower d u = w → Product.Block (build U D d u) (F (amount r d u))

theorem Reading.closed (h : Reading U D d r F) : Closed (reads U D d r F) := by
  constructor
  · intro u e
    have q : u=[] := List.length_eq_zero_iff.mp (by rw [←lower_len (d:=d),e];rfl)
    rw [q,build_zero]
    exact h.initial
  · intro w a k u e
    obtain ⟨z,p,rfl,t,g⟩ := lower_end e
    exact h.atom (by unfold low at g;split at g <;>omega) (k z t)
  intro s t x f l b c w e
  obtain ⟨u,v,rfl,y,q⟩ := lower_link e
  have lv : 0 < v.length := by rw [← lower_len (d:=d),q];exact l
  apply h.link lv
  · exact b _ (by rw [lower_cat,y,q])
  intro m
  have g : u.length=s.length := by simpa using congrArg List.length y
  apply c m
  rw [lower_cat,lower_blocks,y,q,g]

theorem Reading.result (h : Reading U D d r F) (v : Allowed (lower d w)) :
    Product.Block (build U D d w) (F (amount r d w)) :=
  h.closed.all v (rank_code v) _ rfl

theorem indices {S : ℕ → ℕ → Pat} (k : Product.Block U (F α)) (l : 0 < U.length)
    (n : Order.IsNormal F) (t : ∀ p<d, Segment (S p)) (c : ∀ p<d, Acts (S p) F (r p)) :
    Reading U (fun p => S p (slot U)) d r (fun x => F (α+x)) := by
  refine ⟨fun p q => (t p q).pos (slot_gt l),by simpa using k,
    n.comp (isNormal_add_right _),?_⟩
  intro p q V x w
  rw [←add_assoc]
  have e : slot U + V.length = slot (U++V) := by
    rw [slot_eq,slot_eq,List.length_append,Nat.add_assoc]
  rw [(t p q).shift _ (slot_gt l) _ (slot_gt l) le_rfl _,e]
  exact c p q w (by simp only [List.length_append];omega)

def indexed (U : Pat) (T : ℕ → Pat) (D : ℕ → Pat) (d : ℕ) (w : Word) :=
  build U (fun p => placed T (D p) (slot U)) d w

theorem advances (k : Product.Block U (F α)) (l : 0 < U.length)
    (a : Advances T F) (q : ∀ p<d, Product.Block (D p) (r p)) (v : Allowed (lower d w)) :
    Product.Block (indexed U T D d w) (F (α + amount r d w)) :=
  (indices (S:=fun p => placed T (D p)) k l a.normal
    (fun _ _ => a.toSegment.placed _) (fun p g => a.index (q p g))).result v

theorem multiply (p : 1 < β) (q : ∀ i<d, Product.Block (D i) (β^(r i)))
    (l : Full d D) (v : Allowed (lower d w)) :
    Product.Block (build [] D d w) (β^(amount r d w)) := by
  have h : Reading [] D d r (fun x => β^x) := by
    refine ⟨l,by simpa using (Product.unit),isNormal_opow p,?_⟩
    intro i e V x t
    rw [opow_add]
    exact t.mul (q i e)
  exact h.result v

#print axioms Reading.result
#print axioms indices
#print axioms advances
#print axioms multiply

end
end LogicUnity.CrossRepo.PointerCover.Stack
