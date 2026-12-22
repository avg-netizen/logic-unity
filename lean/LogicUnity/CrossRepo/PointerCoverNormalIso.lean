import LogicUnity.CrossRepo.PointerCoverNormalOrder
import LogicUnity.CrossRepo.PointerCoverSharp

/-!
# Strictly compositional change of base and exact raw rank supremum
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}
variable {B D E : Pat}

def transport (g : Jumps T F) (k : Jumps S G) (u : Code (T 5)) : Code (S 5) :=
  pack k (unpack u) (unpack_data g u).1

theorem unpack_transport (g : Jumps T F) (k : Jumps S G) (u : Code (T 5)) :
    unpack (transport g k u) = unpack u :=
  (unpack_pack k (unpack u) (unpack_data g u).1).trans (unpack_data g u).2.2

theorem transport_refl (g : Jumps T F) (u : Code (T 5)) : transport g g u = u :=
  pack_unpack g u

theorem transport_comp {H : K → K} (g : Jumps T F) (k : Jumps S G) (l : Jumps L H)
    (u : Code (T 5)) : transport k l (transport g k u) = transport g l u := by
  apply Subtype.ext
  change emitTape _ (unpack (transport g k u)) = emitTape _ (unpack u)
  rw [unpack_transport]

theorem transport_before (g : Jumps T F) (k : Jumps S G) (u v : Code (T 5)) :
    before (transport g k u) (transport g k v) ↔ before u v := by
  rw [before,unpack_transport,unpack_transport];rfl

def changeBase (g : Jumps T F) (k : Jumps S G) :
    before (B := T 5) ≃r before (B := S 5) where
  toFun := transport g k
  invFun := transport k g
  left_inv u := (transport_comp g k g u).trans (transport_refl g u)
  right_inv u := (transport_comp k g k u).trans (transport_refl k u)
  map_rel_iff' := transport_before g k _ _

theorem value_pack (g : Jumps T F) (l : p.legal) :
    value F (pack g p l) = p.rank F := by
  rw [value,unpack_pack,canonical_rank g l]

theorem value_set (g : Jumps T F) (x : K) :
    (∃ u : Code (T 5), value F u = x) ↔
    ∃ U, Parse.InLanguage T U ∧ HasRankRaw U x := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨l,m,_⟩ := unpack_data g u
    exact ⟨u.val,⟨_,l,m⟩,(represents g u).2⟩
  rintro ⟨_,⟨p,l,rfl⟩,v⟩
  exact ⟨_,(value_pack g l).trans (hasRankRaw_unique (Mixed.literal g p l).2 v)⟩

theorem cofinal_codes (g : Jumps T F) (x : K) :
    x < height F ↔ ∃ u : Code (T 5), x < value F u := by
  constructor
  · intro h
    obtain ⟨p,l,_,y,r,t⟩ := (Mixed.cofinal g x).mp h
    exact ⟨pack g p l,t.trans_eq ((hasRankRaw_unique r (Mixed.literal g p l).2).trans
      (value_pack g l).symm)⟩
  rintro ⟨u,v⟩
  exact v.trans (Mixed.below_height g _)

theorem cofinal_bound (g : Jumps T F) (x : K) (n : ℕ) :
    x < ceilingAt (stage F n) ↔
      ∃ u : Code (T 5), Parse.Bounded n (unpack u) ∧ x < value F u := by
  constructor
  · intro h
    obtain ⟨p,l,w,_,y,r,t⟩ := (Mixed.cofinal_depth g n x).mp h
    refine ⟨pack g p l,?_,t.trans_eq ((hasRankRaw_unique r (Mixed.literal g p l).2).trans
      (value_pack g l).symm)⟩
    rw [unpack_pack]
    apply (canonical_optimal p).2
    rw [canonical_depth l]
    exact (Parse.cost_lower _).trans w
  rintro ⟨u,w,v⟩
  exact v.trans (Mixed.bound g _ w.depth)

#print axioms unpack_transport
#print axioms transport_comp
#print axioms changeBase
#print axioms value_set
#print axioms cofinal_codes
#print axioms cofinal_bound

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
