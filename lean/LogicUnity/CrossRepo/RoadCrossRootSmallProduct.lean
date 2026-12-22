import LogicUnity.CrossRepo.RoadCrossRootInitialOrder

/-!
# Complete families of coded lower powers

A block is complete for this purpose if the logarithm of its rank
has a finite code and all smaller exponents are represented with an
initial row. The second condition passes to coded descendants.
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

def Noted (U : Pat) (x : O) := ∃ f : NONote, Present (U,f) ∧ f.repr=x

theorem Noted.block (h : Noted U x) : Block U ((ω:O)^x) := by
  obtain ⟨f,p,rfl⟩ := h
  obtain ⟨k,r⟩ := p.atCode
  have v := small_desc k
  rw [r] at v
  exact v

theorem Noted.mul (p : Noted U x) (q : Noted V y) : Noted (product U V) (x+y) := by
  obtain ⟨f,s,rfl⟩ := p
  obtain ⟨g,t,rfl⟩ := q
  exact ⟨f+g,s.join t 1,NONote.repr_add ..⟩

theorem Noted.opow (p : Noted U x) (q : Noted V y) (l : 0<U.length) :
    Noted (layer 1 U V) (x*(ω:O)^y) := by
  obtain ⟨f,s,rfl⟩ := p
  obtain ⟨g,t,rfl⟩ := q
  have a := s.join t 2
  change Present (smallPow (U,f) (V,g)) at a
  simp only [smallPow,if_neg (List.ne_nil_of_length_pos l)] at a
  exact ⟨_,a,by rw [NONote.repr_mul,repr_pow]⟩

theorem Noted.diag (p : Noted U x) (l : 0<U.length) : Noted (ready U) (x*(ω:O)^x) := by
  obtain ⟨f,s,rfl⟩ := p
  have a := s.join s 3
  change Present (smallDiag (U,f)) at a
  simp only [smallDiag,if_neg (List.ne_nil_of_length_pos l)] at a
  exact ⟨_,a,by rw [NONote.repr_mul,repr_pow]⟩

structure FullCode (U : Pat) (x : O) : Prop where
  code : Noted U x
  cuts : ∀ ⦃y⦄, y<x → ∃ V, Noted V y ∧ InPlace U (initial V)

theorem FullCode.block (h : FullCode U x) : Block U ((ω:O)^x) := h.code.block

theorem FullCode.below (h : FullCode U x) (l : y<x) :
    ∃ V, FullCode V y ∧ InPlace U (initial V) := by
  obtain ⟨V,k,d⟩ := h.cuts l
  refine ⟨V,⟨k,?_⟩,d⟩
  intro z m
  obtain ⟨W,v,i⟩ := h.cuts (m.trans l)
  exact ⟨W,v,initial_below h.block k.block v.block d.forget i
    ((isNormal_opow one_lt_omega0).strictMono m)⟩

theorem full_unit : FullCode [] 0 := by
  refine ⟨⟨0,⟨0,0,rfl⟩,rfl⟩,?_⟩
  intro y h
  exact (h.not_ge zero_le).elim

theorem full_atom : FullCode atomRows 1 := by
  refine ⟨⟨NONote.ofNat 1,⟨1,1,rfl⟩,?_⟩,?_⟩
  · change ONote.repr (ONote.ofNat 1)=1
    simp
  intro y l
  have e : y=0 := by
    by_contra e
    exact l.not_ge (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr e))
  rw [e]
  exact ⟨_,full_unit.code,.refl _⟩

theorem initial_product (U V : Pat) :
    layer 0 U (initial V) = initial (product U V) := by
  rw [initial,slot,layer_node (by simp) le_rfl,layer_mul]
  rfl

theorem FullCode.mul (p : FullCode U x) (q : FullCode V y) : FullCode (product U V) (x+y) := by
  refine ⟨p.code.mul q.code,?_⟩
  intro z l
  rcases lt_or_ge z x with t|t
  · obtain ⟨W,h,d⟩ := p.cuts t
    exact ⟨W,h,.pre (List.prefix_append ..) d⟩
  have e := Ordinal.add_sub_cancel_of_le t
  have k : z-x<y := (isNormal_add_right x).strictMono.lt_iff_lt.mp (e.trans_lt l)
  obtain ⟨W,h,d⟩ := q.cuts k
  have u := InPlace.layered (pivot:=0) p.block d q.block
  rw [layer_mul,initial_product] at u
  exact ⟨_,e ▸ p.code.mul h,u⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Noted.block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Noted.mul
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Noted.opow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Noted.diag
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.FullCode.block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.FullCode.below
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.full_unit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.full_atom
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.initial_product
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.FullCode.mul
