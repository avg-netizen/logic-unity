import LogicUnity.CrossRepo.JointPinsCardinalSuccessive

/-!
# Simultaneous strict thinning of unary values

For any base-sized family of unary functions, one strictly increasing
map sends their above-diagonal values into each of the given large
sets almost everywhere. The exceptional sets may depend on the test
and the function. Different functions representing the same unary
value give a single constraint.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

variable {α ι : Type u}

theorem thin_ordered [LinearOrder α] [WellFoundedLT α] (b : #α ≤ #Ω)
    (A : α → Ω → Ω) (r : ∀ a c, a < c → {z | A a z < A c z} ∈ M.U)
    (l : #ι < selectorSize M) (T : ι → Set Ω) (h : ∀ i, T i ∈ M.U) :
    ∃ g : Ω → Ω, StrictMono g ∧ ∀ a i, {z | z ≤ A a z → g (A a z) ∈ T i} ∈ M.U := by
  obtain ⟨B,u,v,t⟩ := successive b A l T h
  obtain ⟨e⟩ := b
  let C := {z | ∀ a, e a < z → ∀ w < z, B a w < z}
  have m : C ∈ M.U := diagonal e fun a => M.diag (fun w => Set.Ioi (B a w)) (fun _ => M.tail _)
  let G := C ∩ ({z | ∀ a, e a < z → A a z < B a z ∧ RegularCut (B a z)} ∩
    ({z | ∀ a, e a < z → ∀ c, e c < z → a < c → A a z < A c z} ∩
     {z | ∀ a, e a < z → ∀ c, e c < z → a < c → B a z < B c z}))
  have d : G ∈ M.U := M.U.inter_mem m (M.U.inter_mem (diagonal e u)
    (M.U.inter_mem (diagonal_mono e r) (diagonal_mono e v)))
  let R (x y : Ω) := ∃ z ∈ G, ∃ a, e a < z ∧ z ≤ A a z ∧ A a z = x ∧ B a z = y
  have p : ∀ {x y}, R x y → x < y ∧ RegularCut y := by
    rintro _ _ ⟨z,w,a,f,_,rfl,rfl⟩
    exact w.2.1 _ f
  have q : ∀ {x y x' y'}, R x y → R x' y' →
      x < x' ∧ y < y' ∨ x = x' ∧ y = y' ∨ x' < x ∧ y' < y := by
    rintro _ _ _ _ ⟨z,w,a,f,g,rfl,rfl⟩ ⟨z',w',a',f',g',rfl,rfl⟩
    have j := (w.2.1 _ f).1
    have j' := (w'.2.1 _ f').1
    rcases lt_trichotomy z z' with k|rfl|k
    · have n : B a z < A a' z' := (w'.1 a (f.trans k) z k).trans_le g'
      exact .inl ⟨j.trans n,n.trans j'⟩
    · rcases lt_trichotomy a a' with n|rfl|n
      · exact .inl ⟨w.2.2.1 _ f _ f' n,w.2.2.2 _ f _ f' n⟩
      · exact .inr (.inl ⟨rfl,rfl⟩)
      exact .inr (.inr ⟨w.2.2.1 _ f' _ f n,w.2.2.2 _ f' _ f n⟩)
    have n : B a' z' < A a z := (w.1 a' (f'.trans k) z' k).trans_le g
    exact .inr (.inr ⟨j'.trans n,n.trans j⟩)
  obtain ⟨g,inc,eq⟩ := interpolate (M:=M) R p
    (fun a b k => (q a b).elim (fun w => w.2.le)
      (fun v => v.elim (fun w => w.2.le) (fun w => (k.not_gt w.1).elim)))
    (fun a b k => (q a b).elim (fun w => w.2)
      (fun v => v.elim (fun w => (k.ne w.1).elim) (fun w => (k.asymm w.1).elim)))
  refine ⟨g,inc,fun a i =>
    Filter.mem_of_superset (M.U.inter_mem d (M.U.inter_mem (M.tail (e a)) (t a i))) ?_⟩
  rintro z ⟨w,f,y⟩ m
  rw [eq _ _ ⟨z,w,a,f,m,rfl,rfl⟩]
  exact y

theorem strict_thinning (b : #α ≤ #Ω) (A : α → Ω → Ω) (l : #ι < selectorSize M)
    (T : ι → Set Ω) (h : ∀ i, T i ∈ M.U) :
    ∃ g : Ω → Ω, StrictMono g ∧ ∀ a i, {z | z ≤ A a z → g (A a z) ∈ T i} ∈ M.U := by
  let L := Set.range fun a => unaryAt M 0 (A a)
  have j : #L ≤ #Ω := mk_range_le.trans b
  let F (a : L) := A a.property.choose
  have k (a : L) : unaryAt M 0 (F a) = a.val := a.property.choose_spec
  have v (a c : L) (r : a < c) : {z | F a z < F c z} ∈ M.U := by
    apply (unary_lt (M:=M)).mp
    rw [k,k]
    exact r
  obtain ⟨g,u,d⟩ := thin_ordered j F v l T h
  refine ⟨g,u,fun a i => ?_⟩
  let c : L := ⟨unaryAt M 0 (A a),Set.mem_range_self a⟩
  have e : {z | F c z = A a z} ∈ M.U := unary_eq.mp (k c)
  refine Filter.mem_of_superset (M.U.inter_mem e (d c i)) fun z w => ?_
  change z ≤ A a z → g (A a z) ∈ T i
  rw [←show F c z = A a z from w.1]
  exact w.2

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.thin_ordered
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.strict_thinning
