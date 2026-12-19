import LogicUnity.CrossRepo.RealizeProfiniteLimit
import LogicUnity.CrossRepo.RealizeElementaryLimit

/-!
# Algebraic direct limits of regular Laver translations

Names are identified precisely by agreement at a common stage. No completion
is taken. Application and composition are induced pointwise on the resulting
germs. The universal property involves all binary algebras.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter


structure Series where
  f : ℕ → Point
  reg : ∀ i, Regular (f i)

namespace Series
variable (C : Series)


def seq (i : ℕ) (x : Point) (n : ℕ) := app (forward C.f i (n-i)) x

def Space := {p : Germ (atTop : Filter ℕ) Point // ∃ i x, (seq C i x : Germ (atTop : Filter ℕ) Point) = p}

def put (i : ℕ) (x : Point) : C.Space := ⟨_,i,x,rfl⟩

theorem covered (p : C.Space) : ∃ i x, C.put i x = p := by
  obtain ⟨i,x,e⟩ := p.2
  exact ⟨i,x,Subtype.ext e⟩

theorem put_inj (i : ℕ) : Function.Injective (C.put i) := by
  intro x y h
  have e : (C.seq i x : Germ (atTop : Filter ℕ) Point) = (C.seq i y : Germ (atTop : Filter ℕ) Point) := congrArg Subtype.val h
  obtain ⟨n,l⟩ := (Germ.coe_eq.mp e).exists
  exact (prefix_regular i (n-i) C.reg).app_inj l

theorem consistent : Compatible (Bonds C.f) C.put := by
  intro i x
  refine Subtype.ext (Germ.coe_eq.mpr ?_)
  filter_upwards [eventually_ge_atTop (i+1)] with n l
  unfold seq
  rw [show n-i=1+(n-(i+1)) by omega,forward_split C.f i 1,comp_app,forward,forward,comp_top]
  rfl

theorem together (p q : C.Space) : ∃ i x y, C.put i x = p ∧ C.put i y = q := by
  obtain ⟨i,x,rfl⟩ := C.covered p
  obtain ⟨j,y,rfl⟩ := C.covered q
  obtain ⟨m,u,v,h,k,_⟩ := C.consistent.joint C.consistent i j x y
  exact ⟨m,u,v,h,k⟩

theorem three (p q r : C.Space) :
    ∃ i x y z, C.put i x = p ∧ C.put i y = q ∧ C.put i z = r := by
  obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
  obtain ⟨j,z,rfl⟩ := C.covered r
  obtain ⟨u,h,_⟩ := C.consistent.push C.consistent (le_max_left i j) x
  obtain ⟨v,k,_⟩ := C.consistent.push C.consistent (le_max_left i j) y
  obtain ⟨w,t,_⟩ := C.consistent.push C.consistent (le_max_right i j) z
  exact ⟨_,u,v,w,h,k,t⟩

theorem compare (i j : ℕ) (x y : Point) :
    C.put i x = C.put j y ↔ C.seq i x (max i j) = C.seq j y (max i j) := by
  have e (i k : ℕ) (l : i ≤ k) (x : Point) : C.put k (C.seq i x k) = C.put i x := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [seq,Nat.add_sub_cancel_left,C.consistent.advance]
  rw [← e i _ (le_max_left i j) x,← e j _ (le_max_right i j) y,(C.put_inj _).eq_iff]

def unit := C.put 0 top

theorem put_top (i : ℕ) : C.put i top = C.unit := by
  apply (C.compare i 0 _ _).mpr
  simp [seq]

theorem put_unit (i : ℕ) (x : Point) : C.put i x = C.unit ↔ x = top := by
  rw [←C.put_top i,(C.put_inj _).eq_iff]

section Binary
variable (op : Point → Point → Point)
  (law : ∀ a x y, app a (op x y) = op (app a x) (app a y))

include law in
theorem map_pair (i : ℕ) (x y : Point) :
    Germ.map₂ op (C.put i x).val (C.put i y).val = (C.put i (op x y)).val :=
  Germ.coe_eq.mpr (Eventually.of_forall fun _ => (law _ _ _).symm)

def pair (law : ∀ a x y, app a (op x y) = op (app a x) (app a y)) (p q : C.Space) : C.Space :=
  ⟨Germ.map₂ op p.val q.val, by
    obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
    exact ⟨i,op x y,(C.map_pair op law i x y).symm⟩⟩

theorem pair_put (i : ℕ) (x y : Point) :
    C.pair op law (C.put i x) (C.put i y) = C.put i (op x y) :=
  Subtype.ext (C.map_pair op law i x y)

end Binary

def applyAt := C.pair app ld
def product := C.pair comp app_comp

@[simp] theorem apply_put (i : ℕ) (x y : Point) :
    C.applyAt (C.put i x) (C.put i y) = C.put i (app x y) := C.pair_put _ _ _ _ _

@[simp] theorem product_put (i : ℕ) (x y : Point) :
    C.product (C.put i x) (C.put i y) = C.put i (comp x y) := C.pair_put _ _ _ _ _

theorem colimit {Y : Type*} (m : Y → Y → Y) (l : ℕ → Point → Y)
    (a : Compatible (Bonds C.f) l) (h : ∀ i, Preserves app m (l i)) :
    ∃! G : C.Space → Y, Preserves C.applyAt m G ∧ ∀ i x, G (C.put i x) = l i x := by
  obtain ⟨G,e,u⟩ := C.consistent.colimit C.put_inj C.covered l a
  refine ⟨G,⟨?_,e⟩,fun T b => u T b.2⟩
  intro p q
  obtain ⟨i,x,y,rfl,rfl⟩ := C.together p q
  rw [apply_put,e,e,e]
  exact h i _ _

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.compare
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.apply_put
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.product_put
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.colimit
