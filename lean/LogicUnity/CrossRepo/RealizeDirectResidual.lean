import LogicUnity.CrossRepo.RealizeDirectDiagonal

/-!
# Reading the residual quotient by a natural number

The image of a diagonal limit in its compact model consists exactly
of the nonpositive integers, read as coherent positive residues.
The depth of a residue at the stage's critical index is independent
of the chosen name.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open AppDyadicCritical

def Negative (x : Point) (d : ℕ) := ∀ᶠ n in atTop, x.val n + d = 2^n

theorem Negative.unique {x : Point} {a b : ℕ} (h : Negative x a) (g : Negative x b) :
    a = b := by
  obtain ⟨_,u,v⟩ := (h.and g).exists
  omega

theorem Negative.det {x y : Point} {a : ℕ} (h : Negative x a) (g : Negative y a) :
    x = y := by
  apply RealizeLaverLimit.ext
  intro n
  obtain ⟨j,l,u,v⟩ := ((eventually_ge_atTop n).and (h.and g)).exists
  exact earlier x y l (by omega)

theorem negative_edge (k : ℕ) (x : Point) :
    Negative (app (edge k) x) (2^k - x.val k) := by
  unfold Negative
  filter_upwards [eventually_gt_atTop k] with n h
  rw [edge_apply_late _ h]
  have := edge_late h
  have := (range x k).2
  omega

def neg (d : ℕ) := app (edge d) (word (shiftWord (2^d-d-1)))

theorem neg_spec (d : ℕ) : Negative (neg d) d := by
  have l : d < 2^d := Nat.lt_two_pow_self
  have p : 0 < 2^d-d := Nat.sub_pos_of_lt l
  have e := negative_edge d (word (shiftWord (2^d-d-1)))
  rw [numeral_at p (Nat.sub_le _ _),Nat.sub_sub_self (Nat.le_of_lt l)] at e
  exact e

theorem neg_inj : Function.Injective neg :=
  fun i j e => (neg_spec i).unique (e.symm ▸ neg_spec j)

namespace Series.Diagonal
variable {C : Series} (D : C.Diagonal)
include D

theorem residual_image : Set.range C.completion = Set.range neg := by
  ext x
  rw [D.inherited]
  constructor
  · rintro ⟨k,e⟩
    exact ⟨_,(neg_spec _).det (e ▸ negative_edge k x)⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d,by rw [neg,←comp_app,edge_comp,min_self]⟩

theorem residual_exists (p : C.Space) : ∃ d, Negative (C.completion p) d := by
  obtain ⟨i,x,rfl⟩ := C.covered p
  rw [D.at_stage]
  exact ⟨_,negative_edge _ _⟩

noncomputable def residue (D : C.Diagonal) (p : C.Space) := (D.residual_exists p).choose

theorem residue_spec (p : C.Space) : Negative (C.completion p) (D.residue p) :=
  (D.residual_exists p).choose_spec

theorem residue_put (i : ℕ) (x : Point) :
    D.residue (C.put i x) = 2^(D.indices i) - x.val (D.indices i) := by
  apply (D.residue_spec _).unique
  rw [D.at_stage]
  exact negative_edge _ _

theorem residue_onto : Function.Surjective D.residue := by
  intro d
  have m : neg d ∈ Set.range C.completion := D.residual_image.symm ▸ Set.mem_range_self _
  obtain ⟨p,e⟩ := m
  exact ⟨p,(D.residue_spec p).unique (e.symm ▸ neg_spec d)⟩

theorem residue_equal (p q : C.Space) :
    D.residue p = D.residue q ↔ C.cut D.firstInfinite p = C.cut D.firstInfinite q := by
  rw [←D.kernel]
  exact ⟨fun e => (D.residue_spec p).det (e.symm ▸ D.residue_spec q),
    fun e => (D.residue_spec p).unique (e.symm ▸ D.residue_spec q)⟩

end Series.Diagonal
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.residual_image
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.residue_put
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.residue_onto
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.residue_equal
