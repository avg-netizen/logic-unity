import LogicUnity.CrossRepo.RealizeLimitQuotients
import LogicUnity.CrossRepo.RealizeLimitSparsity

/-!
# Every algebraic endomorphism is a unique left translation

The compact Laver algebra needs only its application operation.
Its own endomorphism monoid recovers composition. Neither topology
nor the composition law needs to be included in the morphism data.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Proofs.III25 LogicUnity.TrackA LaverFBridge

def End (g : Point → Point) := ∀ a b, g (app a b) = app (g a) (g b)

variable {g : Point → Point}

theorem End.level (h : End g) (n : ℕ) : ∃ k, Through (fun z => (g z).val n) k := by
  have r : Respects (fun z => (g z).val n) := by
    intro a b c d e t
    dsimp only at *
    rw [h,h,app_at,app_at,e,t]
  exact r.finite_iff.mp ((Set.finite_Iic (2^n)).subset (by
    rintro _ ⟨z,rfl⟩
    exact (range _ _).2))

theorem End.continuous (h : End g) : Continuous g := by
  constructor
  intro s o
  apply isOpen_iff_forall_mem_open.mpr
  intro x p
  obtain ⟨n,e⟩ := cylinder_basis o (show g x ∈ s from p)
  obtain ⟨k,t⟩ := h.level n
  exact ⟨cylinder x k,fun y b => e (show g y ∈ cylinder (g x) n from t b),
    (clopen_cylinder _ _).isOpen,rfl⟩

theorem End.unique (h : End g) {u : Point → Point} (c : End u) (a : g gen = u gen) :
    g = u := by
  apply dense_word.equalizer h.continuous c.continuous
  funext w
  change g (word w) = u (word w)
  induction w with
  | gen => exact a
  | dot w v ih ij => rw [←app_word,h,c,ih,ij]

theorem End.translation (h : End g) : g = app (back (g gen)) :=
  h.unique (ld _) (back_gen _).symm

theorem endomorphisms (g : Point → Point) : End g ↔ ∃! x, g = app x := by
  refine ⟨fun h => ⟨_,h.translation,fun y e => ?_⟩,?_⟩
  · rw [e,gen_back]
  · rintro ⟨x,rfl,_⟩
    exact ld x

theorem End.nonexpanding (h : End g) {x y : Point} {n : ℕ} (e : x.val n = y.val n) :
    (g x).val n = (g y).val n := by
  rw [h.translation,app_eq_iff]
  exact earlier _ _ (width_le _ _) e

theorem End.mixed (h : End g) (x y : Point) : g (comp x y) = comp (g x) (g y) := by
  rw [h.translation,app_comp]

theorem End.unit (h : End g) : g top = top := by rw [h.translation,app_top]

theorem End.onto (h : End g) : Function.Surjective g ↔ g = id := by
  refine ⟨fun t => ?_,fun e => e.symm ▸ Function.surjective_id⟩
  obtain ⟨x,a⟩ := t gen
  let y := back (g gen)
  have v : app y x = gen := by rw [←show g = app y from h.translation,a]
  have p : y = top := by
    apply ext
    intro n
    have e : value (2^n) (y.val n) (x.val n) = 1 :=
      congrArg (fun z : Point => z.val n) v
    obtain ⟨b,l⟩ := range y n
    by_contra u
    have i := (Proofs.III25.value_range b l (range x n).1 (range x n).2).2.2
      (lt_of_le_of_ne l u)
    have j : y.val n < 1 := i.trans_eq e
    omega
  exact h.translation.trans (show app y = id by rw [p];exact funext top_app)

theorem End.injective_iff (h : End g) :
    Function.Injective g ↔ Regular (back (g gen)) := by
  conv_lhs => rw [h.translation]
  exact regular_iff_app_inj.symm

/-- Evaluation at the generator is a bijection from morphisms to points. -/
def solutions : {g : Point → Point // End g} ≃ Point where
  toFun g := g.val gen
  invFun y := ⟨app (back y),ld _⟩
  left_inv g := Subtype.ext g.prop.translation.symm
  right_inv y := back_gen y

theorem morphism_product (x y : Point) :
    app (comp x y) = app x ∘ app y := funext (comp_app x y)

/-- The algebraic endomorphism monoid recovers composition with its
actual topology of pointwise convergence. -/
def end_space : Point ≃ₜ {g : Point → Point // End g} where
  toFun x := ⟨app x,ld _⟩
  invFun g := back (g.val gen)
  left_inv x := gen_back x
  right_inv g := Subtype.ext g.prop.translation.symm
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun _ => cont_app.comp (continuous_id.prodMk continuous_const)) _
  continuous_invFun := cont_back.comp ((continuous_apply gen).comp continuous_subtype_val)

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.End.continuous
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.endomorphisms
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.End.onto
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.end_space
