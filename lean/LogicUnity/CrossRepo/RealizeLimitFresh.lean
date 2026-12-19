import LogicUnity.CrossRepo.RealizeLimitIdempotent
import LogicUnity.CrossRepo.RealizeLimitStone
import Mathlib.Combinatorics.Hindman

/-!
# Independent and shared witnesses for critical observations

On the full ultrafilter space a repeated variable and two sequentially
sampled variables can give different results. They induce the same
profile for continuous operations on the Laver algebra. The multiplication
map on semigroups of witnesses descends and every idempotent of the
closed image lifts to an idempotent ultrafilter in its own fibre.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Filter Topology

variable {α β γ : Type*}

theorem lim_extend (f : α → Point) : (fun U => lim U f) = Ultrafilter.extend f := by
  funext U
  symm
  exact ultrafilter_extend_eq_iff.mpr (by rw [Ultrafilter.coe_map];exact tends_lim U f)

theorem lim_continuous (f : α → Point) : Continuous (fun U => lim U f) := by
  rw [lim_extend]
  exact continuous_ultrafilter_extend _

theorem lim_pure (f : α → Point) (a : α) : lim (pure a) f = f a :=
  ext _ _ fun n => (read_lim _ _ n _).mpr (show (f a).val n = _ from rfl)

theorem lim_image (f : α → Point) :
    Set.range (fun U => lim U f) = closure (Set.range f) := by
  refine Set.Subset.antisymm ?_ (closure_minimal ?_ (isCompact_range (lim_continuous f)).isClosed)
  · rintro _ ⟨U,rfl⟩
    exact mem_closure_of_tendsto (tends_lim U f) (Eventually.of_forall fun i => Set.mem_range_self i)
  · rintro _ ⟨a,rfl⟩
    exact ⟨pure a,lim_pure f a⟩

/-- Sequential sampling. Membership is quantified first by U, then by V. -/
def fresh (U : Ultrafilter α) (V : Ultrafilter β) (op : α → β → γ) : Ultrafilter γ :=
  U.bind fun a => V.map (op a)

theorem eventually_fresh (U : Ultrafilter α) (V : Ultrafilter β) (op : α → β → γ)
    (p : γ → Prop) :
    (∀ᶠ i in (fresh U V op : Filter γ), p i) ↔
      ∀ᶠ a in (U : Filter α), ∀ᶠ b in (V : Filter β), p (op a b) := Iff.rfl

theorem lim_fresh (U : Ultrafilter α) (V : Ultrafilter β) (op : α → β → γ)
    (f : α → Point) (g : β → Point) (h : γ → Point)
    (mul : Point × Point → Point) (c : Continuous mul)
    (e : ∀ i j, h (op i j) = mul (f i,g j)) :
    lim (fresh U V op) h = mul (lim U f,lim V g) := by
  apply ext
  intro n
  apply (read_lim _ _ _ _).mpr
  apply (eventually_fresh U V op _).mpr
  have t : Tendsto (fun i => mul (f i,lim V g)) (U : Filter α) (𝓝 (mul (lim U f,lim V g))) :=
    c.continuousAt.tendsto.comp ((tends_lim U f).prodMk_nhds tendsto_const_nhds)
  have a := t.eventually ((clopen_cylinder _ n).isOpen.eventually_mem (x:=mul (lim U f,lim V g)) rfl)
  filter_upwards [a] with i hi
  have s : Tendsto (fun j => mul (f i,g j)) (V : Filter β) (𝓝 (mul (f i,lim V g))) :=
    c.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds (tends_lim V g))
  have b := s.eventually ((clopen_cylinder _ n).isOpen.eventually_mem (x:=mul (f i,lim V g)) rfl)
  filter_upwards [b] with j hj
  rw [e]
  exact Eq.trans hj hi

theorem lim_shared (U : Ultrafilter α) (f g : α → Point)
    (mul : Point × Point → Point) (c : Continuous mul) :
    lim U (fun a => mul (f a,g a)) = mul (lim U f,lim U g) :=
  tendsto_nhds_unique (tends_lim _ _)
    (c.continuousAt.tendsto.comp ((tends_lim U f).prodMk_nhds (tends_lim U g)))

theorem lim_app (U : Ultrafilter α) (V : Ultrafilter β) (f : α → Point) (g : β → Point) :
    lim (fresh U V Prod.mk) (fun t => app (f t.1) (g t.2)) = app (lim U f) (lim V g) :=
  lim_fresh U V Prod.mk f g _ _ cont_app (fun _ _ => rfl)

theorem lim_comp (U : Ultrafilter α) (V : Ultrafilter β) (f : α → Point) (g : β → Point) :
    lim (fresh U V Prod.mk) (fun t => comp (f t.1) (g t.2)) = comp (lim U f) (lim V g) :=
  lim_fresh U V Prod.mk f g _ _ cont_comp (fun _ _ => rfl)

theorem fresh_shared (U : Ultrafilter α) (f g : α → Point) :
    lim (fresh U U Prod.mk) (fun t => app (f t.1) (g t.2)) = lim U (fun i => app (f i) (g i)) ∧
    lim (fresh U U Prod.mk) (fun t => comp (f t.1) (g t.2)) = lim U (fun i => comp (f i) (g i)) :=
  ⟨(lim_app _ _ _ _).trans (lim_shared _ _ _ _ cont_app).symm,
   (lim_comp _ _ _ _).trans (lim_shared _ _ _ _ cont_comp).symm⟩

attribute [local instance] Ultrafilter.semigroup Ultrafilter.addSemigroup

section
variable {M : Type*} [Semigroup M] (f : M → Point)
    (hf : ∀ a b, f (a*b) = comp (f a) (f b))

include hf

theorem lim_mul (U V : Ultrafilter M) : lim (U * V) f = comp (lim U f) (lim V f) :=
  lim_fresh U V (· * ·) f f f _ cont_comp hf

theorem lift_idem (x : Point) :
    (∃ U : Ultrafilter M, U * U = U ∧ lim U f = x) ↔
      x ∈ closure (Set.range f) ∧ Idem x := by
  rw [←lim_image]
  constructor
  · rintro ⟨U,u,rfl⟩
    exact ⟨⟨U,rfl⟩,(lim_mul f hf U U).symm.trans (congrArg (fun V => lim V f) u)⟩
  · rintro ⟨⟨U,rfl⟩,i⟩
    let S := {V : Ultrafilter M | lim V f = lim U f}
    have c : IsCompact S := (isClosed_eq (lim_continuous f) continuous_const).isCompact
    have b (V) (v : V ∈ S) (W) (w : W ∈ S) : V * W ∈ S := by
      change lim V f = _ at v
      change lim W f = _ at w
      change lim (V * W) f = _
      rw [lim_mul f hf,v,w]
      exact i
    obtain ⟨V,h,e⟩ := exists_idempotent_in_compact_subsemigroup
      Ultrafilter.continuous_mul_left S ⟨U,rfl⟩ c b
    exact ⟨V,e,h⟩
end

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.lim_image
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.lim_fresh
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.fresh_shared
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.lim_mul
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.lift_idem
