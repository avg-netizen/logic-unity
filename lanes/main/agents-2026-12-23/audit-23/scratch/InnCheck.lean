import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnShort

/-! audit-23: `limits_unbounded`, `omega_lt`: `IsMeasure c U` gives that the limits are unbounded in κ, so κ > ω. -/
namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder
set_option autoImplicit false
universe u
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}

/-- The predecessor, for successors, and the identity on limits, has a number below δ. -/
theorem numF_pred (hδ : LimC (typeLT A)) : ∃ f : (Fin 1 → Iio c) → Iio c, NumF c U (fun s => (f s).1) ∧
    ∀ s, place (s 0).1 ≤ place (f s).1 + 1 ∧ ∀ y, place (s 0).1 ≤ y + 1 → place (f s).1 ≤ y := by
  obtain ⟨d, d', hd, hd', h, -, hdd, l⟩ := two_closed (c := c) (k := 0) hδ Fin.elim0 (fun i => i.elim0)
  obtain ⟨F, hF, k⟩ := exists_least (N := lift c U) (n := 1) hd (G := fun v y => ¬ y + 1 < (v 0).1)
    (Dt.not (Dt.lt (Fnc.succ hd (.proj (Fin.last 1) fun _ => rfl)) (.proj (0 : Fin 1).castSucc fun _ => rfl)))
  have key (s : Fin 1 → Iio c) : place (s 0).1 ≤ F (em h s) + 1 ∧ ∀ y, place (s 0).1 ≤ y + 1 → F (em h s) ≤ y := by
    have self : ¬ place (s 0).1 + 1 < ((em h s) 0).1 := not_lt.mpr (Order.le_succ _)
    have lt := (place_lt.mpr (s 0).2).trans h
    obtain ⟨h1, h2⟩ := (k (em h s)).1 ⟨_, lt, self⟩
    refine ⟨not_lt.mp h1, fun y hy => ?_⟩
    rcases lt_or_ge y d with l' | l'
    · exact h2 y l' (not_lt.mpr hy)
    · exact (hF.1 _).le.trans l'
  have b (s : Fin 1 → Iio c) : F (em h s) < place c :=
    ((key s).2 _ (Order.le_succ _)).trans_lt (place_lt.mpr (s 0).2)
  choose f hf using fun s => below (c := c) (b s)
  obtain ⟨b', h1, h2⟩ := fn_num (U := U) (f := fun s => (f s).1) hd h hd' hdd hF fun s => (hf s).symm
  exact ⟨f, ⟨b', h1.trans l, h2⟩, fun s => by rw [hf]; exact key s⟩

/-- **The limits are unbounded in κ.** -/
theorem limits_unbounded (hδ : LimC (typeLT A)) (m : IsMeasure c U) (a : Iio c) :
    ∃ x : Iio c, a < x ∧ Order.IsSuccLimit (place x.1) := by
  let M := inner hδ m
  have : M.D.NeBot := M.neBot
  obtain ⟨f, hf, k⟩ := numF_pred (c := c) (U := U) hδ
  have hf : f ∈ M.fn 1 := hf
  rcases M.decide (M.lt hf (M.coord 0)) Fin.elim0 with e | e
  · obtain ⟨g, -, hg⟩ := M.press hf
    have e1 := hg Fin.elim0 e
    obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (Filter.inter_mem e1 (M.tail (g Fin.elim0)))
    obtain ⟨z, hz, hz'⟩ := Filter.nonempty_of_mem (Filter.inter_mem e1 (M.tail x))
    have hz : f (sn Fin.elim0 z) = g Fin.elim0 := hz
    have h1 := (k (sn Fin.elim0 z)).1
    rw [hz] at h1
    have h2 : place (g Fin.elim0).1 + 1 ≤ place x.1 := Order.add_one_le_of_lt (place_lt.mpr hx')
    have h3 : place z.1 ≤ place x.1 := h1.trans h2
    exact absurd (place_lt.mpr hz' : place x.1 < place z.1) (not_lt.mpr h3)
  · obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (Filter.inter_mem e (M.tail a))
    have hx : ¬ f (sn Fin.elim0 x) < x := hx
    refine ⟨x, hx', ?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit (place x.1) with z | ⟨y, z⟩ | z
    · exact absurd (place_lt.mpr hx' : place a.1 < place x.1) (by rw [z]; exact not_lt_zero)
    · have := (k (sn Fin.elim0 x)).2 y z.symm.le
      exact absurd (place_lt.mp (this.trans_lt ((Order.lt_succ y).trans_eq z))) hx
    · exact z

/-- **κ > ω**, if κ ≠ 0; and κ ≠ 0 since ∅ is not in U. -/
theorem omega_lt (hδ : LimC (typeLT A)) (m : IsMeasure c U) : ω < place c := by
  have : (inner hδ m).D.NeBot := (inner hδ m).neBot
  obtain ⟨a⟩ : Nonempty (Iio c) := (inner hδ m).D.nonempty_of_neBot
  obtain ⟨x, -, h⟩ := limits_unbounded hδ m a
  exact (omega0_le_of_isSuccLimit h).trans_lt (place_lt.mpr x.2)
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.limits_unbounded
#print axioms LogicUnity.CrossRepo.MainCoitPart.omega_lt
