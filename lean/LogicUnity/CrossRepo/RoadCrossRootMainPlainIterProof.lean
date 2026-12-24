import LogicUnity.CrossRepo.RoadCrossRootMainPlainIterLevel

/-!
# The statements of `RoadCrossRootMainPlainIter` are theorems

`iterates_exist_all`, `iterates_unique_all`, `iterations_exist_all`, `iterations_unique_all`, `iterates_agree`, `iterations_agree`, `constant_old`, `constant_new`.

`iterates_exist_card`: the case of uncountable cardinals. `level_exist_of_all`: the new existence contains the old statement `LevelIteratesExist`.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place NormalAt LimC iter_unique)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Dir (kp cst pt)

set_option autoImplicit false

universe u v w

/-! ### Existence -/

theorem iterations_exist_all : IterationsExistAll.{u} := by
  intro κ a δ V ha e hκ h
  obtain ⟨c, hc, t, hE, H⟩ := dataC ha e hκ h
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∃ K : (on X V).M, K.1 = κ.toZFSet ∧
      ∀ (W : Type u) [LinearOrder W], ∃ (D : System (on X V) W) (k : _), IsIterationAt K D k ∧ IsIteration K D := by
    rintro _ rfl
    exact ⟨kp V c, by rw [← hc]; rfl, fun W _ => ⟨dsys hE H W, _, dsys_at hE H W, dsys_iter hE H W⟩⟩
  exact key (L V δ) (by rw [L_eq, t])

theorem iterates_exist_all : IteratesExistAll.{u} := by
  intro κ a δ V ha e hκ h
  obtain ⟨c, hc, t, hE, H⟩ := dataC ha e hκ h
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∃ K : (on X V).M, K.1 = κ.toZFSet ∧
      ∀ (W : Type u) [LinearOrder W], ∃ N j k, IsIterateAt (S₀ := on X V) K W N j k := by
    rintro _ rfl
    exact ⟨kp V c, by rw [← hc]; rfl, fun W _ => ⟨_, _, _, dsit_at hE H W⟩⟩
  exact key (L V δ) (by rw [L_eq, t])

/-! ### Comparison of the definitions -/

section Agree
variable {S₀ : Str.{v}} {K₀ : S₀.M} {W : Type w} [LinearOrder W]

/-- If one structure is an iterate in both senses, then the definitions agree for this S₀ and W, in one direction for well-orders only. -/
theorem agree_of {M : Str.{v}} {i : S₀.M → M.M} {l : W → M.M} (h : IsIterateAt K₀ W M i l) (h' : IsIterate K₀ W M i) (N : Str.{v}) (j : S₀.M → N.M) :
    (∀ k, IsIterateAt K₀ W N j k → IsIterate K₀ W N j) ∧ (WellFoundedLT W → IsIterate K₀ W N j → ∃ k, IsIterateAt K₀ W N j k) := by
  constructor
  · intro k hk
    obtain ⟨r, r1, r2, -⟩ := h.exists_iso hk
    have := h'.iso r1
    simpa only [r2] using this
  · intro _ hN
    obtain ⟨r, r1, r2⟩ := iterates_unique _ _ W _ _ _ _ h' hN
    have := h.iso r1
    simp only [r2] at this
    exact ⟨_, this⟩

/-- The same for systems. -/
theorem agree_sys {M : System S₀ W} {l : ∀ b, Iio b → (M.S b).M} (h : IsIterationAt K₀ M l) (h' : IsIteration K₀ M) (D : System S₀ W) :
    (∀ k, IsIterationAt K₀ D k → IsIteration K₀ D) ∧ (WellFoundedLT W → IsIteration K₀ D → ∃ k, IsIterationAt K₀ D k) := by
  constructor
  · intro k hk
    obtain ⟨r, r1, r2, -, r4⟩ := h.transport hk
    exact h'.transport r1 r2 r4
  · intro _ hD
    obtain ⟨p, u⟩ := iter_to h'
    obtain ⟨p', u'⟩ := iter_to hD
    obtain ⟨e, e1, e2, -⟩ := iter_unique u u'
    exact ⟨_, h.of_iso (D' := D) (r := fun a => (e a).e) (fun a => iso_of (S := M.S a) (T := D.S a) (e a)) e2 e1⟩
end Agree

theorem iterates_agree : IteratesAgree.{u} := by
  intro κ a δ V ha e h K hK W _
  obtain ⟨c, hc, t, hE, H⟩ := dataC ha e (kap_of K hK) h
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ (N : Str.{u+1}) (j : (on X V).M → N.M),
      (∀ k, IsIterateAt (S₀ := on X V) K W N j k → IsIterate (S₀ := on X V) K W N j) ∧
        (WellFoundedLT W → IsIterate (S₀ := on X V) K W N j → ∃ k, IsIterateAt (S₀ := on X V) K W N j k) := by
    rintro _ rfl K hK
    obtain rfl := kp_eq hc K hK
    exact agree_of (dsit_at hE H W) (dsit_iterate hE H W)
  exact key (L V δ) (by rw [L_eq, t]) K hK

theorem iterations_agree : IterationsAgree.{u} := by
  intro κ a δ V ha e h K hK W _
  obtain ⟨c, hc, t, hE, H⟩ := dataC ha e (kap_of K hK) h
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ D : System (on X V) W,
      (∀ k, IsIterationAt K D k → IsIteration K D) ∧ (WellFoundedLT W → IsIteration K D → ∃ k, IsIterationAt K D k) := by
    rintro _ rfl K hK
    obtain rfl := kp_eq hc K hK
    exact agree_sys (dsys_at hE H W) (dsys_iter hE H W)
  exact key (L V δ) (by rw [L_eq, t]) K hK

/-! ### The constant system -/

/-- Final segments of κ are in the level. -/
theorem tail_level {V : Set ZFSet.{u}} {κ δ α : Ordinal.{u}} (hκ : κ < δ) (hα : α < κ) : cut κ (fun ξ => α < ξ) ∈ L V δ := by
  rw [L_eq]
  let φ : MainCoitPart.Rel.F 2 := MainCoitPart.Rel.and' (MainCoitPart.Rel.mem' 0 1) (MainCoitPart.Rel.ordF 1)
  obtain ⟨y, hy, e⟩ := MainCoitPart.Rel.lev_cut (V := V) (a := κ) φ (fun _ : Fin 1 => ⟨α.toZFSet, (MainCoitPart.Rel.ord_mem _ _).mpr hα⟩)
  refine cast (congrArg (· ∈ Lev V δ) (ZFSet.ext fun z => ?_)) (MainCoitPart.Rel.lev_mono (Order.succ_le_of_lt hκ) hy)
  rw [e, mem_cut]
  have o (h : z ∈ Lev V κ) := MainCoitPart.Rel.tr_ordF (V := V) (MainCoitPart.Rel.lev_transitive (V := V) κ) 1
    (Fin.snoc (fun _ : Fin 1 => ⟨α.toZFSet, (MainCoitPart.Rel.ord_mem _ _).mpr hα⟩) ⟨z, h⟩ : Fin 2 → Lev V κ)
  constructor
  · rintro ⟨h, k⟩
    obtain ⟨k1, k2⟩ := (MainCoitPart.Rel.tr_and _ _ _ _ _).mp k
    have k2 : z.IsOrdinal := (o h).mp k2
    have k1 : α.toZFSet ∈ z := k1
    rw [← k2.toZFSet_rank_eq] at k1 ⊢
    exact ⟨_, MainCoitPart.Rel.rank_lt h, rfl, Ordinal.toZFSet_mem_toZFSet_iff.mp k1⟩
  · rintro ⟨ξ, l, rfl, k⟩
    have h : ξ.toZFSet ∈ Lev V κ := (MainCoitPart.Rel.ord_mem _ _).mpr l
    exact ⟨h, (MainCoitPart.Rel.tr_and _ _ _ _ _).mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr k, (o h).mpr (ZFSet.isOrdinal_toZFSet ξ)⟩⟩

/-- No one-element set is large. -/
theorem not_one {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (h : NormalFor V κ δ) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) (x : (lev V δ).M) :
    ¬ (lev V δ).Large K fun t => t = x := by
  rintro ⟨y, h1, h2⟩
  have hy : y.1 ∈ V := h2
  have s : y.1 ⊆ κ.toZFSet := h.sub _ hy
  have mem (z : (lev V δ).M) : z.1 ∈ y.1 ↔ z.1 ∈ κ.toZFSet ∧ z = x := by rw [← hK]; exact h1 z
  have low {ξ : Ordinal.{u}} (l : ξ < κ) : ξ.toZFSet ∈ L V δ := (kap_mem V ξ δ).mpr (l.trans (kap_of K hK))
  obtain ⟨z, hz⟩ : ∃ z, z ∈ y.1 := by
    by_contra q; push Not at q
    exact h.empty ((ZFSet.eq_empty y.1).mpr q ▸ hy)
  obtain ⟨ξ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (s hz)
  have ex : (⟨ξ.toZFSet, low l⟩ : (lev V δ).M) = x := ((mem ⟨_, low l⟩).mp hz).2
  have ey : cut κ (fun η => η = ξ) = y.1 := ZFSet.ext fun z => by
    rw [mem_cut]
    constructor
    · rintro ⟨η, -, rfl, rfl⟩; exact hz
    · intro hz'
      obtain ⟨η, l', rfl⟩ := Ordinal.mem_toZFSet_iff.mp (s hz')
      have := ((mem ⟨_, low l'⟩).mp hz').2.trans ex.symm
      exact ⟨η, l', rfl, Ordinal.toZFSet_injective (congrArg Subtype.val this)⟩
  have i := h.inter (fun η => η = ξ) (fun η => ξ < η) (by rw [ey]; exact y.2) (tail_level (kap_of K hK) l) (by rw [ey]; exact hy) (h.tail ξ l)
  refine h.empty (cast (congrArg (· ∈ V) (ZFSet.ext fun z => ?_)) i)
  rw [mem_cut]
  exact ⟨fun ⟨η, _, _, e, k⟩ => absurd (e ▸ k) (lt_irrefl _), fun hz => absurd hz (ZFSet.notMem_empty _)⟩

theorem constant_new : ConstantNew.{u, w} := by
  intro κ δ V h K hK W _
  refine ⟨fun _ k hk => ?_, fun _ k => not_itself (not_one h K hK) k⟩
  obtain ⟨a, b, l⟩ := exists_pair_lt W
  haveI : Nonempty (Iio b) := ⟨⟨a, l⟩⟩
  exact not_itself (not_one h K hK) (k b) (hk.at_ b)

/-! ### Relation to the older statements -/

/-- For uncountable cardinals. -/
theorem iterates_exist_card (P : IteratesExistAll.{u}) (κ : Ordinal.{u}) (V : Set ZFSet.{u}) (ν : Cardinal.{u}) (hν : ℵ₀ < ν) (hκ : κ < ν.ord) (h : NormalFor V κ ν.ord) :
    ∃ K : (lev V ν.ord).M, K.1 = κ.toZFSet ∧ ∀ (W : Type u) [LinearOrder W], ∃ N j k, IsIterateAt K W N j k :=
  P κ ν.ord ν.ord V (eps_form (card_eps hν)).1 (eps_form (card_eps hν)).2 hκ h

/-- The new existence, with the comparison, contains the old one. -/
theorem level_exist_of_all (P : IteratesExistAll.{u}) (Q : IteratesAgree.{u}) : LevelIteratesExist.{u} := fun κ a δ V ha e hκ h => by
  obtain ⟨K, hK, q⟩ := P κ a δ V ha e hκ h
  refine ⟨K, hK, fun W _ => ?_⟩
  obtain ⟨N, j, k, hN⟩ := q W
  exact ⟨N, j, (Q κ a δ V ha e h K hK W N j).1 k hN⟩

end LogicUnity.CrossRepo.PlainMeas
