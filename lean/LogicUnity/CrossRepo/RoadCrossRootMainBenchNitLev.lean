import LogicUnity.CrossRepo.RoadCrossRootMainBenchNitSys
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleSeed

/-!
# A named map along the iterates of one level

(L_δ[V], ∈, V) is a level with a normal measure on κ, δ any limit above κ. M_α is its iterate along α, κ_x its critical points, x < α. No iterate has to be well-founded unless this is said.

* `aleIts`: the iterates are a system in the sense of `Its`. So all theorems there hold: the patterns with a named map S are the same for all levels, and S x = y says that the map M_α → M_γ given by S takes κ_x to κ_y.
* `map_unique`: **the map given by σ is the only map M_α → M_γ** that keeps bounded formulas, fixes the images of the elements of L_δ[V] and takes κ_x to κ_σ(x).
* `takes_any`: so S x = y iff every, or some, map of this kind for S takes κ_x to κ_y.
* `stage_ord`, `stage_map`: **the iterate of the stage M_β along α is M_{β+α}, naturally in α**: the map given by τ goes to the map given by β + j ↦ β + τ j, fixed below β.
* `stage_patterns`: **the iterate of a stage has the same patterns at its own indices**; at the indices of L_δ[V] they start at β, and S becomes β + j ↦ β + S j.
* `shift_stage`: **for S x = β + x the named map is the map of L_δ[V] into its stage M_β, iterated α times**: M_α → M_{β+α}.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart.Dir
open LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open LogicUnity.CrossRepo.MainCoitPart.Rel
open LogicUnity.CrossRepo.MainCoitPart.Stg (il ir il_mono ir_mono sum_cases ord_trans)

set_option autoImplicit false
set_option linter.unusedSectionVars false
universe u v

/-! ### The value of a function at a tuple, as a bounded formula -/

/-- u is the tuple of the x_i, inside a structure. -/
def Tp (S : Str.{v}) : ∀ {n : ℕ}, (Fin n → S.M) → S.M → Prop
  | 0, _, u => ∀ z, S.E z u → False
  | 1, x, u => u = x 0
  | n+2, x, u => ∃ a, S.E a u ∧ ∃ t, S.E t a ∧ S.Pr u t (x (Fin.last _)) ∧ Tp S (n := n+1) (Fin.init x) t

theorem bd_tp : ∀ n : ℕ, Bd.{v} (n+1) fun S x => Tp S (Fin.init x : Fin n → S.M) (x (Fin.last n))
  | 0 => Bd.all (Q := fun _ _ _ => False) ⟨_, fun _ _ => rfl⟩ Bd.false
  | 1 => Bd.eq ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩
  | n+2 => by
    have h := bd_tp (n+1)
    refine Bd.ex (Q := fun S x a => ∃ t, S.E t a ∧ S.Pr (x (Fin.last _)) t ((Fin.init x : Fin (n+2) → S.M) (Fin.last _)) ∧ Tp S (Fin.init (Fin.init x : Fin (n+2) → S.M)) t) ⟨_, fun _ _ => rfl⟩ ?_
    refine Bd.ex (Q := fun S x t => S.Pr ((Fin.init x : Fin (n+3) → S.M) (Fin.last _)) t ((Fin.init (Fin.init x : Fin (n+3) → S.M) : Fin (n+2) → S.M) (Fin.last _)) ∧
      Tp S (Fin.init (Fin.init (Fin.init x : Fin (n+3) → S.M) : Fin (n+2) → S.M)) t) ⟨_, fun _ _ => rfl⟩ (Bd.and (bd_pr ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ?_)
    refine (h.rename (Fin.snoc (fun i : Fin (n+1) => i.castSucc.castSucc.castSucc.castSucc) (Fin.last (n+4)) : Fin (n+2) → Fin (n+5))).congr fun S x => iff_of_eq (congrArg₂ _ (funext fun i => ?_) ?_)
    · simp [Fin.init]
    · simp

variable {V₀ : Set ZFSet.{u}}

theorem tpZ : ∀ {n : ℕ} (x : Fin n → ZFSet.{u}) (t : ZFSet.{u}), Tp (ZV V₀) x t ↔ t = ztup x
  | 0, x, t => ⟨fun h => (ZFSet.eq_empty t).mpr fun z hz => h z hz, by rintro rfl z hz; exact ZFSet.notMem_empty z hz⟩
  | 1, x, t => Iff.rfl
  | n+2, x, t => by
    constructor
    · rintro ⟨a, -, s, -, k, h⟩
      rw [(tpZ _ s).mp h] at k
      exact prZ.mp k
    · rintro rfl
      have k : (ZV V₀).Pr (ztup x) (ztup (n := n+1) (Fin.init x)) (x (Fin.last _)) := prZ.mpr rfl
      obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := id k
      exact ⟨a, ha, _, h2.1, k, (tpZ _ _).mpr rfl⟩

/-- z is the value of y at the tuple x. -/
def At (S : Str.{v}) {n : ℕ} (y : S.M) (x : Fin n → S.M) (z : S.M) : Prop := ∃ p, S.E p y ∧ ∃ a, S.E a p ∧ ∃ t, S.E t a ∧ S.Pr p t z ∧ Tp S x t

theorem atZ {n : ℕ} {y z : ZFSet.{u}} {x : Fin n → ZFSet.{u}} : At (ZV V₀) y x z ↔ ZFSet.pair (ztup x) z ∈ y := by
  constructor
  · rintro ⟨p, hp, a, -, t, -, k, h⟩
    rw [(tpZ _ _).mp h] at k
    rw [← prZ.mp k]; exact hp
  · intro h
    have k : (ZV V₀).Pr (ZFSet.pair (ztup x) z) (ztup x) z := prZ.mpr rfl
    obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := id k
    exact ⟨_, h, a, ha, _, h2.1, k, (tpZ _ _).mpr rfl⟩

theorem bd_at' (n : ℕ) : Bd.{v} (n+2) fun S x => At S (x 0) (fun i : Fin n => x i.succ.castSucc) (x (Fin.last _)) := by
  refine Bd.ex (Q := fun S x p => ∃ a, S.E a p ∧ ∃ t, S.E t a ∧ S.Pr p t (x (Fin.last _)) ∧ Tp S (fun i : Fin n => x i.succ.castSucc) t) ⟨_, fun _ _ => rfl⟩ ?_
  refine Bd.ex (Q := fun S x a => ∃ t, S.E t a ∧ S.Pr (x (Fin.last _)) t (x (Fin.last (n+1)).castSucc) ∧ Tp S (fun i : Fin n => x i.succ.castSucc.castSucc) t) ⟨_, fun _ _ => rfl⟩ ?_
  refine Bd.ex (Q := fun S x t => S.Pr (x (Fin.last (n+2)).castSucc) t (x (Fin.last (n+1)).castSucc.castSucc) ∧ Tp S (fun i : Fin n => x i.succ.castSucc.castSucc.castSucc) t) ⟨_, fun _ _ => rfl⟩
    (Bd.and (bd_pr ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ?_)
  refine ((bd_tp n).rename (Fin.snoc (fun i : Fin n => i.succ.castSucc.castSucc.castSucc.castSucc) (Fin.last (n+4)) : Fin (n+1) → Fin (n+5))).congr fun S x => iff_of_eq (congrArg₂ _ (funext fun i => ?_) ?_)
  · simp [Fin.init]
  · simp

/-! ### The iterates -/

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

section Gen
variable {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)

theorem pt_mem_iff {i j : I} : mem hE H I (pt hE H i) (pt hE H j) ↔ i < j := by
  refine ⟨fun h => ?_, Ale.pt_lt hE H⟩
  by_contra q
  obtain ⟨s, h1, h2⟩ : ∃ s : I → Iio c, (place (s i).1).toZFSet ∈ (place (s j).1).toZFSet ∧ (place (s j).1).toZFSet ⊆ (place (s i).1).toZFSet := by
    rcases (not_lt.mp q).eq_or_lt with e | l
    · obtain ⟨s, hs⟩ := Ale.lg_ne hE H h
      exact ⟨s, hs, by rw [e]⟩
    · obtain ⟨s, hs, ks⟩ := Ale.lg_ne hE H (AE.inter h (Ale.pt_lt hE H l))
      exact ⟨s, hs, fun z hz => ord_trans hz ks⟩
  exact ZFSet.mem_irrefl _ (h2 h1)

/-- **Only one map keeps bounded formulas, fixes the images of L_δ[V] and moves the points by σ.** -/
theorem map_unique {j : DIter hE H I → DIter hE H J} (sat : ∀ (n : ℕ) (φ : Fm n) (x : Fin n → DIter hE H I), φ.Sat (dS hE H I) x → φ.Sat (dS hE H J) fun i => j (x i))
    (h0 : ∀ y, j (cst hE H I y) = cst hE H J y) (h1 : ∀ i, j (pt hE H i) = pt hE H (σ i)) (p : DIter hE H I) : j p = map hE H hσ p := by
  obtain ⟨⟨F, n, f, a, ⟨y, hy, ky⟩, rfl⟩, rfl⟩ := Ale.exists_cl p
  obtain ⟨⟨G, hG⟩, eG⟩ := Ale.exists_cl (j (cl hE H ⟨fun s => f (s ∘ a), n, f, a, ⟨y, hy, ky⟩, rfl⟩))
  obtain ⟨φ, kφ⟩ := bd_at'.{u+1} n
  -- the value at the points
  let X : Fin (n+2) → DIter hE H I := Fin.snoc (Fin.cons (cst hE H I ⟨y, hy⟩) fun i => pt hE H (a i) : Fin (n+1) → DIter hE H I) (cl hE H ⟨fun s => f (s ∘ a), n, f, a, ⟨y, hy, ky⟩, rfl⟩)
  let Fs : Fin (n+2) → SName c V I := Fin.snoc (Fin.cons ⟨fun _ => y, cst_mem_name hE hy⟩ fun i => ⟨fun s => (place (s (a i)).1).toZFSet, pt_mem_name hE (a i)⟩ : Fin (n+1) → SName c V I)
    ⟨fun s => f (s ∘ a), n, f, a, ⟨y, hy, ky⟩, rfl⟩
  have eX : X = fun i => cl hE H (Fs i) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [X, Fs, Fin.snoc_last]
    · simp only [X, Fs, Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  have s1 : φ.Sat (dS hE H I) X := by
    rw [eX, Ale.los]
    refine ae_of_forall _ fun s => (kφ _ _).mp (atZ.mpr ?_)
    simp only [Fs, Fin.snoc_last, Fin.snoc_castSucc, Fin.cons_succ]
    exact (ky _).mpr ⟨s ∘ a, rfl⟩
  have s2 := sat _ φ X s1
  let Gs : Fin (n+2) → SName c V J := Fin.snoc (Fin.cons ⟨fun _ => y, cst_mem_name hE hy⟩ fun i => ⟨fun s => (place (s (σ (a i))).1).toZFSet, pt_mem_name hE (σ (a i))⟩ : Fin (n+1) → SName c V J) ⟨G, hG⟩
  have eY : (fun i => j (X i)) = fun i => cl hE H (Gs i) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [X, Gs, Fin.snoc_last]; exact eG.symm
    · simp only [X, Gs, Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun i => ?_) i
      · exact h0 _
      · exact h1 _
  rw [eY, Ale.los] at s2
  rw [← eG]
  refine Ale.cl_eq.mpr (AE.mono s2 fun s hs => ?_)
  have hs := atZ.mp ((kφ _ _).mpr hs)
  simp only [Gs, Fin.snoc_last, Fin.snoc_castSucc, Fin.cons_succ] at hs
  obtain ⟨t, ht⟩ := (ky _).mp hs
  obtain ⟨e1, e2⟩ := ZFSet.pair_injective ht
  have : s ∘ σ ∘ a = t := by
    have := otup_inj (s := pl c (s ∘ σ ∘ a)) (s' := pl c t) e1
    exact funext fun i => Subtype.ext (place_inj (congrFun this i))
  change G s = f ((s ∘ σ) ∘ a)
  rw [e2, ← this]; rfl

end Gen

/-! ### Along ordinals -/

/-- An increasing map of the indices, on the types of the ordinals. -/
noncomputable def om {α γ : Ordinal.{u}} (σ : Iio α → Iio γ) : α.ToType → γ.ToType := fun x => ToType.mk (σ (ToType.mk.symm x))

theorem om_strict {α γ : Ordinal.{u}} {σ : Iio α → Iio γ} (h : StrictMono σ) : StrictMono (om σ) := fun _ _ l => ToType.mk.strictMono (h (ToType.mk.symm.strictMono l))

theorem om_mk {α γ : Ordinal.{u}} (σ : Iio α → Iio γ) (x : Iio α) : om σ (ToType.mk x) = ToType.mk (σ x) := by simp [om]

/-- M_α. -/
abbrev Mi (α : Ordinal.{u}) : Type (u+1) := DIter hE H α.ToType
/-- **The point κ_x of M_α.** -/
noncomputable abbrev kpt {α : Ordinal.{u}} (x : Iio α) : Mi hE H α := pt hE H (ToType.mk x)
/-- **The map M_α → M_γ given by σ.** -/
noncomputable abbrev mpo {α γ : Ordinal.{u}} (σ : Iio α → Iio γ) (h : StrictMono σ) : Mi hE H α → Mi hE H γ := map hE H (om_strict h)

/-- **The iterates of a level as a system.** -/
noncomputable def aleIts : Its.{u, u+1} where
  X := Mi hE H
  lt p q := mem hE H _ p q
  map := mpo hE H
  pt := kpt hE H
  lt_iff _ _ := (pt_mem_iff hE H).trans (OrderIso.lt_iff_lt _)
  map_pt σ _ x := congrArg (pt hE H) (om_mk σ x)

/-- j is a map M_α → M_γ that keeps bounded formulas and fixes the images of the elements of L_δ[V]. -/
structure Over {α γ : Ordinal.{u}} (j : Mi hE H α → Mi hE H γ) : Prop where
  sat : ∀ (n : ℕ) (φ : Fm n) (x : Fin n → Mi hE H α), φ.Sat (dS hE H α.ToType) x → φ.Sat (dS hE H γ.ToType) fun i => j (x i)
  cst : ∀ y, j (cst hE H _ y) = cst hE H _ y

theorem over_map {α γ : Ordinal.{u}} (σ : Iio α → Iio γ) (h : StrictMono σ) : Over hE H (mpo hE H σ h) := ⟨fun _ φ x k => (map_sat hE H _ φ x).mpr k, fun _ => rfl⟩

/-- **The map given by σ is the only one.** -/
theorem over_unique {α γ : Ordinal.{u}} {σ : Iio α → Iio γ} (h : StrictMono σ) {j : Mi hE H α → Mi hE H γ} (hj : Over hE H j) (k : ∀ x, j (kpt hE H x) = kpt hE H (σ x)) : j = mpo hE H σ h :=
  funext fun p => map_unique hE H (om_strict h) hj.sat hj.cst (fun i => by
    obtain ⟨x, rfl⟩ := ToType.mk.surjective i
    rw [om_mk]; exact k x) p

/-- **S x = y, by any map that moves the points by S.** -/
theorem takes_any {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {α γ : Ordinal.{u}} (l : α ≤ γ) (h : ∀ x < α, S x < γ) {j i : Mi hE H α → Mi hE H γ} (hj : Over hE H j) (hi : Over hE H i)
    (kj : ∀ x, j (kpt hE H x) = kpt hE H (res S h x)) (ki : ∀ x, i (kpt hE H x) = kpt hE H (inc l x)) (x y : Iio α) : j (kpt hE H x) = i (kpt hE H y) ↔ S x = y := by
  rw [over_unique hE H (res_strict hS h) hj kj, over_unique hE H (inc_strict l) hi ki]
  exact (aleIts hE H).takes_at hS l h x y

/-! ### The iterate of a stage -/

section Stage
variable {β : Ordinal.{u}} (T : Stg hE H β.ToType)

/-- τ above β, the identity below β. -/
noncomputable def above (β : Ordinal.{u}) {α γ : Ordinal.{u}} (τ : Iio α → Iio γ) (z : Iio (β + α)) : Iio (β + γ) :=
  if h : (z : Ordinal.{u}) < β then ⟨z, lt_of_lt_of_le h le_self_add⟩ else shiftBy β (τ ⟨z - β, by
    change (z : Ordinal.{u}) - β < α
    rw [← add_lt_add_iff_left β, Ordinal.add_sub_cancel_of_le (not_lt.mp h)]; exact z.2⟩)

theorem above_shift' {α γ : Ordinal.{u}} (τ : Iio α → Iio γ) (x : Iio α) : above β τ (shiftBy β x) = shiftBy β (τ x) := by
  have h : ¬ (shiftBy β x : Ordinal.{u}) < β := not_lt.mpr le_self_add
  rw [above, dif_neg h]
  exact congrArg (fun z => shiftBy β (τ z)) (Subtype.ext (Ordinal.add_sub_cancel β _))

theorem above_low {α γ : Ordinal.{u}} (τ : Iio α → Iio γ) (x : Iio β) : above β τ (inc le_self_add x) = inc le_self_add x := dif_pos (iio_lt x)

theorem above_cases {α : Ordinal.{u}} (z : Iio (β + α)) : (∃ x : Iio β, z = inc le_self_add x) ∨ ∃ x : Iio α, z = shiftBy β x := by
  by_cases h : (z : Ordinal.{u}) < β
  · exact Or.inl ⟨⟨z, h⟩, rfl⟩
  · refine Or.inr ⟨⟨z - β, ?_⟩, Subtype.ext (Ordinal.add_sub_cancel_of_le (not_lt.mp h)).symm⟩
    change (z : Ordinal.{u}) - β < α
    rw [← add_lt_add_iff_left β, Ordinal.add_sub_cancel_of_le (not_lt.mp h)]; exact z.2

theorem above_strict {α γ : Ordinal.{u}} {τ : Iio α → Iio γ} (h : StrictMono τ) : StrictMono (above β τ) := by
  intro z z' l
  rcases above_cases z with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases above_cases z' with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [above_low, above_low]; exact l
  · rw [above_low, above_shift']; exact Subtype.mk_lt_mk.mpr ((iio_lt x).trans_le le_self_add)
  · exact absurd l (not_lt.mpr (Subtype.mk_le_mk.mpr ((iio_lt y).le.trans le_self_add)))
  · rw [above_shift', above_shift']
    exact Subtype.mk_lt_mk.mpr ((add_lt_add_iff_left β).mpr (h (Subtype.mk_lt_mk.mpr ((add_lt_add_iff_left β).mp l))))

/-- **The iterate of the stage M_β along α is M_{β+α}.** Its point with index x is κ_{β+x}, and its elements from the stage are the elements of M_β. -/
theorem stage_ord (α : Ordinal.{u}) : ∃ i : Str.Iso (dS T.omc T.nor α.ToType) (dS hE H (β + α).ToType),
    (∀ x : Mi hE H β, i.e (cst T.omc T.nor _ (T.i.e x)) = mpo hE H (inc le_self_add) (inc_strict _) x) ∧ ∀ x : Iio α, i.e (kpt T.omc T.nor x) = kpt hE H (shiftBy β x) := by
  let r : (β.ToType ⊕ₗ α.ToType) → (β + α).ToType := fun x => match ofLex x with
    | .inl a => ToType.mk (inc le_self_add (ToType.mk.symm a))
    | .inr b => ToType.mk (shiftBy β (ToType.mk.symm b))
  have hr : StrictMono r := by
    intro x y l
    rcases sum_cases β.ToType x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases sum_cases β.ToType y with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · exact ToType.mk.strictMono (inc_strict _ (ToType.mk.symm.strictMono ((il_mono β.ToType α.ToType).lt_iff_lt.mp l)))
    · exact ToType.mk.strictMono (Subtype.mk_lt_mk.mpr ((iio_lt (ToType.mk.symm a)).trans_le le_self_add))
    · exact absurd l (not_lt.mpr (Sum.Lex.inl_lt_inr a' b).le)
    · exact ToType.mk.strictMono (Subtype.mk_lt_mk.mpr ((add_lt_add_iff_left β).mpr (ToType.mk.symm.strictMono ((ir_mono (I := β.ToType) (J := α.ToType)).lt_iff_lt.mp l))))
  have sr : Function.Surjective r := by
    intro z
    obtain ⟨z, rfl⟩ := ToType.mk.surjective z
    rcases above_cases z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨il _ _ (ToType.mk x), congrArg (fun x => ToType.mk (inc le_self_add x)) (ToType.mk.symm_apply_apply x)⟩
    · exact ⟨ir (ToType.mk x), congrArg (fun x => ToType.mk (shiftBy β x)) (ToType.mk.symm_apply_apply x)⟩
  obtain ⟨i, h1, h2⟩ := stage_add hE H β.ToType T α.ToType
  obtain ⟨k, hk⟩ := iso_of_surj hE H hr sr
  refine ⟨i.trans k, fun x => ?_, fun x => ?_⟩
  · change k.e (i.e _) = _
    rw [h1, hk]
    exact map_comp' hE H _ hr _ rfl x
  · change k.e (i.e _) = _
    rw [h2, hk]
    exact congrArg (pt hE H) (congrArg (fun x => ToType.mk (shiftBy β x)) (ToType.mk.symm_apply_apply x))

/-- **The isomorphisms respect the maps**: the map given by τ between iterates of the stage is the map between iterates of L_δ[V] that is τ above β and fixes all indices below β. -/
theorem stage_map {α γ : Ordinal.{u}} {τ : Iio α → Iio γ} (hτ : StrictMono τ) {i : Str.Iso (dS T.omc T.nor α.ToType) (dS hE H (β + α).ToType)} {k : Str.Iso (dS T.omc T.nor γ.ToType) (dS hE H (β + γ).ToType)}
    (i1 : ∀ x : Mi hE H β, i.e (cst T.omc T.nor _ (T.i.e x)) = mpo hE H (inc le_self_add) (inc_strict _) x) (i2 : ∀ x : Iio α, i.e (kpt T.omc T.nor x) = kpt hE H (shiftBy β x))
    (k1 : ∀ x : Mi hE H β, k.e (cst T.omc T.nor _ (T.i.e x)) = mpo hE H (inc le_self_add) (inc_strict _) x) (k2 : ∀ x : Iio γ, k.e (kpt T.omc T.nor x) = kpt hE H (shiftBy β x))
    (p : Mi T.omc T.nor α) : k.e (mpo T.omc T.nor τ hτ p) = mpo hE H (above β τ) (above_strict hτ) (i.e p) := by
  let j : Mi T.omc T.nor α → Mi T.omc T.nor γ := fun p => k.e.symm (mpo hE H (above β τ) (above_strict hτ) (i.e p))
  have hj : Over T.omc T.nor j := by
    refine ⟨fun n φ x h => ?_, fun y => ?_⟩
    · have := (map_sat hE H (om_strict (above_strict (β := β) hτ)) φ _).mpr ((i.sat φ x).mp h)
      exact (k.symm.sat φ _).mp this
    · obtain ⟨x, rfl⟩ := T.i.e.surjective y
      refine k.e.injective ?_
      change k.e (k.e.symm _) = _
      rw [k.e.apply_symm_apply, i1, k1]
      refine map_comp' hE H _ _ (om_strict (inc_strict le_self_add)) (funext fun z => ?_) x
      obtain ⟨z, rfl⟩ := ToType.mk.surjective z
      change om _ (om _ _) = _
      rw [om_mk, om_mk, om_mk, above_low]
  have e := over_unique T.omc T.nor hτ hj fun x => by
    refine k.e.injective ?_
    change k.e (k.e.symm _) = _
    rw [k.e.apply_symm_apply, i2, k2]
    refine congrArg (pt hE H) ?_
    rw [om_mk, above_shift']
  rw [← e]; exact k.e.apply_symm_apply _

/-- **The shift is the map into the stage, iterated.** Let S x = β + x. The map M_α → M_{β+α} given by S, seen in the iterate of the stage M_β along α, takes the image of y ∈ L_δ[V] to the image of
j(y), where j : L_δ[V] → M_β, and the point with index x to the point with index x; and it is the only map with this property that keeps bounded formulas. So S x = y says that κ_y is the point with
index x of the iteration that starts with M_β. -/
theorem shift_stage (α : Ordinal.{u}) : ∃ i : Str.Iso (dS T.omc T.nor α.ToType) (dS hE H (β + α).ToType),
    (∀ y, i.e (cst T.omc T.nor _ (T.i.e (cst hE H _ y))) = mpo hE H (shiftBy β) (fun _ _ l => (add_lt_add_iff_left β).mpr l) (cst hE H _ y)) ∧
    (∀ x : Iio α, i.e (kpt T.omc T.nor x) = mpo hE H (shiftBy β) (fun _ _ l => (add_lt_add_iff_left β).mpr l) (kpt hE H x)) ∧
    (∀ x : Iio α, ∀ y : Iio (β + α), i.e (kpt T.omc T.nor x) = kpt hE H y ↔ β + (x : Ordinal.{u}) = y) ∧
    ∀ j : Mi hE H α → Mi T.omc T.nor α, (∀ (n : ℕ) (φ : Fm n) (x : Fin n → Mi hE H α), φ.Sat (dS hE H α.ToType) x → φ.Sat (dS T.omc T.nor α.ToType) fun i => j (x i)) →
      (∀ y, j (cst hE H _ y) = cst T.omc T.nor _ (T.i.e (cst hE H _ y))) → (∀ x : Iio α, j (kpt hE H x) = kpt T.omc T.nor x) →
      ∀ p, i.e (j p) = mpo hE H (shiftBy β) (fun _ _ l => (add_lt_add_iff_left β).mpr l) p := by
  obtain ⟨i, h1, h2⟩ := stage_ord hE H T α
  have hs : StrictMono (shiftBy (β := α) β) := fun _ _ l => (add_lt_add_iff_left β).mpr l
  have m (x : Iio α) : mpo hE H (shiftBy β) hs (kpt hE H x) = kpt hE H (shiftBy β x) := congrArg (pt hE H) (om_mk _ _)
  refine ⟨i, fun y => h1 _, fun x => (h2 x).trans (m x).symm, fun x y => ?_, fun j hj j0 j1 p => ?_⟩
  · rw [h2]
    exact ⟨fun e => congrArg Subtype.val ((aleIts hE H).pt_inj e), fun e => congrArg (kpt hE H) (Subtype.ext e)⟩
  · refine congrFun (over_unique hE H hs (j := fun p => i.e (j p)) ⟨fun n φ x k => (i.sat φ _).mp (hj n φ x k), fun y => ?_⟩ fun x => ?_) p
    · change i.e (j _) = _; rw [j0]; exact h1 _
    · change i.e (j _) = _; rw [j1]; exact h2 x

/-- **The patterns of the iterate of a stage.** N is the iterate of the stage M_β along α, seen in M_{β+α}. Its points with the indices x are the points with the indices β + x, and they are a copy for N iff
the indices β + x are a copy that starts at β, with S seen from β: β + j ↦ β + S j. By `above_iff` this is S itself, for all copies, iff S β = β + S 0. -/
theorem stage_patterns {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) (α : Ordinal.{u}) : ∃ i : Str.Iso (dS T.omc T.nor α.ToType) (dS hE H (β + α).ToType),
    ∀ (P : Nam), GoodN P → ∀ x : Fin P.1.1 → Iio α, (∀ t, i.e (kpt T.omc T.nor (x t)) = kpt hE H (shiftBy β (x t))) ∧
      ((aleIts T.omc T.nor).ItCopy hS P (kpt T.omc T.nor ∘ x) ↔ (aleIts hE H).ItCopy hS P (kpt hE H ∘ x)) ∧
      ((aleIts T.omc T.nor).ItCopy hS P (kpt T.omc T.nor ∘ x) ↔ CopyA (conj S β) β P (shiftBy β ∘ x)) := by
  obtain ⟨i, -, h2⟩ := stage_ord hE H T α
  exact ⟨i, fun P g x => ⟨fun t => h2 _, (aleIts T.omc T.nor).its_same hS (aleIts hE H) P x, ((aleIts T.omc T.nor).its_copy hS P x).trans (above_conj S g.1 x).symm⟩⟩

end Stage

end

end LogicUnity.CrossRepo.MainBenchMrp
