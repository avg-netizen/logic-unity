import LogicUnity.CrossRepo.RoadCrossRootMainBenchNitLev
import BysTest

/-!
# What the points of the iterates can say

* `Its.red`, `can`, `red_iso`, `points_only`: **everything that is defined from the points κ_x, their order and the maps between the iterates, applied to points, is the same for all systems of iterates**: it is a
  statement about the indices and the increasing maps between them.
* `same_truth`, `def_dep`: **a relation on the points given by a bounded formula in one iterate, with elements of L_δ[V] as parameters, depends only on the order of the points.** So already order alone sees it.
* `moves_iff`: some map fixes κ_x and all points below, moves some point between κ_x and κ_y, and takes the points between them below κ_y, iff x + ω ≤ y. `moves_steps`: so this is a size of a step.
-/

namespace LogicUnity.CrossRepo.MainBenchBys
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchElf
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart.Dir
open LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open LogicUnity.CrossRepo.MainCoitPart.Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false
universe u w

/-! ### Points, order and maps -/

/-- The system of the indices themselves. -/
def can : Its.{u, u+1} where
  X α := Iio α
  lt x y := x < y
  map σ _ := σ
  pt x := x
  lt_iff _ _ := Iff.rfl
  map_pt _ _ _ := rfl

/-- **Only the points**: the part of a system that consists of the points. -/
def red (M : Its.{u, w}) : Its.{u, w} where
  X α := {p : M.X α // ∃ x, M.pt x = p}
  lt p q := M.lt p.1 q.1
  map σ h p := ⟨M.map σ h p.1, by obtain ⟨p, x, rfl⟩ := p; exact ⟨σ x, (M.map_pt σ h x).symm⟩⟩
  pt x := ⟨M.pt x, x, rfl⟩
  lt_iff := M.lt_iff
  map_pt σ h x := Subtype.ext (M.map_pt σ h x)

/-- An isomorphism of systems. -/
structure ItsIso (M N : Its.{u, w}) where
  e : ∀ α : Ordinal.{u}, M.X α ≃ N.X α
  lt : ∀ {α : Ordinal.{u}} (p q : M.X α), N.lt (e α p) (e α q) ↔ M.lt p q
  map : ∀ {α γ : Ordinal.{u}} (σ : Iio α → Iio γ) (h : StrictMono σ) (p : M.X α), e γ (M.map σ h p) = N.map σ h (e α p)
  pt : ∀ {α : Ordinal.{u}} (x : Iio α), e α (M.pt x) = N.pt x

/-- **The points of any system are the indices.** -/
noncomputable def redIso (M : Its.{u, u+1}) : ItsIso can (red M) where
  e _ := Equiv.ofBijective (fun x => ⟨M.pt x, x, rfl⟩) ⟨fun _ _ h => M.pt_inj (congrArg Subtype.val h), fun ⟨_, x, h⟩ => ⟨x, Subtype.ext h⟩⟩
  lt p q := M.lt_iff p q
  map σ h p := Subtype.ext (M.map_pt σ h p).symm
  pt _ := rfl

/-- A property of tuples in systems, defined for all systems. -/
abbrev Prp (n : ℕ) := ∀ (M : Its.{u, u+1}) (α : Ordinal.{u}), (Fin n → M.X α) → Prop

/-- Isomorphic systems have the same property. This holds for everything that is defined in the language of order, maps and points, of any order. -/
def Inv {n : ℕ} (Φ : Prp.{u} n) : Prop := ∀ (M N : Its.{u, u+1}) (i : ItsIso M N) (α : Ordinal.{u}) (p : Fin n → M.X α), Φ M α p ↔ Φ N α (i.e α ∘ p)

/-- **What is defined from the points alone is the same in all systems of iterates, for all measures**: it is a statement about the indices. -/
theorem points_only {n : ℕ} {Φ : Prp.{u} n} (h : Inv Φ) (M : Its.{u, u+1}) {α : Ordinal.{u}} (c : Fin n → Iio α) : Φ (red M) α (fun i => (red M).pt (c i)) ↔ Φ can α c :=
  (h can (red M) (redIso M) α c).symm

/-! ### Formulas in one iterate -/

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- The arguments of a formula: elements of L_δ[V], or points. -/
noncomputable def arg {n k : ℕ} (a : Fin n → Lev V (typeLT A) ⊕ Fin k) (I : Type u) [LinearOrder I] (x : Fin k → I) (i : Fin n) : DIter hE H I :=
  match a i with
  | .inl y => cst hE H I y
  | .inr j => pt hE H (x j)

/-- **Two tuples of points of the same order satisfy the same bounded formulas** with parameters from L_δ[V], also in two different iterates. -/
theorem same_truth {n k : ℕ} (φ : Fm n) (a : Fin n → Lev V (typeLT A) ⊕ Fin k) {I J : Type u} [LinearOrder I] [LinearOrder J] {x : Fin k → I} {y : Fin k → J} (o : ∀ i j, x i < x j ↔ y i < y j) :
    φ.Sat (dS hE H I) (arg hE H a I x) ↔ φ.Sat (dS hE H J) (arg hE H a J y) := by
  let K := Set.range x
  let x' : Fin k → K := fun i => ⟨x i, i, rfl⟩
  have hx : StrictMono (Subtype.val : K → I) := fun _ _ l => l
  let τ : K → J := fun z => y z.2.choose
  have eτ (i : Fin k) : τ (x' i) = y i := by
    have e : x (x' i).2.choose = x i := (x' i).2.choose_spec
    refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)
    · exact ((o _ _).mpr l).ne e.symm
    · exact ((o _ _).mpr l).ne e
  have hτ : StrictMono τ := fun z z' l => (o _ _).mp (by rw [z.2.choose_spec, z'.2.choose_spec]; exact l)
  have h1 : arg hE H a I x = fun i => map hE H hx (arg hE H a K x' i) := funext fun i => by
    unfold arg; cases a i <;> rfl
  have h2 : arg hE H a J y = fun i => map hE H hτ (arg hE H a K x' i) := funext fun i => by
    unfold arg; cases a i with
    | inl y => rfl
    | inr j => exact congrArg (pt hE H) (eτ j).symm
  rw [h1, h2, Ale.map_sat, Ale.map_sat]

/-- The relation on indices given by a bounded formula with parameters, in the iterates that are long enough. -/
def DefRel {n k : ℕ} (φ : Fm n) (a : Fin n → Lev V (typeLT A) ⊕ Fin k) : Rl.{u} k := fun ρ =>
  ∃ (α : Ordinal.{u}) (h : ∀ i, ρ i < α), φ.Sat (dS hE H α.ToType) (arg hE H a α.ToType fun i => ToType.mk ⟨ρ i, h i⟩)

/-- It does not matter which iterate. -/
theorem defRel_iff {n k : ℕ} (φ : Fm n) (a : Fin n → Lev V (typeLT A) ⊕ Fin k) {ρ : Fin k → Ordinal.{u}} {α : Ordinal.{u}} (h : ∀ i, ρ i < α) :
    DefRel hE H φ a ρ ↔ φ.Sat (dS hE H α.ToType) (arg hE H a α.ToType fun i => ToType.mk ⟨ρ i, h i⟩) := by
  refine ⟨fun ⟨β, h', s⟩ => (same_truth hE H φ a fun i j => ?_).mp s, fun s => ⟨α, h, s⟩⟩
  rw [OrderIso.lt_iff_lt, OrderIso.lt_iff_lt]; exact Iff.rfl

/-- **Order alone sees every relation on the points that a bounded formula with parameters from L_δ[V] defines in an iterate.** -/
theorem def_dep {n k : ℕ} (φ : Fm n) (a : Fin n → Lev V (typeLT A) ⊕ Fin k) : Dep (tower.{u} 0) (DefRel hE H φ a) := by
  intro (D : ℕ) c c' hc hc' s hs
  have o (i j : Fin k) : c (s i) < c (s j) ↔ c' (s i) < c' (s j) := by
    have key {c : ℕ → Ordinal.{u}} (h : (tower.{u} 0).Copy D c) : c (s i) < c (s j) ↔ s i < s j := by
      refine ⟨fun l => ?_, fun l => (tower.{u} 0).mono h l (hs j)⟩
      by_contra q
      rcases (not_lt.mp q).eq_or_lt with e | q
      · rw [e] at l; exact lt_irrefl _ l
      · exact lt_asymm l ((tower.{u} 0).mono h q (hs i))
    exact (key hc).trans (key hc').symm
  have bd (c : ℕ → Ordinal.{u}) : ∃ α, ∀ i, c (s i) < α := by
    obtain ⟨B, hB⟩ := (Set.finite_range (c ∘ s)).bddAbove
    exact ⟨Order.succ B, fun i => Order.lt_succ_of_le (hB ⟨i, rfl⟩)⟩
  obtain ⟨α, h⟩ := bd c
  obtain ⟨α', h'⟩ := bd c'
  rw [defRel_iff hE H φ a (ρ := c ∘ s) h, defRel_iff hE H φ a (ρ := c' ∘ s) h']
  refine same_truth hE H φ a fun i j => ?_
  rw [OrderIso.lt_iff_lt, OrderIso.lt_iff_lt]; exact o i j

theorem def_steps {n k : ℕ} (φ : Fm n) (a : Fin n → Lev V (typeLT A) ⊕ Fin k) : Steps (DefRel hE H φ a) := ⟨0, def_dep hE H φ a⟩

end

/-! ### A relation from the maps -/

/-- Some map fixes the points up to κ_x, takes the points between κ_x and κ_y below κ_y, and moves one of them. -/
def Moves (M : Its.{u, w}) {α : Ordinal.{u}} (x y : Iio α) : Prop := ∃ (γ : Ordinal.{u}) (l : α ≤ γ) (σ : Iio α → Iio γ) (h : StrictMono σ),
  (∀ z, z ≤ x → M.map σ h (M.pt z) = M.map (inc l) (inc_strict l) (M.pt z)) ∧ (∀ z, x < z → z < y → M.lt (M.map σ h (M.pt z)) (M.map (inc l) (inc_strict l) (M.pt y))) ∧
  ∃ z, x < z ∧ z < y ∧ M.map σ h (M.pt z) ≠ M.map (inc l) (inc_strict l) (M.pt z)

/-- **This says that y lies at least ω steps above x.** -/
theorem moves_iff (M : Its.{u, w}) {α : Ordinal.{u}} (x y : Iio α) : Moves M x y ↔ (x : Ordinal.{u}) + ω ≤ y := by
  constructor
  · rintro ⟨γ, l, σ, h, h1, h2, z, xz, zy, ne⟩
    by_contra q
    have q := not_le.mp q
    simp only [M.map_pt, M.lt_iff] at h1 h2 ne
    have up (z : Iio α) : (z : Ordinal.{u}) ≤ σ z := by
      obtain ⟨z, hz⟩ := z
      induction z using WellFoundedLT.induction with
      | ind z ih => exact le_of_forall_lt fun w hw => (ih w hw (hw.trans hz)).trans_lt (h (show (⟨w, hw.trans hz⟩ : Iio α) < ⟨z, hz⟩ from hw))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (y : Ordinal.{u}) = z + m := by
      obtain ⟨n, hn, e⟩ := (lt_add_iff omega0_ne_zero).mp q
      obtain ⟨n, rfl⟩ := lt_omega0.mp hn
      have : (y : Ordinal.{u}) - z ≤ n := by
        rw [Ordinal.sub_le]; exact e.trans (add_le_add_left (show (x : Ordinal.{u}) ≤ z from xz.le) _)
      obtain ⟨m, hm⟩ := lt_omega0.mp (this.trans_lt (natCast_lt_omega0 n))
      exact ⟨m, by rw [← hm, Ordinal.add_sub_cancel_of_le (show (z : Ordinal.{u}) ≤ y from zy.le)]⟩
    have key : ∀ (m : ℕ) (z : Iio α), x < z → z < y → (y : Ordinal.{u}) = z + m → (σ z : Ordinal.{u}) ≤ z := by
      intro m
      induction m with
      | zero => intro z _ zy e; rw [Nat.cast_zero, add_zero] at e; exact absurd (show (z : Ordinal.{u}) < y from zy) (e ▸ lt_irrefl _)
      | succ m ih =>
        intro z xz zy e
        have e' : (y : Ordinal.{u}) = Order.succ (z : Ordinal.{u}) + m := by
          rw [e, Order.succ_eq_add_one, add_assoc]; congr 1; push_cast; exact_mod_cast (Nat.add_comm m 1)
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have : (σ z : Ordinal.{u}) < y := h2 z xz zy
          rw [e', Nat.cast_zero, add_zero] at this
          exact Order.lt_succ_iff.mp this
        · have sy : Order.succ (z : Ordinal.{u}) < y := by rw [e']; exact lt_add_of_pos_right _ (by exact_mod_cast hm)
          let z' : Iio α := ⟨Order.succ (z : Ordinal.{u}), sy.trans y.2⟩
          have zz : z < z' := Order.lt_succ (z : Ordinal.{u})
          have := ih z' (xz.trans zz) sy e'
          exact Order.lt_succ_iff.mp (lt_of_lt_of_le (show (σ z : Ordinal.{u}) < σ z' from h zz) this)
    exact ne (congrArg M.pt (Subtype.ext (le_antisymm (key m z xz zy hm) (up z))))
  · intro q
    classical
    have lim {z : Ordinal.{u}} (h : z < x + ω) : Order.succ z < x + ω := (isSuccLimit_add _ isSuccLimit_omega0).succ_lt h
    let σ : Iio α → Iio α := fun z => if h : x < z ∧ (z : Ordinal.{u}) < x + ω then ⟨Order.succ (z : Ordinal.{u}), (lim h.2).trans_le q |>.trans y.2⟩ else z
    have s1 {z : Iio α} (h : x < z ∧ (z : Ordinal.{u}) < x + ω) : (σ z : Ordinal.{u}) = Order.succ (z : Ordinal.{u}) := congrArg Subtype.val (dif_pos h)
    have s2 {z : Iio α} (h : ¬ (x < z ∧ (z : Ordinal.{u}) < x + ω)) : σ z = z := dif_neg h
    have h : StrictMono σ := by
      intro z z' l
      by_cases h : x < z ∧ (z : Ordinal.{u}) < x + ω
      · by_cases h' : x < z' ∧ (z' : Ordinal.{u}) < x + ω
        · exact Subtype.coe_lt_coe.mp (by rw [s1 h, s1 h']; exact Order.succ_lt_succ l)
        · rw [s2 h']
          exact Subtype.coe_lt_coe.mp (by rw [s1 h]; exact (lim h.2).trans_le (not_lt.mp fun k => h' ⟨h.1.trans l, k⟩))
      · rw [s2 h]
        by_cases h' : x < z' ∧ (z' : Ordinal.{u}) < x + ω
        · exact Subtype.coe_lt_coe.mp (by rw [s1 h']; exact (show (z : Ordinal.{u}) < z' from l).trans (Order.lt_succ _))
        · rw [s2 h']; exact l
    have x1 : Order.succ (x : Ordinal.{u}) < x + ω := lim (lt_add_of_pos_right _ omega0_pos)
    refine ⟨α, le_rfl, σ, h, fun z hz => ?_, fun z xz zy => ?_, ⟨Order.succ (x : Ordinal.{u}), x1.trans_le q |>.trans y.2⟩, Order.lt_succ (x : Ordinal.{u}), x1.trans_le q, ?_⟩
    · rw [M.map_pt, M.map_pt, s2 fun k => absurd k.1 (not_lt.mpr hz)]; rfl
    · rw [M.map_pt, M.map_pt, M.lt_iff]
      by_cases k : x < z ∧ (z : Ordinal.{u}) < x + ω
      · exact Subtype.coe_lt_coe.mp (by rw [s1 k]; exact (lim k.2).trans_le q)
      · rw [s2 k]; exact zy
    · rw [M.map_pt, M.map_pt]
      intro e
      have := congrArg Subtype.val (M.pt_inj e)
      rw [s1 ⟨Order.lt_succ (x : Ordinal.{u}), x1⟩] at this
      exact (Order.lt_succ (Order.succ (x : Ordinal.{u}))).ne this.symm

/-- **So it breaks up into sizes of steps.** -/
theorem moves_steps : Steps fun ρ : Fin 2 → Ordinal.{u} => ρ 0 + ω ≤ ρ 1 := by
  refine ⟨3, dep_iff.mpr fun g hg ρ h => ?_⟩
  have l : ω < tow.{u} 3 := tow_mono (show 0 < 3 by omega)
  change g (ρ 0) + ω ≤ g (ρ 1) ↔ _
  conv_lhs => rw [← tower_fix 1 hg ω (tow_mono (show 0 < 1 by omega))]
  rw [← embL_add hg (h 0) l]
  exact ((tower 3).emb_mono (isLowerSet_Iio _) hg).le_iff_le (isPrincipal_add_omega0_opow _ (h 0) l) (h 1)

end LogicUnity.CrossRepo.MainBenchBys

#print axioms LogicUnity.CrossRepo.MainBenchBys.points_only
#print axioms LogicUnity.CrossRepo.MainBenchBys.def_dep
#print axioms LogicUnity.CrossRepo.MainBenchBys.moves_iff
