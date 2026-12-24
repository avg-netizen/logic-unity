import LogicUnity.CrossRepo.RoadWeakBaseOmrRep

/-!
# WEAK BASE: the restriction theorem of the models on ℕ from `closed_parts`, with the finite lists

`closed_parts` gives, for a property Φ of m points, a finite set T of pairs (P, σ), a pattern and m places in it. `ResB`, `ResM` and `RebAt` give a finite list of types. The translation: for each (P, σ) in T take the type of the points at the places σ of a least copy of P, if P has a least copy in some world of the family (`Lst`).
* `least_val`: least copies of one pattern in two worlds have the same ordinals. So each pair gives at most one type (`lst_fin`).
* **`list_core`**: if T has the properties in the conclusion of `closed_parts` for Φ, and Φ is the property of the set Θ of types, then the set `Lst T` is finite, part of Θ, and has the properties of the list in the models, in all worlds of the family at once.
* **`resM_lists`, `rebB_lists`**: for ω·ξ and for ξ ↦ β + ξ, for each set Θ: some Φ and T as in `closed_parts` whose list of types serves for all worlds of the family. For ξ ↦ β + ξ this is one list for all well-orders in which the ordinal β has a name.
* **`resB_nat`, `resM_nat`, `rebB_nat`**: so `ResB` and `ResM` for each m ≠ 0, and `RebB`, hold on ℕ, as consequences of `closed_parts`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Lsn
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Reb LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Omr LogicUnity.CrossRepo.WeakBase.Std Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (rep ClS IsoS CopyE HasType)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Least copies do not depend on the world -/

section
variable {S : Ordinal.{0} → Ordinal.{0}} (hS : StrictMono S) {α β : Ordinal.{0}}

/-- The points of a world, in a larger one. -/
def up (l : α ≤ β) (x : Iio α) : Iio β := ⟨x, lt_of_lt_of_le x.2 l⟩
include hS
theorem copy_up (l : α ≤ β) {P : (rep S).Pat} {c : Fin ((rep S).size P) → Iio α} (h : (rep S).Copy P α c) : (rep S).Copy P β (up l ∘ c) :=
  (MainBenchMrp.rep_recover hS α β (up l)).mpr ⟨MainBenchMrp.scales_incl l, fun _ h => h, fun _ _ h => h, fun _ h => h⟩ P c h

/-- A copy whose points lie in a smaller world is a copy there. -/
theorem copy_down (l : α ≤ β) {P : (rep S).Pat} {d : Fin ((rep S).size P) → Iio β} (h : (rep S).Copy P β d) {c : Fin ((rep S).size P) → Iio α} (e : up l ∘ c = d) : (rep S).Copy P α c := by
  subst e
  have m : StrictMono (up l ∘ c) := (show CopyE S P.1 _ from h).1.1.1.1
  have mc : StrictMono c := fun a b k => m k
  have cl : range c = ∅ ∨ ClS S (range c) := by
    rcases Nat.eq_zero_or_pos P.1.1.1 with n | n
    · haveI : IsEmpty (Fin ((rep S).size P)) := by change IsEmpty (Fin P.1.1.1); rw [n]; infer_instance
      exact .inl (range_eq_empty c)
    · have p : 0 < α := lt_of_le_of_lt zero_le (c ⟨0, n⟩).2
      refine .inr ((MainBenchMrp.clS_up hS l p _).mpr ?_)
      have := MainBenchMrp.copyE_closed hS P.2 n h
      exact (congrArg (ClS S) (range_comp (up l) c)).mp this
  obtain ⟨Q, a, ha, ra⟩ := (MainBenchMrp.rep_closed hS _).mp ⟨finite_range c, cl⟩
  choose s hs using fun k => ra.symm.subset ⟨k, rfl⟩
  obtain rfl : a ∘ s = c := funext hs
  exact ((MainBenchMrp.rep_same hS ha (copy_up hS l ha)) P s).mpr h

/-- **Least copies of one pattern in two worlds have the same ordinals.** -/
theorem least_val {P : (rep S).Pat} {c : Fin ((rep S).size P) → Iio α} {d : Fin ((rep S).size P) → Iio β} (hc : (rep S).LeastCopy P α c) (hd : (rep S).LeastCopy P β d) (k : Fin ((rep S).size P)) : (c k : Ordinal.{0}) = d k := by
  have key {α β : Ordinal.{0}} (l : α ≤ β) {c : Fin ((rep S).size P) → Iio α} {d : Fin ((rep S).size P) → Iio β} (hc : (rep S).LeastCopy P α c) (hd : (rep S).LeastCopy P β d) : (c k : Ordinal.{0}) = d k := by
    have h1 (k) : (d k : Ordinal.{0}) ≤ c k := hd.2 _ (copy_up hS l hc.1) k
    have h2 := hc.2 (fun k => ⟨d k, lt_of_le_of_lt (h1 k) (c k).2⟩) (copy_down hS l hd.1 rfl) k
    exact le_antisymm h2 (h1 k)
  rcases le_total α β with l | l
  exacts [key l hc hd, (key l hd hc).symm]

/-- Points with the same ordinals in two worlds have a common type. -/
theorem same_type {m : ℕ} (hm : 0 < m) {ρ : Fin m → Iio α} {ρ' : Fin m → Iio β} (e : ∀ k, (ρ k : Ordinal.{0}) = ρ' k) :
    ∃ (P : (rep S).Pat) (σ : Fin m → Fin ((rep S).size P)), HasType S P σ α ρ ∧ HasType S P σ β ρ' := by
  have key {α β : Ordinal.{0}} (l : α ≤ β) {ρ : Fin m → Iio α} {ρ' : Fin m → Iio β} (e : ∀ k, (ρ k : Ordinal.{0}) = ρ' k) : ∃ (P : (rep S).Pat) (σ : Fin m → Fin ((rep S).size P)), HasType S P σ α ρ ∧ HasType S P σ β ρ' := by
    obtain ⟨P, σ, h⟩ := MainBenchMrp.exists_type hS ρ
    obtain ⟨x, hx, ex, lx⟩ := h
    refine ⟨P, σ, ⟨x, hx, ex, lx⟩, ?_⟩
    have := MainBenchMrp.hasType_inv hS P hm σ P α β x (up l ∘ x) σ hx (copy_up hS l hx) (ex ▸ ⟨x, hx, ex, lx⟩)
    rwa [show (up l ∘ x) ∘ σ = ρ' from funext fun k => Subtype.ext (by rw [← e k, ex]; rfl)] at this
  rcases le_total α β with l | l
  · exact key l e
  · obtain ⟨P, σ, a, b⟩ := key l fun k => (e k).symm; exact ⟨P, σ, b, a⟩
end

/-! ### The list of types of a finite set of pairs -/

/-- Pairs of a pattern and m places in it. -/
abbrev Prs (S : Ordinal.{0} → Ordinal.{0}) (m : ℕ) := Σ P : (rep S).Pat, Fin m → Fin ((rep S).size P)
/-- The conclusion of `closed_parts` for Φ and T. -/
def Conc (S : Ordinal.{0} → Ordinal.{0}) (m : ℕ) (Φ : ∀ α : Ordinal.{0}, (Fin m → Iio α) → Prop) (T : Set (Prs S m)) : Prop := T.Finite ∧
  (∀ q ∈ T, ∀ (α : Ordinal.{0}) (c : Fin ((rep S).size q.1) → Iio α), (rep S).Copy q.1 α c → Φ α (c ∘ q.2)) ∧
  (∀ (α : Ordinal.{0}) (ρ : Fin m → Iio α), Minimal (Φ α) ρ ↔ ∃ q ∈ T, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ρ = c ∘ q.2) ∧
  ∀ (α : Ordinal.{0}) (ρ : Fin m → Iio α), Φ α ρ → ∃ q ∈ T, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i

section
variable {S : Ordinal.{0} → Ordinal.{0}} (hS : StrictMono S) (W : Sys S) {m : ℕ}
/-- **The types of the pairs in T**: t is the type of the places σ of a least copy of P, in some world, for some (P, σ) in T. -/
def Lst (T : Set (Prs S m)) : Set ℕ := {t | ∃ q ∈ T, ∃ (i : W.I) (s : ℕ) (c : Fin ((rep S).size q.1) → Iio (ω ^ W.κ i)), (rep S).LeastCopy q.1 (ω ^ W.κ i : Ordinal.{0}) c ∧ W.Pn i s (c ∘ q.2) ∧ W.Ty i s t}
include hS

/-- Each pair gives at most one type. -/
theorem lst_fin (hm : 0 < m) {T : Set (Prs S m)} (hT : T.Finite) : (Lst W T).Finite := by
  have : Lst W T = ⋃ q ∈ T, Lst W {q} := by
    ext t; simp only [Lst, mem_iUnion, mem_setOf_eq, mem_singleton_iff, exists_prop, exists_eq_left]
  rw [this]
  refine hT.biUnion fun q _ => Set.Subsingleton.finite ?_
  rintro t ⟨_, rfl, i, s, c, hc, n, h⟩ t' ⟨_, rfl, j, s', c', hc', n', h'⟩
  exact (W.type_core hS hm n n' h h').mpr (same_type hS hm fun k => least_val hS hc hc' _)

/-- **The list of the models from the pairs of `closed_parts`**, in all worlds at once. -/
theorem list_core (hm : 0 < m) (lea : ∀ α : Ordinal.{0}, (rep S).Least α) (ex : ∀ i s, Pts (𝔐 := standard) (W.D i) (W.L i) m s → ∃ t, W.Ty i s t)
    {Φ : ∀ α : Ordinal.{0}, (Fin m → Iio α) → Prop} {T : Set (Prs S m)} (H : Conc S m Φ T) {Θ : Set ℕ}
    (E : ∀ i s ρ, W.Pn i s ρ → (Φ (ω ^ W.κ i) ρ ↔ W.TyIn i Θ s) ∧ (Minimal (Φ (ω ^ W.κ i)) ρ ↔ W.Mi i m Θ s)) :
    (Lst W T).Finite ∧ Lst W T ⊆ Θ ∧ ∀ i, (∀ s, W.Mi i m Θ s ↔ ∃ t ∈ Lst W T, W.Le i m t s) ∧
      ∀ s, Pts (𝔐 := standard) (W.D i) (W.L i) m s → W.TyIn i Θ s → ∃ t ∈ Lst W T, ∃ s', W.Le i m t s' ∧ Abv (𝔐 := standard) (W.L i) m s' s := by
  obtain ⟨fin, sub, mn, bel⟩ := H
  have one {i : W.I} {s t t' : ℕ} (hs : Pts (𝔐 := standard) (W.D i) (W.L i) m s) (h : W.Ty i s t) (h' : W.Ty i s t') : t = t' := by
    obtain ⟨ρ, n⟩ := W.pn_of hs
    exact (W.type_core hS hm n n h h').mpr (same_type hS hm fun _ => rfl)
  have inΘ : Lst W T ⊆ Θ := by
    rintro t ⟨q, hq, i, s, c, hc, n, h⟩
    obtain ⟨t', ht', h'⟩ := (E i s _ n).1.mp (sub q hq _ c hc.1)
    rwa [one n.1 h h']
  -- a minimal list is the least one of its type, and its type is in the list
  have fwd (i : W.I) (s : ℕ) (h : W.Mi i m Θ s) : ∃ t ∈ Lst W T, W.Le i m t s := by
    obtain ⟨ρ, n⟩ := W.pn_of h.1.1
    have M := (E i s ρ n).2.mpr h
    obtain ⟨q, hq, c, hc, rfl⟩ := (mn _ ρ).mp M
    obtain ⟨t, ht⟩ := ex i s n.1
    refine ⟨t, ⟨q, hq, i, s, c, hc, n, ht⟩, ?_⟩
    obtain ⟨P, σ, hP, -⟩ := (W.type_core hS hm n n ht ht).mp rfl
    refine (W.lea_core hS hm (lea _) n ht (ex i) hP).mpr ?_
    obtain ⟨x, hx, e, lx⟩ := id hP
    obtain ⟨d, hd⟩ := lea _ P ⟨x, hx⟩
    refine ⟨d, hd, ?_⟩
    obtain ⟨s', n'⟩ := W.pn_ex (i := i) (d ∘ σ)
    obtain ⟨t', ht'⟩ := ex i s' n'.1
    have hd' : HasType S P σ _ (d ∘ σ) := MainBenchMrp.hasType_inv hS P hm σ P _ _ x d σ hx hd.1 (e ▸ hP)
    obtain rfl := (W.type_core hS hm n n' ht ht').mpr ⟨P, σ, hP, hd'⟩
    have le : d ∘ σ ≤ c ∘ q.2 := by rw [e]; exact fun a => hd.2 x hx (σ a)
    exact le_antisymm (M.2 ((E i s' _ n').1.mpr ⟨t, inΘ ⟨q, hq, i, s, c, hc, n, ht⟩, ht'⟩) le) le
  refine ⟨lst_fin hS W hm fin, inΘ, fun i => ⟨fun s => ⟨fwd i s, ?_⟩, fun s hs h => ?_⟩⟩
  · rintro ⟨t, ⟨q, hq, j, s0, c, hc, n0, h0⟩, hL⟩
    obtain ⟨ρ, n⟩ := W.pn_of hL.1.1
    -- the least lists of the type t in the two worlds have the same ordinals
    obtain ⟨P, σ, hP0, hP⟩ := (W.type_core hS hm n0 n h0 hL.1.2).mp rfl
    obtain ⟨d, hd, rfl⟩ := (W.lea_core hS hm (lea _) n hL.1.2 (ex i) hP).mp hL
    have M0 : Minimal (Φ (ω ^ W.κ j)) (c ∘ q.2) := (mn _ _).mpr ⟨q, hq, c, hc, rfl⟩
    obtain ⟨t', h', hL0⟩ := fwd j s0 ((E j s0 _ n0).2.mp M0)
    obtain rfl := one n0.1 h0 hL0.1.2
    obtain ⟨d0, hd0, e0⟩ := (W.lea_core hS hm (lea _) n0 h0 (ex j) hP0).mp hL0
    have v (k : Fin m) : ((d ∘ σ) k : Ordinal.{0}) = (c ∘ q.2) k := by rw [e0]; exact least_val hS hd hd0 _
    refine (E i s _ n).2.mp ⟨(E i s _ n).1.mpr ⟨t, inΘ ⟨q, hq, j, s0, c, hc, n0, h0⟩, hL.1.2⟩, fun ρ' h' le => ?_⟩
    -- a smaller list with the property lies in the other world, too
    have lt (k : Fin m) : (ρ' k : Ordinal.{0}) < ω ^ W.κ j := lt_of_le_of_lt (le k) (by have := (c (q.2 k)).2; rw [v k]; exact this)
    let ρ1 : Fin m → Iio (ω ^ W.κ j) := fun k => ⟨ρ' k, lt k⟩
    obtain ⟨u, nu⟩ := W.pn_ex (i := i) ρ'; obtain ⟨u1, nu1⟩ := W.pn_ex (i := j) ρ1
    obtain ⟨tu, htu, ku⟩ := (E i u _ nu).1.mp h'
    obtain ⟨tu1, ku1⟩ := ex j u1 nu1.1
    obtain rfl := (W.type_core hS hm nu nu1 ku ku1).mpr (same_type hS hm fun _ => rfl)
    have := M0.2 ((E j u1 _ nu1).1.mpr ⟨tu, htu, ku1⟩) fun k => show (ρ' k : Ordinal.{0}) ≤ (c ∘ q.2) k by rw [← v k]; exact le k
    intro k; change ((d ∘ σ) k : Ordinal.{0}) ≤ ρ' k; rw [v k]; exact this k
  · obtain ⟨ρ, n⟩ := W.pn_of hs
    obtain ⟨q, hq, c, hc, le⟩ := bel _ ρ ((E i s ρ n).1.mpr h)
    obtain ⟨s', n'⟩ := W.pn_ex (i := i) (c ∘ q.2)
    obtain ⟨t, ht, hL⟩ := fwd i s' ((E i s' _ n').2.mp ((mn _ _).mpr ⟨q, hq, c, hc, rfl⟩))
    exact ⟨t, ht, s', hL, (W.abv_iff n' n).mpr le⟩
end

/-- A finite set of numbers is the set of entries of a list of the model ℕ. -/
theorem fin_code {A : Set ℕ} (hA : A.Finite) : ∃ T : ℕ, (∀ a < ln T, en T a ∈ A) ∧ ∀ t ∈ A, ∃ a < ln T, en T a = t := by
  let l := hA.toFinset.toList
  have ml {t : ℕ} : t ∈ l ↔ t ∈ A := by simp [l]
  let P (k z : standard.N) : Prop := ∀ hk : (show ℕ from k) < l.length, z = l[(show ℕ from k)]
  obtain ⟨T, -, t2, t3⟩ := exists_seq (𝔐 := standard) (R := P) ((Fn0.memF (𝔐 := standard) (X := relSet P) (Set.mem_univ _) (.pair (.var 0) (.var 1))).of_iff fun v => mem_relSet.symm) l.length
    fun k hk => ⟨l[(show ℕ from k)], fun _ => rfl⟩
  have t2 : ln T = l.length := t2
  have at' (a : ℕ) (ha : a < l.length) : en T a = l[a] := t3 a ha ha
  refine ⟨T, fun a ha => ?_, fun t ht => ?_⟩
  · have ha := t2 ▸ ha; rw [at' a ha]; exact ml.mp (List.getElem_mem _)
  · obtain ⟨a, ha, e⟩ := List.getElem_of_mem (ml.mpr ht); exact ⟨a, t2 ▸ ha, (at' a ha).trans e⟩

/-! ### The two maps -/

/-- **ω·ξ: `closed_parts` gives the lists of `ResM`**, one list for all worlds. -/
theorem resM_lists {m : ℕ} (hm : 0 < m) (Θ : Set ℕ) : ∃ (Φ : ∀ α : Ordinal.{0}, (Fin m → Iio α) → Prop) (T : Set (Prs (fun x => ω * x) m)), Sys.InvS (fun x => ω * x) m Φ ∧ Conc (fun x => ω * x) m Φ T ∧
    (Lst sysM T).Finite ∧ Lst sysM T ⊆ Θ ∧ ∀ D L φ κ, Lin (𝔐 := standard) D L → Rk D L φ κ → (∀ s, MinPM (𝔐 := standard) D L m Θ s ↔ ∃ t ∈ Lst sysM T, LeaM (𝔐 := standard) D L m t s) ∧
      ∀ s, Pts (𝔐 := standard) (FD D) (FL L) m s → TypInM (𝔐 := standard) D L Θ s → ∃ t ∈ Lst sysM T, ∃ s', LeaM (𝔐 := standard) D L m t s' ∧ Abv (𝔐 := standard) (FL L) m s' s := by
  have ex (i : sysM.I) (s : ℕ) (hs : Pts (𝔐 := standard) (sysM.D i) (sysM.L i) m s) := typM_ex (𝔐 := standard) i.2.1 hs
  obtain ⟨Φ, inv, E⟩ := (sysM.parts_core mul_strict hm ex).2 Θ
  obtain ⟨T, hT⟩ := MainBenchMrp.closed_parts (.inr rfl) hm Φ inv
  obtain ⟨a, b, c⟩ := list_core mul_strict sysM hm (MainBenchMrp.Shift.least (.inr rfl)) ex hT E
  exact ⟨Φ, T, inv, hT, a, b, fun D L φ κ l R => c ⟨((D, L), (φ, κ)), l, R⟩⟩

/-- **ξ ↦ β + ξ: `closed_parts` gives the lists of `RebAt`**, one list for all well-orders in which the ordinal β has a name. -/
theorem rebB_lists (β : Ordinal.{0}) {m : ℕ} (hm : 0 < m) (Θ : Set ℕ) : ∃ (Φ : ∀ α : Ordinal.{0}, (Fin m → Iio α) → Prop) (T : Set (Prs (fun x => β + x) m)), Sys.InvS (fun x => β + x) m Φ ∧ Conc (fun x => β + x) m Φ T ∧
    (Lst (sysB β) T).Finite ∧ Lst (sysB β) T ⊆ Θ ∧ ∀ D L φ κ B, Lin (𝔐 := standard) D L → Rk D L φ κ → B ∈ Pw (𝔐 := standard) D L → ev φ B = β →
      (∀ s, MinB (𝔐 := standard) D L B m Θ s ↔ ∃ t ∈ Lst (sysB β) T, LeaT (𝔐 := standard) D L B m t s) ∧
      ∀ s, Pts (𝔐 := standard) D L m s → TypInB (𝔐 := standard) D L B Θ s → ∃ t ∈ Lst (sysB β) T, ∃ s', LeaT (𝔐 := standard) D L B m t s' ∧ Abv (𝔐 := standard) L m s' s := by
  have ex (i : (sysB β).I) (s : ℕ) (hs : Pts (𝔐 := standard) ((sysB β).D i) ((sysB β).L i) m s) := typB_ex (𝔐 := standard) i.2.1 i.2.2.2.1 hs
  obtain ⟨Φ, inv, E⟩ := ((sysB β).parts_core (add_strict β) hm ex).2 Θ
  obtain ⟨T, hT⟩ := MainBenchMrp.closed_parts (.inl ⟨β, rfl⟩) hm Φ inv
  obtain ⟨a, b, c⟩ := list_core (add_strict β) (sysB β) hm (MainBenchMrp.Shift.least (.inl ⟨β, rfl⟩)) ex hT E
  exact ⟨Φ, T, inv, hT, a, b, fun D L φ κ B l R hB e => c ⟨((D, L), ((φ, κ), B)), l, R, hB, e⟩⟩

/-- **`ResM` on ℕ, from `closed_parts`**, for each number m ≠ 0 of points. -/
theorem resM_nat {m : ℕ} (hm : 0 < m) : ResM standard m := by
  intro Θ _
  obtain ⟨-, T, -, -, fin, sub, H⟩ := resM_lists hm Θ
  obtain ⟨C, c1, c2⟩ := fin_code fin
  refine ⟨C, fun a ha => sub (c1 a ha), fun D L w => ?_⟩
  obtain ⟨φ, κ, R⟩ := rk_ex w
  obtain ⟨h1, h2⟩ := H D L φ κ w.toLin R
  refine ⟨fun s => (h1 s).trans ⟨fun ⟨t, ht, h⟩ => ?_, fun ⟨a, ha, h⟩ => ⟨_, c1 a ha, h⟩⟩, fun s hs h => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := c2 t ht; exact ⟨a, ha, h⟩
  · obtain ⟨t, ht, h⟩ := h2 s hs h; obtain ⟨a, ha, rfl⟩ := c2 t ht; exact ⟨a, ha, h⟩

/-- For ξ ↦ β + ξ, m ≠ 0: one list for all well-orders in which β has a name. -/
theorem rebB_one (β : Ordinal.{0}) {m : ℕ} (hm : 0 < m) (Θ : Set ℕ) : ∃ C : ℕ, (∀ a < ln C, en C a ∈ Θ) ∧ ∀ D L φ κ B, Lin (𝔐 := standard) D L → Rk D L φ κ → B ∈ Pw (𝔐 := standard) D L → ev φ B = β →
    (∀ s, MinB (𝔐 := standard) D L B m Θ s ↔ ∃ a < ln C, LeaT (𝔐 := standard) D L B m (en C a) s) ∧
    ∀ s, Pts (𝔐 := standard) D L m s → TypInB (𝔐 := standard) D L B Θ s → ∃ a < ln C, ∃ s', LeaT (𝔐 := standard) D L B m (en C a) s' ∧ Abv (𝔐 := standard) L m s' s := by
  obtain ⟨-, T, -, -, fin, sub, H⟩ := rebB_lists β hm Θ
  obtain ⟨C, c1, c2⟩ := fin_code fin
  refine ⟨C, fun a ha => sub (c1 a ha), fun D L φ κ B l R hB e => ?_⟩
  obtain ⟨h1, h2⟩ := H D L φ κ B l R hB e
  refine ⟨fun s => (h1 s).trans ⟨fun ⟨t, ht, h⟩ => ?_, fun ⟨a, ha, h⟩ => ⟨_, c1 a ha, h⟩⟩, fun s hs h => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := c2 t ht; exact ⟨a, ha, h⟩
  · obtain ⟨t, ht, h⟩ := h2 s hs h; obtain ⟨a, ha, rfl⟩ := c2 t ht; exact ⟨a, ha, h⟩

/-- **`ResB` on ℕ, from `closed_parts`**, for each m ≠ 0: the case β = 0. -/
theorem resB_nat {m : ℕ} (hm : 0 < m) : ResB standard m := by
  intro Θ _
  obtain ⟨C, c1, H⟩ := rebB_one 0 hm Θ
  refine ⟨C, c1, fun D L w => ?_⟩
  obtain ⟨φ, κ, R⟩ := rk_ex w
  exact H D L φ κ 0 w.toLin R pw_nil (ev_zero w.toLin R (show len (𝔐 := standard) 0 = 0 from len_zero))

/-- For no points: the empty list is the only one. -/
theorem rebAt_zero {D L : Set ℕ} {B : ℕ} : RebAt (𝔐 := standard) D L B 0 := by
  intro Θ _
  have one {s s' : ℕ} (h : Pts (𝔐 := standard) D L 0 s) (h' : Pts (𝔐 := standard) D L 0 s') : s = s' :=
    seq_ext (𝔐 := standard) h.1 h'.1 (h.2.1.trans h'.2.1.symm) fun k hk => absurd (h.2.1 ▸ hk : k < (0 : standard.N)) (Nat.not_lt_zero k)
  have ab (s s' : ℕ) : Abv (𝔐 := standard) L 0 s s' := fun k hk => absurd hk (Nat.not_lt_zero k)
  by_cases h : ∃ s t, Pts (𝔐 := standard) D L 0 s ∧ TypB (𝔐 := standard) D L B s t ∧ t ∈ Θ
  · obtain ⟨s, t, hs, ht, tΘ⟩ := h
    obtain ⟨C, c1, c2⟩ := fin_code (finite_singleton t)
    have L0 {s' : ℕ} (hs' : Pts (𝔐 := standard) D L 0 s') : LeaT (𝔐 := standard) D L B 0 t s' := by obtain rfl := one hs hs'; exact ⟨⟨hs, ht⟩, fun _ _ _ => ab _ _⟩
    refine ⟨C, fun a ha => by rw [show ent (𝔐 := standard) C a = t from c1 a ha]; exact tΘ, fun s' => ⟨fun h' => ?_, fun ⟨a, ha, h'⟩ => ?_⟩, fun s' hs' _ => ?_⟩
    · obtain ⟨a, ha, e⟩ := c2 t rfl; exact ⟨a, ha, by rw [show ent (𝔐 := standard) C a = t from e]; exact L0 h'.1.1⟩
    · obtain rfl := one hs h'.1.1; exact ⟨⟨hs, t, tΘ, ht⟩, fun u hu _ _ => one hu hs⟩
    · obtain ⟨a, ha, e⟩ := c2 t rfl; exact ⟨a, ha, s', by rw [show ent (𝔐 := standard) C a = t from e]; exact L0 hs', ab _ _⟩
  · obtain ⟨C, c1, -⟩ := fin_code finite_empty
    refine ⟨C, fun a ha => absurd (c1 a ha) (notMem_empty _), fun s' => ⟨fun ⟨⟨h1, t, h2, h3⟩, _⟩ => absurd ⟨s', t, h1, h3, h2⟩ h, fun ⟨a, ha, _⟩ => absurd (c1 a ha) (notMem_empty _)⟩, fun s' h1 ⟨t, h2, h3⟩ => absurd ⟨s', t, h1, h3, h2⟩ h⟩

/-- **`RebB` on ℕ, from `closed_parts`.** -/
theorem rebB_nat : RebB standard := by
  intro D L w B hB (m : ℕ)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact rebAt_zero
  · intro Θ _
    obtain ⟨φ, κ, R⟩ := rk_ex w
    obtain ⟨C, c1, H⟩ := rebB_one (ev φ B) hm Θ
    exact ⟨C, c1, H D L φ κ B w.toLin R hB rfl⟩

end LogicUnity.CrossRepo.WeakBase.Lsn
