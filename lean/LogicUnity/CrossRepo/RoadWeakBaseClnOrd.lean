import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosSub

/-!
# The level of closed sets: one finite list of types for every property given by types

Worlds: the iterates of (order, addition) on a regular uncountable θ along a well-order. A type for m points is a pattern of closed sets with m places in it (`Ty m`); `HasTy q x`: x has the type q, that is x stands at these places of a copy of the pattern whose range is the least closed set with the points of x.

* `hasTy_ex`, `hasTy_uniq`: every tuple has exactly one type. `hasTy_at`: the points at the same places of any copy, in any world, have the same type. `hasTy_shf`: the shifts keep and reflect the types.
* `leaTy_iff`: the least tuple of an occurring type is this part of the least copy.
* `Srv I Θ T`: the list T serves for Θ along I. `srv_all`: a list that serves along ω serves along every well-order.
* **`clos_list`**: for every m and every set Θ of types there is one finite set T ⊆ Θ such that in all worlds the minimal tuples with a type in Θ are exactly the least tuples of the types in T, and one of them lies below each tuple with a type in Θ.
* **`clos_parts`**: the same with the least copies of the patterns. **`closed_parts`**: the same for a property that depends only on the pattern of a closed set around the points and their places in it, word for word the theorem `MainBenchMrp.closed_parts` for ω·ξ and β + ξ. `inTy_inv`: these properties are the sets of types.
* `shifts_no`: it is not enough that the shifts keep and reflect the property; the property has to be given by types.
-/

namespace LogicUnity.CrossRepo.MainBench.Cln
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- **The types of m points**: a pattern of closed sets, and m places in it. -/
abbrev Ty (m : ℕ) : Type := Σ D : KPat true, Fin m → Fin D.1.1

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J] {m : ℕ}

/-- **x has the type q**: x stands at the places of q in a copy of its pattern, and the copy is the least closed set with the points of x. -/
def HasTy (q : Ty m) (x : Fin m → (plus r h).Iter I) : Prop := ∃ y : Fin q.1.1.1 → (plus r h).Iter I, CopY r h q.1.1 y ∧ x = y ∘ q.2 ∧ ∀ S, Cl r h S → range x ⊆ S → range y ⊆ S
/-- x is the least tuple of the type q, place by place. -/
def LeaTy (q : Ty m) (x : Fin m → (plus r h).Iter I) : Prop := HasTy r h q x ∧ ∀ x', HasTy r h q x' → x ≤ x'
/-- x has a type in Θ. -/
def InTy (Θ : Set (Ty m)) (x : Fin m → (plus r h).Iter I) : Prop := ∃ q ∈ Θ, HasTy r h q x

variable [WellFoundedLT I] [WellFoundedLT J]

/-- **Every tuple has a type.** -/
theorem hasTy_ex (x : Fin m → (plus r h).Iter I) : ∃ q : Ty m, HasTy r h q x := by
  obtain ⟨n, y, s, hy, C, e, l⟩ := in_hull r h x
  exact ⟨⟨⟨typ r h y, cp_typ r h hy (cl_cls r h true C)⟩, s⟩, y, typ_copy r h y, e, l⟩

/-- **The type is unique.** -/
theorem hasTy_uniq {q q' : Ty m} {x : Fin m → (plus r h).Iter I} (H : HasTy r h q x) (H' : HasTy r h q' x) : q = q' := by
  obtain ⟨⟨D, P⟩, s⟩ := q; obtain ⟨⟨D', P'⟩, s'⟩ := q'
  obtain ⟨y, hy, e, l⟩ := H; obtain ⟨y', hy', e', l'⟩ := H'
  obtain ⟨-, m1, c1⟩ := cp_of_copy r h P hy
  obtain ⟨-, m2, c2⟩ := cp_of_copy r h P' hy'
  have rg : range y = range y' := Subset.antisymm (l _ (c2.1 rfl) (by rw [e']; exact range_comp_subset_range _ _)) (l' _ (c1.1 rfl) (by rw [e]; exact range_comp_subset_range _ _))
  obtain rfl : D = D' := (typ_unique r h (finite_range y) c1).unique ⟨P, y, hy, rfl⟩ ⟨P', y', hy', rg.symm⟩
  obtain rfl : y = y' := (StrictMono.range_inj m1 m2).mp rg
  obtain rfl : s = s' := funext fun a => m1.injective (congrFun (e.symm.trans e') a)
  rfl

/-- **The points at the same places of any copy have the same type.** -/
theorem hasTy_at {q : Ty m} {x : Fin m → (plus r h).Iter I} (H : HasTy r h q x) {z : Fin q.1.1.1 → (plus r' h').Iter J} (hz : CopY r' h' q.1.1 z) : HasTy r' h' q (z ∘ q.2) := by
  obtain ⟨⟨D, P⟩, s⟩ := q
  obtain ⟨y, hy, e, l⟩ := H
  obtain ⟨-, m1, -⟩ := cp_of_copy r h P hy
  obtain ⟨-, m2, c2⟩ := cp_of_copy r' h' P hz
  refine ⟨z, hz, rfl, fun S C sub => ?_⟩
  change range (z ∘ s) ⊆ S at sub
  -- the part of the copy in S is closed
  have C' : Cl r' h' (S ∩ range z) := by
    have a := (cl_iff r' h' S).mp C; have b := (cl_iff r' h' _).mp (c2.1 rfl)
    exact (cl_iff r' h' _).mpr ⟨⟨a.1, b.1⟩, ⟨a.2.1, b.2.1⟩, fun L n k K hK => ⟨a.2.2 L n k.1 K hK, b.2.2 L n k.2 K hK⟩⟩
  obtain ⟨n, d, md, rd⟩ := exists_list r' h' (S ∩ range z) ((finite_range z).inter_of_right S)
  choose t ht using fun a => (rd.subset ⟨a, rfl⟩ : d a ∈ S ∩ range z).2
  obtain rfl : z ∘ t = d := funext ht
  have fc (c : Cd) (hc : In n c) : yh r' h' (z ∘ t) c hc ↔ yh r h (y ∘ t) c hc :=
    (yh_comp r' h' z t c hc).trans ((copy_same r h r' h' P.1 hy hz _ _).symm.trans (yh_comp r h y t c hc).symm)
  have Q : CP true (typ r h (y ∘ t)) := typ_eq r' h' r h fc ▸ cp_typ r' h' md (rd.symm ▸ cl_cls r' h' true C')
  obtain ⟨-, -, c3⟩ := cp_of_copy r h Q (typ_copy r h (y ∘ t))
  have all := l (range (y ∘ t)) (c3.1 rfl) (by
    rw [e]; rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := rd.symm.subset ⟨sub ⟨a, rfl⟩, s a, rfl⟩
    exact ⟨b, congrArg y (m2.injective hb)⟩)
  rintro _ ⟨i, rfl⟩
  obtain ⟨b, hb⟩ := all ⟨i, rfl⟩
  exact m1.injective hb ▸ (rd.subset ⟨b, rfl⟩).1

/-- **The shifts keep and reflect the types.** -/
theorem hasTy_shf {σ : I → J} (hσ : StrictMono σ) {q : Ty m} {x : Fin m → (plus r h).Iter I} : HasTy r' h' q (shf r h r' h' σ ∘ x) ↔ HasTy r h q x := by
  have go {q : Ty m} (H : HasTy r h q x) : HasTy r' h' q (shf r h r' h' σ ∘ x) := by
    obtain ⟨y, hy, e, -⟩ := id H
    have := hasTy_at r h r' h' H ((shf_copy r h r' h' hσ _ y).mpr hy)
    rwa [Function.comp_assoc, ← e] at this
  refine ⟨fun H => ?_, go⟩
  obtain ⟨q', H'⟩ := hasTy_ex r h x
  exact hasTy_uniq r' h' H (go H') ▸ H'

theorem inTy_shf {σ : I → J} (hσ : StrictMono σ) {Θ : Set (Ty m)} {x : Fin m → (plus r h).Iter I} : InTy r' h' Θ (shf r h r' h' σ ∘ x) ↔ InTy r h Θ x :=
  exists_congr fun _ => and_congr_right fun _ => hasTy_shf r h r' h' hσ

/-- **An occurring type has a least tuple: the part of the least copy.** -/
theorem leaTy_ex {q : Ty m} {x : Fin m → (plus r h).Iter I} (H : HasTy r h q x) :
    ∃ c : Fin q.1.1.1 → (plus r h).Iter I, (CopY r h q.1.1 c ∧ ∀ d : Fin q.1.1.1 → (plus r h).Iter I, CopY r h q.1.1 d → c ≤ d) ∧ LeaTy r h q (c ∘ q.2) := by
  obtain ⟨y, hy, -, -⟩ := id H
  obtain ⟨c, hc, l⟩ := least_cp r h q.1.2 hy
  refine ⟨c, ⟨hc, l⟩, hasTy_at (J := I) r h r h H hc, ?_⟩
  rintro _ ⟨z, hz, rfl, -⟩
  exact fun a => l z hz (q.2 a)

theorem LeaTy.uniq {q : Ty m} {x x' : Fin m → (plus r h).Iter I} (H : LeaTy r h q x) (H' : LeaTy r h q x') : x = x' := le_antisymm (H.2 _ H'.1) (H'.2 _ H.1)

/-- A minimal tuple of the property is the least tuple of its type. -/
theorem lea_of_min {Θ : Set (Ty m)} {q : Ty m} (hq : q ∈ Θ) {x : Fin m → (plus r h).Iter I} (M : Minimal (InTy r h Θ) x) (H : HasTy r h q x) : LeaTy r h q x := by
  obtain ⟨c, -, L⟩ := leaTy_ex r h H
  exact le_antisymm (L.2 x H) (M.2 ⟨q, hq, L.1⟩ (L.2 x H)) ▸ L

/-- Along an infinite well-order: below each tuple of a type there is the image of a tuple along ω of this type. -/
theorem hasTy_low [Infinite J] {en : ℕ → J} (hen : First en) {q : Ty m} {y : Fin m → (plus r' h').Iter J} (H : HasTy r' h' q y) :
    ∃ x : Fin m → (plus r h).Iter ℕ, HasTy r h q x ∧ shf r h r' h' en ∘ x ≤ y := by
  obtain ⟨Y, hY, rfl, -⟩ := id H
  obtain ⟨X, e, l⟩ := low_inf r h r' h' hen Y
  exact ⟨X ∘ q.2, hasTy_at r' h' r h H fun f hf hc => (e _ hc).trans (hY f hf hc), fun a => l (q.2 a)⟩

/-! ### The list -/

/-- The types of the minimal tuples along ω. -/
def Lis (Θ : Set (Ty m)) : Set (Ty m) := {q | q ∈ Θ ∧ ∃ μ : Fin m → (plus r h).Iter ℕ, Minimal (InTy r h Θ) μ ∧ HasTy r h q μ}

theorem lis_fin (Θ : Set (Ty m)) : (Lis r h Θ).Finite := by
  have := iter_wf r h ℕ
  have fA : {μ : Fin m → (plus r h).Iter ℕ | Minimal (InTy r h Θ) μ}.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _)
  refine (fA.biUnion (t := fun μ => {q | HasTy r h q μ}) fun μ _ => Set.Subsingleton.finite fun q H q' H' => hasTy_uniq r h H H').subset ?_
  rintro q ⟨-, μ, M, H⟩
  exact mem_biUnion (show μ ∈ {μ | Minimal (InTy r h Θ) μ} from M) H

/-- **The list of ω serves for every well-order.** -/
theorem lis_min (Θ : Set (Ty m)) (x : Fin m → (plus r' h').Iter J) : Minimal (InTy r' h' Θ) x ↔ ∃ q ∈ Lis r h Θ, LeaTy r' h' q x := by
  rcases finite_or_infinite J with fi | inf
  · obtain ⟨k, σ, hσ, hk⟩ := exists_begin J
    have back {z : Fin m → (plus r h).Iter ℕ} {x : Fin m → (plus r' h').Iter J} (l : z ≤ shf r' h' r h σ ∘ x) : ∃ z', shf r' h' r h σ ∘ z' = z :=
      (shf_ranges r h r' h' hσ hk z).mp fun a => (l a).trans_lt ((shf_ranges r h r' h' hσ hk _).mpr ⟨x, rfl⟩ a)
    constructor
    · intro M
      obtain ⟨q, hq, H⟩ := id M.1
      refine ⟨q, ⟨hq, _, ⟨(inTy_shf r' h' r h hσ).mpr M.1, fun z hz l => ?_⟩, (hasTy_shf r' h' r h hσ).mpr H⟩, lea_of_min r' h' hq M H⟩
      obtain ⟨z, rfl⟩ := back l
      exact (shf_le r' h' r h hσ).mpr (M.2 ((inTy_shf r' h' r h hσ).mp hz) ((shf_le r' h' r h hσ).mp l))
    · rintro ⟨q, ⟨hq, μ, M, H⟩, L⟩
      have l := (lea_of_min r h hq M H).2 _ ((hasTy_shf r' h' r h hσ).mpr L.1)
      obtain ⟨μ, rfl⟩ := back l
      obtain rfl : x = μ := le_antisymm (L.2 _ ((hasTy_shf r' h' r h hσ).mp H)) ((shf_le r' h' r h hσ).mp l)
      exact ⟨(inTy_shf r' h' r h hσ).mp M.1, fun z hz l => (shf_le r' h' r h hσ).mp (M.2 ((inTy_shf r' h' r h hσ).mpr hz) ((shf_le r' h' r h hσ).mpr l))⟩
  · obtain ⟨en, hen⟩ := exists_first (J := J)
    have es := First.strict hen
    constructor
    · intro M
      obtain ⟨q, hq, H⟩ := id M.1
      have L := lea_of_min r' h' hq M H
      obtain ⟨x0, H0, l⟩ := hasTy_low r h r' h' hen H
      obtain rfl : x = shf r h r' h' en ∘ x0 := le_antisymm (L.2 _ ((hasTy_shf r h r' h' es).mpr H0)) l
      exact ⟨q, ⟨hq, x0, ⟨⟨q, hq, H0⟩, fun z hz l => (shf_le r h r' h' es).mp (M.2 ((inTy_shf r h r' h' es).mpr hz) ((shf_le r h r' h' es).mpr l))⟩, H0⟩, L⟩
    · rintro ⟨q, ⟨hq, μ, M, H⟩, L⟩
      obtain ⟨x0, H0, l⟩ := hasTy_low r h r' h' hen L.1
      obtain rfl : x = shf r h r' h' en ∘ μ := le_antisymm (L.2 _ ((hasTy_shf r h r' h' es).mpr H)) (((shf_le r h r' h' es).mpr ((lea_of_min r h hq M H).2 _ H0)).trans l)
      refine ⟨⟨q, hq, L.1⟩, ?_⟩
      rintro z ⟨q', hq', Hz⟩ lz
      obtain ⟨z0, K, l0⟩ := hasTy_low r h r' h' hen Hz
      exact ((shf_le r h r' h' es).mpr (M.2 ⟨q', hq', K⟩ ((shf_le r h r' h' es).mp (l0.trans lz)))).trans l0

/-- Below each tuple with the property there is a minimal one. -/
theorem min_ex {Θ : Set (Ty m)} {x : Fin m → (plus r h).Iter I} (H : InTy r h Θ x) : ∃ μ ≤ x, Minimal (InTy r h Θ) μ :=
  have := iter_wf r h I
  exists_minimal_le_of_wellFoundedLT (InTy r h Θ) x H

/-- **The list T serves for Θ along I**: the minimal tuples with a type in Θ are the least tuples of the types in T, and one of them lies below each tuple with a type in Θ. -/
def Srv (I : Type v) [LinearOrder I] (Θ T : Set (Ty m)) : Prop := (∀ x : Fin m → (plus r h).Iter I, Minimal (InTy r h Θ) x ↔ ∃ q ∈ T, LeaTy r h q x) ∧
  ∀ x : Fin m → (plus r h).Iter I, InTy r h Θ x → ∃ q ∈ T, ∃ x', LeaTy r h q x' ∧ x' ≤ x

/-- The first half gives the second one. -/
theorem srv_of {Θ T : Set (Ty m)} (H : ∀ x : Fin m → (plus r h).Iter I, Minimal (InTy r h Θ) x ↔ ∃ q ∈ T, LeaTy r h q x) : Srv r h I Θ T := by
  refine ⟨H, fun x hx => ?_⟩
  obtain ⟨μ, l, M⟩ := min_ex r h hx
  obtain ⟨q, hq, L⟩ := (H μ).mp M
  exact ⟨q, hq, μ, L, l⟩

/-- **A list that serves along ω serves along every well-order.** -/
theorem srv_all {Θ T : Set (Ty m)} (H : Srv r h ℕ Θ T) : Srv r' h' J Θ T := by
  refine srv_of r' h' fun x => (lis_min r h r' h' Θ x).trans ⟨?_, ?_⟩
  · rintro ⟨q, ⟨-, μ, M, K⟩, L⟩
    obtain ⟨q', hq', L'⟩ := (H.1 μ).mp M
    exact ⟨q, hasTy_uniq r h L'.1 K ▸ hq', L⟩
  · rintro ⟨q, hq, L⟩
    obtain ⟨y, hy, -, -⟩ := id L.1
    obtain ⟨z, e⟩ := to_omega r h r' h' y
    obtain ⟨c, -, L'⟩ := leaTy_ex r h (hasTy_at r' h' r h L.1 (z := z) fun f hf hc => (e _ hc).trans (hy f hf hc))
    have M := (H.1 _).mpr ⟨q, hq, L'⟩
    obtain ⟨q', hq', K⟩ := id M.1
    exact ⟨q, ⟨hasTy_uniq r h K L'.1 ▸ hq', _, M, L'.1⟩, L⟩
end

/-! ### The theorem -/

/-- **One finite list of types for all worlds.** For every m and every set Θ of types there is a finite T ⊆ Θ such that in every world the minimal m-tuples with a type in Θ are exactly the least tuples of the types in T, and below each m-tuple with a type in Θ there is one of these. -/
theorem clos_list {m : ℕ} (Θ : Set (Ty m)) : ∃ T : Set (Ty m), T.Finite ∧ T ⊆ Θ ∧ ∀ w : Iterate.{u, v}, Srv w.reg w.unc w.I Θ T := by
  have r0 : (Order.succ ℵ₀ : Cardinal.{u}).IsRegular := isRegular_succ le_rfl
  have h0 : ℵ₀ < (Order.succ ℵ₀ : Cardinal.{u}) := Order.lt_succ _
  refine ⟨Lis r0 h0 Θ, lis_fin r0 h0 Θ, fun q hq => hq.1, fun w => srv_of w.reg w.unc (lis_min r0 h0 w.reg w.unc Θ)⟩

/-- **The same with the least copies of the patterns**: the parts of all copies of the patterns in the list have the property, the minimal tuples with the property are exactly these parts of the least copies, and one of them lies below each tuple with the property. -/
theorem clos_parts {m : ℕ} (Θ : Set (Ty m)) : ∃ T : Set (Ty m), T.Finite ∧ T ⊆ Θ ∧ ∀ w : Iterate.{u, v},
    (∀ q ∈ T, ∀ c : Fin q.1.1.1 → (plus w.reg w.unc).Iter w.I, (clos true).Copy q.1 w c → InTy w.reg w.unc Θ (c ∘ q.2)) ∧
    (∀ x : Fin m → (plus w.reg w.unc).Iter w.I, Minimal (InTy w.reg w.unc Θ) x ↔ ∃ q ∈ T, ∃ c : Fin q.1.1.1 → (plus w.reg w.unc).Iter w.I, (clos true).LeastCopy q.1 w c ∧ x = c ∘ q.2) ∧
    ∀ x : Fin m → (plus w.reg w.unc).Iter w.I, InTy w.reg w.unc Θ x → ∃ q ∈ T, ∃ c : Fin q.1.1.1 → (plus w.reg w.unc).Iter w.I, (clos true).LeastCopy q.1 w c ∧ c ∘ q.2 ≤ x := by
  have r0 : (Order.succ ℵ₀ : Cardinal.{u}).IsRegular := isRegular_succ le_rfl
  have h0 : ℵ₀ < (Order.succ ℵ₀ : Cardinal.{u}) := Order.lt_succ _
  refine ⟨Lis r0 h0 Θ, lis_fin r0 h0 Θ, fun q hq => hq.1, fun w => ?_⟩
  have key {q : Ty m} (hq : q ∈ Lis r0 h0 Θ) (x : Fin m → (plus w.reg w.unc).Iter w.I) : LeaTy w.reg w.unc q x ↔ ∃ c : Fin q.1.1.1 → (plus w.reg w.unc).Iter w.I, (clos true).LeastCopy q.1 w c ∧ x = c ∘ q.2 := by
    obtain ⟨-, μ, -, H⟩ := hq
    constructor
    · intro L
      obtain ⟨c, hc, L'⟩ := leaTy_ex w.reg w.unc L.1
      exact ⟨c, hc, L.uniq _ _ L'⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨c', hc', L'⟩ := leaTy_ex w.reg w.unc (hasTy_at r0 h0 w.reg w.unc H hc.1)
      have e : c = c' := le_antisymm (hc.2 c' hc'.1) (hc'.2 c hc.1)
      exact e ▸ L'
  have mn (x : Fin m → (plus w.reg w.unc).Iter w.I) := (lis_min r0 h0 w.reg w.unc Θ x).trans (exists_congr fun q => and_congr_right fun hq => key hq x)
  refine ⟨fun q hq c hc => ?_, mn, fun x H => ?_⟩
  · obtain ⟨hq, μ, -, H⟩ := hq
    exact ⟨q, hq, hasTy_at r0 h0 w.reg w.unc H hc⟩
  · obtain ⟨μ, l, M⟩ := min_ex w.reg w.unc H
    obtain ⟨q, hq, c, hc, rfl⟩ := (mn μ).mp M
    exact ⟨q, hq, c, hc, l⟩

/-- **The restriction theorem for the level `clos`**, word for word `closed_parts` of ω·ξ and β + ξ, for every m: Φ is a property of m points that depends only on the pattern of a closed set around them and their places in it. -/
theorem closed_parts {m : ℕ} (Φ : ∀ w : Iterate.{u, v}, (Fin m → (plus w.reg w.unc).Iter w.I) → Prop)
    (inv : ∀ (P : KPat true) (w w' : Iterate.{u, v}) (c : Fin P.1.1 → (plus w.reg w.unc).Iter w.I) (d : Fin P.1.1 → (plus w'.reg w'.unc).Iter w'.I) (s : Fin m → Fin P.1.1),
      (clos true).Copy P w c → (clos true).Copy P w' d → Φ w (c ∘ s) → Φ w' (d ∘ s)) :
    ∃ T : Set (Ty m), T.Finite ∧
      (∀ q ∈ T, ∀ (w : Iterate.{u, v}) (c : Fin q.1.1.1 → (plus w.reg w.unc).Iter w.I), (clos true).Copy q.1 w c → Φ w (c ∘ q.2)) ∧
      (∀ (w : Iterate.{u, v}) (x : Fin m → (plus w.reg w.unc).Iter w.I), Minimal (Φ w) x ↔ ∃ q ∈ T, ∃ c : Fin q.1.1.1 → (plus w.reg w.unc).Iter w.I, (clos true).LeastCopy q.1 w c ∧ x = c ∘ q.2) ∧
      ∀ (w : Iterate.{u, v}) (x : Fin m → (plus w.reg w.unc).Iter w.I), Φ w x → ∃ q ∈ T, ∃ c : Fin q.1.1.1 → (plus w.reg w.unc).Iter w.I, (clos true).LeastCopy q.1 w c ∧ c ∘ q.2 ≤ x := by
  obtain ⟨T, fin, -, H⟩ := clos_parts.{u, v} {q : Ty m | ∃ (w : Iterate.{u, v}) (x : Fin m → (plus w.reg w.unc).Iter w.I), HasTy w.reg w.unc q x ∧ Φ w x}
  have e (w : Iterate.{u, v}) : InTy w.reg w.unc {q : Ty m | ∃ (w : Iterate.{u, v}) (x : Fin m → (plus w.reg w.unc).Iter w.I), HasTy w.reg w.unc q x ∧ Φ w x} = Φ w := by
    funext x; refine propext ⟨?_, fun h => ?_⟩
    · rintro ⟨q, ⟨w', _, ⟨c, hc, rfl, -⟩, h⟩, ⟨d, hd, rfl, -⟩⟩
      exact inv q.1 w' w c d q.2 hc hd h
    · obtain ⟨q, hq⟩ := hasTy_ex w.reg w.unc x
      exact ⟨q, ⟨w, x, hq, h⟩, hq⟩
  simp only [e] at H
  exact ⟨T, fin, fun q hq w => (H w).1 q hq, fun w => (H w).2.1, fun w => (H w).2.2⟩

/-- **The hypothesis of `closed_parts` holds for the sets of types.** -/
theorem inTy_inv {m : ℕ} (Θ : Set (Ty m)) (P : KPat true) (w w' : Iterate.{u, v}) (c : Fin P.1.1 → (plus w.reg w.unc).Iter w.I) (d : Fin P.1.1 → (plus w'.reg w'.unc).Iter w'.I) (s : Fin m → Fin P.1.1)
    (hc : (clos true).Copy P w c) (hd : (clos true).Copy P w' d) (H : InTy w.reg w.unc Θ (c ∘ s)) : InTy w'.reg w'.unc Θ (d ∘ s) := by
  obtain ⟨q, hq, H⟩ := H
  refine ⟨q, hq, ?_⟩
  obtain ⟨y, hy, e, l⟩ := id H
  obtain ⟨-, m1, c1⟩ := cp_of_copy w.reg w.unc P.2 hc
  choose t ht using fun i => (l _ (c1.1 rfl) (range_comp_subset_range s c) ⟨i, rfl⟩ : y i ∈ range c)
  obtain rfl : c ∘ t = y := funext ht
  have es : s = t ∘ q.2 := funext fun i => m1.injective (congrFun e i)
  have z : CopY w'.reg w'.unc q.1.1 (d ∘ t) := fun f hf k =>
    ((yh_comp w'.reg w'.unc d t f.1 k).trans ((copy_same w.reg w.unc w'.reg w'.unc P.2.1 hc hd _ _).symm.trans (yh_comp w.reg w.unc c t f.1 k).symm)).trans (hy f hf k)
  have := hasTy_at w.reg w.unc w'.reg w'.unc H z
  rwa [Function.comp_assoc, ← es] at this

/-- Every tuple of a world has exactly one type. -/
theorem ty_all {m : ℕ} (w : Iterate.{u, v}) (x : Fin m → (plus w.reg w.unc).Iter w.I) : ∃! q : Ty m, HasTy w.reg w.unc q x := by
  obtain ⟨q, H⟩ := hasTy_ex w.reg w.unc x
  exact ⟨q, H, fun q' H' => hasTy_uniq w.reg w.unc H' H⟩

/-! ### The property has to be given by types -/

/-- The name of the mark number j. -/
def mk (j : ℕ) {I : Type v} : Tm I := [(none, [j])]

set_option maxRecDepth 100000 in
theorem mk_eval : hs [(mk 1 : Tm ℕ)] = [[], [(none, [])], mk 1] ∧ hs [(mk 2 : Tm ℕ)] = [[], [(none, [])], mk 2] ∧
    typN [[], [(none, [])], mk 1] = typN [[], [(none, [])], mk 2] := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- The marks number 1 and 2 have the same type. (The mark number 0 has another one: it is the next mark after 1.) -/
theorem mk_ty (I : Type v) [LinearOrder I] [WellFoundedLT I] : ∃ q : Ty 1, HasTy r h q (fun _ => pt r h (mk 1 : Tm I)) ∧ HasTy r h q (fun _ => pt r h (mk 2 : Tm I)) := by
  obtain ⟨e1, e2, e3⟩ := mk_eval
  -- along ω: the closed sets {0, 1, mark}
  have one {j : ℕ} (e : hs [(mk j : Tm ℕ)] = [[], [(none, [])], mk j]) : ∃ y : Fin 3 → (plus r h).Iter ℕ, StrictMono y ∧ Cl r h (range y) ∧ y 2 = pt r h (mk j) ∧ y = ptl r h [[], [(none, [])], mk j] ∧
      ∀ S, Cl r h S → pt r h (mk j) ∈ S → range y ⊆ S := by
    have m := hx_strict r h [(mk j : Tm ℕ)]; have c := (hx_cls r h true [(mk j : Tm ℕ)]).1 rfl
    have l (S) (C : Cl r h S) (k : pt r h (mk j) ∈ S) : range (hx r h [(mk j : Tm ℕ)]) ⊆ S := by
      rw [hx_range]; exact hull_least r h _ C (by rintro _ ⟨K, hK, rfl⟩; rwa [List.mem_singleton.mp hK])
    unfold hx at m c l
    rw [e] at m c l
    exact ⟨_, m, c, rfl, rfl, l⟩
  obtain ⟨y, m, c, y2, ey, l⟩ := one e1
  obtain ⟨z, m', c', z2, ez, l'⟩ := one e2
  have t : typ r h y = typ r h z := by rw [ey, ez, ← typN_eq, ← typN_eq]; exact e3
  have cz : CopY r h (typ r h y) z := fun f hf hc => typ_copy r h z f (t ▸ hf) hc
  let q : Ty 1 := ⟨⟨typ r h y, cp_typ r h m (cl_cls r h true c)⟩, fun _ => (2 : Fin 3)⟩
  have hy : HasTy r h q fun _ => pt r h (mk 1 : Tm ℕ) := ⟨y, typ_copy r h y, funext fun _ => y2.symm, fun S C sub => l S C (sub ⟨0, rfl⟩)⟩
  have hz : HasTy r h q fun _ => pt r h (mk 2 : Tm ℕ) := ⟨z, cz, funext fun _ => z2.symm, fun S C sub => l' S C (sub ⟨0, rfl⟩)⟩
  -- the shifts fix the marks
  refine ⟨q, ?_⟩
  rcases finite_or_infinite I with fi | inf
  · obtain ⟨-, σ, hσ, -⟩ := exists_begin I
    have s (j : ℕ) : (shf r h r h σ ∘ fun _ : Fin 1 => pt r h (mk j : Tm I)) = fun _ => pt r h (mk j : Tm ℕ) := funext fun _ => shf_pt r h r h hσ _
    exact ⟨(hasTy_shf r h r h hσ).mp (by rw [s]; exact hy), (hasTy_shf r h r h hσ).mp (by rw [s]; exact hz)⟩
  · obtain ⟨en, hen⟩ := exists_first (J := I)
    have es := First.strict hen
    have s (j : ℕ) : (shf r h r h en ∘ fun _ : Fin 1 => pt r h (mk j : Tm ℕ)) = fun _ => pt r h (mk j : Tm I) := funext fun _ => shf_pt r h r h es _
    have a := (hasTy_shf r h r h es).mpr hy; have b := (hasTy_shf r h r h es).mpr hz
    rw [s] at a b; exact ⟨a, b⟩
end

/-- **It is not enough that the shifts keep and reflect the property.** For "x is the mark number 2" they do, but in no world are the minimal points with this property the least points of the types in some list: the mark number 1 has the same type. So the types see less than the embeddings, as for ω² + ξ (`types_miss`). -/
theorem shifts_no : ∃ R : ∀ w : Iterate.{u, v}, (Fin 1 → (plus w.reg w.unc).Iter w.I) → Prop,
    (∀ (w w' : Iterate.{u, v}) (σ : w.I → w'.I), StrictMono σ → ∀ x, R w' (shf w.reg w.unc w'.reg w'.unc σ ∘ x) ↔ R w x) ∧
    ∀ (w : Iterate.{u, v}) (T : Set (Ty 1)), ¬ ∀ x, Minimal (R w) x ↔ ∃ q ∈ T, LeaTy w.reg w.unc q x := by
  refine ⟨fun w x => x = fun _ => pt w.reg w.unc (mk 2), fun w w' σ hσ x => ?_, fun w T H => ?_⟩
  · have s : (shf w.reg w.unc w'.reg w'.unc σ ∘ fun _ : Fin 1 => pt w.reg w.unc (mk 2)) = fun _ => pt w'.reg w'.unc (mk 2) := funext fun _ => shf_pt _ _ _ _ hσ _
    exact ⟨fun e => shf_inj _ _ _ _ hσ (e.trans s.symm), fun e => by rw [e]; exact s⟩
  · obtain ⟨q, -, L⟩ := (H fun _ => pt w.reg w.unc (mk 2)).mp ⟨rfl, fun _ e _ => e.ge⟩
    obtain ⟨q', h1, h2⟩ := mk_ty w.reg w.unc w.I
    obtain rfl := hasTy_uniq _ _ L.1 h2
    have l : pt w.reg w.unc (mk 2 : Tm w.I) ≤ pt w.reg w.unc (mk 1) := L.2 _ h1 0
    have k : pt w.reg w.unc (mk 1 : Tm w.I) < pt w.reg w.unc (mk 2) := (cmp_iff _ _ _ _).mp rfl
    exact absurd l (not_le.mpr k)

end LogicUnity.CrossRepo.MainBench.Cln

#print axioms LogicUnity.CrossRepo.MainBench.Cln.clos_list
#print axioms LogicUnity.CrossRepo.MainBench.Cln.clos_parts
#print axioms LogicUnity.CrossRepo.MainBench.Cln.closed_parts
#print axioms LogicUnity.CrossRepo.MainBench.Cln.inTy_inv
#print axioms LogicUnity.CrossRepo.MainBench.Cln.shifts_no
