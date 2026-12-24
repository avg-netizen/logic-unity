import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpDef

/-!
# Least copies of closed sets, and restriction to finitely many points

The maps are `mvo β H` = ξ ↦ β + (ξ with the exponents replaced by H), H strictly increasing on the ordinals, β any ordinal.

* `Val`: a copy by the exponents of its steps. `rep_least`: least copies exist if the solutions are closed under the minimum.
* `minC_lift`: this is so for β = 0 and every H. `minC_add`: **and for ξ ↦ β + ξ, for every ordinal β.**
* `rep_parts`: **restriction to finitely many points**: for every property of m points that depends only on the type of their least closed superset, there is one finite list of closed patterns with m places,
  the same for all worlds, such that the minimal tuples with the property are these parts of least copies, and below each tuple with the property there is such a part.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos Down)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ plc_zero cast_strict lnorm lnorm_spec nl right_nl exists_sum sm_app)
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u

/-- V gives the exponents of a copy of P. -/
def Val (S : Ordinal.{u} → Ordinal.{u}) (P : Nam) (V : ℕ → Ordinal.{u}) : Prop := StrictMono V ∧ (∀ p ∈ P.2, S (plc V (rankOf P.1) p.1) = plc V (rankOf P.1) p.2) ∧
  ∀ j < P.1.1, (∃ z, S z = plc V (rankOf P.1) j) → ∃ i, (i, j) ∈ P.2

section
variable {S : Ordinal.{u} → Ordinal.{u}} {α β : Ordinal.{u}}

theorem copyE_val {P : Nam} (g : GoodN P) (x : Fin P.1.1 → Iio α) : CopyE S P x ↔ ∃ V, Val S P V ∧ ∀ i : Fin P.1.1, (x i : Ordinal.{u}) = plc V (rankOf P.1) i.val := by
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨V, hV, H, E⟩ := (copyN_iff g (rankOf_spec g.1) x).mp h
    refine ⟨V, ⟨hV, H, fun j hj ⟨z, e⟩ => ?_⟩, E⟩
    obtain ⟨i, hi⟩ := h' ⟨j, hj⟩ ⟨z, by rw [E]; exact e⟩
    exact ⟨_, hi⟩
  · rintro ⟨V, ⟨hV, H, H'⟩, E⟩
    refine ⟨(copyN_iff g (rankOf_spec g.1) x).mpr ⟨V, hV, H, E⟩, fun j ⟨z, e⟩ => ?_⟩
    obtain ⟨i, hi⟩ := H' j.val j.2 ⟨z, by rw [← E]; exact e⟩
    exact ⟨⟨i, (g.2 _ hi).1⟩, hi⟩

/-- **The least solution gives the least copy.** -/
theorem leastE_of {P : (rep S).Pat} {V : ℕ → Ordinal.{u}} (sV : Val S P.1 V) (lV : ∀ W, Val S P.1 W → ∀ i < top (rankOf P.1.1), V i ≤ W i) :
    (∀ α : Ordinal.{u}, (rep S).Occurs P α → ∃ c : Fin ((rep S).size P) → Iio α, (rep S).LeastCopy P α c ∧ ∀ i, (c i : Ordinal.{u}) = plc V (rankOf P.1.1) i.val) ∧
    ∀ α : Ordinal.{u}, (rep S).Occurs P α ↔ ∀ i < P.1.1.1, plc V (rankOf P.1.1) i < α := by
  have below {α : Ordinal.{u}} {x : Fin P.1.1.1 → Iio α} (hx : CopyE S P.1 x) (i : Fin P.1.1.1) : plc V (rankOf P.1.1) i.val ≤ x i := by
    obtain ⟨W, hW, EW⟩ := (copyE_val P.2 x).mp hx
    rw [EW]
    exact sm_le_sm sV.1 hW.1 fun a ha => lV W hW a (lt_top (List.mem_of_mem_take ha))
  have mk {α : Ordinal.{u}} (H : ∀ i : Fin P.1.1.1, plc V (rankOf P.1.1) i.val < α) : CopyE S P.1 fun i => (⟨plc V (rankOf P.1.1) i.val, H i⟩ : Iio α) :=
    (copyE_val P.2 _).mpr ⟨V, sV, fun i => rfl⟩
  constructor
  · rintro α ⟨x, hx⟩
    exact ⟨_, ⟨mk fun i => (below hx i).trans_lt (iio_lt (α := α) (x i)), fun d hd i => below hd i⟩, fun _ => rfl⟩
  · intro α
    constructor
    · rintro ⟨x, hx⟩ i hi
      exact (below hx ⟨i, hi⟩).trans_lt (iio_lt (α := α) (x ⟨i, hi⟩))
    · intro H; exact ⟨_, mk fun i => H i.val i.2⟩

/-- The solutions are closed under the minimum. -/
def MinC (S : Ordinal.{u} → Ordinal.{u}) : Prop := ∀ P V W, GoodN P → Val S P V → Val S P W → Val S P fun i => min (V i) (W i)

theorem val_least (H : MinC S) {P : Nam} (g : GoodN P) (ex : ∃ V, Val S P V) (k : ℕ) : ∃ V, Val S P V ∧ ∀ W, Val S P W → ∀ i < k, V i ≤ W i := by
  induction k with
  | zero => obtain ⟨V, hV⟩ := ex; exact ⟨V, hV, fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨v, hv, B⟩ := ih
    obtain ⟨_, ⟨w, hw, rfl⟩, low⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min {x | ∃ w, Val S P w ∧ w k = x} ⟨_, v, hv, rfl⟩
    refine ⟨_, H P v w g hv hw, fun W hW i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | l
    · exact (min_le_right _ _).trans (not_lt.mp (low _ ⟨W, hW, rfl⟩))
    · exact (min_le_left _ _).trans (B W hW i l)

/-- **Least copies.** -/
theorem rep_least (H : MinC S) (α : Ordinal.{u}) : (rep S).Least α := by
  rintro P ⟨x, hx⟩
  obtain ⟨V, hV, -⟩ := (copyE_val P.2 x).mp hx
  obtain ⟨V, sV, lV⟩ := val_least H P.2 ⟨V, hV⟩ (top (rankOf P.1.1))
  obtain ⟨c, hc, -⟩ := (leastE_of sV lV).1 α ⟨x, hx⟩
  exact ⟨c, hc⟩

/-! ### Restriction -/

/-- **What restriction to m points keeps.** -/
theorem rep_parts (hS : StrictMono S) (L : ∀ α : Ordinal.{u}, (rep S).Least α) {m : ℕ} (hm : 0 < m) (Φ : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop)
    (inv : ∀ (P : (rep S).Pat) (α β : Ordinal.{u}) (c : Fin ((rep S).size P) → Iio α) (d : Fin ((rep S).size P) → Iio β) (s : Fin m → Fin ((rep S).size P)),
      (rep S).Copy P α c → (rep S).Copy P β d → Φ α (c ∘ s) → Φ β (d ∘ s)) :
    ∃ T : Set (Σ P : (rep S).Pat, Fin m → Fin ((rep S).size P)), T.Finite ∧
      (∀ q ∈ T, ∀ (α : Ordinal.{u}) (c : Fin ((rep S).size q.1) → Iio α), (rep S).Copy q.1 α c → Φ α (c ∘ q.2)) ∧
      (∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Minimal (Φ α) ρ ↔ ∃ q ∈ T, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ρ = c ∘ q.2) ∧
      ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Φ α ρ → ∃ q ∈ T, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
  classical
  -- a world with all patterns that occur
  let w (P : (rep S).Pat) : Ordinal.{u} := if h : ∃ α : Ordinal.{u}, (rep S).Occurs P α then h.choose else 0
  obtain ⟨Ω, hΩ⟩ := Ordinal.bddAbove_of_small (s := Set.range w)
  have up {P : (rep S).Pat} {α β : Ordinal.{u}} (l : α ≤ β) {c : Fin ((rep S).size P) → Iio α} (hc : (rep S).Copy P α c) :
      (rep S).Copy P β fun i => (⟨c i, lt_of_lt_of_le (iio_lt (α := α) (c i)) l⟩ : Iio β) := copyE_up (x := c) P.2.1 (fun _ => rfl) hc
  have occ {P : (rep S).Pat} {α : Ordinal.{u}} (o : (rep S).Occurs P α) : (rep S).Occurs P Ω := by
    have h : ∃ α : Ordinal.{u}, (rep S).Occurs P α := ⟨α, o⟩
    have e : w P = h.choose := dif_pos h
    obtain ⟨c, hc⟩ := h.choose_spec
    exact ⟨_, up (c := c) (e ▸ hΩ ⟨P, rfl⟩) hc⟩
  -- a part of a least copy below each tuple
  have below {α : Ordinal.{u}} {ρ : Fin m → Iio α} (h : Φ α ρ) : ∃ (P : (rep S).Pat) (s : Fin m → Fin ((rep S).size P)) (c : Fin ((rep S).size P) → Iio α), (rep S).LeastCopy P α c ∧
      Φ α (c ∘ s) ∧ (∀ i, c (s i) ≤ ρ i) ∧ ∀ i, ∃ j, c i ≤ ρ j := by
    obtain ⟨P, d, s, hd, rfl, low⟩ := hull_copyE hS hm ρ
    obtain ⟨c, hc⟩ := L α P ⟨d, hd⟩
    exact ⟨P, s, c, hc, inv P α α d c s hd hc.1 h, fun i => hc.2 d hd (s i), fun i => (low i).imp fun j l => le_trans (hc.2 d hd i) l⟩
  -- the minimal tuples in Ω
  let A : Set (Fin m → Iio Ω) := {μ | Minimal (Φ Ω) μ}
  have fA : A.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain _)
  have pick (μ : A) : ∃ q : Σ P : (rep S).Pat, Fin m → Fin ((rep S).size P), ∃ c : Fin ((rep S).size q.1) → Iio Ω, (rep S).LeastCopy q.1 Ω c ∧ μ.1 = c ∘ q.2 ∧ ∀ i, ∃ j, c i ≤ μ.1 j := by
    obtain ⟨P, s, c, hc, h1, h2, h3⟩ := below μ.2.prop
    exact ⟨⟨P, s⟩, c, hc, le_antisymm (μ.2.le_of_le h1 h2) h2, h3⟩
  choose q c hc e low using pick
  have good (μ : A) (α : Ordinal.{u}) (d : Fin ((rep S).size (q μ).1) → Iio α) (hd : (rep S).Copy (q μ).1 α d) : Φ α (d ∘ (q μ).2) :=
    inv _ Ω α (c μ) d _ (hc μ).1 hd (by rw [← e μ]; exact μ.2.prop)
  have third (α : Ordinal.{u}) (ρ : Fin m → Iio α) (h : Φ α ρ) : ∃ μ : A, ∃ d : Fin ((rep S).size (q μ).1) → Iio α, (rep S).LeastCopy (q μ).1 α d ∧ ∀ i, d ((q μ).2 i) ≤ ρ i := by
    obtain ⟨P, s, x, hx, h1, h2, -⟩ := below h
    obtain ⟨(y : Fin ((rep S).size P) → Iio Ω), hy⟩ := L Ω P (occ ⟨x, hx.1⟩)
    have exy := leastE_up (α := α) (β := Ω) hx hy
    have h3 : Φ Ω (y ∘ s) := inv P α Ω x y s hx.1 hy.1 h1
    obtain ⟨μ', l, hμ⟩ := exists_minimal_le_of_wellFoundedLT (Φ Ω) _ h3
    let μ : A := ⟨μ', hμ⟩
    have lt (i) : (c μ i : Ordinal.{u}) < α := by
      obtain ⟨j, hj⟩ := low μ i
      have a : (c μ i : Ordinal.{u}) ≤ y (s j) := le_trans hj (l j)
      rw [← exy] at a
      exact a.trans_lt (iio_lt (α := α) (x (s j)))
    have cp : (rep S).Copy (q μ).1 α fun i => (⟨c μ i, lt i⟩ : Iio α) := copyE_up (x := c μ) (q μ).1.2.1 (fun _ => rfl) (hc μ).1
    obtain ⟨d, hd⟩ := L α _ ⟨_, cp⟩
    refine ⟨μ, d, hd, fun i => (hd.2 _ cp _).trans ?_⟩
    have a : (c μ ((q μ).2 i) : Ordinal.{u}) ≤ y (s i) := by
      have h4 : μ.1 i ≤ (y ∘ s) i := l i
      rw [e μ] at h4; exact h4
    rw [← exy] at a
    exact le_trans (show (⟨c μ ((q μ).2 i), lt _⟩ : Iio α) ≤ x (s i) from a) (h2 i)
  have := fA.to_subtype
  refine ⟨Set.range q, Set.finite_range q, ?_, fun α ρ => ⟨fun h => ?_, ?_⟩, fun α ρ h => ?_⟩
  · rintro _ ⟨μ, rfl⟩ α d hd; exact good μ α d hd
  · obtain ⟨μ, d, hd, l⟩ := third α ρ h.prop
    exact ⟨_, ⟨μ, rfl⟩, d, hd, le_antisymm (h.le_of_le (good μ α d hd.1) l) l⟩
  · rintro ⟨_, ⟨μ, rfl⟩, d, hd, rfl⟩
    refine ⟨good μ α d hd.1, fun ρ hρ l => ?_⟩
    obtain ⟨ν, x, hx, lx⟩ := third α ρ hρ
    -- compare in Ω
    have ex := leastE_up (α := α) (β := Ω) hx (hc ν)
    have ed := leastE_up (α := α) (β := Ω) hd (hc μ)
    have key : ν.1 ≤ μ.1 := by
      intro i
      rw [e ν, e μ]
      change (c ν ((q ν).2 i) : Ordinal.{u}) ≤ c μ ((q μ).2 i)
      rw [← ex, ← ed]
      exact le_trans (lx i) (l i)
    have : ν = μ := Subtype.ext (le_antisymm key (μ.2.le_of_le ν.2.prop key))
    subst this
    intro i
    have : x = d := Level.least_unique hx hd
    subst this
    exact lx i
  · obtain ⟨μ, d, hd, l⟩ := third α ρ h
    exact ⟨_, ⟨μ, rfl⟩, d, hd, l⟩

end

/-! ### The maps -/

/-- ξ ↦ β + (ξ with the exponents replaced by H). -/
noncomputable def mvo (β : Ordinal.{u}) (H : Ordinal.{u} → Ordinal.{u}) (x : Ordinal.{u}) : Ordinal.{u} := β + lift H x

theorem mvo_strict (β : Ordinal.{u}) {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) : StrictMono (mvo β H) := fun _ _ l => (add_lt_add_iff_left _).mpr (lift_strict hH l)

theorem mvo_id (β : Ordinal.{u}) : mvo β id = fun x => β + x := funext fun x => by rw [mvo, lift_id]

section
variable {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) {β : Ordinal.{u}}
include hH

omit hH in
theorem sm_lnorm {V : ℕ → Ordinal.{u}} (hV : StrictMono V) (l : List ℕ) : sm id ((lnorm l).map V) = sm V l ∧ Dn ((lnorm l).map V) := by
  have h := lnorm_spec hV l
  exact ⟨by rw [sm_map]; exact h.1, dn_map hV.monotone h.2⟩

/-- One pair, for any β with the exponents B. -/
theorem pairG {B : List Ordinal.{u}} (dB : Dn B) (eB : sm id B = β) {V : ℕ → Ordinal.{u}} (hV : StrictMono V) (l l' : List ℕ) :
    mvo β H (sm V l) = sm V l' ↔ ∃ m ≤ B.length, (lnorm l').length = m + (lnorm l).length ∧ ((lnorm l').take m).map V = (B.take m).map id ∧
      ((lnorm l').drop m).map V = (lnorm l).map (H ∘ V) ∧ (m < B.length → ∃ a ∈ (lnorm l).head?, B.getD m 0 < H (V a)) := by
  obtain ⟨h1, d1⟩ := sm_lnorm hV l
  obtain ⟨h2, d2⟩ := sm_lnorm hV l'
  set L := lnorm l
  set L' := lnorm l'
  have e : mvo β H (sm V l) = sm id B + sm id (L.map (H ∘ V)) := by
    rw [mvo, eB, ← h1, lift_sm hH, sm_map, sm_map]; rfl
  have dA : Dn (L.map (H ∘ V)) := by
    have := d1
    rw [Dn, List.pairwise_map] at this ⊢
    exact this.imp fun q => hH.monotone q
  rw [e, ← h2, sums_eq dA dB d2]
  refine exists_congr fun m => and_congr_right fun hm => ?_
  have hd (y : Ordinal.{u}) : (∃ a ∈ (L.map (H ∘ V)).head?, y < a) ↔ ∃ a ∈ L.head?, y < H (V a) := by cases L <;> simp
  rw [hd, List.map_id, ← and_assoc, ← and_assoc]
  refine and_congr_left fun _ => ?_
  constructor
  · intro E
    have len := congrArg List.length E
    simp only [List.length_map, List.length_append, List.length_take, min_eq_left hm] at len
    refine ⟨⟨len, ?_⟩, ?_⟩
    · rw [List.map_take, E, List.take_left' (by simp [hm])]
    · rw [List.map_drop, E, List.drop_left' (by simp [hm])]
  · rintro ⟨⟨-, E1⟩, E2⟩
    rw [← E1, ← E2, ← List.map_append, List.take_append_drop]

/-- The pairs are closed under the minimum. -/
theorem pair_min {V W : ℕ → Ordinal.{u}} (hV : StrictMono V) (hW : StrictMono W) (hU : StrictMono fun i => min (V i) (W i)) {l l' : List ℕ} (h : mvo β H (sm V l) = sm V l')
    (h' : mvo β H (sm W l) = sm W l') : mvo β H (sm (fun i => min (V i) (W i)) l) = sm (fun i => min (V i) (W i)) l' := by
  obtain ⟨B, dB, eB⟩ := exists_nf β
  obtain ⟨m, hm, a1, a2, a3, a4⟩ := (pairG hH dB eB hV l l').mp h
  obtain ⟨m', hm', b1, b2, b3, b4⟩ := (pairG hH dB eB hW l l').mp h'
  obtain rfl : m = m' := by omega
  refine (pairG hH dB eB hU l l').mpr ⟨m, hm, a1, ?_, ?_, fun q => ?_⟩
  · obtain ⟨l1, a2⟩ := (zip_eq V id _ _).mp a2
    obtain ⟨-, b2⟩ := (zip_eq W id _ _).mp b2
    exact (zip_eq _ id _ _).mpr ⟨l1, fun p hp => by rw [a2 p hp, b2 p hp, min_self]⟩
  · obtain ⟨l1, a3⟩ := (zip_eq V (H ∘ V) _ _).mp a3
    obtain ⟨-, b3⟩ := (zip_eq W (H ∘ W) _ _).mp b3
    exact (zip_eq _ _ _ _).mpr ⟨l1, fun p hp => by dsimp only [Function.comp]; rw [a3 p hp, b3 p hp]; exact (hH.monotone.map_min).symm⟩
  · obtain ⟨a, ha, la⟩ := a4 q
    obtain ⟨b, hb, lb⟩ := b4 q
    obtain rfl := Option.mem_unique ha hb
    exact ⟨a, ha, by rw [hH.monotone.map_min]; exact lt_min la lb⟩

omit hH in
theorem min_strict {V W : ℕ → Ordinal.{u}} (hV : StrictMono V) (hW : StrictMono W) : StrictMono fun i => min (V i) (W i) := fun _ _ l => min_lt_min (hV l) (hW l)

omit hH in
/-- **ξ ↦ β + ξ, for every β.** -/
theorem minC_add (β : Ordinal.{u}) : MinC (mvo β id) := by
  intro P V W _ hV hW
  have hU := min_strict hV.1 hW.1
  refine ⟨hU, fun p hp => pair_min strictMono_id hV.1 hW.1 hU (hV.2.1 p hp) (hW.2.1 p hp), fun j hj ⟨z, e⟩ => hV.2.2 j hj ?_⟩
  rw [mvo_id] at e ⊢
  have : β ≤ plc V (rankOf P.1) j := (le_self_add.trans_eq e).trans (sm_le_sm hU hV.1 fun _ _ => min_le_left _ _)
  exact ⟨plc V (rankOf P.1) j - β, Ordinal.add_sub_cancel_of_le this⟩

/-- The values of `lift H`. -/
theorem lift_range {V : ℕ → Ordinal.{u}} (hV : StrictMono V) (l : List ℕ) : (∃ z, mvo 0 H z = sm V l) ↔ ∀ a ∈ lnorm l, V a ∈ Set.range H := by
  obtain ⟨h1, d1⟩ := sm_lnorm hV l
  constructor
  · rintro ⟨z, e⟩
    obtain ⟨Z, dZ, rfl⟩ := exists_nf z
    have d : Dn (Z.map H) := by
      rw [Dn, List.pairwise_map]; exact dZ.imp fun q => hH.monotone q
    have : Z.map H = (lnorm l).map V := sm_dn_inj d d1 (by rw [h1, ← e, mvo, zero_add, lift_sm hH, sm_map]; rfl)
    intro a ha
    have : V a ∈ Z.map H := by rw [this]; exact List.mem_map_of_mem ha
    obtain ⟨b, -, hb⟩ := List.mem_map.mp this
    exact ⟨b, hb⟩
  · intro h
    have : (lnorm l).map V ∈ Set.range (List.map H) := by
      rw [Set.range_list_map]
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact h a ha
    obtain ⟨Z, hZ⟩ := this
    exact ⟨sm id Z, by rw [mvo, zero_add, lift_sm hH, ← h1, ← hZ, sm_map]; rfl⟩

end

/-- One more term. -/
theorem lnorm_snoc (l : List ℕ) (a : ℕ) : ∃ m, lnorm (l ++ [a]) = (lnorm l).take m ++ [a] := by
  obtain ⟨h1, d1⟩ := sm_lnorm (cast_strict.{0}) l
  obtain ⟨h2, d2⟩ := sm_lnorm (cast_strict.{0}) (l ++ [a])
  have e : sm id ((lnorm l).map (Nat.cast : ℕ → Ordinal.{0})) + sm id [(a : Ordinal.{0})] = sm id ((lnorm (l ++ [a])).map (Nat.cast : ℕ → Ordinal.{0})) := by
    rw [h1, h2, sm_app]; rfl
  obtain ⟨m, -, E, -⟩ := (sums_eq (List.pairwise_singleton _ _) d1 d2).mp e
  refine ⟨m, List.map_injective_iff.mpr (cast_strict.{0}).injective ?_⟩
  rw [E, List.map_append, List.map_take]; rfl

/-- **The parts of a normal form are places before it.** -/
theorem lnorm_prefix (l : List ℕ) (t : ℕ) : ∃ k ≤ l.length, lnorm (l.take k) = (lnorm l).take t := by
  induction l using List.reverseRecOn generalizing t with
  | nil => exact ⟨0, le_rfl, by simp [lnorm]⟩
  | append_singleton l a ih =>
    obtain ⟨m, e⟩ := lnorm_snoc l a
    rcases Nat.lt_or_ge ((lnorm l).take m).length t with q | q
    · exact ⟨(l ++ [a]).length, le_rfl, by rw [List.take_length, e]; exact (List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)).symm⟩
    · obtain ⟨k, hk, ek⟩ := ih (min t m)
      exact ⟨k, hk.trans (by simp), by rw [List.take_append_of_le_length hk, ek, e, List.take_append_of_le_length q, List.take_take]⟩

section
variable {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H)
include hH

/-- **A place that is no value has a term that is no value of H in any copy.** -/
theorem root_term {P : Nam} {V₀ : ℕ → Ordinal.{u}} (h0 : Val (mvo 0 H) P V₀) : ∀ (n j : ℕ), (nrm (rankOf P.1) j).length = n → j < P.1.1 → (¬ ∃ i, (i, j) ∈ P.2) →
    ∃ v ∈ nrm (rankOf P.1) j, ∀ V, Val (mvo 0 H) P V → V v ∉ Set.range H := by
  intro n
  induction n with
  | zero =>
    intro j hn hj no
    refine absurd (h0.2.2 j hj ((lift_range hH h0.1 _).mpr fun a ha => ?_)) no
    have : nrm (rankOf P.1) j = [] := List.length_eq_zero_iff.mp hn
    rw [show lnorm ((rankOf P.1).take j) = [] from this] at ha; exact absurd ha List.not_mem_nil
  | succ n ih =>
    intro j hn hj no
    obtain ⟨M, v, e⟩ : ∃ M v, nrm (rankOf P.1) j = M ++ [v] := by
      rcases List.eq_nil_or_concat (nrm (rankOf P.1) j) with e | ⟨M, v, e⟩
      · rw [e] at hn; simp at hn
      · exact ⟨M, v, by simpa using e⟩
    have lM : M.length = n := by rw [e] at hn; simpa using hn
    obtain ⟨k, hk, ek⟩ := lnorm_prefix ((rankOf P.1).take j) n
    have hkj : k ≤ j := hk.trans (by simp)
    have ek : nrm (rankOf P.1) k = M := by
      rw [List.take_take, min_eq_left hkj] at ek
      refine Eq.trans ek ?_
      change (nrm (rankOf P.1) j).take n = M
      rw [e, List.take_left' lM]
    by_cases im : ∃ i, (i, k) ∈ P.2
    · refine ⟨v, by rw [e]; simp, fun V hV q => no (hV.2.2 j hj ((lift_range hH hV.1 _).mpr fun a ha => ?_))⟩
      have ha : a ∈ nrm (rankOf P.1) j := ha
      rw [e] at ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨i, hi⟩ := im
        exact (lift_range hH hV.1 _).mp ⟨_, hV.2.1 _ hi⟩ a (show a ∈ nrm (rankOf P.1) k by rw [ek]; exact ha)
      · rw [List.mem_singleton.mp ha]; exact q
    · obtain ⟨v', hv', K⟩ := ih k (by rw [ek, lM]) (lt_of_le_of_lt hkj hj) im
      exact ⟨v', by rw [ek] at hv'; rw [e]; exact List.mem_append_left _ hv', K⟩

/-- **The maps without β, for every H.** -/
theorem minC_lift : MinC (mvo 0 H) := by
  intro P V W _ hV hW
  have hU := min_strict hV.1 hW.1
  refine ⟨hU, fun p hp => pair_min hH hV.1 hW.1 hU (hV.2.1 p hp) (hW.2.1 p hp), fun j hj e => ?_⟩
  by_contra no
  obtain ⟨v, hv, K⟩ := root_term hH hV _ j rfl hj no
  have := (lift_range hH hU _).mp e v hv
  rcases min_choice (V v) (W v) with q | q <;> rw [q] at this
  exacts [K V hV this, K W hW this]

end

end LogicUnity.CrossRepo.MainBenchMrp
