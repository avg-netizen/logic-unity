import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvExt

/-!
# The representation theorem for one named map

S is any strictly increasing map of the ordinals. Closed sets are those of `ClS`: 0, the stops, and with S x also x (Carlson's condition for the function S). This module defines the level `rep S`,
whose patterns say exactly for which places S x = y holds, and which places are values of S.

* `exists_hullE`: **every finite set of points has a finite least closed superset**, for every S; it does not go above the set. `clS_up`: whether a set is closed does not depend on the world.
* `rep_closed`: the copies are exactly the finite closed sets, and the empty set. `rep_iso`: **two of them, in any two worlds, are copies of one pattern iff they are isomorphic** for order, `Easier`, `Tight` and S.
* `rep_recover`: the maps that keep the copies are the embeddings. `emb_closed`: they take closed sets to closed sets.
* `rep_types_closed`, `rep_lies`, `rep_few`, `rep_common`; `rep_not_types`, `rep_not_omit`.
* `rep_agree_iff`: all worlds agree iff there are least copies.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (exists_sum)
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u

/-! ### Closed sets -/

/-- The nonincreasing list of the exponents of x. -/
theorem exists_nf (x : Ordinal.{u}) : ∃ L : List Ordinal.{u}, Dn L ∧ sm id L = x := by
  obtain ⟨L, rfl⟩ := exists_sum x
  have := nm_spec (lt := ol) id_right.{u} (l := L) fun _ _ => trivial
  exact ⟨_, dn_iff.mp this.2, this.1⟩

/-- p is a partial sum of the normal form of y. -/
def Part (p y : Ordinal.{u}) : Prop := ∃ L k, Dn L ∧ sm id L = y ∧ p = sm id (L.take k)

theorem part_le {p y : Ordinal.{u}} (h : Part p y) : p ≤ y := by
  obtain ⟨L, k, -, rfl, rfl⟩ := h
  conv_rhs => rw [← List.take_append_drop k L, smA_app]
  exact le_self_add

theorem part_trans {p q y : Ordinal.{u}} (h : Part p q) (h' : Part q y) : Part p y := by
  obtain ⟨L, k, dL, rfl, rfl⟩ := h'
  obtain ⟨M, l, dM, e, rfl⟩ := h
  obtain rfl := sm_dn_inj dM (dL.sublist (List.take_sublist _ _)) e
  exact ⟨L, min l k, dL, rfl, by rw [List.take_take]⟩

theorem part_finite (y : Ordinal.{u}) : {p | Part p y}.Finite := by
  obtain ⟨L, dL, rfl⟩ := exists_nf y
  refine ((Set.finite_Iic L.length).image fun k => sm id (L.take k)).subset ?_
  rintro p ⟨M, k, dM, e, rfl⟩
  obtain rfl := sm_dn_inj dM dL e
  refine ⟨min k M.length, Set.mem_Iic.mpr (min_le_right _ _), ?_⟩
  dsimp only
  rw [← List.take_take, List.take_length]

theorem part_self (y : Ordinal.{u}) : Part y y := by
  obtain ⟨L, dL, rfl⟩ := exists_nf y
  exact ⟨L, L.length, dL, rfl, by rw [List.take_length]⟩

theorem stp_part {x y : Ordinal.{u}} (l : x < y) : Part (stp x y) y := by
  obtain ⟨L, dL, rfl⟩ := exists_nf x
  obtain ⟨M, dM, rfl⟩ := exists_nf y
  obtain ⟨k, hk⟩ := stp_prefix dL dM l
  exact ⟨M, k, dM, rfl, hk⟩

section
variable {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S)
include hS

/-- One point has a finite set of partial sums and preimages below it. -/
theorem below_finite (y : Ordinal.{u}) : ∃ H : Set Ordinal.{u}, H.Finite ∧ y ∈ H ∧ (∀ a ∈ H, a ≤ y) ∧ (∀ a ∈ H, ∀ p, Part p a → p ∈ H) ∧ ∀ x, S x ∈ H → x ∈ H := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    choose! H h1 h2 h3 h4 h5 using ih
    let I : Set Ordinal.{u} := {p | p < y ∧ (Part p y ∨ S p = y)}
    have fI : I.Finite := by
      refine ((part_finite y).union (Set.Subsingleton.finite (s := {p | S p = y}) fun a ha b hb => hS.injective (ha.trans hb.symm))).subset ?_
      rintro p ⟨-, h | h⟩
      exacts [Or.inl h, Or.inr h]
    refine ⟨insert y (⋃ p ∈ I, H p), (fI.biUnion fun p hp => h1 p hp.1).insert _, Set.mem_insert _ _, ?_, ?_, ?_⟩
    · rintro a (rfl | ha)
      · exact le_rfl
      · obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.mp ha
        exact (h3 p hp.1 a h).trans hp.1.le
    · rintro a (rfl | ha) p hp
      · rcases (part_le hp).eq_or_lt with rfl | l
        · exact Set.mem_insert _ _
        · exact Or.inr (Set.mem_biUnion (show p ∈ I from ⟨l, Or.inl hp⟩) (h2 p l))
      · obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp ha
        exact Or.inr (Set.mem_biUnion hq (h4 q hq.1 a h p hp))
    · rintro x (h | ha)
      · rcases (hS.le_apply (x := x)).eq_or_lt with e | l
        · exact Or.inl (e.trans h)
        · rw [h] at l
          exact Or.inr (Set.mem_biUnion (show x ∈ I from ⟨l, Or.inr h⟩) (h2 x l))
      · obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp ha
        exact Or.inr (Set.mem_biUnion hq (h5 q hq.1 x h))

variable {α β : Ordinal.{u}}

/-- **Every finite set of points has a finite least closed superset**, and it does not go above the set. -/
theorem exists_hullE {F : Set (Iio α)} (hF : F.Finite) : ∃ A : Set (Iio α), A.Finite ∧ ClS S A ∧ F ⊆ A ∧ (∀ B, ClS S B → F ⊆ B → A ⊆ B) ∧
    ∀ a ∈ A, (a : Ordinal.{u}) = 0 ∨ ∃ x ∈ F, a ≤ x := by
  choose H h1 h2 h3 h4 h5 using below_finite hS
  let Z : Set (Iio α) := {z | (z : Ordinal.{u}) ∈ H 0 ∪ ⋃ x ∈ F, H x}
  have fZ : Z.Finite := Set.Finite.preimage Subtype.val_injective.injOn ((h1 0).union (hF.biUnion fun x _ => h1 x))
  have pZ {a : Iio α} (ha : a ∈ Z) (p : Iio α) (hp : Part (p : Ordinal.{u}) a) : p ∈ Z := by
    rcases ha with ha | ha
    · exact Or.inl (h4 _ _ ha _ hp)
    · obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.mp ha
      exact Or.inr (Set.mem_biUnion hx (h4 _ _ h _ hp))
  have cZ : ClS S Z := by
    refine ⟨cl_iff.mpr fun x _ y hy l => pZ hy _ (stp_part l), fun x hx => Or.inl (by rw [hx]; exact h2 0), fun x y e hy => ?_⟩
    rcases hy with h | h
    · exact Or.inl (h5 _ _ (by rw [e]; exact h))
    · obtain ⟨z, hz, h⟩ := Set.mem_iUnion₂.mp h
      exact Or.inr (Set.mem_biUnion hz (h5 _ _ (by rw [e]; exact h)))
  have FZ : F ⊆ Z := fun x hx => Or.inr (Set.mem_biUnion hx (h2 _))
  refine ⟨⋂₀ {A | ClS S A ∧ F ⊆ A}, fZ.subset fun x hx => hx Z ⟨cZ, FZ⟩, clS_inter _ fun A hA => hA.1, fun x hx A hA => hA.2 hx, fun B hB FB x hx => hx B ⟨hB, FB⟩, fun a ha => ?_⟩
  rcases ha Z ⟨cZ, FZ⟩ with h | h
  · exact Or.inl (le_antisymm (h3 0 _ h) zero_le)
  · obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.mp h
    exact Or.inr ⟨x, hx, h3 _ _ h⟩

/-- **Whether a set is closed does not depend on the world.** -/
theorem clS_up (l : α ≤ β) (hα : 0 < α) (A : Set (Iio α)) : ClS S A ↔ ClS S ((fun x : Iio α => (⟨x, lt_of_lt_of_le x.2 l⟩ : Iio β)) '' A) := by
  let ι : Iio α → Iio β := fun x => ⟨x, lt_of_lt_of_le x.2 l⟩
  have mem (x : Iio α) : ι x ∈ ι '' A ↔ x ∈ A := (show Function.Injective ι from fun a b h => Subtype.ext (congrArg (fun z : Iio β => (z : Ordinal.{u})) h)).mem_set_image
  change _ ↔ ClS S (ι '' A)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨cl_iff.mpr ?_, fun x hx => ⟨⟨0, hα⟩, h2 _ rfl, Subtype.ext hx.symm⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ q
      exact ⟨_, cl_iff.mp h1 x hx y hy q, rfl⟩
    · rintro x _ e ⟨y, hy, rfl⟩
      have : (x : Ordinal.{u}) < α := lt_of_le_of_lt (hS.le_apply.trans_eq e) (show (y : Ordinal.{u}) < α from y.2)
      exact ⟨⟨x, this⟩, h3 ⟨x, this⟩ y e hy, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨cl_iff.mpr fun x hx y hy q => ?_, fun x hx => (mem x).mp (h2 _ hx), fun x y e hy => (mem x).mp (h3 (ι x) (ι y) e ((mem y).mpr hy))⟩
    exact (mem _).mp (cl_iff.mp h1 (ι x) ((mem x).mpr hx) (ι y) ((mem y).mpr hy) q)

end

/-! ### Patterns -/

/-- **Copies**: the facts of the structure, the facts S x = y, and which places are values of S, are as the pattern says. -/
def CopyE (S : Ordinal.{u} → Ordinal.{u}) (P : Nam) {α : Ordinal.{u}} (x : Fin P.1.1 → Iio α) : Prop := CopyN S P x ∧ ∀ j, (∃ z, S z = x j) → ∃ i, gr P.2 i j

/-- **The level of the closed sets of S.** -/
noncomputable def rep (S : Ordinal.{u} → Ordinal.{u}) : Level.{u+1, u+1} where
  Pat := {P : Nam // GoodN P}
  code := namCode
  size P := P.1.1.1
  size_comp := letI := namCode; (Primrec.fst.comp (Primrec.fst.comp nval_primrec)).to_comp
  World := Ordinal.{u}
  Pt α := Iio α
  Copy P _ x := CopyE S P.1 x
  Emb α _ g := Scales g ∧ (∀ x : Iio α, (x : Ordinal.{u}) = 0 → (g x : Ordinal.{u}) = 0) ∧ (∀ x y : Iio α, S x = y → S (g x) = g y) ∧
    ∀ y : Iio α, (∃ z, S z = g y) → ∃ z, S z = y

/-- Isomorphic for order, `Easier`, `Tight` and S. -/
def IsoS (S : Ordinal.{u} → Ordinal.{u}) {α β : Ordinal.{u}} (A : Set (Iio α)) (B : Set (Iio β)) : Prop := ∃ f : A ≃o B,
  ((∀ x x' y y' : A, x ≤ x' → y ≤ y' → (Easier x.1 x'.1 y.1 y'.1 ↔ Easier (f x).1 (f x').1 (f y).1 (f y').1)) ∧ ∀ x y : A, x < y → (Tight x.1 y.1 ↔ Tight (f x).1 (f y).1)) ∧
    ∀ x y : A, S x.1 = y.1 ↔ S (f x).1 = (f y).1

section
variable {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {α β : Ordinal.{u}}
include hS

/-- A copy shows all facts S x = y between its points. -/
theorem copyE_iff {P : Nam} {x : Fin P.1.1 → Iio α} (h : CopyE S P x) (i j : Fin P.1.1) : S (x i) = x j ↔ gr P.2 i j := by
  refine ⟨fun e => ?_, h.1.2 i j⟩
  obtain ⟨k, hk⟩ := h.2 j ⟨_, e⟩
  have := hS.injective (e.trans (h.1.2 k j hk).symm)
  rwa [h.1.1.1.1.injective (Subtype.ext this)]

omit hS in
theorem copy_zero {P : Nam} {x : Fin P.1.1 → Iio α} (h : CopyN S P x) (i : Fin P.1.1) : (x i : Ordinal.{u}) = 0 ↔ i.val = 0 := by
  refine ⟨fun e => ?_, h.1.2 i⟩
  by_contra q
  have := h.1.1.1 (show (⟨0, Nat.zero_lt_of_lt i.2⟩ : Fin P.1.1) < i from Nat.pos_of_ne_zero q)
  have : (x ⟨0, Nat.zero_lt_of_lt i.2⟩ : Ordinal.{u}) < x i := this
  rw [e] at this; exact not_lt_zero this

theorem copyE_closed {P : Nam} (g : GoodN P) (p : 0 < P.1.1) {x : Fin P.1.1 → Iio α} (h : CopyE S P x) : ClS S (Set.range x) := by
  refine ⟨copy_cl g.1 h.1.1.1, fun z hz => ⟨⟨0, p⟩, Subtype.ext ((h.1.1.2 _ rfl).trans hz.symm)⟩, ?_⟩
  rintro z _ e ⟨j, rfl⟩
  obtain ⟨i, hi⟩ := h.2 j ⟨_, e⟩
  exact ⟨i, Subtype.ext (hS.injective ((h.1.2 i j hi).trans e.symm))⟩

/-- **The copies are exactly the finite closed sets**, and the empty set. -/
theorem rep_closed (A : Set (Iio α)) : (A.Finite ∧ (A = ∅ ∨ ClS S A)) ↔ ∃ (P : (rep S).Pat) (c : Fin ((rep S).size P) → Iio α), (rep S).Copy P α c ∧ Set.range c = A := by
  constructor
  · rintro ⟨hA, cA⟩
    have cl : Cl A ∧ (∀ x ∈ A, ∃ z ∈ A, (z : Ordinal.{u}) = 0) ∧ ∀ x y : Iio α, S x = y → y ∈ A → x ∈ A := by
      rcases cA with rfl | cA
      · exact ⟨fun x hx => absurd hx (Set.notMem_empty x), fun x hx => absurd hx (Set.notMem_empty x), fun _ y _ hy => absurd hy (Set.notMem_empty y)⟩
      · exact ⟨cA.1, fun x _ => ⟨⟨0, lt_of_le_of_lt zero_le (show (x : Ordinal.{u}) < α from x.2)⟩, cA.2.1 _ rfl, rfl⟩, cA.2.2⟩
    obtain ⟨P, (c : Fin P.1.1.1 → Iio α), hc, rfl, full⟩ := (fam_exact S).mp ⟨hA, cl.1, cl.2.1⟩
    refine ⟨P, c, ⟨hc, ?_⟩, rfl⟩
    rintro j ⟨z, e⟩
    have : z < α := lt_of_le_of_lt (hS.le_apply.trans_eq e) (show (c j : Ordinal.{u}) < α from (c j).2)
    obtain ⟨i, hi⟩ := cl.2.2 ⟨z, this⟩ (c j) e ⟨j, rfl⟩
    exact ⟨i, full i j (by rw [hi]; exact e)⟩
  · rintro ⟨P, (c : Fin P.1.1.1 → Iio α), hc, rfl⟩
    refine ⟨Set.finite_range c, ?_⟩
    rcases Nat.eq_zero_or_pos P.1.1.1 with h | h
    · left
      have : IsEmpty (Fin P.1.1.1) := by rw [h]; infer_instance
      exact Set.range_eq_empty c
    · exact Or.inr (copyE_closed hS P.2 h hc)

/-- **Two closed sets are copies of one pattern iff they are isomorphic**, also between worlds. -/
theorem rep_iso {A : Set (Iio α)} {B : Set (Iio β)} (hA : A.Finite) (cA : A = ∅ ∨ ClS S A) (cB : B = ∅ ∨ ClS S B) :
    (∃ (P : (rep S).Pat) (c : Fin ((rep S).size P) → Iio α) (d : Fin ((rep S).size P) → Iio β), (rep S).Copy P α c ∧ (rep S).Copy P β d ∧ Set.range c = A ∧ Set.range d = B) ↔ IsoS S A B := by
  constructor
  · rintro ⟨P, (c : Fin P.1.1.1 → Iio α), (d : Fin P.1.1.1 → Iio β), hc, hd, rfl, rfl⟩
    obtain ⟨f, ha, h1, h2⟩ := iso_of_copies (D := P.1.1) hc.1.1.1 hd.1.1.1
    refine ⟨f, ⟨h1, h2⟩, ?_⟩
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact ((copyE_iff hS hc i j).trans (copyE_iff hS hd i j).symm).trans (iff_of_eq (by rw [← ha i, ← ha j]; rfl))
  · rintro ⟨f, ⟨h1, h2⟩, h3⟩
    obtain ⟨P, (c : Fin P.1.1.1 → Iio α), hc, rfl⟩ := (rep_closed hS A).mp ⟨hA, cA⟩
    have hc : CopyE S P.1 c := hc
    let d : Fin P.1.1.1 → Iio β := fun i => (f ⟨c i, i, rfl⟩).1
    have rd : Set.range d = B := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩; exact (f _).2
      · intro hz
        obtain ⟨⟨_, i, rfl⟩, e⟩ := f.surjective ⟨z, hz⟩
        exact ⟨i, congrArg Subtype.val e⟩
    have cB (i : Fin P.1.1.1) : ClS S B := cB.resolve_left (Set.Nonempty.ne_empty (rd ▸ ⟨_, i, rfl⟩))
    have md : StrictMono d := fun i j l => f.strictMono (show (⟨c i, i, rfl⟩ : Set.range c) < ⟨c j, j, rfl⟩ from hc.1.1.1.1 l)
    have hd : CopyE S P.1 d := by
      refine ⟨⟨⟨⟨md, fun i j k l h h' => ?_, fun i j l => ?_⟩, fun i hi => ?_⟩, fun i j r => ?_⟩, ?_⟩
      · exact (hc.1.1.1.2.1 i j k l h h').trans (h1 ⟨c i, i, rfl⟩ ⟨c j, j, rfl⟩ ⟨c k, k, rfl⟩ ⟨c l, l, rfl⟩ (hc.1.1.1.1.monotone h) (hc.1.1.1.1.monotone h'))
      · exact (hc.1.1.1.2.2 i j l).trans (h2 ⟨c i, i, rfl⟩ ⟨c j, j, rfl⟩ (hc.1.1.1.1 l))
      · have p : (0 : Ordinal.{u}) < β := lt_of_le_of_lt zero_le (show (d i : Ordinal.{u}) < β from (d i).2)
        obtain ⟨k, hk⟩ := rd.symm.subset ((cB i).2.1 ⟨0, p⟩ rfl)
        have : d i ≤ d k := md.monotone (show i.val ≤ k.val by omega)
        rw [hk] at this
        exact le_antisymm this zero_le
      · exact (h3 ⟨c i, i, rfl⟩ ⟨c j, j, rfl⟩).mp (hc.1.2 i j r)
      · rintro j ⟨z, e⟩
        have : z < β := lt_of_le_of_lt (hS.le_apply.trans_eq e) (show (d j : Ordinal.{u}) < β from (d j).2)
        obtain ⟨i, hi⟩ := rd.symm.subset ((cB j).2.2 ⟨z, this⟩ (d j) e (rd.subset ⟨j, rfl⟩))
        refine ⟨i, (copyE_iff hS hc i j).mp ((h3 ⟨c i, i, rfl⟩ ⟨c j, j, rfl⟩).mpr ?_)⟩
        change S (d i) = d j
        rw [hi]; exact e
    exact ⟨P, c, d, hc, hd, rfl, rd⟩

/-- **The pattern determines what its copies look like.** -/
theorem copyE_same {P Q : Nam} {c : Fin P.1.1 → Iio α} {y : Fin P.1.1 → Iio β} (hc : CopyE S P c) (hy : CopyE S P y) (s : Fin Q.1.1 → Fin P.1.1) (h : CopyE S Q (c ∘ s)) : CopyE S Q (y ∘ s) := by
  refine ⟨⟨⟨copy_same hc.1.1.1 hy.1.1.1 s h.1.1.1, fun i hi => (copy_zero hy.1 _).mpr ((copy_zero hc.1 _).mp (h.1.1.2 i hi))⟩, fun i j r => ?_⟩, fun j e => ?_⟩
  · exact (copyE_iff hS hy _ _).mpr ((copyE_iff hS hc _ _).mp (h.1.2 i j r))
  · obtain ⟨k, hk⟩ := hy.2 _ e
    exact h.2 j ⟨_, hc.1.2 _ _ hk⟩

theorem rep_same {P : (rep S).Pat} {c : Fin ((rep S).size P) → Iio α} {y : Fin ((rep S).size P) → Iio β} (hc : (rep S).Copy P α c) (hy : (rep S).Copy P β y) :
    (rep S).Same (w := α) (w' := β) c y := fun _ s => ⟨copyE_same hS hc hy s, copyE_same hS hy hc s⟩

/-- Every finite tuple lies in a copy that does not go above it. -/
theorem hull_copyE {m : ℕ} (hm : 0 < m) (ρ : Fin m → Iio α) : ∃ (P : (rep S).Pat) (c : Fin ((rep S).size P) → Iio α) (s : Fin m → Fin ((rep S).size P)), (rep S).Copy P α c ∧ ρ = c ∘ s ∧ ∀ i, ∃ j, c i ≤ ρ j := by
  obtain ⟨A, fA, cA, sub, -, low⟩ := exists_hullE hS (Set.finite_range ρ)
  obtain ⟨P, c, hc, rfl⟩ := (rep_closed hS A).mp ⟨fA, Or.inr cA⟩
  choose s hs using fun i => sub ⟨i, rfl⟩
  refine ⟨P, c, s, hc, funext fun i => (hs i).symm, fun i => ?_⟩
  rcases low (c i) ⟨i, rfl⟩ with h | ⟨_, ⟨j, rfl⟩, h⟩
  · exact ⟨⟨0, hm⟩, by rw [← Subtype.coe_le_coe, h]; exact zero_le⟩
  · exact ⟨j, h⟩

/-- **`Lies` holds**: every finite set lies in a copy, and the pattern determines what its copies look like. -/
theorem rep_lies : (rep S).Lies := by
  intro (w : Ordinal.{u}) n (x : Fin n → Iio w) hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨P, c, hc, -⟩ := (rep_closed hS (∅ : Set (Iio w))).mp ⟨Set.finite_empty, Or.inl rfl⟩
    exact ⟨P, c, Fin.elim0, hc, funext fun i => i.elim0, fun _ _ hy => rep_same hS hc hy⟩
  · obtain ⟨P, c, s, hc, e, -⟩ := hull_copyE hS hn x
    exact ⟨P, c, s, hc, e, fun _ _ hy => rep_same hS hc hy⟩

/-- **`Types` for closed sets**: every nonempty finite closed set is a copy of a pattern with as many points, and the pattern determines what its copies look like. -/
theorem rep_types_closed (n : ℕ) (x : Fin n → Iio α) (hx : StrictMono x) (cx : ClS S (Set.range x)) : ∃ (P : (rep S).Pat) (e : (rep S).size P = n), (rep S).Copy P α (x ∘ Fin.cast e) ∧
    ∀ (β : Ordinal.{u}) (y : Fin ((rep S).size P) → Iio β), (rep S).Copy P β y → (rep S).Same (w := α) (w' := β) (x ∘ Fin.cast e) y := by
  obtain ⟨P, (c : Fin P.1.1.1 → Iio α), hc, e⟩ := (rep_closed hS _).mp ⟨Set.finite_range x, Or.inr cx⟩
  have hc : CopyE S P.1 c := hc
  have en : P.1.1.1 = n := by
    have h1 := Nat.card_range_of_injective hc.1.1.1.1.injective
    have h2 := Nat.card_range_of_injective hx.injective
    rw [show Set.range c = Set.range x from e] at h1; simpa using h1.symm.trans h2
  obtain ⟨⟨⟨m, d⟩, l⟩, g⟩ := P
  obtain rfl : m = n := en
  obtain rfl : c = x := (hc.1.1.1.1.range_inj hx).mp e
  exact ⟨_, rfl, hc, fun β y hy => rep_same hS hc hy⟩

/-! ### Embeddings -/

/-- **The maps that keep the copies are the embeddings.** -/
theorem rep_recover (α β : Ordinal.{u}) : (rep S).Recover α β := by
  intro (g : Iio α → Iio β)
  constructor
  · intro H
    refine ⟨(scales_iff g).mpr fun D G c hc => ?_, fun x hx => ?_, fun x y e => ?_, fun y e => ?_⟩
    · rcases Nat.eq_zero_or_pos D.1 with h0 | hp
      · obtain ⟨n, d⟩ := D; obtain rfl : n = 0 := h0
        exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      · obtain ⟨P, d, s, hd, rfl, -⟩ := hull_copyE hS hp c
        exact copy_same (D := P.1.1) hd.1.1.1 (H P d hd).1.1.1 s hc
    · obtain ⟨P, (d : Fin P.1.1.1 → Iio α), s, hd, e, -⟩ := hull_copyE hS (m := 1) (by omega) fun _ => x
      have hd : CopyE S P.1 d := hd
      have ex : x = d (s 0) := congrFun e 0
      subst ex
      have := H P d hd
      exact this.1.1.2 _ ((copy_zero hd.1 _).mp hx)
    · obtain ⟨P, (d : Fin P.1.1.1 → Iio α), s, hd, q, -⟩ := hull_copyE hS (m := 2) (by omega) ![x, y]
      have hd : CopyE S P.1 d := hd
      have ex : x = d (s 0) := congrFun q 0
      have ey : y = d (s 1) := congrFun q 1
      subst ex ey
      exact (H P d hd).1.2 _ _ ((copyE_iff hS hd _ _).mp e)
    · obtain ⟨P, (d : Fin P.1.1.1 → Iio α), s, hd, q, -⟩ := hull_copyE hS (m := 1) (by omega) fun _ => y
      have hd : CopyE S P.1 d := hd
      have ex : y = d (s 0) := congrFun q 0
      subst ex
      obtain ⟨i, hi⟩ := (H P d hd).2 _ e
      exact ⟨_, hd.1.2 _ _ hi⟩
  · rintro ⟨h1, h2, h3, h4⟩ P (c : Fin P.1.1.1 → Iio α) hc
    have hc : CopyE S P.1 c := hc
    refine ⟨⟨⟨scales_copy h1 P.2.1 hc.1.1.1, fun i hi => h2 _ (hc.1.1.2 i hi)⟩, fun i j r => h3 _ _ (hc.1.2 i j r)⟩, fun j e => hc.2 j (h4 _ e)⟩

/-- **Embeddings take closed sets to isomorphic closed sets.** -/
theorem emb_closed {g : Iio α → Iio β} (hg : (rep S).Emb α β g) {A : Set (Iio α)} (fA : A.Finite) (cA : ClS S A) : (A.Nonempty → ClS S (g '' A)) ∧ IsoS S A (g '' A) := by
  obtain ⟨P, (c : Fin P.1.1.1 → Iio α), hc, rfl⟩ := (rep_closed hS A).mp ⟨fA, Or.inr cA⟩
  have hd : CopyE S P.1 (g ∘ c) := (rep_recover hS α β g).mpr hg P c hc
  rw [← Set.range_comp]
  exact ⟨fun ⟨_, i, _⟩ => copyE_closed hS P.2 (Nat.zero_lt_of_lt i.2) hd, (rep_iso hS fA (Or.inr cA) ((rep_closed hS _).mpr ⟨P, g ∘ c, hd, rfl⟩).2).mp ⟨P, c, g ∘ c, hc, hd, rfl, rfl⟩⟩

omit hS in
theorem rep_common : (rep S).Common := by
  intro (w : Ordinal.{u}) (w' : Ordinal.{u})
  have up {α β : Ordinal.{u}} (h : α ≤ β) : (rep S).Emb α β fun x : Iio α => (⟨x, lt_of_lt_of_le x.2 h⟩ : Iio β) := ⟨scales_incl h, fun _ h => h, fun _ _ h => h, fun _ h => h⟩
  exact ⟨(max w w' : Ordinal.{u}), fun x : Iio w => (⟨x, lt_of_lt_of_le x.2 (le_max_left w w')⟩ : Iio (max w w')), fun x : Iio w' => (⟨x, lt_of_lt_of_le x.2 (le_max_right w w')⟩ : Iio (max w w')),
    up (le_max_left w w'), up (le_max_right w w')⟩

/-! ### Conditions on single patterns -/

omit hS in
/-- **Finitely many kinds for each size.** -/
theorem rep_few : (rep S).Few := by
  classical
  intro n
  refine (((fam_few S n).prod (Set.finite_univ (α := Set (Fin n)))).image fun q (α : Ordinal.{u}) =>
    {c : Fin n → Iio α | c ∈ q.1 α ∧ ∀ j, (∃ z, S z = c j) → j ∈ q.2}).subset ?_
  rintro C ⟨P, e, rfl⟩
  obtain ⟨⟨⟨m, d⟩, l⟩, hP⟩ := P
  obtain rfl : m = n := e
  exact ⟨(fun α : Ordinal.{u} => {c | (fam S).Copy (⟨((m, d), l), hP⟩ : (fam S).Pat) α (c ∘ Fin.cast rfl)}, {j | ∃ i, gr l i j}), ⟨⟨⟨((m, d), l), hP⟩, rfl, rfl⟩, trivial⟩, rfl⟩

omit hS in
/-- `Types` for all finite sets fails: a closed set contains 0. -/
theorem rep_not_types : ¬ (rep S).Types := by
  intro h
  obtain ⟨P, e, hp, -⟩ := h (2 : Ordinal.{u}) 1 (fun _ => (⟨1, Set.mem_Iio.mpr one_lt_two⟩ : Iio (2 : Ordinal.{u}))) (by omega) (Subsingleton.strictMono _)
  exact one_ne_zero (hp.1.1.2 ⟨0, by have : P.1.1.1 = 1 := e; omega⟩ rfl)

theorem rep_not_omit : ¬ (rep S).Omit := by
  intro h
  obtain ⟨P, (c : Fin P.1.1.1 → Iio (2 : Ordinal.{u})), s, hc, e, -⟩ := hull_copyE hS (m := 1) (by omega) fun _ => (⟨1, Set.mem_Iio.mpr one_lt_two⟩ : Iio (2 : Ordinal.{u}))
  obtain ⟨Q, q, H⟩ := h P 1 s (by omega) (Subsingleton.strictMono _)
  have := (H _ c hc).1.1.2 ⟨0, by have : Q.1.1.1 = 1 := q; omega⟩ rfl
  have e0 : (c (s 0) : Ordinal.{u}) = 0 := this
  rw [← show _ = c (s 0) from congrFun e 0] at e0
  exact one_ne_zero e0

/-! ### Agreement -/

omit hS in
theorem copyE_up {P : Nam} (g : Good P.1) {x : Fin P.1.1 → Iio α} {y : Fin P.1.1 → Iio β} (e : ∀ i, (x i : Ordinal.{u}) = y i) (h : CopyE S P x) : CopyE S P y :=
  ⟨copyN_up S g e h.1, fun j hj => h.2 j (by rw [e]; exact hj)⟩

omit hS in
theorem leastE_up {P : (rep S).Pat} {c : Fin ((rep S).size P) → Iio α} {d : Fin ((rep S).size P) → Iio β}
    (hc : (rep S).LeastCopy P α c) (hd : (rep S).LeastCopy P β d) (i) : (c i : Ordinal.{u}) = d i := by
  have key {α β : Ordinal.{u}} {c : Fin ((rep S).size P) → Iio α} {d : Fin ((rep S).size P) → Iio β}
      (hc : (rep S).LeastCopy P α c) (hd : (rep S).LeastCopy P β d) (l : α ≤ β) (i) : (c i : Ordinal.{u}) = d i := by
    have a : CopyE S P.1 fun i => (⟨c i, lt_of_lt_of_le (iio_lt (α := α) (c i)) l⟩ : Iio β) := copyE_up (x := c) P.2.1 (fun _ => rfl) hc.1
    have b (i) : (d i : Ordinal.{u}) ≤ c i := hd.2 _ a i
    have : CopyE S P.1 fun i => (⟨d i, (b i).trans_lt (iio_lt (α := α) (c i))⟩ : Iio α) := copyE_up (x := d) P.2.1 (fun _ => rfl) hd.1
    exact le_antisymm (hc.2 _ this i) (b i)
  rcases le_total α β with l | l
  exacts [key hc hd l i, (key hd hc l i).symm]

omit hS in
/-- **All worlds agree iff there are least copies.** -/
theorem rep_agree_iff : (∀ α β, (rep S).Agree α β) ↔ ∀ α, (rep S).Least α := by
  constructor
  · intro H α; exact (Level.agree_self α).mp (H α α)
  · intro H (α : Ordinal.{u}) (β : Ordinal.{u}) P Q hP hP' hQ hQ'
    obtain ⟨c, hc⟩ := H α P hP
    obtain ⟨d, hd⟩ := H α Q hQ
    obtain ⟨c', hc'⟩ := H β P hP'
    obtain ⟨d', hd'⟩ := H β Q hQ'
    refine ⟨c, d, c', d', hc, hd, hc', hd', fun i j => ?_⟩
    have k (a b : Iio α) (a' b' : Iio β) (h : (a : Ordinal.{u}) = a') (h' : (b : Ordinal.{u}) = b') : a ≤ b ↔ a' ≤ b' := by
      rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, h, h']
    exact k _ _ _ _ (leastE_up (α := α) (β := β) hc hc' i) (leastE_up (α := α) (β := β) hd hd' j)

end

end LogicUnity.CrossRepo.MainBenchMrp
