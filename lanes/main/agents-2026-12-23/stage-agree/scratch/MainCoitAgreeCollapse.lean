import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeTail

/-!
# Closed parts of the hierarchy and their collapse

A is a well-order of type δ, with the hierarchy a ↦ T_N(a) and the predicate T_N(a) ∈ N, where N depends on parts below κ only (`Loc`). `Sk Z`: the part Z ⊆ A contains witnesses
for all bounded formulas with parameters in Z.

`collapse`: Z ⊇ κ is closed, N' depends on parts below κ only, and the predicate of z ∈ Z is given by N' and the collapsed set. **Then Z collapses to an initial part of the
hierarchy of N'.** No definability of the hierarchy is needed, only the rule with bounded quantifiers.

`small_number`: **each T_N(a) has the same part below κ as some T_N(o) with o < κ⁺.** (The collapse of a closed part of size κ.)

`two_maps`: A and B are mapped into one hierarchy T_M over the ordinals by maps j and j' that preserve bounded formulas and do not move the elements of κ. **Then T_N(o) = T_N'(o)
and T_N(o) ∈ N ↔ T_N'(o) ∈ N' for all o below the order type of {a : j(a) ∈ ran j'}.** The set of these a is closed since least witnesses are the same on both sides.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-- N depends on the parts below κ only. -/
def Loc (κ : Ordinal.{u}) (N : Set (Set Ordinal.{u})) : Prop := ∀ X Y : Set Ordinal.{u}, (∀ o < κ, o ∈ X ↔ o ∈ Y) → (X ∈ N ↔ Y ∈ N)

theorem lift_loc {A : Type u} [LinearOrder A] [WellFoundedLT A] (c : A) (U : Set (Set Ordinal.{u})) : Loc (place c) (lift c U) := fun X Y h => by
  have : X ∩ Iio (place c) = Y ∩ Iio (place c) := by
    ext o; exact ⟨fun k => ⟨(h o k.2).mp k.1, k.2⟩, fun k => ⟨(h o k.2).mpr k.1, k.2⟩⟩
  change _ ∈ U ↔ _ ∈ U; rw [this]

/-! ### Closed parts -/

section Closed
variable {A : Type u} [LinearOrder A] (C : A → A → Prop) (P : A → Prop)

/-- Z contains witnesses for bounded formulas. -/
def Sk (Z : Set A) : Prop := ∀ (n : ℕ) (φ : Lset.BoundedFormula Empty (n+1)), Bdd φ → ∀ (i : Fin n) (v : Fin n → A), (∀ k, v k ∈ Z) →
  (∃ x < v i, Sat C P φ (Fin.snoc v x)) → ∃ x ∈ Z, x < v i ∧ Sat C P φ (Fin.snoc v x)

variable {C P}

theorem sk_sat {Z : Set A} (h : Sk C P Z) {n : ℕ} {φ : Lset.BoundedFormula Empty n} (hφ : Bdd φ) :
    ∀ v : Fin n → Z, Sat (A := Z) (fun x y => C x.1 y.1) (fun x => P x.1) φ v ↔ Sat C P φ fun k => (v k).1 := by
  induction hφ with
  | bot => intro v; exact Iff.rfl
  | eq i j => intro v; exact Subtype.ext_iff
  | lt i j => intro v; exact Iff.rfl
  | mem i j => intro v; exact Iff.rfl
  | big i => intro v; exact Iff.rfl
  | imp _ _ h h' => intro v; exact imp_congr (h v) (h' v)
  | @all n j φ hb ih =>
    intro v
    have e (x : Z) : (fun k => ((Fin.snoc v x : Fin (n+1) → Z) k).1) = (Fin.snoc (fun k => (v k).1) x.1 : Fin (n+1) → A) := by
      funext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
    simp only [sat_all, sat_imp, sat_lt, Fin.snoc_last, Fin.snoc_castSucc, ih, e]
    constructor
    · intro a
      by_contra k
      push Not at k
      obtain ⟨x, h1, h2⟩ := h n (notF φ) hb.not j (fun k => (v k).1) (fun k => (v k).2) k
      exact h2.2 (a ⟨x, h1⟩ h2.1)
    · exact fun a x hx => a x.1 hx

/-- ψ says what φ says after a renaming of the variables. -/
def Ren {n m : ℕ} (φ : Lset.BoundedFormula Empty n) (ρ : Fin n → Fin m) (ψ : Lset.BoundedFormula Empty m) : Prop :=
  ∀ {B : Type v} [LinearOrder B] (C : B → B → Prop) (P : B → Prop) (v : Fin m → B), Sat C P ψ v ↔ Sat C P φ (v ∘ ρ)

theorem Ren.all {n m : ℕ} {φ : Lset.BoundedFormula Empty (n+1)} {ρ : Fin n → Fin m} {ψ : Lset.BoundedFormula Empty (m+1)} (j : Fin n)
    (h : Ren.{v} φ (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) : Fin (n+1) → Fin (m+1)) ψ) :
    Ren.{v} (.all (.imp (ltF (Fin.last n) j.castSucc) φ)) ρ (.all (.imp (ltF (Fin.last m) (ρ j).castSucc) ψ)) := fun C P v => by
  have h (w) := h C P w
  simp only [sat_all, sat_imp, sat_lt, Fin.snoc_last, Fin.snoc_castSucc, h]
  refine forall_congr' fun x => imp_congr_right fun _ => iff_of_eq (congrArg _ ?_)
  funext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp

/-- Renaming of variables. -/
theorem bdd_rename {n : ℕ} {φ : Lset.BoundedFormula Empty n} (h : Bdd φ) : ∀ {m : ℕ} (ρ : Fin n → Fin m), ∃ ψ : Lset.BoundedFormula Empty m, Bdd ψ ∧
    Ren.{v} φ ρ ψ ∧ Ren.{w} φ ρ ψ := by
  induction h with
  | bot => exact fun ρ => ⟨_, .bot, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | eq i j => exact fun ρ => ⟨_, .eq (ρ i) (ρ j), fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | lt i j => exact fun ρ => ⟨_, .lt (ρ i) (ρ j), fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | mem i j => exact fun ρ => ⟨_, .mem (ρ i) (ρ j), fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | big i => exact fun ρ => ⟨_, .big (ρ i), fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | imp _ _ h h' =>
    intro m ρ
    obtain ⟨ψ, h1, h2, h3⟩ := h ρ; obtain ⟨ψ', h1', h2', h3'⟩ := h' ρ
    exact ⟨_, .imp h1 h1', fun C P v => imp_congr (h2 C P v) (h2' C P v), fun C P v => imp_congr (h3 C P v) (h3' C P v)⟩
  | @all n j φ hb ih =>
    intro m ρ
    obtain ⟨ψ, h1, h2, h3⟩ := ih (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) : Fin (n+1) → Fin (m+1))
    exact ⟨_, .all (ρ j) h1, Ren.all j h2, Ren.all j h3⟩

/-- ψ says that the last variable is the least witness of φ. -/
def Lst {n : ℕ} (φ ψ : Lset.BoundedFormula Empty (n+1)) : Prop := ∀ {B : Type v} [LinearOrder B] (C : B → B → Prop) (P : B → Prop) (v : Fin n → B) (x : B),
  Sat C P ψ (Fin.snoc v x) ↔ Sat C P φ (Fin.snoc v x) ∧ ∀ y < x, ¬ Sat C P φ (Fin.snoc v y)

theorem Ren.least {n : ℕ} {φ : Lset.BoundedFormula Empty (n+1)} {ψ : Lset.BoundedFormula Empty (n+2)}
    (h : Ren.{v} φ (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2)) ψ) :
    Lst.{v} φ (andF φ (.all (.imp (ltF (Fin.last (n+1)) (Fin.last n).castSucc) (notF ψ)))) := fun C P v x => by
  have h (w) := h C P w
  rw [sat_andF]
  refine and_congr_right fun _ => ?_
  simp only [sat_all, sat_imp, sat_lt, Fin.snoc_last, Fin.snoc_castSucc, sat_notF, h]
  refine forall_congr' fun y => imp_congr_right fun _ => not_congr (iff_of_eq (congrArg _ ?_))
  funext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp

/-- **Least witnesses.** -/
theorem bdd_least {n : ℕ} {φ : Lset.BoundedFormula Empty (n+1)} (h : Bdd φ) : ∃ ψ : Lset.BoundedFormula Empty (n+1), Bdd ψ ∧ Lst.{v} φ ψ ∧ Lst.{w} φ ψ := by
  obtain ⟨ψ, h1, h2, h3⟩ := bdd_rename.{v, w} h (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))
  exact ⟨_, h.and (.all (Fin.last n) h1.not), h2.least, h3.least⟩

theorem lset_card : Lset.card ≤ ℵ₀ := by
  have : Countable (Σ n, Sym n) := by
    refine Function.Injective.countable (f := fun x : Σ n, Sym n => (match x with | ⟨_, .lt⟩ => 0 | ⟨_, .mem⟩ => 1 | ⟨_, .big⟩ => 2 : ℕ)) ?_
    rintro ⟨_, _ | _ | _⟩ ⟨_, _ | _ | _⟩ h <;> simp_all
  have h1 : Countable (Σ n, Lset.Relations n) := this
  have h2 : IsEmpty (Σ n, Lset.Functions n) := ⟨fun x => (show Empty from x.2).elim⟩
  have : Countable Lset.Symbols := inferInstanceAs (Countable (_ ⊕ _))
  exact Cardinal.mk_le_aleph0

/-- **Closed parts of a given size.** -/
theorem exists_sk (S : Set A) (μ : Cardinal.{u}) (h1 : ℵ₀ ≤ μ) (h2 : #S ≤ μ) (h3 : μ ≤ #A) : ∃ Z, S ⊆ Z ∧ #Z = μ ∧ Sk C P Z := by
  letI := str C P
  obtain ⟨Z, k1, k2⟩ := Language.exists_elementarySubstructure_card_eq Lset S μ h1 (by simpa using h2)
    (by have := Cardinal.lift_le.{u}.mpr lset_card; simp only [lift_aleph0] at this; simpa using this.trans h1) (by simpa using h3)
  refine ⟨Z, k1, by simpa using k2, fun n φ _ i v hv ex => ?_⟩
  let w : Fin n → Z := fun k => ⟨v k, hv k⟩
  have a : (exB i fun _ => φ).Realize default (Subtype.val ∘ w) := (sat_exB C P v i fun _ => φ).mpr ex
  have b := (Z.subtype.map_boundedFormula (exB i fun _ => φ) default w)
  have b : (exB i fun _ => φ).Realize default (Subtype.val ∘ w) ↔ (exB i fun _ => φ).Realize default w := by
    rw [← b]; exact iff_of_eq (congrArg (fun z => (exB i fun _ => φ).Realize z _) (Subsingleton.elim _ _))
  have d : ∃ x : Z, x.1 < v i ∧ φ.Realize default (Fin.snoc w x) := by
    by_contra k
    refine b.mp a fun x hx no => k ⟨x, ?_, no⟩
    have hx : (Fin.snoc w x : Fin (n+1) → Z) (Fin.last n) < (Fin.snoc w x : Fin (n+1) → Z) i.castSucc := hx
    rwa [Fin.snoc_last, Fin.snoc_castSucc] at hx
  obtain ⟨x, h4, h5⟩ := d
  refine ⟨x, x.2, h4, ?_⟩
  have g := (Z.subtype.map_boundedFormula φ default (Fin.snoc w x)).mpr h5
  have e : Z.subtype ∘ (Fin.snoc w x : Fin (n+1) → Z) = (Fin.snoc v x.1 : Fin (n+1) → A) := by
    funext k; refine Fin.lastCases ?_ (fun j => ?_) k
    · simp
    · simp [w]
  rw [e] at g
  exact (iff_of_eq (congrArg (fun z => φ.Realize z _) (Subsingleton.elim _ _))).mp g

end Closed

/-! ### The collapse -/

section Collapse
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] (N : Set (Set Ordinal.{u}))

/-- The hierarchy on A. -/
def hC (a b : A) : Prop := place a ∈ T N (place b)
def hP (a : A) : Prop := T N (place a) ∈ N

theorem place_mono : StrictMono (place (A := A)) := fun _ _ h => place_lt.mpr h
theorem place_init (a : A) (o : Ordinal.{u}) (h : o < place a) : ∃ b : A, o = place b := (place_onto (h.trans (typein_lt_type _ a))).imp fun _ h => h.symm

/-- Bounded formulas have the same truth on A and on the ordinals. -/
theorem sat_ord {n : ℕ} {φ : Lset.BoundedFormula Empty n} (h : Bdd φ) (v : Fin n → A) :
    Sat (hC N) (hP N) φ v ↔ Sat (A := Ordinal.{u}) (fun x y => x ∈ T N y) (fun x => T N x ∈ N) φ (place ∘ v) :=
  bdd_initial (C := hC N) (P := hP N) (C' := fun x y => x ∈ T N y) (P' := fun x => T N x ∈ N) place_mono place_init (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) h v

theorem hC_obeys : Obeys (A := A) (hC N) (hP N) pairRule :=
  (obeys_iff _ _ _).mpr fun v => (sat_ord N (rule_bdd _) v).mpr ((obeys_iff _ _ _).mp (hier_obeys pairRule N) _)

variable {N} {Z : Set A} (hZ : Sk (hC N) (hP N) Z)

/-- The collapsed set of z. -/
def cs (N : Set (Set Ordinal.{u})) (z : Z) : Set Ordinal.{u} := place '' {a : Z | hC N a.1 z.1}

include hZ in
/-- **The collapse lemma.** -/
theorem collapse {N' : Set (Set Ordinal.{u})} (h : ∀ z : Z, T N (place z.1) ∈ N ↔ cs N z ∈ N') (z : Z) : cs N z = T N' (place z) := by
  have o : Obeys (A := Z) (fun x y => hC N x.1 y.1) (fun x => hP N x.1) pairRule :=
    (obeys_iff _ _ _).mpr fun v => (sk_sat hZ (rule_bdd _) v).mpr ((obeys_iff _ _ _).mp (hC_obeys N) _)
  exact level o h z

variable {κ : Ordinal.{u}} (hκ : ∀ a : A, place a < κ → a ∈ Z) (κA : κ ≤ typeLT A)
include hκ

/-- The elements of κ do not move. -/
theorem place_low (a : A) (h : place a < κ) : place (⟨a, hκ a h⟩ : Z) = place a := by
  have : ∀ o, ∀ a : A, (h : place a < κ) → place a = o → place (⟨a, hκ a h⟩ : Z) = o := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
    rintro a h rfl
    refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)
    · obtain ⟨z, hz⟩ := place_onto (A := Z) (l.trans (typein_lt_type _ _))
      have zl : z < ⟨a, hκ a h⟩ := place_lt.mp (hz.trans_lt l)
      have zl' : place z.1 < place a := place_lt.mpr zl
      exact absurd (hz.symm.trans (ih _ zl' z.1 (zl'.trans h) rfl)) zl'.ne'
    · obtain ⟨b, hb⟩ := place_onto (A := A) (l.trans (typein_lt_type _ a))
      have bl : place b < place a := hb.trans_lt l
      have := ih _ bl b (bl.trans h) rfl
      have k : place (⟨b, hκ b (bl.trans h)⟩ : Z) < place (⟨a, hκ a h⟩ : Z) := place_lt.mpr (show b < a from place_lt.mp bl)
      rw [this, hb] at k; exact lt_irrefl _ k
  exact this _ a h rfl

include κA in
/-- The parts below κ do not change. -/
theorem cs_low (z : Z) (o : Ordinal.{u}) (ho : o < κ) : o ∈ cs N z ↔ o ∈ T N (place z.1) := by
  obtain ⟨a, rfl⟩ := place_onto (ho.trans_le κA)
  have e := place_low hκ a ho
  constructor
  · rintro ⟨b, hb, k⟩
    have : b = ⟨a, hκ a ho⟩ := place_inj (k.trans e.symm)
    rw [this] at hb; exact hb
  · exact fun h => ⟨⟨a, hκ a ho⟩, h, e⟩

include hZ κA in
/-- The case N' = N. -/
theorem collapse_self (l : Loc κ N) (z : Z) : cs N z = T N (place z) :=
  collapse hZ (fun z => l _ _ fun o ho => (cs_low hκ κA z o ho).symm) z

end Collapse

/-- **A number below κ⁺.** -/
theorem small_number {A : Type u} [LinearOrder A] [WellFoundedLT A] {N : Set (Set Ordinal.{u})} (c : A) (inf : ℵ₀ ≤ #(Iio c)) (l : Loc (place c) N) (a : A) :
    ∃ o < (Order.succ #(Iio c)).ord, ∀ x < place c, x ∈ T N o ↔ x ∈ T N (place a) := by
  obtain ⟨Z, h1, h2, h3⟩ := exists_sk (C := hC N) (P := hP N) (insert a (Iio c)) _ inf (mk_insert_le.trans (add_one_eq inf).le) (mk_set_le _)
  have hκ (b : A) (hb : place b < place c) : b ∈ Z := h1 (mem_insert_of_mem _ (place_lt.mp hb))
  have κA : place c ≤ typeLT A := (typein_lt_type _ c).le
  let z : Z := ⟨a, h1 (mem_insert _ _)⟩
  refine ⟨place z, ?_, fun x hx => ?_⟩
  · rw [lt_ord, Order.lt_succ_iff, ← h2]
    exact (Ordinal.card_le_card (typein_lt_type _ z).le).trans_eq (card_type _)
  · rw [← collapse_self h3 hκ κA l z, cs_low hκ κA z x hx]

/-! ### Two maps into one hierarchy -/

section Two
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {N : Set (Set Ordinal.{u})} {B : Type u} [LinearOrder B] [WellFoundedLT B] {N' : Set (Set Ordinal.{u})}

/-- j is a strictly increasing map into the hierarchy of M that preserves bounded formulas. -/
structure Into (N M : Set (Set Ordinal.{u})) (j : A → Ordinal.{u}) : Prop where
  mono : StrictMono j
  sat : ∀ {n : ℕ} {φ : Lset.BoundedFormula Empty n}, Bdd φ → ∀ v : Fin n → A,
    Sat (hC N) (hP N) φ v ↔ Sat (A := Ordinal.{u}) (fun x y => x ∈ T M y) (fun x => T M x ∈ M) φ (j ∘ v)

/-- The common part. -/
def cmn (j : A → Ordinal.{u}) (j' : B → Ordinal.{u}) : Set A := {a | ∃ b, j' b = j a}

variable {M : Set (Set Ordinal.{u})} {j : A → Ordinal.{u}} {j' : B → Ordinal.{u}} (hj : Into N M j) (hj' : Into N' M j')
include hj hj'

/-- **The common part is closed.** -/
theorem cmn_sk : Sk (hC N) (hP N) (cmn j j') := by
  intro n φ hφ i v hv ⟨x, hx, hs⟩
  choose w hw using hv
  have ew : j' ∘ w = j ∘ v := funext hw
  obtain ⟨ψ, h1, h2, h2'⟩ := bdd_least.{u, u+1} hφ
  -- the least witness in A
  obtain ⟨x₀, ⟨k1, k2⟩, k3⟩ := (wellFounded_lt (α := A)).has_min {x | x < v i ∧ Sat (hC N) (hP N) φ (Fin.snoc v x)} ⟨x, hx, hs⟩
  have m0 : Sat (hC N) (hP N) ψ (Fin.snoc v x₀) := (h2 _ _ _ _).mpr ⟨k2, fun y hy no => k3 y ⟨hy.trans k1, no⟩ hy⟩
  have o0 := (hj.sat h1 _).mp m0
  rw [Fin.comp_snoc] at o0
  -- the same formula in B
  have ex : Sat (A := Ordinal.{u}) (fun x y => x ∈ T M y) (fun x => T M x ∈ M) (exB i fun _ => ψ) (j' ∘ w) := by
    rw [ew, sat_exB]; exact ⟨_, hj.mono k1, o0⟩
  have ex := (hj'.sat (Bdd.ex i (φ := fun _ => ψ) h1) w).mpr ex
  rw [sat_exB] at ex
  obtain ⟨y, hy, ys⟩ := ex
  have o1 := (hj'.sat h1 _).mp ys
  rw [Fin.comp_snoc, ew] at o1
  have o0 := (h2' _ _ _ _).mp o0
  have o1 := (h2' _ _ _ _).mp o1
  have e : j' y = j x₀ := le_antisymm (not_lt.mp fun l => o1.2 _ l o0.1) (not_lt.mp fun l => o0.2 _ l o1.1)
  exact ⟨x₀, ⟨y, e⟩, k1, k2⟩

omit hj hj' [LinearOrder B] [WellFoundedLT B] in
theorem into_mem {A : Type u} [LinearOrder A] [WellFoundedLT A] {N : Set (Set Ordinal.{u})} {j : A → Ordinal.{u}} (hj : Into N M j) (a b : A) :
    place a ∈ T N (place b) ↔ j a ∈ T M (j b) := by
  have h := hj.sat (n := 2) (.mem 0 1) ![a, b]
  rw [sat_mem, sat_mem] at h; exact h
omit hj hj' [LinearOrder B] [WellFoundedLT B] in
theorem into_big {A : Type u} [LinearOrder A] [WellFoundedLT A] {N : Set (Set Ordinal.{u})} {j : A → Ordinal.{u}} (hj : Into N M j) (a : A) :
    T N (place a) ∈ N ↔ T M (j a) ∈ M := by
  have h := hj.sat (n := 1) (.big 0) ![a]
  rw [sat_big, sat_big] at h; exact h

/-- **Two maps into one hierarchy.** -/
theorem two_maps {κ : Ordinal.{u}} (l : Loc κ N) (l' : Loc κ N') (κA : κ ≤ typeLT A) (κB : κ ≤ typeLT B)
    (low : ∀ a, place a < κ → j a = place a) (low' : ∀ b, place b < κ → j' b = place b) {o : Ordinal.{u}} (ho : o < typeLT (cmn j j')) :
    T N o = T N' o ∧ (T N o ∈ N ↔ T N' o ∈ N') := by
  have sk := cmn_sk hj hj'
  have hκ (a : A) (h : place a < κ) : a ∈ cmn j j' := by
    obtain ⟨b, hb⟩ := place_onto (A := B) (h.trans_le κB)
    exact ⟨b, by rw [low a h, low' b (hb.trans_lt h), hb]⟩
  have key (z : cmn j j') : T N (place z.1) ∈ N ↔ cs N z ∈ N' := by
    obtain ⟨b, hb⟩ := z.2
    rw [into_big hj, ← hb, ← into_big hj']
    refine l' _ _ fun o ho => ?_
    rw [cs_low hκ κA z o ho]
    obtain ⟨a, rfl⟩ := place_onto (A := A) (ho.trans_le κA)
    obtain ⟨a', ha'⟩ := place_onto (A := B) (ho.trans_le κB)
    rw [into_mem hj, ← hb, low a ho, ← ha', into_mem hj', low' a' (ha'.trans_lt ho)]
  obtain ⟨z, rfl⟩ := place_onto ho
  have e1 := collapse_self sk hκ κA l z
  have e2 := collapse sk key z
  refine ⟨e1.symm.trans e2, ?_⟩
  rw [← e2, ← key z, ← e1]
  exact l _ _ fun o ho => cs_low hκ κA z o ho

end Two
end Stg
end LogicUnity.CrossRepo.MainCoitPart
