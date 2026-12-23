import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapStage

/-!
# Recursion inside L_δ[V], and descending sequences

δ is a regular cardinal (in the universe), and V ⊆ P(κ) is any predicate.

`rec_mem`: **bounded recursion.** Q(P, g, η, z) is a bounded formula that uses only the pairs (η', w) ∈ g with η' < η. For every ξ < δ the set g ⊆ ξ × B with
(η, z) ∈ g ⟺ Q(P, g, η, z) is an element of L_δ[V].

`inner_chain`: **if a relation E ∈ L_δ[V] is not well-founded, then L_δ[V] contains a descending sequence for it.** So being well-founded is absolute for L_δ[V]. This is the place where
an outer sequence, of which nothing is known, is replaced by an inner one.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

section Sep
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A))

include hE c in
/-- Separation for one set. -/
theorem sep_lev {k : ℕ} (x : Fin k → ZFSet.{u}) (hx : ∀ i, x i ∈ Lev V (typeLT A)) {B : ZFSet.{u}} (hB : B ∈ Lev V (typeLT A))
    {R : ∀ S : Str.{u+1}, (Fin (k+1) → S.M) → Prop} (hR : Bd (k+1) R) :
    ∃ y ∈ Lev V (typeLT A), ∀ z, z ∈ y ↔ z ∈ B ∧ R (ZV V) (Fin.snoc x z : Fin (k+1) → ZFSet.{u}) := by
  obtain ⟨g, hg, kg⟩ := sfun_sep (n := 0) (c := c) hE (F := fun i _ => x i) (fun i => sfun_const₀ hE (hx i)) (B := fun _ => B) (sfun_const₀ hE hB) hR
  exact ⟨_, hg.into Fin.elim0, kg _⟩

include hE c in
/-- One set has all pairs of an element of B and an element of C. -/
theorem lev_sq {B C : ZFSet.{u}} (hB : B ∈ Lev V (typeLT A)) (hC : C ∈ Lev V (typeLT A)) : ∃ D ∈ Lev V (typeLT A), ∀ b ∈ B, ∀ x ∈ C, ZFSet.pair b x ∈ D := by
  obtain ⟨d, _, -, -, h1, -⟩ := lev_set hE ![B, C] (Fin.forall_fin_two.mpr ⟨hB, hC⟩) c
  obtain ⟨d', _, -, h2, -, -⟩ := lev_set (V := V) hE (k := 0) Fin.elim0 (fun i => i.elim0) d
  obtain ⟨e, D, hD, h3, -, k⟩ := lev_set (V := V) hE (k := 0) Fin.elim0 (fun i => i.elim0) d'
  have t := lev_transitive (V := V) (place d)
  refine ⟨D, hD, fun b hb x hx => (k _).mpr (lev_mono ?_ (lev_pair (t _ (h1 0) _ hb) (t _ (h1 1) _ hx)))⟩
  exact Order.succ_le_succ ((Order.succ_le_of_lt h2).trans h3.le)

variable {μ : Cardinal.{u}} (r : μ.IsRegular) (tA : typeLT A = μ.ord)

include r tA in
/-- Fewer than δ elements are in one level. -/
theorem small_lev {ι : Type u} (hι : #ι < μ) (y : ι → ZFSet.{u}) (hy : ∀ i, y i ∈ Lev V (typeLT A)) : ∃ d : A, ∀ i, y i ∈ Lev V (place d) := by
  have ls : Order.IsSuccLimit (typeLT A) := tA ▸ isSuccLimit_ord r.aleph0_le
  have ex (i) : ∃ b < typeLT A, y i ∈ Lev V b := by
    have := hy i
    rw [lev_limit ls] at this
    simpa only [mem_iUnion, mem_Iio, exists_prop] using this
  choose b hb kb using ex
  have : iSup b < typeLT A := by
    rw [tA] at hb ⊢
    exact Ordinal.iSup_lt_of_lt_cof (by rw [r.cof_ord]; exact hι) hb
  obtain ⟨d, hd⟩ := place_onto this
  exact ⟨d, fun i => hd ▸ lev_mono (Ordinal.le_iSup b i) (kb i)⟩

section Rec
variable (Q : ∀ S : Str.{u+1}, S.M → S.M → S.M → S.M → S.M → S.M → Prop) (P₁ P₂ P₃ B : ZFSet.{u})

/-- g is the solution on ξ. -/
def At (V : Set ZFSet.{u}) (ξ : Ordinal.{u}) (g : ZFSet.{u}) : Prop :=
  ∀ p, p ∈ g ↔ ∃ η < ξ, ∃ z ∈ B, p = ZFSet.pair η.toZFSet z ∧ Q (ZV V) P₁ P₂ P₃ g η.toZFSet z

variable {Q P₁ P₂ P₃ B}

theorem At.pair {ξ : Ordinal.{u}} {g : ZFSet.{u}} (h : At Q P₁ P₂ P₃ B V ξ g) {η : Ordinal.{u}} {z : ZFSet.{u}} :
    ZFSet.pair η.toZFSet z ∈ g ↔ η < ξ ∧ z ∈ B ∧ Q (ZV V) P₁ P₂ P₃ g η.toZFSet z := by
  rw [h]
  constructor
  · rintro ⟨η', h1, z', h2, e, h3⟩
    obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.mp e
    obtain rfl := Ordinal.toZFSet_injective e1
    exact ⟨h1, h2, h3⟩
  · exact fun ⟨h1, h2, h3⟩ => ⟨η, h1, z, h2, rfl, h3⟩

/-- Q uses only the part of g below η. -/
def Local (Q : ∀ S : Str.{u+1}, S.M → S.M → S.M → S.M → S.M → S.M → Prop) (P₁ P₂ P₃ : ZFSet.{u}) (V : Set ZFSet.{u}) : Prop :=
  ∀ (η : Ordinal.{u}) (z g g' : ZFSet.{u}), (∀ η' < η, ∀ w, ZFSet.pair η'.toZFSet w ∈ g ↔ ZFSet.pair η'.toZFSet w ∈ g') →
    Q (ZV V) P₁ P₂ P₃ g η.toZFSet z → Q (ZV V) P₁ P₂ P₃ g' η.toZFSet z

theorem At.unique (loc : Local Q P₁ P₂ P₃ V) {ξ ξ' : Ordinal.{u}} {g g' : ZFSet.{u}} (h : At Q P₁ P₂ P₃ B V ξ g) (h' : At Q P₁ P₂ P₃ B V ξ' g') :
    ∀ (η : Ordinal.{u}), η < ξ → η < ξ' → ∀ z, ZFSet.pair η.toZFSet z ∈ g ↔ ZFSet.pair η.toZFSet z ∈ g' := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro h1 h2 z
    rw [h.pair, h'.pair]
    have k (η') (l : η' < η) (w) := ih η' l (l.trans h1) (l.trans h2) w
    exact ⟨fun ⟨_, b, q⟩ => ⟨h2, b, loc _ _ _ _ k q⟩, fun ⟨_, b, q⟩ => ⟨h1, b, loc _ _ _ _ (fun a b c => (k a b c).symm) q⟩⟩

/-- `At`, as a bounded formula. -/
def AtS (Q : ∀ S : Str.{v}, S.M → S.M → S.M → S.M → S.M → S.M → Prop) (S : Str.{v}) (P₁ P₂ P₃ B ξ g : S.M) : Prop :=
  (∀ p, S.E p g → ∃ η, S.E η ξ ∧ ∃ z, S.E z B ∧ S.Pr p η z ∧ Q S P₁ P₂ P₃ g η z) ∧ ∀ η, S.E η ξ → ∀ z, S.E z B → Q S P₁ P₂ P₃ g η z → S.Vl g η z

theorem ats_iff {ξ : Ordinal.{u}} {g : ZFSet.{u}} : AtS Q (ZV V) P₁ P₂ P₃ B ξ.toZFSet g ↔ At Q P₁ P₂ P₃ B V ξ g := by
  constructor
  · rintro ⟨h1, h2⟩ p
    constructor
    · intro hp
      obtain ⟨η, hη, z, hz, e, q⟩ := h1 p hp
      obtain ⟨η, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show @Membership.mem ZFSet.{u} ZFSet.{u} _ ξ.toZFSet η from hη)
      exact ⟨η, l, z, hz, prZ.mp e, q⟩
    · rintro ⟨η, l, z, hz, rfl, q⟩
      exact vlZ.mp (h2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) z hz q)
  · intro h
    refine ⟨fun p hp => ?_, fun η hη z hz q => ?_⟩
    · obtain ⟨η, l, z, hz, e, q⟩ := (h p).mp hp
      exact ⟨η.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, z, hz, prZ.mpr e, q⟩
    · obtain ⟨η, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show @Membership.mem ZFSet.{u} ZFSet.{u} _ ξ.toZFSet η from hη)
      exact vlZ.mpr (h.pair.mpr ⟨l, hz, q⟩)

theorem bd_six {Q : ∀ S : Str.{v}, S.M → S.M → S.M → S.M → S.M → S.M → Prop} (hQ : Bd 6 fun S x => Q S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) {n : ℕ}
    {f₀ f₁ f₂ f₃ f₄ f₅ : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (h₀ : Vr n f₀) (h₁ : Vr n f₁) (h₂ : Vr n f₂) (h₃ : Vr n f₃) (h₄ : Vr n f₄) (h₅ : Vr n f₅) :
    Bd n fun S x => Q S (f₀ S x) (f₁ S x) (f₂ S x) (f₃ S x) (f₄ S x) (f₅ S x) :=
  hQ.sub (f := ![f₀, f₁, f₂, f₃, f₄, f₅]) (by intro i; fin_cases i <;> assumption)

/-- The formula that defines the solution on ξ from the earlier ones. -/
theorem bd_step {Q : ∀ S : Str.{v}, S.M → S.M → S.M → S.M → S.M → S.M → Prop} (hQ : Bd 6 fun S x => Q S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    Bd 7 fun S x => ∃ η, S.E η (x 5) ∧ ∃ z, S.E z (x 3) ∧ S.Pr (x 6) η z ∧ ∃ g, S.E g (x 4) ∧ AtS Q S (x 0) (x 1) (x 2) (x 3) η g ∧ Q S (x 0) (x 1) (x 2) g η z := by
  refine Bd.ex ⟨5, fun _ _ => rfl⟩ (Bd.ex ⟨3, fun _ _ => rfl⟩ (Bd.and (bd_pr ⟨6, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩) (Bd.ex ⟨4, fun _ _ => rfl⟩ (Bd.and ?_
    (bd_six hQ ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨9, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩)))))
  exact Bd.and (Bd.all ⟨9, fun _ _ => rfl⟩ (Bd.ex ⟨7, fun _ _ => rfl⟩ (Bd.ex ⟨3, fun _ _ => rfl⟩ (Bd.and (bd_pr ⟨10, fun _ _ => rfl⟩ ⟨11, fun _ _ => rfl⟩ ⟨12, fun _ _ => rfl⟩)
      (bd_six hQ ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨9, fun _ _ => rfl⟩ ⟨11, fun _ _ => rfl⟩ ⟨12, fun _ _ => rfl⟩)))))
    (Bd.all ⟨7, fun _ _ => rfl⟩ (Bd.all ⟨3, fun _ _ => rfl⟩ ((bd_six hQ ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨9, fun _ _ => rfl⟩ ⟨10, fun _ _ => rfl⟩ ⟨11, fun _ _ => rfl⟩).imp
      (bd_vl ⟨9, fun _ _ => rfl⟩ ⟨10, fun _ _ => rfl⟩ ⟨11, fun _ _ => rfl⟩))))

include hE r tA c in
/-- **Bounded recursion.** -/
theorem rec_mem (hQ : Bd 6 fun S x => Q S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) (loc : Local Q P₁ P₂ P₃ V) (h₁ : P₁ ∈ Lev V (typeLT A)) (h₂ : P₂ ∈ Lev V (typeLT A))
    (h₃ : P₃ ∈ Lev V (typeLT A)) (hB : B ∈ Lev V (typeLT A)) (x : A) : ∃ g ∈ Lev V (typeLT A), At Q P₁ P₂ P₃ B V (place x) g := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    choose g hg kg using fun y : Iio x => ih y.1 y.2
    have sm : #(Iio x) < μ := by rw [card_place]; exact lt_ord.mp ((typein_lt_type _ x).trans_eq tA)
    obtain ⟨d, hd⟩ := small_lev r tA sm g hg
    obtain ⟨d', B₀, hB₀, dd, -, kB₀⟩ := lev_set (V := V) hE (k := 0) Fin.elim0 (fun i => i.elim0) d
    have gB (y) : g y ∈ B₀ := (kB₀ _).mpr (lev_mono (dd.le.trans (Order.le_succ _)) (hd y))
    have hx : (place x).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (typein_lt_type _ x)
    obtain ⟨D, hD, kD⟩ := lev_sq (c := c) hE hx hB
    obtain ⟨G, hG, kG⟩ := sep_lev (c := c) hE ![P₁, P₂, P₃, B, B₀, (place x).toZFSet] (by intro i; fin_cases i <;> assumption) hD (bd_step hQ)
    have kG (p : ZFSet.{u}) : p ∈ G ↔ ∃ y : Iio x, ∃ z ∈ B, p = ZFSet.pair (place y.1).toZFSet z ∧ Q (ZV V) P₁ P₂ P₃ (g y) (place y.1).toZFSet z := by
      refine (kG p).trans ⟨?_, ?_⟩
      · rintro ⟨-, η, hη, z, hz, e, g', -, h1, h2⟩
        obtain ⟨η, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show @Membership.mem ZFSet.{u} ZFSet.{u} _ (place x).toZFSet η from hη)
        obtain ⟨y, rfl⟩ := place_onto (l.trans (typein_lt_type _ x))
        have h1 : At Q P₁ P₂ P₃ B V (place y) g' := ats_iff.mp h1
        exact ⟨⟨y, place_lt.mp l⟩, z, hz, prZ.mp e, loc _ _ _ _ (fun η' l' => h1.unique loc (kg ⟨y, place_lt.mp l⟩) η' l' l') h2⟩
      · rintro ⟨y, z, hz, rfl, q⟩
        have l := Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr y.2)
        exact ⟨kD _ l z hz, _, l, z, hz, prZ.mpr rfl, g y, gB y, ats_iff.mpr (kg y), q⟩
    refine ⟨G, hG, ?_⟩
    -- G agrees with the solutions below
    have old (y : Iio x) (η : Ordinal.{u}) (l : η < place y.1) (w : ZFSet.{u}) : ZFSet.pair η.toZFSet w ∈ g y ↔ ZFSet.pair η.toZFSet w ∈ G := by
      obtain ⟨y', rfl⟩ := place_onto (l.trans (typein_lt_type _ y.1))
      have l' : y' < x := (place_lt.mp l).trans y.2
      rw [kG, (kg y).pair]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨⟨y', l'⟩, w, h1, rfl, loc _ _ _ _ (fun η' k => (kg y).unique loc (kg ⟨y', l'⟩) η' (k.trans l) k) h2⟩
      · rintro ⟨y'', w', h1, e, h2⟩
        obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.mp e
        obtain rfl : y' = y''.1 := place_inj (Ordinal.toZFSet_injective e1)
        exact ⟨l, h1, loc _ _ _ _ (fun η' k => (kg y'').unique loc (kg y) η' k (k.trans l)) h2⟩
    intro p
    rw [kG]
    constructor
    · rintro ⟨y, z, hz, e, q⟩
      exact ⟨_, place_lt.mpr y.2, z, hz, e, loc _ _ _ _ (old y) q⟩
    · rintro ⟨η, l, z, hz, e, q⟩
      obtain ⟨y, rfl⟩ := place_onto (l.trans (typein_lt_type _ x))
      exact ⟨⟨y, place_lt.mp l⟩, z, hz, e, loc _ _ _ _ (fun η' k w => (old ⟨y, place_lt.mp l⟩ η' k w).symm) q⟩

end Rec
end Sep
end Stg
end LogicUnity.CrossRepo.MainCoitPart
