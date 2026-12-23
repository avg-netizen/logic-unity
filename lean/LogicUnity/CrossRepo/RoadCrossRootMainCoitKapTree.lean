import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapChain

/-!
# Names with trees of measure one

A name with a tree is a triple (x, e, Z). e is a finite set of ordinals. Z is a set of functions q from initial parts of e to κ, and for every q ∈ Z with domain e ∩ j, j ∈ e, the set of
the ξ with q ∪ {(j, ξ)} ∈ Z is large. x is a function on the q ∈ Z with domain e. (x', e', Z') is below (x, e, Z) if x'(q') ∈ x(q) for all q, q' that agree on the common part.

`St`, `Des`: these notions; `bd_e`: they are given by one bounded formula. No numeral for the size of e is used, so one formula is enough for all names.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-! ### The formulas -/

/-- The domain of q is e ∩ j. -/
def DmS (S : Str.{v}) (q e j : S.M) : Prop := (∀ i, S.E i e → S.E i j → S.So q fun i' _ => i' = i) ∧ S.Al q fun i _ => S.E i e ∧ S.E i j
/-- q' = q ∪ {(j, ξ)}. -/
def ExS (S : Str.{v}) (q' q j ξ : S.M) : Prop := S.Al q' (fun i ζ => S.Vl q i ζ ∨ i = j ∧ ζ = ξ) ∧ S.Vl q' j ξ ∧ S.Al q fun i ζ => S.Vl q' i ζ
/-- e is finite: every part below an element has a last element, and so has e. -/
def FnS (S : Str.{v}) (e : S.M) : Prop := (∀ j, S.E j e → (∃ i, S.E i e ∧ S.E i j) → ∃ i, S.E i e ∧ S.E i j ∧ ∀ k, S.E k e → S.E k j → k = i ∨ S.E k i) ∧
  ((∃ i, S.E i e) → ∃ i, S.E i e ∧ ∀ k, S.E k e → k = i ∨ S.E k i)
/-- (x, e, Z) is a name with a tree. -/
def StS (S : Str.{v}) (B α x e Z : S.M) : Prop := (∀ i, S.E i e → S.E i α) ∧ FnS S e ∧ (∃ q, S.E q Z ∧ ∀ m, S.E m q → False) ∧
  (∀ q, S.E q Z → ∀ j, S.E j e → DmS S q e j → ∃ X, S.E X B ∧ S.P X ∧ ∀ ξ, S.E ξ X → ∃ q', S.E q' Z ∧ ExS S q' q j ξ) ∧
  ∀ q, S.E q Z → (∀ i, S.E i e → S.So q fun i' _ => i' = i) → S.So x fun q' _ => q' = q
/-- x' is below x. -/
def DsS (S : Str.{v}) (x' x : S.M) : Prop := S.Al x fun q v => S.Al x' fun q' v' => (S.Al q fun i ξ => S.Al q' fun i' ξ' => i = i' → ξ = ξ') → S.E v' v
/-- w = ((x, e), Z), all in B. -/
def TrS (S : Str.{v}) (B w x e Z : S.M) : Prop := ∃ u, S.E u B ∧ S.Pr w u Z ∧ S.Pr u x e
/-- The relation on triples. -/
def ERel (S : Str.{v}) (B α p : S.M) : Prop := ∃ w', S.E w' B ∧ ∃ w, S.E w B ∧ S.Pr p w' w ∧ ∃ x', S.E x' B ∧ ∃ e', S.E e' B ∧ ∃ Z', S.E Z' B ∧ TrS S B w' x' e' Z' ∧ StS S B α x' e' Z' ∧
  ∃ x, S.E x B ∧ ∃ e, S.E e B ∧ ∃ Z, S.E Z B ∧ TrS S B w x e Z ∧ StS S B α x e Z ∧ DsS S x' x

section Bdd
variable {n : ℕ}

theorem bd_dm {f g h : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) (hh : Vr n h) : Bd.{v} n fun S x => DmS S (f S x) (g S x) (h S x) := by
  have b : Bd.{v} 3 fun S x => DmS S (x 0) (x 1) (x 2) := (Bd.all ⟨1, fun _ _ => rfl⟩ ((Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩).imp
    (bd_so (T := fun S x i' _ => i' = x 3) ⟨0, fun _ _ => rfl⟩ (Bd.eq ⟨6, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩)))).and
    (bd_al (T := fun S x i _ => S.E i (x 1) ∧ S.E i (x 2)) ⟨0, fun _ _ => rfl⟩ ((Bd.mem ⟨5, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩).and (Bd.mem ⟨5, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)))
  exact b.sub (f := ![f, g, h]) (by intro i; fin_cases i <;> assumption)

theorem bd_ex {f g h k : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) (hh : Vr n h) (hk : Vr n k) : Bd.{v} n fun S x => ExS S (f S x) (g S x) (h S x) (k S x) := by
  have b : Bd.{v} 4 fun S x => ExS S (x 0) (x 1) (x 2) (x 3) :=
    (bd_al (T := fun S x i ζ => S.Vl (x 1) i ζ ∨ i = x 2 ∧ ζ = x 3) ⟨0, fun _ _ => rfl⟩ ((bd_vl ⟨1, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩).or
      ((Bd.eq ⟨6, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩).and (Bd.eq ⟨7, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩)))).and ((bd_vl ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩).and
    (bd_al (T := fun S x i ζ => S.Vl (x 0) i ζ) ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩)))
  exact b.sub (f := ![f, g, h, k]) (by intro i; fin_cases i <;> assumption)

theorem bd_fin {f : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) : Bd.{v} n fun S x => FnS S (f S x) := by
  have b1 : Bd.{v} 1 fun S x => ∀ j, S.E j (x 0) → (∃ i, S.E i (x 0) ∧ S.E i j) → ∃ i, S.E i (x 0) ∧ S.E i j ∧ ∀ k, S.E k (x 0) → S.E k j → k = i ∨ S.E k i :=
    Bd.all ⟨0, fun _ _ => rfl⟩ ((Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)).imp (Bd.ex ⟨0, fun _ _ => rfl⟩ ((Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩).and
      (Bd.all ⟨0, fun _ _ => rfl⟩ ((Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩).imp ((Bd.eq ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩).or (Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)))))))
  have b2 : Bd.{v} 1 fun S x => (∃ i, S.E i (x 0) ∧ i = i) → ∃ i, S.E i (x 0) ∧ ∀ k, S.E k (x 0) → k = i ∨ S.E k i :=
    (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.eq ⟨1, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)).imp (Bd.ex ⟨0, fun _ _ => rfl⟩
      (Bd.all ⟨0, fun _ _ => rfl⟩ ((Bd.eq ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩).or (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩))))
  have b : Bd.{v} 1 fun S x => FnS S (x 0) := (b1.and b2).congr fun S x => by simp only [FnS, and_true]
  exact b.sub (f := ![f]) (by intro i; fin_cases i; assumption)

theorem bd_st {f₀ f₁ f₂ f₃ f₄ : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (h₀ : Vr n f₀) (h₁ : Vr n f₁) (h₂ : Vr n f₂) (h₃ : Vr n f₃) (h₄ : Vr n f₄) :
    Bd.{v} n fun S x => StS S (f₀ S x) (f₁ S x) (f₂ S x) (f₃ S x) (f₄ S x) := by
  have b : Bd.{v} 5 fun S x => StS S (x 0) (x 1) (x 2) (x 3) (x 4) := by
    refine Bd.and (Bd.all ⟨3, fun _ _ => rfl⟩ (Bd.mem ⟨5, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)) (Bd.and (bd_fin ⟨3, fun _ _ => rfl⟩) (Bd.and
      (Bd.ex ⟨4, fun _ _ => rfl⟩ (Bd.all ⟨5, fun _ _ => rfl⟩ Bd.false)) (Bd.and ?_ ?_)))
    · exact Bd.all ⟨4, fun _ _ => rfl⟩ (Bd.all ⟨3, fun _ _ => rfl⟩ ((bd_dm ⟨5, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩).imp (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.and (Bd.big ⟨7, fun _ _ => rfl⟩)
        (Bd.all ⟨7, fun _ _ => rfl⟩ (Bd.ex ⟨4, fun _ _ => rfl⟩ (bd_ex ⟨9, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩)))))))
    · exact Bd.all ⟨4, fun _ _ => rfl⟩ (Bd.imp (Bd.all ⟨3, fun _ _ => rfl⟩ (bd_so (T := fun S x i' _ => i' = x 6) ⟨5, fun _ _ => rfl⟩ (Bd.eq ⟨9, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩)))
        (bd_so (T := fun S x q' _ => q' = x 5) ⟨2, fun _ _ => rfl⟩ (Bd.eq ⟨8, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩)))
  exact b.sub (f := ![f₀, f₁, f₂, f₃, f₄]) (by intro i; fin_cases i <;> assumption)

theorem bd_ds {f g : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) : Bd.{v} n fun S x => DsS S (f S x) (g S x) := by
  have b : Bd.{v} 2 fun S x => DsS S (x 0) (x 1) :=
    bd_al (T := fun S x q v => S.Al (x 0) fun q' v' => (S.Al q fun i ξ => S.Al q' fun i' ξ' => i = i' → ξ = ξ') → S.E v' v) ⟨1, fun _ _ => rfl⟩
      (bd_al (T := fun S x q' v' => (S.Al (x 4) fun i ξ => S.Al q' fun i' ξ' => i = i' → ξ = ξ') → S.E v' (x 5)) ⟨0, fun _ _ => rfl⟩ (Bd.imp
        (bd_al (T := fun S x i ξ => S.Al (x 8) fun i' ξ' => i = i' → ξ = ξ') ⟨4, fun _ _ => rfl⟩
          (bd_al (T := fun S x i' ξ' => x 12 = i' → x 13 = ξ') ⟨8, fun _ _ => rfl⟩ ((Bd.eq ⟨12, fun _ _ => rfl⟩ ⟨16, fun _ _ => rfl⟩).imp (Bd.eq ⟨13, fun _ _ => rfl⟩ ⟨17, fun _ _ => rfl⟩))))
        (Bd.mem ⟨9, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩)))
  exact b.sub (f := ![f, g]) (by intro i; fin_cases i <;> assumption)

theorem bd_tri {f₀ f₁ f₂ f₃ f₄ : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (h₀ : Vr n f₀) (h₁ : Vr n f₁) (h₂ : Vr n f₂) (h₃ : Vr n f₃) (h₄ : Vr n f₄) :
    Bd.{v} n fun S x => TrS S (f₀ S x) (f₁ S x) (f₂ S x) (f₃ S x) (f₄ S x) := by
  have b : Bd.{v} 5 fun S x => TrS S (x 0) (x 1) (x 2) (x 3) (x 4) :=
    Bd.ex ⟨0, fun _ _ => rfl⟩ ((bd_pr ⟨1, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩).and (bd_pr ⟨5, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩))
  exact b.sub (f := ![f₀, f₁, f₂, f₃, f₄]) (by intro i; fin_cases i <;> assumption)

/-- **One bounded formula for the relation on all names with trees.** -/
theorem bd_e : Bd.{v} 3 fun S x => ERel S (x 0) (x 1) (x 2) := by
  refine Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.and (bd_pr ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩)
    (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.and (bd_tri ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩)
      (Bd.and (bd_st ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩)
        (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.and (bd_tri ⟨0, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩ ⟨9, fun _ _ => rfl⟩ ⟨10, fun _ _ => rfl⟩)
          (Bd.and (bd_st ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩ ⟨9, fun _ _ => rfl⟩ ⟨10, fun _ _ => rfl⟩) (bd_ds ⟨5, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩)))))))))))))
end Bdd

/-! ### The same notions for sets -/

section Plain
variable (V : Set ZFSet.{u})

def Dm (q e j : ZFSet.{u}) : Prop := (∀ i ∈ e, i ∈ j → ∃ ξ, ZFSet.pair i ξ ∈ q) ∧ ∀ i ξ, ZFSet.pair i ξ ∈ q → i ∈ e ∧ i ∈ j
def Ex (q' q j ξ : ZFSet.{u}) : Prop := (∀ i ζ, ZFSet.pair i ζ ∈ q' → ZFSet.pair i ζ ∈ q ∨ i = j ∧ ζ = ξ) ∧ ZFSet.pair j ξ ∈ q' ∧ ∀ i ζ, ZFSet.pair i ζ ∈ q → ZFSet.pair i ζ ∈ q'
def Fnt (e : ZFSet.{u}) : Prop := (∀ j ∈ e, (∃ i ∈ e, i ∈ j) → ∃ i ∈ e, i ∈ j ∧ ∀ k ∈ e, k ∈ j → k = i ∨ k ∈ i) ∧ ((∃ i, i ∈ e) → ∃ i ∈ e, ∀ k ∈ e, k = i ∨ k ∈ i)
structure St (B α x e Z : ZFSet.{u}) : Prop where
  sub : ∀ i ∈ e, i ∈ α
  fin : Fnt e
  nil : ∅ ∈ Z
  br : ∀ q ∈ Z, ∀ j ∈ e, Dm q e j → ∃ X ∈ B, X ∈ V ∧ ∀ ξ ∈ X, ∃ q' ∈ Z, Ex q' q j ξ
  full : ∀ q ∈ Z, (∀ i ∈ e, ∃ ξ, ZFSet.pair i ξ ∈ q) → ∃ v, ZFSet.pair q v ∈ x
/-- Two functions agree on the common part. -/
def Agr (q q' : ZFSet.{u}) : Prop := ∀ i ξ ξ', ZFSet.pair i ξ ∈ q → ZFSet.pair i ξ' ∈ q' → ξ = ξ'
def Des (x' x : ZFSet.{u}) : Prop := ∀ q v q' v', ZFSet.pair q v ∈ x → ZFSet.pair q' v' ∈ x' → Agr q q' → v' ∈ v

variable {V}

theorem dm_iff {q e j : ZFSet.{u}} : DmS (ZV V) q e j ↔ Dm q e j := by
  refine and_congr (forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun _ => ?_) ?_
  · rw [Str.so_iff]
    exact ⟨fun ⟨_, ξ, h, e⟩ => ⟨ξ, by rw [← show _ = i from e]; exact vlZ.mp h⟩, fun ⟨ξ, h⟩ => ⟨i, ξ, vlZ.mpr h, rfl⟩⟩
  · rw [Str.al_iff]
    exact forall_congr' fun i => forall_congr' fun ξ => imp_congr_left vlZ

theorem ex_iff {q' q j ξ : ZFSet.{u}} : ExS (ZV V) q' q j ξ ↔ Ex q' q j ξ := by
  refine and_congr ?_ (and_congr vlZ ?_)
  · rw [Str.al_iff]; exact forall_congr' fun i => forall_congr' fun ζ => imp_congr vlZ (or_congr_left vlZ)
  · rw [Str.al_iff]; exact forall_congr' fun i => forall_congr' fun ζ => imp_congr vlZ vlZ

theorem fn_iff {e : ZFSet.{u}} : FnS (ZV V) e ↔ Fnt e := Iff.rfl

theorem st_iff {B α x e Z : ZFSet.{u}} : StS (ZV V) B α x e Z ↔ St V B α x e Z := by
  have h1 : (∃ q, (ZV V).E q Z ∧ ∀ m, (ZV V).E m q → False) ↔ ∅ ∈ Z :=
    ⟨fun ⟨q, hq, h⟩ => by have : @Eq ZFSet.{u} q ∅ := (ZFSet.eq_empty _).mpr h; exact this ▸ hq, fun h => ⟨(∅ : ZFSet.{u}), h, fun m hm => ZFSet.notMem_empty m hm⟩⟩
  have h2 (q : ZFSet.{u}) : (∀ i, (ZV V).E i e → (ZV V).So q fun i' _ => i' = i) ↔ ∀ i ∈ e, ∃ ξ, ZFSet.pair i ξ ∈ q := by
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    rw [Str.so_iff]
    exact ⟨fun ⟨_, ξ, h, e⟩ => ⟨ξ, by rw [← show _ = i from e]; exact vlZ.mp h⟩, fun ⟨ξ, h⟩ => ⟨i, ξ, vlZ.mpr h, rfl⟩⟩
  have h3 (q : ZFSet.{u}) : ((ZV V).So x fun q' _ => q' = q) ↔ ∃ v, ZFSet.pair q v ∈ x := by
    rw [Str.so_iff]
    exact ⟨fun ⟨_, ξ, h, e⟩ => ⟨ξ, by rw [← show _ = q from e]; exact vlZ.mp h⟩, fun ⟨ξ, h⟩ => ⟨q, ξ, vlZ.mpr h, rfl⟩⟩
  constructor
  · rintro ⟨a, b, c, d, f⟩
    refine ⟨a, b, h1.mp c, fun q hq j hj k => ?_, fun q hq k => (h3 q).mp (f q hq ((h2 q).mpr k))⟩
    obtain ⟨X, hX, pX, l⟩ := d q hq j hj (dm_iff.mpr k)
    exact ⟨X, hX, pX, fun ξ hξ => (l ξ hξ).imp fun q' h => ⟨h.1, ex_iff.mp h.2⟩⟩
  · rintro ⟨a, b, c, d, f⟩
    refine ⟨a, b, h1.mpr c, fun q hq j hj k => ?_, fun q hq k => (h3 q).mpr (f q hq ((h2 q).mp k))⟩
    obtain ⟨X, hX, pX, l⟩ := d q hq j hj (dm_iff.mp k)
    exact ⟨X, hX, pX, fun ξ hξ => (l ξ hξ).imp fun q' h => ⟨h.1, ex_iff.mpr h.2⟩⟩

theorem ds_iff {x' x : ZFSet.{u}} : DsS (ZV V) x' x ↔ Des x' x := by
  have h (q q' : ZFSet.{u}) : ((ZV V).Al q fun i ξ => (ZV V).Al q' fun i' ξ' => i = i' → ξ = ξ') ↔ Agr q q' := by
    simp only [Str.al_iff]
    constructor
    · intro k i ξ ξ' h1 h2; exact k i ξ (vlZ.mpr h1) i ξ' (vlZ.mpr h2) rfl
    · rintro k i ξ h1 _ ξ' h2 rfl; exact k i ξ ξ' (vlZ.mp h1) (vlZ.mp h2)
  constructor
  · intro k q v q' v' h1 h2 h3
    exact Str.al_iff.mp (Str.al_iff.mp k q v (vlZ.mpr h1)) q' v' (vlZ.mpr h2) ((h q q').mpr h3)
  · intro k
    exact Str.al_iff.mpr fun q v h1 => Str.al_iff.mpr fun q' v' h2 h3 => k q v q' v' (vlZ.mp h1) (vlZ.mp h2) ((h q q').mp h3)

/-- A triple. -/
def tri (x e Z : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (ZFSet.pair x e) Z

theorem tri_inj {x e Z x' e' Z' : ZFSet.{u}} (h : tri x e Z = tri x' e' Z') : x = x' ∧ e = e' ∧ Z = Z' := by
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp h
  obtain ⟨h3, h4⟩ := ZFSet.pair_inj.mp h1
  exact ⟨h3, h4, h2⟩

theorem tr_iff' {B w x e Z : ZFSet.{u}} (h : TrS (ZV V) B w x e Z) : w = tri x e Z := by
  obtain ⟨p, -, h1, h2⟩ := h
  rw [show w = _ from prZ.mp h1, show p = _ from prZ.mp h2]; rfl

/-- The relation, for sets. -/
theorem erel_iff {B α p : ZFSet.{u}} (hB : ∀ x e Z, tri x e Z ∈ B → x ∈ B ∧ e ∈ B ∧ Z ∈ B ∧ ZFSet.pair x e ∈ B) : ERel (ZV V) B α p ↔
    ∃ x' e' Z' x e Z, p = ZFSet.pair (tri x' e' Z') (tri x e Z) ∧ (tri x' e' Z' ∈ B ∧ St V B α x' e' Z') ∧ (tri x e Z ∈ B ∧ St V B α x e Z) ∧ Des x' x := by
  constructor
  · rintro ⟨w', h1, w, h2, h3, x', -, e', -, Z', -, h4, h5, x, -, e, -, Z, -, h6, h7, h8⟩
    have h3 : p = ZFSet.pair w' w := prZ.mp h3
    have h1 : @Membership.mem ZFSet.{u} ZFSet.{u} _ B w' := h1
    have h2 : @Membership.mem ZFSet.{u} ZFSet.{u} _ B w := h2
    rw [tr_iff' h4] at h1 h3
    rw [tr_iff' h6] at h2 h3
    exact ⟨x', e', Z', x, e, Z, h3, ⟨h1, st_iff.mp h5⟩, ⟨h2, st_iff.mp h7⟩, ds_iff.mp h8⟩
  · rintro ⟨x', e', Z', x, e, Z, rfl, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    obtain ⟨a1, a2, a3, a4⟩ := hB _ _ _ h1
    obtain ⟨b1, b2, b3, b4⟩ := hB _ _ _ h3
    exact ⟨tri x' e' Z', h1, tri x e Z, h3, prZ.mpr rfl, x', a1, e', a2, Z', a3, ⟨ZFSet.pair x' e', a4, prZ.mpr rfl, prZ.mpr rfl⟩, st_iff.mpr h2,
      x, b1, e, b2, Z, b3, ⟨ZFSet.pair x e, b4, prZ.mpr rfl, prZ.mpr rfl⟩, st_iff.mpr h4, ds_iff.mpr h5⟩
end Plain

end Stg
end LogicUnity.CrossRepo.MainCoitPart
