import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapName

/-!
# An inner sequence of names with trees is not descending

δ is a regular cardinal (in the universe) above κ, and V is a normal measure on κ for the sets and functions in L_δ[V].

`no_inner_chain`: a sequence of names with trees that is an element of L_δ[V] is not descending. For this inner sequence the measure is countably complete (`IsMeasure.complete`), and a recursion
inside L_δ[V] along the order type of the indices gives a function s to κ that passes through all trees. The values of the names at s would be a descending sequence of sets.

For an outer sequence this is not true in general: the intersection of countably many sets in V can be empty. The outer case is reduced to this one in `CoitKapWell`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-! ### The formulas for the function through all trees -/

/-- q = g|(e ∩ j) ∪ {(j, ξ)}. -/
def NxS (S : Str.{v}) (q g e j ξ : S.M) : Prop := S.Al q (fun i ζ => (i = j ∧ ζ = ξ) ∨ (S.E i e ∧ S.E i j ∧ S.Vl g i ζ)) ∧ S.Vl q j ξ ∧ S.Al g fun i ζ => S.E i e → S.E i j → S.Vl q i ζ
/-- ξ is good for the triple w. -/
def SgS (S : Str.{v}) (w B g j ξ : S.M) : Prop := ∀ x, S.E x B → ∀ e, S.E e B → ∀ Z, S.E Z B → TrS S B w x e Z → S.E j e → ∃ q, S.E q Z ∧ NxS S q g e j ξ
/-- ξ is good for all triples of the sequence W. -/
def CsS (S : Str.{v}) (W B g j ξ : S.M) : Prop := S.Al W fun _ w => SgS S w B g j ξ
/-- ξ is good for the triple with number n. -/
def RrS (S : Str.{v}) (W B g j n ξ : S.M) : Prop := S.Al W fun n' w => n' = n → SgS S w B g j ξ
/-- ξ is the first one that is good for all triples. -/
def QqS (S : Str.{v}) (W B _P g j ξ : S.M) : Prop := CsS S W B g j ξ ∧ ∀ ξ', S.E ξ' ξ → ¬ CsS S W B g j ξ'

section Bdd
variable {n : ℕ}

theorem bd_nxs : Bd.{v} 5 fun S x => NxS S (x 0) (x 1) (x 2) (x 3) (x 4) :=
  (bd_al (T := fun S x i ζ => (i = x 3 ∧ ζ = x 4) ∨ (S.E i (x 2) ∧ S.E i (x 3) ∧ S.Vl (x 1) i ζ)) ⟨0, fun _ _ => rfl⟩
    (((Bd.eq ⟨7, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩).and (Bd.eq ⟨8, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩)).or
      ((Bd.mem ⟨7, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩).and ((Bd.mem ⟨7, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩).and (bd_vl ⟨1, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩))))).and
  ((bd_vl ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩).and
    (bd_al (T := fun S x i ζ => S.E i (x 2) → S.E i (x 3) → S.Vl (x 0) i ζ) ⟨1, fun _ _ => rfl⟩
      ((Bd.mem ⟨7, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩).imp ((Bd.mem ⟨7, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩).imp (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩ ⟨8, fun _ _ => rfl⟩)))))

theorem bd_sg {f₀ f₁ f₂ f₃ f₄ : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (h₀ : Vr n f₀) (h₁ : Vr n f₁) (h₂ : Vr n f₂) (h₃ : Vr n f₃) (h₄ : Vr n f₄) :
    Bd.{v} n fun S x => SgS S (f₀ S x) (f₁ S x) (f₂ S x) (f₃ S x) (f₄ S x) := by
  have b0 : Bd.{v} 9 fun S x => NxS S (x 8) (x 2) (x 6) (x 3) (x 4) := bd_nxs.sub (f := ![fun _ x => x 8, fun _ x => x 2, fun _ x => x 6, fun _ x => x 3, fun _ x => x 4])
    (by intro i; fin_cases i <;> exact ⟨_, fun _ _ => rfl⟩)
  have b : Bd.{v} 5 fun S x => SgS S (x 0) (x 1) (x 2) (x 3) (x 4) :=
    Bd.all ⟨1, fun _ _ => rfl⟩ (Bd.all ⟨1, fun _ _ => rfl⟩ (Bd.all ⟨1, fun _ _ => rfl⟩ ((bd_tri ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩ ⟨7, fun _ _ => rfl⟩).imp
      ((Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩).imp (Bd.ex ⟨7, fun _ _ => rfl⟩ b0)))))
  exact b.sub (f := ![f₀, f₁, f₂, f₃, f₄]) (by intro i; fin_cases i <;> assumption)

theorem bd_cs {f₀ f₁ f₂ f₃ f₄ : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (h₀ : Vr n f₀) (h₁ : Vr n f₁) (h₂ : Vr n f₂) (h₃ : Vr n f₃) (h₄ : Vr n f₄) :
    Bd.{v} n fun S x => CsS S (f₀ S x) (f₁ S x) (f₂ S x) (f₃ S x) (f₄ S x) := by
  have b : Bd.{v} 5 fun S x => CsS S (x 0) (x 1) (x 2) (x 3) (x 4) := bd_al (T := fun S x _ w => SgS S w (x 1) (x 2) (x 3) (x 4)) ⟨0, fun _ _ => rfl⟩
    (bd_sg ⟨8, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩)
  exact b.sub (f := ![f₀, f₁, f₂, f₃, f₄]) (by intro i; fin_cases i <;> assumption)

theorem bd_rr : Bd.{v} 6 fun S x => RrS S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  bd_al (T := fun S x n' w => n' = x 4 → SgS S w (x 1) (x 2) (x 3) (x 5)) ⟨0, fun _ _ => rfl⟩
    ((Bd.eq ⟨8, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩).imp (bd_sg ⟨9, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩))

theorem bd_qq : Bd.{v} 6 fun S x => QqS S (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) :=
  (bd_cs ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩).and (Bd.all ⟨5, fun _ _ => rfl⟩
    (bd_cs ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩ ⟨6, fun _ _ => rfl⟩).not)
end Bdd

def Nxt (q g e j ξ : ZFSet.{u}) : Prop := (∀ i ζ, ZFSet.pair i ζ ∈ q → (i = j ∧ ζ = ξ) ∨ (i ∈ e ∧ i ∈ j ∧ ZFSet.pair i ζ ∈ g)) ∧ ZFSet.pair j ξ ∈ q ∧
  ∀ i ζ, ZFSet.pair i ζ ∈ g → i ∈ e → i ∈ j → ZFSet.pair i ζ ∈ q

theorem nxt_iff {V : Set ZFSet.{u}} {q g e j ξ : ZFSet.{u}} : NxS (ZV V) q g e j ξ ↔ Nxt q g e j ξ := by
  refine and_congr ?_ (and_congr vlZ ?_)
  · rw [Str.al_iff]
    exact forall_congr' fun i => forall_congr' fun ζ => imp_congr vlZ (or_congr_right (and_congr_right fun _ => and_congr_right fun _ => vlZ))
  · rw [Str.al_iff]
    exact forall_congr' fun i => forall_congr' fun ζ => imp_congr vlZ (imp_congr_right fun _ => imp_congr_right fun _ => vlZ)

theorem sg_iff {V : Set ZFSet.{u}} {B g j ξ x e Z : ZFSet.{u}} (h : x ∈ B ∧ e ∈ B ∧ Z ∈ B ∧ ZFSet.pair x e ∈ B) : SgS (ZV V) (tri x e Z) B g j ξ ↔ (j ∈ e → ∃ q ∈ Z, Nxt q g e j ξ) := by
  constructor
  · intro k hj
    obtain ⟨q, hq, l⟩ := k x h.1 e h.2.1 Z h.2.2.1 ⟨ZFSet.pair x e, h.2.2.2, prZ.mpr rfl, prZ.mpr rfl⟩ hj
    exact ⟨q, hq, nxt_iff.mp l⟩
  · intro k x' _ e' _ Z' _ t hj
    obtain ⟨rfl, rfl, rfl⟩ := tri_inj (tr_iff' t)
    obtain ⟨q, hq, l⟩ := k hj
    exact ⟨q, hq, nxt_iff.mpr l⟩

theorem nxt_congr {q g g' e j ξ : ZFSet.{u}} (k : ∀ i ∈ j, ∀ ζ, ZFSet.pair i ζ ∈ g ↔ ZFSet.pair i ζ ∈ g') (h : Nxt q g e j ξ) : Nxt q g' e j ξ :=
  ⟨fun i ζ hi => (h.1 i ζ hi).imp_right fun ⟨a, b, d⟩ => ⟨a, b, (k i b ζ).mp d⟩, h.2.1, fun i ζ hi a b => h.2.2 i ζ ((k i b ζ).mpr hi) a b⟩

theorem qq_local {V : Set ZFSet.{u}} {W B P : ZFSet.{u}} : Local QqS W B P V := by
  have key {η : Ordinal.{u}} {g g' : ZFSet.{u}} (k : ∀ η' < η, ∀ w, ZFSet.pair η'.toZFSet w ∈ g ↔ ZFSet.pair η'.toZFSet w ∈ g') (ξ : ZFSet.{u}) (h : CsS (ZV V) W B g η.toZFSet ξ) :
      CsS (ZV V) W B g' η.toZFSet ξ := by
    refine Str.al_iff.mpr fun n w hw x hx e he Z hZ t hj => ?_
    obtain ⟨q, hq, l⟩ := Str.al_iff.mp h n w hw x hx e he Z hZ t hj
    refine ⟨q, hq, nxt_iff.mpr (nxt_congr (fun i hi ζ => ?_) (nxt_iff.mp l))⟩
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact k o ho ζ
  intro η z g g' k h
  exact ⟨key k z h.1, fun ξ' hξ h' => h.2 ξ' hξ (key (fun a b c => (k a b c).symm) ξ' h')⟩

section Inner
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- κ is above ω. -/
theorem omega_lt_kap : ω < place c := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  have inf : ω ≤ place c := by
    have := kap_inf hE H
    rw [card_place, aleph0_le_card] at this; exact this
  refine inf.lt_of_ne fun eq => ?_
  -- the predecessor function
  have k : ∀ i, SFun V ((![fun s => (place (s 0).1).toZFSet] : Fin 1 → (Fin 1 → Iio c) → ZFSet.{u}) i) := Fin.forall_fin_one.mpr (sfun_coord hV hE m 0)
  obtain ⟨G, hG, kG⟩ := sfun_sep hE k (k 0) (R := fun S x => ∃ w, S.E w (x 0) ∧ S.E (x 1) w) (Bd.ex ⟨0, fun _ _ => rfl⟩ (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩))
  have kG (s : Fin 1 → Iio c) (z : ZFSet.{u}) : z ∈ G s ↔ z ∈ (place (s 0).1).toZFSet ∧ ∃ w ∈ (place (s 0).1).toZFSet, z ∈ w := kG s z
  have nat (x : Iio c) : ∃ n : ℕ, place x.1 = n := lt_omega0.mp ((place_lt.mpr x.2).trans_eq eq.symm)
  have val (s : Fin 1 → Iio c) (n : ℕ) (h : place (s 0).1 = n) : G s = ((n-1 : ℕ) : Ordinal.{u}).toZFSet := by
    ext z
    rw [kG, h, Ordinal.mem_toZFSet_iff, Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, w, hw, h2⟩
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
      have ab := Ordinal.toZFSet_mem_toZFSet_iff.mp h2
      obtain ⟨b, rfl⟩ := lt_omega0.mp (hb.trans (natCast_lt_omega0 n))
      obtain ⟨a, rfl⟩ := lt_omega0.mp (ha.trans (natCast_lt_omega0 n))
      have h3 : a < b := by exact_mod_cast ab
      have h4 : b < n := by exact_mod_cast hb
      exact ⟨a, by exact_mod_cast (by omega : a < n-1), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨a, rfl⟩ := lt_omega0.mp (ha.trans (natCast_lt_omega0 _))
      have h3 : a < n-1 := by exact_mod_cast ha
      exact ⟨⟨a, by exact_mod_cast (by omega : a < n), rfl⟩, ((n-1 : ℕ) : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast (by omega : n-1 < n)),
        Ordinal.toZFSet_mem_toZFSet_iff.mpr ha⟩
  obtain ⟨g, hg, kg⟩ := num_ord hV hE hG
  have pg (s : Fin 1 → Iio c) (n : ℕ) (h : place (s 0).1 = n) : place (g s) = (n-1 : ℕ) := by
    have := kg s (by rw [val s n h]; exact ZFSet.isOrdinal_toZFSet _)
    rw [val s n h] at this
    exact (Ordinal.toZFSet_injective this).symm
  have gc (s) : g s < c := by
    obtain ⟨n, h⟩ := nat (s 0)
    exact place_lt.mp (by rw [pg s n h, ← eq]; exact natCast_lt_omega0 _)
  let f : (Fin 1 → Iio c) → Iio c := fun s => ⟨g s, gc s⟩
  have hf : f ∈ M.fn 1 := hg
  obtain ⟨z, hz⟩ := below (c := c) (o := 0) (by rw [← eq]; exact omega0_pos)
  have reg : {x : Iio c | f (sn Fin.elim0 x) < x} ∈ M.D := by
    refine Filter.mem_of_superset (M.tail z) fun x hx => ?_
    obtain ⟨n, h⟩ := nat x
    have pos : (0 : Ordinal.{u}) < n := by rw [← h, ← hz]; exact place_lt.mpr hx
    have pos : 0 < n := by exact_mod_cast pos
    refine place_lt.mp ?_
    rw [pg (sn Fin.elim0 x) n h, h]; exact_mod_cast (by omega : n-1 < n)
  obtain ⟨h, -, hh⟩ := M.press (n := 0) hf
  have cst := hh Fin.elim0 reg
  obtain ⟨n, hn⟩ := nat (h Fin.elim0)
  obtain ⟨y, hy⟩ := below (c := c) (o := ((n+1 : ℕ) : Ordinal.{u})) (by rw [← eq]; exact natCast_lt_omega0 _)
  obtain ⟨x, h1, h2⟩ := M.neBot.nonempty_of_mem (Filter.inter_mem cst (M.tail y))
  obtain ⟨k, hk⟩ := nat x
  have h1 : g (sn Fin.elim0 x) = (h Fin.elim0).1 := congrArg Subtype.val h1
  have h3 := pg (sn Fin.elim0 x) k hk
  rw [h1, hn] at h3
  have h4 : ((n+1 : ℕ) : Ordinal.{u}) < k := by rw [← hy, ← hk]; exact place_lt.mpr h2
  have h3 : n = k-1 := by exact_mod_cast h3
  have h4 : n+1 < k := by exact_mod_cast h4
  omega

variable {μ : Cardinal.{u}} (r : μ.IsRegular) (tA : typeLT A = μ.ord)

include hE H r tA in
/-- **An inner sequence of names with trees is not descending.** -/
theorem no_inner_chain {α : Ordinal.{u}} (hα : α < typeLT A) {B W : ZFSet.{u}} (hB : B ∈ Lev V (typeLT A)) (hW : W ∈ Lev V (typeLT A)) (x e Z : ℕ → ZFSet.{u})
    (kW : ∀ z, z ∈ W ↔ ∃ n : ℕ, z = ZFSet.pair (n : Ordinal.{u}).toZFSet (tri (x n) (e n) (Z n))) (inB : ∀ n, x n ∈ B ∧ e n ∈ B ∧ Z n ∈ B ∧ ZFSet.pair (x n) (e n) ∈ B)
    (st : ∀ n, St V B α.toZFSet (x n) (e n) (Z n)) (ds : ∀ n, Des (x (n+1)) (x n)) : False := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  have hδ := hE.limC (pos_type c)
  obtain ⟨a₀, rfl⟩ := place_onto hα
  have hκ : (place c).toZFSet ∈ Lev V (typeLT A) := lev_kap hE
  obtain ⟨s, hs, ks⟩ := rec_mem (c := c) hE r tA (B := (place c).toZFSet) bd_qq (qq_local (V := V) (W := W) (B := B) (P := B)) hW hB hB hκ a₀
  have cs (g j ξ : ZFSet.{u}) : CsS (ZV V) W B g j ξ ↔ ∀ n, j ∈ e n → ∃ q ∈ Z n, Nxt q g (e n) j ξ := by
    refine Str.al_iff.trans ⟨fun h n => (sg_iff (inB n)).mp (h _ _ (vlZ.mpr ((kW _).mpr ⟨n, rfl⟩))), fun h n' w hw => ?_⟩
    obtain ⟨n, e⟩ := (kW _).mp (vlZ.mp hw)
    obtain ⟨-, rfl⟩ := ZFSet.pair_inj.mp e
    exact (sg_iff (inB n)).mpr (h n)
  have ks (o : Ordinal.{u}) (ξ : ZFSet.{u}) : ZFSet.pair o.toZFSet ξ ∈ s ↔ o < place a₀ ∧ ξ ∈ (place c).toZFSet ∧ (∀ n, o.toZFSet ∈ e n → ∃ q ∈ Z n, Nxt q s (e n) o.toZFSet ξ) ∧
      ∀ ξ' ∈ ξ, ¬ ∀ n, o.toZFSet ∈ e n → ∃ q ∈ Z n, Nxt q s (e n) o.toZFSet ξ' := by
    rw [ks.pair]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr (cs _ _ _) ?_
    exact forall_congr' fun ξ' => imp_congr_right fun _ => not_congr (cs _ _ _)
  have oe {n : ℕ} {i : ZFSet.{u}} (hi : i ∈ e n) : ∃ o < place a₀, i = o.toZFSet := by
    obtain ⟨o, h, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ((st n).sub i hi); exact ⟨o, h, rfl⟩
  -- s is a function
  have fu (o : Ordinal.{u}) (ξ ξ' : ZFSet.{u}) (h1 : ZFSet.pair o.toZFSet ξ ∈ s) (h2 : ZFSet.pair o.toZFSet ξ' ∈ s) : ξ = ξ' := by
    obtain ⟨-, k1, k2, k3⟩ := (ks _ _).mp h1
    obtain ⟨-, l1, l2, l3⟩ := (ks _ _).mp h2
    obtain ⟨a, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp k1
    obtain ⟨b, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp l1
    rcases lt_trichotomy a b with l | rfl | l
    · exact absurd k2 (l3 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))
    · rfl
    · exact absurd l2 (k3 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))
  -- the part of s on e_n below j is in the tree
  have part (n : ℕ) (o : Ordinal.{u}) (all : ∀ i < o, i.toZFSet ∈ e n → ∃ ξ, ZFSet.pair i.toZFSet ξ ∈ s) : ∃ q ∈ Z n, (∀ i ζ, ZFSet.pair i ζ ∈ q ↔ i ∈ e n ∧ i ∈ o.toZFSet ∧ ZFSet.pair i ζ ∈ s) := by
    by_cases ex : ∃ i ∈ e n, i ∈ o.toZFSet
    · -- the last element below o
      obtain ⟨i, hi, io, mx⟩ : ∃ i ∈ e n, i ∈ o.toZFSet ∧ ∀ k ∈ e n, k ∈ o.toZFSet → k = i ∨ k ∈ i := by
        by_cases ho : o.toZFSet ∈ e n
        · exact (st n).fin.1 _ ho ex
        · by_cases ex2 : ∃ j ∈ e n, o.toZFSet ∈ j
          · -- the first element of e_n above o
            obtain ⟨j, hj, oj⟩ := ex2
            obtain ⟨b, -, rfl⟩ := oe hj
            obtain ⟨b, ⟨h1, h2⟩, h3⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min {b | b.toZFSet ∈ e n ∧ o < b} ⟨b, hj, Ordinal.toZFSet_mem_toZFSet_iff.mp oj⟩
            obtain ⟨i, hi, io⟩ := ex
            obtain ⟨i', hi', ib, mx⟩ := (st n).fin.1 _ h1 ⟨i, hi, ord_trans io (Ordinal.toZFSet_mem_toZFSet_iff.mpr h2)⟩
            obtain ⟨a, -, rfl⟩ := oe hi'
            have ab := Ordinal.toZFSet_mem_toZFSet_iff.mp ib
            have ao : a < o := by
              rcases lt_trichotomy a o with l | rfl | l
              · exact l
              · exact absurd hi' ho
              · exact absurd ab (h3 a ⟨hi', l⟩)
            exact ⟨_, hi', Ordinal.toZFSet_mem_toZFSet_iff.mpr ao, fun k hk ko => mx k hk (ord_trans ko (Ordinal.toZFSet_mem_toZFSet_iff.mpr h2))⟩
          · obtain ⟨i, hi, io⟩ := ex
            obtain ⟨i', hi', mx⟩ := (st n).fin.2 ⟨i, hi⟩
            obtain ⟨a, -, rfl⟩ := oe hi'
            have ao : a < o := by
              rcases lt_trichotomy a o with l | rfl | l
              · exact l
              · exact absurd hi' ho
              · exact absurd ⟨_, hi', Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩ ex2
            exact ⟨_, hi', Ordinal.toZFSet_mem_toZFSet_iff.mpr ao, fun k hk _ => mx k hk⟩
      obtain ⟨a, -, rfl⟩ := oe hi
      have ao := Ordinal.toZFSet_mem_toZFSet_iff.mp io
      obtain ⟨ξ, hξ⟩ := all a ao hi
      obtain ⟨q, hq, n1, n2, n3⟩ := ((ks _ _).mp hξ).2.2.1 n hi
      refine ⟨q, hq, fun i ζ => ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩⟩
      · rcases n1 i ζ h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
        · exact ⟨hi, io, hξ⟩
        · exact ⟨h1, ord_trans h2 io, h3⟩
      · rcases mx i h1 h2 with rfl | l
        · rw [fu a ζ ξ h3 hξ]; exact n2
        · exact n3 i ζ h3 h1 l
    · refine ⟨∅, (st n).nil, fun i ζ => ⟨fun h => absurd h (ZFSet.notMem_empty _), fun ⟨h1, h2, _⟩ => absurd ⟨i, h1, h2⟩ ex⟩⟩
  -- s is defined everywhere
  have tot (o : Ordinal.{u}) (ho : o < place a₀) : ∃ ξ, ZFSet.pair o.toZFSet ξ ∈ s := by
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      have good : ∃ ξ : Iio c, ∀ n, o.toZFSet ∈ e n → ∃ q ∈ Z n, Nxt q s (e n) o.toZFSet (place ξ.1).toZFSet := by
        obtain ⟨w, hw⟩ := below (omega_lt_kap hE H)
        have ho' : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (ho.trans (typein_lt_type _ a₀))
        let F : Fin 6 → (Fin 2 → Iio c) → ZFSet.{u} := ![fun _ => W, fun _ => B, fun _ => s, fun _ => o.toZFSet, fun t => (place (t 0).1).toZFSet, fun t => (place (t 1).1).toZFSet]
        have hF : ∀ i, SFun V (F i) := by
          intro i; fin_cases i
          · exact sfun_const hV hE m hW
          · exact sfun_const hV hE m hB
          · exact sfun_const hV hE m hs
          · exact sfun_const hV hE m ho'
          · exact sfun_coord hV hE m 0
          · exact sfun_coord hV hE m 1
        have hR := sfun_rel hV hE hF (Q := fun v => RrS (ZV V) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) fun b => bd_rr.dl b
        have co := IsMeasure.complete hδ m hR w fun i hi => by
          obtain ⟨n, hn⟩ := lt_omega0.mp ((place_lt.mpr (show i.1 < w.1 from hi)).trans_eq hw)
          have big : ∃ X ∈ Lev V (typeLT A), X ∈ V ∧ ∀ ξ ∈ X, o.toZFSet ∈ e n → ∃ q ∈ Z n, Nxt q s (e n) o.toZFSet ξ := by
            by_cases oe' : o.toZFSet ∈ e n
            · obtain ⟨q, hq, kq⟩ := part n o fun i hi _ => ih i hi (hi.trans ho)
              obtain ⟨X, hX, pX, kX⟩ := (st n).br q hq _ oe' ⟨fun i hi io => by
                obtain ⟨a, -, rfl⟩ := oe hi
                have ao := Ordinal.toZFSet_mem_toZFSet_iff.mp io
                obtain ⟨ξ, hξ⟩ := ih a ao (ao.trans ho)
                exact ⟨ξ, (kq _ _).mpr ⟨hi, io, hξ⟩⟩, fun i ξ h => ⟨((kq i ξ).mp h).1, ((kq i ξ).mp h).2.1⟩⟩
              refine ⟨X, lev_transitive _ _ hB _ hX, pX, fun ξ hξ _ => ?_⟩
              obtain ⟨q', hq', e1, e2, e3⟩ := kX ξ hξ
              exact ⟨q', hq', fun i ζ h => (e1 i ζ h).symm.imp_right fun h => (kq i ζ).mp h, e2, fun i ζ h h1 h2 => e3 i ζ ((kq i ζ).mpr ⟨h1, h2, h⟩)⟩
            · have u := m.univ_mem hδ
              refine ⟨os (place c) (im c univ), (numb_lev hV hE _).mp (numb_univ hδ), u, fun ξ _ h => absurd h oe'⟩
          obtain ⟨X, hX, pX, kX⟩ := big
          have sX := hV X pX
          have l : {x : Iio c | (place x.1).toZFSet ∈ X} ∈ m.D hδ := by
            refine (sec_mem hV hE m hX (X := {x : Iio c | (place x.1).toZFSet ∈ X}) fun z => ⟨fun hz => ?_, ?_⟩).mpr pX
            · obtain ⟨x, rfl⟩ := mem_kap.mp (sX hz); exact ⟨x, hz, rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact hx
          refine Filter.mem_of_superset l fun x hx => Str.al_iff.mpr fun n' w' hw' en => ?_
          obtain ⟨n'', e'⟩ := (kW _).mp (vlZ.mp hw')
          obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.mp e'
          have : ((n'' : ℕ) : Ordinal.{u}) = n := by
            rw [← hn]; exact Ordinal.toZFSet_injective (e1.symm.trans (show n' = (place i.1).toZFSet from en))
          obtain rfl : n'' = n := by exact_mod_cast this
          exact (sg_iff (inB n'')).mpr (kX _ hx)
        have nb : (m.D hδ).NeBot := (inner hδ m).neBot
        obtain ⟨ξ, hξ⟩ := nb.nonempty_of_mem co
        refine ⟨ξ, fun n => ?_⟩
        obtain ⟨i, hi⟩ := below (c := c) ((natCast_lt_omega0 n).trans (omega_lt_kap hE H))
        have iw : i.1 < w.1 := place_lt.mp (by rw [hi, hw]; exact natCast_lt_omega0 n)
        have h1 : RrS (ZV V) W B s o.toZFSet (place i.1).toZFSet (place ξ.1).toZFSet := hξ i iw
        exact (sg_iff (inB n)).mp (Str.al_iff.mp h1 _ _ (vlZ.mpr ((kW _).mpr ⟨n, rfl⟩)) (by rw [hi]))
      -- the first good value
      obtain ⟨ξ, hξ⟩ := good
      obtain ⟨b, ⟨h1, h2⟩, h3⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min {b | b < place c ∧ ∀ n, o.toZFSet ∈ e n → ∃ q ∈ Z n, Nxt q s (e n) o.toZFSet b.toZFSet} ⟨_, place_lt.mpr ξ.2, hξ⟩
      refine ⟨b.toZFSet, (ks _ _).mpr ⟨ho, Ordinal.toZFSet_mem_toZFSet_iff.mpr h1, h2, fun ξ' hξ' k => ?_⟩⟩
      obtain ⟨b', l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ'
      exact h3 b' ⟨l.trans h1, k⟩ l
  -- the values of the names at s
  have val (n : ℕ) : ∃ q v, ZFSet.pair q v ∈ x n ∧ ∀ i ζ, ZFSet.pair i ζ ∈ q → i ∈ e n ∧ ZFSet.pair i ζ ∈ s := by
    obtain ⟨q, hq, kq⟩ := part n (place a₀) fun i hi _ => tot i hi
    obtain ⟨v, hv⟩ := (st n).full q hq fun i hi => by
      obtain ⟨a, ha, rfl⟩ := oe hi
      obtain ⟨ξ, hξ⟩ := tot a ha
      exact ⟨ξ, (kq _ _).mpr ⟨hi, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, hξ⟩⟩
    exact ⟨q, v, hv, fun i ζ h => ⟨((kq i ζ).mp h).1, ((kq i ζ).mp h).2.2⟩⟩
  choose q v hv kq using val
  obtain ⟨y, ⟨n, rfl⟩, h⟩ := WellFounded.has_min ZFSet.mem_wf (range v) ⟨_, 0, rfl⟩
  refine h _ ⟨n+1, rfl⟩ (ds n _ _ _ _ (hv n) (hv (n+1)) fun i ξ ξ' h1 h2 => ?_)
  obtain ⟨o, -, rfl⟩ := oe (kq n i ξ h1).1
  exact fu o ξ ξ' (kq n _ _ h1).2 (kq (n+1) _ _ h2).2

end Inner
end Stg
end LogicUnity.CrossRepo.MainCoitPart
