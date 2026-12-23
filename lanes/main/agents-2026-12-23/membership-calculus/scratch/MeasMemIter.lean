import MeasMemUndec
import MeasMemFree
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStepSucc

/-!
# Patterns without quantifiers in the iterates

`siter_rich`: the iterates M_I with the points κ_i satisfy `Rich`; the ordinals used are the elements of the image of κ. `free_iff`:
**a finite diagram of membership, "is a point" and "is in V" occurs in M_I iff it satisfies the conditions `Dia`**. In these the index order
I enters only through "there are not more points than indices" (`free_transfer`). `free_plain`: without points and V every diagram without
cycles occurs. `qf_iff`: the same for signed and incomplete patterns.

`no_least`: for patterns with x ≠ y there are no least copies, whatever linear order of the sets is used.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v a b

theorem suc_iff {S : Str.{v}} {x y : S.M} : S.Suc x y ↔ ∀ z, S.E z y ↔ S.E z x ∨ z = x :=
  ⟨fun h z => ⟨h.2.2 z, fun k => k.elim (h.2.1 z) fun e => e ▸ h.1⟩, fun h => ⟨(h x).mpr (.inr rfl), fun z k => (h z).mpr (.inl k), fun z => (h z).mp⟩⟩

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-! ### The measure -/

theorem lev_insert {a : Ordinal.{u}} {x y : ZFSet.{u}} (hx : x ∈ Lev V a) (hy : y ∈ Lev V a) : insert x y ∈ Lev V (Order.succ a) := by
  obtain ⟨s, hs, e⟩ := lev_cut (V := V) (a := a) (or' (eq' 2 0) (mem' 2 1) : F 3) ![⟨x, hx⟩, ⟨y, hy⟩]
  have : s = insert x y := by
    ext z
    rw [e, ZFSet.mem_insert_iff]
    constructor
    · rintro ⟨h, k⟩
      rw [In', tr_or] at k
      exact k.imp (congrArg Subtype.val) id
    · intro h
      have hz : z ∈ Lev V a := h.elim (fun e => e ▸ hx) fun h => lev_transitive (V := V) _ _ hy _ h
      refine ⟨hz, ?_⟩; rw [In', tr_or]
      exact h.imp (fun e => Subtype.ext e) id
  exact this ▸ hs

/-- Separation for sets, with one parameter. -/
theorem lev_sep (hE : Ample (typeLT A)) (c : A) {B p : ZFSet.{u}} (hB : B ∈ Lev V (typeLT A)) (hp : p ∈ Lev V (typeLT A))
    {R : ∀ S : Str.{u+1}, (Fin 2 → S.M) → Prop} (hR : Bd 2 R) : ∃ g ∈ Lev V (typeLT A), ∀ z, z ∈ g ↔ z ∈ B ∧ R (ZV V) ![p, z] := by
  obtain ⟨g, hg, k⟩ := sfun_sep (c := c) (n := 0) (k := 1) hE (F := fun _ _ => p) (fun _ => sfun_const₀ hE hp) (sfun_const₀ hE hB) hR
  refine ⟨g Fin.elim0, hg.into _, fun z => (k _ z).trans (and_congr_right fun _ => iff_of_eq (congrArg (R (ZV V)) ?_))⟩
  funext i; fin_cases i <;> rfl

variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
include hE H

theorem kap_big : (place c).toZFSet ∈ V := by
  rcases H.ultra _ (lev_kap hE) (fun _ h => h) with h | h
  · exact h
  · refine (H.empty ?_).elim
    have : (place c).toZFSet \ (place c).toZFSet = (∅ : ZFSet.{u}) := (ZFSet.eq_empty _).mpr fun z hz => by
      rw [ZFSet.mem_sdiff] at hz; exact hz.2 hz.1
    rwa [this] at h

theorem kap_nomax {a : Ordinal.{u}} (h : a < place c) : Order.succ a < place c := by
  have k := H.tail a h
  by_contra l
  refine H.empty ?_
  convert k using 1
  refine ((ZFSet.eq_empty _).mpr fun z hz => ?_).symm
  obtain ⟨h1, h2⟩ := ZFSet.mem_sep.mp hz
  obtain ⟨x, rfl⟩ := mem_kap.mp h1
  rw [Ordinal.toZFSet_mem_toZFSet_iff] at h2
  exact l ((Order.succ_le_of_lt h2).trans_lt (place_lt.mpr x.2))

theorem kap_pos : 0 < place c := by
  by_contra h
  have h0 : place c = 0 := le_antisymm (not_lt.mp h) zero_le
  have := kap_big hE H
  rw [h0] at this
  refine H.empty ?_
  convert this using 1
  refine ((ZFSet.eq_empty _).mpr fun z hz => ?_).symm
  rw [Ordinal.mem_toZFSet_iff] at hz
  obtain ⟨a, ha, -⟩ := hz
  exact not_lt_zero ha

/-- No ordinal below κ is in V. -/
theorem ord_small {a : Ordinal.{u}} (h : a < place c) : a.toZFSet ∉ V := fun k => by
  have la : a.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (h.trans (typein_lt_type _ c))
  obtain ⟨g, hg, e⟩ := lev_sep (V := V) hE c (lev_kap hE) la (R := fun S x => S.E (x 0) (x 1)) (Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)
  have eg : g = ZFSet.sep (fun x => a.toZFSet ∈ x) (place c).toZFSet := by
    ext z; rw [e, ZFSet.mem_sep]; exact Iff.rfl
  have := H.inter _ la _ hg k (eg ▸ H.tail a h)
  refine H.empty ?_
  convert this using 1
  refine ((ZFSet.eq_empty _).mpr fun z hz => ?_).symm
  rw [ZFSet.mem_inter, e] at hz
  exact ZFSet.mem_asymm hz.1 hz.2.2

/-- V does not depend on one element. -/
theorem big_del {x y : ZFSet.{u}} (hx : x ∈ Lev V (typeLT A)) (kx : x ∈ V) (hy : y ∈ (place c).toZFSet) {g : ZFSet.{u}} (hg : g ∈ Lev V (typeLT A))
    (e : ∀ z, z ∈ g ↔ z ∈ x ∧ z ≠ y) : g ∈ V := by
  have tr := lev_transitive (V := V) (typeLT A)
  have ly := tr _ (lev_kap (c := c) hE) _ hy
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  rcases H.ultra g hg fun z hz => H.sub x kx ((e z).mp hz).1 with h | h
  · exact h
  -- x without g is at most {a}
  obtain ⟨t, ht, et⟩ := lev_sep (V := V) hE c (lev_kap hE) ly (R := fun S x => S.E (x 0) (x 1)) (Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)
  have eg : t = ZFSet.sep (fun x => a.toZFSet ∈ x) (place c).toZFSet := by
    ext z; rw [et, ZFSet.mem_sep]; exact Iff.rfl
  obtain ⟨d, hd, ed⟩ := lev_sep (V := V) hE c (lev_kap hE) hg (R := fun S x => ¬ S.E (x 1) (x 0)) (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩).not
  have e' : d = (place c).toZFSet \ g := by ext z; rw [ed, ZFSet.mem_sdiff]; exact Iff.rfl
  obtain ⟨w, hw, ew⟩ := lev_sep (V := V) hE c hx hg (R := fun S x => ¬ S.E (x 1) (x 0)) (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩).not
  have hw' : w ∈ V := by
    have := H.inter _ hx _ hd kx (e' ▸ h)
    convert this using 1
    ext z; rw [ew, ZFSet.mem_inter, ed]
    exact ⟨fun k => ⟨k.1, H.sub x kx k.1, k.2⟩, fun k => ⟨k.1, k.2.2⟩⟩
  have := H.inter _ hw _ ht hw' (eg ▸ H.tail a ha)
  refine (H.empty ?_).elim
  convert this using 1
  refine ((ZFSet.eq_empty _).mpr fun z hz => ?_).symm
  rw [ZFSet.mem_inter, ew, et] at hz
  have hz1 : z = a.toZFSet := by_contra fun ne => hz.1.2 ((e z).mpr ⟨hz.1.1, ne⟩)
  have hz2 : a.toZFSet ∈ z := hz.2.2
  exact ZFSet.mem_irrefl _ (hz1 ▸ hz2)

/-! ### Transfer -/

variable {I : Type u} [LinearOrder I]

/-- What is true of all sets is true in M_I. -/
theorem all_true {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (h : ∀ x, Q (ZV V) x) (x : Fin n → SIter hE H I) :
    Q (siterS hE H I) x := by
  choose F e using fun k => exists_cl hE H (x k)
  obtain rfl : (fun k => SIter.cl hE H (F k)) = x := funext e
  exact (los_bd hE H hQ F).mpr (ae_of_forall _ fun s => h _)

/-- What is true of κ is true of its image. -/
theorem kap_true {Q : ∀ S : Str.{u+1}, S.M → Prop} (hQ : Bd 1 fun S x => Q S (x 0)) (h : Q (ZV V) (place c).toZFSet) :
    Q (siterS hE H I) (SIter.kap hE H I) := by
  obtain ⟨φ, e⟩ := hQ
  exact (e (siterS hE H I) fun _ => SIter.kap hE H I).mpr ((cst_sat hE H (I := I) φ fun _ => ⟨_, lev_kap (c := c) hE⟩).mpr ((e _ _).mp h))

theorem lg_fin {n : ℕ} {T : Fin n → Set (I → Iio c)} (h : ∀ i, Lg hE H I (T i)) : Lg hE H I {s | ∀ i, s ∈ T i} := by
  induction n with
  | zero => exact ae_of_forall _ fun s i => i.elim0
  | succ n ih => exact AE.mono (AE.inter (h 0) (ih fun i => h i.succ)) fun s hs => Fin.cases hs.1 hs.2

theorem siter_ext {x y : SIter hE H I} (h : ∀ z, SIter.mem hE H I z x ↔ SIter.mem hE H I z y) : x = y := by
  have hQ : Bd.{u+1} 2 fun S x => ((∀ z, S.E z (x 0) → S.E z (x 1)) ∧ ∀ z, S.E z (x 1) → S.E z (x 0)) → x 0 = x 1 :=
    ((Bd.all (Q := fun S x z => S.E z (x 1)) ⟨0, fun _ _ => rfl⟩ (.mem .last ⟨Fin.castSucc 1, fun _ _ => rfl⟩)).and
      (Bd.all (Q := fun S x z => S.E z (x 0)) ⟨1, fun _ _ => rfl⟩ (.mem .last ⟨Fin.castSucc 0, fun _ _ => rfl⟩))).imp (.eq ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)
  exact all_true hE H hQ (fun x k => ZFSet.ext fun z => ⟨k.1 z, k.2 z⟩) ![x, y] ⟨fun z => (h z).mp, fun z => (h z).mpr⟩

/-- Points are limits. -/
theorem pt_lim (i : I) : (∃ z, SIter.mem hE H I z (SIter.pt hE H i)) ∧
    ∀ x, SIter.mem hE H I x (SIter.pt hE H i) → ∃ y, SIter.mem hE H I y (SIter.pt hE H i) ∧ (siterS hE H I).Suc x y := by
  let σ : PUnit.{u+1} → I := fun _ => i
  have hσ : StrictMono σ := fun a b l => absurd l (lt_irrefl _)
  let ρ : PEmpty.{u+1} → PUnit.{u+1} := fun x => x.elim
  have hρ : StrictMono ρ := fun a => a.elim
  have hl : ∀ a, ρ a < PUnit.unit := fun a => a.elim
  have el (p) := seed_elements hE H hρ hl (fun j => .inl rfl) p
  have co {a : Ordinal.{u}} (ha : a < place c) : SIter.mem hE H _ (SIter.map hE H hρ (SIter.cst hE H PEmpty.{u+1}
      ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans (typein_lt_type _ c))⟩)) (SIter.pt hE H PUnit.unit) :=
    (el _).mpr ⟨_, (cst_mem hE H _ _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha), rfl⟩
  have key : (∃ z, SIter.mem hE H _ z (SIter.pt hE H PUnit.unit.{u+1}) ∧ z = z) ∧
      ∀ x, SIter.mem hE H _ x (SIter.pt hE H PUnit.unit.{u+1}) → ∃ y, SIter.mem hE H _ y (SIter.pt hE H PUnit.unit) ∧ (siterS hE H PUnit.{u+1}).Suc x y := by
    refine ⟨⟨_, co (kap_pos hE H), rfl⟩, fun x hx => ?_⟩
    obtain ⟨q, hq, rfl⟩ := (el x).mp hx
    obtain ⟨⟨z, hz⟩, rfl⟩ := (cst_bijective hE H PEmpty.{u+1}).2 q
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ((cst_mem hE H _ _).mp hq)
    refine ⟨_, co (kap_nomax hE H ha), ?_⟩
    have b : Bd.{u+1} 2 fun S x => S.Suc (x 0) (x 1) := bd_suc ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩
    obtain ⟨φ, e⟩ := b
    refine (e _ ![_, _]).mpr ?_
    refine (iff_of_eq (congrArg (φ.Sat _) ?_)).mp ((cst_sat hE H φ ![⟨_, hz⟩, ⟨(Order.succ a).toZFSet, (ord_mem _ _).mpr ((kap_nomax hE H ha).trans (typein_lt_type _ c))⟩]).mpr ((e _ _).mp ?_))
    · funext i; fin_cases i <;> rfl
    · refine sucZ.mpr ?_
      exact Ordinal.toZFSet_add_one a
  have b : Bd.{u+1} 1 fun S p => (∃ z, S.E z (p 0) ∧ z = z) ∧ ∀ x, S.E x (p 0) → ∃ y, S.E y (p 0) ∧ S.Suc x y :=
    (Bd.ex (Q := fun S p z => z = z) ⟨0, fun _ _ => rfl⟩ (.eq .last .last)).and
      (Bd.all (Q := fun S p x => ∃ y, S.E y (p 0) ∧ S.Suc x y) ⟨0, fun _ _ => rfl⟩
        (Bd.ex (Q := fun S p y => S.Suc (p (Fin.last 1)) y) ⟨Fin.castSucc 0, fun _ _ => rfl⟩ (bd_suc Vr.last.up .last)))
  have := (map_bd hE H hσ b fun _ => SIter.pt hE H PUnit.unit).mpr key
  exact ⟨this.1.imp fun _ h => h.1, this.2⟩

/-- **The iterates satisfy the axioms.** -/
theorem siter_rich : Rich (siterS hE H I) I (fun x => SIter.mem hE H I x (SIter.kap hE H I)) (SIter.pt hE H) := by
  have v {n : ℕ} (i : Fin n) : Vr.{u+1} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have hV := ((normalAt_iff hE).mp H).1
  have hm := ((normalAt_iff hE).mp H).2
  have two (a b : SIter hE H I) : ∃ (n : ℕ) (α : Fin n → I) (f g : (Fin n → Iio c) → ZFSet.{u}) (hf : SFun V f) (hg : SFun V g),
      a = SIter.cl hE H ⟨fun s => f (s ∘ α), n, f, α, hf, rfl⟩ ∧ b = SIter.cl hE H ⟨fun s => g (s ∘ α), n, g, α, hg, rfl⟩ := by
    obtain ⟨F, rfl⟩ := exists_cl hE H a
    obtain ⟨G, rfl⟩ := exists_cl hE H b
    obtain ⟨n, α, f, hf, e⟩ := sname_common hV hE hm ![F.1, G.1] (Fin.cases F.2 (Fin.cases G.2 fun i => i.elim0))
    exact ⟨n, α, f 0, f 1, hf 0, hf 1, congrArg _ (Subtype.ext (e 0)), congrArg _ (Subtype.ext (e 1))⟩
  refine ⟨fun n x => ?_, ?_, ?_, ?_, ?_, pt_kap hE H, fun i j => pt_lt hE H, fun i => (pt_lim hE H i).1, fun i x y hx _ hy => ?_, fun a b => ?_,
    fun p z hp hz => ?_, fun p hp hk => ?_, ⟨SIter.kap hE H I, (cst_big hE H _).mpr (kap_big hE H), fun z => Iff.rfl⟩, fun p y hp hy => ?_⟩
  · -- no cycles
    classical
    choose F e using fun k => exists_cl hE H (x k)
    obtain rfl : (fun k => SIter.cl hE H (F k)) = x := funext e
    have h : Lg hE H I {s | ∀ i, s ∈ {s | ∀ j, s ∈ {s | SIter.mem hE H I (SIter.cl hE H (F i)) (SIter.cl hE H (F j)) → (F i).1 s ∈ (F j).1 s}}} :=
      lg_fin hE H fun i => lg_fin hE H fun j => by
        by_cases k : SIter.mem hE H I (SIter.cl hE H (F i)) (SIter.cl hE H (F j))
        · exact AE.mono k fun s hs _ => hs
        · exact ae_of_forall _ fun s l => (k l).elim
    obtain ⟨s, hs⟩ := (inner (hE.limC (pos_type c)) hm).ae_ne h
    refine ⟨fun i => (Finset.univ.filter fun k => ((F k).1 s).rank < ((F i).1 s).rank).card, fun i j k => Finset.card_lt_card ?_⟩
    have l := ZFSet.rank_lt_of_mem (hs i j k)
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk => ?_, fun e => ?_⟩
    · rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans l⟩
    · have : i ∈ Finset.univ.filter fun k => ((F k).1 s).rank < ((F i).1 s).rank := e ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩
      exact lt_irrefl _ (Finset.mem_filter.mp this).2
  · have := kap_true hE H (I := I) (Q := fun S k => ∀ x, S.E x k → ∀ y, S.E y k → S.E x y ∨ x = y ∨ S.E y x)
      (Bd.all (Q := fun S x a => ∀ y, S.E y (x 0) → S.E a y ∨ a = y ∨ S.E y a) (v 0) (Bd.all (Q := fun S x y => S.E (x 1) y ∨ x 1 = y ∨ S.E y (x 1)) (v 0)
        ((Bd.mem (v 1) (v 2)).or ((Bd.eq (v 1) (v 2)).or (.mem (v 2) (v 1)))))) fun x hx y hy => by
          obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
          obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
          exact (lt_trichotomy a b).imp Ordinal.toZFSet_mem_toZFSet_iff.mpr (Or.imp (congrArg _) Ordinal.toZFSet_mem_toZFSet_iff.mpr)
    exact fun x y hx hy => this x hx y hy
  · have := kap_true hE H (I := I) (Q := fun S k => ∀ z, S.E z k → ∀ y, S.E y z → S.E y k ∧ ∀ x, S.E x y → S.E x z)
      (Bd.all (Q := fun S x z => ∀ y, S.E y z → S.E y (x 0) ∧ ∀ w, S.E w y → S.E w z) (v 0)
        (Bd.all (Q := fun S x y => S.E y (x 0) ∧ ∀ w, S.E w y → S.E w (x 1)) (v 1)
          ((Bd.mem (v 2) (v 0)).and (Bd.all (Q := fun S x w => S.E w (x 1)) (v 2) (.mem (v 3) (v 1)))))) fun z hz y hy => by
          obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
          obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
          refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hb.trans ha), fun x hx => ?_⟩
          obtain ⟨d, hd, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hd.trans hb)
    exact fun y z hz hy => this z hz y hy
  · obtain ⟨o, h, k⟩ := kap_true hE H (I := I) (Q := fun S k => ∃ o, S.E o k ∧ S.Emp o) (Bd.ex (Q := fun S _ o => S.Emp o) (v 0) (bd_emp .last))
      ⟨num 0, by
        have := Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_pos hE H)
        rwa [Ordinal.toZFSet_zero] at this, empZ.mpr rfl⟩
    exact ⟨o, h, k⟩
  · have := kap_true hE H (I := I) (Q := fun S k => ∀ x, S.E x k → ∃ y, S.E y k ∧ S.Suc x y)
      (Bd.all (Q := fun S p x => ∃ y, S.E y (p 0) ∧ S.Suc x y) (v 0) (Bd.ex (Q := fun S p y => S.Suc (p 1) y) (v 0) (bd_suc (v 1) (v 2)))) fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact ⟨(Order.succ a).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_nomax hE H ha), sucZ.mpr (Ordinal.toZFSet_add_one a)⟩
    exact fun x hx => (this x hx).imp fun y h => ⟨h.1, suc_iff.mp h.2⟩
  · obtain ⟨y', h, k⟩ := (pt_lim hE H i).2 x hx
    have : y = y' := siter_ext hE H fun z => (hy z).trans (suc_iff.mp k z).symm
    exact this ▸ h
  · obtain ⟨n, α, f, g, hf, hg, rfl, rfl⟩ := two a b
    have hF : ∀ i, SFun V ((![f, g] : Fin 2 → _) i) := Fin.cases hf (Fin.cases hg fun i => i.elim0)
    obtain ⟨d, -, -, kd⟩ := sfun_bound hE hF c
    obtain ⟨d', cd', ld, -⟩ := sfun_bound hE hF d
    have b : Bd.{u+1} 3 fun S x => S.E (x 0) (x 2) ∧ (∀ z, S.E z (x 1) → S.E z (x 2)) ∧ ∀ z, S.E z (x 2) → z = x 0 ∨ S.E z (x 1) :=
      (Bd.mem (v 0) (v 2)).and ((Bd.all (Q := fun S x z => S.E z (x 2)) (v 1) (.mem (v 3) (v 2))).and
        (Bd.all (Q := fun S x z => z = x 0 ∨ S.E z (x 1)) (v 2) ((Bd.eq (v 3) (v 0)).or (.mem (v 3) (v 1)))))
    have hG : SFun V fun s => insert (f s) (g s) := by
      refine sfun_def hE (k := 1) hF (d := d') (fun s => lev_mono (cd'.limit.succ_lt ld).le (lev_insert (kd 0 s) (kd 1 s))) b fun s y => ?_
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ZFSet.ext fun z => ?_
        rw [ZFSet.mem_insert_iff]
        exact ⟨h3 z, fun h => h.elim (fun e => e ▸ h1) (h2 z)⟩
      · rintro rfl
        exact ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), fun z h => ZFSet.mem_insert_iff.mpr (.inr h), fun z h => ZFSet.mem_insert_iff.mp h⟩
    refine ⟨SIter.cl hE H ⟨fun s => insert (f (s ∘ α)) (g (s ∘ α)), n, _, α, hG, rfl⟩, ?_⟩
    have := (los_bd hE H b ![⟨fun s => f (s ∘ α), n, f, α, hf, rfl⟩, ⟨fun s => g (s ∘ α), n, g, α, hg, rfl⟩,
      ⟨fun s => insert (f (s ∘ α)) (g (s ∘ α)), n, _, α, hG, rfl⟩]).mpr (ae_of_forall _ fun s =>
        ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), fun z h => ZFSet.mem_insert_iff.mpr (.inr h), fun z h => ZFSet.mem_insert_iff.mp h⟩)
    exact fun z => ⟨this.2.2 z, fun h => h.elim (fun e => e ▸ this.1) (this.2.1 z)⟩
  · obtain ⟨P, rfl⟩ := exists_cl hE H p
    obtain ⟨Z, rfl⟩ := exists_cl hE H z
    have h1 : Lg hE H I {s | P.1 s ∈ V} := hp
    have h2 : Lg hE H I {s | Z.1 s ∈ P.1 s} := hz
    exact (AE.mono (AE.inter h1 h2) fun s hs => H.sub _ hs.1 hs.2 : Lg hE H I {s | Z.1 s ∈ (place c).toZFSet})
  · obtain ⟨P, rfl⟩ := exists_cl hE H p
    have h1 : Lg hE H I {s | P.1 s ∈ V} := hp
    have h2 : Lg hE H I {s | P.1 s ∈ (place c).toZFSet} := hk
    obtain ⟨s, hs⟩ := (inner (hE.limC (pos_type c)) hm).ae_ne (AE.inter h1 h2)
    obtain ⟨a, ha, e⟩ := Ordinal.mem_toZFSet_iff.mp hs.2
    have h3 : P.1 s ∈ V := hs.1
    exact ord_small hE H ha (e ▸ h3)
  · obtain ⟨n, α, f, g, hf, hg, rfl, rfl⟩ := two p y
    obtain ⟨w, hw, ew⟩ := sfun_sep hE (k := 1) (F := fun _ => g) (fun _ => hg) hf (R := fun S x => ¬ x 1 = x 0) (Bd.eq (v 1) (v 0)).not
    refine ⟨SIter.cl hE H ⟨fun s => w (s ∘ α), n, w, α, hw, rfl⟩, ?_, ?_⟩
    · have h1 : Lg hE H I {s | f (s ∘ α) ∈ V} := hp
      have h2 : Lg hE H I {s | g (s ∘ α) ∈ (place c).toZFSet} := hy
      exact (AE.mono (AE.inter h1 h2) fun s hs => big_del hE H (hf.into _) hs.1 hs.2 (hw.into _) fun z => ew _ z : Lg hE H I {s | w (s ∘ α) ∈ V})
    · have b : Bd.{u+1} 3 fun S x => (∀ z, S.E z (x 2) → S.E z (x 0) ∧ ¬ z = x 1) ∧ ∀ z, S.E z (x 0) → ¬ z = x 1 → S.E z (x 2) :=
        (Bd.all (Q := fun S x z => S.E z (x 0) ∧ ¬ z = x 1) (v 2) ((Bd.mem (v 3) (v 0)).and (Bd.eq (v 3) (v 1)).not)).and
          (Bd.all (Q := fun S x z => ¬ z = x 1 → S.E z (x 2)) (v 0) ((Bd.eq (v 3) (v 1)).not.imp (.mem (v 3) (v 2))))
      have := (los_bd hE H b ![⟨fun s => f (s ∘ α), n, f, α, hf, rfl⟩, ⟨fun s => g (s ∘ α), n, g, α, hg, rfl⟩,
        ⟨fun s => w (s ∘ α), n, w, α, hw, rfl⟩]).mpr (ae_of_forall _ fun s => ⟨fun z h => (ew _ z).mp h, fun z h k => (ew _ z).mpr ⟨h, k⟩⟩)
      exact fun z => ⟨this.1 z, fun h => this.2 z h.1 h.2⟩

/-- **Which finite diagrams of membership, points and V occur in M_I.** -/
theorem free_iff {n : ℕ} (E : Fin n → Fin n → Prop) (Pn Bn : Fin n → Prop) :
    (∃ x, Shows E Pn Bn (siterS hE H I) (SIter.pt hE H) x) ↔ Dia E Pn Bn I := (siter_rich hE H).dia_iff

/-- Only the number of indices matters: a diagram that occurs along I occurs along every J with an injective map from I
to J. -/
theorem free_transfer {n : ℕ} {E : Fin n → Fin n → Prop} {Pn Bn : Fin n → Prop} (h : ∃ x, Shows E Pn Bn (siterS hE H I) (SIter.pt hE H) x)
    {J : Type u} [LinearOrder J] (g : I ↪ J) : ∃ x, Shows E Pn Bn (siterS hE H J) (SIter.pt hE H) x := by
  obtain ⟨h1, h2, h3, h4, σ, hσ⟩ := (free_iff hE H E Pn Bn).mp h
  exact (free_iff hE H E Pn Bn).mpr ⟨h1, h2, h3, h4, g ∘ σ, g.injective.comp hσ⟩

/-- **Without points and V every diagram without cycles occurs.** -/
theorem free_plain {n : ℕ} (E : Fin n → Fin n → Prop) :
    (∃ x, Shows E (fun _ => False) (fun _ => False) (siterS hE H I) (SIter.pt hE H) x) ↔ ∃ r : Fin n → ℕ, ∀ i j, E i j → r i < r j := by
  rw [free_iff]
  have no (i) (o : Od E (fun _ => False) (fun _ => False) i) : False := by
    induction o with
    | pt h => exact h
    | dn _ _ ih => exact ih
    | big _ h => exact h
  exact ⟨fun h => h.rank, fun h => ⟨h, fun i j k => (no i k).elim, fun i j k h => (no k h).elim, fun j b => b.elim, fun k => k.2.elim, fun k => k.2.elim⟩⟩

/-- **All conditions without quantifiers**, signed or not, complete or not: a condition W on equality, membership, "is a point" and "is in
V" between n sets of M_I can be satisfied iff it holds in a diagram with at most n nodes that satisfies `Dia`. There are finitely many
of these. -/
theorem qf_iff {n : ℕ} (W : (Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) → (Fin n → Prop) → (Fin n → Prop) → Prop) :
    (∃ x : Fin n → SIter hE H I, W (fun i j => x i = x j) (fun i j => SIter.mem hE H I (x i) (x j)) (fun i => ∃ k, x i = SIter.pt hE H k)
      fun i => SIter.big hE H I (x i)) ↔
    ∃ k ≤ n, ∃ (q : Fin n → Fin k) (E : Fin k → Fin k → Prop) (Pn Bn : Fin k → Prop), Dia E Pn Bn I ∧
      W (fun i j => q i = q j) (fun i j => E (q i) (q j)) (fun i => Pn (q i)) fun i => Bn (q i) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    let e : Set.range x ≃ Fin (Fintype.card (Set.range x)) := Fintype.equivFin _
    let y : Fin (Fintype.card (Set.range x)) → SIter hE H I := fun a => (e.symm a).1
    let q : Fin n → Fin (Fintype.card (Set.range x)) := fun i => e ⟨x i, i, rfl⟩
    have yq (i) : y (q i) = x i := by simp [y, q]
    have yi : Function.Injective y := fun a b k => e.symm.injective (Subtype.ext k)
    refine ⟨_, (Fintype.card_range_le x).trans (Fintype.card_fin n).le, q, fun a b => SIter.mem hE H I (y a) (y b), fun a => ∃ k, y a = SIter.pt hE H k,
      fun a => SIter.big hE H I (y a), (free_iff hE H _ _ _).mp ⟨y, yi, fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, ?_⟩
    simp only [yq]
    have : (fun i j => q i = q j) = fun i j => x i = x j := funext fun i => funext fun j => propext (by rw [← yi.eq_iff, yq, yq])
    rw [this]; exact hx
  · rintro ⟨k, -, q, E, Pn, Bn, h, hW⟩
    obtain ⟨y, s⟩ := (free_iff hE H E Pn Bn).mpr h
    refine ⟨y ∘ q, ?_⟩
    have h1 : (fun i j => (y ∘ q) i = (y ∘ q) j) = fun i j => q i = q j := funext fun i => funext fun j => propext s.inj.eq_iff
    have h2 : (fun i j => SIter.mem hE H I ((y ∘ q) i) ((y ∘ q) j)) = fun i j => E (q i) (q j) := funext fun i => funext fun j => propext (s.mem _ _)
    have h3 : (fun i => ∃ k, (y ∘ q) i = SIter.pt hE H k) = fun i => Pn (q i) := funext fun i => propext (s.pts _)
    have h4 : (fun i => SIter.big hE H I ((y ∘ q) i)) = fun i => Bn (q i) := funext fun i => propext (s.bigs _)
    exact (iff_of_eq (congr (congr (congr (congrArg W h1) h2) h3) h4)).mpr hW

end Iterates

/-- **No least copies for x ≠ y**: in no linear order with at least two elements does the pattern "x ≠ y" have a pointwise least copy. -/
theorem no_least {M : Type v} [LinearOrder M] [Nontrivial M] : ¬ ∃ c : Fin 2 → M, c 0 ≠ c 1 ∧ ∀ d : Fin 2 → M, d 0 ≠ d 1 → c ≤ d := by
  rintro ⟨c, h, k⟩
  have := k ![c 1, c 0] h.symm
  exact h (le_antisymm (this 0) (this 1))

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.free_iff
#print axioms LogicUnity.CrossRepo.MainCoitPart.free_plain
#print axioms LogicUnity.CrossRepo.MainCoitPart.no_least
#print axioms LogicUnity.CrossRepo.MainCoitPart.qf_iff
