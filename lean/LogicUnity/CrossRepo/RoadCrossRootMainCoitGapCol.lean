import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapDis

/-!
# From a good node to a small level

`node_fun`: X is an elementary part of L_m[V] with κ and R' in it, X ∩ κ = ξ, and R' has the same pairs of ordinals < ξ as a well-founded R. Then X contains ordinals u(a), a < ξ, with u(a) ∈ u(b) if (a, b) ∈ R.
`small_of`: **a good node p at ξ, a set A in its hull and countably many well-founded relations R_k ∈ L_m[V] on ordinals give a small level at ξ** that contains A ∩ ξ, as a large set iff A ∈ U, and for each k sets u(a), a < ξ, in the order of R_k.
Here a sequence of good nodes is taken that has all R_k; the small level is the collapse of a small elementary part of the union of the hulls. So its iterates along well-orders are well-founded: it is mapped into one level of U.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (Sp fam SmL sp_elm sp_card)
open Dis Mix Bnd
open Mny (kap_lim om_kap exists_big)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Gap

/-- **Witnesses in an elementary part.** -/
theorem elm_wit {V X : Set ZFSet.{u}} {δ : Ordinal.{u}} (L : Order.IsSuccLimit δ) (E : Elm V (Lev V δ) X) {n : ℕ} {Q : LvR.{u} (n+1)} (hQ : UF (n+1) Q) (v : Fin n → Lev V δ) (hv : ∀ i, (v i).1 ∈ X)
    (ex : ∃ y, Q V δ (Fin.snoc v y : Fin (n+1) → Lev V δ)) : ∃ y : Lev V δ, y.1 ∈ X ∧ Q V δ (Fin.snoc v y : Fin (n+1) → Lev V δ) := by
  obtain ⟨φ, hφ⟩ := hQ
  obtain ⟨s, E⟩ := E
  obtain ⟨y, hy⟩ := ex
  have h1 := (E n (ex' fun _ => φ) fun i => ⟨(v i).1, hv i⟩).mpr ((in_ex _ _).mpr ⟨y, (hφ _ _ L _).mp hy⟩)
  obtain ⟨z, hz⟩ := (in_ex _ _).mp h1
  refine ⟨⟨z.1, s z.2⟩, z.2, (hφ _ _ L _).mpr (Eq.mp (congrArg _ (funext fun i => ?_)) ((E _ φ _).mp hz))⟩
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-! ### The formulas -/

def OrU : LvR.{u} 3 := fun V δ v => (∀ x : Lev V δ, x.1 ∈ (v 0).1 → ∃ o : Lev V δ, ZFSet.pair x.1 o.1 ∈ (v 2).1) ∧
  ∀ x o : Lev V δ, ZFSet.pair x.1 o.1 ∈ (v 2).1 → x.1 ∈ (v 0).1 ∧ o.1.IsOrdinal ∧ ∀ y : Lev V δ, y.1 ∈ (v 0).1 → ZFSet.pair y.1 x.1 ∈ (v 1).1 → ∃ o' : Lev V δ, o'.1 ∈ o.1 ∧ ZFSet.pair y.1 o'.1 ∈ (v 2).1

theorem uf_orU : UF.{u} 3 OrU := by
  refine UF.and (UF.all (Q := fun V δ v (x : Lev V δ) => x.1 ∈ (v 0).1 → ∃ o : Lev V δ, ZFSet.pair x.1 o.1 ∈ (v 2).1) ((UF.mem 3 0).imp (UF.ex (Q := fun V δ v (o : Lev V δ) => ZFSet.pair (v 3).1 o.1 ∈ (v 2).1) (UF.at 2 3 4)))) ?_
  refine UF.all (Q := fun V δ v (x : Lev V δ) => ∀ o : Lev V δ, ZFSet.pair x.1 o.1 ∈ (v 2).1 → x.1 ∈ (v 0).1 ∧ o.1.IsOrdinal ∧ ∀ y : Lev V δ, y.1 ∈ (v 0).1 → ZFSet.pair y.1 x.1 ∈ (v 1).1 → ∃ o' : Lev V δ, o'.1 ∈ o.1 ∧ ZFSet.pair y.1 o'.1 ∈ (v 2).1) ?_
  refine UF.all (n := 4) (Q := fun V δ v (o : Lev V δ) => ZFSet.pair (v 3).1 o.1 ∈ (v 2).1 → (v 3).1 ∈ (v 0).1 ∧ o.1.IsOrdinal ∧ ∀ y : Lev V δ, y.1 ∈ (v 0).1 → ZFSet.pair y.1 (v 3).1 ∈ (v 1).1 → ∃ o' : Lev V δ, o'.1 ∈ o.1 ∧ ZFSet.pair y.1 o'.1 ∈ (v 2).1) ?_
  refine (UF.at 2 3 4).imp ((UF.mem 3 0).and ((uf_ord 4).and ?_))
  refine UF.all (n := 5) (Q := fun V δ v (y : Lev V δ) => y.1 ∈ (v 0).1 → ZFSet.pair y.1 (v 3).1 ∈ (v 1).1 → ∃ o' : Lev V δ, o'.1 ∈ (v 4).1 ∧ ZFSet.pair y.1 o'.1 ∈ (v 2).1) ((UF.mem 5 0).imp ((UF.at 1 5 3).imp ?_))
  exact UF.ex (n := 6) (Q := fun V δ v (o' : Lev V δ) => o'.1 ∈ (v 4).1 ∧ ZFSet.pair (v 5).1 o'.1 ∈ (v 2).1) ((UF.mem 6 4).and (UF.at 2 5 6))

def NoU : LvR.{u} 3 := fun V δ v => (∀ x : Lev V δ, x.1 ∈ (v 2).1 → x.1 ∈ (v 0).1) ∧ (∃ x : Lev V δ, x.1 ∈ (v 2).1) ∧ ∀ x : Lev V δ, x.1 ∈ (v 2).1 → ∃ y : Lev V δ, y.1 ∈ (v 2).1 ∧ ZFSet.pair y.1 x.1 ∈ (v 1).1

theorem uf_noU : UF.{u} 3 NoU := by
  refine UF.and (UF.all (Q := fun V δ v (x : Lev V δ) => x.1 ∈ (v 2).1 → x.1 ∈ (v 0).1) ((UF.mem 3 2).imp (UF.mem 3 0))) (UF.and (UF.ex (Q := fun V δ v (x : Lev V δ) => x.1 ∈ (v 2).1) (UF.mem 3 2)) ?_)
  refine UF.all (Q := fun V δ v (x : Lev V δ) => x.1 ∈ (v 2).1 → ∃ y : Lev V δ, y.1 ∈ (v 2).1 ∧ ZFSet.pair y.1 x.1 ∈ (v 1).1) ((UF.mem 3 2).imp ?_)
  exact UF.ex (n := 4) (Q := fun V δ v (y : Lev V δ) => y.1 ∈ (v 2).1 ∧ ZFSet.pair y.1 (v 3).1 ∈ (v 1).1) ((UF.mem 4 2).and (UF.at 1 4 3))

/-- o is the least value of F at a. -/
def LeU : LvR.{u} 3 := fun V δ v => ZFSet.pair (v 1).1 (v 2).1 ∈ (v 0).1 ∧ ∀ o' : Lev V δ, o'.1 ∈ (v 2).1 → ¬ ZFSet.pair (v 1).1 o'.1 ∈ (v 0).1

theorem uf_leU : UF.{u} 3 LeU :=
  (UF.at 0 1 2).and (UF.all (Q := fun V δ v (o' : Lev V δ) => o'.1 ∈ (v 2).1 → ¬ ZFSet.pair (v 1).1 o'.1 ∈ (v 0).1) ((UF.mem 3 2).imp (UF.at 0 1 3).not))

theorem right_in {V : Set ZFSet.{u}} {δ : Ordinal.{u}} {F a b : ZFSet.{u}} (hF : F ∈ Lev V δ) (h : ZFSet.pair a b ∈ F) : a ∈ Lev V δ ∧ b ∈ Lev V δ :=
  ⟨Mny.left_of (lev_transitive δ) (lev_transitive δ _ hF _ h), right_mem (lev_transitive δ) (lev_transitive δ _ hF _ h)⟩

section Fun
variable {V X : Set ZFSet.{u}} {κ m ξ : Ordinal.{u}} (L : Order.IsSuccLimit m) (κm : κ < m) (E : Elm V (Lev V m) X) (kX : κ.toZFSet ∈ X) (ξκ : ξ < κ) (low : ∀ a < ξ, a.toZFSet ∈ X) (cl : ∀ a < κ, a.toZFSet ∈ X → a < ξ)
include L κm E kX ξκ low cl

/-- **Ordinals in the order of R.** -/
theorem node_fun {R R' : ZFSet.{u}} (hR' : R' ∈ X) (tr : ∀ a < ξ, ∀ b < ξ, ZFSet.pair a.toZFSet b.toZFSet ∈ R ↔ ZFSet.pair a.toZFSet b.toZFSet ∈ R') (wf : WellFounded fun a b : Ordinal.{u} => ZFSet.pair a.toZFSet b.toZFSet ∈ R)
    (len : (∃ F ∈ Lev V m, OrF κ.toZFSet R' F) ∨ ∃ s ∈ Lev V m, NoL κ.toZFSet R' s) :
    ∃ u : Ordinal.{u} → ZFSet.{u}, (∀ a < ξ, u a ∈ X) ∧ ∀ a < ξ, ∀ b < ξ, ZFSet.pair a.toZFSet b.toZFSet ∈ R → u a ∈ u b := by
  have sX := E.choose
  have t := lev_transitive (V := V) m
  let k : Lev V m := ⟨_, (ord_mem _ _).mpr κm⟩
  let r : Lev V m := ⟨R', sX hR'⟩
  rcases len with ⟨F, hF, h1, h2⟩ | ⟨s, hs, h1, ⟨x0, hx0⟩, h3⟩
  · have h0 : OrU V m (Fin.snoc ![k, r] ⟨F, hF⟩ : Fin 3 → Lev V m) := by
      refine ⟨fun x hx => ?_, fun x o h => ?_⟩
      · obtain ⟨o, ho⟩ := h1 x.1 hx
        exact ⟨⟨o, (right_in hF ho).2⟩, ho⟩
      · obtain ⟨h3, h4, h5⟩ := h2 _ _ h
        refine ⟨h3, h4, fun y hy k => ?_⟩
        obtain ⟨o', ho', k'⟩ := h5 _ hy k
        exact ⟨⟨o', (right_in hF k').2⟩, ho', k'⟩
    obtain ⟨F, FX, h1, h2⟩ := elm_wit L E uf_orU ![k, r] (Fin.forall_fin_two.mpr ⟨kX, hR'⟩) ⟨_, h0⟩
    have h1 : ∀ x : Lev V m, x.1 ∈ κ.toZFSet → ∃ o : Lev V m, ZFSet.pair x.1 o.1 ∈ F.1 := h1
    have h2 : ∀ x o : Lev V m, ZFSet.pair x.1 o.1 ∈ F.1 → x.1 ∈ κ.toZFSet ∧ o.1.IsOrdinal ∧ ∀ y : Lev V m, y.1 ∈ κ.toZFSet → ZFSet.pair y.1 x.1 ∈ R' → ∃ o' : Lev V m, o'.1 ∈ o.1 ∧ ZFSet.pair y.1 o'.1 ∈ F.1 := h2
    have ex (a : Ordinal.{u}) : ∃ o : ZFSet.{u}, a < ξ → o ∈ X ∧ ZFSet.pair a.toZFSet o ∈ F.1 ∧ ∀ o' ∈ o, ZFSet.pair a.toZFSet o' ∉ F.1 := by
      by_cases ha : a < ξ
      · obtain ⟨o, ho⟩ := h1 ⟨a.toZFSet, (ord_mem _ _).mpr ((ha.trans ξκ).trans κm)⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ha.trans ξκ))
        obtain ⟨o, ho, mn⟩ := ZFSet.mem_wf.has_min {o | ZFSet.pair a.toZFSet o ∈ F.1} ⟨_, ho⟩
        obtain ⟨y, hy, k1, k2⟩ := elm_wit L E uf_leU ![F, ⟨a.toZFSet, (ord_mem _ _).mpr ((ha.trans ξκ).trans κm)⟩] (Fin.forall_fin_two.mpr ⟨FX, low a ha⟩) ⟨⟨o, (right_in F.2 ho).2⟩, ho, fun o' ho' h => mn o'.1 h ho'⟩
        exact ⟨y.1, fun _ => ⟨hy, k1, fun o' ho' h => k2 ⟨o', t _ y.2 _ ho'⟩ ho' h⟩⟩
      · exact ⟨∅, fun h => absurd h ha⟩
    choose u hu using ex
    refine ⟨u, fun a ha => (hu a ha).1, fun a ha b hb hab => ?_⟩
    obtain ⟨-, a1, a2⟩ := hu a ha
    obtain ⟨-, b1, -⟩ := hu b hb
    have oa {a : Ordinal.{u}} (ha : a < ξ) : a.toZFSet ∈ Lev V m := (ord_mem _ _).mpr ((ha.trans ξκ).trans κm)
    obtain ⟨-, ob, h3⟩ := h2 ⟨_, oa hb⟩ ⟨_, (right_in F.2 b1).2⟩ b1
    obtain ⟨o', ho', k1⟩ := h3 ⟨_, oa ha⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ha.trans ξκ)) ((tr a ha b hb).mp hab)
    have oa' := (h2 ⟨_, oa ha⟩ ⟨_, (right_in F.2 a1).2⟩ a1).2.1
    have oo' := (h2 ⟨_, oa ha⟩ o' k1).2.1
    obtain ⟨i, hi⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp oa'
    obtain ⟨j, hj⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp oo'
    have hi : i.toZFSet = u a := hi
    have le : i ≤ j := not_lt.mp fun l => a2 o'.1 (by rw [← hi, ← hj]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr l) k1
    rcases le.eq_or_lt with e | l
    · rw [← hi, e, hj]; exact ho'
    · refine ob.isTransitive _ ho' ?_
      rw [← hi, ← hj]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  · exfalso
    obtain ⟨s, sX', h1, h2, h3⟩ := elm_wit L E uf_noU ![k, r] (Fin.forall_fin_two.mpr ⟨kX, hR'⟩) ⟨⟨s, hs⟩, fun x hx => h1 hx, ⟨⟨x0, t _ hs _ hx0⟩, hx0⟩, fun x hx => by
      obtain ⟨y, hy, k⟩ := h3 _ hx; exact ⟨⟨y, t _ hs _ hy⟩, hy, k⟩⟩
    have h1 : ∀ x : Lev V m, x.1 ∈ s.1 → x.1 ∈ κ.toZFSet := h1
    have h2 : ∃ x : Lev V m, x.1 ∈ s.1 := h2
    have h3 : ∀ x : Lev V m, x.1 ∈ s.1 → ∃ y : Lev V m, y.1 ∈ s.1 ∧ ZFSet.pair y.1 x.1 ∈ R' := h3
    have od {y : Lev V m} (hy : y.1 ∈ s.1) (yX : y.1 ∈ X) : ∃ a < ξ, y.1 = a.toZFSet := by
      obtain ⟨a, ha, e⟩ := Ordinal.mem_toZFSet_iff.mp (h1 y hy)
      exact ⟨a, cl a ha (e ▸ yX), e.symm⟩
    obtain ⟨x, xX, hx⟩ := elm_wit L E (Q := fun V δ v => (v 1).1 ∈ (v 0).1) (UF.mem 1 0) ![s] (fun _ => by simpa using sX') h2
    obtain ⟨a, ha, ea⟩ := od hx xX
    obtain ⟨b, ⟨hb, hb'⟩, mn⟩ := wf.has_min {a | a < ξ ∧ a.toZFSet ∈ s.1} ⟨a, ha, ea ▸ hx⟩
    have mb : b.toZFSet ∈ Lev V m := (ord_mem _ _).mpr ((hb.trans ξκ).trans κm)
    obtain ⟨y, yX, hy, k⟩ := elm_wit L E (Q := fun V δ v => (v 3).1 ∈ (v 0).1 ∧ ZFSet.pair (v 3).1 (v 2).1 ∈ (v 1).1) ((UF.mem 3 0).and (UF.at 1 3 2)) ![s, r, ⟨_, mb⟩]
      (Fin.forall_fin_succ.mpr ⟨sX', Fin.forall_fin_two.mpr ⟨hR', low b hb⟩⟩) (h3 ⟨_, mb⟩ hb')
    have hy : y.1 ∈ s.1 := hy
    have k : ZFSet.pair y.1 b.toZFSet ∈ R' := k
    obtain ⟨c, hc, e⟩ := od hy yX
    rw [e] at k hy
    exact mn c ⟨hc, hy⟩ ((tr c hc b hb).mpr k)

end Fun

/-! ### The collapse -/

/-- A small level that is mapped into a level of U has well-founded iterates. -/
theorem wf_fam {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {m : Ordinal.{u}} (am : Ample m) (κm : typeLT Ω < m) {W : Set ZFSet.{u}} {ξ d : Ordinal.{u}} {J : Lev W d → Lev (fam U) m} (h : EMap W d (fam U) m J)
    (hk : ∀ x : Lev W d, x.1 = ξ.toZFSet → (J x).1 = (typeLT Ω).toZFSet) : WfAll W ξ d := by
  obtain ⟨A, _, _, c, U', rfl, h1, h2⟩ := amb U κm
  have H := normalAt_ofZ U' (typeLT A)
  revert J; rw [← h2, ← h1]; intro J h hk A' _ _ c' hE' H' eA ec I _ _
  subst eA ec
  exact wf_down am H hE' H' h (Subtype.ext (hk _ rfl)) I (siter_wf_of_common am H I fun S hS => by
    choose Y h1 _ h2 using hS
    obtain ⟨x, hx⟩ := U'.U.nonempty_of_mem (U'.countable Y fun n => (mem_ofZ U' (Y n)).mp (h2 n))
    exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩)

/-- **The collapse of the part that is generated by G**, if this part has no ordinal in [ξ, κ). -/
theorem small_col {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {m : Ordinal.{u}} (lm : LongC (typeLT Ω) m) (κm : typeLT Ω < m) {ξ : Ordinal.{u}} (inf : ω ≤ ξ) (ξκ : ξ < typeLT Ω) {G : Set (Lev (fam U) m)}
    (cG : #G ≤ Cardinal.lift.{u+1} ξ.card) (low : ∀ a < ξ, a.toZFSet ∈ Sp G) (cl : ∀ a < typeLT Ω, a.toZFSet ∈ Sp G → a < ξ) :
    ∃ (W : Set ZFSet.{u}) (d : Ordinal.{u}) (J : Lev W d → Lev (fam U) m), EMap W d (fam U) m J ∧ SmL W ξ d ∧ LongC ξ d ∧ (∀ a < ξ, ∃ x : Lev W d, x.1 = a.toZFSet ∧ (J x).1 = a.toZFSet) ∧ ∀ y : Lev (fam U) m, y ∈ range J ↔ y.1 ∈ Sp G := by
  have hE := lm.ample
  have Lm := lim_m lm κm
  have H := fam_normal U m
  have kG := Sam.sp_kap hE κm H G
  obtain ⟨W, κ', d, J, h, h1, h2, Ld, h4, h5, ⟨h6, h7⟩, h8⟩ := level_of_elm H.sub hE κm (sp_elm hE κm H G) kG
  have fx : ∀ a < ξ, ∃ x : Lev W d, x.1 = a.toZFSet ∧ (J x).1 = a.toZFSet := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
    intro ha
    obtain ⟨x, hx⟩ := (h8 ⟨a.toZFSet, (ord_mem _ _).mpr ((ha.trans ξκ).trans κm)⟩).mpr (low a ha)
    have hx1 : (J x).1 = a.toZFSet := congrArg Subtype.val hx
    refine ⟨x, ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩, hx1⟩
    · have mz := lev_transitive (V := W) d _ x.2 _ hz
      have k := (h.mem ⟨z, mz⟩ x).mp hz
      rw [hx1] at k
      obtain ⟨b, hb, e⟩ := Ordinal.mem_toZFSet_iff.mp k
      obtain ⟨x', e1, e2⟩ := ih b hb (hb.trans ha)
      have : (⟨z, mz⟩ : Lev W d) = x' := h.inj (Subtype.ext (e.symm.trans e2.symm))
      rw [show z = x'.1 from congrArg Subtype.val this, e1]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
    · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨x', e1, e2⟩ := ih b hb (hb.trans ha)
      rw [← e1]
      exact (h.mem x' x).mpr (by rw [e2, hx1]; exact hz)
  have ek : κ' = ξ := by
    refine le_antisymm (le_of_forall_lt fun a ha => ?_) (le_of_forall_lt fun a ha => ?_)
    · let a' : Lev W d := ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans h6)⟩
      have k := (h.mem a' ⟨κ'.toZFSet, (ord_mem _ _).mpr h6⟩).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
      rw [h7] at k
      obtain ⟨b, hb, e⟩ := Ordinal.mem_toZFSet_iff.mp k
      have bξ := cl b hb (e ▸ (h8 _).mp ⟨a', rfl⟩)
      obtain ⟨x, e1, e2⟩ := fx b bξ
      have : a' = x := h.inj (Subtype.ext (e.symm.trans e2.symm))
      have : a.toZFSet = b.toZFSet := (congrArg Subtype.val this).trans e1
      rwa [Ordinal.toZFSet_injective this]
    · obtain ⟨x, e1, e2⟩ := fx a ha
      have := (h.mem x ⟨κ'.toZFSet, (ord_mem _ _).mpr h6⟩).mpr (by rw [h7, e2]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ha.trans ξκ))
      rw [e1] at this; exact Ordinal.toZFSet_mem_toZFSet_iff.mp this
  subst ek
  have hk : ∀ x : Lev W d, x.1 = κ'.toZFSet → (J x).1 = (typeLT Ω).toZFSet := fun x hx => by
    have : x = ⟨κ'.toZFSet, (ord_mem _ _).mpr h6⟩ := Subtype.ext hx
    rw [this]; exact h7
  have ls := h.long Ld Lm H.sub h6 h7 lm
  refine ⟨W, d, J, h, ⟨h6, ?_, ls.ample, h.normal Ld Lm h4 h6 h7 H, wf_fam U hE κm h hk⟩, ls, fx, h8⟩
  have i1 : #(Iio d) ≤ #(Sp G) := Cardinal.mk_le_of_injective (f := fun a => ⟨(J ⟨a.1.toZFSet, (ord_mem _ _).mpr a.2⟩).1, (h8 _).mp ⟨_, rfl⟩⟩) fun a b e => by
    have := h.inj (Subtype.ext (congrArg (fun z : Sp G => z.1) e))
    exact Subtype.ext (Ordinal.toZFSet_injective (congrArg (fun z : Lev W d => z.1) this))
  rw [Cardinal.mk_Iio_ordinal] at i1
  have inf' : ℵ₀ ≤ Cardinal.lift.{u+1} κ'.card := by rw [Cardinal.aleph0_le_lift]; simpa using Ordinal.card_le_card inf
  exact Cardinal.lift_le.mp ((i1.trans (sp_card _)).trans (max_le inf' cG))

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {m : Ordinal.{u}} (lm : LongC (typeLT Ω) m) (κm : typeLT Ω < m)
  (len : ∀ R ∈ Lev (fam U) m, (∃ F ∈ Lev (fam U) m, OrF (typeLT Ω).toZFSet R F) ∨ ∃ s ∈ Lev (fam U) m, NoL (typeLT Ω).toZFSet R s)
  {X ρ : ZFSet.{u}} {β : Ordinal.{u}} (K : Rnk U (m := m) X ρ β)
include lm κm len K

/-- **A small level at ξ from a good node.** -/
theorem small_of {ξ : Ordinal.{u}} {p A : ZFSet.{u}} (g : Gd U m ρ ξ p) (hA : A ∈ Hl U m ξ p) (Aκ : A ⊆ (typeLT Ω).toZFSet) {R : ℕ → ZFSet.{u}} (hR : ∀ k, R k ∈ Lev (fam U) m)
    (wf : ∀ k, WellFounded fun a b : Ordinal.{u} => ZFSet.pair a.toZFSet b.toZFSet ∈ R k) :
    ∃ (W : Set ZFSet.{u}) (d : Ordinal.{u}), SmL W ξ d ∧ LongC ξ d ∧ (∃ y ∈ Lev W d, (∀ z, z ∈ y ↔ z ∈ A ∧ z ∈ ξ.toZFSet) ∧ (y ∈ W ↔ A ∈ fam U)) ∧
      ∀ k, ∃ u : Ordinal.{u} → ZFSet.{u}, (∀ a < ξ, u a ∈ Lev W d) ∧ ∀ a < ξ, ∀ b < ξ, ZFSet.pair a.toZFSet b.toZFSet ∈ R k → u a ∈ u b := by
  have Lm := lim_m lm κm
  have ξκ := g.pt.2.2
  -- the sequence of nodes
  have ch : ∃ P : ℕ → ZFSet.{u}, P 0 = p ∧ ∀ k, Gd U m ρ ξ (P k) ∧ P k ∈ Hl U m ξ (P (k+1)) ∧ ∃ R' ∈ Hl U m ξ (P (k+1)), ∀ a < ξ, ∀ b < ξ, ZFSet.pair a.toZFSet b.toZFSet ∈ R k ↔ ZFSet.pair a.toZFSet b.toZFSet ∈ R' := by
    choose f h1 h2 h3 using fun (k : ℕ) (q : {q // Gd U m ρ ξ q}) => good_step U K q.2 (hR k)
    let P : ℕ → {q // Gd U m ρ ξ q} := fun n => Nat.rec ⟨p, g⟩ (fun k q => ⟨f k q, h1 k q⟩) n
    exact ⟨fun k => (P k).1, rfl, fun k => ⟨(P k).2, h2 k (P k), h3 k (P k)⟩⟩
  obtain ⟨P, rfl, hP⟩ := ch
  have mono : ∀ {k l : ℕ}, k ≤ l → Hl U m ξ (P k) ⊆ Hl U m ξ (P l) := fun {k l} h => by
    induction h with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (hl_mono U lm κm (hP _).2.1)
  have lo (k : ℕ) (a : Ordinal.{u}) (ha : a < ξ) : a.toZFSet ∈ Hl U m ξ (P k) := hl_low U ((ord_mem _ _).mpr ((ha.trans ξκ).trans κm)) (by rwa [Ordinal.rank_toZFSet])
  have ex (k : ℕ) : ∃ u : Ordinal.{u} → ZFSet.{u}, (∀ a < ξ, u a ∈ Hl U m ξ (P (k+1))) ∧ ∀ a < ξ, ∀ b < ξ, ZFSet.pair a.toZFSet b.toZFSet ∈ R k → u a ∈ u b := by
    obtain ⟨-, -, R', h1, h2⟩ := hP k
    exact node_fun Lm κm (hl_elm U lm κm ξ _) (hl_kap U κm ξ _) ξκ (lo _) (hP (k+1)).1.cl h1 h2 (wf k) (len R' (by obtain ⟨_, _, _, q⟩ := h1; exact q.1))
  choose u hu hu' using ex
  let G : Set (Lev (fam U) m) := {y | y.1 = A ∨ (∃ a < ξ, y.1 = a.toZFSet) ∨ ∃ k, ∃ a < ξ, y.1 = u k a}
  have inU {y : Lev (fam U) m} (h : y ∈ G) : ∃ k, y.1 ∈ Hl U m ξ (P k) := by
    rcases h with e | ⟨a, ha, e⟩ | ⟨k, a, ha, e⟩
    · exact ⟨0, e ▸ hA⟩
    · exact ⟨0, e ▸ lo 0 a ha⟩
    · exact ⟨k+1, e ▸ hu k a ha⟩
  have cl : ∀ a < typeLT Ω, a.toZFSet ∈ Sp G → a < ξ := by
    rintro a ha ⟨n, q, hq, k⟩
    choose f hf using fun i => inU (hq i)
    exact (hP (Finset.univ.sup f)).1.cl a ha (elm_df (hl_elm U lm κm ξ _) (fun i => mono (Finset.le_sup (Finset.mem_univ i)) (hf i)) k)
  have mA : A ∈ Lev (fam U) m := by obtain ⟨_, _, _, q⟩ := hA; exact q.1
  have mu (k a) (ha : a < ξ) : u k a ∈ Lev (fam U) m := by obtain ⟨_, _, _, q⟩ := hu k a ha; exact q.1
  have cG : #G ≤ Cardinal.lift.{u+1} ξ.card := by
    have inf' : ℵ₀ ≤ Cardinal.lift.{u+1} ξ.card := by rw [Cardinal.aleph0_le_lift]; simpa using Ordinal.card_le_card g.pt.1
    have im (f : Ordinal.{u} → ZFSet.{u}) : #(f '' Iio ξ) ≤ Cardinal.lift.{u+1} ξ.card := Cardinal.mk_image_le.trans (Cardinal.mk_Iio_ordinal ξ).le
    let S : Set ZFSet.{u} := {A} ∪ (Ordinal.toZFSet '' Iio ξ ∪ ⋃ k, u k '' Iio ξ)
    have h1 : #G ≤ #S := Cardinal.mk_le_of_injective (f := fun y : G => (⟨y.1.1, by
      rcases y.2 with e | ⟨a, ha, e⟩ | ⟨k, a, ha, e⟩
      · exact .inl e
      · exact .inr (.inl ⟨a, ha, e.symm⟩)
      · exact .inr (.inr (mem_iUnion.mpr ⟨k, a, ha, e.symm⟩))⟩ : S)) fun y y' h => Subtype.ext (Subtype.ext (congrArg (fun z : S => z.1) h))
    refine h1.trans ((Cardinal.mk_union_le _ _).trans ((Cardinal.add_le_max _ _).trans (max_le (max_le ?_ ?_) inf')))
    · exact (Set.Countable.le_aleph0 (Set.countable_singleton A)).trans inf'
    · refine (Cardinal.mk_union_le _ _).trans ((Cardinal.add_le_max _ _).trans (max_le (max_le (im _) ?_) inf'))
      have e : (⋃ k, u k '' Iio ξ) = ⋃ k : ULift.{u+1} ℕ, u k.down '' Iio ξ := (Equiv.ulift.surjective.iUnion_comp fun k => u k '' Iio ξ).symm
      rw [e]
      refine (Cardinal.mk_iUnion_le _).trans ((Cardinal.mul_le_max _ _).trans (max_le (max_le ?_ ?_) inf'))
      · simpa using inf'
      · exact ciSup_le' fun k => im _
  have lG : ∀ a < ξ, a.toZFSet ∈ Sp G := fun a ha => Sp.self (y := ⟨_, (ord_mem _ _).mpr ((ha.trans ξκ).trans κm)⟩) (.inr (.inl ⟨a, ha, rfl⟩))
  obtain ⟨W, d, J, h, s, l, fx, rg⟩ := small_col U lm κm g.pt.1 ξκ cG lG cl
  refine ⟨W, d, s, l, ?_, fun k => ?_⟩
  · obtain ⟨y, hy⟩ := (rg ⟨A, mA⟩).mpr (Sp.self (.inl rfl))
    have hy1 : (J y).1 = A := congrArg Subtype.val hy
    refine ⟨y.1, y.2, fun z => ⟨fun hz => ?_, fun ⟨h1, h2⟩ => ?_⟩, by rw [h.big y, hy1]⟩
    · have mz := lev_transitive (V := W) d _ y.2 _ hz
      have k := (h.mem ⟨z, mz⟩ y).mp hz
      rw [hy1] at k
      obtain ⟨b, hb, e⟩ := Ordinal.mem_toZFSet_iff.mp (Aκ k)
      have bξ := cl b hb (e ▸ (rg _).mp ⟨⟨z, mz⟩, rfl⟩)
      obtain ⟨x, e1, e2⟩ := fx b bξ
      have : (⟨z, mz⟩ : Lev W d) = x := h.inj (Subtype.ext (e.symm.trans e2.symm))
      have ez : z = b.toZFSet := (congrArg Subtype.val this).trans e1
      exact ⟨by rw [ez, e]; exact k, by rw [ez]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr bξ⟩
    · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h2
      obtain ⟨x, e1, e2⟩ := fx b hb
      rw [← e1]; exact (h.mem x y).mpr (by rw [e2, hy1]; exact h1)
  · have ex (a : Ordinal.{u}) : ∃ x : ZFSet.{u}, a < ξ → ∃ hx : x ∈ Lev W d, (J ⟨x, hx⟩).1 = u k a := by
      by_cases ha : a < ξ
      · obtain ⟨x, hx⟩ := (rg ⟨_, mu k a ha⟩).mpr (Sp.self (.inr (.inr ⟨k, a, ha, rfl⟩)))
        exact ⟨x.1, fun _ => ⟨x.2, congrArg Subtype.val hx⟩⟩
      · exact ⟨∅, fun h => absurd h ha⟩
    choose f hf using ex
    refine ⟨f, fun a ha => (hf a ha).choose, fun a ha b hb hab => ?_⟩
    obtain ⟨m1, e1⟩ := hf a ha
    obtain ⟨m2, e2⟩ := hf b hb
    exact (h.mem ⟨_, m1⟩ ⟨_, m2⟩).mpr (by rw [e1, e2]; exact hu' k a ha b hb hab)

end Main
end Gap
end LogicUnity.CrossRepo.MainCoitPart
