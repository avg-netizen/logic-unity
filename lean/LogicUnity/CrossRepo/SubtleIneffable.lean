import LogicUnity.CrossRepo.SubtleReflection
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Logic.Equiv.List

/-! Regressive homogeneity from `n`-ineffable cardinals (Baumgartner's set-valued
form: every regressive assignment of sets to increasing `n`-tuples has a stationary
homogeneous set).  Finite parameter lists are coded by ordinals on a club. -/

namespace LogicUnity.CrossRepo.SubtleReflection

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient LogicUnity.Lanes.AstraA8
open Cardinal Order

universe u

/-- The carrier of a cardinal: its ordinals. -/
abbrev Pt (κ : Cardinal.{u}) := Set.Iio κ.ord

/-- `N`-ineffability, for set-valued regressive functions on increasing `N`-tuples. -/
structure Ineffable (κ : Cardinal.{u}) (N : ℕ) : Prop where
  regular : κ.IsRegular
  uncountable : ℵ₀ < κ
  homogeneous : ∀ S : List (Pt κ) → Set (Pt κ), ∃ H : Set (Pt κ),
    (∀ C : Set (Pt κ), IsClub C → (H ∩ C).Nonempty) ∧
    ∀ s t : List (Pt κ), s.Pairwise (· < ·) → t.Pairwise (· < ·) →
      s.length = N → t.length = N → (∀ x ∈ s, x ∈ H) → (∀ x ∈ t, x ∈ H) →
      ∀ a b, s.head? = some a → t.head? = some b → a ≤ b →
        ∀ δ < a, (δ ∈ S s ↔ δ ∈ S t)

section Carrier
variable {κ : Cardinal.{u}}

theorem cof_pt (reg : κ.IsRegular) : Order.cof (Pt κ) = Cardinal.lift.{u+1} κ := by
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, reg.cof_ord]

theorem mk_pt : #(Pt κ) = Cardinal.lift.{u+1} κ := by
  rw [Cardinal.mk_Iio_ordinal, card_ord]

/-- A family of fewer than `κ` points is strictly bounded. -/
theorem bounded (reg : κ.IsRegular) {ι : Type (u+1)} (f : ι → Pt κ)
    (small : #ι < Cardinal.lift.{u+1} κ) : ∃ b : Pt κ, ∀ i, f i < b := by
  have no : ¬ IsCofinal (Set.range f) := by
    intro h
    have := (Order.cof_le h).trans Cardinal.mk_range_le
    rw [cof_pt reg] at this
    exact absurd small (not_lt.mpr this)
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp no
  exact ⟨b, fun i => hb _ ⟨i, rfl⟩⟩

theorem bounded_nat (reg : κ.IsRegular) (unc : ℵ₀ < κ) (f : ℕ → Pt κ) :
    ∃ b : Pt κ, ∀ i, f i < b := by
  obtain ⟨b, hb⟩ := bounded reg (fun i : ULift.{u+1} ℕ => f i.down) (by
    simpa using unc)
  exact ⟨b, fun i => hb ⟨i⟩⟩

theorem above (reg : κ.IsRegular) (unc : ℵ₀ < κ) (a : Pt κ) : ∃ b : Pt κ, a < b := by
  obtain ⟨b, hb⟩ := bounded_nat reg unc (fun _ => a)
  exact ⟨b, hb 0⟩

abbrev Par (κ : Cardinal.{u}) := List (Pt κ) × ℕ

theorem exists_code (reg : κ.IsRegular) : ∃ e : Par κ → Pt κ, Function.Injective e := by
  have inf : ℵ₀ ≤ #(Pt κ) := by rw [mk_pt]; simpa using reg.aleph0_le
  haveI : Infinite (Pt κ) := Cardinal.infinite_iff.mpr inf
  have le : #(Par κ) ≤ #(Pt κ) := by
    rw [Cardinal.mk_prod, Cardinal.mk_list_eq_mk]
    simpa using Cardinal.mul_le_of_le inf le_rfl inf
  obtain ⟨e⟩ := le
  exact ⟨e, e.injective⟩

/-- The points closed under a coding function. -/
def closedUnder (e : Par κ → Pt κ) : Set (Pt κ) :=
  {a | ∀ p n, (∀ x ∈ p, x < a) → e (p, n) < a}

theorem finite_below {T : Set (Pt κ)} (ne : T.Nonempty) (p : List (Pt κ))
    (h : ∀ x ∈ p, ∃ t ∈ T, x < t) : ∃ t ∈ T, ∀ x ∈ p, x < t := by
  induction p with
  | nil => exact ⟨ne.choose, ne.choose_spec, by simp⟩
  | cons x p ih =>
    obtain ⟨t, ht, all⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨s, hs, xs⟩ := h x (List.mem_cons_self ..)
    rcases le_total s t with st | ts
    · refine ⟨t, ht, ?_⟩
      rintro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact xs.trans_le st
      · exact all y hy
    · refine ⟨s, hs, ?_⟩
      rintro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact xs
      · exact (all y hy).trans_le ts

theorem closedUnder_club (reg : κ.IsRegular) (unc : ℵ₀ < κ) (e : Par κ → Pt κ) :
    IsClub (closedUnder e) := by
  constructor
  · intro d hd ne _ a lub p n low
    obtain ⟨t, ht, all⟩ := finite_below ne p (fun x hx => by
      obtain ⟨t, ht, xt⟩ := (lt_isLUB_iff lub).mp (low x hx)
      exact ⟨t, ht, xt⟩)
    exact (hd ht p n all).trans_le (lub.1 ht)
  · intro a
    have inf : ℵ₀ < Cardinal.lift.{u+1} κ := by simpa using unc
    have next (b : Pt κ) : ∃ c : Pt κ, b < c ∧ ∀ p n, (∀ x ∈ p, x < b) → e (p, n) < c := by
      have small : #(List (Set.Iio b) × ℕ) < Cardinal.lift.{u+1} κ := by
        have mk : #(Set.Iio b) < Cardinal.lift.{u+1} κ := by
          have inj : #(Set.Iio b) ≤ #(Set.Iio b.val) :=
            Cardinal.mk_le_of_injective (f := fun x => (⟨x.val.val, x.prop⟩ : Set.Iio b.val))
              (fun x y h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
          refine inj.trans_lt ?_
          rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
          exact lt_ord.mp b.prop
        rw [Cardinal.mk_prod]
        simp only [Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
        exact Cardinal.mul_lt_of_lt inf.le
          ((Cardinal.mk_list_le_max _).trans_lt (max_lt inf mk)) inf
      obtain ⟨c, hc⟩ := bounded reg
        (fun q : List (Set.Iio b) × ℕ => e (q.1.map Subtype.val, q.2)) small
      obtain ⟨d, hd⟩ := above reg unc (max b c)
      refine ⟨d, (le_max_left _ _).trans_lt hd, ?_⟩
      intro p n low
      have eq : (p.attach.map (fun x => (⟨x.val, low x.val x.prop⟩ : Set.Iio b))).map
          Subtype.val = p := by
        rw [List.map_map]
        exact List.attach_map_subtype_val p
      have := hc (p.attach.map (fun x => ⟨x.val, low x.val x.prop⟩), n)
      simp only [eq] at this
      exact this.trans ((le_max_right _ _).trans_lt hd)
    choose nx up cl using next
    let s : ℕ → Pt κ := fun n => nx^[n] a
    have s_succ (n : ℕ) : s (n + 1) = nx (s n) := Function.iterate_succ_apply' _ _ _
    have ne : {b : Pt κ | ∀ n, s n < b}.Nonempty := bounded_nat reg unc s
    let m := wellFounded_lt.min _ ne
    have hm : ∀ n, s n < m := wellFounded_lt.min_mem _ ne
    have least (x : Pt κ) (hx : x < m) : ∃ t ∈ Set.range s, x < t := by
      by_contra! no
      have : ∀ n, s n < x := fun n => by
        have := no _ ⟨n + 1, rfl⟩
        rw [s_succ] at this
        exact (up _).trans_le this
      exact wellFounded_lt.not_lt_min {b : Pt κ | ∀ n, s n < b} this hx
    refine ⟨m, ?_, (hm 0).le⟩
    intro p n low
    obtain ⟨_, ⟨k, rfl⟩, all⟩ := finite_below (T := Set.range s) ⟨_, 0, rfl⟩ p (fun x hx => least x (low x hx))
    have := cl (s k) p n all
    rw [← s_succ] at this
    exact this.trans (hm _)

theorem above_club (reg : κ.IsRegular) (unc : ℵ₀ < κ) {C : Set (Pt κ)} (hC : IsClub C)
    (a : Pt κ) : IsClub (C ∩ Set.Ioi a) := by
  constructor
  · intro d hd ne dir b lub
    refine ⟨hC.dirSupClosed (fun x hx => (hd hx).1) ne dir lub, ?_⟩
    obtain ⟨t, ht⟩ := ne
    exact lt_of_lt_of_le (hd ht).2 (lub.1 ht)
  · intro b
    obtain ⟨c, hc⟩ := above reg unc (max a b)
    obtain ⟨d, dC, cd⟩ := hC.isCofinal c
    exact ⟨d, ⟨dC, (le_max_left _ _).trans_lt (hc.trans_le cd)⟩,
      ((le_max_right _ _).trans_lt (hc.trans_le cd)).le⟩

end Carrier

/-- An `(N+1)`-ineffable cardinal carries homogeneous charts with `N + 1` points. -/
theorem homog_of_ineffable {κ : Cardinal.{u}} {N : ℕ} (I : Ineffable κ (N + 1)) :
    Homog (Pt κ) N := by
  intro S
  obtain ⟨e, inj⟩ := exists_code I.regular
  obtain ⟨H, stat, hom⟩ := I.homogeneous
    (fun z => {δ | ∃ p n r, (p, n) ∈ S (z.take r) ∧ δ = e (p, Nat.pair n r)})
  have C := closedUnder_club I.regular I.uncountable e
  have pick (a : Pt κ) : ∃ b, a < b ∧ b ∈ H ∧ b ∈ closedUnder e := by
    obtain ⟨b, hb, hc, ab⟩ := stat _ (above_club I.regular I.uncountable C a)
    exact ⟨b, ab, hb, hc⟩
  choose nx up inH inC using pick
  let z : Pt κ := ⟨0, by
    change (0 : Ordinal) < κ.ord
    exact ord_pos.mpr (aleph0_pos.trans I.uncountable)⟩
  let X : ℕ → Pt κ := fun n => nx^[n + 1] z
  have X_succ (n : ℕ) : X (n + 1) = nx (X n) := Function.iterate_succ_apply' _ _ _
  have shape (n : ℕ) : ∃ b, X n = nx b := ⟨nx^[n] z, Function.iterate_succ_apply' _ _ _⟩
  have mono : StrictMono X := strictMono_nat_of_lt_succ (fun n => X_succ n ▸ up _)
  have XH (n : ℕ) : X n ∈ H := by obtain ⟨b, e⟩ := shape n; rw [e]; exact inH b
  have XC (n : ℕ) : X n ∈ closedUnder e := by obtain ⟨b, e'⟩ := shape n; rw [e']; exact inC b
  refine ⟨X, fun i j ij _ => mono ij, ?_⟩
  intro A B incA incB le bd i₀ hd p n low mem
  have lenAB : A.length = B.length := le.length_eq
  have lenB : B.length ≤ N + 1 := by
    have := (sublist_range (f := N + 1) incB (fun x hx => by have := bd x hx; omega)).length_le
    simpa using this
  have bdA : ∀ x ∈ A, x ≤ N := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := (List.forall₂_iff_get.mp le).2 i hi (lenAB ▸ hi)
    simp only [List.get_eq_getElem] at this
    exact this.trans (bd _ (List.getElem_mem _))
  let T := List.range' (N + 1) (N + 1 - B.length)
  have incT (D : List ℕ) (inc : D.Pairwise (· < ·)) (b : ∀ x ∈ D, x ≤ N) :
      ((D ++ T).map X).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    apply List.Pairwise.imp (fun h => mono h)
    refine List.pairwise_append.mpr ⟨inc, List.pairwise_lt_range' .., ?_⟩
    intro x hx y hy
    have := b x hx
    have := (List.mem_range'_1.mp hy).1
    omega
  have inT (D : List ℕ) : ∀ x ∈ (D ++ T).map X, x ∈ H := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact XH i
  have take (D : List ℕ) (len : D.length = B.length) :
      ((D ++ T).map X).take B.length = D.map X := by
    rw [← List.map_take, ← len, List.take_left]
  have Ane : A ≠ [] := by rintro rfl; simp at hd
  have Bne : B ≠ [] := by
    intro h
    apply Ane
    apply List.eq_nil_of_length_eq_zero
    rw [lenAB, h]; rfl
  obtain ⟨j₀, hdB⟩ : ∃ j, B.head? = some j := ⟨_, List.head?_eq_some_head Bne⟩
  have le₀ : i₀ ≤ j₀ := by
    cases le with
    | nil => simp at hd
    | cons h _ => simp at hd hdB; omega
  have key := hom ((A ++ T).map X) ((B ++ T).map X) (incT A incA bdA) (incT B incB bd)
    (by simp [T, lenAB]; omega) (by simp [T]; omega) (inT A) (inT B) (X i₀) (X j₀)
    (by rw [List.head?_map, List.head?_append_of_ne_nil _ Ane, hd]; rfl)
    (by rw [List.head?_map, List.head?_append_of_ne_nil _ Bne, hdB]; rfl)
    (mono.monotone le₀) (e (p, Nat.pair n B.length)) (XC i₀ p _ low)
  obtain ⟨p', n', r', mem', eq⟩ := key.mpr ⟨p, n, B.length, by rwa [take B rfl], rfl⟩
  have q := inj eq
  obtain ⟨rfl, q'⟩ := Prod.mk.inj q
  obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp q'
  rwa [take A lenAB] at mem'

/-- **Every valid clean pattern has a rank, if for every `n` there is an `n`-ineffable
cardinal.** -/
theorem clean_ranked_of_ineffable (large : ∀ n : ℕ, ∃ κ : Cardinal.{u}, Ineffable κ n) :
    ∀ P : Pat, Valid P → Clean P → Ranked P :=
  clean_ranked (fun N => by
    obtain ⟨κ, h⟩ := large (N + 1)
    exact ⟨Pt κ, inferInstance, inferInstance, homog_of_ineffable h⟩)

/-- Per pattern: a pattern of length `L` uses one `(L+2)`-ineffable cardinal. -/
theorem clean_ranked_at {P : Pat} (v : Valid P) (cl : Clean P) {κ : Cardinal.{u}}
    (h : Ineffable κ (P.length + 2)) : Ranked P := by
  obtain ⟨X, hX⟩ := homog_of_ineffable h types
  exact ReflectionCertificates.CleanRows.clean_ranked_of_cert (cleanSystem (Pt κ)) v cl
    (clean_cert_of_homog v hX)

/-- The full certificate, base rows included, of an arbitrary valid pattern. -/
theorem full_cert_at {P : Pat} (v : Valid P) {κ : Cardinal.{u}}
    (h : Ineffable κ (P.length + 2)) :
    ∃ X, ReflectionCertificates.Cert (system (Pt κ)) P X := by
  obtain ⟨X, hX⟩ := homog_of_ineffable h types
  exact ⟨X, cert_of_homog v hX⟩

end LogicUnity.CrossRepo.SubtleReflection

#print axioms LogicUnity.CrossRepo.SubtleReflection.homog_of_ineffable
#print axioms LogicUnity.CrossRepo.SubtleReflection.clean_ranked_of_ineffable
#print axioms LogicUnity.CrossRepo.SubtleReflection.clean_ranked_at
#print axioms LogicUnity.CrossRepo.SubtleReflection.full_cert_at
