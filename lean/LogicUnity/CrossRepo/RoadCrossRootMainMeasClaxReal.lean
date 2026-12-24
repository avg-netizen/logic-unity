import LogicUnity.CrossRepo.RoadCrossRootMainMeasClaxDef

/-!
# A structure that satisfies the conditions is a closed set

Let R satisfy `Axs`. The points `rx p` are computed from the structure, part by part: 0, 1, sums, products by marks, and seeds for the closed places after 1.

* `nu`: the numbers of the marks. A mark follows the one before it at once if the structure says "consecutive", and leaves out one mark if not.
* `rx_main`: the parts of `rx p` are the points of the parts of p, and the points are in the order of the places.
* `rx_fs`: **the relations between the points are those of R.**
* `real`: so R is the structure of a closed set, with any given seeds in increasing order.
-/

namespace LogicUnity.CrossRepo.MainMeasClax
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasClos

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Inside the structure -/

section
variable {n : ℕ} {R : Fs n} {z o : Fin n} (A : Axs R z o)
include A

theorem Axs.zlt {p : Fin n} : p ≠ z ↔ z < p := by
  have := A.z0
  constructor
  · intro ne
    have : p.1 ≠ z.1 := fun e => ne (Fin.ext e)
    exact Fin.lt_def.mpr (by omega)
  · rintro l rfl; exact lt_irrefl _ l

theorem Axs.nlt {p : Fin n} : ¬ p < z := fun l => by have := A.z0; have := Fin.lt_def.mp l; omega

theorem Axs.lto {p : Fin n} (l : p < o) : p = z := Fin.ext (by have := A.z0; have := A.o1; have := Fin.lt_def.mp l; omega)

theorem Axs.oz : o ≠ z := fun e => by have := A.z0; have := A.o1; rw [e] at this; omega

theorem Axs.iz {p : Fin n} (i : R.I p) : p ≠ z := fun e => A.zI (e ▸ i)

theorem Axs.self {p : Fin n} (i : R.I p) : R.N z p p := ⟨(A.s1 p p i).mpr rfl, i, fun _ l => absurd l A.nlt⟩

theorem Axs.ind_cut {p a b : Fin n} (i : R.I p) (H : R.N a b p) : a = z ∧ b = p := A.cut1 p a b z p H (A.self i)

theorem Axs.cut_z {p b : Fin n} (H : R.N z b p) : p = b := (A.s1 b p H.2.1).mp H.1

/-- A place that is not 0 and not indecomposable has a cut into smaller places. -/
theorem Axs.nonind {p : Fin n} (ne : p ≠ z) (i : ¬ R.I p) : ∃ a b, a ≠ z ∧ R.N a b p := by
  obtain ⟨a, b, H⟩ := A.cut p ne
  refine ⟨a, b, fun e => i ?_, H⟩
  subst e
  rw [A.cut_z H]; exact H.2.1

theorem Axs.cut_lt {p a b : Fin n} (ne : a ≠ z) (H : R.N a b p) : b < p :=
  lt_of_le_of_ne (A.cutL p a b H).2 fun e => by
    subst e; exact ne (A.ind_cut H.2.1 H).1

theorem Axs.cut_step {p a b a' e : Fin n} (H : R.N a b p) (H' : R.N a' e a) : b ≤ e := by
  by_contra l
  exact H.2.2 a' (A.cutL _ _ _ H').1 ((A.s2 a b p a' e H.2.1 H' (not_le.mp l)).mp H.1)

theorem Axs.fac_m {p x m : Fin n} (H : R.P x m p) : R.M m := A.tM _ _ _ H.2.1

theorem Axs.fac_ind {p x m : Fin n} (H : R.P x m p) : R.I x := by
  by_contra i
  by_cases e : x = z
  · subst e
    exact A.iz H.1 ((A.t0 m p (A.fac_m H)).mp H.2.1)
  · obtain ⟨a, b, ne, K⟩ := A.nonind e i
    exact H.2.2 a (A.cutL _ _ _ K).1 ((A.t1 x m p a b (A.fac_m H) K ne).mp H.2.1)

theorem Axs.fac_step {p x m x' k : Fin n} (H : R.P x m p) (H' : R.P x' k x) : m ≤ k := by
  by_contra l
  exact H.2.2 x' (A.facL _ _ _ H').1 ((A.t3 x m p x' k (A.fac_m H) H' (not_le.mp l)).mp H.2.1)

theorem Axs.fac_open {p x m : Fin n} (H : R.P x m p) : ¬ R.C p := (A.fac p H.1).mpr ⟨x, m, H⟩

theorem Axs.mark_ind {m : Fin n} (H : R.M m) : R.I m := (A.mark m H).1

theorem Axs.o_mark : ¬ R.M o := fun H => absurd (A.facL _ _ _ (A.mark o H)).1 (lt_irrefl _)

theorem Axs.mark_o {m : Fin n} (H : R.M m) : o < m := (A.facL _ _ _ (A.mark m H)).1

end

/-! ### The numbers of the marks -/

open Classical in
/-- What a place adds to the number. -/
noncomputable def nuS {n : ℕ} (R : Fs n) (k : ℕ) : ℕ := if h : k < n then if R.M ⟨k, h⟩ then if ∃ a, R.X a ⟨k, h⟩ then 1 else 2 else 0 else 0

/-- **The place of the mark in the sequence 1, ω, ω^ω, …** -/
noncomputable def nu {n : ℕ} (R : Fs n) : ℕ → ℕ
  | 0 => 0
  | k+1 => nu R k + nuS R (k+1)

section
variable {n : ℕ} {R : Fs n} {z o : Fin n} (A : Axs R z o)

theorem nu_mono (R : Fs n) : Monotone (nu R) := monotone_nat_of_le_succ fun k => Nat.le_add_right _ _

theorem nuS_mark {m : Fin n} (H : R.M m) : (1 ≤ nuS R m.1) ∧ (nuS R m.1 = 1 ↔ ∃ a, R.X a m) := by
  classical
  unfold nuS
  rw [dif_pos m.2, if_pos H]
  split_ifs with h <;> simp [h]

theorem nuS_other {k : ℕ} (H : ∀ hk : k < n, ¬ R.M ⟨k, hk⟩) : nuS R k = 0 := by
  classical
  unfold nuS
  split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (H h1)

/-- The number does not change where there is no mark. -/
theorem nu_const {a : ℕ} : ∀ d : ℕ, (∀ c : Fin n, R.M c → a < c.1 → ¬ c.1 ≤ a + d) → nu R (a + d) = nu R a
  | 0, _ => rfl
  | d+1, H => by
    change nu R (a + d) + nuS R (a + d + 1) = _
    rw [nu_const d fun c m l l' => H c m l (by omega), nuS_other fun hk m => H ⟨_, hk⟩ m (by simp only; omega) (by simp only; omega)]
    rfl

include A

theorem nu_o : nu R o.1 = 0 := by
  rw [A.o1]
  change 0 + nuS R 1 = 0
  rw [nuS_other fun hk m => A.o_mark (by rwa [show (⟨1, hk⟩ : Fin n) = o from Fin.ext A.o1.symm] at m)]

/-- The step from a to the mark b, if no mark lies between. -/
theorem nu_next {a b : Fin n} (l : a < b) (H : ∀ c, R.M c → a < c → ¬ c < b) : nu R b.1 = nu R a.1 + nuS R b.1 := by
  have l' := Fin.lt_def.mp l
  obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d + 1 := ⟨b.1 - a.1 - 1, by omega⟩
  have := nu_const (R := R) (a := a.1) d fun c mc l1 l2 => H c mc (Fin.lt_def.mpr l1) (Fin.lt_def.mpr (by omega))
  rw [hd]
  change nu R (a.1 + d) + nuS R (a.1 + d + 1) = _
  rw [this]

theorem nu_lt {a b : Fin n} (l : a < b) (mb : R.M b) : nu R a.1 < nu R b.1 := by
  have l' := Fin.lt_def.mp l
  obtain ⟨k, hk⟩ : ∃ k, b.1 = k + 1 := ⟨b.1 - 1, by omega⟩
  have h1 := (nuS_mark mb).1
  have h2 : nu R a.1 ≤ nu R k := nu_mono R (by omega)
  rw [hk] at h1 ⊢
  change _ < nu R k + nuS R (k+1)
  omega

theorem nu_pos {m : Fin n} (H : R.M m) : 1 ≤ nu R m.1 := by
  have := nu_lt A (A.mark_o H) H
  omega

/-- **"Consecutive" is right**: the numbers of a and b are neighbours. -/
theorem nu_iff {a b : Fin n} (qa : a = o ∨ R.M a) (mb : R.M b) : R.X a b ↔ nu R b.1 = nu R a.1 + 1 := by
  constructor
  · intro H
    obtain ⟨-, -, l, no⟩ := A.nx a b H
    rw [nu_next A l no, (nuS_mark mb).2.mpr ⟨a, H⟩]
  · intro e
    have l : a < b := by
      rcases lt_trichotomy a b with l | l | l
      · exact l
      · rw [l] at e; omega
      · have := nu_mono R (Fin.lt_def.mp l).le; omega
    have no (c) (mc : R.M c) (l1 : a < c) : ¬ c < b := fun l2 => by
      have := nu_lt A l1 mc
      have := nu_lt A l2 mb
      omega
    rw [nu_next A l no] at e
    obtain ⟨a', H⟩ := (nuS_mark mb).2.mp (by omega)
    obtain ⟨qa', -, l', no'⟩ := A.nx a' b H
    have : a' = a := by
      rcases lt_trichotomy a' a with k | k | k
      · rcases qa with rfl | ma
        · have ez := A.lto k
          rcases qa' with e | m
          · exact e
          · exact absurd ez (A.iz (A.mark_ind m))
        · exact absurd l (no' a ma k)
      · exact k
      · rcases qa' with rfl | ma
        · have ez := A.lto k
          rcases qa with e | m
          · exact e.symm
          · exact absurd ez (A.iz (A.mark_ind m))
        · exact absurd l' (no a' ma k)
    exact this ▸ H

end

/-! ### The points -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The closed places after 1. -/
def Sd (R : Fs n) (o p : Fin n) : Prop := R.C p ∧ R.I p ∧ p ≠ o

open Classical in
/-- **The point of a place**, computed from its parts. -/
noncomputable def rx (R : Fs n) (z o : Fin n) (τ : Fin n → Option I) (p : Fin n) : (plus r h).Iter I :=
  if p = z then o0 r h else if p = o then o1 r h else
  if H : ∃ q : Fin n × Fin n, q.1 < p ∧ q.2 < p ∧ R.N q.1 q.2 p then iadd r h (rx R z o τ H.choose.1) (rx R z o τ H.choose.2) else
  if H : ∃ q : Fin n × Fin n, q.1 < p ∧ R.P q.1 q.2 p then imul r h (nu R H.choose.2.1 - 1) (rx R z o τ H.choose.1) else pt r h [(τ p, [])]
termination_by p
decreasing_by
  · exact H.choose_spec.1
  · exact H.choose_spec.2.1
  · exact H.choose_spec.1

/-- The seeds: an index for each closed place after 1, in increasing order. -/
structure SdM (R : Fs n) (o : Fin n) (τ : Fin n → Option I) : Prop where
  ex : ∀ p, Sd R o p → ∃ i, τ p = some i
  mono : ∀ p q i j, Sd R o p → Sd R o q → p < q → τ p = some i → τ q = some j → i < j

variable {R : Fs n} {z o : Fin n} (A : Axs R z o) (τ : Fin n → Option I)
include A

theorem rx_z : rx r h R z o τ z = o0 r h := by rw [rx, if_pos rfl]

theorem rx_o : rx r h R z o τ o = o1 r h := by rw [rx, if_neg A.oz, if_pos rfl]

theorem rx_cut {p a b : Fin n} (ne : a ≠ z) (H : R.N a b p) : rx r h R z o τ p = iadd r h (rx r h R z o τ a) (rx r h R z o τ b) := by
  have la := (A.cutL _ _ _ H).1
  have ex : ∃ q : Fin n × Fin n, q.1 < p ∧ q.2 < p ∧ R.N q.1 q.2 p := ⟨(a, b), la, A.cut_lt ne H, H⟩
  rw [rx, if_neg (A.zlt.mpr ((A.zlt.mp ne).trans la)), if_neg (show p ≠ o from fun e => ne (A.lto (by rw [← e]; exact la))), dif_pos ex]
  obtain ⟨e1, e2⟩ := A.cut1 _ _ _ _ _ ex.choose_spec.2.2 H
  rw [e1, e2]

theorem no_cut {p : Fin n} (i : R.I p) : ¬ ∃ q : Fin n × Fin n, q.1 < p ∧ q.2 < p ∧ R.N q.1 q.2 p := fun ⟨q, _, l, H⟩ =>
  absurd l (by rw [(A.ind_cut i H).2]; exact lt_irrefl _)

theorem rx_fac {p x m : Fin n} (H : R.P x m p) : rx r h R z o τ p = imul r h (nu R m.1 - 1) (rx r h R z o τ x) := by
  have ex : ∃ q : Fin n × Fin n, q.1 < p ∧ R.P q.1 q.2 p := ⟨(x, m), (A.facL _ _ _ H).1, H⟩
  rw [rx, if_neg (A.iz H.1), if_neg (show p ≠ o from fun e => A.fac_open H (by rw [e]; exact A.oC)), dif_neg (no_cut A H.1), dif_pos ex]
  obtain ⟨e1, e2⟩ := A.fac1 _ _ _ _ _ ex.choose_spec.2 H
  rw [e1, e2]

theorem rx_seed {p : Fin n} (H : Sd R o p) : rx r h R z o τ p = pt r h [(τ p, [])] := by
  rw [rx, if_neg (A.iz H.2.1), if_neg H.2.2, dif_neg (no_cut A H.2.1), dif_neg fun ⟨q, _, F⟩ => A.fac_open F H.1]

/-- A closed place is 0, 1 or a seed. -/
theorem closed_place {p : Fin n} (H : R.C p) : p = z ∨ p = o ∨ Sd R o p := by
  by_cases e : p = o
  · exact .inr (.inl e)
  · exact (A.cI p H).imp id fun i => .inr ⟨H, i, e⟩

variable (hτ : SdM R o τ)
include hτ

/-- **The parts of the points are the points of the parts, and the order is right.** -/
theorem rx_main (p : Fin n) : ((R.I p → Ind r h (rx r h R z o τ p)) ∧ (R.C p → Closed r h (rx r h R z o τ p)) ∧
    (∀ a b, R.N a b p → Last r h (rx r h R z o τ p) (rx r h R z o τ a) (rx r h R z o τ b)) ∧
    ∀ x m, R.P x m p → Fac r h (rx r h R z o τ p) (rx r h R z o τ x) (pow r h (nu R m.1 - 1))) ∧ ∀ q < p, rx r h R z o τ q < rx r h R z o τ p := by
  induction p using WellFoundedLT.induction with
  | _ p ih =>
  set X := rx r h R z o τ with hX
  have Xz : X z = o0 r h := rx_z r h A τ
  have Xo : X o = o1 r h := rx_o r h A τ
  -- products
  have F (x m) (H : R.P x m p) : Fac r h (X p) (X x) (pow r h (nu R m.1 - 1)) := by
    have lx := (A.facL _ _ _ H).1
    have ix := A.fac_ind H
    obtain ⟨⟨h1, h2, -, h4⟩, -⟩ := ih x lx
    rw [show X p = imul r h (nu R m.1 - 1) (X x) from rx_fac r h A τ H]
    by_cases c : R.C x
    · exact fac_closed_mul r h (h1 ix) (h2 c) _
    · obtain ⟨x', k, K⟩ := (A.fac x ix).mp c
      have G := h4 x' k K
      have l := nu_mono R (Fin.le_def.mp (A.fac_step H K))
      obtain ⟨j, e1, e2⟩ := fac_mul r h G
      rw [← pow_inj r h e1] at e2
      have := fac_glue r h (fac_ind r h G) (Nat.sub_le_sub_right l 1)
      rwa [e2] at this
  have C (c : R.C p) : Closed r h (X p) := by
    rcases closed_place A c with e | e | s
    · rw [e, Xz]; exact fun j q hq => absurd hq (not_lt.mpr (zero_le r h q))
    · rw [e, Xo]; exact closed_base r h none
    · rw [show X p = _ from rx_seed r h A τ s]; exact closed_base r h _
  have J (i : R.I p) : Ind r h (X p) := by
    by_cases c : R.C p
    · rcases closed_place A c with e | e | s
      · exact absurd e (A.iz i)
      · rw [e, Xo]; exact ind_pt r h _
      · rw [show X p = _ from rx_seed r h A τ s]; exact ind_pt r h _
    · obtain ⟨x, m, H⟩ := (A.fac p i).mp c
      exact (F x m H).1
  have L (a b) (H : R.N a b p) : Last r h (X p) (X a) (X b) := by
    by_cases ea : a = z
    · subst ea
      rw [← A.cut_z H, Xz]
      exact last_zero r h (J (by rw [A.cut_z H]; exact H.2.1))
    · have la := (A.cutL _ _ _ H).1
      have lb := A.cut_lt ea H
      obtain ⟨a', e, K⟩ := A.cut a ea
      have G := (ih a la).1.2.2.1 a' e K
      have le := A.cut_step H K
      have le' : X b ≤ X e := by
        rcases le.lt_or_eq with l | l
        · exact ((ih e ((A.cutL _ _ _ K).2.trans_lt la)).2 b l).le
        · rw [l]
      have := last_glue r h (X a') G.1 ((ih b lb).1.1 H.2.1) le'
      rw [G.2.1] at this
      rwa [show X p = iadd r h (X a) (X b) from rx_cut r h A τ ea H]
  refine ⟨⟨J, C, L, F⟩, fun q => ?_⟩
  induction q using WellFoundedLT.induction with
  | _ q iq =>
  intro qp
  by_cases ez : q = z
  · have ne : X p ≠ o0 r h := by
      obtain ⟨a, b, H⟩ := A.cut p (A.zlt.mpr (ez ▸ qp))
      exact last_ne r h (L a b H)
    rw [ez, Xz]; exact lt_of_le_of_ne (zero_le r h _) ne.symm
  have pz : p ≠ z := A.zlt.mpr ((A.zlt.mp ez).trans qp)
  obtain ⟨⟨Jq, Cq, Lq, Fq⟩, -⟩ := ih q qp
  obtain ⟨a, b, H⟩ := A.cut p pz
  obtain ⟨c, d, K⟩ := A.cut q ez
  have ne' (x y : (plus r h).Iter I) (l : ¬ X p < X q) (e : X p ≠ X q) : X q < X p := lt_of_le_of_ne (not_lt.mp l) e.symm
  rcases lt_trichotomy a c with l | l | l
  · -- a < c
    have cq := (A.cutL _ _ _ K).1
    have lac : X a < X c := (ih c (cq.trans qp)).2 a l
    refine ne' (X a) (X c) (fun t => ?_) fun e => lac.ne (last_uniq r h (L a b H) (e ▸ Lq c d K)).1
    exact absurd (iq c cq (cq.trans qp)) (not_lt.mpr ((last_lt r h (L a b H) (Lq c d K) lac).mp t))
  · subst l
    by_cases ea : a = z
    · -- both are indecomposable
      subst ea
      have ip : R.I p := by rw [A.cut_z H]; exact H.2.1
      have iq' : R.I q := by rw [A.cut_z K]; exact K.2.1
      by_cases cp : R.C p
      · by_cases cq : R.C q
        · rcases closed_place A cp with e | e | s
          · exact absurd e pz
          · rw [e] at qp; exact absurd (A.lto qp) ez
          obtain ⟨i, ei⟩ := hτ.ex p s
          rw [show X p = _ from rx_seed r h A τ s, ei]
          rcases closed_place A cq with e | e | s'
          · exact absurd e ez
          · rw [e, Xo, ← cmp_iff r h]; rfl
          · obtain ⟨j, ej⟩ := hτ.ex q s'
            rw [show X q = _ from rx_seed r h A τ s', ej, pt_seed, pt_seed]; exact (plus r h).seed_strict (hτ.mono q p j i s' s qp ej ei)
        · obtain ⟨y, k, G⟩ := (A.fac q iq').mp cq
          have yq := (A.facL _ _ _ G).1
          exact (fac_closed r h (Fq y k G) (C cp)).mpr (iq y yq (yq.trans qp))
      · obtain ⟨x, m, G⟩ := (A.fac p ip).mp cp
        have xp := (A.facL _ _ _ G).1
        have big (l : q ≤ x) : X q < X p := by
          refine lt_of_le_of_lt ?_ (fac_left r h (F x m G))
          rcases l.lt_or_eq with l | l
          · exact ((ih x xp).2 q l).le
          · rw [l]
        by_cases cq : R.C q
        · exact big (not_lt.mp fun t => absurd ((A.mulC p q x m G cq ez).mpr t) (not_lt.mpr qp.le))
        · obtain ⟨y, k, G'⟩ := (A.fac q iq').mp cq
          have yq := (A.facL _ _ _ G').1
          rcases lt_trichotomy x y with l | l | l
          · have lxy : X x < X y := (ih y (yq.trans qp)).2 x l
            refine ne' (X x) (X y) (fun t => ?_) fun e => lxy.ne (fac_uniq r h (F x m G) (e ▸ Fq y k G')).1
            exact absurd (iq y yq (yq.trans qp)) (not_lt.mpr ((fac_lt r h (F x m G) (Fq y k G') lxy).mp t))
          · subst l
            have := (A.mulE q p x k m G' G).mp qp
            have := nu_lt A this (A.fac_m G)
            have := nu_pos A (A.fac_m G')
            exact (fac_lt_same r h (Fq x k G') (F x m G)).mpr (pow_strict r h (by omega))
          · exact big ((A.mulL q p y k x m G' G l).mp qp)
    · have bp := A.cut_lt ea H
      exact (last_lt_same r h (Lq a d K) (L a b H)).mpr ((ih b bp).2 d ((A.sumE q p a d b K H).mp qp))
  · -- c < a
    have qa := (A.sumL q p c d a b K H l).mp qp
    have la := (A.cutL _ _ _ H).1
    refine lt_of_le_of_lt ?_ (last_left r h (L a b H))
    rcases qa.lt_or_eq with l | l
    · exact ((ih a la).2 q l).le
    · rw [l]

theorem rx_strict : StrictMono (rx r h R z o τ) := fun _ p l => (rx_main r h A τ hτ p).2 _ l

/-- **The relations between the points are those of the structure.** -/
theorem rx_fs : fsT r h (rx r h R z o τ) = R := by
  set X := rx r h R z o τ with hX
  have Xz : X z = o0 r h := rx_z r h A τ
  have Xo : X o = o1 r h := rx_o r h A τ
  have mono : StrictMono X := rx_strict r h A τ hτ
  have inj := mono.injective
  have J (p) : R.I p → Ind r h (X p) := (rx_main r h A τ hτ p).1.1
  have C (p) : R.C p → Closed r h (X p) := (rx_main r h A τ hτ p).1.2.1
  have L (p) : ∀ a b, R.N a b p → Last r h (X p) (X a) (X b) := (rx_main r h A τ hτ p).1.2.2.1
  have F (p) : ∀ x m, R.P x m p → Fac r h (X p) (X x) (pow r h (nu R m.1 - 1)) := (rx_main r h A τ hτ p).1.2.2.2
  have yz {p : Fin n} : X p = o0 r h ↔ p = z := ⟨fun e => inj (e.trans Xz.symm), fun e => by rw [e, Xz]⟩
  have mk {m : Fin n} (H : R.M m) : X m = pow r h (nu R m.1 - 1) := by
    rw [show X m = _ from rx_fac r h A τ (A.mark m H), show rx r h R z o τ o = o1 r h from Xo]; exact mul_one' r h _
  -- a last cut of a point comes from the structure
  have cut {c a b : Fin n} (K : Last r h (X c) (X a) (X b)) : R.N a b c := by
    obtain ⟨a1, b1, H⟩ := A.cut c fun e => last_ne r h K (yz.mpr e)
    obtain ⟨e1, e2⟩ := last_uniq r h K (L c a1 b1 H)
    rw [inj e1, inj e2]; exact H
  have hI (p) : Ind r h (X p) ↔ R.I p := by
    refine ⟨fun i => ?_, J p⟩
    have ne : p ≠ z := fun e => by rw [e, Xz] at i; exact absurd i.1 (lt_irrefl _)
    exact (cut (c := p) (a := z) (b := p) (by rw [Xz]; exact last_zero r h i)).2.1
  have hC (p) : Closed r h (X p) ↔ R.C p := by
    refine ⟨fun c => ?_, C p⟩
    rcases closed_ind r h c with e | i
    · rw [yz.mp e]; exact A.zC
    · by_contra nc
      obtain ⟨x, m, H⟩ := (A.fac p ((hI p).mp i)).mp nc
      exact (fac_or r h i).mpr ⟨_, _, F p x m H⟩ c
  have fc {q x m : Fin n} (K : Fac r h (X q) (X x) (X m)) : R.P x m q := by
    have i := (hI q).mp K.1
    obtain ⟨x1, m1, H⟩ := (A.fac q i).mp fun c => (fac_or r h K.1).mpr ⟨_, _, K⟩ (C q c)
    obtain ⟨e1, e2⟩ := fac_uniq r h K (F q x1 m1 H)
    rw [← mk (A.fac_m H)] at e2
    rw [inj e1, inj e2]; exact H
  have hO (p) : X p = o1 r h ↔ R.O p := by
    rw [A.one]; exact ⟨fun e => inj (e.trans Xo.symm), fun e => by rw [e, Xo]⟩
  have hM (p) : Mark r h (X p) ↔ R.M p := by
    constructor
    · rintro ⟨j, e⟩
      have G : Fac r h (imul r h j (o1 r h)) (o1 r h) (pow r h j) := fac_closed_mul r h (ind_pt r h ((none, []) : Nm I) : Ind r h (o1 r h)) (closed_base r h none) j
      rw [mul_one', ← e, ← Xo] at G
      exact A.fac_m (fc G)
    · intro H; exact ⟨_, mk H⟩
  have hX' (a b) : Next r h (X a) (X b) ↔ R.X a b := by
    have qv {a} (q : a = o ∨ R.M a) : X a = qp r h (nu R a.1) := by
      rcases q with e | m
      · rw [e, Xo, nu_o A]; rfl
      · rw [mk m]
        obtain ⟨k, hk⟩ : ∃ k, nu R a.1 = k + 1 := ⟨nu R a.1 - 1, by have := nu_pos A m; omega⟩
        rw [hk]; rfl
    constructor
    · rintro ⟨v, e1, e2⟩
      have mb : R.M b := (hM b).mp ⟨v, e2⟩
      have qa : a = o ∨ R.M a := by
        cases v with
        | zero => exact .inl (inj (e1.trans Xo.symm))
        | succ v => exact .inr ((hM a).mp ⟨v, e1⟩)
      refine (nu_iff A qa mb).mpr ?_
      rw [(qp_strict r h).injective ((qv qa).symm.trans e1), (qp_strict r h).injective ((qv (.inr mb)).symm.trans e2)]
    · intro H
      obtain ⟨qa, mb, -⟩ := A.nx a b H
      exact ⟨_, qv qa, by rw [qv (.inr mb), (nu_iff A qa mb).mp H]⟩
  have hS (b) : ∀ a c, iadd r h (X a) (X b) = X c ↔ R.S a b c := by
    induction b using WellFoundedLT.induction with
    | _ b ib =>
    by_cases eb : b = z
    · intro a c
      rw [eb, A.s0, Xz, add_zero']; exact ⟨fun e => (inj e).symm, fun e => by rw [e]⟩
    by_cases i : R.I b
    · intro a
      induction a using WellFoundedLT.induction with
      | _ a ia =>
      intro c
      by_cases ea : a = z
      · rw [ea, A.s1 b c i, Xz, zero_add']; exact ⟨fun e => (inj e).symm, fun e => by rw [e]⟩
      obtain ⟨a', e, K⟩ := A.cut a ea
      have G := L a a' e K
      by_cases l : e < b
      · rw [A.s2 a b c a' e i K l, ← ia a' (A.cutL _ _ _ K).1 c, ← G.2.1, add_absorb r h _ G.1 (J b i) (mono l)]
      · have l := not_lt.mp l
        have Q := last_glue r h (X a') G.1 (J b i) (mono.monotone l)
        rw [G.2.1] at Q
        rw [A.s3 a b c a' e i K l]
        exact ⟨fun e' => cut (e' ▸ Q), fun H => (L c a b H).2.1⟩
    · intro a c
      obtain ⟨b', f, ne, K⟩ := A.nonind eb i
      have G := L b b' f K
      rw [A.s4 a b c b' f K ne]
      obtain ⟨b1, e1, K1⟩ := A.cut b' ne
      have G1 := L b' b1 e1 K1
      have Q := last_glue r h (iadd r h (X a) (X b1)) G1.1 G.1 (last_step r h G G1)
      rw [add_assoc' r h (X a) (X b1), G1.2.1, add_assoc', G.2.1] at Q
      have lb := (A.cutL _ _ _ K).1
      constructor
      · intro e
        rw [e] at Q
        obtain ⟨c', f', H⟩ := A.cut c fun ez => last_ne r h Q (yz.mpr ez)
        obtain ⟨e3, e4⟩ := last_uniq r h Q (L c c' f' H)
        rw [← inj e4] at H
        exact ⟨c', H, (ib b' lb a c').mp e3⟩
      · rintro ⟨c', H, s⟩
        rw [← G.2.1, ← add_assoc', (ib b' lb a c').mpr s, (L c c' f H).2.1]
  have hT (x m q) : Tim r h (X x) (X m) (X q) ↔ R.T x m q := by
    by_cases mm : R.M m
    swap
    · exact iff_of_false (fun ⟨j, e, _⟩ => mm ((hM m).mp ⟨j, e⟩)) fun t => mm (A.tM _ _ _ t)
    set j := nu R m.1 - 1 with hj
    have em : X m = pow r h j := mk mm
    rw [em, tim_pow]
    induction x using WellFoundedLT.induction with
    | _ x ix' =>
    have ix (y) (l : y < x) : imul r h j (X y) = X q ↔ R.T y m q := ix' y l
    by_cases ex : x = z
    · rw [ex, A.t0 m q mm, Xz, mul_zero']; exact ⟨fun e => yz.mp e.symm, fun e => by rw [e, Xz]⟩
    by_cases i : R.I x
    swap
    · obtain ⟨a, b, ne, K⟩ := A.nonind ex i
      rw [A.t1 x m q a b mm K ne, ← ix a (A.cutL _ _ _ K).1, mul_head r h (L x a b K) fun e => ne (yz.mp e)]
    have back (H : R.P x m q) : imul r h j (X x) = X q := by
      have := (F q x m H).2.1
      rwa [tim_pow] at this
    by_cases c : R.C x
    · rw [A.t2 x m q mm i c]
      have G := fac_closed_mul r h (J x i) (C x c) j
      rw [← em] at G
      exact ⟨fun e => fc (e ▸ G), back⟩
    · obtain ⟨x', k, K⟩ := (A.fac x i).mp c
      have G := F x x' k K
      obtain ⟨j', e1, e2⟩ := fac_mul r h G
      have e1 := pow_inj r h e1
      by_cases l : k < m
      · have := nu_lt A l mm
        have := nu_pos A (A.fac_m K)
        rw [A.t3 x m q x' k mm K l, ← ix x' (A.facL _ _ _ K).1, ← e2, mul_absorb r h (fac_ind r h G) (by omega)]
      · have l := not_lt.mp l
        have := nu_mono R (Fin.le_def.mp l)
        have Q := fac_glue r h (fac_ind r h G) (show j ≤ j' by omega)
        rw [e2, ← em] at Q
        rw [A.t4 x m q x' k mm K l]
        exact ⟨fun e => fc (e ▸ Q), back⟩
  have ext {R R' : Fs n} (h1 : R.S = R'.S) (h2 : R.C = R'.C) (h3 : R.O = R'.O) (h4 : R.I = R'.I) (h5 : R.T = R'.T) (h6 : R.M = R'.M) (h7 : R.X = R'.X) :
      R = R' := by
    cases R; cases R'
    simp only at h1 h2 h3 h4 h5 h6 h7
    subst h1 h2 h3 h4 h5 h6 h7; rfl
  exact ext (funext fun a => funext fun b => funext fun c => propext (hS b a c)) (funext fun p => propext (hC p)) (funext fun p => propext (hO p))
    (funext fun p => propext (hI p)) (funext fun x => funext fun m => funext fun q => propext (hT x m q)) (funext fun p => propext (hM p))
    (funext fun a => funext fun b => propext (hX' a b))

variable [WellFoundedLT I]

theorem rx_closed : Cl r h (range (rx r h R z o τ)) := by
  refine (cl_read r h _).mpr ⟨⟨z, rx_z r h A τ⟩, ⟨o, rx_o r h A τ⟩, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    by_cases e : p = z
    · exact .inl (by rw [e]; exact rx_z r h A τ)
    · obtain ⟨a, b, H⟩ := A.cut p e
      have G := (rx_main r h A τ hτ p).1.2.2.1 a b H
      exact .inr ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, G.1, G.2.1⟩
  · rintro _ ⟨p, rfl⟩ i
    by_cases c : R.C p
    · exact .inl ((rx_main r h A τ hτ p).1.2.1 c)
    have e := rx_fs r h A τ hτ
    have ip : R.I p := by rw [← e]; exact i
    obtain ⟨x, m, H⟩ := (A.fac p ip).mp c
    have t : (fsT r h (rx r h R z o τ)).T x m p := by rw [e]; exact H.2.1
    exact .inr ⟨_, ⟨x, rfl⟩, _, ⟨m, rfl⟩, t⟩

end

/-- **The conditions are complete**: a finite structure satisfies them, for the right two places, if and only if it is the structure of a finite closed set in increasing
order. The seeds can be chosen as any increasing sequence. -/
theorem axs_iff {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {n : ℕ} (R : Fs n) :
    (∃ z o, Axs R z o) ↔ ∃ y : Fin n → (plus r h).Iter ℕ, StrictMono y ∧ Cl r h (range y) ∧ fsT r h y = R := by
  constructor
  · rintro ⟨z, o, A⟩
    have hτ : SdM R o fun p => some p.1 := ⟨fun p _ => ⟨_, rfl⟩, fun p q i j _ _ l e e' => by
      cases e; cases e'; exact l⟩
    exact ⟨rx r h R z o fun p => some p.1, rx_strict r h A _ hτ, rx_closed r h A _ hτ, rx_fs r h A _ hτ⟩
  · rintro ⟨y, m, C, rfl⟩
    exact axs_of_closed r h m C

end LogicUnity.CrossRepo.MainMeasClax

#print axioms LogicUnity.CrossRepo.MainMeasClax.axs_iff
