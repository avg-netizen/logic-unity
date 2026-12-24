import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrCopy
import LogicUnity.CrossRepo.RoadCrossRootMainMeasOtName

/-!
# The level of closed sets over the names alone

X is an arbitrary linear order. The statements speak of the names `Nor X`, of finite lists, and of X; they mention neither θ nor a filter nor an iterate. (The proofs use the iterate for θ = ℵ₁.)

* `Nor.add`, `Nor.mul`, `Nor.qn`, `fsN`: the operations and the relations, computed on names. `fs_names`: they are the operations and relations of the iterates.
* `ClN`: closed sets of names. `CopN D x`: x is a copy of D.
* `rep_nor`, `uniq_nor`, `iso_nor`, `occ_nor`: representation, uniqueness, isomorphism, occurrence, **for every linear order**.
* `least_nor`: least copies, **exactly for good orders**.
* `cmp_nor_good`: one program compares the names in all good orders. `agree_nor`: agreement of any two good orders.
* `rec_nor`: recovery of the shifts, **for every linear order**.
* `wo_nor`, `minimal_nor`: what holds exactly for well-orders.
-/

namespace LogicUnity.CrossRepo.MainMeasStr
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax LogicUnity.CrossRepo.MainMeasShe
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasOt (Nor nor_iff)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {X : Type v} [LinearOrder X] {Y : Type w} [LinearOrder Y]

/-- The normal name of a name. -/
def nor (L : Tm X) : Nor X := ⟨nrm L, (nor_iff _).mpr (nrm_idem L)⟩

theorem nor_self (L : Nor X) : nrm L.1 = L.1 := (nor_iff _).mp L.2

def Nor.add (L M : Nor X) : Nor X := nor (L.1 ++ M.1)

def Nor.mul (j : ℕ) (L : Nor X) : Nor X := nor (mulN j L.1)

/-- The names of 1, ω, ω^ω, … -/
def Nor.qn : ℕ → Nor X
  | 0 => nor [(none, [])]
  | j+1 => nor [(none, [j])]

/-- The relations between names. -/
def fsN {n : ℕ} (x : Fin n → Nor X) : Fs n where
  S a b c := Nor.add (x a) (x b) = x c
  C p := (x p).1 = [] ∨ ∃ o, (x p).1 = [(o, [])]
  O p := x p = Nor.qn 0
  I p := ∃ t, (x p).1 = [t]
  T a m c := ∃ j, x m = Nor.qn (j+1) ∧ Nor.mul j (x a) = x c
  M p := ∃ j, x p = Nor.qn (j+1)
  X a b := ∃ j, x a = Nor.qn j ∧ x b = Nor.qn (j+1)

/-- **A closed set of names**: it contains 0 and 1, with A + t also A and t, and with t·j also t and the mark j. -/
structure ClN (S : Set (Nor X)) : Prop where
  zero : nor [] ∈ S
  one : Nor.qn 0 ∈ S
  sum : ∀ L ∈ S, ∀ A t, L.1 = A ++ [t] → nor A ∈ S ∧ nor [t] ∈ S
  mul : ∀ L ∈ S, ∀ o l j, L.1 = [(o, l ++ [j])] → nor [(o, l)] ∈ S ∧ Nor.qn (j+1) ∈ S

/-- x is a copy of D. -/
def CopN (D : Dat) (x : Fin D.1 → Nor X) : Prop := StrictMono x ∧ fsN x = fsD D

/-- The shift of names. -/
def Nor.map (σ : X → Y) (L : Nor X) : Nor Y := nor (L.1.map (ren σ))

/-! ### The iterates -/

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- The points and the names. -/
noncomputable abbrev it : Nor X ≃o (plus r h).Iter X := MainMeasOt.Nor.iter r h

theorem it_nor (L : Tm X) : it r h (nor L) = pt r h L := (pt_eq_iff r h _ _).mpr (nrm_idem L)

theorem it_eq (L : Nor X) : it r h L = pt r h L.1 := rfl

theorem it_qn (v : ℕ) : it r h (Nor.qn v : Nor X) = qp r h v := by
  cases v <;> exact it_nor r h _

theorem it_add (L M : Nor X) : it r h (Nor.add L M) = iadd r h (it r h L) (it r h M) := by
  rw [Nor.add, it_nor, it_eq, it_eq, iadd_pt]

theorem it_mul (j : ℕ) (L : Nor X) : it r h (Nor.mul j L) = imul r h j (it r h L) := by
  rw [Nor.mul, it_nor, it_eq, imul_name]

theorem eq_one {L : Nor X} {M : Tm X} (n : nrm M = M) : L.1 = M ↔ it r h L = pt r h M := by
  rw [it_eq, pt_eq_iff, nor_self, n]

theorem base_nrm (o : Option X) : nrm [((o, []) : Nm X)] = [(o, [])] := rfl

theorem fs_ext {n : ℕ} {R Q : Fs n} (h1 : R.S = Q.S) (h2 : R.C = Q.C) (h3 : R.O = Q.O) (h4 : R.I = Q.I) (h5 : R.T = Q.T) (h6 : R.M = Q.M) (h7 : R.X = Q.X) : R = Q := by
  cases R; cases Q; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; rfl

theorem fs_names {n : ℕ} (x : Fin n → Nor X) : fsT r h (it r h ∘ x) = fsN x := by
  have q (L : Nor X) (v : ℕ) : it r h L = qp r h v ↔ L = Nor.qn v := by rw [← it_qn, (it r h).injective.eq_iff]
  refine fs_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext a b c; refine propext ?_
    change iadd r h (it r h (x a)) (it r h (x b)) = it r h (x c) ↔ _
    rw [← it_add, (it r h).injective.eq_iff]; rfl
  · funext p; refine propext ?_
    change Closed r h (it r h (x p)) ↔ (x p).1 = [] ∨ ∃ o, (x p).1 = [(o, [])]
    rw [it_eq, closed_name, nor_self]
    constructor
    · rintro ⟨l, H⟩
      rcases e : (x p).1 with _ | ⟨⟨o, k⟩, _ | ⟨t, M⟩⟩
      · exact .inl rfl
      · have := H (o, k) (by rw [e]; exact List.mem_cons_self)
        exact .inr ⟨o, by rw [show k = [] from this]⟩
      · rw [e] at l; simp at l
    · rintro (e | ⟨o, e⟩) <;> rw [e]
      · exact ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
      · exact ⟨le_rfl, fun t ht => by rw [List.mem_singleton.mp ht]⟩
  · funext p; exact propext (q (x p) 0)
  · funext p; refine propext ?_
    change Ind r h (it r h (x p)) ↔ ∃ t, (x p).1 = [t]
    rw [ind_iff]
    constructor
    · rintro ⟨t, e⟩
      refine ⟨nf t, ?_⟩
      have := (pt_eq_iff r h _ _).mp ((it_eq r h _).symm.trans e)
      rw [nor_self] at this; exact this
    · rintro ⟨t, e⟩; exact ⟨t, by rw [it_eq, e]⟩
  · funext a m c; refine propext (exists_congr fun j => and_congr (q (x m) (j+1)) ?_)
    change imul r h j (it r h (x a)) = it r h (x c) ↔ _
    rw [← it_mul, (it r h).injective.eq_iff]
  · funext p; exact propext (exists_congr fun j => q (x p) (j+1))
  · funext a b; exact propext (exists_congr fun j => and_congr (q (x a) j) (q (x b) (j+1)))

theorem copy_names {D : Dat} (F : Fmt D) (x : Fin D.1 → Nor X) : CopY r h D (it r h ∘ x) ↔ CopN D x := by
  constructor
  · intro H
    obtain ⟨m, e⟩ := copy_fs r h F.canon F H
    exact ⟨fun a b l => (it r h).lt_iff_lt.mp (m l), (fs_names r h x).symm.trans e⟩
  · rintro ⟨m, e⟩
    exact copy_of_fs r h F ((it r h).strictMono.comp m) ((fs_names r h x).trans e)

theorem closed_names (S : Set (Nor X)) : Cl r h (it r h '' S) ↔ ClN S := by
  have mem (L : Nor X) : it r h L ∈ it r h '' S ↔ L ∈ S := (it r h).injective.mem_set_image
  have mem' (L : Tm X) : pt r h L ∈ it r h '' S ↔ nor L ∈ S := by rw [← it_nor, mem]
  have memq (v : ℕ) : qp r h v ∈ it r h '' S ↔ Nor.qn v ∈ S := by rw [← it_qn, mem]
  constructor
  · intro C
    refine ⟨(mem' _).mp C.zero, (memq 0).mp C.one, fun L hL A t e => ?_, fun L hL o l j e => ?_⟩
    · have n := nor_self L
      rw [e] at n
      obtain ⟨a, b⟩ := C.sum (it r h L) ⟨L, hL, rfl⟩ _ _ (by rw [it_eq, e]; exact last_pt r h n)
      exact ⟨(mem' _).mp a, (mem' _).mp b⟩
    · have n := nor_self L
      rw [e] at n
      have n' : nf ((o, l ++ [j]) : Nm X) = (o, l ++ [j]) := (List.cons.inj n).1
      obtain ⟨a, b⟩ := C.mul (it r h L) ⟨L, hL, rfl⟩ _ _ (by rw [it_eq, e]; exact fac_pt r h n')
      exact ⟨(mem' _).mp a, (memq (j+1)).mp b⟩
  · intro C
    refine ⟨(mem' _).mpr C.zero, (memq 0).mpr C.one, ?_, ?_⟩
    · rintro _ ⟨L, hL, rfl⟩ a b H
      rcases List.eq_nil_or_concat L.1 with e | ⟨A, t, e⟩
      · exact absurd (by rw [it_eq, e]) (last_ne r h H)
      · rw [List.concat_eq_append] at e
        have n := nor_self L
        rw [e] at n
        rw [it_eq, e] at H
        obtain ⟨rfl, rfl⟩ := last_unique r h n H
        exact ⟨(mem' _).mpr (C.sum L hL A t e).1, (mem' _).mpr (C.sum L hL A t e).2⟩
    · rintro _ ⟨L, hL, rfl⟩ a b H
      rcases split_ind r h H.1 with ⟨o, e⟩ | ⟨o, l, j, n, e⟩
      · rw [e] at H; exact (fac_base r h H.2.1).elim
      · have e1 : L.1 = [(o, l ++ [j])] := (eq_one r h (show nrm [((o, l ++ [j]) : Nm X)] = _ from congrArg (fun t => [t]) n)).mpr e
        rw [e] at H
        obtain ⟨rfl, rfl⟩ := fac_unique r h n H
        exact ⟨(mem' _).mpr (C.mul L hL o l j e1).1, (memq (j+1)).mpr (C.mul L hL o l j e1).2⟩

theorem it_map {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {σ : X → Y} (hσ : StrictMono σ) (L : Nor X) :
    it r' h' (Nor.map σ L) = shf r h r' h' σ (it r h L) := by
  rw [Nor.map, it_nor, it_eq, shf_pt r h r' h' hσ]

end

/-! ### The statements over the names -/

theorem reg1 : (Order.succ ℵ₀ : Cardinal.{0}).IsRegular := isRegular_succ le_rfl
theorem unc1 : ℵ₀ < (Order.succ ℵ₀ : Cardinal.{0}) := Order.lt_succ _

section
variable {X : Type v} [LinearOrder X] {Y : Type v} [LinearOrder Y]

/-- Every tuple of points is a tuple of names. -/
theorem pull {n : ℕ} (x : Fin n → (plus reg1 unc1).Iter X) : it reg1 unc1 ∘ ((it reg1 unc1).symm ∘ x) = x := funext fun a => (it reg1 unc1).apply_symm_apply (x a)

/-- **Representation.** -/
theorem rep_nor (S : Set (Nor X)) : S.Finite ∧ ClN S ↔ ∃ D, Ax D ∧ ∃ x, CopN D x ∧ range x = S := by
  rw [← closed_names reg1 unc1, ← finite_image_iff (it reg1 unc1).injective.injOn, rep_lin]
  refine exists_congr fun D => and_congr_right fun A => ?_
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨(it reg1 unc1).symm ∘ y, (copy_names reg1 unc1 A.1 _).mp (by rw [pull]; exact hy), ?_⟩
    have e : range y = it reg1 unc1 '' S := e
    rw [range_comp, e, ← image_comp]; simp
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (copy_names reg1 unc1 A.1 x).mpr hx, range_comp _ _⟩

/-- **Uniqueness.** -/
theorem uniq_nor {D E : Dat} (A : Ax D) (B : Ax E) {x : Fin D.1 → Nor X} {y : Fin E.1 → Nor X} (hx : CopN D x) (hy : CopN E y) (e : range x = range y) : D = E :=
  uniq_lin reg1 unc1 A B ⟨_, (copy_names reg1 unc1 A.1 x).mpr hx, rfl⟩ ⟨_, (copy_names reg1 unc1 B.1 y).mpr hy, by rw [range_comp, range_comp, e]⟩

/-- **Two copies have the same pattern if and only if the increasing bijection keeps the relations.** -/
theorem iso_nor {D E : Dat} (A : Ax D) (B : Ax E) {x : Fin D.1 → Nor X} {y : Fin E.1 → Nor Y} (hx : CopN D x) (hy : CopN E y) :
    D = E ↔ ∃ c : D.1 = E.1, fsN x = fsN (y ∘ Fin.cast c) := by
  constructor
  · rintro rfl; exact ⟨rfl, hx.2.trans hy.2.symm⟩
  · rintro ⟨c, e⟩
    have h1 := (copy_names reg1 unc1 A.1 x).mpr hx
    have : CopN D (y ∘ Fin.cast c) := ⟨hy.1.comp (Fin.cast_strictMono c), e.symm.trans hx.2⟩
    have h2 := canon_eq reg1 unc1 A.1.canon ((copy_names reg1 unc1 A.1 _).mpr this)
    have h3 := canon_eq reg1 unc1 B.1.canon ((copy_names reg1 unc1 B.1 y).mpr hy)
    have : ∀ {n m : ℕ} (c : n = m) (z : Fin m → (plus reg1 unc1).Iter Y), typ reg1 unc1 (z ∘ Fin.cast c) = typ reg1 unc1 z := by rintro n _ rfl z; rfl
    exact h2.trans ((this c (it reg1 unc1 ∘ y)).trans h3.symm)

/-- **Occurrence**: only the number of the elements of X counts. -/
theorem occ_nor {D : Dat} (A : Ax D) : (∃ x : Fin D.1 → Nor X, CopN D x) ↔ (sdN D : ℕ∞) ≤ ENat.card X := by
  rw [← occ_lin reg1 unc1 A]
  exact ⟨fun ⟨x, hx⟩ => ⟨_, (copy_names reg1 unc1 A.1 x).mpr hx⟩, fun ⟨y, hy⟩ => ⟨(it reg1 unc1).symm ∘ y, (copy_names reg1 unc1 A.1 _).mp (by rw [pull]; exact hy)⟩⟩

/-- c is the least copy of D. -/
def LeaN (D : Dat) (c : Fin D.1 → Nor X) : Prop := CopN D c ∧ ∀ d, CopN D d → c ≤ d

theorem lea_iff {D : Dat} (F : Fmt D) (c : Fin D.1 → Nor X) : LeaN D c ↔ CopY reg1 unc1 D (it reg1 unc1 ∘ c) ∧ ∀ d, CopY reg1 unc1 D d → it reg1 unc1 ∘ c ≤ d := by
  refine and_congr (copy_names reg1 unc1 F c).symm ⟨fun H d hd p => ?_, fun H d hd p => ?_⟩
  · have := H ((it reg1 unc1).symm ∘ d) ((copy_names reg1 unc1 F _).mp (by rw [pull]; exact hd)) p
    exact (it reg1 unc1).le_symm_apply.mp this
  · exact (it reg1 unc1).le_iff_le.mp (H _ ((copy_names reg1 unc1 F d).mpr hd) p)

/-- **Least copies: exactly for the good orders.** -/
theorem least_nor : (∀ D, Ax D → (∃ x : Fin D.1 → Nor X, CopN D x) → ∃ c : Fin D.1 → Nor X, LeaN D c) ↔ Good X := by
  rw [← least_iff reg1 unc1 (X := X)]
  refine forall_congr' fun D => forall_congr' fun A => imp_congr
    ⟨fun ⟨x, hx⟩ => ⟨_, (copy_names reg1 unc1 A.1 x).mpr hx⟩, fun ⟨y, hy⟩ => ⟨(it reg1 unc1).symm ∘ y, (copy_names reg1 unc1 A.1 _).mp (by rw [pull]; exact hy)⟩⟩ ?_
  constructor
  · rintro ⟨c, hc⟩; exact ⟨_, (lea_iff A.1 c).mp hc⟩
  · rintro ⟨c, hc⟩; exact ⟨(it reg1 unc1).symm ∘ c, (lea_iff A.1 _).mpr (by rw [pull]; exact hc)⟩

/-- **The shifts are recovered**, along any two linear orders. -/
theorem rec_nor (g : Nor X → Nor Y) : (∀ D, Ax D → ∀ x : Fin D.1 → Nor X, CopN D x → CopN D (g ∘ x)) ↔ ∃ σ : X → Y, StrictMono σ ∧ ∀ L, g L = Nor.map σ L := by
  have K := rec_lin reg1 unc1 reg1 unc1 (fun p => it reg1 unc1 (g ((it reg1 unc1).symm p)))
  have L : (∃ σ : X → Y, StrictMono σ ∧ ∀ L, g L = Nor.map σ L) ↔ ∃ σ : X → Y, StrictMono σ ∧ ∀ p, it reg1 unc1 (g ((it reg1 unc1).symm p)) = shf reg1 unc1 reg1 unc1 σ p := by
    refine exists_congr fun σ => and_congr_right fun hσ => ⟨fun H p => ?_, fun H L => ?_⟩
    · rw [H, it_map reg1 unc1 reg1 unc1 hσ, OrderIso.apply_symm_apply]
    · have := H (it reg1 unc1 L)
      rw [← it_map reg1 unc1 reg1 unc1 hσ, OrderIso.symm_apply_apply] at this
      exact (it reg1 unc1).injective this
  rw [L, ← K]
  refine forall_congr' fun D => forall_congr' fun A => ⟨fun H y hy => ?_, fun H x hx => ?_⟩
  · have := H ((it reg1 unc1).symm ∘ y) ((copy_names reg1 unc1 A.1 _).mp (by rw [pull]; exact hy))
    exact (copy_names reg1 unc1 A.1 _).mpr this
  · have := H _ ((copy_names reg1 unc1 A.1 x).mpr hx)
    refine (copy_names reg1 unc1 A.1 _).mp ?_
    convert this using 1
    funext a
    simp only [Function.comp, OrderIso.symm_apply_apply]

/-- **What holds exactly for well-orders.** -/
theorem minimal_nor : (∀ D, Ax D → ∀ C : Set (Fin D.1 → Nor X), C.Nonempty → (∀ x ∈ C, CopN D x) → ∃ c, Minimal (· ∈ C) c) ↔ WellFoundedLT X := by
  rw [← minimal_iff reg1 unc1 (X := X)]
  refine forall_congr' fun D => forall_congr' fun A => ⟨fun H C ne sub => ?_, fun H C ne sub => ?_⟩
  · obtain ⟨c, hc, mc⟩ := H ((it reg1 unc1 ∘ ·) ⁻¹' C) (by obtain ⟨y, hy⟩ := ne; exact ⟨(it reg1 unc1).symm ∘ y, by rw [mem_preimage, pull]; exact hy⟩)
      fun x hx => (copy_names reg1 unc1 A.1 x).mp (sub _ hx)
    refine ⟨_, hc, fun d hd l p => ?_⟩
    have := mc (y := (it reg1 unc1).symm ∘ d) (by change it reg1 unc1 ∘ ((it reg1 unc1).symm ∘ d) ∈ C; rw [pull]; exact hd) (fun p => (it reg1 unc1).symm_apply_le.mpr (l p)) p
    exact (it reg1 unc1).le_symm_apply.mp this
  · obtain ⟨_, ⟨c, hc, rfl⟩, mc⟩ := H ((it reg1 unc1 ∘ ·) '' C) (ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (copy_names reg1 unc1 A.1 x).mpr (sub x hx))
    exact ⟨c, hc, fun d hd l p => (it reg1 unc1).le_iff_le.mp (mc ⟨d, hd, rfl⟩ (fun p => (it reg1 unc1).monotone (l p)) p)⟩

/-- **N(X) is a well-order if and only if X is.** -/
theorem wo_nor : WellFoundedLT (Nor X) ↔ WellFoundedLT X := MainMeasOt.wf_iff X

end

/-! ### One program for all good orders -/

section
variable {X : Type v} [LinearOrder X]

theorem ref_nat {D : Dat} (A : Ax D) {c : Fin D.1 → (plus reg1 unc1).Iter ℕ} (hc : CopY reg1 unc1 D c) (lc : ∀ d, CopY reg1 unc1 D d → c ≤ d) :
    c = fun a : Fin D.1 => pt reg1 unc1 (nmC D a) :=
  min_one reg1 unc1 ((ax_iff D).mp A) ⟨hc, fun d hd _ => lc d hd⟩ ((minY_iff reg1 unc1 D _).mpr ⟨_, head_mem ((ax_iff D).mp A), rfl⟩)

/-- Along a good order the least copies have the names that the program finds. -/
theorem good_ref (G : Good X) :
    (∃ σ : X → ℕ, StrictMono σ ∧ ∀ D, Ax D → ∀ c : Fin D.1 → Nor X, LeaN D c → shf reg1 unc1 reg1 unc1 σ ∘ (it reg1 unc1 ∘ c) = fun a : Fin D.1 => pt reg1 unc1 (nmC D a)) ∨
    ∃ en : ℕ → X, StrictMono en ∧ ∀ D, Ax D → ∀ c : Fin D.1 → Nor X, LeaN D c → it reg1 unc1 ∘ c = shf reg1 unc1 reg1 unc1 en ∘ fun a : Fin D.1 => pt reg1 unc1 (nmC D a) := by
  rcases good_iff.mp G with fi | ⟨en, H⟩
  · obtain ⟨m, σ, hσ, hm⟩ := exists_begin X
    refine .inl ⟨σ, hσ, fun D A c hc => ?_⟩
    obtain ⟨h1, h2⟩ := (lea_iff A.1 c).mp hc
    exact ref_nat A ((shf_copy reg1 unc1 reg1 unc1 hσ D _).mpr h1) fun d hd => least_ini reg1 unc1 reg1 unc1 G hσ (fun x y l => (hm y).mp (l.trans ((hm _).mpr ⟨x, rfl⟩))) A h1 h2 hd
  · refine .inr ⟨en, H.1, fun D A c hc => ?_⟩
    obtain ⟨h1, h2⟩ := (lea_iff A.1 c).mp hc
    have occ : ∃ x, CopY reg1 unc1 (I := ℕ) D x := (occ_lin reg1 unc1 A).mpr (by simp)
    obtain ⟨c0, k1, k2⟩ := least_good reg1 unc1 good_wf A occ
    rw [← ref_nat A k1 k2]
    exact le_antisymm (h2 _ ((shf_copy reg1 unc1 reg1 unc1 H.1 D _).mpr k1)) (least_ini reg1 unc1 reg1 unc1 good_wf H.1 (fun k x l => H.2 x k l) A k1 k2 h1)

/-- The program: it compares the names of two places. -/
def cmpT (q : (Dat × ℕ) × (Dat × ℕ)) : Bool := !cmp (nmC q.2.1 q.2.2) (nmC q.1.1 q.1.2)

theorem cmpT_primrec : Primrec cmpT :=
  Primrec.not.comp (cmp_pr.comp (nmC_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) (nmC_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))

/-- **One primitive recursive program compares the points of the least copies, in all good orders.** -/
theorem cmp_nor_good (G : Good X) {D E : Dat} (A : Ax D) (B : Ax E) {c : Fin D.1 → Nor X} {d : Fin E.1 → Nor X} (hc : LeaN D c) (hd : LeaN E d) (i : Fin D.1) (j : Fin E.1) :
    cmpT ((D, i), (E, j)) = true ↔ c i ≤ d j := by
  have le_ok (a b : Tm ℕ) : (!cmp b a) = true ↔ pt reg1 unc1 a ≤ pt reg1 unc1 b := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, cmp_iff reg1 unc1]; exact not_lt
  refine (le_ok _ _).trans ?_
  rw [← (it reg1 unc1).le_iff_le]
  rcases good_ref G with ⟨σ, hσ, H⟩ | ⟨en, hen, H⟩
  · have e1 := congrFun (H D A c hc) i
    have e2 := congrFun (H E B d hd) j
    rw [← e1, ← e2]; exact (shf_strict reg1 unc1 reg1 unc1 hσ).le_iff_le
  · have e1 : it reg1 unc1 (c i) = _ := congrFun (H D A c hc) i
    have e2 : it reg1 unc1 (d j) = _ := congrFun (H E B d hd) j
    rw [e1, e2]; exact (shf_strict reg1 unc1 reg1 unc1 hen).le_iff_le.symm

/-- **Agreement** of any two good orders. -/
theorem agree_nor {Y : Type w} [LinearOrder Y] (G : Good X) (G' : Good Y) {D E : Dat} (A : Ax D) (B : Ax E) {c : Fin D.1 → Nor X} {d : Fin E.1 → Nor X}
    {c' : Fin D.1 → Nor Y} {d' : Fin E.1 → Nor Y} (hc : LeaN D c) (hd : LeaN E d) (hc' : LeaN D c') (hd' : LeaN E d') (i : Fin D.1) (j : Fin E.1) : c i ≤ d j ↔ c' i ≤ d' j :=
  (cmp_nor_good G A B hc hd i j).symm.trans (cmp_nor_good G' A B hc' hd' i j)

end

end LogicUnity.CrossRepo.MainMeasStr
