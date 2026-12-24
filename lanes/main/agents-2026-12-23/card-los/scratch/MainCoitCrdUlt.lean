import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdCard

/-!
# Truth in the first iterate, in terms of M

M = (L_δ[V], ∈, V), M_1 = the iterate along an order with one element, an ultrapower of M with functions in M.

`tr_ult`: **for each formula φ, the relation "φ holds in M_1 at the classes of the functions f_1, …, f_n" is definable over M.** Induction on φ. The atoms are the definition of
the ultrapower; a quantifier over M_1 is a quantifier over the functions on κ in M. No Łoś theorem is used.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- An ultrapower of an isomorphic structure. -/
theorem Str.IsUlt.back {S S' T : Str.{v}} (i : Iso S S') {K : S.M} {j : S'.M → T.M} {κ : T.M} {ev : {f : S'.M // S'.Fn f (i.e K)} → T.M} (h : S'.IsUlt (i.e K) T j κ ev) :
    S.IsUlt K T (fun x => j (i.e x)) κ fun f => ev ⟨i.e f.1, i.fn.mp f.2⟩ where
  onto z := by
    obtain ⟨g, rfl⟩ := h.onto z
    exact ⟨⟨i.e.symm g.1, i.fn.mpr (by rw [i.e.apply_symm_apply]; exact g.2)⟩, congrArg ev (Subtype.ext (i.e.apply_symm_apply _))⟩
  eq f g := (h.eq _ _).trans (i.large fun x => i.ex_iff fun y => and_congr i.vl i.vl).symm
  mem f g := (h.mem _ _).trans (i.large fun x => i.ex_iff fun y => and_congr i.vl (i.ex_iff fun z => and_congr i.vl (i.mem _ _))).symm
  big f := (h.big _).trans (i.large fun x => i.ex_iff fun y => and_congr i.vl (i.big _)).symm
  const a := by
    obtain ⟨g, h1, h2⟩ := h.const (i.e a)
    refine ⟨⟨i.e.symm g.1, i.fn.mpr (by rw [i.e.apply_symm_apply]; exact g.2)⟩, fun x hx => i.vl.mpr ?_, (congrArg ev (Subtype.ext (i.e.apply_symm_apply _))).trans h2⟩
    rw [i.e.apply_symm_apply]; exact h1 _ ((i.mem _ _).mp hx)
  seed := by
    obtain ⟨g, h1, h2⟩ := h.seed
    refine ⟨⟨i.e.symm g.1, i.fn.mpr (by rw [i.e.apply_symm_apply]; exact g.2)⟩, fun x hx => i.vl.mpr ?_, (congrArg ev (Subtype.ext (i.e.apply_symm_apply _))).trans h2⟩
    rw [i.e.apply_symm_apply]; exact h1 _ ((i.mem _ _).mp hx)

section Ult
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-- Bounded formulas over the level itself. -/
theorem bd_lev {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (h : Bd n Q) : DM A V n fun x => Q (levS A V) x := by
  have := h
  obtain ⟨φ, e⟩ := this
  exact (h.dl (typeLT A)).congr fun x => (e _ _).trans ((lev_sat V (typeLT A) φ x).trans (e _ _).symm)

theorem dm_fn (hE : Ample (typeLT A)) {n : ℕ} (i : Fin n) : DM A V n fun v => (levS A V).Fn (v i) (kapL c V hE) :=
  ((bd_lev bd_fn).fix (n := 1) (kapL c V hE)).rename fun _ => i

theorem dm_vl {n : ℕ} (i j k : Fin n) : DM A V n fun v => (levS A V).Vl (v i) (v j) (v k) :=
  bd_lev (bd_vl ⟨i, fun _ _ => rfl⟩ ⟨j, fun _ _ => rfl⟩ ⟨k, fun _ _ => rfl⟩)

/-- Largeness of a definable part of κ. -/
theorem dm_large (hE : Ample (typeLT A)) {n : ℕ} {Q : (Fin n → Lev V (typeLT A)) → Lev V (typeLT A) → Prop} (h : DM A V (n+1) fun v => Q (Fin.init v) (v (Fin.last n))) :
    DM A V n fun v => (levS A V).Large (kapL c V hE) (Q v) := by
  refine Df.ex (Q := fun v (y : Lev V (typeLT A)) => (∀ x : Lev V (typeLT A), x.1 ∈ y.1 ↔ x.1 ∈ (place c).toZFSet ∧ Q v x) ∧ y.1 ∈ V) (Df.and ?_ (Dl.big _))
  refine Df.all (Q := fun (v : Fin (n+1) → Lev V (typeLT A)) (x : Lev V (typeLT A)) => x.1 ∈ (v (Fin.last n)).1 ↔ x.1 ∈ (place c).toZFSet ∧ Q (Fin.init v) x) ?_
  have h1 : DM A V (n+2) fun v => (v (Fin.last (n+1))).1 ∈ (v (Fin.last n).castSucc).1 := Dl.mem _ _
  have h2 := (Dl.memc (V := V) (X := Lev V (typeLT A)) (lev_kap (c := c) hE) (Fin.last (n+1))).and (h.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2)))
  refine ((h1.imp h2).and (h2.imp h1)).congr fun v => ?_
  have e : (Fin.init (v ∘ (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2)))) = Fin.init (Fin.init v) := by
    funext i; simp [Fin.init]
  simp only [Function.comp_apply, Fin.snoc_last, e]
  exact iff_iff_implies_and_implies

variable {hE : Ample (typeLT A)} {T : Str.{u+1}} {j : (levS A V).M → T.M} {k : T.M} {ev : {f : (levS A V).M // (levS A V).Fn f (kapL c V hE)} → T.M}

/-- φ holds in T at the classes of the functions v. -/
def TU (ev : {f : (levS A V).M // (levS A V).Fn f (kapL c V hE)} → T.M) {n : ℕ} (φ : F n) (v : Fin n → Lev V (typeLT A)) : Prop :=
  ∃ h : ∀ i, (levS A V).Fn (v i) (kapL c V hE), Tr T.E T.P φ fun i => ev ⟨v i, h i⟩

/-- **Truth in the ultrapower is definable over M.** -/
theorem tr_ult (U : (levS A V).IsUlt (kapL c V hE) T j k ev) : ∀ (n : ℕ) (φ : F n), DM A V n (TU ev φ) := by
  have fn (n : ℕ) : DM A V n fun v => ∀ i, (levS A V).Fn (v i) (kapL c V hE) := Df.allFin fun i => dm_fn hE i
  have at' {n : ℕ} {φ : F n} {Q : (Fin n → Lev V (typeLT A)) → Prop} (hQ : DM A V n Q) (e : ∀ v (h : ∀ i, (levS A V).Fn (v i) (kapL c V hE)), Tr T.E T.P φ (fun i => ev ⟨v i, h i⟩) ↔ Q v) :
      DM A V n (TU ev φ) := ((fn n).and hQ).congr fun v => ⟨fun ⟨h, k⟩ => ⟨h, (e v h).mp k⟩, fun ⟨h, k⟩ => ⟨h, (e v h).mpr k⟩⟩
  refine Rel.formula_ind (fun n => ?_) (fun n i j => ?_) (fun n i j => ?_) (fun n i => ?_) (fun n φ ψ h1 h2 => ?_) fun n φ h => ?_
  · exact at' (Q := fun _ => False) Df.false fun v h => Iff.rfl
  · refine at' (Q := fun v => (levS A V).Large (kapL c V hE) fun x => ∃ y, (levS A V).Vl (v i) x y ∧ (levS A V).Vl (v j) x y) (dm_large hE ?_) fun v h => (tr_eq _ _ _ _ _).trans (U.eq _ _)
    exact Df.ex (Q := fun (v : Fin (n+1) → Lev V (typeLT A)) y => (levS A V).Vl (v i.castSucc) (v (Fin.last n)) y ∧ (levS A V).Vl (v j.castSucc) (v (Fin.last n)) y)
      ((dm_vl i.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))).and (dm_vl j.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))))
  · refine at' (Q := fun v => (levS A V).Large (kapL c V hE) fun x => ∃ y, (levS A V).Vl (v i) x y ∧ ∃ z, (levS A V).Vl (v j) x z ∧ (levS A V).E y z) (dm_large hE ?_)
      fun v h => (tr_mem _ _ _ _ _).trans (U.mem _ _)
    refine Df.ex (Q := fun (v : Fin (n+1) → Lev V (typeLT A)) y => (levS A V).Vl (v i.castSucc) (v (Fin.last n)) y ∧ ∃ z, (levS A V).Vl (v j.castSucc) (v (Fin.last n)) z ∧ (levS A V).E y z)
      ((dm_vl i.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))).and ?_)
    exact Df.ex (Q := fun (v : Fin (n+2) → Lev V (typeLT A)) z => (levS A V).Vl (v j.castSucc.castSucc) (v (Fin.last n).castSucc) z ∧ (levS A V).E (v (Fin.last (n+1))) z)
      ((dm_vl j.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n+2))).and (Dl.mem (Fin.last (n+1)).castSucc (Fin.last (n+2))))
  · refine at' (Q := fun v => (levS A V).Large (kapL c V hE) fun x => ∃ y, (levS A V).Vl (v i) x y ∧ (levS A V).P y) (dm_large hE ?_) fun v h => (tr_big _ _ _ _).trans (U.big _)
    exact Df.ex (Q := fun (v : Fin (n+1) → Lev V (typeLT A)) y => (levS A V).Vl (v i.castSucc) (v (Fin.last n)) y ∧ (levS A V).P y)
      ((dm_vl i.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))).and (Dl.big (Fin.last (n+1))))
  · exact at' (h1.imp h2) fun v h => (tr_imp _ _ _ _ _).trans ⟨fun k ⟨_, l⟩ => ⟨h, k l⟩, fun k l => (k ⟨h, l⟩).2⟩
  · refine at' (Q := fun v => ∀ x, (levS A V).Fn x (kapL c V hE) → TU ev φ (Fin.snoc v x))
      (Df.all (Q := fun v x => (levS A V).Fn x (kapL c V hE) → TU ev φ (Fin.snoc v x)) ((dm_fn hE (Fin.last n)).imp (h.congr fun v => iff_of_eq (congrArg (TU ev φ) (Fin.snoc_init_self v))))) fun v h => ?_
    refine (tr_all _ _ _ _).trans ?_
    have sn (x : Lev V (typeLT A)) (hx : (levS A V).Fn x (kapL c V hE)) (h' : ∀ i, (levS A V).Fn ((Fin.snoc v x : Fin (n+1) → Lev V (typeLT A)) i) (kapL c V hE)) :
        (fun i => ev ⟨(Fin.snoc v x : Fin (n+1) → Lev V (typeLT A)) i, h' i⟩) = (Fin.snoc (fun i => ev ⟨v i, h i⟩) (ev ⟨x, hx⟩) : Fin (n+1) → T.M) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact (congrArg ev (Subtype.ext (Fin.snoc_last (α := fun _ => Lev V (typeLT A)) _ _))).trans (Fin.snoc_last (α := fun _ => T.M) _ _).symm
      · exact (congrArg ev (Subtype.ext (Fin.snoc_castSucc (α := fun _ => Lev V (typeLT A)) _ _ _))).trans (Fin.snoc_castSucc (α := fun _ => T.M) (ev ⟨x, hx⟩) (fun i => ev ⟨v i, h i⟩) i).symm
    constructor
    · intro k x hx
      have h' : ∀ i, (levS A V).Fn ((Fin.snoc v x : Fin (n+1) → Lev V (typeLT A)) i) (kapL c V hE) := Fin.lastCases (by rw [Fin.snoc_last]; exact hx) fun i => by rw [Fin.snoc_castSucc]; exact h i
      exact ⟨h', by rw [sn x hx h']; exact k _⟩
    · intro k y
      obtain ⟨⟨x, hx⟩, rfl⟩ := U.onto y
      obtain ⟨h', l⟩ := k x hx
      rw [sn x hx h'] at l; exact l

variable (hE) (H : NormalAt V (place c) (typeLT A))

/-- **The iterate along one point is an ultrapower of M.** -/
theorem one_ult (I : Type u) [LinearOrder I] [Unique I] : ∃ ev : {f : (levS A V).M // (levS A V).Fn f (kapL c V hE)} → (siterS hE H I).M,
    (levS A V).IsUlt (kapL c V hE) (siterS hE H I) (SIter.cst hE H I) (SIter.pt hE H default) ev := by
  let i : Iso (levS A V) (siterS hE H PEmpty.{u+1}) := ⟨Equiv.ofBijective _ (cst_bijective hE H PEmpty.{u+1}), fun x y => (cst_mem hE H x y).symm, fun x => (cst_big hE H x).symm⟩
  obtain ⟨ev, k, -⟩ := siter_succ hE H (I := PEmpty.{u+1}) (J := I) (σ := fun x => x.elim) (fun x => x.elim) (l := default) (fun x => x.elim) fun j => .inl (Subsingleton.elim _ _)
  exact ⟨_, Str.IsUlt.back i k⟩

end Ult
end LogicUnity.CrossRepo.MainCoitPart
