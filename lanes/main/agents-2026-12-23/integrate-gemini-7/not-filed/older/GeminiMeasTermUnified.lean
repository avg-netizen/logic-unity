import LogicUnity.CrossRepo.RoadCrossRootMainMeasTermIter
import LogicUnity.CrossRepo.RoadCrossRootMainMeasInRec
import LogicUnity.CrossRepo.RoadCrossRootMainMeasColRec
import LogicUnity.CrossRepo.RoadCrossRootMainMeasColSet

/-!
# One theorem for calculi with order, points, and finitely many functions in L_δ[V]

Resolves item #22 of `lanes/main/BLOCKED-OPUS56.md` (`terms`, Stage 3, one measure).
-/

namespace LogicUnity.CrossRepo.GeminiMeasTermUnified

open Set Ordinal
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart.Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ## Part 1: Finite lists of functions in L_δ[V] and their lifts to KI -/

section FunLift
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- A finite list of functions `κ^(ar k) → κ` belonging to `L_δ[V]`. -/
structure FunSys where
  num : ℕ
  ar : Fin num → ℕ
  fn : (k : Fin num) → (Fin (ar k) → Iio c) → Iio c
  mem : ∀ k, fn k ∈ (inM hE H).fn (ar k)

section Iter
variable {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- Canonical map from the inner iterate `(inM hE H).Iter I` to `KI hE H I`. -/
noncomputable def toKI (p : (inM hE H).Iter I) : KI hE H I :=
  knm hE H ((inM hE H).nm_mem p)

theorem toKI_el {f : (I → Iio c) → Iio c} (hf : f ∈ (inM hE H).names I) :
    toKI hE H ((inM hE H).el f hf) = knm hE H hf := by
  apply le_antisymm
  · exact (knm_le hE H _ _).mpr (by rw [Measured.el_nm])
  · exact (knm_le hE H _ _).mpr (by rw [Measured.el_nm])

theorem toKI_le {p q : (inM hE H).Iter I} : toKI hE H p ≤ toKI hE H q ↔ p ≤ q := by
  rw [toKI, toKI, knm_le, Measured.el_nm, Measured.el_nm]

theorem toKI_inj : Function.Injective (toKI hE H (I := I)) := fun _ _ h =>
  le_antisymm ((toKI_le hE H).mp h.le) ((toKI_le hE H).mp h.ge)

theorem toKI_surj : Function.Surjective (toKI hE H (I := I)) := fun x => by
  obtain ⟨f, hf, rfl⟩ := knm_onto hE H x
  exact ⟨(inM hE H).el f hf, toKI_el hE H hf⟩

/-- Inverse of `toKI`. -/
noncomputable def fromKI (x : KI hE H I) : (inM hE H).Iter I :=
  (toKI_surj hE H x).choose

theorem toKI_fromKI (x : KI hE H I) : toKI hE H (fromKI hE H x) = x :=
  (toKI_surj hE H x).choose_spec

theorem fromKI_toKI (p : (inM hE H).Iter I) : fromKI hE H (toKI hE H p) = p :=
  toKI_inj hE H (toKI_fromKI hE H (toKI hE H p))

theorem toKI_seed (i : I) : toKI hE H ((inM hE H).seed i) = kpt hE H i := by
  rw [Measured.seed, toKI_el]
  rfl

theorem toKI_ext {σ : I → J} (hσ : StrictMono σ) (p : (inM hE H).Iter I) :
    toKI hE H ((inM hE H).ext hσ p) = kmap hE H hσ (toKI hE H p) := by
  obtain ⟨f, hf, rfl⟩ : ∃ f hf, p = (inM hE H).el f hf :=
    ⟨_, (inM hE H).nm_mem p, ((inM hE H).el_nm p).symm⟩
  rw [Measured.ext_el, toKI_el, toKI_el]
  rfl

theorem names_comp_sigma {σ : I → J} {g : (I → Iio c) → Iio c} (hg : g ∈ (inM hE H).names I) :
    (fun s : J → Iio c => g (s ∘ σ)) ∈ (inM hE H).names J := by
  obtain ⟨m, f, a, hf, rfl⟩ := hg
  exact ⟨m, f, σ ∘ a, hf, rfl⟩

/-- Lift of a function `f ∈ (inM hE H).fn n` to `(Fin n → KI hE H I) → KI hE H I`. -/
noncomputable def kfun {n : ℕ} {f : (Fin n → Iio c) → Iio c} (hf : f ∈ (inM hE H).fn n)
    (x : Fin n → KI hE H I) : KI hE H I :=
  toKI hE H ((inM hE H).el (fun s => f (fun l => (inM hE H).nm (fromKI hE H (x l)) s))
    ((inM hE H).comp_names hf _ fun _ => (inM hE H).nm_mem _))

theorem kfun_toKI_el {n : ℕ} {f : (Fin n → Iio c) → Iio c} (hf : f ∈ (inM hE H).fn n)
    (g : Fin n → (I → Iio c) → Iio c) (hg : ∀ l, g l ∈ (inM hE H).names I) :
    kfun hE H hf (fun l => toKI hE H ((inM hE H).el (g l) (hg l))) =
      toKI hE H ((inM hE H).el (fun s => f (fun l => g l s)) ((inM hE H).comp_names hf g hg)) := by
  unfold kfun
  apply congrArg (toKI hE H)
  rw [Measured.el_eq]
  have hall : (inM hE H).ae {s : I → Iio c | ∀ l : Fin n,
      (inM hE H).nm (fromKI hE H (toKI hE H ((inM hE H).el (g l) (hg l)))) s = g l s} := by
    have hfin : ∀ l : Fin n, (inM hE H).ae {s : I → Iio c |
        (inM hE H).nm (fromKI hE H (toKI hE H ((inM hE H).el (g l) (hg l)))) s = g l s} := by
      intro l
      rw [fromKI_toKI]
      exact (inM hE H).nm_el (hg l)
    clear f hf
    induction n with
    | zero => exact ae_of_forall _ fun _ l => l.elim0
    | succ m ih =>
      have h1 := ih (g ∘ Fin.castSucc) (fun l => hg l.castSucc) (fun l => hfin l.castSucc)
      have h2 := hfin (Fin.last m)
      exact AE.mono (AE.inter h1 h2) fun s hs l => Fin.lastCases hs.2 hs.1 l
  exact AE.mono hall fun s hs => congrArg f (funext hs)

/-- **Every map `kmap hσ` commutes with every lifted function `kfun hf`.** -/
theorem kmap_kfun {n : ℕ} {f : (Fin n → Iio c) → Iio c} (hf : f ∈ (inM hE H).fn n)
    {σ : I → J} (hσ : StrictMono σ) (x : Fin n → KI hE H I) :
    kmap hE H hσ (kfun hE H hf x) = kfun hE H hf (kmap hE H hσ ∘ x) := by
  let g : Fin n → (I → Iio c) → Iio c := fun l => (inM hE H).nm (fromKI hE H (x l))
  have hg : ∀ l, g l ∈ (inM hE H).names I := fun l => (inM hE H).nm_mem _
  have hx : ∀ l, x l = toKI hE H ((inM hE H).el (g l) (hg l)) := fun l => by
    change x l = toKI hE H ((inM hE H).el ((inM hE H).nm (fromKI hE H (x l))) _)
    rw [Measured.el_nm, toKI_fromKI]
  have e1 : x = fun l => toKI hE H ((inM hE H).el (g l) (hg l)) := funext hx
  have e2 : kmap hE H hσ ∘ x = fun l =>
      toKI hE H ((inM hE H).el (fun s => g l (s ∘ σ)) (names_comp_sigma hE H (hg l))) := by
    funext l
    simp only [Function.comp_apply]
    rw [hx l, ← toKI_ext, Measured.ext_el]
  rw [e1, kfun_toKI_el, ← toKI_ext, Measured.ext_el, ← e1, e2, kfun_toKI_el]

/-- `kfun` on constant elements `jk` evaluates `f` directly on `Iio c`. -/
theorem toKI_const (a : Iio c) :
    toKI hE H ((inM hE H).el (fun _ : I → Iio c => a)
      ⟨0, fun _ => a, Fin.elim0, inner_const ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 a, rfl⟩) =
      jk hE H I ⟨place a.1, place_lt.mpr a.2⟩ := by
  rw [toKI_el]
  rfl

theorem kfun_jk {n : ℕ} {f : (Fin n → Iio c) → Iio c} (hf : f ∈ (inM hE H).fn n)
    (a : Fin n → Iio c) :
    kfun hE H hf (fun l => jk hE H I ⟨place (a l).1, place_lt.mpr (a l).2⟩) =
      jk hE H I ⟨place (f a).1, place_lt.mpr (f a).2⟩ := by
  have hc : ∀ l, (fun _ : I → Iio c => a l) ∈ (inM hE H).names I := fun l =>
    ⟨0, fun _ => a l, Fin.elim0, inner_const ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 (a l), rfl⟩
  have e : (fun l => jk hE H I ⟨place (a l).1, place_lt.mpr (a l).2⟩) =
      fun l => toKI hE H ((inM hE H).el (fun _ => a l) (hc l)) :=
    funext fun l => (toKI_const hE H (a l)).symm
  rw [e, kfun_toKI_el, ← toKI_const hE H (f a)]

end Iter
end FunLift

/-! ## Part 2: Patterns, Term-Generated Patterns, and Shift Monotonicity -/

/-- Atomic facts in the language `{<, Pt, graphs of F}` on `ℕ`-indexed variables. -/
inductive FAtom : Type
  | lt : ℕ → ℕ → FAtom
  | pt : ℕ → FAtom
  | gr : ℕ → List ℕ → ℕ → FAtom
  deriving DecidableEq

/-- `Primcodable FAtom` via encoding into `(ℕ × ℕ) ⊕ (ℕ ⊕ (ℕ × List ℕ × ℕ))`. -/
def fAtomEquiv : FAtom ≃ (ℕ × ℕ) ⊕ (ℕ ⊕ (ℕ × List ℕ × ℕ)) where
  toFun
    | .lt a b => .inl (a, b)
    | .pt a => .inr (.inl a)
    | .gr k args b => .inr (.inr (k, args, b))
  invFun
    | .inl (a, b) => .lt a b
    | .inr (.inl a) => .pt a
    | .inr (.inr (k, args, b)) => .gr k args b
  left_inv a := by cases a <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩ | a | ⟨k, args, b⟩ <;> rfl

instance : Primcodable FAtom := Primcodable.ofEquiv _ fAtomEquiv

/-- A general finite pattern: number of variables and list of signed atomic facts. -/
abbrev FPat := ℕ × List (FAtom × Bool)

/-- A term-generated pattern: `r` ordered point variables `0 .. r-1`, a straight-line list `defs`
of function applications `(k, args)` defining variables `r .. r + defs.length - 1`, and an
arbitrary list `facts` of extra signed atomic facts on all `r + defs.length` variables. -/
abbrev TPat := ℕ × List (ℕ × List ℕ) × List (FAtom × Bool)

/-- Number of variables of a term-generated pattern. -/
def tSize (P : TPat) : ℕ := P.1 + P.2.1.length

theorem tSize_comp : Computable tSize :=
  (Primrec.nat_add.comp Primrec.fst
    (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))).to_comp

/-- Syntactic well-formedness of a straight-line list `defs` starting from `cur` variables,
against a signature given by its list of arities `arL`. -/
def wfDefs (arL : List ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | cur, (k, args) :: rest =>
      decide (k < arL.length) && decide (args.length = arL.getD k 0) &&
      args.all (fun v => decide (v < cur)) && wfDefs arL (cur + 1) rest

/-- Syntactic well-formedness of a `TPat` against a signature `arL`. -/
def wfTPat (arL : List ℕ) (P : TPat) : Bool := wfDefs arL P.1 P.2.1

/-- Compile a `TPat` into a general `FPat` in `{<, Pt, graphs of F}`. -/
def toFPat (P : TPat) : FPat :=
  let ptFacts : List (FAtom × Bool) := (List.range P.1).map fun j => (.pt j, true)
  let ordFacts : List (FAtom × Bool) := (List.range (P.1 - 1)).map fun j => (.lt j (j + 1), true)
  let defFacts : List (FAtom × Bool) :=
    (List.range P.2.1.length).map fun m =>
      let d := P.2.1.getD m (0, [])
      (.gr d.1 d.2 (P.1 + m), true)
  (tSize P, ptFacts ++ ordFacts ++ defFacts ++ P.2.2)

section Patterns
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable {hE : Ample (typeLT A)} {H : NormalAt V (place c) (typeLT A)}
variable (S : FunSys hE H)

/-- The list of arities of `S`. -/
def arList : List ℕ := List.ofFn S.ar

theorem arList_length : (arList S).length = S.num := List.length_ofFn

theorem arList_getD {k : ℕ} (hk : k < S.num) : (arList S).getD k 0 = S.ar ⟨k, hk⟩ := by
  have hk' : k < (arList S).length := (arList_length S).symm ▸ hk
  rw [List.getD_eq_getElem _ _ hk']
  simp [arList]

/-- Semantic well-formedness of `P : TPat` for `S`. -/
def Wf (P : TPat) : Prop := wfTPat (arList S) P = true

theorem wf_iff_steps (P : TPat) :
    Wf S P ↔ ∀ m (hm : m < P.2.1.length),
      let d := P.2.1[m]
      ∃ (hk : d.1 < S.num), d.2.length = S.ar ⟨d.1, hk⟩ ∧ ∀ v ∈ d.2, v < P.1 + m := by
  suffices ∀ (cur : ℕ) (ds : List (ℕ × List ℕ)),
      wfDefs (arList S) cur ds = true ↔
        ∀ m (hm : m < ds.length),
          let d := ds[m]
          ∃ (hk : d.1 < S.num), d.2.length = S.ar ⟨d.1, hk⟩ ∧ ∀ v ∈ d.2, v < cur + m by
    exact this P.1 P.2.1
  intro cur ds
  induction ds generalizing cur with
  | nil => simp [wfDefs]
  | cons d rest ih =>
    rcases d with ⟨k, args⟩
    simp only [wfDefs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, arList_length]
    rw [ih (cur + 1)]
    constructor
    · rintro ⟨⟨⟨hk, hl⟩, hall⟩, hrest⟩ m hm
      cases m with
      | zero =>
        refine ⟨hk, ?_, fun v hv => by simpa using hall v hv⟩
        rwa [arList_getD S hk] at hl
      | succ m =>
        obtain ⟨hk', hl', hv'⟩ := hrest m (Nat.lt_of_succ_lt_succ hm)
        exact ⟨hk', hl', fun v hv => by have := hv' v hv; omega⟩
    · intro h
      obtain ⟨hk, hl, hall⟩ := h 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at hk hl hall
      refine ⟨⟨⟨hk, ?_⟩, fun v hv => by simpa using hall v hv⟩, fun m hm => ?_⟩
      · rwa [arList_getD S hk]
      · obtain ⟨hk', hl', hv'⟩ := h (m + 1) (Nat.succ_lt_succ hm)
        exact ⟨hk', hl', fun v hv => by have := hv' v hv; omega⟩

/-- Semantic truth of a single unsigned atomic fact at a tuple `x : Fin n → KI hE H I`. -/
def AtomHolds {I : Type u} [LinearOrder I] {n : ℕ} (x : Fin n → KI hE H I) : FAtom → Prop
  | .lt a b => ∃ (ha : a < n) (hb : b < n), x ⟨a, ha⟩ < x ⟨b, hb⟩
  | .pt a => ∃ (ha : a < n) (i : I), x ⟨a, ha⟩ = kpt hE H i
  | .gr k args b =>
      ∃ (hk : k < S.num) (hl : args.length = S.ar ⟨k, hk⟩) (hb : b < n)
        (hargs : ∀ l : Fin (S.ar ⟨k, hk⟩), args.get (l.cast hl.symm) < n),
        kfun hE H (S.mem ⟨k, hk⟩) (fun l => x ⟨args.get (l.cast hl.symm), hargs l⟩) = x ⟨b, hb⟩

/-- Semantic truth of a list of signed atomic facts. -/
def FactsHold {I : Type u} [LinearOrder I] {n : ℕ} (facts : List (FAtom × Bool)) (x : Fin n → KI hE H I) : Prop :=
  ∀ p ∈ facts, AtomHolds S x p.1 ↔ p.2 = true

/-- A copy of a general pattern `P : FPat`. -/
def FCop {I : Type u} [LinearOrder I] (P : FPat) (x : Fin P.1 → KI hE H I) : Prop :=
  FactsHold S P.2 x

/-- `kmap hσ` preserves and reflects every atomic fact. -/
theorem atomHolds_kmap {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)
    {n : ℕ} (x : Fin n → KI hE H I) (a : FAtom) :
    AtomHolds S (kmap hE H hσ ∘ x) a ↔ AtomHolds S x a := by
  cases a with
  | lt i j =>
    simp only [AtomHolds, Function.comp_apply, kmap_lt]
  | pt i =>
    simp only [AtomHolds, Function.comp_apply]
    constructor
    · rintro ⟨hi, j, hj⟩
      obtain ⟨idx, hidx⟩ := (kmap_point hE H hσ (x ⟨i, hi⟩)).mp ⟨j, hj⟩
      exact ⟨hi, idx, hidx⟩
    · rintro ⟨hi, idx, hidx⟩
      exact ⟨hi, σ idx, by rw [hidx]; rfl⟩
  | gr k args b =>
    simp only [AtomHolds, Function.comp_apply]
    refine exists_congr fun hk => exists_congr fun hl => exists_congr fun hb => exists_congr fun hargs => ?_
    have hcomp : (fun l : Fin (S.ar ⟨k, hk⟩) => kmap hE H hσ (x ⟨args.get (l.cast hl.symm), hargs l⟩)) =
        kmap hE H hσ ∘ (fun l : Fin (S.ar ⟨k, hk⟩) => x ⟨args.get (l.cast hl.symm), hargs l⟩) := rfl
    rw [hcomp, ← kmap_kfun hE H (S.mem ⟨k, hk⟩) hσ]
    exact (kmap_mono hE H hσ).injective.eq_iff

theorem factsHold_kmap {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)
    {n : ℕ} (facts : List (FAtom × Bool)) (x : Fin n → KI hE H I) :
    FactsHold S facts (kmap hE H hσ ∘ x) ↔ FactsHold S facts x :=
  forall_congr' fun p => imp_congr_right fun _ => iff_congr (atomHolds_kmap S hσ x p.1) Iff.rfl

/-- Evaluate a well-formed `TPat` in `KI hE H I` at a tuple `α : Fin P.1 → I` of point indices. -/
noncomputable def evalTPat {I : Type u} [LinearOrder I] (P : TPat) (α : Fin P.1 → I) (v : ℕ) : KI hE H I :=
  if h : v < P.1 then kpt hE H (α ⟨v, h⟩)
  else
    let m := v - P.1
    if hm : m < P.2.1.length then
      let d := P.2.1[m]
      if hk : d.1 < S.num then
        if hl : d.2.length = S.ar ⟨d.1, hk⟩ then
          if hargs : ∀ l : Fin (S.ar ⟨d.1, hk⟩), d.2.get (l.cast hl.symm) < v then
            kfun hE H (S.mem ⟨d.1, hk⟩) (fun l => evalTPat P α (d.2.get (l.cast hl.symm)))
          else kz hE H I
        else kz hE H I
      else kz hE H I
    else kz hE H I
termination_by v
decreasing_by
  exact hargs l

/-- Restrict `evalTPat` to `Fin (tSize P)`. -/
noncomputable def evalTPatFin {I : Type u} [LinearOrder I] (P : TPat) (α : Fin P.1 → I) :
    Fin (tSize P) → KI hE H I :=
  fun v => evalTPat S P α v.1

theorem evalTPat_pt {I : Type u} [LinearOrder I] (P : TPat) (α : Fin P.1 → I) {v : ℕ} (hv : v < P.1) :
    evalTPat S P α v = kpt hE H (α ⟨v, hv⟩) := by
  rw [evalTPat, dif_pos hv]

theorem kfun_congr {I : Type u} [LinearOrder I] {k₁ k₂ : Fin S.num} (hk : k₁ = k₂)
    {x₁ : Fin (S.ar k₁) → KI hE H I} {x₂ : Fin (S.ar k₂) → KI hE H I}
    (hx : ∀ l : Fin (S.ar k₁), x₁ l = x₂ (l.cast (by rw [hk]))) :
    kfun hE H (S.mem k₁) x₁ = kfun hE H (S.mem k₂) x₂ := by
  subst hk; congr 1; funext l; exact hx l

theorem evalTPat_step {I : Type u} [LinearOrder I] {P : TPat} (hW : Wf S P) (α : Fin P.1 → I)
    {m : ℕ} (hm : m < P.2.1.length) :
    let d := P.2.1[m]
    let hk := ((wf_iff_steps S P).mp hW m hm).choose
    let hl := ((wf_iff_steps S P).mp hW m hm).choose_spec.1
    evalTPat S P α (P.1 + m) =
      kfun hE H (S.mem ⟨d.1, hk⟩) (fun l => evalTPat S P α (d.2.get (l.cast hl.symm))) := by
  intro d hk hl
  have hargs : ∀ l : Fin (S.ar ⟨d.1, hk⟩), d.2.get (l.cast hl.symm) < P.1 + m := fun l =>
    ((wf_iff_steps S P).mp hW m hm).choose_spec.2 _ (List.get_mem _ _)
  rw [evalTPat, dif_neg (by omega)]
  have hm' : P.1 + m - P.1 < P.2.1.length := by simpa using hm
  rw [dif_pos hm']
  have hd : P.2.1[P.1 + m - P.1]'hm' = d := by simp [d]
  dsimp only
  have hk' : (P.2.1[P.1 + m - P.1]'hm').1 < S.num := by rw [hd]; exact hk
  have hfin : (⟨(P.2.1[P.1 + m - P.1]'hm').1, hk'⟩ : Fin S.num) = ⟨d.1, hk⟩ :=
    Fin.ext (by dsimp only; rw [hd])
  have hl' : (P.2.1[P.1 + m - P.1]'hm').2.length = S.ar ⟨_, hk'⟩ := by
    rw [hfin, hd]; exact hl
  have hargs' : ∀ l : Fin (S.ar ⟨_, hk'⟩), (P.2.1[P.1 + m - P.1]'hm').2.get (l.cast hl'.symm) < P.1 + m := fun l => by
    have heq : (P.2.1[P.1 + m - P.1]'hm').2.get (l.cast hl'.symm) = d.2.get ((l.cast (by rw [hfin])).cast hl.symm) := by
      simp [List.get_eq_getElem, d]
    rw [heq]; exact hargs _
  rw [dif_pos hk', dif_pos hl', dif_pos hargs']
  refine kfun_congr S hfin fun l => ?_
  congr 1; simp [List.get_eq_getElem, d]

/-- `kmap hσ` commutes with `evalTPat`. -/
theorem kmap_evalTPat {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)
    {P : TPat} (hW : Wf S P) (α : Fin P.1 → I) (v : ℕ) (hv : v < tSize P) :
    kmap hE H hσ (evalTPat S P α v) = evalTPat S P (σ ∘ α) v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases h1 : v < P.1
    · rw [evalTPat_pt S P α h1, evalTPat_pt S P (σ ∘ α) h1]; rfl
    · have hm : v - P.1 < P.2.1.length := by unfold tSize at hv; omega
      have ev : v = P.1 + (v - P.1) := by omega
      rw [ev, evalTPat_step S hW α hm, evalTPat_step S hW (σ ∘ α) hm, kmap_kfun]
      congr 1; funext l
      let hl := ((wf_iff_steps S P).mp hW (v - P.1) hm).choose_spec.1
      have hlt : P.2.1[v - P.1].2.get (Fin.cast hl.symm l) < v := by
        have := ((wf_iff_steps S P).mp hW (v - P.1) hm).choose_spec.2 _ (List.get_mem _ (Fin.cast hl.symm l))
        omega
      exact ih _ hlt (hlt.trans hv)

theorem kmap_evalTPatFin {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)
    {P : TPat} (hW : Wf S P) (α : Fin P.1 → I) :
    kmap hE H hσ ∘ evalTPatFin S P α = evalTPatFin S P (σ ∘ α) :=
  funext fun v => kmap_evalTPat S hσ hW α v.1 v.2

/-- **Shift monotonicity for all terms** (immediate from `kmap_shift`!):
moving the point indices `α ≤ β` up moves every evaluated term up, even when functions in `S`
are not monotone. -/
theorem evalTPatFin_mono {I : Type u} [LinearOrder I] {P : TPat} (hW : Wf S P)
    {α β : Fin P.1 → I} (hα : StrictMono α) (hβ : StrictMono β) (hle : ∀ j, α j ≤ β j) :
    evalTPatFin S P α ≤ evalTPatFin S P β := by
  let σ : ULift.{u} (Fin P.1) → I := fun x => α x.down
  let τ : ULift.{u} (Fin P.1) → I := fun x => β x.down
  have hσ : StrictMono σ := fun a b l => hα l
  have hτ : StrictMono τ := fun a b l => hβ l
  have eα : α = σ ∘ ULift.up := rfl
  have eβ : β = τ ∘ ULift.up := rfl
  intro v
  rw [eα, eβ, ← kmap_evalTPatFin S hσ hW ULift.up, ← kmap_evalTPatFin S hτ hW ULift.up]
  exact kmap_shift hE H hσ hτ (fun x => hle x.down) (evalTPatFin S P ULift.up v)

/-- **Exact characterization of copies of a well-formed `TPat`:**
`x` is a copy of `toFPat P` iff `x = evalTPatFin S P α` for some strictly increasing `α : Fin P.1 → I`
and `P.facts` holds on the canonical evaluation in `ULift (Fin P.1)`. -/
theorem tcop_iff {I : Type u} [LinearOrder I] {P : TPat} (hW : Wf S P) (x : Fin (tSize P) → KI hE H I) :
    FCop S (toFPat P) x ↔
      (∃ (α : Fin P.1 → I), StrictMono α ∧ x = evalTPatFin S P α) ∧
      FactsHold S P.2.2 (evalTPatFin S P (ULift.up : Fin P.1 → ULift.{u} (Fin P.1))) := by
  constructor
  · intro hcop
    have hpt : ∀ j : Fin P.1, ∃ i : I, x ⟨j.1, by unfold tSize; omega⟩ = kpt hE H i := by
      intro j
      have hmem : (FAtom.pt j.1, true) ∈ (toFPat P).2 := by
        simp only [toFPat, List.mem_append, List.mem_map, List.mem_range]
        exact .inl (.inl (.inl ⟨j.1, j.2, rfl⟩))
      obtain ⟨_, i, hi⟩ := (hcop _ hmem).mpr rfl
      exact ⟨i, hi⟩
    choose α hα using hpt
    have hmono : StrictMono α := by
      have step : ∀ j : ℕ, (hj : j + 1 < P.1) → α ⟨j, by omega⟩ < α ⟨j + 1, hj⟩ := by
        intro j hj
        have hmem : (FAtom.lt j (j + 1), true) ∈ (toFPat P).2 := by
          simp only [toFPat, List.mem_append, List.mem_map, List.mem_range]
          exact .inl (.inl (.inr ⟨j, by omega, rfl⟩))
        obtain ⟨h1, h2, hlt⟩ := (hcop _ hmem).mpr rfl
        have h1' : j < tSize P := h1
        have h2' : j + 1 < tSize P := h2
        change x ⟨j, h1'⟩ < x ⟨j + 1, h2'⟩ at hlt
        rw [hα ⟨j, by omega⟩, hα ⟨j + 1, hj⟩] at hlt
        exact (kpt_mono hE H).lt_iff_lt.mp hlt
      intro a b hab
      obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + 1 + d := ⟨b.1 - a.1 - 1, by omega⟩
      have h1 : α a < α ⟨a.1 + 1, by omega⟩ := step a.1 (by omega)
      have h2 : ∀ d (hd : a.1 + 1 + d < P.1), α ⟨a.1 + 1, by omega⟩ ≤ α ⟨a.1 + 1 + d, hd⟩ := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih => intro hd; exact (ih (by omega)).trans (step (a.1 + 1 + d) hd).le
      have hb : (⟨a.1 + 1 + d, by omega⟩ : Fin P.1) = b := Fin.ext hd.symm
      have h2d := h2 d (by omega)
      rw [hb] at h2d
      exact h1.trans_le h2d
    have heq : x = evalTPatFin S P α := by
      funext v
      rcases v with ⟨v, hv⟩
      induction v using Nat.strong_induction_on with
      | _ v ih =>
        by_cases h1 : v < P.1
        · change x ⟨v, hv⟩ = evalTPat S P α v
          rw [evalTPat_pt S P α h1]
          exact hα ⟨v, h1⟩
        · have hm : v - P.1 < P.2.1.length := by unfold tSize at hv; omega
          have ev : v = P.1 + (v - P.1) := by omega
          have hmem : (FAtom.gr (P.2.1[v - P.1]).1 (P.2.1[v - P.1]).2 (P.1 + (v - P.1)), true) ∈ (toFPat P).2 := by
            simp only [toFPat, List.mem_append, List.mem_map, List.mem_range]
            refine .inl (.inr ⟨v - P.1, hm, ?_⟩)
            rw [List.getD_eq_getElem _ _ hm]
          obtain ⟨hk, hl, hb, hargs, hgr⟩ := (hcop _ hmem).mpr rfl
          have hb' : P.1 + (v - P.1) < tSize P := hb
          change x ⟨v, hv⟩ = evalTPat S P α v
          have hstep' : evalTPat S P α v = kfun hE H (S.mem ⟨(P.2.1[v - P.1]).1, hk⟩)
              (fun l => evalTPat S P α ((P.2.1[v - P.1]).2.get (l.cast hl.symm))) := by
            conv_lhs => rw [ev]
            exact evalTPat_step S hW α hm
          have evx : x ⟨v, hv⟩ = kfun hE H (S.mem ⟨(P.2.1[v - P.1]).1, hk⟩)
              (fun l => x ⟨(P.2.1[v - P.1]).2.get (l.cast hl.symm), hargs l⟩) := by
            have e1 : x ⟨v, hv⟩ = x ⟨P.1 + (v - P.1), hb'⟩ := by congr 1; exact Fin.ext ev
            exact e1.trans hgr.symm
          rw [evx, hstep']
          congr 1
          funext l
          have hlt : (P.2.1[v - P.1]).2.get (l.cast hl.symm) < v := by
            have := ((wf_iff_steps S P).mp hW (v - P.1) hm).choose_spec.2 _ (List.get_mem _ (l.cast hl.symm))
            omega
          exact ih _ hlt (hlt.trans hv)
    refine ⟨⟨α, hmono, heq⟩, ?_⟩
    have hfacts : FactsHold S P.2.2 x := fun p hp =>
      hcop p (by simp only [toFPat, List.mem_append]; exact .inr hp)
    let σ : ULift.{u} (Fin P.1) → I := fun u => α u.down
    have hσ : StrictMono σ := fun a b l => hmono l
    have hcomp : kmap hE H hσ ∘ evalTPatFin S P ULift.up = x := by
      rw [heq]; exact kmap_evalTPatFin S hσ hW ULift.up
    exact (factsHold_kmap S hσ P.2.2 (evalTPatFin S P ULift.up)).mp (hcomp.symm ▸ hfacts)
  · rintro ⟨⟨α, hmono, rfl⟩, hfacts⟩ p hp
    simp only [toFPat, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨m, hm, rfl⟩) | hp
    · refine iff_of_true ⟨by change j < tSize P; unfold tSize; omega, α ⟨j, hj⟩, ?_⟩ rfl
      exact evalTPat_pt S P α hj
    · refine iff_of_true ⟨by change j < tSize P; unfold tSize; omega,
        by change j + 1 < tSize P; unfold tSize; omega, ?_⟩ rfl
      change evalTPat S P α j < evalTPat S P α (j + 1)
      rw [evalTPat_pt S P α (by omega), evalTPat_pt S P α (by omega)]
      exact kpt_mono hE H (hmono (Fin.lt_def.mpr (Nat.lt_succ_self j)))
    · rw [List.getD_eq_getElem _ _ hm]
      obtain ⟨hk, hl, hall⟩ := (wf_iff_steps S P).mp hW m hm
      refine iff_of_true ⟨hk, hl, by change P.1 + m < tSize P; unfold tSize; omega,
        fun l => by
          have := hall _ (List.get_mem _ (l.cast hl.symm))
          show _ < P.1 + P.2.1.length; omega, ?_⟩ rfl
      exact (evalTPat_step S hW α hm).symm
    · let σ : ULift.{u} (Fin P.1) → I := fun u => α u.down
      have hσ : StrictMono σ := fun a b l => hmono l
      have hcomp : kmap hE H hσ ∘ evalTPatFin S P ULift.up = evalTPatFin S P α :=
        kmap_evalTPatFin S hσ hW ULift.up
      have hff := (factsHold_kmap S hσ P.2.2 (evalTPatFin S P ULift.up)).mpr hfacts
      rw [hcomp] at hff
      exact hff p hp

end Patterns

/-! ## Part 3: The Unified Benchmark Theorem -/

section Unified
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable {hE : Ample (typeLT A)} {H : NormalAt V (place c) (typeLT A)}
variable (S : FunSys hE H)

/-- **The general term-pattern level** for a finite list `S` of functions in `L_δ[V]`. -/
noncomputable def termLevel : Level.{u+1, u+1} where
  Pat := TPat
  size := tSize
  size_comp := tSize_comp
  World := Ix.{u}
  Pt w := KI hE H w.I
  Copy P _ x := Wf S P ∧ FCop S (toFPat P) x
  Emb w w' g := ∃ (σ : w.I → w'.I) (hσ : StrictMono σ), g = kmap hE H hσ

/-- The canonical evaluation of `P : TPat` in `M_{ULift ℕ}` at `0, 1, ..., P.1 - 1`. -/
noncomputable def evalNat (P : TPat) : Fin (tSize P) → KI hE H (ULift.{u} ℕ) :=
  evalTPatFin S P fun j => ULift.up j.1

/-- **The single computability condition on `F`**: the order on closed `F`-terms in `M_ℕ`
is computable. -/
def TermComp : Prop :=
  ∃ cmp : (TPat × ℕ) × (TPat × ℕ) → Bool, Computable cmp ∧
    ∀ P Q, Wf S P → Wf S Q → ∀ (i : Fin (tSize P)) (j : Fin (tSize Q)),
      cmp ((P, i.1), (Q, j.1)) = true ↔ evalNat S P i ≤ evalNat S Q j

/-- **Part 1 (exact characterization of occurrence, unconditional)**:
`P` occurs along `I` iff `P` is well-formed, `I` has at least `P.1` elements, and `P.facts` holds
on the canonical evaluation in `M_{Fin P.1}`. -/
theorem term_occ (I : Ix.{u}) (P : TPat) :
    (termLevel S).Occurs P I ↔
      Wf S P ∧ Has I.I P.1 ∧
      FactsHold S P.2.2 (evalTPatFin S P (ULift.up : Fin P.1 → ULift.{u} (Fin P.1))) := by
  constructor
  · rintro ⟨x, hW, hcop⟩
    obtain ⟨⟨α, hmono, _⟩, hfacts⟩ := (tcop_iff S hW x).mp hcop
    exact ⟨hW, ⟨α, hmono⟩, hfacts⟩
  · rintro ⟨hW, ⟨α, hmono⟩, hfacts⟩
    exact ⟨evalTPatFin S P α, hW, (tcop_iff S hW _).mpr ⟨⟨α, hmono, rfl⟩, hfacts⟩⟩

/-- Every `Good` order `I` with `Has I r` has a least strictly increasing `r`-tuple `α₀ : Fin r → I`. -/
theorem good_least_tuple {I : Type u} [LinearOrder I] (g : MainBench.Good I) {r : ℕ} (hr : Has I r) :
    ∃ α₀ : Fin r → I, StrictMono α₀ ∧ (∀ j : Fin r, Nth j.1 (α₀ j)) ∧
      ∀ α : Fin r → I, StrictMono α → ∀ j : Fin r, α₀ j ≤ α j := by
  have hnth : ∀ j : Fin r, ∃ i : I, Nth j.1 i := fun j => g j.1 (hr.mono (Nat.succ_le_of_lt j.2))
  choose α₀ hα₀ using hnth
  have hmono : StrictMono α₀ := fun a b l => ((hα₀ a).lt_iff (hα₀ b)).mp l
  refine ⟨α₀, hmono, hα₀, fun α hα j => ?_⟩
  rcases j with ⟨j, hj⟩
  induction j with
  | zero => exact MainMeasIn.nth_zero_le (hα₀ ⟨0, hj⟩)
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : α ⟨j, by omega⟩ < α ⟨j + 1, hj⟩ := hα (Fin.lt_def.mpr (Nat.lt_succ_self j))
    exact MainMeasIn.nth_le_of (hα₀ ⟨j, by omega⟩) (hα₀ ⟨j + 1, hj⟩) (h1.trans_lt h2)

/-- For `Good I`, the canonical copy at the first `P.1` points is the unique least copy. -/
theorem term_least_of_good {I : Ix.{u}} (g : MainBench.Good I.I) {P : TPat}
    (hocc : (termLevel S).Occurs P I) :
    ∃ α₀ : Fin P.1 → I.I, StrictMono α₀ ∧ (∀ j : Fin P.1, Nth j.1 (α₀ j)) ∧
      (termLevel S).LeastCopy P I (evalTPatFin S P α₀) := by
  obtain ⟨hW, hr, hfacts⟩ := (term_occ S I P).mp hocc
  obtain ⟨α₀, hmono, hnth, hmin⟩ := good_least_tuple g hr
  refine ⟨α₀, hmono, hnth, ⟨hW, (tcop_iff S hW _).mpr ⟨⟨α₀, hmono, rfl⟩, hfacts⟩⟩, ?_⟩
  rintro d ⟨_, hd⟩
  obtain ⟨⟨α, hα, rfl⟩, _⟩ := (tcop_iff S hW d).mp hd
  exact evalTPatFin_mono S hW hmono hα (hmin α hα)

/-- **Part 2 (unconditional for EVERY `FunSys S`)**:
least copies exist along `I` iff `I` is `Good`. -/
theorem term_least (I : Ix.{u}) : (termLevel S).Least I ↔ MainBench.Good I.I := by
  constructor
  · intro h j hj
    let P : TPat := (j + 1, [], [])
    have hW : Wf S P := rfl
    have hocc : (termLevel S).Occurs P I := (term_occ S I P).mpr ⟨hW, hj, fun _ h => nomatch h⟩
    obtain ⟨d, hd⟩ := h P hocc
    obtain ⟨⟨e, em, he⟩, _⟩ := (tcop_iff S hW d).mp hd.1.2
    have hle : ∀ α : Fin (j + 1) → I.I, StrictMono α → ∀ k : Fin (j + 1), e k ≤ α k := by
      intro α hα k
      have hc : (termLevel S).Copy P I (evalTPatFin S P α) :=
        ⟨hW, (tcop_iff S hW _).mpr ⟨⟨α, hα, rfl⟩, fun _ h => nomatch h⟩⟩
      have hk := hd.2 _ hc ⟨k.1, by change k.1 < j + 1 + 0; omega⟩
      rw [he] at hk
      change evalTPat S P e k.1 ≤ evalTPat S P α k.1 at hk
      rw [evalTPat_pt S P e k.2, evalTPat_pt S P α k.2] at hk
      exact (kpt_mono hE H).le_iff_le.mp hk
    -- Below e ⟨j, _⟩ there are only e 0, ..., e (j-1)
    have low : ∀ x : I.I, x < e ⟨j, Nat.lt_succ_self j⟩ →
        ∃ k : Fin (j + 1), k < ⟨j, Nat.lt_succ_self j⟩ ∧ e k = x := by
      intro x hx
      by_contra q; push Not at q
      have key : ∀ n (hn : n < j + 1), e ⟨n, hn⟩ < x := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro hn
          rcases lt_trichotomy (e ⟨n, hn⟩) x with l | l | l
          · exact l
          · by_cases hnj : n = j
            · subst hnj; exact absurd l hx.ne'
            · exact (q ⟨n, hn⟩ (show n < j by omega) l).elim
          · -- Replace e n with x and shift the tail to contradict minimality of e
            let α : Fin (j + 1) → I.I := fun k =>
              if k.1 < n then e k else if k.1 = n then x else e k
            have hα : StrictMono α := by
              intro a b hab
              simp only [α]
              split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
              · exact em hab
              · exact ih a.1 ha1 a.2
              · exact em hab
              · omega
              · omega
              · subst ha2; exact l.trans (em hab)
              · omega
              · omega
              · exact em hab
            have hmin := hle α hα ⟨n, hn⟩
            simp only [α, lt_irrefl, ↓reduceIte] at hmin
            exact absurd l (not_lt.mpr hmin)
      exact lt_asymm (key j (Nat.lt_succ_self j)) hx
    have im : Iio (e ⟨j, Nat.lt_succ_self j⟩) = e '' Iio (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) := by
      ext x
      exact ⟨fun hx => (low x hx).imp fun k h => ⟨h.1, h.2⟩, by rintro ⟨k, hk, rfl⟩; exact em hk⟩
    refine ⟨e ⟨j, Nat.lt_succ_self j⟩, by rw [im]; exact (Set.toFinite _).image _, ?_⟩
    rw [im, Set.ncard_image_of_injective _ em.injective, ← Finset.coe_Iio, Set.ncard_coe_finset, Fin.card_Iio]
  · intro g P hocc
    obtain ⟨_, _, _, hlc⟩ := term_least_of_good S g hocc
    exact ⟨_, hlc⟩

/-- Order comparison between least copies at any `Good I` equals order comparison in `M_{ULift ℕ}`. -/
theorem evalTPatFin_le_iff_evalNat {I : Ix.{u}} (g : MainBench.Good I.I)
    {P Q : TPat} (hWP : Wf S P) (hWQ : Wf S Q)
    {α : Fin P.1 → I.I} (hα : StrictMono α) (hαn : ∀ j, Nth j.1 (α j))
    {β : Fin Q.1 → I.I} (hβ : StrictMono β) (hβn : ∀ j, Nth j.1 (β j))
    (i : Fin (tSize P)) (j : Fin (tSize Q)) :
    evalTPatFin S P α i ≤ evalTPatFin S Q β j ↔ evalNat S P i ≤ evalNat S Q j := by
  let r := max P.1 Q.1
  have hr : Has I.I r := by
    change Has I.I (max P.1 Q.1)
    rcases le_total P.1 Q.1 with h | h
    · rw [max_eq_right h]; exact ⟨β, hβ⟩
    · rw [max_eq_left h]; exact ⟨α, hα⟩
  obtain ⟨γ, hγ, hγn, _⟩ := good_least_tuple g hr
  let σ₁ : ULift.{u} (Fin r) → I.I := fun u => γ u.down
  let σ₂ : ULift.{u} (Fin r) → ULift.{u} ℕ := fun u => ULift.up u.down.1
  have hσ₁ : StrictMono σ₁ := fun a b l => hγ l
  have hσ₂ : StrictMono σ₂ := fun a b l => l
  let ιP : Fin P.1 → ULift.{u} (Fin r) := fun k => ULift.up ⟨k.1, Nat.lt_of_lt_of_le k.2 (le_max_left _ _)⟩
  let ιQ : Fin Q.1 → ULift.{u} (Fin r) := fun k => ULift.up ⟨k.1, Nat.lt_of_lt_of_le k.2 (le_max_right _ _)⟩
  have eα : α = σ₁ ∘ ιP := funext fun k => (hαn k).unique (hγn ⟨k.1, Nat.lt_of_lt_of_le k.2 (le_max_left _ _)⟩)
  have eβ : β = σ₁ ∘ ιQ := funext fun k => (hβn k).unique (hγn ⟨k.1, Nat.lt_of_lt_of_le k.2 (le_max_right _ _)⟩)
  have eP : (fun k : Fin P.1 => ULift.up k.1) = σ₂ ∘ ιP := rfl
  have eQ : (fun k : Fin Q.1 => ULift.up k.1) = σ₂ ∘ ιQ := rfl
  rw [eα, eβ, ← kmap_evalTPatFin S hσ₁ hWP ιP, ← kmap_evalTPatFin S hσ₁ hWQ ιQ]
  simp only [Function.comp_apply, (kmap_mono hE H hσ₁).le_iff_le]
  unfold evalNat
  rw [eP, eQ, ← kmap_evalTPatFin S hσ₂ hWP ιP, ← kmap_evalTPatFin S hσ₂ hWQ ιQ]
  simp only [Function.comp_apply, (kmap_mono hE H hσ₂).le_iff_le]

/-- **Part 3a (sufficiency of `TermComp S`)**: one computable program `cmp` tests all `Good I`. -/
theorem term_tests {cmp : (TPat × ℕ) × (TPat × ℕ) → Bool}
    (hcmp : ∀ P Q, Wf S P → Wf S Q → ∀ (i : Fin (tSize P)) (j : Fin (tSize Q)),
      cmp ((P, i.1), (Q, j.1)) = true ↔ evalNat S P i ≤ evalNat S Q j)
    (I : Ix.{u}) (g : MainBench.Good I.I) : (termLevel S).Tests cmp I := by
  intro P Q hP hQ
  obtain ⟨α, hα, hαn, hlP⟩ := term_least_of_good S g hP
  obtain ⟨β, hβ, hβn, hlQ⟩ := term_least_of_good S g hQ
  refine ⟨evalTPatFin S P α, evalTPatFin S Q β, hlP, hlQ, fun i j => ?_⟩
  change cmp ((P, i.1), (Q, j.1)) = true ↔ evalTPatFin S P α i ≤ evalTPatFin S Q β j
  rw [hcmp P Q ((term_occ S I P).mp hP).1 ((term_occ S I Q).mp hQ).1 i j]
  exact (evalTPatFin_le_iff_evalNat S g ((term_occ S I P).mp hP).1 ((term_occ S I Q).mp hQ).1 hα hαn hβ hβn i j).symm

/-- **Part 3b (exact iff for `TermComp S`)**: `TermComp S` holds iff `Compare` holds at `ULift ℕ`. -/
theorem termComp_iff_compare_nat :
    TermComp S ↔ (termLevel S).Compare ⟨ULift.{u} ℕ⟩ := by
  constructor
  · rintro ⟨cmp, hcomp, hcmp⟩
    exact ⟨cmp, hcomp, term_tests S hcmp ⟨ULift.{u} ℕ⟩ good_wo⟩
  · rintro ⟨t, ht, htests⟩
    let strip : TPat → TPat := fun P => (P.1, P.2.1, [])
    have hstrip : Computable strip :=
      Computable.pair Computable.fst
        (Computable.pair (Computable.fst.comp Computable.snd) (Computable.const []))
    let cmp : (TPat × ℕ) × (TPat × ℕ) → Bool := fun x =>
      t ((strip x.1.1, x.1.2), (strip x.2.1, x.2.2))
    have hcmp_comp : Computable cmp :=
      ht.comp (Computable.pair
        (Computable.pair (hstrip.comp (Computable.fst.comp Computable.fst)) (Computable.snd.comp Computable.fst))
        (Computable.pair (hstrip.comp (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd)))
    refine ⟨cmp, hcmp_comp, fun P Q hWP hWQ i j => ?_⟩
    have hW1 : Wf S (strip P) := hWP
    have hW2 : Wf S (strip Q) := hWQ
    have hocc1 : (termLevel S).Occurs (strip P) ⟨ULift.{u} ℕ⟩ :=
      (term_occ S ⟨ULift.{u} ℕ⟩ (strip P)).mpr ⟨hW1, ⟨fun k => ULift.up k.1, fun _ _ l => l⟩, fun _ h => nomatch h⟩
    have hocc2 : (termLevel S).Occurs (strip Q) ⟨ULift.{u} ℕ⟩ :=
      (term_occ S ⟨ULift.{u} ℕ⟩ (strip Q)).mpr ⟨hW2, ⟨fun k => ULift.up k.1, fun _ _ l => l⟩, fun _ h => nomatch h⟩
    obtain ⟨c, d, hc, hd, htd⟩ := htests (strip P) (strip Q) hocc1 hocc2
    obtain ⟨α, hα, hαn, hc'⟩ := term_least_of_good S (I := ⟨ULift.{u} ℕ⟩) good_wo hocc1
    obtain ⟨β, hβ, hβn, hd'⟩ := term_least_of_good S (I := ⟨ULift.{u} ℕ⟩) good_wo hocc2
    have ec : c = evalTPatFin S (strip P) α :=
      funext fun k => le_antisymm (hc.2 _ hc'.1 k) (hc'.2 _ hc.1 k)
    have ed : d = evalTPatFin S (strip Q) β :=
      funext fun k => le_antisymm (hd.2 _ hd'.1 k) (hd'.2 _ hd.1 k)
    have eα : α = fun k => ULift.up k.1 := funext fun k => by
      have hnat : Nth k.1 (ULift.up.{u} k.1) := by
        refine ⟨(Set.toFinite (Iio k.1)).image ULift.up |>.subset ?_, ?_⟩
        · intro x hx; exact ⟨x.down, hx, rfl⟩
        · have him : Iio (ULift.up.{u} k.1) = ULift.up '' Iio k.1 := by
            ext x; exact ⟨fun hx => ⟨x.down, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
          rw [him, Set.ncard_image_of_injective _ ULift.up_injective, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
      exact (hαn k).unique hnat
    have eβ : β = fun k => ULift.up k.1 := funext fun k => by
      have hnat : Nth k.1 (ULift.up.{u} k.1) := by
        refine ⟨(Set.toFinite (Iio k.1)).image ULift.up |>.subset ?_, ?_⟩
        · intro x hx; exact ⟨x.down, hx, rfl⟩
        · have him : Iio (ULift.up.{u} k.1) = ULift.up '' Iio k.1 := by
            ext x; exact ⟨fun hx => ⟨x.down, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
          rw [him, Set.ncard_image_of_injective _ ULift.up_injective, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
      exact (hβn k).unique hnat
    have eval_strip : ∀ (R : TPat) (γ : Fin R.1 → ULift.{u} ℕ) (v : ℕ),
        evalTPat S (strip R) γ v = evalTPat S R γ v := by
      intro R γ v
      induction v using Nat.strong_induction_on with
      | _ v ih =>
        rw [evalTPat, evalTPat]
        dsimp only [strip]
        by_cases h1 : v < R.1
        · rw [dif_pos h1, dif_pos h1]
        · rw [dif_neg h1, dif_neg h1]
          by_cases h2 : v - R.1 < R.2.1.length
          · rw [dif_pos h2, dif_pos h2]
            by_cases h3 : (R.2.1[v - R.1]'h2).1 < S.num
            · rw [dif_pos h3, dif_pos h3]
              by_cases h4 : (R.2.1[v - R.1]'h2).2.length = S.ar ⟨(R.2.1[v - R.1]'h2).1, h3⟩
              · rw [dif_pos h4, dif_pos h4]
                by_cases h5 : ∀ l : Fin (S.ar ⟨(R.2.1[v - R.1]'h2).1, h3⟩),
                    (R.2.1[v - R.1]'h2).2.get (l.cast h4.symm) < v
                · rw [dif_pos h5, dif_pos h5]; congr 1; funext l; exact ih _ (h5 l)
                · rw [dif_neg h5, dif_neg h5]
              · rw [dif_neg h4, dif_neg h4]
            · rw [dif_neg h3, dif_neg h3]
          · rw [dif_neg h2, dif_neg h2]
    have hti := htd i j
    rw [ec, ed, eα, eβ] at hti
    refine hti.trans ?_
    change evalTPat S (strip P) _ i.1 ≤ evalTPat S (strip Q) _ j.1 ↔ _
    rw [eval_strip P _ i.1, eval_strip Q _ j.1]
    rfl

/-- Under `TermComp S`, `Compare I ↔ Good I`. -/
theorem term_compare_of_termComp (hT : TermComp S) (I : Ix.{u}) :
    (termLevel S).Compare I ↔ MainBench.Good I.I := by
  constructor
  · rintro ⟨t, -, ht⟩
    refine (term_least S I).mp fun P hP => ?_
    obtain ⟨c, -, hc, -⟩ := ht P P hP hP
    exact ⟨c, hc⟩
  · intro g
    obtain ⟨cmp, hcomp, hcmp⟩ := hT
    exact ⟨cmp, hcomp, term_tests S hcmp I g⟩

/-- **Part 4 (unconditional for EVERY `FunSys S`)**: all `Good` linear orders agree. -/
theorem term_agree (I J : Ix.{u}) (gI : MainBench.Good I.I) (gJ : MainBench.Good J.I) :
    (termLevel S).Agree I J := by
  intro P Q hPI hPJ hQI hQJ
  obtain ⟨α₁, hα₁, hα₁n, hlPI⟩ := term_least_of_good S gI hPI
  obtain ⟨β₁, hβ₁, hβ₁n, hlQI⟩ := term_least_of_good S gI hQI
  obtain ⟨α₂, hα₂, hα₂n, hlPJ⟩ := term_least_of_good S gJ hPJ
  obtain ⟨β₂, hβ₂, hβ₂n, hlQJ⟩ := term_least_of_good S gJ hQJ
  refine ⟨_, _, _, _, hlPI, hlQI, hlPJ, hlQJ, fun i j => ?_⟩
  change evalTPatFin S P α₁ i ≤ evalTPatFin S Q β₁ j ↔ evalTPatFin S P α₂ i ≤ evalTPatFin S Q β₂ j
  rw [evalTPatFin_le_iff_evalNat S gI ((term_occ S I P).mp hPI).1 ((term_occ S I Q).mp hQI).1 hα₁ hα₁n hβ₁ hβ₁n i j,
      evalTPatFin_le_iff_evalNat S gJ ((term_occ S J P).mp hPJ).1 ((term_occ S J Q).mp hQJ).1 hα₂ hα₂n hβ₂ hβ₂n i j]

theorem term_agree_self (I : Ix.{u}) : (termLevel S).Agree I I ↔ MainBench.Good I.I := by
  refine ⟨fun h => (term_least S I).mp fun P hP => ?_, fun g => term_agree S I I g g⟩
  obtain ⟨c, -, -, -, hc, -⟩ := h P P hP hP hP hP
  exact ⟨c, hc⟩

/-- **Part 5a (unconditional)**: every embedding `kmap hσ` carries copies. -/
theorem term_emb (I J : Ix.{u}) {g : KI hE H I.I → KI hE H J.I}
    (h : (termLevel S).Emb I J g) : (termLevel S).Carries I J g := by
  obtain ⟨σ, hσ, rfl⟩ := h
  rintro P x ⟨hW, hcop⟩
  exact ⟨hW, (factsHold_kmap S hσ (toFPat P).2 x).mpr hcop⟩

/-- The **term hull** of `S` in `KI hE H I`: elements generated from ALL points `κ_i` (`i : I`)
by the functions of `S`. -/
inductive InTermHull (I : Type u) [LinearOrder I] : KI hE H I → Prop
  | pt (i : I) : InTermHull I (kpt hE H i)
  | app (k : Fin S.num) (x : Fin (S.ar k) → KI hE H I) :
      (∀ l, InTermHull I (x l)) → InTermHull I (kfun hE H (S.mem k) x)

/-- The **initial term hull** of `S` in `KI hE H I`: elements generated from the first `ω` points
of `I` (those `i : I` with `∃ n, Nth n i`) by the functions of `S`. -/
inductive InTermHull₀ (I : Type u) [LinearOrder I] : KI hE H I → Prop
  | pt (n : ℕ) (i : I) : Nth n i → InTermHull₀ I (kpt hE H i)
  | app (k : Fin S.num) (x : Fin (S.ar k) → KI hE H I) :
      (∀ l, InTermHull₀ I (x l)) → InTermHull₀ I (kfun hE H (S.mem k) x)

/-- Elements generated from a finite set of points `s : Finset I` by functions in `S`. -/
inductive InHullOver {I : Type u} [LinearOrder I] (s : Finset I) : KI hE H I → Prop
  | pt {i : I} (hi : i ∈ s) : InHullOver s (kpt hE H i)
  | app (k : Fin S.num) (x : Fin (S.ar k) → KI hE H I) :
      (∀ l, InHullOver s (x l)) → InHullOver s (kfun hE H (S.mem k) x)

theorem inHullOver_mono {I : Type u} [LinearOrder I] {s t : Finset I} (hst : s ⊆ t)
    {x : KI hE H I} (hx : InHullOver S s x) : InHullOver S t x := by
  induction hx with
  | pt hi => exact .pt (hst hi)
  | app k x _ ih => exact .app k x ih

theorem inTermHull_exists_finset {I : Type u} [LinearOrder I] {x : KI hE H I}
    (hx : InTermHull S I x) : ∃ s : Finset I, InHullOver S s x := by
  induction hx with
  | pt i => exact ⟨{i}, .pt (Finset.mem_singleton_self i)⟩
  | app k x _ ih =>
    choose s hs using ih
    refine ⟨Finset.univ.biUnion s, .app k x fun l => ?_⟩
    exact inHullOver_mono S (Finset.subset_biUnion_of_mem s (Finset.mem_univ l)) (hs l)

theorem inTermHull₀_exists_finset {I : Type u} [LinearOrder I] {x : KI hE H I}
    (hx : InTermHull₀ S I x) :
    ∃ s : Finset I, (∀ i ∈ s, ∃ m, Nth m i) ∧ InHullOver S s x := by
  induction hx with
  | pt n i hni =>
    exact ⟨{i}, fun j hj => ⟨n, (Finset.mem_singleton.mp hj) ▸ hni⟩,
      .pt (Finset.mem_singleton_self i)⟩
  | app k x _ ih =>
    choose s hN hs using ih
    refine ⟨Finset.univ.biUnion s, ?_, .app k x fun l => ?_⟩
    · intro i hi
      obtain ⟨l, -, hil⟩ := Finset.mem_biUnion.mp hi
      exact hN l i hil
    · exact inHullOver_mono S (Finset.subset_biUnion_of_mem s (Finset.mem_univ l)) (hs l)

/-- Shift non-point variable indices `≥ r` by `off`. -/
def shiftIdx (r off u : ℕ) : ℕ := if u < r then u else u + off

/-- Shift non-point variable indices in a `defs` list. -/
def shiftDefs (r off : ℕ) (defs : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  defs.map fun d => (d.1, d.2.map (shiftIdx r off))

theorem evalTPat_append_left {I : Type u} [LinearOrder I] {r : ℕ}
    {base extra : List (ℕ × List ℕ)} (hW : Wf S (r, base, []))
    (α : Fin r → I) {u : ℕ} (hu : u < r + base.length) :
    evalTPat S (r, base ++ extra, []) α u = evalTPat S (r, base, []) α u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases h1 : u < r
    · rw [evalTPat_pt S (r, base ++ extra, []) α h1, evalTPat_pt S (r, base, []) α h1]
    · have hm : u - r < base.length := by omega
      have hm' : u - r < (base ++ extra).length := by simp; omega
      obtain ⟨hk, hl, hall⟩ := (wf_iff_steps S (r, base, [])).mp hW (u - r) hm
      simp only at hk hl hall
      have hget : (base ++ extra)[u - r]'hm' = base[u - r]'hm := List.getElem_append_left hm
      have hargs : ∀ l : Fin (S.ar ⟨base[u - r].1, hk⟩), base[u - r].2.get (l.cast hl.symm) < u := fun l => by
        have := hall _ (List.get_mem _ (l.cast hl.symm)); omega
      rw [evalTPat, evalTPat, dif_neg h1, dif_neg h1, dif_pos hm', dif_pos hm]
      dsimp only
      have hk' : ((base ++ extra)[u - r]'hm').1 < S.num := by rw [hget]; exact hk
      have hfin : (⟨((base ++ extra)[u - r]'hm').1, hk'⟩ : Fin S.num) = ⟨(base[u - r]'hm).1, hk⟩ :=
        Fin.ext (by dsimp only; rw [hget])
      have hl' : ((base ++ extra)[u - r]'hm').2.length = S.ar ⟨_, hk'⟩ := by
        rw [hfin, hget]; exact hl
      have hargs' : ∀ l : Fin (S.ar ⟨_, hk'⟩), ((base ++ extra)[u - r]'hm').2.get (l.cast hl'.symm) < u := fun l => by
        have heq : ((base ++ extra)[u - r]'hm').2.get (l.cast hl'.symm) =
            (base[u - r]'hm).2.get ((l.cast (by rw [hfin])).cast hl.symm) := by
          simp [List.get_eq_getElem, hget]
        rw [heq]; exact hargs _
      rw [dif_pos hk', dif_pos hl', dif_pos hargs', dif_pos hk, dif_pos hl, dif_pos hargs]
      refine kfun_congr S hfin fun l => ?_
      have heq : ((base ++ extra)[u - r]'hm').2.get (l.cast hl'.symm) =
          (base[u - r]'hm).2.get ((l.cast (by rw [hfin])).cast hl.symm) := by
        simp [List.get_eq_getElem, hget]
      rw [heq]; exact ih _ (hargs _) ((hargs _).trans hu)

theorem wf_append_shiftDefs {r : ℕ} {base defs : List (ℕ × List ℕ)}
    (hWb : Wf S (r, base, [])) (hWd : Wf S (r, defs, [])) :
    Wf S (r, base ++ shiftDefs r base.length defs, []) := by
  rw [wf_iff_steps]
  intro m hm
  by_cases hmb : m < base.length
  · have hget : (base ++ shiftDefs r base.length defs)[m]'hm = base[m]'hmb :=
      List.getElem_append_left hmb
    simp only [hget]
    exact (wf_iff_steps S (r, base, [])).mp hWb m hmb
  · have hj : m - base.length < defs.length := by
      simp [shiftDefs] at hm; omega
    have hget : (base ++ shiftDefs r base.length defs)[m]'hm =
        ((defs[m - base.length]'hj).1, (defs[m - base.length]'hj).2.map (shiftIdx r base.length)) := by
      rw [List.getElem_append_right (by omega)]
      simp [shiftDefs]
    simp only [hget]
    obtain ⟨hk, hl, hall⟩ := (wf_iff_steps S (r, defs, [])).mp hWd (m - base.length) hj
    refine ⟨hk, by simpa using hl, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hu' := hall u hu
    unfold shiftIdx
    split_ifs <;> omega

theorem evalTPat_append_shiftDefs {I : Type u} [LinearOrder I] {r : ℕ}
    {base defs : List (ℕ × List ℕ)}
    (hWb : Wf S (r, base, [])) (hWd : Wf S (r, defs, []))
    (α : Fin r → I) {u : ℕ} (hu : u < r + defs.length) :
    evalTPat S (r, base ++ shiftDefs r base.length defs, []) α (shiftIdx r base.length u) =
      evalTPat S (r, defs, []) α u := by
  have hWall := wf_append_shiftDefs S hWb hWd
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases h1 : u < r
    · have hs : shiftIdx r base.length u = u := if_pos h1
      rw [hs, evalTPat_pt S (r, base ++ shiftDefs r base.length defs, []) α h1,
          evalTPat_pt S (r, defs, []) α h1]
    · have hs : shiftIdx r base.length u = u + base.length := if_neg h1
      have hj : u - r < defs.length := by omega
      have hm : base.length + (u - r) < (base ++ shiftDefs r base.length defs).length := by
        simp [shiftDefs]; omega
      have eu : u = r + (u - r) := by omega
      have eus : shiftIdx r base.length u = r + (base.length + (u - r)) := by rw [hs]; omega
      have hL : evalTPat S (r, base ++ shiftDefs r base.length defs, []) α (shiftIdx r base.length u) =
          kfun hE H (S.mem ⟨((base ++ shiftDefs r base.length defs)[base.length + (u - r)]'hm).1,
            ((wf_iff_steps S (r, base ++ shiftDefs r base.length defs, [])).mp hWall (base.length + (u - r)) hm).choose⟩)
            (fun l => evalTPat S (r, base ++ shiftDefs r base.length defs, []) α
              (((base ++ shiftDefs r base.length defs)[base.length + (u - r)]'hm).2.get
                (l.cast ((wf_iff_steps S (r, base ++ shiftDefs r base.length defs, [])).mp hWall (base.length + (u - r)) hm).choose_spec.1.symm))) := by
        rw [eus]; exact evalTPat_step S hWall α hm
      have hR : evalTPat S (r, defs, []) α u =
          kfun hE H (S.mem ⟨(defs[u - r]'hj).1, ((wf_iff_steps S (r, defs, [])).mp hWd (u - r) hj).choose⟩)
            (fun l => evalTPat S (r, defs, []) α
              ((defs[u - r]'hj).2.get
                (l.cast ((wf_iff_steps S (r, defs, [])).mp hWd (u - r) hj).choose_spec.1.symm))) := by
        conv_lhs => rw [eu]
        exact evalTPat_step S hWd α hj
      rw [hL, hR]
      have hget : (base ++ shiftDefs r base.length defs)[base.length + (u - r)]'hm =
          ((defs[u - r]'hj).1, (defs[u - r]'hj).2.map (shiftIdx r base.length)) := by
        rw [List.getElem_append_right (Nat.le_add_right base.length (u - r))]
        simp [shiftDefs]
      have hfin : (⟨((base ++ shiftDefs r base.length defs)[base.length + (u - r)]'hm).1,
          ((wf_iff_steps S (r, base ++ shiftDefs r base.length defs, [])).mp hWall (base.length + (u - r)) hm).choose⟩ : Fin S.num) =
          ⟨(defs[u - r]'hj).1, ((wf_iff_steps S (r, defs, [])).mp hWd (u - r) hj).choose⟩ :=
        Fin.ext (by dsimp only; rw [hget])
      refine kfun_congr S hfin fun l => ?_
      let hl := ((wf_iff_steps S (r, defs, [])).mp hWd (u - r) hj).choose_spec.1
      have harg_lt : (defs[u - r]'hj).2.get (Fin.cast hl.symm (l.cast (by rw [hfin]))) < u := by
        have := ((wf_iff_steps S (r, defs, [])).mp hWd (u - r) hj).choose_spec.2 _
          (List.get_mem _ (Fin.cast hl.symm (l.cast (by rw [hfin]))))
        dsimp only at this; omega
      have hgetl : ((base ++ shiftDefs r base.length defs)[base.length + (u - r)]'hm).2.get
          (Fin.cast ((wf_iff_steps S (r, base ++ shiftDefs r base.length defs, [])).mp hWall (base.length + (u - r)) hm).choose_spec.1.symm l) =
          shiftIdx r base.length ((defs[u - r]'hj).2.get (Fin.cast hl.symm (l.cast (by rw [hfin])))) := by
        simp [List.get_eq_getElem, hget]
      rw [hgetl]
      exact ih _ harg_lt (harg_lt.trans hu)

/-- Merge `n` term-evaluations over the same `α : Fin r → I` into a single `defs` list. -/
theorem merge_evalTPat {I : Type u} [LinearOrder I] {r n : ℕ} (α : Fin r → I)
    (x : Fin n → KI hE H I)
    (hx : ∀ l : Fin n, ∃ (defs : List (ℕ × List ℕ)) (v : ℕ),
      Wf S (r, defs, []) ∧ v < r + defs.length ∧ evalTPat S (r, defs, []) α v = x l) :
    ∃ (defs : List (ℕ × List ℕ)) (vs : Fin n → ℕ),
      Wf S (r, defs, []) ∧ (∀ l, vs l < r + defs.length) ∧
      (∀ l, evalTPat S (r, defs, []) α (vs l) = x l) := by
  induction n with
  | zero => exact ⟨[], Fin.elim0, rfl, fun l => l.elim0, fun l => l.elim0⟩
  | succ n ih =>
    obtain ⟨defs₀, vs₀, hW₀, hv₀, he₀⟩ := ih (x ∘ Fin.castSucc) (fun l => hx l.castSucc)
    obtain ⟨defs₁, v₁, hW₁, hv₁, he₁⟩ := hx (Fin.last n)
    refine ⟨defs₀ ++ shiftDefs r defs₀.length defs₁,
      Fin.snoc vs₀ (shiftIdx r defs₀.length v₁),
      wf_append_shiftDefs S hW₀ hW₁, ?_, ?_⟩
    · intro l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp only [Fin.snoc_last, List.length_append, shiftDefs, List.length_map]
        unfold shiftIdx; split_ifs <;> omega
      · simp only [Fin.snoc_castSucc, List.length_append, shiftDefs, List.length_map]
        have := hv₀ i; omega
    · intro l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp only [Fin.snoc_last]
        rw [evalTPat_append_shiftDefs S hW₀ hW₁ α hv₁, he₁]
      · simp only [Fin.snoc_castSucc]
        rw [evalTPat_append_left S hW₀ α (hv₀ i), he₀ i]; rfl

/-- Every element of `InHullOver S s` is realized by a well-formed fact-free `TPat` over any
`α : Fin r → I` whose range covers `s`. -/
theorem inHullOver_realized {I : Type u} [LinearOrder I] {r : ℕ} {s : Finset I}
    (α : Fin r → I) (hcov : ∀ i ∈ s, ∃ j : Fin r, α j = i)
    {x : KI hE H I} (hx : InHullOver S s x) :
    ∃ (defs : List (ℕ × List ℕ)) (v : ℕ),
      Wf S (r, defs, []) ∧ v < r + defs.length ∧ evalTPat S (r, defs, []) α v = x := by
  induction hx with
  | pt hi =>
    obtain ⟨j, rfl⟩ := hcov _ hi
    exact ⟨[], j.1, rfl, by simp [j.2], evalTPat_pt S (r, [], []) α j.2⟩
  | app k x _ ih =>
    obtain ⟨defs, vs, hW, hvs, hev⟩ := merge_evalTPat S α x ih
    let defs' := defs ++ [(k.1, List.ofFn vs)]
    have hW' : Wf S (r, defs', []) := by
      rw [wf_iff_steps]
      intro m hm
      by_cases hmd : m < defs.length
      · have hget : defs'[m]'hm = defs[m]'hmd := List.getElem_append_left hmd
        simp only [hget]
        exact (wf_iff_steps S (r, defs, [])).mp hW m hmd
      · have hm_eq : m = defs.length := by simp [defs'] at hm; omega
        subst hm_eq
        have hget : defs'[defs.length]'hm = (k.1, List.ofFn vs) := by simp [defs']
        simp only [hget]
        refine ⟨k.2, List.length_ofFn, fun u hu => ?_⟩
        obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hu
        exact hvs l
    refine ⟨defs', r + defs.length, hW', by simp [defs'], ?_⟩
    have hm : defs.length < defs'.length := by simp [defs']
    rw [evalTPat_step S hW' α hm]
    have hget : defs'[defs.length]'hm = (k.1, List.ofFn vs) := by simp [defs']
    have hfin : (⟨(defs'[defs.length]'hm).1, ((wf_iff_steps S (r, defs', [])).mp hW' defs.length hm).choose⟩ : Fin S.num) = k :=
      Fin.ext (by dsimp only; rw [hget])
    refine kfun_congr S hfin fun l => ?_
    have hgetl : (defs'[defs.length]'hm).2.get
        (Fin.cast ((wf_iff_steps S (r, defs', [])).mp hW' defs.length hm).choose_spec.1.symm l) =
        vs (l.cast (by rw [hfin])) := by
      simp [List.get_eq_getElem, hget]; rfl
    rw [hgetl, evalTPat_append_left S hW α (hvs _), hev _]

/-- **Part 5b (Recovery on the entire term hull, unconditional for ALL `I, J`)**:
every map `g` carrying copies of `termLevel S` induces a `StrictMono` `σ : I → J`,
agrees with `kmap hσ` on every element of `InTermHull S I`, and consequently commutes with
every `f_k ∈ S` on tuples from `InTermHull S I`. -/
theorem term_hull_recover (I J : Ix.{u}) {g : KI hE H I.I → KI hE H J.I}
    (h : (termLevel S).Carries I J g) :
    ∃ (σ : I.I → J.I) (hσ : StrictMono σ),
      (∀ i, g (kpt hE H i) = kpt hE H (σ i)) ∧
      (∀ x, InTermHull S I.I x → g x = kmap hE H hσ x) ∧
      (∀ (k : Fin S.num) (x : Fin (S.ar k) → KI hE H I.I),
        (∀ l, InTermHull S I.I (x l)) →
        g (kfun hE H (S.mem k) x) = kfun hE H (S.mem k) (g ∘ x)) := by
  have hpt : ∀ i : I.I, ∃ j : J.I, g (kpt hE H i) = kpt hE H j := by
    intro i
    let P : TPat := (1, [], [])
    have hc : (termLevel S).Copy P I (fun _ => kpt hE H i) := by
      refine ⟨rfl, (tcop_iff S (P := P) rfl _).mpr ⟨⟨fun _ => i, fun a b l => ?_, ?_⟩, fun _ h => nomatch h⟩⟩
      · fin_cases a; fin_cases b; exact absurd l (lt_irrefl _)
      · funext v; exact (evalTPat_pt S P (fun _ => i) v.2).symm
    have hg := h P _ hc
    obtain ⟨⟨β, _, hβ⟩, _⟩ := (tcop_iff S (P := P) rfl _).mp hg.2
    refine ⟨β ⟨0, one_pos⟩, ?_⟩
    have := congrFun hβ ⟨0, one_pos⟩
    simp only [Function.comp_apply] at this
    exact this.trans (evalTPat_pt S P β one_pos)
  choose σ hσ_eq using hpt
  have hσ : StrictMono σ := by
    intro i₁ i₂ hlt
    let P : TPat := (2, [], [])
    let α : Fin 2 → I.I := ![i₁, i₂]
    have hα : StrictMono α := fun a b l => by
      fin_cases a <;> fin_cases b <;> simp_all [α]
    have hc : (termLevel S).Copy P I (evalTPatFin S P α) :=
      ⟨rfl, (tcop_iff S (P := P) rfl _).mpr ⟨⟨α, hα, rfl⟩, fun _ h => nomatch h⟩⟩
    have hg := h P _ hc
    have hmem : (FAtom.lt 0 1, true) ∈ (toFPat P).2 := by
      simp [toFPat, P]
    obtain ⟨h1, h2, hglt⟩ := (hg.2 _ hmem).mpr rfl
    have h1' : 0 < tSize P := h1
    have h2' : 1 < tSize P := h2
    change g (evalTPatFin S P α ⟨0, h1'⟩) < g (evalTPatFin S P α ⟨1, h2'⟩) at hglt
    change g (evalTPat S P α 0) < g (evalTPat S P α 1) at hglt
    rw [evalTPat_pt S P α (by decide), evalTPat_pt S P α (by decide)] at hglt
    simp only [α, hσ_eq] at hglt
    exact (kpt_mono hE H).lt_iff_lt.mp hglt
  have hhull : ∀ x, InTermHull S I.I x → g x = kmap hE H hσ x := by
    intro x hx
    obtain ⟨s, hs⟩ := inTermHull_exists_finset S hx
    let r := s.card
    let e : Fin r ↪o I.I := s.orderEmbOfFin rfl
    have hcov : ∀ i ∈ s, ∃ j : Fin r, e j = i := fun i hi => by
      have : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
    obtain ⟨defs, v, hW, hv, hev⟩ := inHullOver_realized S e hcov hs
    let P : TPat := (r, defs, [])
    have hc : (termLevel S).Copy P I (evalTPatFin S P e) :=
      ⟨hW, (tcop_iff S hW _).mpr ⟨⟨e, e.strictMono, rfl⟩, fun _ h => nomatch h⟩⟩
    have hg := h P _ hc
    obtain ⟨⟨β, _, hβ⟩, _⟩ := (tcop_iff S hW _).mp hg.2
    have eβ : β = σ ∘ e := funext fun j => by
      have hj := congrFun hβ ⟨j.1, by change j.1 < r + defs.length; omega⟩
      simp only [Function.comp_apply] at hj
      change g (evalTPat S P e j.1) = evalTPat S P β j.1 at hj
      rw [evalTPat_pt S P e j.2, evalTPat_pt S P β j.2, hσ_eq] at hj
      exact ((kpt_mono hE H).injective hj).symm
    have hgv := congrFun hβ ⟨v, hv⟩
    simp only [Function.comp_apply] at hgv
    rw [← hev]
    exact hgv.trans (by rw [eβ, ← kmap_evalTPatFin S hσ hW e]; rfl)
  refine ⟨σ, hσ, hσ_eq, hhull, fun k x hx => ?_⟩
  rw [hhull _ (.app k x hx), kmap_kfun]
  congr 1; funext l; exact (hhull _ (hx l)).symm

/-- Elements named by least copies of `termLevel S` in `I`. -/
def Named (I : Ix.{u}) (x : KI hE H I.I) : Prop :=
  ∃ (P : TPat) (c : Fin (tSize P) → KI hE H I.I) (v : Fin (tSize P)),
    (termLevel S).LeastCopy P I c ∧ c v = x

/-- **Characterization of named elements**: for every `Good I`, the elements named by least
copies of `termLevel S` are *exactly* the initial term hull `InTermHull₀ S I`. -/
theorem term_named_iff {I : Ix.{u}} (g : MainBench.Good I.I) (x : KI hE H I.I) :
    Named S I x ↔ InTermHull₀ S I.I x := by
  constructor
  · rintro ⟨P, c, v, hlc, rfl⟩
    have hocc : (termLevel S).Occurs P I := ⟨c, hlc.1⟩
    obtain ⟨α, hα, hαn, hlc'⟩ := term_least_of_good S g hocc
    have ec : c = evalTPatFin S P α :=
      funext fun w => le_antisymm (hlc.2 _ hlc'.1 w) (hlc'.2 _ hlc.1 w)
    rw [ec]
    have hW : Wf S P := hlc.1.1
    rcases v with ⟨v, hv⟩
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      change InTermHull₀ S I.I (evalTPat S P α v)
      by_cases h1 : v < P.1
      · rw [evalTPat_pt S P α h1]
        exact .pt v (α ⟨v, h1⟩) (hαn ⟨v, h1⟩)
      · have hm : v - P.1 < P.2.1.length := by unfold tSize at hv; omega
        have ev : v = P.1 + (v - P.1) := by omega
        rw [ev, evalTPat_step S hW α hm]
        refine .app _ _ fun l => ?_
        let hl := ((wf_iff_steps S P).mp hW (v - P.1) hm).choose_spec.1
        have hlt : P.2.1[v - P.1].2.get (Fin.cast hl.symm l) < v := by
          have := ((wf_iff_steps S P).mp hW (v - P.1) hm).choose_spec.2 _ (List.get_mem _ (Fin.cast hl.symm l))
          omega
        exact ih _ hlt (hlt.trans hv)
  · intro hx
    obtain ⟨s, hN, hs⟩ := inTermHull₀_exists_finset S hx
    have hcov_ex : ∃ (r : ℕ) (α : Fin r → I.I),
        StrictMono α ∧ (∀ k, Nth k.1 (α k)) ∧ (∀ i ∈ s, ∃ k : Fin r, α k = i) := by
      by_cases hne : s.Nonempty
      · let imax := s.max' hne
        obtain ⟨m₀, hm₀⟩ := hN imax (s.max'_mem hne)
        have hhas : Has I.I (m₀ + 1) := by
          let t : Finset I.I := insert imax hm₀.1.toFinset
          have hcard : t.card = m₀ + 1 := by
            rw [Finset.card_insert_of_notMem (by simp [Set.Finite.mem_toFinset])]
            have : hm₀.1.toFinset.card = (Iio imax).ncard := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
            have hnc : (Iio imax).ncard = m₀ := hm₀.2
            omega
          exact ⟨t.orderEmbOfFin hcard, (t.orderEmbOfFin hcard).strictMono⟩
        obtain ⟨α, hα, hαn, _⟩ := good_least_tuple g hhas
        refine ⟨m₀ + 1, α, hα, hαn, fun i hi => ?_⟩
        obtain ⟨m, hm⟩ := hN i hi
        have hle_im : i ≤ imax := s.le_max' i hi
        have hm_le : m ≤ m₀ := by
          rw [← hm.2, ← hm₀.2]
          exact Set.ncard_le_ncard (fun y hy => lt_of_lt_of_le hy hle_im) hm₀.1
        refine ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, (hαn ⟨m, Nat.lt_succ_of_le hm_le⟩).unique hm⟩
      · exact ⟨0, Fin.elim0, fun a => a.elim0, fun a => a.elim0,
          fun i hi => absurd ⟨i, hi⟩ hne⟩
    obtain ⟨r, α, hα, hαn, hcov⟩ := hcov_ex
    obtain ⟨defs, v, hW, hv, hev⟩ := inHullOver_realized S α hcov hs
    let P : TPat := (r, defs, [])
    have hocc : (termLevel S).Occurs P I :=
      ⟨evalTPatFin S P α, hW, (tcop_iff S hW _).mpr ⟨⟨α, hα, rfl⟩, fun _ h => nomatch h⟩⟩
    obtain ⟨α', hα', hα'n, hlc⟩ := term_least_of_good S g hocc
    have eα : α' = α := funext fun k => (hα'n k).unique (hαn k)
    rw [eα] at hlc
    exact ⟨P, evalTPatFin S P α, ⟨v, hv⟩, hlc, hev⟩

/-- **Named recovery**: for every `Good I` and every `J`, any map `g` carrying copies agrees with
some `kmap hσ` on all `Named S I` elements (the initial term hull `InTermHull₀ S I`). -/
theorem term_named_recover {I J : Ix.{u}} (gI : MainBench.Good I.I)
    {g : KI hE H I.I → KI hE H J.I} (h : (termLevel S).Carries I J g) :
    ∃ (σ : I.I → J.I) (hσ : StrictMono σ),
      ∀ x, Named S I x → g x = kmap hE H hσ x := by
  obtain ⟨σ, hσ, _, hhull, _⟩ := term_hull_recover S I J h
  refine ⟨σ, hσ, fun x hx => hhull x ?_⟩
  have h0 := (term_named_iff S gI x).mp hx
  clear hx
  induction h0 with
  | pt _ i _ => exact .pt i
  | app k x _ ih => exact .app k x ih

/-! ### Part 3b: Uniform computable occurrence decider under `TermComp S` -/

/-- Bounded universal quantifier over `0 .. n-1` as a `Bool`, easily `Computable`. -/
def natAllB {α : Type*} (f : α × ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => true
  | n + 1 => f (a, n) && natAllB f a n

theorem natAllB_eq_true {α : Type*} {f : α × ℕ → Bool} {a : α} {n : ℕ} :
    natAllB f a n = true ↔ ∀ i < n, f (a, i) = true := by
  induction n with
  | zero => simp [natAllB]
  | succ n ih =>
    simp only [natAllB, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h1, h2⟩ i hi => by rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl; exacts [h2 i l, h1],
      fun h => ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩⟩

theorem natAllB_comp {α : Type*} [Primcodable α] {f : α × ℕ → Bool} (hf : Computable f) :
    Computable (fun p : α × ℕ => natAllB f p.1 p.2) := by
  have hstep : Computable₂ (fun (p : α × ℕ) (q : ℕ × Bool) => f (p.1, q.1) && q.2) :=
    (Primrec.and.to_comp.comp (hf.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd))) (Computable.snd.comp Computable.snd)).to₂
  have hrec := Computable.nat_rec Computable.snd (Computable.const true) hstep
  refine hrec.of_eq fun ⟨a, n⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [natAllB, ih]

/-- List universal quantifier via `natAllB` + `List.getElem?`. -/
def listAllB {α β : Type*} (f : α × β → Bool) (a : α) (l : List β) : Bool :=
  natAllB (fun p : (α × List β) × ℕ => match p.1.2[p.2]? with | some b => f (p.1.1, b) | none => true) (a, l) l.length

theorem listAllB_eq_true {α β : Type*} {f : α × β → Bool} {a : α} {l : List β} :
    listAllB f a l = true ↔ ∀ b ∈ l, f (a, b) = true := by
  unfold listAllB
  rw [natAllB_eq_true]
  constructor
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have := h i hi
    rwa [List.getElem?_eq_getElem hi] at this
  · intro h i hi
    rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)

theorem listAllB_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α × β → Bool} (hf : Computable f) :
    Computable (fun p : α × List β => listAllB f p.1 p.2) := by
  have hget : Computable (fun p : (α × List β) × ℕ => p.1.2[p.2]?) :=
    Primrec.list_getElem?.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
  have hsome : Computable₂ (fun (p : (α × List β) × ℕ) (b : β) => f (p.1.1, b)) :=
    (hf.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)).to₂
  have hstep := Computable.option_casesOn hget (Computable.const true) hsome
  exact ((natAllB_comp hstep).comp
    (Computable.pair Computable.id (Primrec.list_length.to_comp.comp Computable.snd))).of_eq fun ⟨a, l⟩ => by
      unfold listAllB
      congr 1; funext p; cases p.1.2[p.2]? <;> rfl

/-- Bounded existential quantifier over `0 .. n-1`. -/
def natAnyB {α : Type*} (f : α × ℕ → Bool) (a : α) (n : ℕ) : Bool :=
  !natAllB (fun p => !f p) a n

theorem natAnyB_eq_true {α : Type*} {f : α × ℕ → Bool} {a : α} {n : ℕ} :
    natAnyB f a n = true ↔ ∃ i < n, f (a, i) = true := by
  unfold natAnyB
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, natAllB_eq_true]
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_forall, Classical.not_not, exists_prop]

theorem natAnyB_comp {α : Type*} [Primcodable α] {f : α × ℕ → Bool} (hf : Computable f) :
    Computable (fun p : α × ℕ => natAnyB f p.1 p.2) :=
  Primrec.not.to_comp.comp (natAllB_comp (Primrec.not.to_comp.comp hf))

theorem comp_decide_le : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
  (Primrec.beq.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd) (Primrec.const 0)).to_comp.of_eq fun ⟨a, b⟩ => by
    apply Bool.eq_iff_iff.mpr; simp [Nat.sub_eq_zero_iff_le]

theorem comp_decide_lt : Computable (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
  (comp_decide_le.comp (Computable.pair (Primrec.succ.to_comp.comp Computable.fst) Computable.snd)).of_eq fun ⟨a, b⟩ => by
    simp

theorem comp_decide_eq : Computable (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
  (Primrec.beq.comp Primrec.fst Primrec.snd).to_comp.of_eq fun ⟨a, b⟩ => by
    apply Bool.eq_iff_iff.mpr; simp

/-- Computable check of `Wf S P` using `arL = arList S`. -/
def wfCheck (arL : List ℕ) (P : TPat) : Bool :=
  natAllB (fun q : TPat × ℕ =>
    match q.1.2.1[q.2]? with
    | some (k, args) =>
        decide (k < arL.length) && decide (args.length = arL.getD k 0) &&
        listAllB (fun r : ℕ × ℕ => decide (r.2 < r.1)) (q.1.1 + q.2) args
    | none => true) P P.2.1.length

theorem wfCheck_eq_true (P : TPat) : wfCheck (arList S) P = true ↔ Wf S P := by
  rw [wf_iff_steps]
  unfold wfCheck
  rw [natAllB_eq_true]
  constructor
  · intro h m hm
    have hm' := h m hm
    rw [List.getElem?_eq_getElem hm] at hm'
    simp only [Bool.and_eq_true, decide_eq_true_eq, listAllB_eq_true, arList_length] at hm'
    obtain ⟨⟨hk, hl⟩, hall⟩ := hm'
    refine ⟨hk, ?_, hall⟩
    rwa [arList_getD S hk] at hl
  · intro h m hm
    rw [List.getElem?_eq_getElem hm]
    obtain ⟨hk, hl, hall⟩ := h m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, listAllB_eq_true, arList_length]
    refine ⟨⟨hk, ?_⟩, hall⟩
    rwa [arList_getD S hk]

theorem wfCheck_comp (arL : List ℕ) : Computable (wfCheck arL) := by
  have hgetD : Computable (fun k : ℕ => arL.getD k 0) :=
    ((Primrec.list_getD 0).comp (.const arL) .id).to_comp
  have hall_args : Computable (fun p : ℕ × List ℕ => listAllB (fun r : ℕ × ℕ => decide (r.2 < r.1)) p.1 p.2) :=
    listAllB_comp (comp_decide_lt.comp (Computable.pair Computable.snd Computable.fst))
  have hget : Computable (fun q : TPat × ℕ => q.1.2.1[q.2]?) :=
    Primrec.list_getElem?.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have hsome : Computable₂ (fun (q : TPat × ℕ) (d : ℕ × List ℕ) =>
      decide (d.1 < arL.length) && decide (d.2.length = arL.getD d.1 0) &&
      listAllB (fun r : ℕ × ℕ => decide (r.2 < r.1)) (q.1.1 + q.2) d.2) :=
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (comp_decide_lt.comp (Computable.pair (Computable.fst.comp Computable.snd) (Computable.const arL.length)))
        (comp_decide_eq.comp (Computable.pair
          (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
          (hgetD.comp (Computable.fst.comp Computable.snd)))))
      (hall_args.comp (Computable.pair
        (Primrec.nat_add.to_comp.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst))
        (Computable.snd.comp Computable.snd)))).to₂
  have hstep := Computable.option_casesOn hget (Computable.const true) hsome
  exact ((natAllB_comp hstep).comp
    (Computable.pair Computable.id (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd)))).of_eq fun P => by
      unfold wfCheck
      congr 1; funext q; cases q.1.2.1[q.2]? <;> rfl

theorem evalTPat_strip_facts {I : Type u} [LinearOrder I] (P : TPat) (α : Fin P.1 → I) (u : ℕ) :
    evalTPat S (P.1, P.2.1, []) α u = evalTPat S P α u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rw [evalTPat, evalTPat]
    dsimp only
    by_cases h1 : u < P.1
    · rw [dif_pos h1, dif_pos h1]
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : u - P.1 < P.2.1.length
      · rw [dif_pos h2, dif_pos h2]
        by_cases h3 : (P.2.1[u - P.1]'h2).1 < S.num
        · rw [dif_pos h3, dif_pos h3]
          by_cases h4 : (P.2.1[u - P.1]'h2).2.length = S.ar ⟨(P.2.1[u - P.1]'h2).1, h3⟩
          · rw [dif_pos h4, dif_pos h4]
            by_cases h5 : ∀ l : Fin (S.ar ⟨(P.2.1[u - P.1]'h2).1, h3⟩),
                (P.2.1[u - P.1]'h2).2.get (l.cast h4.symm) < u
            · rw [dif_pos h5, dif_pos h5]; congr 1; funext l; exact ih _ (h5 l)
            · rw [dif_neg h5, dif_neg h5]
          · rw [dif_neg h4, dif_neg h4]
        · rw [dif_neg h3, dif_neg h3]
      · rw [dif_neg h2, dif_neg h2]

/-- Computable decision of a single `FAtom` on `evalTPatFin S P ULift.up` using `cmp`. -/
def atomCheck (arL : List ℕ) (cmp : (TPat × ℕ) × (TPat × ℕ) → Bool) (P : TPat) : FAtom → Bool
  | .lt a b =>
      decide (a < tSize P) && decide (b < tSize P) &&
      cmp ((P, a), (P, b)) && !cmp ((P, b), (P, a))
  | .pt a =>
      decide (a < tSize P) &&
      natAnyB (fun q : (TPat × ℕ) × ℕ => cmp ((q.1.1, q.1.2), (q.1.1, q.2)) && cmp ((q.1.1, q.2), (q.1.1, q.1.2))) (P, a) P.1
  | .gr k args b =>
      decide (k < arL.length) && decide (args.length = arL.getD k 0) && decide (b < tSize P) &&
      listAllB (fun r : ℕ × ℕ => decide (r.2 < r.1)) (tSize P) args &&
      let P' : TPat := (P.1, P.2.1 ++ [(k, args)], [])
      cmp ((P', tSize P), (P', b)) && cmp ((P', b), (P', tSize P))

theorem atomCheck_iff {cmp : (TPat × ℕ) × (TPat × ℕ) → Bool}
    (hcmp : ∀ P Q, Wf S P → Wf S Q → ∀ (i : Fin (tSize P)) (j : Fin (tSize Q)),
      cmp ((P, i.1), (Q, j.1)) = true ↔ evalNat S P i ≤ evalNat S Q j)
    {P : TPat} (hW : Wf S P) (a : FAtom) :
    atomCheck (arList S) cmp P a = true ↔ AtomHolds S (evalTPatFin S P (ULift.up : Fin P.1 → ULift.{u} (Fin P.1))) a := by
  let ι : ULift.{u} (Fin P.1) → ULift.{u} ℕ := fun u => ULift.up u.down.1
  have hι : StrictMono ι := fun x y l => l
  have hnat : kmap hE H hι ∘ evalTPatFin S P ULift.up = evalNat S P :=
    kmap_evalTPatFin S hι hW ULift.up
  have hle_iff : ∀ (i j : Fin (tSize P)),
      evalTPatFin S P ULift.up i ≤ evalTPatFin S P ULift.up j ↔ evalNat S P i ≤ evalNat S P j := fun i j => by
    rw [← (kmap_mono hE H hι).le_iff_le]
    exact iff_of_eq (congrArg₂ (· ≤ ·) (congrFun hnat i) (congrFun hnat j))
  have heq_iff : ∀ (i j : Fin (tSize P)),
      evalTPatFin S P ULift.up i = evalTPatFin S P ULift.up j ↔ evalNat S P i = evalNat S P j := fun i j => by
    rw [le_antisymm_iff, le_antisymm_iff, hle_iff i j, hle_iff j i]
  cases a with
  | lt u v =>
    simp only [atomCheck, AtomHolds, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hu, hv⟩, h1⟩, h2⟩
      refine ⟨hu, hv, lt_of_le_not_ge ((hle_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr ((hcmp P P hW hW ⟨u, hu⟩ ⟨v, hv⟩).mp h1)) ?_⟩
      intro hge
      exact h2 ((hcmp P P hW hW ⟨v, hv⟩ ⟨u, hu⟩).mpr ((hle_iff ⟨v, hv⟩ ⟨u, hu⟩).mp hge))
    · rintro ⟨hu, hv, hlt⟩
      refine ⟨⟨⟨hu, hv⟩, (hcmp P P hW hW ⟨u, hu⟩ ⟨v, hv⟩).mpr ((hle_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hlt.le)⟩, fun h2 => ?_⟩
      exact not_le.mpr hlt ((hle_iff ⟨v, hv⟩ ⟨u, hu⟩).mpr ((hcmp P P hW hW ⟨v, hv⟩ ⟨u, hu⟩).mp h2))
  | pt u =>
    simp only [atomCheck, AtomHolds, Bool.and_eq_true, decide_eq_true_eq, natAnyB_eq_true]
    constructor
    · rintro ⟨hu, j, hj, h1, h2⟩
      have hj' : j < tSize P := by unfold tSize; omega
      have heq : evalNat S P ⟨u, hu⟩ = evalNat S P ⟨j, hj'⟩ :=
        le_antisymm ((hcmp P P hW hW ⟨u, hu⟩ ⟨j, hj'⟩).mp h1) ((hcmp P P hW hW ⟨j, hj'⟩ ⟨u, hu⟩).mp h2)
      refine ⟨hu, ULift.up ⟨j, hj⟩, ((heq_iff ⟨u, hu⟩ ⟨j, hj'⟩).mpr heq).trans ?_⟩
      exact evalTPat_pt S P ULift.up hj
    · rintro ⟨hu, i, hi⟩
      let j := i.down
      have hj' : j.1 < tSize P := by unfold tSize; omega
      have heq : evalTPatFin S P ULift.up ⟨u, hu⟩ = evalTPatFin S P ULift.up ⟨j.1, hj'⟩ :=
        hi.trans (evalTPat_pt S P ULift.up j.2).symm
      have heqn := (heq_iff ⟨u, hu⟩ ⟨j.1, hj'⟩).mp heq
      exact ⟨hu, j.1, j.2, (hcmp P P hW hW ⟨u, hu⟩ ⟨j.1, hj'⟩).mpr heqn.le,
        (hcmp P P hW hW ⟨j.1, hj'⟩ ⟨u, hu⟩).mpr heqn.ge⟩
  | gr k args b =>
    simp only [atomCheck, AtomHolds, Bool.and_eq_true, decide_eq_true_eq, listAllB_eq_true, arList_length]
    constructor
    · rintro ⟨⟨⟨⟨hk, hl⟩, hb⟩, hall⟩, h1, h2⟩
      rw [arList_getD S hk] at hl
      have hargs : ∀ l : Fin (S.ar ⟨k, hk⟩), args.get (l.cast hl.symm) < tSize P :=
        fun l => hall _ (List.get_mem _ (l.cast hl.symm))
      let P' : TPat := (P.1, P.2.1 ++ [(k, args)], [])
      have hW' : Wf S P' := by
        rw [wf_iff_steps]
        intro m hm
        by_cases hmd : m < P.2.1.length
        · have hget : (P.2.1 ++ [(k, args)])[m]'hm = P.2.1[m]'hmd := List.getElem_append_left hmd
          simp only [P', hget]
          exact (wf_iff_steps S P).mp hW m hmd
        · have hm_eq : m = P.2.1.length := by simp [P'] at hm; omega
          subst hm_eq
          have hget : (P.2.1 ++ [(k, args)])[P.2.1.length]'hm = (k, args) := by simp
          simp only [P', hget]
          exact ⟨hk, hl, fun v hv => hall v hv⟩
      have ht1 : tSize P < tSize P' := by simp [tSize, P']
      have ht2 : b < tSize P' := hb.trans ht1
      have heq_nat : evalNat S P' ⟨tSize P, ht1⟩ = evalNat S P' ⟨b, ht2⟩ :=
        le_antisymm ((hcmp P' P' hW' hW' ⟨tSize P, ht1⟩ ⟨b, ht2⟩).mp h1)
          ((hcmp P' P' hW' hW' ⟨b, ht2⟩ ⟨tSize P, ht1⟩).mp h2)
      have hev_strip : ∀ (u : ℕ), u < tSize P →
          evalTPat S P' (fun j => ULift.up j.1) u = evalTPat S P (fun j => ULift.up j.1) u := fun u hu =>
        (evalTPat_append_left S (hW : Wf S (P.1, P.2.1, [])) (extra := [(k, args)]) (fun j => ULift.up j.1) hu).trans
          (evalTPat_strip_facts S P _ u)
      have hm_last : P.2.1.length < P'.2.1.length := by simp [P']
      have hev_last : evalNat S P' ⟨tSize P, ht1⟩ =
          kfun hE H (S.mem ⟨k, hk⟩) (fun l => evalNat S P ⟨args.get (l.cast hl.symm), hargs l⟩) := by
        change evalTPat S P' (fun j => ULift.up j.1) (P.1 + P.2.1.length) = _
        rw [evalTPat_step S hW' _ hm_last]
        have hget : P'.2.1[P.2.1.length]'hm_last = (k, args) := by simp [P']
        have hfin : (⟨(P'.2.1[P.2.1.length]'hm_last).1,
            ((wf_iff_steps S P').mp hW' P.2.1.length hm_last).choose⟩ : Fin S.num) = ⟨k, hk⟩ :=
          Fin.ext (by dsimp only; rw [hget])
        refine kfun_congr S hfin fun l => ?_
        have hgetl : (P'.2.1[P.2.1.length]'hm_last).2.get
            (Fin.cast ((wf_iff_steps S P').mp hW' P.2.1.length hm_last).choose_spec.1.symm l) =
            args.get ((l.cast (by rw [hfin])).cast hl.symm) := by
          simp [List.get_eq_getElem, hget]
        rw [hgetl]
        exact hev_strip _ (hargs _)
      have hev_b : evalNat S P' ⟨b, ht2⟩ = evalNat S P ⟨b, hb⟩ := hev_strip b hb
      rw [hev_last, hev_b] at heq_nat
      refine ⟨hk, hl, hb, hargs, ?_⟩
      apply (kmap_mono hE H hι).injective
      rw [kmap_kfun]
      have hl' : (kmap hE H hι ∘ fun l => evalTPatFin S P ULift.up ⟨args.get (l.cast hl.symm), hargs l⟩) =
          (fun l => evalNat S P ⟨args.get (l.cast hl.symm), hargs l⟩) :=
        funext fun l => congrFun hnat _
      rw [hl', heq_nat]
      exact (congrFun hnat ⟨b, hb⟩).symm
    · rintro ⟨hk, hl, hb, hargs, hgr⟩
      have hall : ∀ v ∈ args, v < tSize P := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have := hargs ⟨i, hl ▸ hi⟩
        simpa [List.get_eq_getElem] using this
      let P' : TPat := (P.1, P.2.1 ++ [(k, args)], [])
      have hW' : Wf S P' := by
        rw [wf_iff_steps]
        intro m hm
        by_cases hmd : m < P.2.1.length
        · have hget : (P.2.1 ++ [(k, args)])[m]'hm = P.2.1[m]'hmd := List.getElem_append_left hmd
          simp only [P', hget]
          exact (wf_iff_steps S P).mp hW m hmd
        · have hm_eq : m = P.2.1.length := by simp [P'] at hm; omega
          subst hm_eq
          have hget : (P.2.1 ++ [(k, args)])[P.2.1.length]'hm = (k, args) := by simp
          simp only [P', hget]
          exact ⟨hk, hl, hall⟩
      have ht1 : tSize P < tSize P' := by simp [tSize, P']
      have ht2 : b < tSize P' := hb.trans ht1
      have hev_strip : ∀ (u : ℕ), u < tSize P →
          evalTPat S P' (fun j => ULift.up j.1) u = evalTPat S P (fun j => ULift.up j.1) u := fun u hu =>
        (evalTPat_append_left S (hW : Wf S (P.1, P.2.1, [])) (extra := [(k, args)]) (fun j => ULift.up j.1) hu).trans
          (evalTPat_strip_facts S P _ u)
      have hm_last : P.2.1.length < P'.2.1.length := by simp [P']
      have hev_last : evalNat S P' ⟨tSize P, ht1⟩ =
          kfun hE H (S.mem ⟨k, hk⟩) (fun l => evalNat S P ⟨args.get (l.cast hl.symm), hargs l⟩) := by
        change evalTPat S P' (fun j => ULift.up j.1) (P.1 + P.2.1.length) = _
        rw [evalTPat_step S hW' _ hm_last]
        have hget : P'.2.1[P.2.1.length]'hm_last = (k, args) := by simp [P']
        have hfin : (⟨(P'.2.1[P.2.1.length]'hm_last).1,
            ((wf_iff_steps S P').mp hW' P.2.1.length hm_last).choose⟩ : Fin S.num) = ⟨k, hk⟩ :=
          Fin.ext (by dsimp only; rw [hget])
        refine kfun_congr S hfin fun l => ?_
        have hgetl : (P'.2.1[P.2.1.length]'hm_last).2.get
            (Fin.cast ((wf_iff_steps S P').mp hW' P.2.1.length hm_last).choose_spec.1.symm l) =
            args.get ((l.cast (by rw [hfin])).cast hl.symm) := by
          simp [List.get_eq_getElem, hget]
        rw [hgetl]
        exact hev_strip _ (hargs _)
      have hev_b : evalNat S P' ⟨b, ht2⟩ = evalNat S P ⟨b, hb⟩ := hev_strip b hb
      have heq_nat : evalNat S P' ⟨tSize P, ht1⟩ = evalNat S P' ⟨b, ht2⟩ := by
        rw [hev_last, hev_b]
        have := congrArg (kmap hE H hι) hgr
        rw [kmap_kfun] at this
        have hl' : (kmap hE H hι ∘ fun l => evalTPatFin S P ULift.up ⟨args.get (l.cast hl.symm), hargs l⟩) =
            (fun l => evalNat S P ⟨args.get (l.cast hl.symm), hargs l⟩) :=
          funext fun l => congrFun hnat _
        rw [hl'] at this
        exact this.trans (congrFun hnat ⟨b, hb⟩)
      refine ⟨⟨⟨⟨hk, by rwa [arList_getD S hk]⟩, hb⟩, hall⟩,
        (hcmp P' P' hW' hW' ⟨tSize P, ht1⟩ ⟨b, ht2⟩).mpr heq_nat.le,
        (hcmp P' P' hW' hW' ⟨b, ht2⟩ ⟨tSize P, ht1⟩).mpr heq_nat.ge⟩

/-- **The uniform computable occurrence decider** for `(termLevel S)` across ALL index orders `I`,
parameterized by `numIx I : Option ℕ` (the finite cardinality of `I`, or `none` if infinite). -/
def occProg (arL : List ℕ) (cmp : (TPat × ℕ) × (TPat × ℕ) → Bool) (p : Option ℕ × TPat) : Bool :=
  wfCheck arL p.2 &&
  (match p.1 with | some n => decide (p.2.1 ≤ n) | none => true) &&
  listAllB (fun q : TPat × (FAtom × Bool) => atomCheck arL cmp q.1 q.2.1 == q.2.2) p.2 p.2.2.2

private theorem atomCheck_lt_comp {cmp : (TPat × ℕ) × (TPat × ℕ) → Bool} (hcmp : Computable cmp) :
    Computable (fun p : TPat × (ℕ × ℕ) =>
      decide (p.2.1 < tSize p.1) && decide (p.2.2 < tSize p.1) &&
      cmp ((p.1, p.2.1), (p.1, p.2.2)) && !cmp ((p.1, p.2.2), (p.1, p.2.1))) :=
  (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (comp_decide_lt.comp (Computable.pair (Computable.fst.comp Computable.snd) (tSize_comp.comp Computable.fst)))
        (comp_decide_lt.comp (Computable.pair (Computable.snd.comp Computable.snd) (tSize_comp.comp Computable.fst))))
      (hcmp.comp (Computable.pair
        (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.pair Computable.fst (Computable.snd.comp Computable.snd)))))
    (Primrec.not.to_comp.comp
      (hcmp.comp (Computable.pair
        (Computable.pair Computable.fst (Computable.snd.comp Computable.snd))
        (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))))).of_eq fun _ => rfl

private theorem atomCheck_pt_comp {cmp : (TPat × ℕ) × (TPat × ℕ) → Bool} (hcmp : Computable cmp) :
    Computable (fun p : TPat × ℕ =>
      decide (p.2 < tSize p.1) &&
      natAnyB (fun q : (TPat × ℕ) × ℕ => cmp ((q.1.1, q.1.2), (q.1.1, q.2)) && cmp ((q.1.1, q.2), (q.1.1, q.1.2))) p p.1.1) := by
  have hcmpeq : Computable (fun q : (TPat × ℕ) × ℕ =>
      cmp ((q.1.1, q.1.2), (q.1.1, q.2)) && cmp ((q.1.1, q.2), (q.1.1, q.1.2))) :=
    (Primrec.and.to_comp.comp
      (hcmp.comp (Computable.pair Computable.fst
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)))
      (hcmp.comp (Computable.pair
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
        Computable.fst))).of_eq fun _ => rfl
  exact (Primrec.and.to_comp.comp
    (comp_decide_lt.comp (Computable.pair Computable.snd (tSize_comp.comp Computable.fst)))
    ((natAnyB_comp hcmpeq).comp (Computable.pair Computable.id (Computable.fst.comp Computable.fst)))).of_eq fun _ => rfl

private theorem atomCheck_gr_comp (arL : List ℕ) {cmp : (TPat × ℕ) × (TPat × ℕ) → Bool} (hcmp : Computable cmp) :
    Computable (fun p : TPat × (ℕ × List ℕ × ℕ) =>
      decide (p.2.1 < arL.length) && decide (p.2.2.1.length = arL.getD p.2.1 0) && decide (p.2.2.2 < tSize p.1) &&
      listAllB (fun r : ℕ × ℕ => decide (r.2 < r.1)) (tSize p.1) p.2.2.1 &&
      let P' : TPat := (p.1.1, p.1.2.1 ++ [(p.2.1, p.2.2.1)], [])
      cmp ((P', tSize p.1), (P', p.2.2.2)) && cmp ((P', p.2.2.2), (P', tSize p.1))) := by
  have hgetD : Computable (fun k : ℕ => arL.getD k 0) :=
    ((Primrec.list_getD 0).comp (.const arL) .id).to_comp
  have hall_args : Computable (fun p : ℕ × List ℕ => listAllB (fun r : ℕ × ℕ => decide (r.2 < r.1)) p.1 p.2) :=
    listAllB_comp (comp_decide_lt.comp (Computable.pair Computable.snd Computable.fst))
  have hP' : Computable (fun p : TPat × (ℕ × List ℕ × ℕ) =>
      ((p.1.1, p.1.2.1 ++ [(p.2.1, p.2.2.1)], ([] : List (FAtom × Bool))) : TPat)) :=
    (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair
        (Primrec.list_append.to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Primrec.list_cons.to_comp.comp
            (Computable.pair (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd)))
            (Computable.const [])))
        (Computable.const []))).of_eq fun _ => rfl
  have hgr_pre :=
    Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp
          (comp_decide_lt.comp (Computable.pair (Computable.fst.comp Computable.snd) (Computable.const arL.length)))
          (comp_decide_eq.comp (Computable.pair
            (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
            (hgetD.comp (Computable.fst.comp Computable.snd)))))
        (comp_decide_lt.comp (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.snd))
          (tSize_comp.comp Computable.fst))))
      (hall_args.comp (Computable.pair (tSize_comp.comp Computable.fst)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))))
  have hgr_cmp :=
    Primrec.and.to_comp.comp
      (hcmp.comp (Computable.pair
        (Computable.pair hP' (tSize_comp.comp Computable.fst))
        (Computable.pair hP' (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
      (hcmp.comp (Computable.pair
        (Computable.pair hP' (Computable.snd.comp (Computable.snd.comp Computable.snd)))
        (Computable.pair hP' (tSize_comp.comp Computable.fst))))
  exact (Primrec.and.to_comp.comp hgr_pre hgr_cmp).of_eq fun _ => rfl

private theorem computable_sum_elim {α β γ σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]
    {s : α → β ⊕ γ} {f : α → β → σ} {g : α → γ → σ}
    (hs : Computable s) (hf : Computable₂ f) (hg : Computable₂ g)
    (d : σ) :
    Computable (fun a => Sum.elim (f a) (g a) (s a)) := by
  have henc : Computable (fun a => Encodable.encode (s a)) :=
    Primrec.encode.to_comp.comp hs
  have hisR : Computable (fun a => decide (Encodable.encode (s a) % 2 = 1)) :=
    comp_decide_eq.comp (Computable.pair
      (Primrec.nat_mod.to_comp.comp henc (Computable.const 2))
      (Computable.const 1))
  have hhalf : Computable (fun a => Encodable.encode (s a) / 2) :=
    Primrec.nat_div.to_comp.comp henc (Computable.const 2)
  have hdecL : Computable (fun a => (Encodable.decode (Encodable.encode (s a) / 2) : Option β)) :=
    Primrec.decode.to_comp.comp hhalf
  have hdecR : Computable (fun a => (Encodable.decode (Encodable.encode (s a) / 2) : Option γ)) :=
    Primrec.decode.to_comp.comp hhalf
  have hL := Computable.option_casesOn hdecL (Computable.const d) hf
  have hR := Computable.option_casesOn hdecR (Computable.const d) hg
  refine (Computable.cond hisR hR hL).of_eq fun a => ?_
  cases h : s a with
  | inl b =>
    have hb : Encodable.encode (Sum.inl b : β ⊕ γ) = 2 * Encodable.encode b := by
      simp [Encodable.encode, Encodable.encodeSum]
    have hmod : Encodable.encode (Sum.inl b : β ⊕ γ) % 2 = 0 := by rw [hb]; omega
    have hdiv : Encodable.encode (Sum.inl b : β ⊕ γ) / 2 = Encodable.encode b := by rw [hb]; omega
    dsimp only
    rw [hmod, hdiv, Encodable.encodek]
    rfl
  | inr c =>
    have hc : Encodable.encode (Sum.inr c : β ⊕ γ) = 2 * Encodable.encode c + 1 := by
      simp [Encodable.encode, Encodable.encodeSum]
    have hmod : Encodable.encode (Sum.inr c : β ⊕ γ) % 2 = 1 := by rw [hc]; omega
    have hdiv : Encodable.encode (Sum.inr c : β ⊕ γ) / 2 = Encodable.encode c := by rw [hc]; omega
    dsimp only
    rw [hmod, hdiv, Encodable.encodek]
    rfl

theorem atomCheck_comp (arL : List ℕ) {cmp : (TPat × ℕ) × (TPat × ℕ) → Bool} (hcmp : Computable cmp) :
    Computable (fun q : TPat × FAtom => atomCheck arL cmp q.1 q.2) := by
  have hlt_case := atomCheck_lt_comp hcmp
  have hpt := atomCheck_pt_comp hcmp
  have hgr_case := atomCheck_gr_comp arL hcmp
  have hsum_inner :=
    computable_sum_elim Computable.snd
      (hpt.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
      (hgr_case.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
      false
  have hsum :=
    computable_sum_elim Computable.snd
      (hlt_case.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
      (hsum_inner.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
      false
  have hfAtom : Computable (fun a : FAtom => fAtomEquiv a) :=
    (Primrec.of_equiv (e := fAtomEquiv)).to_comp
  refine (hsum.comp (Computable.pair Computable.fst (hfAtom.comp Computable.snd))).of_eq fun ⟨P, a⟩ => ?_
  cases a <;> rfl

theorem occProg_comp (arL : List ℕ) {cmp : (TPat × ℕ) × (TPat × ℕ) → Bool} (hcmp : Computable cmp) :
    Computable (occProg arL cmp) := by
  have hhas : Computable (fun p : Option ℕ × TPat => match p.1 with | some n => decide (p.2.1 ≤ n) | none => true) :=
    (Computable.option_casesOn Computable.fst (Computable.const true)
      (comp_decide_le.comp (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)).to₂).of_eq fun ⟨o, P⟩ => by
        cases o <;> rfl
  have hfacts : Computable (fun P : TPat =>
      listAllB (fun q : TPat × (FAtom × Bool) => atomCheck arL cmp q.1 q.2.1 == q.2.2) P P.2.2) :=
    ((listAllB_comp
      (Primrec.beq.to_comp.comp
        ((atomCheck_comp arL hcmp).comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
        (Computable.snd.comp Computable.snd))).comp
      (Computable.pair Computable.id (Computable.snd.comp Computable.snd))).of_eq fun P => rfl
  exact (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp ((wfCheck_comp arL).comp Computable.snd) hhas)
    (hfacts.comp Computable.snd)).of_eq fun ⟨o, P⟩ => rfl

/-- **Part 1b (Uniform computable occurrence under `TermComp S`)**:
one program `occProg (arList S) cmp` decides occurrence for ALL index orders `I` (including
non-`Good` ones), taking only `numIx I` and `P`. -/
theorem term_occ_prog {cmp : (TPat × ℕ) × (TPat × ℕ) → Bool}
    (hcmp : ∀ P Q, Wf S P → Wf S Q → ∀ (i : Fin (tSize P)) (j : Fin (tSize Q)),
      cmp ((P, i.1), (Q, j.1)) = true ↔ evalNat S P i ≤ evalNat S Q j)
    (I : Ix.{u}) (P : TPat) :
    occProg (arList S) cmp (numIx I.I, P) = true ↔ (termLevel S).Occurs P I := by
  rw [term_occ]
  unfold occProg
  simp only [Bool.and_eq_true, listAllB_eq_true, beq_iff_eq, wfCheck_eq_true]
  constructor
  · rintro ⟨⟨hW, hhas⟩, hfacts⟩
    refine ⟨hW, ?_, fun p hp => ?_⟩
    · rw [has_num I.I P.1]
      cases h : numIx I.I with
      | none => trivial
      | some n => simpa [h] using hhas
    · rw [← atomCheck_iff S hcmp hW p.1]
      exact iff_of_eq (congrArg (· = true) (hfacts p hp))
  · rintro ⟨hW, hhas, hfacts⟩
    refine ⟨⟨hW, ?_⟩, fun p hp => ?_⟩
    · rw [has_num I.I P.1] at hhas
      cases h : numIx I.I with
      | none => rfl
      | some n => simpa [h] using hhas
    · have hiff := (atomCheck_iff S hcmp hW p.1).trans (hfacts p hp)
      cases h1 : atomCheck (arList S) cmp P p.1 <;> cases h2 : p.2 <;> simp_all

/-- Under `TermComp S`, `(termLevel S).Occ I` holds for EVERY linear order `I`. -/
theorem term_occ_of_termComp (hT : TermComp S) (I : Ix.{u}) : (termLevel S).Occ I := by
  obtain ⟨cmp, hcomp, hcmp⟩ := hT
  letI : DecidablePred (fun P => (termLevel S).Occurs P I) :=
    fun P => decidable_of_iff (occProg (arList S) cmp (numIx I.I, P) = true) (term_occ_prog S hcmp I P)
  refine ⟨inferInstance, ?_⟩
  exact ((occProg_comp (arList S) hcomp).comp
    (Computable.pair (Computable.const (numIx I.I)) Computable.id)).of_eq fun P => by
      apply Bool.eq_iff_iff.mpr
      simp [term_occ_prog S hcmp I P]

end Unified

/-! ## Part 4: Concrete Instances, Counterexample, and Measure Visibility

We instantiate the unified theorem on:
- **4a (`colSys`)**: `[0, succ, nextLim]` (`coloured-points` / `limLevel`), proving `TermComp`.
- **4b (`sumOmSys`)**: `[0, 1, +, x ↦ x·ω]` (`sums-inside` + right multiplication by `ω`), proving `TermComp`.
- **4c (`badSys`)**: `[0, 1, succ, χ_X]` with a single `L_δ[V]` indicator function, proving `¬ TermComp`
  and `¬ Compare I` for every nonempty `I`, while `Compare PEmpty` holds.
- **4d (Measure visibility)**: exact `V^{(r)}` characterization of term order, measure-blindness of
  `colSys` and `sumOmSys`, and separation of distinct normal measures `V₁ ≠ V₂` by a single indicator.
-/

section Instances
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-! ### 4.0: Bounded-formula lift helpers into `(inM hE H).fn` and `kfun` -/

/-- Lift a bounded-formula specification of a function `κⁿ → κ` (with parameter `X ∈ L_δ[V]`)
into `(inM hE H).fn n`, together with its exact `ZFSet` evaluation. -/
theorem fn_of_bd {n : ℕ} (X : Lev V (typeLT A))
    (G : (Fin n → Iio c) → ZFSet.{u}) (hGkap : ∀ t, G t ∈ (place c).toZFSet)
    {Q : ∀ S : Str.{u+1}, (Fin (n + 3) → S.M) → Prop} (hQ : Bd (n + 3) Q)
    (hspec : ∀ (t : Fin n → Iio c) (y : ZFSet.{u}),
      Q (ZV V) (Fin.snoc (Matrix.vecCons X.1 (Matrix.vecCons (place c).toZFSet
        (fun i => (place (t i).1).toZFSet))) y) ↔ y = G t) :
    ∃ (f : (Fin n → Iio c) → Iio c), f ∈ (inM hE H).fn n ∧
      ∀ t, (place (f t).1).toZFSet = G t := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let F : Fin (n + 2) → (Fin n → Iio c) → ZFSet.{u} :=
    Matrix.vecCons (fun _ => X.1) (Matrix.vecCons (fun _ => (place c).toZFSet)
      (fun i t => (place (t i).1).toZFSet))
  have hF : ∀ i, SFun V (F i) :=
    Fin.cases (sfun_const hV hE m X.2)
      (Fin.cases (sfun_const hV hE m (lev_kap hE))
        (fun i => sfun_coord hV hE m i))
  have hGlev : ∀ t, G t ∈ Lev V (place c) := fun t => by
    obtain ⟨a, ha, e⟩ := Ordinal.mem_toZFSet_iff.mp (hGkap t)
    rw [← e]
    exact (ord_mem (V := V) (place c) a).mpr ha
  have hG_sfun : SFun V G := by
    refine sfun_def (k := n + 1) hE hF (d := c) hGlev hQ fun t y => ?_
    have heq : (Fin.snoc (fun i => F i t) y : Fin (n + 3) → ZFSet.{u}) =
        Fin.snoc (Matrix.vecCons X.1 (Matrix.vecCons (place c).toZFSet
          (fun i => (place (t i).1).toZFSet))) y := by
      funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp
      · simp only [Fin.snoc_castSucc]
        refine Fin.cases rfl (Fin.cases rfl fun _ => rfl) j'
    rw [heq]
    exact hspec t y
  obtain ⟨f, hf, e⟩ := fn_of_sfun hV hE m hG_sfun hGkap
  exact ⟨f, hf, fun t => (e t).symm⟩

/-- Transfer a bounded-formula property of `f ∈ (inM hE H).fn n` on `κ` to `kfun hE H hf` on `KI I`. -/
theorem kfun_of_bd {I : Type u} [LinearOrder I] {n : ℕ}
    {f : (Fin n → Iio c) → Iio c} (hf : f ∈ (inM hE H).fn n)
    (X : Lev V (typeLT A))
    {Q : ∀ S : Str.{u+1}, (Fin (n + 3) → S.M) → Prop} (hQ : Bd (n + 3) Q)
    (h : ∀ t : Fin n → Iio c,
      Q (ZV V) (Fin.snoc (Matrix.vecCons X.1 (Matrix.vecCons (place c).toZFSet
        (fun i => (place (t i).1).toZFSet))) (place (f t).1).toZFSet))
    (x : Fin n → KI hE H I) :
    Q (siterS hE H I) (Fin.snoc (Matrix.vecCons (SIter.cst hE H I X)
      (Matrix.vecCons (SIter.kap hE H I) (fun i => (x i).1))) (kfun hE H hf x).1) := by
  choose g hg eg using fun i => knm_onto hE H (x i)
  have hx : x = fun i => toKI hE H ((inM hE H).el (g i) (hg i)) :=
    funext fun i => by rw [toKI_el, eg i]
  have hkf : kfun hE H hf x = knm hE H ((inM hE H).comp_names hf g hg) := by
    rw [hx, kfun_toKI_el, toKI_el]
  let K (Y : Lev V (typeLT A)) : SName c V I :=
    ⟨fun _ => Y.1, 0, fun _ => Y.1, Fin.elim0, sfun_const₀ hE Y.2, rfl⟩
  let N (i : Fin n) : SName c V I := ⟨_, name_sname hE H (hg i)⟩
  let Nf : SName c V I := ⟨_, name_sname hE H ((inM hE H).comp_names hf g hg)⟩
  let tup : Fin (n + 3) → SName c V I :=
    Fin.snoc (Matrix.vecCons (K X) (Matrix.vecCons (K ⟨_, lev_kap (c := c) hE⟩) N)) Nf
  have hlos := (los_bd hE H hQ (I := I) tup).mpr (ae_of_forall _ fun s => by
    refine (iff_of_eq (congrArg (Q (ZV V)) (funext fun j => ?_))).mp (h (fun i => g i s))
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [tup, Fin.snoc_last]; rfl
    · simp only [tup, Fin.snoc_castSucc]
      refine Fin.cases rfl (Fin.cases rfl fun _ => rfl) j')
  refine (iff_of_eq (congrArg (Q (siterS hE H I)) (funext fun j => ?_))).mp hlos
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [tup, Fin.snoc_last, hkf]; rfl
  · simp only [tup, Fin.snoc_castSucc]
    refine Fin.cases rfl (Fin.cases rfl fun i => ?_) j'
    simp only [Matrix.cons_val_succ, N, ← eg i]; rfl

/-- Constant function `0 : Fin 0 → Iio c → Iio c` in `(inM hE H).fn 0`. -/
noncomputable def iioZero : Iio c :=
  (mem_kap.mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_pos hE H))).choose

theorem place_iioZero : place (iioZero hE H).1 = 0 := by
  have h := (mem_kap.mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_pos hE H))).choose_spec
  exact Ordinal.toZFSet_injective h.symm

theorem iioZero_const_mem : (fun _ : Fin 0 → Iio c => iioZero hE H) ∈ (inM hE H).fn 0 :=
  inner_const ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 (iioZero hE H)

theorem kfun_iioZero {I : Type u} [LinearOrder I] (x : Fin 0 → KI hE H I) :
    kfun hE H (iioZero_const_mem hE H) x = kz hE H I := by
  let e0 : Fin 0 → Iio c := Fin.elim0
  have h2 := kfun_jk hE H (I := I) (iioZero_const_mem hE H) e0
  have h1 : x = (fun l : Fin 0 => jk hE H I ⟨place (e0 l).1, place_lt.mpr (e0 l).2⟩) :=
    funext fun i => i.elim0
  rw [h1, h2]
  apply Subtype.ext
  change SIter.cst hE H I ⟨(place (iioZero hE H).1).toZFSet, _⟩ =
    SIter.cst hE H I ⟨(0 : Ordinal.{u}).toZFSet, _⟩
  congr 1; apply Subtype.ext; exact congrArg Ordinal.toZFSet (place_iioZero hE H)

include hE H in
/-- `1 < κ`. -/
theorem one_lt_kap : (1 : Ordinal.{u}) < place c := by
  have := kap_nomax hE H (kap_pos hE H)
  rwa [Order.succ_eq_add_one, zero_add] at this

noncomputable def iioOne : Iio c :=
  (mem_kap.mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr (one_lt_kap hE H))).choose

theorem place_iioOne : place (iioOne hE H).1 = 1 := by
  have h := (mem_kap.mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr (one_lt_kap hE H))).choose_spec
  exact Ordinal.toZFSet_injective h.symm

theorem iioOne_const_mem : (fun _ : Fin 0 → Iio c => iioOne hE H) ∈ (inM hE H).fn 0 :=
  inner_const ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 (iioOne hE H)

noncomputable def kone (I : Type u) [LinearOrder I] : KI hE H I :=
  jk hE H I ⟨1, one_lt_kap hE H⟩

theorem kfun_iioOne {I : Type u} [LinearOrder I] (x : Fin 0 → KI hE H I) :
    kfun hE H (iioOne_const_mem hE H) x = kone hE H I := by
  let e0 : Fin 0 → Iio c := Fin.elim0
  have h2 := kfun_jk hE H (I := I) (iioOne_const_mem hE H) e0
  have h1 : x = (fun l : Fin 0 => jk hE H I ⟨place (e0 l).1, place_lt.mpr (e0 l).2⟩) :=
    funext fun i => i.elim0
  rw [h1, h2]
  apply Subtype.ext
  change SIter.cst hE H I ⟨(place (iioOne hE H).1).toZFSet, _⟩ =
    SIter.cst hE H I ⟨(1 : Ordinal.{u}).toZFSet, _⟩
  congr 1; apply Subtype.ext; exact congrArg Ordinal.toZFSet (place_iioOne hE H)

theorem kone_eq_ksc_kz {I : Type u} [LinearOrder I] :
    kone hE H I = ksc hE H (kz hE H I) := by
  have hlt : kz hE H I < kone hE H I :=
    (cst_mem hE H _ _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one)
  have hle := (ex_sc hE H (kz hE H I)).choose_spec.2 (kone hE H I) (WithBot.coe_lt_coe.mpr hlt)
  refine le_antisymm ?_ hle
  have h01 : (siterS hE H I).Suc (kz hE H I).1 (kone hE H I).1 := by
    have hZ : (ZV V).Suc (0 : Ordinal.{u}).toZFSet (1 : Ordinal.{u}).toZFSet :=
      sucZ.mpr (by rw [← zero_add (1 : Ordinal.{u}), Ordinal.toZFSet_add_one])
    exact (cst_bd hE H (I := I) (bd_suc (vr 0) (vr 1))
      ![⟨(0 : Ordinal.{u}).toZFSet, below_lev (kap_pos hE H)⟩,
        ⟨(1 : Ordinal.{u}).toZFSet, below_lev (one_lt_kap hE H)⟩]).mpr hZ
  have hsc_lt : kz hE H I < ksc hE H (kz hE H I) :=
    WithBot.coe_lt_coe.mp (ex_sc hE H (↑(kz hE H I) : WithBot (KI hE H I))).choose_spec.1
  exact not_lt.mp fun hlt2 => by
    rcases (h01.2.2 _ hlt2) with h | h
    · exact lt_asymm hsc_lt h
    · exact hsc_lt.ne' (Subtype.ext h)

/-! ### 4.0b: Generic normal-form evaluator for `TermComp` -/

/-- Build the table of normal forms for a `TPat` by iterating `0 .. P.2.1.length - 1`. -/
def evalNFTable {NF : Type} (ptNF : ℕ → NF) (stepNF : ℕ × List NF → NF) (d : NF) (P : TPat) :
    ℕ → List NF
  | 0 => (List.range P.1).map ptNF
  | m + 1 =>
    let vals := evalNFTable ptNF stepNF d P m
    match P.2.1[m]? with
    | some (k, args) => vals ++ [stepNF (k, args.map (fun u => vals.getD u d))]
    | none => vals

def evalNF {NF : Type} (ptNF : ℕ → NF) (stepNF : ℕ × List NF → NF) (d : NF) (P : TPat) (i : ℕ) : NF :=
  (evalNFTable ptNF stepNF d P P.2.1.length).getD i d

theorem evalNFTable_length {NF : Type} (ptNF : ℕ → NF) (stepNF : ℕ × List NF → NF) (d : NF)
    (P : TPat) : ∀ m ≤ P.2.1.length, (evalNFTable ptNF stepNF d P m).length = P.1 + m
  | 0, _ => by simp [evalNFTable]
  | m + 1, hm => by
    have hlt : m < P.2.1.length := by omega
    simp only [evalNFTable, List.getElem?_eq_getElem hlt, List.length_append, List.length_singleton]
    rw [evalNFTable_length ptNF stepNF d P m (by omega)]; omega

theorem evalNFTable_getElem_of_le {NF : Type} (ptNF : ℕ → NF) (stepNF : ℕ × List NF → NF) (d : NF)
    (P : TPat) : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → m₂ ≤ P.2.1.length →
    ∀ {i : ℕ} (hi₁ : i < (evalNFTable ptNF stepNF d P m₁).length)
      (hi₂ : i < (evalNFTable ptNF stepNF d P m₂).length),
    (evalNFTable ptNF stepNF d P m₂)[i]'hi₂ = (evalNFTable ptNF stepNF d P m₁)[i]'hi₁
  | m₁, 0, hle, _, i, hi₁, hi₂ => by
    obtain rfl : m₁ = 0 := by omega
    rfl
  | m₁, m₂ + 1, hle, hm₂, i, hi₁, hi₂ => by
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hm₂' : m₂ < P.2.1.length := by omega
      have hi' : i < (evalNFTable ptNF stepNF d P m₂).length := by
        rw [evalNFTable_length ptNF stepNF d P m₂ (by omega)]
        rw [evalNFTable_length ptNF stepNF d P m₁ (by omega)] at hi₁; omega
      have hstep : (evalNFTable ptNF stepNF d P (m₂ + 1))[i]'hi₂ =
          (evalNFTable ptNF stepNF d P m₂)[i]'hi' := by
        simp only [evalNFTable, List.getElem?_eq_getElem hm₂']
        exact List.getElem_append_left hi'
      exact hstep.trans (evalNFTable_getElem_of_le ptNF stepNF d P (by omega) (by omega) hi₁ hi')

theorem evalNF_comp {NF : Type} [Primcodable NF]
    {ptNF : ℕ → NF} {stepNF : ℕ × List NF → NF} (d : NF)
    (hpt : Computable ptNF) (hstep : Computable stepNF) :
    Computable (fun p : TPat × ℕ => evalNF ptNF stepNF d p.1 p.2) := by
  have hrange : Computable (fun r : ℕ => (List.range r).map ptNF) := by
    have hrec := Computable.nat_rec Computable.id (Computable.const ([] : List NF))
      (Primrec.list_append.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp
          (hpt.comp (Computable.fst.comp Computable.snd))
          (Computable.const []))).to₂
    refine hrec.of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [id_eq] at ih
      change (Nat.rec ([] : List NF) (fun y IH => IH ++ [ptNF y]) n) ++ [ptNF n] =
        (List.range (n + 1)).map ptNF
      rw [ih, List.range_succ, List.map_append, List.map_singleton]
  have hmapGet : Computable (fun p : List NF × List ℕ => p.2.map (fun u => p.1.getD u d)) := by
    have hgetD : Computable₂ (fun (vals : List NF) (u : ℕ) => vals.getD u d) :=
      ((Primrec.list_getD d).comp .fst .snd).to_comp.to₂
    have hrec := Computable.nat_rec
      (Primrec.list_length.to_comp.comp Computable.snd)
      (Computable.const ([] : List NF))
      (Computable.option_casesOn
        (Primrec.list_getElem?.to_comp.comp
          (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
        (Primrec.list_append.to_comp.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst))
          (Primrec.list_cons.to_comp.comp
            (hgetD.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)
            (Computable.const []))).to₂).to₂
    refine hrec.of_eq fun ⟨vals, args⟩ => ?_
    have haux : ∀ k ≤ args.length,
        Nat.rec ([] : List NF) (fun m acc =>
          Option.casesOn (motive := fun _ => List NF) args[m]? acc fun u => acc ++ [vals.getD u d]) k =
          (args.take k).map (fun u => vals.getD u d) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < args.length := by omega
        have hstep : Nat.rec ([] : List NF) (fun m acc =>
            Option.casesOn (motive := fun _ => List NF) args[m]? acc fun u => acc ++ [vals.getD u d]) (k + 1) =
            Option.casesOn (motive := fun _ => List NF) args[k]?
              (Nat.rec ([] : List NF) (fun m acc =>
                Option.casesOn (motive := fun _ => List NF) args[m]? acc fun u => acc ++ [vals.getD u d]) k)
              (fun u => (Nat.rec ([] : List NF) (fun m acc =>
                Option.casesOn (motive := fun _ => List NF) args[m]? acc fun u => acc ++ [vals.getD u d]) k) ++
                [vals.getD u d]) := rfl
        rw [hstep, List.getElem?_eq_getElem hk', ih (by omega), List.take_succ_eq_append_getElem hk',
          List.map_append, List.map_singleton]
    have := haux args.length le_rfl
    simpa [List.take_length] using this
  have htable : Computable (fun p : TPat × ℕ => evalNFTable ptNF stepNF d p.1 p.2) := by
    have hget : Computable (fun q : (TPat × ℕ) × (ℕ × List NF) => q.1.1.2.1[q.2.1]?) :=
      Primrec.list_getElem?.to_comp.comp
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.fst.comp Computable.snd)
    have hsome : Computable₂ (fun (q : (TPat × ℕ) × (ℕ × List NF)) (def_ : ℕ × List ℕ) =>
        q.2.2 ++ [stepNF (def_.1, def_.2.map (fun u => q.2.2.getD u d))]) :=
      (Primrec.list_append.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Primrec.list_cons.to_comp.comp
          (hstep.comp (Computable.pair
            (Computable.fst.comp Computable.snd)
            (hmapGet.comp (Computable.pair
              (Computable.snd.comp (Computable.snd.comp Computable.fst))
              (Computable.snd.comp Computable.snd)))))
          (Computable.const []))).to₂
    have hrec := Computable.nat_rec Computable.snd
      (hrange.comp (Computable.fst.comp Computable.fst))
      (Computable.option_casesOn hget (Computable.snd.comp Computable.snd) hsome).to₂
    refine hrec.of_eq fun ⟨P, m⟩ => ?_
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [evalNFTable]
      rw [ih]
      cases P.2.1[m]? <;> rfl
  exact (((Primrec.list_getD d).to_comp).comp
    (htable.comp (Computable.pair Computable.fst
      (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))))
    Computable.snd).of_eq fun ⟨P, i⟩ => rfl

/-- Generic `TermComp` constructor from a computable normal form `(NF, ptNF, stepNF, leNF, valNF)`. -/
theorem termComp_of_nf {S : FunSys hE H} {NF : Type} [Primcodable NF]
    (ptNF : ℕ → NF) (stepNF : ℕ × List NF → NF) (leNF : NF × NF → Bool) (d : NF)
    (valNF : NF → KI hE H (ULift.{u} ℕ))
    (hpt_comp : Computable ptNF) (hstep_comp : Computable stepNF) (hle_comp : Computable leNF)
    (hval_pt : ∀ j : ℕ, valNF (ptNF j) = kpt hE H (ULift.up j))
    (hval_step : ∀ (k : Fin S.num) (args : List NF) (hl : args.length = S.ar k),
      valNF (stepNF (k.1, args)) = kfun hE H (S.mem k) (fun l => valNF (args.get (l.cast hl.symm))))
    (hval_le : ∀ a b : NF, leNF (a, b) = true ↔ valNF a ≤ valNF b) :
    TermComp S := by
  have hev : ∀ P : TPat, Wf S P → ∀ (i : Fin (tSize P)),
      valNF (evalNF ptNF stepNF d P i.1) = evalNat S P i := by
    intro P hW i
    suffices h : ∀ u : ℕ, (hu : u < tSize P) →
        valNF (evalNF ptNF stepNF d P u) = evalTPat S P (fun k : Fin P.1 => ULift.up k.1) u from h i.1 i.2
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu
      have hlen : (evalNFTable ptNF stepNF d P P.2.1.length).length = tSize P :=
        evalNFTable_length ptNF stepNF d P P.2.1.length le_rfl
      have hui : u < (evalNFTable ptNF stepNF d P P.2.1.length).length := hlen.symm ▸ hu
      unfold evalNF
      rw [List.getD_eq_getElem _ _ hui]
      by_cases h1 : u < P.1
      · have h0 : u < (evalNFTable ptNF stepNF d P 0).length := by simp [evalNFTable, h1]
        rw [evalNFTable_getElem_of_le ptNF stepNF d P (Nat.zero_le _) le_rfl h0 hui]
        simp only [evalNFTable, List.getElem_map, List.getElem_range]
        rw [hval_pt u, evalTPat_pt S P (fun k : Fin P.1 => ULift.up k.1) h1]
      · have hm : u - P.1 < P.2.1.length := by unfold tSize at hu; omega
        have hm1 : u - P.1 + 1 ≤ P.2.1.length := by omega
        have hlen_m : (evalNFTable ptNF stepNF d P (u - P.1)).length = u := by
          rw [evalNFTable_length ptNF stepNF d P (u - P.1) (by omega)]; omega
        have hlen_m1 : (evalNFTable ptNF stepNF d P (u - P.1 + 1)).length = u + 1 := by
          rw [evalNFTable_length ptNF stepNF d P (u - P.1 + 1) hm1]; omega
        have hu1 : u < (evalNFTable ptNF stepNF d P (u - P.1 + 1)).length := by omega
        rw [evalNFTable_getElem_of_le ptNF stepNF d P hm1 le_rfl hu1 hui]
        have hget_last : (evalNFTable ptNF stepNF d P (u - P.1 + 1))[u]'hu1 =
            stepNF ((P.2.1[u - P.1]'hm).1,
              (P.2.1[u - P.1]'hm).2.map (fun v => (evalNFTable ptNF stepNF d P (u - P.1)).getD v d)) := by
          simp only [evalNFTable, List.getElem?_eq_getElem hm]
          rw [List.getElem_append_right (by omega)]
          simp [hlen_m]
        rw [hget_last]
        obtain ⟨hk, hl, hall⟩ := (wf_iff_steps S P).mp hW (u - P.1) hm
        have hl' : ((P.2.1[u - P.1]'hm).2.map (fun v =>
            (evalNFTable ptNF stepNF d P (u - P.1)).getD v d)).length = S.ar ⟨(P.2.1[u - P.1]'hm).1, hk⟩ := by
          rw [List.length_map]; exact hl
        rw [hval_step ⟨(P.2.1[u - P.1]'hm).1, hk⟩ _ hl']
        have eu : u = P.1 + (u - P.1) := by omega
        conv_rhs => rw [eu]
        rw [evalTPat_step S hW (fun k : Fin P.1 => ULift.up k.1) hm]
        refine kfun_congr S rfl fun l => ?_
        have hv_mem : (P.2.1[u - P.1]'hm).2.get (l.cast hl.symm) ∈ (P.2.1[u - P.1]'hm).2 :=
          List.get_mem _ _
        have hv_lt : (P.2.1[u - P.1]'hm).2.get (l.cast hl.symm) < u := by
          have := hall _ hv_mem; omega
        have hv_len : (P.2.1[u - P.1]'hm).2.get (l.cast hl.symm) <
            (evalNFTable ptNF stepNF d P (u - P.1)).length := by omega
        have hv_len_all : (P.2.1[u - P.1]'hm).2.get (l.cast hl.symm) <
            (evalNFTable ptNF stepNF d P P.2.1.length).length := by omega
        have hget_arg : ((P.2.1[u - P.1]'hm).2.map (fun v =>
            (evalNFTable ptNF stepNF d P (u - P.1)).getD v d)).get (l.cast hl'.symm) =
            evalNF ptNF stepNF d P ((P.2.1[u - P.1]'hm).2.get (l.cast hl.symm)) := by
          simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
          have hv1 : (P.2.1[u - P.1]'hm).2[l.1]'(by omega) < (evalNFTable ptNF stepNF d P (u - P.1)).length := by
            simpa [List.get_eq_getElem] using hv_len
          have hv2 : (P.2.1[u - P.1]'hm).2[l.1]'(by omega) < (evalNFTable ptNF stepNF d P P.2.1.length).length := by
            simpa [List.get_eq_getElem] using hv_len_all
          rw [List.getD_eq_getElem _ _ hv1]
          unfold evalNF
          rw [List.getD_eq_getElem _ _ hv2]
          exact (evalNFTable_getElem_of_le ptNF stepNF d P (by omega) le_rfl hv1 hv2).symm
        rw [hget_arg]
        exact ih _ hv_lt (hv_lt.trans hu)
  refine ⟨fun q => leNF (evalNF ptNF stepNF d q.1.1 q.1.2, evalNF ptNF stepNF d q.2.1 q.2.2),
    hle_comp.comp (Computable.pair
      ((evalNF_comp d hpt_comp hstep_comp).comp Computable.fst)
      ((evalNF_comp d hpt_comp hstep_comp).comp Computable.snd)),
    fun P Q hWP hWQ i j => ?_⟩
  rw [hval_le, hev P hWP i, hev Q hWQ j]

/-! ### 4a: Concrete Case 1 — `colSys` (`[0, succ, nextLim]`, `coloured-points`) -/

/-- `x ↦ x + 1` on `κ` in `L_δ[V]`. -/
theorem ex_succFn : ∃ f : (Fin 1 → Iio c) → Iio c, f ∈ (inM hE H).fn 1 ∧
    ∀ t, (place (f t).1).toZFSet = (place (t 0).1 + 1).toZFSet := by
  refine fn_of_bd hE H ⟨(0 : Ordinal.{u}).toZFSet, below_lev (kap_pos hE H)⟩
    (fun t => (place (t 0).1 + 1).toZFSet)
    (fun t => Ordinal.toZFSet_mem_toZFSet_iff.mpr (by
      have := kap_nomax hE H (place_lt.mpr (t 0).2)
      rwa [Order.succ_eq_add_one] at this))
    (Q := fun S x => S.Suc (x 2) (x 3)) (bd_suc (vr 2) (vr 3)) fun t y => ?_
  change (ZV V).Suc (place (t 0).1).toZFSet y ↔ y = (place (t 0).1 + 1).toZFSet
  rw [sucZ, Ordinal.toZFSet_add_one]

noncomputable def succFn : (Fin 1 → Iio c) → Iio c := (ex_succFn hE H).choose
theorem succFn_mem : succFn hE H ∈ (inM hE H).fn 1 := (ex_succFn hE H).choose_spec.1
theorem succFn_spec (t : Fin 1 → Iio c) :
    (place (succFn hE H t).1).toZFSet = (place (t 0).1 + 1).toZFSet :=
  (ex_succFn hE H).choose_spec.2 t

theorem kfun_succFn {I : Type u} [LinearOrder I] (x : Fin 1 → KI hE H I) :
    kfun hE H (succFn_mem hE H) x = ksc hE H (x 0) := by
  have hsuc : (siterS hE H I).Suc (x 0).1 (kfun hE H (succFn_mem hE H) x).1 :=
    kfun_of_bd hE H (succFn_mem hE H) ⟨(0 : Ordinal.{u}).toZFSet, below_lev (kap_pos hE H)⟩
      (Q := fun S p => S.Suc (p 2) (p 3)) (bd_suc (vr 2) (vr 3))
      (fun t => by
        change (ZV V).Suc (place (t 0).1).toZFSet (place (succFn hE H t).1).toZFSet
        rw [succFn_spec, sucZ, Ordinal.toZFSet_add_one]) x
  have hlt : x 0 < kfun hE H (succFn_mem hE H) x := hsuc.1
  have hle := (ex_sc hE H (↑(x 0) : WithBot (KI hE H I))).choose_spec.2 _ (WithBot.coe_lt_coe.mpr hlt)
  have hsc_lt : x 0 < ksc hE H (x 0) :=
    WithBot.coe_lt_coe.mp (ex_sc hE H (↑(x 0) : WithBot (KI hE H I))).choose_spec.1
  refine le_antisymm (not_lt.mp fun hlt2 => ?_) hle
  rcases hsuc.2.2 _ hlt2 with h | h
  · exact lt_asymm hsc_lt h
  · exact hsc_lt.ne' (Subtype.ext h)

/-- `x ↦ least limit > x` on `κ` in `L_δ[V]`. -/
theorem ex_nextLimFn : ∃ f : (Fin 1 → Iio c) → Iio c, f ∈ (inM hE H).fn 1 ∧
    ∀ t, place (t 0).1 < place (f t).1 ∧ Der 1 (place (f t).1) ∧
      ∀ b < place (f t).1, place (t 0).1 < b → ¬ Der 1 b := by
  let G : (Fin 1 → Iio c) → ZFSet.{u} := fun t =>
    (sInf {b : Ordinal.{u} | place (t 0).1 < b ∧ Der 1 b}).toZFSet
  have hT (t : Fin 1 → Iio c) : ({b : Ordinal.{u} | place (t 0).1 < b ∧ Der 1 b}).Nonempty := by
    obtain ⟨b, -, hlt, hd⟩ := der_unb hE H 1 (place (t 0).1) (place_lt.mpr (t 0).2)
    exact ⟨b, hlt, hd⟩
  have hGkap (t : Fin 1 → Iio c) : G t ∈ (place c).toZFSet := by
    obtain ⟨b, hb, hlt, hd⟩ := der_unb hE H 1 (place (t 0).1) (place_lt.mpr (t 0).2)
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
      ((csInf_le' (show b ∈ {b : Ordinal.{u} | place (t 0).1 < b ∧ Der 1 b} from ⟨hlt, hd⟩)).trans_lt hb)
  have hQ : Bd.{u+1} 4 fun S p =>
      S.E (p 3) (p 1) ∧ (((S.E (p 2) (p 3) ∧ S.Dr 1 (p 3)) ∧
        ∀ z, S.E z (p 3) → S.E (p 2) z → ¬ S.Dr 1 z)) :=
    (Bd.mem (vr 3) (vr 1)).and (((Bd.mem (vr 2) (vr 3)).and (bd_dr 1 (vr 3))).and
      (Bd.all (Q := fun S p z => S.E (p 2) z → ¬ S.Dr 1 z) (vr 3)
        ((Bd.mem (vr 2) (vr 4)).imp (bd_dr 1 (vr 4)).not)))
  obtain ⟨f, hf, ef⟩ := fn_of_bd hE H ⟨(0 : Ordinal.{u}).toZFSet, below_lev (kap_pos hE H)⟩
    G hGkap hQ fun t y => by
      change y ∈ (place c).toZFSet ∧ (((place (t 0).1).toZFSet ∈ y ∧ (ZV V).Dr 1 y) ∧
        (∀ z ∈ y, (place (t 0).1).toZFSet ∈ z → ¬ (ZV V).Dr 1 z)) ↔ y = G t
      constructor
      · rintro ⟨hyk, ⟨hlt, hd⟩, hmin⟩
        obtain ⟨a, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyk
        have ha_mem : a ∈ {b : Ordinal.{u} | place (t 0).1 < b ∧ Der 1 b} :=
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp hlt, (drZ 1 a).mp hd⟩
        have hle : sInf {b : Ordinal.{u} | place (t 0).1 < b ∧ Der 1 b} ≤ a := csInf_le' ha_mem
        have hge : a ≤ sInf {b : Ordinal.{u} | place (t 0).1 < b ∧ Der 1 b} := by
          by_contra hlt2
          have hm := csInf_mem (hT t)
          exact hmin _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (not_le.mp hlt2))
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hm.1) ((drZ 1 _).mpr hm.2)
        exact congrArg Ordinal.toZFSet (le_antisymm hge hle)
      · rintro rfl
        have hm := csInf_mem (hT t)
        refine ⟨hGkap t, ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hm.1, (drZ 1 _).mpr hm.2⟩, fun z hz hlt hd => ?_⟩
        obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        exact notMem_of_lt_csInf' hb ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp hlt, (drZ 1 b).mp hd⟩
  refine ⟨f, hf, fun t => ?_⟩
  have heq : place (f t).1 = sInf {b : Ordinal.{u} | place (t 0).1 < b ∧ Der 1 b} :=
    Ordinal.toZFSet_injective (ef t)
  rw [heq]
  have hm := csInf_mem (hT t)
  exact ⟨hm.1, hm.2, fun b hb hlt hd => notMem_of_lt_csInf' hb ⟨hlt, hd⟩⟩

noncomputable def nextLimFn : (Fin 1 → Iio c) → Iio c := (ex_nextLimFn hE H).choose
theorem nextLimFn_mem : nextLimFn hE H ∈ (inM hE H).fn 1 := (ex_nextLimFn hE H).choose_spec.1
theorem nextLimFn_spec (t : Fin 1 → Iio c) :
    place (t 0).1 < place (nextLimFn hE H t).1 ∧ Der 1 (place (nextLimFn hE H t).1) ∧
      ∀ b < place (nextLimFn hE H t).1, place (t 0).1 < b → ¬ Der 1 b :=
  (ex_nextLimFn hE H).choose_spec.2 t

theorem kfun_nextLimFn {I : Type u} [LinearOrder I] (x : Fin 1 → KI hE H I) :
    kfun hE H (nextLimFn_mem hE H) x = knl hE H (x 0) := by
  have hQ : Bd.{u+1} 4 fun S p =>
      ((S.E (p 2) (p 3) ∧ S.Dr 1 (p 3)) ∧ ∀ z, S.E z (p 3) → S.E (p 2) z → ¬ S.Dr 1 z) :=
    ((Bd.mem (vr 2) (vr 3)).and (bd_dr 1 (vr 3))).and
      (Bd.all (Q := fun S p z => S.E (p 2) z → ¬ S.Dr 1 z) (vr 3)
        ((Bd.mem (vr 2) (vr 4)).imp (bd_dr 1 (vr 4)).not))
  have hres := kfun_of_bd hE H (nextLimFn_mem hE H)
    ⟨(0 : Ordinal.{u}).toZFSet, below_lev (kap_pos hE H)⟩ hQ
    (fun t => by
      obtain ⟨hlt, hd, hmin⟩ := nextLimFn_spec hE H t
      refine ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt, (drZ 1 _).mpr hd⟩, fun z hz hlt2 hd2 => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact hmin b hb (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt2) ((drZ 1 b).mp hd2)) x
  obtain ⟨⟨hlt, hd⟩, hmin⟩ := hres
  have hd_ki : Der 1 (kfun hE H (nextLimFn_mem hE H) x) := (dr_ki hE H 1 _).mp hd
  have hnl := (ex_nl hE H (↑(x 0) : WithBot (KI hE H I))).choose_spec
  have hle : knl hE H (x 0) ≤ kfun hE H (nextLimFn_mem hE H) x :=
    hnl.2.2 _ (WithBot.coe_lt_coe.mpr hlt) hd_ki
  refine le_antisymm (not_lt.mp fun hlt2 => ?_) hle
  exact hmin _ hlt2 (WithBot.coe_lt_coe.mp hnl.1) ((dr_ki hE H 1 _).mpr hnl.2.1)

/-- **Concrete Case 1 (`coloured-points`)**: `F = [const 0, succ, nextLim]` in `L_δ[V]`. -/
noncomputable def colSys : FunSys hE H where
  num := 3
  ar := ![0, 1, 1]
  fn := fun k => match k with
    | ⟨0, _⟩ => fun _ => iioZero hE H
    | ⟨1, _⟩ => succFn hE H
    | ⟨2, _⟩ => nextLimFn hE H
  mem := fun k => match k with
    | ⟨0, _⟩ => iioZero_const_mem hE H
    | ⟨1, _⟩ => succFn_mem hE H
    | ⟨2, _⟩ => nextLimFn_mem hE H

/-- Normal forms `(base, a, b)` for `colSys`: `base = 0` is above `0`, `base = j + 1` is above `κ_j`. -/
abbrev ColNF := ℕ × ℕ × ℕ

def colPt (j : ℕ) : ColNF := (j + 1, 0, 0)

def colStep : ℕ × List ColNF → ColNF
  | (0, _) => (0, 0, 0)
  | (1, (base, a, b) :: _) => (base, a, b + 1)
  | (2, (base, a, _) :: _) => (base, a + 1, 0)
  | _ => (0, 0, 0)

def colLe (p : ColNF × ColNF) : Bool :=
  decide (p.1.1 < p.2.1) ||
  (decide (p.1.1 = p.2.1) &&
    (decide (p.1.2.1 < p.2.2.1) ||
      (decide (p.1.2.1 = p.2.2.1) && decide (p.1.2.2 ≤ p.2.2.2))))

theorem colPt_comp : Computable colPt :=
  Computable.pair (Primrec.succ.to_comp) (Computable.const (0, 0))

theorem colStep_comp : Computable colStep := by
  have hhead : Computable (fun p : ℕ × List ColNF => p.2.getD 0 (0, 0, 0)) :=
    ((Primrec.list_getD ((0, 0, 0) : ColNF)).comp .snd (.const 0)).to_comp
  have h1 : Computable (fun p : ℕ × List ColNF =>
      let q := p.2.getD 0 (0, 0, 0); (q.1, q.2.1, q.2.2 + 1)) :=
    Computable.pair (Computable.fst.comp hhead)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp hhead))
        (Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.snd.comp hhead))))
  have h2 : Computable (fun p : ℕ × List ColNF =>
      let q := p.2.getD 0 (0, 0, 0); (q.1, q.2.1 + 1, 0)) :=
    Computable.pair (Computable.fst.comp hhead)
      (Computable.pair (Primrec.succ.to_comp.comp (Computable.fst.comp (Computable.snd.comp hhead)))
        (Computable.const 0))
  have hc1 : Computable (fun p : ℕ × List ColNF => decide (p.1 = 1) && decide (0 < p.2.length)) :=
    Primrec.and.to_comp.comp
      (comp_decide_eq.comp (Computable.pair Computable.fst (Computable.const 1)))
      (comp_decide_lt.comp (Computable.pair (Computable.const 0) (Primrec.list_length.to_comp.comp Computable.snd)))
  have hc2 : Computable (fun p : ℕ × List ColNF => decide (p.1 = 2) && decide (0 < p.2.length)) :=
    Primrec.and.to_comp.comp
      (comp_decide_eq.comp (Computable.pair Computable.fst (Computable.const 2)))
      (comp_decide_lt.comp (Computable.pair (Computable.const 0) (Primrec.list_length.to_comp.comp Computable.snd)))
  refine (Computable.cond hc1 h1 (Computable.cond hc2 h2 (Computable.const (0, 0, 0)))).of_eq fun ⟨k, l⟩ => ?_
  match k, l with
  | 0, _ => rfl
  | 1, [] => rfl
  | 1, (b, a, n) :: _ => rfl
  | 2, [] => rfl
  | 2, (b, a, n) :: _ => rfl
  | k + 3, _ => simp [colStep]

theorem colLe_comp : Computable colLe := by
  have h1 : Computable (fun p : ColNF × ColNF => decide (p.1.1 < p.2.1)) :=
    (comp_decide_lt.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
  have h1e : Computable (fun p : ColNF × ColNF => decide (p.1.1 = p.2.1)) :=
    (comp_decide_eq.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
  have h2 : Computable (fun p : ColNF × ColNF => decide (p.1.2.1 < p.2.2.1)) :=
    (comp_decide_lt.comp (Computable.pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))).of_eq fun _ => rfl
  have h2e : Computable (fun p : ColNF × ColNF => decide (p.1.2.1 = p.2.2.1)) :=
    (comp_decide_eq.comp (Computable.pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))).of_eq fun _ => rfl
  have h3 : Computable (fun p : ColNF × ColNF => decide (p.1.2.2 ≤ p.2.2.2)) :=
    (comp_decide_le.comp (Computable.pair
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))).of_eq fun _ => rfl
  have h23 : Computable (fun p : ColNF × ColNF => decide (p.1.2.1 = p.2.2.1) && decide (p.1.2.2 ≤ p.2.2.2)) :=
    (Primrec.and.to_comp.comp h2e h3).of_eq fun _ => rfl
  have h2o : Computable (fun p : ColNF × ColNF =>
      decide (p.1.2.1 < p.2.2.1) || (decide (p.1.2.1 = p.2.2.1) && decide (p.1.2.2 ≤ p.2.2.2))) :=
    (Primrec.or.to_comp.comp h2 h23).of_eq fun _ => rfl
  have h1a : Computable (fun p : ColNF × ColNF =>
      decide (p.1.1 = p.2.1) &&
        (decide (p.1.2.1 < p.2.2.1) || (decide (p.1.2.1 = p.2.2.1) && decide (p.1.2.2 ≤ p.2.2.2)))) :=
    (Primrec.and.to_comp.comp h1e h2o).of_eq fun _ => rfl
  exact (Primrec.or.to_comp.comp h1 h1a).of_eq fun _ => rfl

noncomputable def ksc' {I : Type u} [LinearOrder I] (x : KI hE H I) : KI hE H I := ksc hE H x
noncomputable def knl' {I : Type u} [LinearOrder I] (x : KI hE H I) : KI hE H I := knl hE H x

theorem ksc'_lt {I : Type u} [LinearOrder I] (x : KI hE H I) : x < ksc' hE H x :=
  WithBot.coe_lt_coe.mp (ex_sc hE H (↑x : WithBot (KI hE H I))).choose_spec.1

theorem ksc'_le {I : Type u} [LinearOrder I] {x y : KI hE H I} (h : x < y) : ksc' hE H x ≤ y :=
  (ex_sc hE H (↑x : WithBot (KI hE H I))).choose_spec.2 y (WithBot.coe_lt_coe.mpr h)

theorem knl'_spec {I : Type u} [LinearOrder I] (x : KI hE H I) :
    x < knl' hE H x ∧ Der 1 (knl' hE H x) ∧ ∀ z : KI hE H I, x < z → Der 1 z → knl' hE H x ≤ z := by
  have h := (ex_nl hE H (↑x : WithBot (KI hE H I))).choose_spec
  exact ⟨WithBot.coe_lt_coe.mp h.1, h.2.1, fun z hz hd => h.2.2 z (WithBot.coe_lt_coe.mpr hz) hd⟩

theorem ksc'_lt_of_der {I : Type u} [LinearOrder I] {x y : KI hE H I} (hxy : x < y) (hy : Der 1 y) :
    ksc' hE H x < y := by
  have hle : ksc' hE H x ≤ y := ksc'_le hE H hxy
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · obtain ⟨z, hzy, hxz, _⟩ := hy.2 x hxy
    have := ksc'_le hE H hxz
    rw [heq] at this
    exact absurd (this.trans_lt hzy) (lt_irrefl y)

theorem ksc'_iter_lt_of_der {I : Type u} [LinearOrder I] {x y : KI hE H I} (hxy : x < y) (hy : Der 1 y) :
    ∀ n : ℕ, (ksc' hE H)^[n] x < y
  | 0 => hxy
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact ksc'_lt_of_der hE H (ksc'_iter_lt_of_der hxy hy n) hy

theorem knl'_ksc' {I : Type u} [LinearOrder I] (x : KI hE H I) :
    knl' hE H (ksc' hE H x) = knl' hE H x := by
  obtain ⟨hlt, hd, hmin⟩ := knl'_spec hE H x
  obtain ⟨hlt', hd', hmin'⟩ := knl'_spec hE H (ksc' hE H x)
  have hsc_lt : ksc' hE H x < knl' hE H x := ksc'_lt_of_der hE H hlt hd
  exact le_antisymm (hmin' _ hsc_lt hd) (hmin _ ((ksc'_lt hE H x).trans hlt') hd')

theorem knl'_iter_ksc' {I : Type u} [LinearOrder I] (x : KI hE H I) :
    ∀ n : ℕ, knl' hE H ((ksc' hE H)^[n] x) = knl' hE H x
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', knl'_ksc', knl'_iter_ksc']

theorem knl'_lt_kpt {I : Type u} [LinearOrder I] {x : KI hE H I} {i : I} (hx : x < kpt hE H i) :
    knl' hE H x < kpt hE H i := by
  have hd2 : Der 2 (kpt hE H i) := pt_derk hE H 2 i
  obtain ⟨z, hzp, hxz, hzd⟩ := hd2.2 x hx
  exact ((knl'_spec hE H x).2.2 z hxz hzd).trans_lt hzp

theorem knl'_iter_lt_kpt {I : Type u} [LinearOrder I] {x : KI hE H I} {i : I} (hx : x < kpt hE H i) :
    ∀ a : ℕ, (knl' hE H)^[a] x < kpt hE H i
  | 0 => hx
  | a + 1 => by
    rw [Function.iterate_succ_apply']
    exact knl'_lt_kpt hE H (knl'_iter_lt_kpt hx a)

noncomputable def colBase (b : ℕ) : KI hE H (ULift.{u} ℕ) :=
  match b with
  | 0 => kz hE H (ULift.{u} ℕ)
  | j + 1 => kpt hE H (ULift.up j)

noncomputable def colVal (q : ColNF) : KI hE H (ULift.{u} ℕ) :=
  (ksc' hE H)^[q.2.2] ((knl' hE H)^[q.2.1] (colBase hE H q.1))

theorem colVal_strictMono_b (base a : ℕ) :
    StrictMono (fun b : ℕ => colVal hE H (base, a, b)) :=
  strictMono_nat_of_lt_succ fun b => by
    unfold colVal; rw [Function.iterate_succ_apply']; exact ksc'_lt hE H _

theorem colVal_lt_of_a_lt (base : ℕ) {a₁ a₂ : ℕ} (ha : a₁ < a₂) (b₁ b₂ : ℕ) :
    colVal hE H (base, a₁, b₁) < colVal hE H (base, a₂, b₂) := by
  have h1 : colVal hE H (base, a₁, b₁) < (knl' hE H)^[a₁ + 1] (colBase hE H base) := by
    unfold colVal
    rw [Function.iterate_succ_apply']
    exact ksc'_iter_lt_of_der hE H (knl'_spec hE H _).1 (knl'_spec hE H _).2.1 b₁
  have h2 : (knl' hE H)^[a₁ + 1] (colBase hE H base) ≤ (knl' hE H)^[a₂] (colBase hE H base) := by
    have hmono : StrictMono (fun a : ℕ => (knl' hE H)^[a] (colBase hE H base)) :=
      strictMono_nat_of_lt_succ fun a => by
        rw [Function.iterate_succ_apply']; exact (knl'_spec hE H _).1
    exact hmono.monotone (by omega)
  have h3 : (knl' hE H)^[a₂] (colBase hE H base) ≤ colVal hE H (base, a₂, b₂) :=
    (colVal_strictMono_b hE H base a₂).monotone (Nat.zero_le b₂)
  exact (h1.trans_le h2).trans_le h3

theorem colVal_lt_of_base_lt {base₁ base₂ : ℕ} (hb : base₁ < base₂) (a₁ b₁ a₂ b₂ : ℕ) :
    colVal hE H (base₁, a₁, b₁) < colVal hE H (base₂, a₂, b₂) := by
  cases base₂ with
  | zero => omega
  | succ j =>
    have hbase_lt : colBase hE H base₁ < kpt hE H (ULift.up j) := by
      cases base₁ with
      | zero => exact (kiS hE H _).zle _ |>.lt_of_ne (pt_ind hE H (ULift.up j)).1.ne
      | succ i => exact kpt_mono hE H (by show i < j; omega)
    have h1 : (knl' hE H)^[a₁] (colBase hE H base₁) < kpt hE H (ULift.up j) :=
      knl'_iter_lt_kpt hE H hbase_lt a₁
    have h2 : colVal hE H (base₁, a₁, b₁) < kpt hE H (ULift.up j) :=
      ksc'_iter_lt_of_der hE H h1 (pt_der hE H (ULift.up j)) b₁
    have h3 : kpt hE H (ULift.up j) ≤ (knl' hE H)^[a₂] (colBase hE H (j + 1)) := by
      have hmono : StrictMono (fun a : ℕ => (knl' hE H)^[a] (colBase hE H (j + 1))) :=
        strictMono_nat_of_lt_succ fun a => by
          rw [Function.iterate_succ_apply']; exact (knl'_spec hE H _).1
      exact hmono.monotone (Nat.zero_le a₂)
    have h4 : (knl' hE H)^[a₂] (colBase hE H (j + 1)) ≤ colVal hE H (j + 1, a₂, b₂) :=
      (colVal_strictMono_b hE H (j + 1) a₂).monotone (Nat.zero_le b₂)
    exact (h2.trans_le h3).trans_le h4

/-- **Concrete Case 1 (`coloured-points`) satisfies `TermComp`**:
therefore the unified theorem gives uniform computable occurrence, `Least ↔ Good`,
`Compare ↔ Good`, `Agree` on `Good`, and recovery on the term hull / named elements. -/
theorem colSys_termComp : TermComp (colSys hE H) := by
  refine termComp_of_nf hE H colPt colStep colLe (0, 0, 0) (colVal hE H)
    colPt_comp colStep_comp colLe_comp (fun j => rfl) (fun k args hl => ?_) (fun p q => ?_)
  · fin_cases k
    · change colVal hE H (0, 0, 0) = kfun hE H (iioZero_const_mem hE H) _
      rw [kfun_iioZero]; rfl
    · match args, hl with
      | [(base, a, b)], _ =>
        change colVal hE H (base, a, b + 1) = kfun hE H (succFn_mem hE H) _
        rw [kfun_succFn]
        unfold colVal
        rw [Function.iterate_succ_apply']
        rfl
    · match args, hl with
      | [(base, a, b)], _ =>
        change colVal hE H (base, a + 1, 0) = kfun hE H (nextLimFn_mem hE H) _
        rw [kfun_nextLimFn]
        unfold colVal
        simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply']
        exact (knl'_iter_ksc' hE H _ b).symm
  · rcases p with ⟨b₁, a₁, n₁⟩
    rcases q with ⟨b₂, a₂, n₂⟩
    simp only [colLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
    · exact iff_of_true (.inl hb) (colVal_lt_of_base_lt hE H hb a₁ n₁ a₂ n₂).le
    · simp only [lt_irrefl, false_or, true_and]
      rcases lt_trichotomy a₁ a₂ with ha | rfl | ha
      · exact iff_of_true (.inl ha) (colVal_lt_of_a_lt hE H b₁ ha n₁ n₂).le
      · simp only [lt_irrefl, false_or, true_and]
        exact (colVal_strictMono_b hE H b₁ a₁).le_iff_le.symm
      · exact iff_of_false (by omega) (not_le.mpr (colVal_lt_of_a_lt hE H b₁ ha n₂ n₁))
    · exact iff_of_false (by omega) (not_le.mpr (colVal_lt_of_base_lt hE H hb a₂ n₂ a₁ n₁))

/-- Generic `TermComp` constructor with a preserved invariant `Inv` on normal forms. -/
theorem termComp_of_nf_inv {S : FunSys hE H} {NF : Type} [Primcodable NF]
    (Inv : NF → Prop)
    (ptNF : ℕ → NF) (stepNF : ℕ × List NF → NF) (leNF : NF × NF → Bool) (d : NF)
    (valNF : NF → KI hE H (ULift.{u} ℕ))
    (hpt_comp : Computable ptNF) (hstep_comp : Computable stepNF) (hle_comp : Computable leNF)
    (hinv_pt : ∀ j : ℕ, Inv (ptNF j))
    (hinv_step : ∀ (k : Fin S.num) (args : List NF), args.length = S.ar k →
      (∀ x ∈ args, Inv x) → Inv (stepNF (k.1, args)))
    (hval_pt : ∀ j : ℕ, valNF (ptNF j) = kpt hE H (ULift.up j))
    (hval_step : ∀ (k : Fin S.num) (args : List NF) (hl : args.length = S.ar k),
      (∀ x ∈ args, Inv x) →
      valNF (stepNF (k.1, args)) = kfun hE H (S.mem k) (fun l => valNF (args.get (l.cast hl.symm))))
    (hval_le : ∀ a b : NF, Inv a → Inv b → (leNF (a, b) = true ↔ valNF a ≤ valNF b)) :
    TermComp S := by
  have hev : ∀ P : TPat, Wf S P → ∀ (i : Fin (tSize P)),
      Inv (evalNF ptNF stepNF d P i.1) ∧ valNF (evalNF ptNF stepNF d P i.1) = evalNat S P i := by
    intro P hW i
    suffices h : ∀ u : ℕ, (hu : u < tSize P) →
        Inv (evalNF ptNF stepNF d P u) ∧
        valNF (evalNF ptNF stepNF d P u) = evalTPat S P (fun k : Fin P.1 => ULift.up k.1) u from h i.1 i.2
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu
      have hlen : (evalNFTable ptNF stepNF d P P.2.1.length).length = tSize P :=
        evalNFTable_length ptNF stepNF d P P.2.1.length le_rfl
      have hui : u < (evalNFTable ptNF stepNF d P P.2.1.length).length := hlen.symm ▸ hu
      unfold evalNF
      rw [List.getD_eq_getElem _ _ hui]
      by_cases h1 : u < P.1
      · have h0 : u < (evalNFTable ptNF stepNF d P 0).length := by simp [evalNFTable, h1]
        rw [evalNFTable_getElem_of_le ptNF stepNF d P (Nat.zero_le _) le_rfl h0 hui]
        simp only [evalNFTable, List.getElem_map, List.getElem_range]
        exact ⟨hinv_pt u, by rw [hval_pt u, evalTPat_pt S P (fun k : Fin P.1 => ULift.up k.1) h1]⟩
      · have hm : u - P.1 < P.2.1.length := by unfold tSize at hu; omega
        have hm1 : u - P.1 + 1 ≤ P.2.1.length := by omega
        have hlen_m : (evalNFTable ptNF stepNF d P (u - P.1)).length = u := by
          rw [evalNFTable_length ptNF stepNF d P (u - P.1) (by omega)]; omega
        have hlen_m1 : (evalNFTable ptNF stepNF d P (u - P.1 + 1)).length = u + 1 := by
          rw [evalNFTable_length ptNF stepNF d P (u - P.1 + 1) hm1]; omega
        have hu1 : u < (evalNFTable ptNF stepNF d P (u - P.1 + 1)).length := by omega
        rw [evalNFTable_getElem_of_le ptNF stepNF d P hm1 le_rfl hu1 hui]
        have hget_last : (evalNFTable ptNF stepNF d P (u - P.1 + 1))[u]'hu1 =
            stepNF ((P.2.1[u - P.1]'hm).1,
              (P.2.1[u - P.1]'hm).2.map (fun v => (evalNFTable ptNF stepNF d P (u - P.1)).getD v d)) := by
          simp only [evalNFTable, List.getElem?_eq_getElem hm]
          rw [List.getElem_append_right (by omega)]
          simp [hlen_m]
        rw [hget_last]
        obtain ⟨hk, hl, hall⟩ := (wf_iff_steps S P).mp hW (u - P.1) hm
        have hl' : ((P.2.1[u - P.1]'hm).2.map (fun v =>
            (evalNFTable ptNF stepNF d P (u - P.1)).getD v d)).length = S.ar ⟨(P.2.1[u - P.1]'hm).1, hk⟩ := by
          rw [List.length_map]; exact hl
        have hargs_inv : ∀ x ∈ (P.2.1[u - P.1]'hm).2.map (fun v =>
            (evalNFTable ptNF stepNF d P (u - P.1)).getD v d), Inv x := by
          intro x hx
          obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hx
          have hv_lt : v < u := by have := hall v hv_mem; omega
          have hv1 : v < (evalNFTable ptNF stepNF d P (u - P.1)).length := by omega
          have hv2 : v < (evalNFTable ptNF stepNF d P P.2.1.length).length := by omega
          have heq_v : (evalNFTable ptNF stepNF d P (u - P.1)).getD v d = evalNF ptNF stepNF d P v := by
            rw [List.getD_eq_getElem _ _ hv1]
            unfold evalNF
            rw [List.getD_eq_getElem _ _ hv2]
            exact (evalNFTable_getElem_of_le ptNF stepNF d P (by omega) le_rfl hv1 hv2).symm
          rw [heq_v]
          exact (ih v hv_lt (hv_lt.trans hu)).1
        refine ⟨hinv_step ⟨(P.2.1[u - P.1]'hm).1, hk⟩ _ hl' hargs_inv, ?_⟩
        rw [hval_step ⟨(P.2.1[u - P.1]'hm).1, hk⟩ _ hl' hargs_inv]
        have eu : u = P.1 + (u - P.1) := by omega
        conv_rhs => rw [eu]
        rw [evalTPat_step S hW (fun k : Fin P.1 => ULift.up k.1) hm]
        refine kfun_congr S rfl fun l => ?_
        have hv_mem : (P.2.1[u - P.1]'hm).2.get (l.cast hl.symm) ∈ (P.2.1[u - P.1]'hm).2 :=
          List.get_mem _ _
        have hv_lt : (P.2.1[u - P.1]'hm).2.get (l.cast hl.symm) < u := by
          have := hall _ hv_mem; omega
        have hv_len : (P.2.1[u - P.1]'hm).2.get (l.cast hl.symm) <
            (evalNFTable ptNF stepNF d P (u - P.1)).length := by omega
        have hv_len_all : (P.2.1[u - P.1]'hm).2.get (l.cast hl.symm) <
            (evalNFTable ptNF stepNF d P P.2.1.length).length := by omega
        have hget_arg : ((P.2.1[u - P.1]'hm).2.map (fun v =>
            (evalNFTable ptNF stepNF d P (u - P.1)).getD v d)).get (l.cast hl'.symm) =
            evalNF ptNF stepNF d P ((P.2.1[u - P.1]'hm).2.get (l.cast hl.symm)) := by
          simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
          have hv1 : (P.2.1[u - P.1]'hm).2[l.1]'(by omega) < (evalNFTable ptNF stepNF d P (u - P.1)).length := by
            simpa [List.get_eq_getElem] using hv_len
          have hv2 : (P.2.1[u - P.1]'hm).2[l.1]'(by omega) < (evalNFTable ptNF stepNF d P P.2.1.length).length := by
            simpa [List.get_eq_getElem] using hv_len_all
          rw [List.getD_eq_getElem _ _ hv1]
          unfold evalNF
          rw [List.getD_eq_getElem _ _ hv2]
          exact (evalNFTable_getElem_of_le ptNF stepNF d P (by omega) le_rfl hv1 hv2).symm
        rw [hget_arg]
        exact (ih _ hv_lt (hv_lt.trans hu)).2
  refine ⟨fun q => leNF (evalNF ptNF stepNF d q.1.1 q.1.2, evalNF ptNF stepNF d q.2.1 q.2.2),
    hle_comp.comp (Computable.pair
      ((evalNF_comp d hpt_comp hstep_comp).comp Computable.fst)
      ((evalNF_comp d hpt_comp hstep_comp).comp Computable.snd)),
    fun P Q hWP hWQ i j => ?_⟩
  rw [hval_le _ _ (hev P hWP i).1 (hev Q hWQ j).1, (hev P hWP i).2, (hev Q hWQ j).2]

/-! ### 4b: Concrete Cases 2 & 3 — `sumOmSys` (`[0, 1, +, x ↦ x·ω]`) and `sumSys` (`[0, 1, +]`) -/

/-- `(x, y) ↦ x + y` on `κ` in `L_δ[V]`. -/
theorem ex_addFn : ∃ f : (Fin 2 → Iio c) → Iio c, f ∈ (inM hE H).fn 2 ∧
    ∀ t, (place (f t).1).toZFSet = (place (t 0).1 + place (t 1).1).toZFSet := by
  refine fn_of_bd hE H (addS hE H)
    (fun t => (place (t 0).1 + place (t 1).1).toZFSet)
    (fun t => Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (kap_add hE H (place_lt.mpr (t 0).2) (place_lt.mpr (t 1).2)))
    (Q := fun S p => S.Plus (p 0) (p 2) (p 3) (p 4)) (bd_plus (vr 0) (vr 2) (vr 3) (vr 4))
    fun t y => ?_
  change (ZV V).Plus (addS hE H).1 (place (t 0).1).toZFSet (place (t 1).1).toZFSet y ↔ _
  exact (addS_spec hE H).plus (place_lt.mpr (t 0).2) (place_lt.mpr (t 1).2)

noncomputable def addFn : (Fin 2 → Iio c) → Iio c := (ex_addFn hE H).choose
theorem addFn_mem : addFn hE H ∈ (inM hE H).fn 2 := (ex_addFn hE H).choose_spec.1
theorem addFn_spec (t : Fin 2 → Iio c) :
    (place (addFn hE H t).1).toZFSet = (place (t 0).1 + place (t 1).1).toZFSet :=
  (ex_addFn hE H).choose_spec.2 t

theorem kfun_addFn {I : Type u} [LinearOrder I] (x : Fin 2 → KI hE H I) :
    kfun hE H (addFn_mem hE H) x = kadd hE H (x 0) (x 1) := by
  have hpl : (siterS hE H I).Plus (cadd hE H I) (x 0).1 (x 1).1 (kfun hE H (addFn_mem hE H) x).1 :=
    kfun_of_bd hE H (addFn_mem hE H) (addS hE H)
      (Q := fun S p => S.Plus (p 0) (p 2) (p 3) (p 4)) (bd_plus (vr 0) (vr 2) (vr 3) (vr 4))
      (fun t => by
        change (ZV V).Plus (addS hE H).1 (place (t 0).1).toZFSet (place (t 1).1).toZFSet
          (place (addFn hE H t).1).toZFSet
        rw [addFn_spec]
        exact ((addS_spec hE H).plus (place_lt.mpr (t 0).2) (place_lt.mpr (t 1).2)).mpr rfl) x
  exact ((kadd_iff hE H).mp hpl).symm

/-- `x ↦ x·ω` (i.e. `0 ↦ 0`, and for `x > 0`, the least indecomposable ordinal `> x`) on `κ` in `L_δ[V]`. -/
theorem ex_mulOmFn : ∃ f : (Fin 1 → Iio c) → Iio c, f ∈ (inM hE H).fn 1 ∧
    ∀ t, (place (t 0).1 = 0 → place (f t).1 = 0) ∧
      (place (t 0).1 ≠ 0 → place (t 0).1 < place (f t).1 ∧ Ido (place (f t).1) ∧
        ∀ b < place (f t).1, place (t 0).1 < b → ¬ Ido b) := by
  classical
  let G : (Fin 1 → Iio c) → ZFSet.{u} := fun t =>
    if place (t 0).1 = 0 then (0 : Ordinal.{u}).toZFSet
    else (sInf {b : Ordinal.{u} | place (t 0).1 < b ∧ Ido b}).toZFSet
  have hT (t : Fin 1 → Iio c) : ({b : Ordinal.{u} | place (t 0).1 < b ∧ Ido b}).Nonempty := by
    obtain ⟨b, -, hlt, hd⟩ := ind_unb hE H (place (t 0).1) (place_lt.mpr (t 0).2)
    exact ⟨b, hlt, hd⟩
  have hGkap (t : Fin 1 → Iio c) : G t ∈ (place c).toZFSet := by
    by_cases hz : place (t 0).1 = 0
    · simp only [G, if_pos hz]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_pos hE H)
    · simp only [G, if_neg hz]
      obtain ⟨b, hb, hlt, hd⟩ := ind_unb hE H (place (t 0).1) (place_lt.mpr (t 0).2)
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((csInf_le' (show b ∈ {b : Ordinal.{u} | place (t 0).1 < b ∧ Ido b} from ⟨hlt, hd⟩)).trans_lt hb)
  have hQ : Bd.{u+1} 4 fun S p =>
      S.E (p 3) (p 1) ∧
      ((S.Emp (p 2) ∧ S.Emp (p 3)) ∨
        (¬ S.Emp (p 2) ∧ ((S.E (p 2) (p 3) ∧ S.In (p 0) (p 3)) ∧
          ∀ z, S.E z (p 3) → S.E (p 2) z → ¬ S.In (p 0) z))) :=
    (Bd.mem (vr 3) (vr 1)).and
      (((bd_emp (vr 2)).and (bd_emp (vr 3))).or
        ((bd_emp (vr 2)).not.and
          (((Bd.mem (vr 2) (vr 3)).and (bd_in (vr 0) (vr 3))).and
            (Bd.all (Q := fun S p z => S.E (p 2) z → ¬ S.In (p 0) z) (vr 3)
              ((Bd.mem (vr 2) (vr 4)).imp (bd_in (vr 0) (vr 4)).not)))))
  obtain ⟨f, hf, ef⟩ := fn_of_bd hE H (addS hE H) G hGkap hQ fun t y => by
    change y ∈ (place c).toZFSet ∧
      (((ZV V).Emp (place (t 0).1).toZFSet ∧ (ZV V).Emp y) ∨
        (¬ (ZV V).Emp (place (t 0).1).toZFSet ∧
          (((place (t 0).1).toZFSet ∈ y ∧ (ZV V).In (addS hE H).1 y) ∧
            ∀ z ∈ y, (place (t 0).1).toZFSet ∈ z → ¬ (ZV V).In (addS hE H).1 z))) ↔ y = G t
    have hemp_iff : (ZV V).Emp (place (t 0).1).toZFSet ↔ place (t 0).1 = 0 := by
      rw [empZ]
      change (place (t 0).1).toZFSet = ∅ ↔ place (t 0).1 = 0
      rw [← Ordinal.toZFSet_zero]
      exact ⟨Ordinal.toZFSet_injective, congrArg Ordinal.toZFSet⟩
    constructor
    · rintro ⟨hyk, ⟨hz1, hz2⟩ | ⟨hnz, ⟨hlt, hind⟩, hmin⟩⟩
      · have hz := hemp_iff.mp hz1
        simp only [G, if_pos hz, Ordinal.toZFSet_zero]
        exact empZ.mp hz2
      · have hnz' : place (t 0).1 ≠ 0 := fun h => hnz (hemp_iff.mpr h)
        simp only [G, if_neg hnz']
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyk
        have ha_mem : a ∈ {b : Ordinal.{u} | place (t 0).1 < b ∧ Ido b} :=
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp hlt, ((addS_spec hE H).ind (V := V) ha.le).mp hind⟩
        have hle := csInf_le' ha_mem
        have hge : a ≤ sInf {b : Ordinal.{u} | place (t 0).1 < b ∧ Ido b} := by
          by_contra hlt2
          have hm := csInf_mem (hT t)
          have hmlt : sInf {b : Ordinal.{u} | place (t 0).1 < b ∧ Ido b} < place c :=
            (not_le.mp hlt2).trans ha
          exact hmin _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (not_le.mp hlt2))
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hm.1)
            (((addS_spec hE H).ind (V := V) hmlt.le).mpr hm.2)
        exact congrArg Ordinal.toZFSet (le_antisymm hge hle)
    · rintro rfl
      refine ⟨hGkap t, ?_⟩
      by_cases hz : place (t 0).1 = 0
      · left
        simp only [G, if_pos hz, Ordinal.toZFSet_zero]
        exact ⟨hemp_iff.mpr hz, empZ.mpr rfl⟩
      · right
        simp only [G, if_neg hz]
        have hm := csInf_mem (hT t)
        have hmlt : sInf {b : Ordinal.{u} | place (t 0).1 < b ∧ Ido b} < place c := by
          have := hGkap t
          simp only [G, if_neg hz] at this
          exact Ordinal.toZFSet_mem_toZFSet_iff.mp this
        refine ⟨fun h => hz (hemp_iff.mp h),
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hm.1, ((addS_spec hE H).ind (V := V) hmlt.le).mpr hm.2⟩,
          fun z hzm hlt hind => ?_⟩
        obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzm
        exact notMem_of_lt_csInf' hb ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp hlt,
          ((addS_spec hE H).ind (V := V) (hb.trans hmlt).le).mp hind⟩
  refine ⟨f, hf, fun t => ⟨fun hz => ?_, fun hnz => ?_⟩⟩
  · have := ef t; simp only [G, if_pos hz] at this; exact Ordinal.toZFSet_injective this
  · have := ef t; simp only [G, if_neg hnz] at this
    have heq := Ordinal.toZFSet_injective this
    rw [heq]
    have hm := csInf_mem (hT t)
    exact ⟨hm.1, hm.2, fun b hb hlt hd => notMem_of_lt_csInf' hb ⟨hlt, hd⟩⟩

noncomputable def mulOmFn : (Fin 1 → Iio c) → Iio c := (ex_mulOmFn hE H).choose
theorem mulOmFn_mem : mulOmFn hE H ∈ (inM hE H).fn 1 := (ex_mulOmFn hE H).choose_spec.1
theorem mulOmFn_spec (t : Fin 1 → Iio c) :
    (place (t 0).1 = 0 → place (mulOmFn hE H t).1 = 0) ∧
      (place (t 0).1 ≠ 0 →
        place (t 0).1 < place (mulOmFn hE H t).1 ∧ Ido (place (mulOmFn hE H t).1) ∧
          ∀ b < place (mulOmFn hE H t).1, place (t 0).1 < b → ¬ Ido b) :=
  (ex_mulOmFn hE H).choose_spec.2 t

theorem kfun_mulOmFn {I : Type u} [LinearOrder I] (x : Fin 1 → KI hE H I) :
    kfun hE H (mulOmFn_mem hE H) x =
      if x 0 = kz hE H I then kz hE H I else knx hE H (x 0) := by
  have hQ : Bd.{u+1} 4 fun S p =>
      ((S.Emp (p 2) ∧ S.Emp (p 3)) ∨
        (¬ S.Emp (p 2) ∧ ((S.E (p 2) (p 3) ∧ S.In (p 0) (p 3)) ∧
          ∀ z, S.E z (p 3) → S.E (p 2) z → ¬ S.In (p 0) z))) :=
    ((bd_emp (vr 2)).and (bd_emp (vr 3))).or
      ((bd_emp (vr 2)).not.and
        (((Bd.mem (vr 2) (vr 3)).and (bd_in (vr 0) (vr 3))).and
          (Bd.all (Q := fun S p z => S.E (p 2) z → ¬ S.In (p 0) z) (vr 3)
            ((Bd.mem (vr 2) (vr 4)).imp (bd_in (vr 0) (vr 4)).not))))
  have hres := kfun_of_bd hE H (mulOmFn_mem hE H) (addS hE H) hQ (fun t => by
    have hemp_iff : ∀ a : Ordinal.{u}, (ZV V).Emp a.toZFSet ↔ a = 0 := fun a => by
      rw [empZ]
      change a.toZFSet = ∅ ↔ a = 0
      rw [← Ordinal.toZFSet_zero]
      exact ⟨Ordinal.toZFSet_injective, congrArg Ordinal.toZFSet⟩
    by_cases hz : place (t 0).1 = 0
    · left
      exact ⟨(hemp_iff _).mpr hz, (hemp_iff _).mpr ((mulOmFn_spec hE H t).1 hz)⟩
    · right
      obtain ⟨hlt, hind, hmin⟩ := (mulOmFn_spec hE H t).2 hz
      have hflt : place (mulOmFn hE H t).1 < place c := place_lt.mpr (mulOmFn hE H t).2
      refine ⟨fun h => hz ((hemp_iff _).mp h),
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt, ((addS_spec hE H).ind (V := V) hflt.le).mpr hind⟩,
        fun z hzm hlt2 hind2 => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzm
      exact hmin b hb (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt2)
        (((addS_spec hE H).ind (V := V) (hb.trans hflt).le).mp hind2)) x
  have hemp_ki : ∀ w : KI hE H I, (siterS hE H I).Emp w.1 ↔ w = kz hE H I := fun w => by
    constructor
    · intro h
      refine le_antisymm (not_lt.mp fun hlt => ?_) ((kiS hE H I).zle w)
      exact h (kz hE H I).1 hlt
    · rintro rfl z hz
      exact not_lt.mpr ((kiS hE H I).zle (KI.mk' hE H hz)) hz
  rcases hres with ⟨hz1, hz2⟩ | ⟨hnz, ⟨hlt, hind⟩, hmin⟩
  · have hxz := (hemp_ki (x 0)).mp hz1
    rw [if_pos hxz]
    exact (hemp_ki _).mp hz2
  · have hxnz : x 0 ≠ kz hE H I := fun h => hnz ((hemp_ki (x 0)).mpr h)
    rw [if_neg hxnz]
    have hind_ki : (kiS hE H I).Ind (kfun hE H (mulOmFn_mem hE H) x) := (ki_ind hE H _).mpr hind
    obtain ⟨hn1, hn2, hn3⟩ := knx_spec hE H (x 0)
    refine le_antisymm (not_lt.mp fun hlt2 => ?_) (hn3 _ hlt hind_ki)
    exact hmin _ hlt2 hn1 ((ki_ind hE H _).mp hn2)

/-- **Concrete Cases 2 & 3 combined (`sums-inside` + `x ↦ x·ω`)**:
`F = [const 0, const 1, +, x ↦ x·ω]` in `L_δ[V]`. -/
noncomputable def sumOmSys : FunSys hE H where
  num := 4
  ar := ![0, 0, 2, 1]
  fn := fun k => match k with
    | ⟨0, _⟩ => fun _ => iioZero hE H
    | ⟨1, _⟩ => fun _ => iioOne hE H
    | ⟨2, _⟩ => addFn hE H
    | ⟨3, _⟩ => mulOmFn hE H
  mem := fun k => match k with
    | ⟨0, _⟩ => iioZero_const_mem hE H
    | ⟨1, _⟩ => iioOne_const_mem hE H
    | ⟨2, _⟩ => addFn_mem hE H
    | ⟨3, _⟩ => mulOmFn_mem hE H

/-- **Concrete Case 2 (`sums-inside`)**: `F = [const 0, const 1, +]` in `L_δ[V]`. -/
noncomputable def sumSys : FunSys hE H where
  num := 3
  ar := ![0, 0, 2]
  fn := fun k => match k with
    | ⟨0, _⟩ => fun _ => iioZero hE H
    | ⟨1, _⟩ => fun _ => iioOne hE H
    | ⟨2, _⟩ => addFn hE H
  mem := fun k => match k with
    | ⟨0, _⟩ => iioZero_const_mem hE H
    | ⟨1, _⟩ => iioOne_const_mem hE H
    | ⟨2, _⟩ => addFn_mem hE H

/-- Cantor normal form over indecomposable atoms `(base, exp)` (`0 ↦ 1·ω^exp`, `j+1 ↦ κ_j·ω^exp`). -/
abbrev CNF := List (ℕ × ℕ)

def atomLe (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 ≤ b.2))

def atomLt (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 < b.2))

def DescCNF (xs : CNF) : Prop := xs.Pairwise (fun a b => atomLe b a = true)

def cnfPt (j : ℕ) : CNF := [(j + 1, 0)]

def cnfAdd (xs ys : CNF) : CNF :=
  match ys with
  | [] => xs
  | y :: _ => xs.filter (fun x => atomLe y x) ++ ys

def cnfMulOm (xs : CNF) : CNF :=
  match xs with
  | [] => []
  | (b, e) :: _ => [(b, e + 1)]

def cnfStep : ℕ × List CNF → CNF
  | (0, _) => []
  | (1, _) => [(0, 0)]
  | (2, xs :: ys :: _) => cnfAdd xs ys
  | (3, xs :: _) => cnfMulOm xs
  | _ => []

def cnfLe : CNF × CNF → Bool
  | ([], _) => true
  | (_ :: _, []) => false
  | (x :: xs, y :: ys) => if x = y then cnfLe (xs, ys) else atomLt x y

theorem atomLe_comp : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => atomLe p.1 p.2) := by
  have h1 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.1 < p.2.1)) :=
    (comp_decide_lt.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
  have h1e : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.1 = p.2.1)) :=
    (comp_decide_eq.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
  have h2 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.2 ≤ p.2.2)) :=
    (comp_decide_le.comp (Computable.pair
      (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))).of_eq fun _ => rfl
  have h12 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.1 = p.2.1) && decide (p.1.2 ≤ p.2.2)) :=
    (Primrec.and.to_comp.comp h1e h2).of_eq fun _ => rfl
  exact (Primrec.or.to_comp.comp h1 h12).of_eq fun _ => rfl

theorem atomLt_comp : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => atomLt p.1 p.2) := by
  have h1 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.1 < p.2.1)) :=
    (comp_decide_lt.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
  have h1e : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.1 = p.2.1)) :=
    (comp_decide_eq.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))).of_eq fun _ => rfl
  have h2 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.2 < p.2.2)) :=
    (comp_decide_lt.comp (Computable.pair
      (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))).of_eq fun _ => rfl
  have h12 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1.1 = p.2.1) && decide (p.1.2 < p.2.2)) :=
    (Primrec.and.to_comp.comp h1e h2).of_eq fun _ => rfl
  exact (Primrec.or.to_comp.comp h1 h12).of_eq fun _ => rfl

theorem cnfPt_comp : Computable cnfPt :=
  (Primrec.list_cons.to_comp.comp
    (Computable.pair Primrec.succ.to_comp (Computable.const 0))
    (Computable.const [])).of_eq fun _ => rfl

theorem cnfAdd_comp : Computable (fun p : CNF × CNF => cnfAdd p.1 p.2) := by
  have hfilt : Computable (fun p : (ℕ × ℕ) × CNF => p.2.filter (fun x => atomLe p.1 x)) := by
    have hget : Computable (fun q : ((ℕ × ℕ) × CNF) × (ℕ × CNF) => q.1.2[q.2.1]?) :=
      Primrec.list_getElem?.to_comp.comp
        (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    have hsome : Computable₂ (fun (q : ((ℕ × ℕ) × CNF) × (ℕ × CNF)) (x : ℕ × ℕ) =>
        bif atomLe q.1.1 x then q.2.2 ++ [x] else q.2.2) :=
      (Computable.cond
        (atomLe_comp.comp (Computable.pair
          (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd))
        (Primrec.list_append.to_comp.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst))
          (Primrec.list_cons.to_comp.comp Computable.snd (Computable.const [])))
        (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
    have hrec := Computable.nat_rec
      (Primrec.list_length.to_comp.comp Computable.snd)
      (Computable.const ([] : CNF))
      (Computable.option_casesOn hget (Computable.snd.comp Computable.snd) hsome).to₂
    refine hrec.of_eq fun ⟨y, xs⟩ => ?_
    have haux : ∀ k ≤ xs.length,
        Nat.rec ([] : CNF) (fun m acc =>
          Option.casesOn (motive := fun _ => CNF) xs[m]? acc fun x =>
            bif atomLe y x then acc ++ [x] else acc) k =
          (xs.take k).filter (fun x => atomLe y x) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < xs.length := by omega
        have hstep : Nat.rec ([] : CNF) (fun m acc =>
            Option.casesOn (motive := fun _ => CNF) xs[m]? acc fun x =>
              bif atomLe y x then acc ++ [x] else acc) (k + 1) =
            Option.casesOn (motive := fun _ => CNF) xs[k]?
              (Nat.rec ([] : CNF) (fun m acc =>
                Option.casesOn (motive := fun _ => CNF) xs[m]? acc fun x =>
                  bif atomLe y x then acc ++ [x] else acc) k)
              (fun x => bif atomLe y x then
                (Nat.rec ([] : CNF) (fun m acc =>
                  Option.casesOn (motive := fun _ => CNF) xs[m]? acc fun x =>
                    bif atomLe y x then acc ++ [x] else acc) k) ++ [x]
                else (Nat.rec ([] : CNF) (fun m acc =>
                  Option.casesOn (motive := fun _ => CNF) xs[m]? acc fun x =>
                    bif atomLe y x then acc ++ [x] else acc) k)) := rfl
        rw [hstep, List.getElem?_eq_getElem hk', ih (by omega), List.take_succ_eq_append_getElem hk',
          List.filter_append, List.filter_singleton]
        cases h : atomLe y xs[k] <;> simp [h]
    have := haux xs.length le_rfl
    simpa [List.take_length] using this
  have hhead : Computable (fun p : CNF × CNF => p.2[0]?) :=
    Primrec.list_getElem?.to_comp.comp Computable.snd (Computable.const 0)
  have hsome : Computable₂ (fun (p : CNF × CNF) (y : ℕ × ℕ) =>
      p.1.filter (fun x => atomLe y x) ++ p.2) :=
    (Primrec.list_append.to_comp.comp
      (hfilt.comp (Computable.pair Computable.snd (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.fst)).to₂
  refine (Computable.option_casesOn hhead Computable.fst hsome).of_eq fun ⟨xs, ys⟩ => ?_
  cases ys <;> rfl

theorem cnfMulOm_comp : Computable cnfMulOm := by
  have hhead : Computable (fun xs : CNF => xs[0]?) :=
    Primrec.list_getElem?.to_comp.comp Computable.id (Computable.const 0)
  have hsome : Computable₂ (fun (_ : CNF) (a : ℕ × ℕ) => [(a.1, a.2 + 1)]) :=
    (Primrec.list_cons.to_comp.comp
      (Computable.pair (Computable.fst.comp Computable.snd)
        (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd)))
      (Computable.const [])).to₂
  refine (Computable.option_casesOn hhead (Computable.const ([] : CNF)) hsome).of_eq fun xs => ?_
  cases xs <;> rfl

theorem cnfStep_comp : Computable cnfStep := by
  have h0 : Computable (fun p : ℕ × List CNF => p.2.getD 0 []) :=
    ((Primrec.list_getD ([] : CNF)).comp (Primrec.snd (α := ℕ) (β := List CNF)) (Primrec.const 0)).to_comp
  have h1 : Computable (fun p : ℕ × List CNF => p.2.getD 1 []) :=
    ((Primrec.list_getD ([] : CNF)).comp (Primrec.snd (α := ℕ) (β := List CNF)) (Primrec.const 1)).to_comp
  have hc1 := comp_decide_eq.comp (Computable.pair Computable.fst (Computable.const 1))
  have hc2 := Primrec.and.to_comp.comp
    (comp_decide_eq.comp (Computable.pair Computable.fst (Computable.const 2)))
    (comp_decide_le.comp (Computable.pair (Computable.const 2) (Primrec.list_length.to_comp.comp Computable.snd)))
  have hc3 := Primrec.and.to_comp.comp
    (comp_decide_eq.comp (Computable.pair Computable.fst (Computable.const 3)))
    (comp_decide_le.comp (Computable.pair (Computable.const 1) (Primrec.list_length.to_comp.comp Computable.snd)))
  refine (Computable.cond hc1 (Computable.const [(0, 0)])
    (Computable.cond hc2 (cnfAdd_comp.comp (Computable.pair h0 h1))
      (Computable.cond hc3 (cnfMulOm_comp.comp h0) (Computable.const ([] : CNF))))).of_eq fun ⟨k, l⟩ => ?_
  match k, l with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, [] => rfl
  | 2, [_] => rfl
  | 2, xs :: ys :: _ => rfl
  | 3, [] => rfl
  | 3, xs :: _ => rfl
  | k + 4, _ => simp [cnfStep]

theorem cnfLe_comp : Computable cnfLe := by
  -- Compare `(xs.drop (len - k), ys.drop (len - k))` by iterating `k` from `0` to `xs.length`
  have hstep : Computable₂ (fun (p : CNF × CNF) (q : ℕ × Bool) =>
      let idx := p.1.length - 1 - q.1
      match p.1[idx]?, p.2[idx]? with
      | some x, some y => if x = y then q.2 else atomLt x y
      | some _, none => false
      | none, _ => true) := by
    have hidx : Computable (fun r : (CNF × CNF) × (ℕ × Bool) => r.1.1.length - 1 - r.2.1) :=
      (Primrec.nat_sub.to_comp.comp
        (Primrec.nat_sub.to_comp.comp
          (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.fst))
          (Computable.const 1))
        (Computable.fst.comp Computable.snd)).of_eq fun _ => rfl
    have hgx : Computable (fun r : (CNF × CNF) × (ℕ × Bool) => r.1.1[r.1.1.length - 1 - r.2.1]?) :=
      (Primrec.list_getElem?.to_comp.comp (Computable.fst.comp Computable.fst) hidx).of_eq fun _ => rfl
    have hgy : Computable (fun r : (CNF × CNF) × (ℕ × Bool) => r.1.2[r.1.1.length - 1 - r.2.1]?) :=
      (Primrec.list_getElem?.to_comp.comp (Computable.snd.comp Computable.fst) hidx).of_eq fun _ => rfl
    have hinner : Computable₂ (fun (r : ((CNF × CNF) × (ℕ × Bool)) × (ℕ × ℕ)) (y : ℕ × ℕ) =>
        bif decide (r.2 = y) then r.1.2.2 else atomLt r.2 y) :=
      (Computable.cond
        (Primrec.beq.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
        (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (atomLt_comp.comp (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))).of_eq
          (fun ⟨⟨_, _⟩, _⟩ => by simp [beq_iff_eq]) |>.to₂
    have houter : Computable₂ (fun (r : (CNF × CNF) × (ℕ × Bool)) (x : ℕ × ℕ) =>
        match r.1.2[r.1.1.length - 1 - r.2.1]? with
        | some y => if x = y then r.2.2 else atomLt x y
        | none => false) :=
      ((Computable.option_casesOn (hgy.comp Computable.fst) (Computable.const false) hinner).of_eq fun ⟨r, x⟩ => by
        cases r.1.2[r.1.1.length - 1 - r.2.1]? with
        | none => rfl
        | some y => by_cases h : x = y <;> simp [h]).to₂
    exact ((Computable.option_casesOn hgx (Computable.const true) houter).of_eq fun ⟨p, q⟩ => by
      cases p.1[p.1.length - 1 - q.1]? <;> rfl).to₂
  have hrec := Computable.nat_rec
    (Primrec.list_length.to_comp.comp Computable.fst)
    (Computable.const true)
    hstep
  refine hrec.of_eq fun ⟨xs, ys⟩ => ?_
  have haux : ∀ k ≤ xs.length,
      Nat.rec true (fun m acc =>
        match xs[xs.length - 1 - m]?, ys[xs.length - 1 - m]? with
        | some x, some y => if x = y then acc else atomLt x y
        | some _, none => false
        | none, _ => true) k =
        cnfLe (xs.drop (xs.length - k), ys.drop (xs.length - k)) := by
    intro k hk
    induction k with
    | zero => simp [cnfLe]
    | succ k ih =>
      have hk1 : xs.length - 1 - k < xs.length := by omega
      have hdrop_x : xs.drop (xs.length - (k + 1)) = xs[xs.length - 1 - k] :: xs.drop (xs.length - k) := by
        have : xs.length - (k + 1) = xs.length - 1 - k := by omega
        rw [this, List.drop_eq_getElem_cons hk1]
        congr 2; omega
      have hstep_eq : Nat.rec true (fun m acc =>
          match xs[xs.length - 1 - m]?, ys[xs.length - 1 - m]? with
          | some x, some y => if x = y then acc else atomLt x y
          | some _, none => false
          | none, _ => true) (k + 1) =
          match xs[xs.length - 1 - k]?, ys[xs.length - 1 - k]? with
          | some x, some y =>
              if x = y then Nat.rec true (fun m acc =>
                match xs[xs.length - 1 - m]?, ys[xs.length - 1 - m]? with
                | some x, some y => if x = y then acc else atomLt x y
                | some _, none => false
                | none, _ => true) k else atomLt x y
          | some _, none => false
          | none, _ => true := rfl
      rw [hstep_eq, List.getElem?_eq_getElem hk1, ih (by omega), hdrop_x]
      by_cases hy : xs.length - 1 - k < ys.length
      · have hdrop_y : ys.drop (xs.length - (k + 1)) = ys[xs.length - 1 - k] :: ys.drop (xs.length - k) := by
          have : xs.length - (k + 1) = xs.length - 1 - k := by omega
          rw [this, List.drop_eq_getElem_cons hy]
          congr 2; omega
        rw [List.getElem?_eq_getElem hy, hdrop_y]; rfl
      · have hdrop_y : ys.drop (xs.length - (k + 1)) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [List.getElem?_eq_none (by omega), hdrop_y]; rfl
  have := haux xs.length le_rfl
  simpa using this

/-! Semantics of `CNF` in `KI hE H (ULift ℕ)` -/

theorem kone_ind {I : Type u} [LinearOrder I] : (kiS hE H I).Ind (kone hE H I) := by
  refine ⟨(cst_mem hE H _ _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one), fun u hu v hv => ?_⟩
  have heq : ∀ w : KI hE H I, w < kone hE H I → w = kz hE H I := fun w hw => by
    rw [kone_eq_ksc_kz] at hw
    exact le_antisymm (not_lt.mp fun hlt => not_le.mpr hw (ksc'_le hE H hlt)) ((kiS hE H I).zle w)
  rw [heq u hu, heq v hv]
  change (kiS hE H I).add (kiS hE H I).z (kiS hE H I).z < kone hE H I
  rw [(kiS hE H I).z_add]
  exact (cst_mem hE H _ _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one)

noncomputable def atomVal (a : ℕ × ℕ) : KI hE H (ULift.{u} ℕ) :=
  match a.1 with
  | 0 => (knx hE H)^[a.2] (kone hE H (ULift.{u} ℕ))
  | j + 1 => (knx hE H)^[a.2] (kpt hE H (ULift.up j))

theorem atomVal_ind (a : ℕ × ℕ) : (kiS hE H (ULift.{u} ℕ)).Ind (atomVal hE H a) := by
  rcases a with ⟨b, e⟩
  cases e with
  | zero =>
    cases b with
    | zero => exact kone_ind hE H
    | succ j => exact pt_ind hE H (ULift.up j)
  | succ e =>
    cases b with
    | zero => unfold atomVal; rw [Function.iterate_succ_apply']; exact (knx_spec hE H _).2.1
    | succ j => unfold atomVal; rw [Function.iterate_succ_apply']; exact (knx_spec hE H _).2.1

theorem knx_iter_lt_kpt {I : Type u} [LinearOrder I] {x : KI hE H I} {i : I} (hx : x < kpt hE H i) :
    ∀ e : ℕ, (knx hE H)^[e] x < kpt hE H i
  | 0 => hx
  | e + 1 => by rw [Function.iterate_succ_apply']; exact knx_pt hE H _ i (knx_iter_lt_kpt hE H hx e)

theorem atomVal_lt_iff (a b : ℕ × ℕ) :
    atomVal hE H a < atomVal hE H b ↔ atomLt a b = true := by
  rcases a with ⟨b₁, e₁⟩
  rcases b with ⟨b₂, e₂⟩
  simp only [atomLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hmono_e : ∀ x : KI hE H (ULift.{u} ℕ), StrictMono (fun e : ℕ => (knx hE H)^[e] x) := fun x =>
    strictMono_nat_of_lt_succ fun e => by rw [Function.iterate_succ_apply']; exact (knx_spec hE H _).1
  have hbase_lt : ∀ {u v : ℕ}, u < v → ∀ eu ev, atomVal hE H (u, eu) < atomVal hE H (v, ev) := by
    intro u v huv eu ev
    cases v with
    | zero => omega
    | succ j =>
      have h0 : atomVal hE H (u, 0) < kpt hE H (ULift.up j) := by
        cases u with
        | zero =>
          change kone hE H (ULift.{u} ℕ) < kpt hE H (ULift.up j)
          rw [kone_eq_ksc_kz]
          exact ksc'_lt_of_der hE H (pt_ind hE H (ULift.up j)).1 (pt_der hE H (ULift.up j))
        | succ i => exact kpt_mono hE H (by show i < j; omega)
      have h1 : atomVal hE H (u, eu) < kpt hE H (ULift.up j) := by
        cases u <;> exact knx_iter_lt_kpt hE H h0 eu
      have h2 : kpt hE H (ULift.up j) ≤ atomVal hE H (j + 1, ev) :=
        (hmono_e (kpt hE H (ULift.up j))).monotone (Nat.zero_le ev)
      exact h1.trans_le h2
  rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
  · exact iff_of_true (hbase_lt hb e₁ e₂) (.inl hb)
  · simp only [lt_irrefl, false_or, true_and]
    cases b₁ with
    | zero => exact (hmono_e (kone hE H _)).lt_iff_lt
    | succ j => exact (hmono_e (kpt hE H (ULift.up j))).lt_iff_lt
  · exact iff_of_false (not_lt.mpr (hbase_lt hb e₂ e₁).le) (by omega)

theorem atomVal_le_iff (a b : ℕ × ℕ) :
    atomVal hE H a ≤ atomVal hE H b ↔ atomLe a b = true := by
  rcases a with ⟨b₁, e₁⟩
  rcases b with ⟨b₂, e₂⟩
  by_cases h : (b₁, e₁) = (b₂, e₂)
  · injection h with h1 h2; subst h1; subst h2
    simp [atomLe]
  · have hlt : atomVal hE H (b₁, e₁) ≤ atomVal hE H (b₂, e₂) ↔
        atomVal hE H (b₁, e₁) < atomVal hE H (b₂, e₂) := by
      refine ⟨fun hle => hle.lt_of_ne fun heq => h ?_, le_of_lt⟩
      by_contra hne
      rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
      · exact (atomVal_lt_iff hE H (b₁, e₁) (b₂, e₂)).mpr (by simp [atomLt, hb]) |>.ne heq
      · rcases lt_trichotomy e₁ e₂ with he | rfl | he
        · exact (atomVal_lt_iff hE H (b₁, e₁) (b₁, e₂)).mpr (by simp [atomLt, he]) |>.ne heq
        · exact hne rfl
        · exact (atomVal_lt_iff hE H (b₁, e₂) (b₁, e₁)).mpr (by simp [atomLt, he]) |>.ne' heq
      · exact (atomVal_lt_iff hE H (b₂, e₂) (b₁, e₁)).mpr (by simp [atomLt, hb]) |>.ne' heq
    rw [hlt, atomVal_lt_iff]
    simp only [atomLt, atomLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro hc <;> rcases hc with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨h1, h2.le⟩
    · exact .inl h1
    · exact .inr ⟨h1, lt_of_le_of_ne h2 fun he => h (Prod.ext h1 he)⟩

noncomputable def cnfVal (xs : CNF) : KI hE H (ULift.{u} ℕ) :=
  (kiS hE H (ULift.{u} ℕ)).isum (xs.map (atomVal hE H))

theorem cnfVal_lt_of_all_lt {xs : CNF} {p : KI hE H (ULift.{u} ℕ)}
    (hp : (kiS hE H (ULift.{u} ℕ)).Ind p) (hxs : ∀ x ∈ xs, atomVal hE H x < p) :
    cnfVal hE H xs < p := by
  induction xs with
  | nil => exact hp.1
  | cons x xs ih =>
    unfold cnfVal
    rw [List.map_cons, (kiS hE H _).isum_cons]
    exact hp.2 _ (hxs x (List.mem_cons_self ..)) _ (ih fun u hu => hxs u (List.mem_cons_of_mem x hu))

theorem atomLe_trans {a b c : ℕ × ℕ} (h1 : atomLe a b = true) (h2 : atomLe b c = true) :
    atomLe a c = true := by
  simp only [atomLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  omega

theorem descCNF_split {xs : CNF} (hxs : DescCNF xs) (y : ℕ × ℕ) :
    xs = xs.filter (fun x => atomLe y x) ++ xs.filter (fun x => !atomLe y x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [DescCNF, List.pairwise_cons] at hxs
    by_cases hy : atomLe y x = true
    · simp only [List.filter_cons, hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      congr 1
      exact ih hxs.2
    · have hlt : atomLe y x = false := Bool.eq_false_iff.mpr hy
      have hall_f : ∀ u ∈ xs, atomLe y u = false := fun u hu => by
        by_contra h
        have h1 : atomLe y u = true := Bool.not_eq_false _ |>.mp h
        have h2 : atomLe u x = true := hxs.1 u hu
        exact hy (atomLe_trans h1 h2)
      have hf1 : xs.filter (fun u => atomLe y u) = [] :=
        List.filter_eq_nil_iff.mpr fun u hu => by simp [hall_f u hu]
      have hf2 : xs.filter (fun u => !atomLe y u) = xs :=
        List.filter_eq_self.mpr fun u hu => by simp [hall_f u hu]
      simp [hlt, hf1, hf2]

theorem descCNF_add {xs ys : CNF} (hxs : DescCNF xs) (hys : DescCNF ys) :
    DescCNF (cnfAdd xs ys) := by
  cases ys with
  | nil => exact hxs
  | cons y ys =>
    unfold cnfAdd DescCNF
    rw [List.pairwise_append]
    refine ⟨hxs.filter _, hys, fun a ha b hb => ?_⟩
    have hay : atomLe y a = true := (List.mem_filter.mp ha).2
    have hby : atomLe b y = true := by
      rcases List.mem_cons.mp hb with rfl | hbm
      · simp [atomLe]
      · exact (List.pairwise_cons.mp hys).1 b hbm
    exact atomLe_trans hby hay

theorem cnfVal_add {xs ys : CNF} (hxs : DescCNF xs) :
    cnfVal hE H (cnfAdd xs ys) = kadd hE H (cnfVal hE H xs) (cnfVal hE H ys) := by
  cases ys with
  | nil =>
    change cnfVal hE H xs = (kiS hE H _).add (cnfVal hE H xs) (kiS hE H _).z
    exact ((kiS hE H _).add_z _).symm
  | cons y ys =>
    have hsplit := descCNF_split hxs y
    let hi := xs.filter (fun x => atomLe y x)
    let lo := xs.filter (fun x => !atomLe y x)
    have hlo_lt : cnfVal hE H lo < atomVal hE H y := by
      refine cnfVal_lt_of_all_lt hE H (atomVal_ind hE H y) fun u hu => ?_
      have hnf : atomLe y u = false := by simpa [lo] using (List.mem_filter.mp hu).2
      exact not_le.mp fun hle => by rw [(atomVal_le_iff hE H y u).mp hle] at hnf; cases hnf
    have habs : (kiS hE H _).add (cnfVal hE H lo) (atomVal hE H y) = atomVal hE H y :=
      (kiS hE H _).absorb (atomVal hE H y) (cnfVal hE H lo) (atomVal_ind hE H y) hlo_lt
    unfold cnfAdd cnfVal
    conv_rhs => rw [hsplit]
    simp only [List.map_append, List.map_cons, (kiS hE H _).isum_append, (kiS hE H _).isum_cons]
    change (kiS hE H _).add ((kiS hE H _).isum (hi.map (atomVal hE H)))
        ((kiS hE H _).add (atomVal hE H y) ((kiS hE H _).isum (ys.map (atomVal hE H)))) =
      (kiS hE H _).add
        ((kiS hE H _).add ((kiS hE H _).isum (hi.map (atomVal hE H)))
          ((kiS hE H _).isum (lo.map (atomVal hE H))))
        ((kiS hE H _).add (atomVal hE H y) ((kiS hE H _).isum (ys.map (atomVal hE H))))
    rw [(kiS hE H _).assoc, ← (kiS hE H _).assoc (cnfVal hE H lo), habs]

theorem cnfVal_mulOm {xs : CNF} (hxs : DescCNF xs) :
    cnfVal hE H (cnfMulOm xs) =
      if cnfVal hE H xs = kz hE H (ULift.{u} ℕ) then kz hE H (ULift.{u} ℕ)
      else knx hE H (cnfVal hE H xs) := by
  cases xs with
  | nil =>
    have hz : cnfVal hE H [] = kz hE H (ULift.{u} ℕ) := (kiS hE H _).isum_nil
    rw [cnfMulOm, hz, if_pos rfl]
  | cons a xs =>
    rcases a with ⟨b, e⟩
    have hpos : kz hE H (ULift.{u} ℕ) < cnfVal hE H ((b, e) :: xs) := by
      have h1 : kz hE H (ULift.{u} ℕ) < atomVal hE H (b, e) := (atomVal_ind hE H (b, e)).1
      have h2 : atomVal hE H (b, e) ≤ cnfVal hE H ((b, e) :: xs) := (kiS hE H _).le_add _ _
      exact h1.trans_le h2
    rw [if_neg hpos.ne']
    have hnext : atomVal hE H (b, e + 1) = knx hE H (atomVal hE H (b, e)) := by
      cases b <;> (unfold atomVal; dsimp; rw [Function.iterate_succ_apply'])
    have hres : cnfVal hE H (cnfMulOm ((b, e) :: xs)) = knx hE H (atomVal hE H (b, e)) := by
      simp only [cnfMulOm, cnfVal, List.map_singleton, (kiS hE H _).isum_one, hnext]
    rw [hres]
    have hlt_knx : cnfVal hE H ((b, e) :: xs) < knx hE H (atomVal hE H (b, e)) := by
      refine cnfVal_lt_of_all_lt hE H (knx_spec hE H _).2.1 fun u hu => ?_
      rcases List.mem_cons.mp hu with rfl | hum
      · exact (knx_spec hE H _).1
      · have hle := (atomVal_le_iff hE H u (b, e)).mpr ((List.pairwise_cons.mp hxs).1 u hum)
        exact hle.trans_lt (knx_spec hE H _).1
    obtain ⟨hn1, hn2, hn3⟩ := knx_spec hE H (cnfVal hE H ((b, e) :: xs))
    have hge : knx hE H (atomVal hE H (b, e)) ≤ knx hE H (cnfVal hE H ((b, e) :: xs)) :=
      (knx_spec hE H _).2.2 _ (((kiS hE H _).le_add _ _).trans_lt hn1) hn2
    have hle : knx hE H (cnfVal hE H ((b, e) :: xs)) ≤ knx hE H (atomVal hE H (b, e)) :=
      hn3 _ hlt_knx (knx_spec hE H _).2.1
    exact le_antisymm hge hle

theorem cnfVal_le_iff {xs ys : CNF} (hxs : DescCNF xs) (hys : DescCNF ys) :
    cnfLe (xs, ys) = true ↔ cnfVal hE H xs ≤ cnfVal hE H ys := by
  induction xs generalizing ys with
  | nil => unfold cnfLe; exact iff_of_true rfl ((kiS hE H _).zle _)
  | cons x xs ih =>
    cases ys with
    | nil =>
      unfold cnfLe
      have hpos : kz hE H (ULift.{u} ℕ) < cnfVal hE H (x :: xs) :=
        (atomVal_ind hE H x).1.trans_le ((kiS hE H _).le_add _ _)
      exact iff_of_false Bool.false_ne_true (not_le.mpr hpos)
    | cons y ys =>
      rw [DescCNF, List.pairwise_cons] at hxs hys
      unfold cnfLe
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl, ih hxs.2 hys.2]
        unfold cnfVal
        simp only [List.map_cons, (kiS hE H _).isum_cons]
        constructor
        · exact (kiS hE H _).right_le _
        · intro hle
          exact not_lt.mp fun hlt => not_le.mpr ((kiS hE H _).lt_right _ _ _ hlt) hle
      · rw [if_neg hxy]
        have hlt_x : cnfVal hE H (x :: xs) < atomVal hE H y → cnfVal hE H (x :: xs) ≤ cnfVal hE H (y :: ys) :=
          fun h => (h.trans_le ((kiS hE H _).le_add _ _)).le
        have hlt_y : cnfVal hE H (y :: ys) < atomVal hE H x → ¬ cnfVal hE H (x :: xs) ≤ cnfVal hE H (y :: ys) :=
          fun h => not_le.mpr (h.trans_le ((kiS hE H _).le_add _ _))
        by_cases hlt : atomLt x y = true
        · refine iff_of_true hlt (hlt_x (cnfVal_lt_of_all_lt hE H (atomVal_ind hE H y) fun u hu => ?_))
          rcases List.mem_cons.mp hu with rfl | hum
          · exact (atomVal_lt_iff hE H x y).mpr hlt
          · exact ((atomVal_le_iff hE H u x).mpr (hxs.1 u hum)).trans_lt ((atomVal_lt_iff hE H x y).mpr hlt)
        · have hyx : atomVal hE H y < atomVal hE H x := by
            have hle : atomVal hE H y ≤ atomVal hE H x :=
              not_lt.mp fun h => hlt ((atomVal_lt_iff hE H x y).mp h)
            refine hle.lt_of_ne fun heq => hxy ?_
            have h1 := (atomVal_le_iff hE H x y).mp heq.ge
            have h2 := (atomVal_le_iff hE H y x).mp heq.le
            rcases x with ⟨b₁, e₁⟩; rcases y with ⟨b₂, e₂⟩
            simp only [atomLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
            exact Prod.ext (by omega) (by omega)
          refine iff_of_false hlt (hlt_y (cnfVal_lt_of_all_lt hE H (atomVal_ind hE H x) fun u hu => ?_))
          rcases List.mem_cons.mp hu with rfl | hum
          · exact hyx
          · exact ((atomVal_le_iff hE H u y).mpr (hys.1 u hum)).trans_lt hyx

/-- **Concrete Cases 2 & 3 (`sums-inside` + `x ↦ x·ω`) satisfy `TermComp`**:
therefore the unified theorem gives uniform computable occurrence, `Least ↔ Good`,
`Compare ↔ Good`, `Agree` on `Good`, and recovery on the term hull / named elements. -/
theorem sumOmSys_termComp : TermComp (sumOmSys hE H) := by
  refine termComp_of_nf_inv hE H DescCNF cnfPt cnfStep cnfLe [] (cnfVal hE H)
    cnfPt_comp cnfStep_comp cnfLe_comp
    (fun j => List.pairwise_singleton _ _)
    (fun k args hl hinv => ?_)
    (fun j => by simp [cnfPt, cnfVal, atomVal, (kiS hE H _).isum_one])
    (fun k args hl hinv => ?_)
    (fun a b ha hb => cnfVal_le_iff hE H ha hb)
  · fin_cases k
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
    · match args, hl with
      | [xs, ys], _ =>
        exact descCNF_add (hinv xs (by simp)) (hinv ys (by simp))
    · match args, hl with
      | [xs], _ =>
        cases xs with
        | nil => exact List.Pairwise.nil
        | cons _ _ => exact List.pairwise_singleton _ _
  · fin_cases k
    · change cnfVal hE H [] = kfun hE H (iioZero_const_mem hE H) _
      rw [kfun_iioZero]; rfl
    · change cnfVal hE H [(0, 0)] = kfun hE H (iioOne_const_mem hE H) _
      rw [kfun_iioOne]; simp [cnfVal, atomVal, (kiS hE H _).isum_one]
    · match args, hl with
      | [xs, ys], _ =>
        change cnfVal hE H (cnfAdd xs ys) = kfun hE H (addFn_mem hE H) _
        rw [kfun_addFn, cnfVal_add hE H (hinv xs (by simp))]; rfl
    · match args, hl with
      | [xs], _ =>
        change cnfVal hE H (cnfMulOm xs) = kfun hE H (mulOmFn_mem hE H) _
        rw [kfun_mulOmFn, cnfVal_mulOm hE H (hinv xs (by simp))]; rfl

/-- **Concrete Case 2 (`sums-inside` alone: `[0, 1, +]`) satisfies `TermComp`**. -/
theorem sumSys_termComp : TermComp (sumSys hE H) := by
  refine termComp_of_nf_inv hE H DescCNF cnfPt cnfStep cnfLe [] (cnfVal hE H)
    cnfPt_comp cnfStep_comp cnfLe_comp
    (fun j => List.pairwise_singleton _ _)
    (fun k args hl hinv => ?_)
    (fun j => by simp [cnfPt, cnfVal, atomVal, (kiS hE H _).isum_one])
    (fun k args hl hinv => ?_)
    (fun a b ha hb => cnfVal_le_iff hE H ha hb)
  · fin_cases k
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
    · match args, hl with
      | [xs, ys], _ =>
        exact descCNF_add (hinv xs (by simp)) (hinv ys (by simp))
  · fin_cases k
    · change cnfVal hE H [] = kfun hE H (iioZero_const_mem hE H) _
      rw [kfun_iioZero]; rfl
    · change cnfVal hE H [(0, 0)] = kfun hE H (iioOne_const_mem hE H) _
      rw [kfun_iioOne]; simp [cnfVal, atomVal, (kiS hE H _).isum_one]
    · match args, hl with
      | [xs, ys], _ =>
        change cnfVal hE H (cnfAdd xs ys) = kfun hE H (addFn_mem hE H) _
        rw [kfun_addFn, cnfVal_add hE H (hinv xs (by simp))]; rfl

end Instances

end LogicUnity.CrossRepo.GeminiMeasTermUnified
