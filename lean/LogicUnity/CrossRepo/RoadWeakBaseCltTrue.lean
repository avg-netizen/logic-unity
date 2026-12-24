import LogicUnity.CrossRepo.RoadWeakBaseCltMin
import LogicUnity.CrossRepo.RoadWeakBaseClosTrue

/-!
# WEAK BASE: in the model ℕ the formalized level is the known one

For the model `standard` (ℕ with all sets) and a linear order X coded by points of ℕ:

* `Dp D P`: the datum D of the model and the pattern P have the same relations. `ax_dp`, `dp_ax`: the data with the list `AxD` correspond to the patterns with `Ax`, one to one.
* `copD_true`, `leaD_true`: copies and least copies are those of `CopN` and `LeaN`; `sdN_true`: the number of seeds is `sdN`.
* `shf_true`: the shift is `Nor.map`.
* `cmp_true`: the comparison `CmpS` is the program `cmpT`.
* `bsig2_std`: BΣ⁰₂ holds in this model.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase
open LogicUnity.CrossRepo.MainMeasCalc (Nm Dec ren)
open LogicUnity.CrossRepo.MainMeasSum (Tm nrm)
open LogicUnity.CrossRepo.MainMeasOt (Nor Norm nor_iff brk)
open LogicUnity.CrossRepo.MainMeasStr (nor nor_self fsN ClN CopN LeaN fs_ext)
open LogicUnity.CrossRepo.MainMeasClax (Fs)
open LogicUnity.CrossRepo.MainMeasPat (Dat)
open LogicUnity.CrossRepo.MainBench (fsD Ax SdP sdN)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The relations on the places below n, as a structure on `Fin n`. -/
def fsR (n : ℕ) (R : RS standard) : Fs n where
  S a b c := R.S a.1 b.1 c.1
  C a := R.C a.1
  O a := R.O a.1
  I a := R.I a.1
  T a b c := R.T a.1 b.1 c.1
  M a := R.M a.1
  X a b := R.X a.1 b.1

theorem agree_fs {n : ℕ} {R Q : RS standard} : Agree (𝔐 := standard) n R Q ↔ fsR n R = fsR n Q := by
  constructor
  · intro S
    refine fs_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · funext i j k; exact propext (S.sum i.1 i.2 j.1 j.2 k.1 k.2)
    · funext i; exact propext (S.closed i.1 i.2)
    · funext i; exact propext (S.one i.1 i.2)
    · funext i; exact propext (S.ind i.1 i.2)
    · funext i j k; exact propext (S.times i.1 i.2 j.1 j.2 k.1 k.2)
    · funext i; exact propext (S.mark i.1 i.2)
    · funext i j; exact propext (S.next i.1 i.2 j.1 j.2)
  · intro e
    have g (P : Fs n → Prop) : P (fsR n R) ↔ P (fsR n Q) := by rw [e]
    exact ⟨fun i hi j hj k hk => g fun F => F.S ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩, fun i hi => g fun F => F.C ⟨i, hi⟩, fun i hi => g fun F => F.O ⟨i, hi⟩, fun i hi => g fun F => F.I ⟨i, hi⟩,
      fun i hi j hj k hk => g fun F => F.T ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩, fun i hi => g fun F => F.M ⟨i, hi⟩, fun i hi j hj => g fun F => F.X ⟨i, hi⟩ ⟨j, hj⟩⟩

/-- **The datum D of the model and the pattern P are the same.** -/
def Dp (D : ℕ) (P : Dat) : Prop := f1 D = P.1 ∧ fsR P.1 (datR (𝔐 := standard) D) = fsD P

section
variable {X : Type} [LinearOrder X] {c : X → ℕ} {D' L : Set ℕ} (C : Cod X c D' L) (inj : Function.Injective c)
include C inj

theorem fs_true {n s : ℕ} {x : Fin n → Nor X} (h : Tp c s x) : fsR n (relT (𝔐 := standard) L s) = fsN x := by
  have B (i : Fin n) := h.2.2 i
  refine fs_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext i j k; exact propext (C.add inj (B i) (B j) (B k))
  · funext i; exact propext (nc_clP (B i))
  · funext i; exact propext (nc_isOne (B i))
  · funext i; exact propext (nc_ind (B i))
  · funext i j k; exact propext (nc_times inj (B i) (B j) (B k))
  · funext i; exact propext (nc_isM (B i))
  · funext i j; exact propext (nc_nxt (B i) (B j))

/-- **Copies.** -/
theorem copD_true {D s : ℕ} {P : Dat} (e : Dp D P) {x : Fin P.1 → Nor X} (h : Tp c s x) : CopD (𝔐 := standard) D' L D s ↔ CopN P x := by
  have e1 : fst (𝔐 := standard) D = P.1 := e.1
  unfold CopD
  rw [e1]
  refine and_congr (C.tup inj h) (agree_fs.trans ?_)
  rw [fs_true C inj h, e.2, eq_comm]

/-- **Least copies.** -/
theorem leaD_true {D s : ℕ} {P : Dat} (e : Dp D P) {x : Fin P.1 → Nor X} (h : Tp c s x) : LeaD (𝔐 := standard) D' L D s ↔ LeaN P x := by
  have e1 : fst (𝔐 := standard) D = P.1 := e.1
  refine and_congr (copD_true C inj e h) ⟨fun H y hy i => ?_, fun H t ht p hp q => ?_⟩
  · obtain ⟨t, ht⟩ := tp_ex c y
    have := H t ((copD_true C inj e ht).mpr hy) i.1 (e1.symm ▸ i.2)
    exact not_lt.mp fun k => this ((C.order inj (ht.2.2 i) (h.2.2 i)).1.mpr k)
  · obtain ⟨y, hy⟩ := C.tup_ex inj (n := P.1) (e1 ▸ ht.1)
    have hp : p < P.1 := e1 ▸ hp
    exact not_lt.mpr (H y ((copD_true C inj e hy).mp ht) ⟨p, hp⟩) ((C.order inj (hy.2.2 ⟨p, hp⟩) (h.2.2 ⟨p, hp⟩)).1.mp q)
end

/-! ### The data and the patterns -/

/-- **Every datum with the list is a pattern.** -/
theorem ax_dp {D : ℕ} (A : AxD (𝔐 := standard) D) : ∃ P, (Ax P ∧ Dp D P) ∧ ∀ Q, Ax Q → Dp D Q → Q = P := by
  obtain ⟨y, h1, h2⟩ := (axD_iff (𝔐 := standard) A.1).mp A.2
  obtain ⟨x, hx⟩ := cod_nat.tup_ex Function.injective_id (n := f1 D) h2.1
  obtain ⟨m, cl⟩ := (pat_true cod_nat Function.injective_id hx).mp h1
  obtain ⟨P, AP, x', hx', r⟩ := (MainMeasStr.rep_nor (Set.range x)).mp ⟨Set.finite_range x, cl⟩
  have e : f1 D = P.1 := by
    have h1 := Set.card_range_of_injective m.injective
    have h2 := Set.card_range_of_injective hx'.1.injective
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1, ← h2]; exact Fintype.card_congr (Equiv.setCongr r.symm)
  obtain ⟨n, l⟩ := P
  change f1 D = n at e
  subst e
  obtain rfl : x' = x := (hx'.1.range_inj m).mp r
  have dp : Dp D (f1 D, l) := by
    refine ⟨rfl, ?_⟩
    rw [← hx'.2, ← fs_true cod_nat Function.injective_id hx]
    exact agree_fs.mp h2.2
  refine ⟨_, ⟨AP, dp⟩, fun Q AQ dq => ?_⟩
  obtain ⟨m', l'⟩ := Q
  obtain rfl : f1 D = m' := dq.1
  exact MainMeasStr.uniq_nor AQ AP ((copD_true cod_nat Function.injective_id dq hx).mp h2) hx' rfl

/-- **Every pattern is a datum with the list.** -/
theorem dp_ax {P : Dat} (A : Ax P) : ∃ D, (AxD (𝔐 := standard) D ∧ Dp D P) ∧ ∀ E, AxD (𝔐 := standard) E → Dp E P → E = D := by
  obtain ⟨x, hx⟩ := (MainMeasStr.occ_nor (X := ℕ) A).mpr (by simp)
  obtain ⟨-, cl⟩ := (MainMeasStr.rep_nor (Set.range x)).mpr ⟨P, A, x, hx, rfl⟩
  obtain ⟨y, hy⟩ := tp_ex id x
  obtain ⟨D, ⟨h1, h2⟩, -⟩ := ax_of_closed (𝔐 := standard) nlt_lin ((pat_true cod_nat Function.injective_id hy).mpr ⟨hx.1, cl⟩)
  have e : f1 D = P.1 := h2.1.len.symm.trans hy.2.1
  have a := agree_fs.mp h2.2
  have dp : Dp D P := ⟨e, by rw [← hx.2, ← fs_true cod_nat Function.injective_id hy]; rw [show fst (𝔐 := standard) D = P.1 from e] at a; exact a⟩
  refine ⟨D, ⟨h1, dp⟩, fun E k1 k2 => ?_⟩
  refine dat_uniq (𝔐 := standard) k1.1 h1.1 (k2.1.trans dp.1.symm) (agree_fs.mpr ?_)
  rw [show fst (𝔐 := standard) E = P.1 from k2.1, k2.2, dp.2]

/-- **The number of seeds.** -/
theorem sdN_true {D : ℕ} {P : Dat} (e : Dp D P) (m : ℕ) : SdN (𝔐 := standard) D m ↔ m = sdN P := by
  have e1 : fst (𝔐 := standard) D = P.1 := e.1
  have key (m : ℕ) (h : SdN (𝔐 := standard) D m) : m = sdN P := by
    obtain ⟨p, hp⟩ := h
    have g (F : Fs P.1 → Prop) : F (fsR P.1 (datR (𝔐 := standard) D)) ↔ F (fsD P) := by rw [e.2]
    have sd (q : Fin P.1) : Sdp (𝔐 := standard) (datR D) q.1 ↔ SdP P q := and_congr (g fun F => F.C q) (and_congr (g fun F => F.I q) Iff.rfl)
    have pl (i : Fin m) : en p i.1 < P.1 ∧ Sdp (𝔐 := standard) (datR D) (en p i.1) := e1 ▸ (hp.iff _).mp ⟨i.1, i.2, rfl⟩
    let f (i : Fin m) : {q : Fin P.1 // SdP P q} := ⟨⟨en p i.1, (pl i).1⟩, (sd _).mp (pl i).2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i j h
        have h : en p i.1 = en p j.1 := congrArg (fun z => z.1.1) h
        exact Fin.ext ((hp.1.eq_iff (𝔐 := standard) nlt_lin i.2 j.2).mp h)
      · rintro ⟨⟨q, hq⟩, h⟩
        obtain ⟨i, hi, h'⟩ := (hp.iff q).mpr ⟨e1.symm ▸ hq, (sd ⟨q, hq⟩).mpr h⟩
        exact ⟨⟨i, hi⟩, Subtype.ext (Fin.ext h')⟩
    have := Fintype.card_of_bijective hf
    rwa [Fintype.card_fin] at this
  refine ⟨key m, ?_⟩
  rintro rfl
  obtain ⟨m, h, -⟩ := sdN_ex (𝔐 := standard) D
  exact key m h ▸ h

/-! ### The shift -/

theorem map_list {X Y : Type} [LinearOrder X] [LinearOrder Y] {σ : X → Y} (hσ : StrictMono σ) (M : Nor X) : (MainMeasStr.Nor.map σ M).1 = M.1.map (ren σ) := MainMeasStr.nrm_shf hσ (nor_self M)

/-- **The shift of codes is the shift of names.** -/
theorem shf_true {X Y : Type} [LinearOrder X] [LinearOrder Y] {c : X → ℕ} {d : Y → ℕ} {D₁ L₁ D₂ L₂ F : Set ℕ} (C : Cod X c D₁ L₁) (E : Cod Y d D₂ L₂) (jnj : Function.Injective d) (s : IsFun (𝔐 := standard) F)
    {σ : X → Y} (hσ : StrictMono σ) (h : ∀ x, s.val (c x) = d (σ x)) {u v : ℕ} {M : Nor X} {N : Nor Y} (hu : Nc c u M) (hv : Nc d v N) : Shf (𝔐 := standard) D₁ s u v ↔ N = MainMeasStr.Nor.map σ M := by
  have I : Inc (𝔐 := standard) D₁ L₁ D₂ L₂ s := by
    refine ⟨fun a ha => ?_, fun a ha b hb q => ?_⟩
    · obtain ⟨x, rfl⟩ := (C.dom a).mp ha; exact (E.dom _).mpr ⟨σ x, (h x).symm⟩
    · obtain ⟨x, rfl⟩ := (C.dom a).mp ha; obtain ⟨y, rfl⟩ := (C.dom b).mp hb
      rw [h, h]; exact (E.lt _ _).mpr (hσ ((C.lt _ _).mp q))
  -- the code of the shifted name is a shift
  have key {w : ℕ} (hw : Nc d w (MainMeasStr.Nor.map σ M)) : Shf (𝔐 := standard) D₁ s u w := by
    have le : (M.1.map brk).length = ((MainMeasStr.Nor.map σ M).1.map brk).length := by rw [map_list hσ]; simp
    refine ⟨hu.1, hw.1, hu.2.1.trans (le.trans hw.2.1.symm), fun i hi => ?_⟩
    have i1 : (show ℕ from i) < (M.1.map brk).length := hu.2.1 ▸ hi
    have T := hu.2.2 i i1
    have T' := hw.2.2 i (le ▸ i1)
    have e : ((MainMeasStr.Nor.map σ M).1.map brk)[(show ℕ from i)]'(le ▸ i1) = brk (ren σ (M.1[(show ℕ from i)]'(by simpa using i1))) := by simp only [map_list hσ, List.getElem_map]
    rw [e] at T'
    rw [List.getElem_map] at T
    generalize M.1[(show ℕ from i)]'(by simpa using i1) = t at T T'
    refine ⟨T.1, T'.1, ?_, T.2.2.1, T'.2.2.1, T.2.2.2.1.trans T'.2.2.2.1.symm, fun j hj => ?_⟩
    · rcases T.2.1 with ⟨p, p'⟩ | ⟨x, p, p'⟩
      · refine .inl ⟨p', T'.none.mpr ?_⟩
        change t.1.map σ = none
        rw [show t.1 = none from p]; rfl
      · refine .inr ⟨c x, (p' ▸ Nat.lt_succ_self _ : c x < f1 (en u i)), ?_⟩
        rcases T'.2.1 with ⟨r, -⟩ | ⟨y, r, r'⟩
        · have r : t.1.map σ = none := r
          rw [show t.1 = some x from p] at r; exact absurd r (Option.some_ne_none _)
        · have r : t.1.map σ = some y := r
          rw [show t.1 = some x from p] at r
          obtain rfl : σ x = y := Option.some.inj r
          exact ⟨d (σ x), (r' ▸ Nat.lt_succ_self _ : d (σ x) < f1 (en w i)), p', r', (C.dom _).mpr ⟨x, rfl⟩, h x⟩
    · have j1 : (show ℕ from j) < t.2.length := T.2.2.2.1 ▸ hj
      exact (T.2.2.2.2 j j1).trans (T'.2.2.2.2 j j1).symm
  obtain ⟨w, hw⟩ := nc_ex d (MainMeasStr.Nor.map σ M)
  constructor
  · intro q
    have := shf_uniq (𝔐 := standard) C.lin E.lin I q (key hw)
    subst this
    exact ((E.order jnj hv hw).2).mp rfl
  · rintro rfl; exact key hv

/-! ### The comparison -/

/-- **The comparison of the model ℕ is the program `cmpT`.** -/
theorem cmp_true {D E : ℕ} {P Q : Dat} (A : AxD (𝔐 := standard) D) (B : AxD (𝔐 := standard) E) (AP : Ax P) (AQ : Ax Q) (e : Dp D P) (e' : Dp E Q) (i : Fin P.1) (j : Fin Q.1) :
    pr (pr D i.1) (pr E j.1) ∈ CmpS standard ↔ MainMeasStr.cmpT ((P, i.1), (Q, j.1)) = true := by
  obtain ⟨x, hx⟩ := can_ex (𝔐 := standard) A
  obtain ⟨y, hy⟩ := can_ex (𝔐 := standard) B
  have lx := can_least (𝔐 := standard) A hx
  have ly := can_least (𝔐 := standard) B hy
  obtain ⟨u, hu⟩ := cod_nat.tup_ex Function.injective_id (n := P.1) (show Tup (𝔐 := standard) _ _ P.1 x from e.1 ▸ lx.1.1)
  obtain ⟨v, hv⟩ := cod_nat.tup_ex Function.injective_id (n := Q.1) (show Tup (𝔐 := standard) _ _ Q.1 y from e'.1 ▸ ly.1.1)
  have h1 := cmp_names (𝔐 := standard) nlt_lin A B lx ly (i := i.1) (j := j.1) (show _ < fst (𝔐 := standard) D from (show fst (𝔐 := standard) D = P.1 from e.1).symm ▸ i.2) (show _ < fst (𝔐 := standard) E from (show fst (𝔐 := standard) E = Q.1 from e'.1).symm ▸ j.2)
  have h2 := MainMeasStr.cmp_nor_good good_nat AP AQ ((leaD_true cod_nat Function.injective_id e hu).mp lx) ((leaD_true cod_nat Function.injective_id e' hv).mp ly) i j
  rw [h2]
  refine h1.trans ?_
  rw [← not_lt]
  exact not_congr (cod_nat.order Function.injective_id (hv.2.2 j) (hu.2.2 i)).1
where
  good_nat : MainMeasStr.Good ℕ := MainMeasStr.good_wf

/-- BΣ⁰₂ holds in this model. -/
theorem bsig2_std : BSig2 standard := by
  intro R _ a t
  have t (x : ℕ) (hx : x < a) : ∃ y : ℕ, ∃ z, ∀ w, R x y z w := t x hx
  choose f hf using t
  let g (x : ℕ) : ℕ := if h : x < a then f x h else 0
  refine ⟨((Finset.range a).sup g + 1 : ℕ), fun x hx => ⟨f x hx, ?_, hf x hx⟩⟩
  have := Finset.le_sup (f := g) (Finset.mem_range.mpr (show (show ℕ from x) < a from hx))
  have e : g x = f x hx := dif_pos hx
  exact Nat.lt_succ_of_le (e ▸ this)

end LogicUnity.CrossRepo.WeakBase.Std
