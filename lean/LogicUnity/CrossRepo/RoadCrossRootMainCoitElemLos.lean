import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageMaps

/-!
# Łoś's theorem for all formulas

M = (L_δ[V], ∈, V), M_I = the iterate of M along I. Its elements are classes of functions that are elements of M.

`Unif I`: if for almost all s there is a y in M with φ(F(s), y), then a function G in M gives such a y for almost all s. (F is a tuple of functions in M,
φ is any formula in ∈ and V.) `los_all_iff`: **`Unif I` is equivalent to Łoś's theorem for all formulas along I.** So this is the exact condition.

`map_elem`: under it the maps M_I → M_J are elementary for all formulas. `cst_elem`: M → M_I. `pi_elem`: the maps N_a → N_b between the
well-founded stages.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section Iso
variable {X : Type v} {Y : Type w} {E : X → X → Prop} {P : X → Prop} {E' : Y → Y → Prop} {P' : Y → Prop}

/-- A bijection that keeps ∈ and V keeps the truth of all formulas. -/
theorem tr_equiv (e : X ≃ Y) (h : ∀ x y, E x y ↔ E' (e x) (e y)) (k : ∀ x, P x ↔ P' (e x)) :
    ∀ (n : ℕ) (φ : F n) (v : Fin n → X), Tr E P φ v ↔ Tr E' P' φ (e ∘ v) := by
  refine Rel.formula_ind (fun n v => Iff.rfl) (fun n i j v => ?_) (fun n i j v => ?_) (fun n i v => ?_) (fun n φ ψ a b v => ?_) fun n φ a v => ?_
  · rw [tr_eq, tr_eq]; exact e.injective.eq_iff.symm
  · rw [tr_mem, tr_mem]; exact h _ _
  · rw [tr_big, tr_big]; exact k _
  · rw [tr_imp, tr_imp]; exact imp_congr (a v) (b v)
  · rw [tr_all, tr_all]
    refine e.forall_congr fun y => (a _).trans (iff_of_eq (congrArg _ ?_))
    exact Fin.comp_snoc _ _ _

end Iso

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

section Los
variable (I : Type u) [LinearOrder I]

/-- Truth in M. -/
abbrev TrM (A : Type u) [LinearOrder A] [WellFoundedLT A] (V : Set ZFSet.{u}) {n : ℕ} (φ : F n) (v : Fin n → Lev V (typeLT A)) : Prop :=
  In' V (Lev V (typeLT A)) φ v
/-- Truth in M_I. -/
abbrev TrI {n : ℕ} (φ : F n) (x : Fin n → SIter hE H I) : Prop := Tr (SIter.mem hE H I) (SIter.big hE H I) φ x

variable {I}

/-- The values of a function in M are in M. -/
theorem sname_into (F : SName c V I) (s : I → Iio c) : F.1 s ∈ Lev V (typeLT A) := by
  obtain ⟨n, f, a, hf, e⟩ := F.2
  rw [e]; exact hf.into _

/-- The value at s as an element of M. -/
def vat (F : SName c V I) (s : I → Iio c) : Lev V (typeLT A) := ⟨F.1 s, sname_into F s⟩

variable (I) in
/-- **Łoś's theorem along I for all formulas.** -/
def LosAll : Prop := ∀ (n : ℕ) (φ : F n) (F : Fin n → SName c V I),
  TrI hE H I φ (fun i => SIter.cl hE H (F i)) ↔ Lg hE H I {s | TrM A V φ fun i => vat (F i) s}

variable (I) in
/-- **Witnesses can be chosen by a function in M**, almost everywhere. -/
def Unif : Prop := ∀ (n : ℕ) (φ : F (n+1)) (F : Fin n → SName c V I),
  Lg hE H I {s | ∃ y, TrM A V φ (Fin.snoc (fun i => vat (F i) s) y)} →
    ∃ G : SName c V I, Lg hE H I {s | TrM A V φ (Fin.snoc (fun i => vat (F i) s) ((vat G s)))}

theorem snoc_cl {n : ℕ} (F : Fin n → SName c V I) (G : SName c V I) :
    (Fin.snoc (fun i => SIter.cl hE H (F i)) (SIter.cl hE H G) : Fin (n+1) → SIter hE H I) =
      fun i => SIter.cl hE H ((Fin.snoc F G : Fin (n+1) → SName c V I) i) := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

theorem snoc_at {n : ℕ} (F : Fin n → SName c V I) (G : SName c V I) (s : I → Iio c) :
    (fun i => vat ((Fin.snoc F G : Fin (n+1) → SName c V I) i) s) = (Fin.snoc (fun i => vat (F i) s) ((vat G s)) : Fin (n+1) → Lev V (typeLT A)) := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

theorem tr_ex_all {X : Type v} (E : X → X → Prop) (P : X → Prop) {n : ℕ} (φ : F (n+1)) (v : Fin n → X) :
    Tr E P (ex' fun _ => φ) v ↔ ∃ y, Tr E P φ (Fin.snoc v y) := tr_ex E P v fun _ => φ

/-- The constant function. -/
def cname (x : Lev V (typeLT A)) : SName c V I := ⟨fun _ => x.1, 0, fun _ => x.1, Fin.elim0, sfun_const₀ hE x.2, rfl⟩

include hE H in
/-- The empty set and κ are two elements of M. -/
theorem two_elements : ∃ x y : Lev V (typeLT A), x ≠ y := by
  have h0 := (ord_mem (V := V) (typeLT A) 0).mpr (pos_type c)
  refine ⟨⟨_, h0⟩, ⟨(place c).toZFSet, lev_kap (c := c) hE⟩, fun e => ?_⟩
  have e := Ordinal.toZFSet_injective (congrArg Subtype.val e)
  have M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  obtain ⟨x⟩ := Filter.nonempty_of_neBot M.D
  have : place x.1 < place c := place_lt.mpr x.2
  rw [← e] at this
  exact not_lt_zero this

variable {hE H} in
/-- **Under `Unif` the truth sets of all formulas are decided.** -/
theorem Unif.dich (U : Unif hE H I) {n : ℕ} (φ : F n) (F : Fin n → SName c V I) :
    Lg hE H I {s | TrM A V φ fun i => vat (F i) s} ∨ Lg hE H I {s | ¬ TrM A V φ fun i => vat (F i) s} := by
  classical
  obtain ⟨a, b, ab⟩ := two_elements hE H
  let F' : Fin (n+2) → SName c V I := Fin.snoc (Fin.snoc F (cname hE a) : Fin (n+1) → SName c V I) (cname hE b)
  let φ' : Rel.F (n+2+1) := Rel.sub φ fun i => i.castSucc.castSucc.castSucc
  let χ : Rel.F (n+2+1) :=
    and' (imp' φ' (eq' (Fin.last _) (Fin.last n).castSucc.castSucc)) (imp' (not' φ') (eq' (Fin.last _) (Fin.last (n+1)).castSucc))
  have key (s) (y) : TrM A V χ (Fin.snoc (fun i => vat (F' i) s) y) ↔
      (TrM A V φ (fun i => vat (F i) s) → y = a) ∧ (¬ TrM A V φ (fun i => vat (F i) s) → y = b) := by
    have e1 : TrM A V φ' (Fin.snoc (fun i => vat (F' i) s) y) ↔ TrM A V φ fun i => vat (F i) s := by
      refine (tr_sub _ _ _ _ _).trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
      simp only [Function.comp_apply, Fin.snoc_castSucc, F']
    have e2 : (Fin.snoc (fun i => vat (F' i) s) y : Fin (n+2+1) → Lev V (typeLT A)) (Fin.last n).castSucc.castSucc = a := by
      simp only [Fin.snoc_castSucc, Fin.snoc_last, F']; rfl
    have e3 : (Fin.snoc (fun i => vat (F' i) s) y : Fin (n+2+1) → Lev V (typeLT A)) (Fin.last (n+1)).castSucc = b := by
      simp only [Fin.snoc_castSucc, Fin.snoc_last, F']; rfl
    simp only [χ, TrM, In', tr_and, tr_imp, tr_not, tr_eq, Fin.snoc_last]
    simp only [TrM, In'] at e1
    rw [e1, e2, e3]
  obtain ⟨G, hG⟩ := U _ χ F' (ae_of_forall _ fun s => by
    by_cases h : TrM A V φ fun i => vat (F i) s
    · exact ⟨a, (key s a).mpr ⟨fun _ => rfl, fun k => absurd h k⟩⟩
    · exact ⟨b, (key s b).mpr ⟨fun k => absurd k h, fun _ => rfl⟩⟩)
  have t := fm_tame hE H (.eq 0 1 : Fm 2) ![G, cname hE a]
  rcases Measured.dich _ t with h | h
  · refine .inl (AE.mono (AE.inter hG h) fun s hs => ?_)
    by_contra k
    have h1 : (vat G s) = b := ((key s _).mp hs.1).2 k
    have h2 : (vat G s) = a := Subtype.ext hs.2
    exact ab (h2.symm.trans h1)
  · refine .inr (AE.mono (AE.inter hG h) fun s hs k => ?_)
    have h1 : (vat G s) = a := ((key s _).mp hs.1).1 k
    exact hs.2 (congrArg Subtype.val h1)

/-- **The exact condition.** Łoś's theorem for all formulas along I holds iff witnesses can be chosen almost everywhere by functions in M. -/
theorem los_all_iff : LosAll hE H I ↔ Unif hE H I := by
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  constructor
  · intro L n φ F h
    have h1 : TrI hE H I (ex' fun _ => φ) (fun i => SIter.cl hE H (F i)) :=
      (L _ _ F).mpr (AE.mono h fun s hs => (tr_ex_all _ _ φ _).mpr hs)
    obtain ⟨y, hy⟩ := (tr_ex_all _ _ φ _).mp h1
    obtain ⟨G, rfl⟩ := exists_cl hE H y
    refine ⟨G, ?_⟩
    rw [snoc_cl] at hy
    have := (L _ φ _).mp hy
    simp only [snoc_at] at this
    exact this
  · intro U
    refine Rel.formula_ind (fun n F => ?_) (fun n i j F => ?_) (fun n i j F => Iff.rfl) (fun n i F => Iff.rfl) (fun n φ ψ h h' F => ?_) fun n φ h F => ?_
    · exact ⟨fun k => k.elim, fun k => by obtain ⟨s, hs⟩ := M.ae_ne k; exact hs⟩
    · exact (cl_eq hE H).trans (iff_of_eq (congrArg _ (Set.ext fun s => (Subtype.ext_iff (a1 := vat (F i) s) (a2 := vat (F j) s)).symm)))
    · refine (tr_imp _ _ _ _ _).trans ((imp_congr (h F) (h' F)).trans ⟨fun k => ?_, fun k l => AE.mono (AE.inter k l) fun s hs => (tr_imp _ _ _ _ _).mp hs.1 hs.2⟩)
      rcases U.dich φ F with l | l
      · exact AE.mono (k l) fun s hs => (tr_imp _ _ _ _ _).mpr fun _ => hs
      · exact AE.mono l fun s hs => (tr_imp _ _ _ _ _).mpr fun l => absurd l hs
    · have step (G : SName c V I) : TrI hE H I φ (Fin.snoc (fun i => SIter.cl hE H (F i)) (SIter.cl hE H G)) ↔
          Lg hE H I {s | TrM A V φ (Fin.snoc (fun i => vat (F i) s) ((vat G s)))} := by
        rw [snoc_cl]
        refine (h _).trans ?_
        simp only [snoc_at]
      refine (tr_all _ _ _ _).trans ⟨fun k => ?_, fun k y => ?_⟩
      · refine (U.dich (all' fun _ => φ) F).resolve_right fun l => ?_
        obtain ⟨G, hG⟩ := U _ (not' φ) F (AE.mono l fun s hs => by
          by_contra k
          refine hs ((tr_all _ _ _ _).mpr fun y => ?_)
          by_contra k'
          exact k ⟨y, (tr_not _ _ _ _).mpr k'⟩)
        obtain ⟨s, h1, h2⟩ := M.ae_ne (AE.inter ((step G).mp (k _)) hG)
        exact (tr_not _ _ _ _).mp h2 h1
      · obtain ⟨G, rfl⟩ := exists_cl hE H y
        exact (step G).mpr (AE.mono k fun s hs => (tr_all _ _ _ _).mp hs _)

end Los

/-! ### The maps -/

section Maps
variable {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)

/-- **The maps M_I → M_J are elementary for all formulas in ∈ and V.** -/
theorem map_elem (hI : Unif hE H I) (hJ : Unif hE H J) {n : ℕ} (φ : F n) (x : Fin n → SIter hE H I) :
    TrI hE H J φ (fun i => SIter.map hE H hσ (x i)) ↔ TrI hE H I φ x := by
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  choose F hF using fun i => exists_cl hE H (x i)
  obtain rfl : (fun i => SIter.cl hE H (F i)) = x := funext hF
  refine ((los_all_iff hE H).mpr hJ n φ fun i => sname σ (F i)).trans (Iff.trans ⟨fun k => ?_, fun k => M.ae_map hσ (T := {s | TrM A V φ fun i => vat (F i) s}) k⟩ ((los_all_iff hE H).mpr hI n φ F).symm)
  refine (hI.dich φ F).resolve_right fun l => ?_
  obtain ⟨s, h1, h2⟩ := M.ae_ne (AE.inter k (M.ae_map hσ l))
  exact h2 h1

/-- **M → M_I is elementary for all formulas in ∈ and V.** -/
theorem cst_elem (hI : Unif hE H I) {n : ℕ} (φ : F n) (x : Fin n → Lev V (typeLT A)) :
    TrI hE H I φ (fun i => SIter.cst hE H I (x i)) ↔ TrM A V φ x :=
  ((los_all_iff hE H).mpr hI n φ fun i => cname hE (x i)).trans (lg_const hE H I (TrM A V φ x))

end Maps

/-! ### Finitely many coordinates are enough -/

section Finite

/-- A set of finite tuples is large if its preimage is. No set need be in the structure. -/
theorem ae_unmap {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) {I J : Type u} [LinearOrder I] [LinearOrder J] [Fintype I] {σ : I → J} (hσ : StrictMono σ)
    {T : Set (I → Ω)} (h : M.ae {s : J → Ω | s ∘ σ ∈ T}) : M.ae T := by
  classical
  obtain ⟨w⟩ := Filter.nonempty_of_neBot M.D
  have el : MixedIter.srt (Finset.univ.image σ) = (MixedIter.srt Finset.univ).map σ := by
    refine (MixedIter.srt_unique ?_ fun j => ?_).symm
    · exact List.pairwise_map.mpr ((MixedIter.srt_pairwise _).imp fun l => hσ l)
    · simp [MixedIter.mem_srt]
  have map : ∀ (L : List I) (b : J → Ω), Q (fun _ => M.D) (L.map σ) {s | s ∘ σ ∈ T} b ↔ Q (fun _ => M.D) L T (b ∘ σ) := by
    intro L
    induction L with
    | nil => exact fun _ => Iff.rfl
    | cons i L ih =>
      intro b
      refine iff_of_eq (congrArg (· ∈ M.D) (Set.ext fun x => ?_))
      have e : Function.update b (σ i) x ∘ σ = Function.update (b ∘ σ) i x := Function.update_comp_eq_of_injective b hσ.injective i x
      change Q (fun _ => M.D) (L.map σ) {s | s ∘ σ ∈ T} (Function.update b (σ i) x) ↔ Q (fun _ => M.D) L T (Function.update (b ∘ σ) i x)
      rw [← e]
      exact ih _
  have hS : MixedIter.Sup (Finset.univ.image σ) {s : J → Ω | s ∘ σ ∈ T} := by
    intro s s' a hs
    have : s ∘ σ = s' ∘ σ := funext fun i => a _ (Finset.mem_image_of_mem σ (Finset.mem_univ i))
    change s' ∘ σ ∈ T
    rw [← this]; exact hs
  refine ae_of_sup (F := Finset.univ) (fun s s' a hs => ?_) fun b => ?_
  · rwa [show s' = s from funext fun i => (a i (Finset.mem_univ i)).symm]
  · have := h.at hS (Function.extend σ b fun _ => w)
    rw [el, map, Function.extend_comp hσ.injective] at this
    exact this

/-- **It is enough to choose witnesses for functions of finitely many ordinals below κ.** -/
theorem unif_of_fin (U : ∀ n : ℕ, Unif hE H (ULift.{u} (Fin n))) (I : Type u) [LinearOrder I] : Unif hE H I := by
  classical
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) m
  intro n φ F h
  obtain ⟨k, a, f, hf, e⟩ := sname_common hV hE m (fun i => (F i).1) fun i => (F i).2
  let K := Finset.univ.image a
  let b := K.orderEmbOfFin rfl
  have ex (i : Fin k) : ∃ j, b j = a i := by
    have : a i ∈ range b := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
    exact this
  choose r hr using ex
  let σ : ULift.{u} (Fin K.card) → I := fun j => b j.down
  have hσ : StrictMono σ := fun x y l => b.strictMono l
  let F' (i : Fin n) : SName c V (ULift.{u} (Fin K.card)) := ⟨fun t => f i (t ∘ fun l => ⟨r l⟩), k, f i, fun l => ⟨r l⟩, hf i, rfl⟩
  have eF (s : I → Iio c) (i) : vat (F i) s = vat (F' i) (s ∘ σ) := Subtype.ext (by
    change (F i).1 s = f i ((s ∘ σ) ∘ fun l => ⟨r l⟩)
    rw [congrFun (e i) s]
    exact congrArg (f i) (funext fun l => congrArg s (hr l).symm))
  obtain ⟨G, hG⟩ := U K.card n φ F' (ae_unmap M hσ (AE.mono h fun s hs => by
    change ∃ y, TrM A V φ (Fin.snoc (fun i => vat (F' i) (s ∘ σ)) y)
    simp only [← eF]; exact hs))
  refine ⟨sname σ G, AE.mono (M.ae_map hσ hG) fun s hs => ?_⟩
  have hs : TrM A V φ (Fin.snoc (fun i => vat (F' i) (s ∘ σ)) (vat G (s ∘ σ))) := hs
  simp only [← eF] at hs; exact hs

end Finite

/-! ### The stages -/

section Stages
variable {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))]

/-- **The maps N_a → N_b between the well-founded stages are elementary for all formulas in ∈ and V.** -/
theorem pi_elem {a b : W} (h : a ≤ b) (ha : Unif hE H (Iio a)) (hb : Unif hE H (Iio b)) {n : ℕ} (φ : F n) (x : Fin n → Lev (vv hE H a) (dl hE H a)) :
    In' (vv hE H b) (Lev (vv hE H b) (dl hE H b)) φ (fun i => pi hE H h (x i)) ↔ In' (vv hE H a) (Lev (vv hE H a) (dl hE H a)) φ x := by
  choose y hy using fun i => exists_col hE H (x i)
  obtain rfl : (fun i => (col hE H (Iio a)).e (y i)) = x := funext hy
  simp only [pi_col]
  have key (d : W) (z : Fin n → SIter hE H (Iio d)) : TrI hE H (Iio d) φ z ↔
      In' (vv hE H d) (Lev (vv hE H d) (dl hE H d)) φ fun i => (col hE H (Iio d)).e (z i) :=
    tr_equiv (col hE H (Iio d)).e (col hE H (Iio d)).mem (col hE H (Iio d)).big _ φ z
  exact (key b _).symm.trans ((map_elem hE H (incl_mono h) ha hb φ y).trans (key a y))

end Stages
end LogicUnity.CrossRepo.MainCoitPart
