import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatProg

/-!
# Order, addition and multiplication: a program that compares, adds and multiplies names

A name N of a point of `times` is a list of names of `plus`; its value is Σ ω^(ev s L) over the L in N (`evx`).
* `flat M N`: the name of `plus` without seeds in which every term t is replaced by its rank among the terms of M. If M contains the terms of N and N', then
  N, N' and `flat M N`, `flat M N'` have the same order (`flat_lt`).
* `cmpx N N'`: the comparison. `cmpx_iff`: it is right in every iterate. `cmpx_primrec`: it is primitive recursive.
* `ptx r h N`: the point with the name N; `ptx_onto`: all points have names.
* `addx`, `mulx`: names of sum and product (`addx_iff`, `mulx_iff`), primitive recursive.
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (AE)
open LogicUnity.CrossRepo.MainMeasSum (plus ex ev Tm Fine ae_fine Over supp over_supp ex_right cmp cmp_fine fine_nonempty)
open LogicUnity.CrossRepo.MainMeasPat (cmp_pr)
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nlt nlt_primrec)
open LogicUnity.CrossRepo.MainMeasFin
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false

universe u v

/-- Names of points of `times`. -/
abbrev Tx (I : Type v) := List (Tm I)

section
variable {I : Type v} [LinearOrder I]

/-- The rank of a term: the number of smaller terms in the list. -/
def rk (M : Tm I) (t : Nm I) : ℕ := (M.filter fun x => nlt x t).length

/-- Terms are replaced by ranks. -/
def flat (M : Tm I) (N : Tx I) : Tm I := N.map fun L => (none, L.map (rk M))

/-- **The comparison.** -/
def cmpx (N N' : Tx I) : Bool := cmp (flat (N.flatten ++ N'.flatten) N) (flat (N.flatten ++ N'.flatten) N')

variable {θ : Cardinal.{u}} {h : ℵ₀ < θ} {F : Finset I} {s : I → Pt θ}

theorem rk_lt (g : Fine h F s) {M : Tm I} (H : ∀ t ∈ M, Over F t) {t t' : Nm I} (ht : t ∈ M) (ht' : t' ∈ M) :
    ex s t < ex s t' ↔ rk M t < rk M t' := by
  have R := ex_right h g
  have mono {t t' : Nm I} (ht : t ∈ M) (ht' : t' ∈ M) (l : ex s t ≤ ex s t') : (M.filter fun x => nlt x t).Sublist (M.filter fun x => nlt x t') := by
    rw [show (M.filter fun x => nlt x t) = (M.filter fun x => nlt x t').filter fun x => nlt x t from ?_]
    · exact List.filter_sublist
    · rw [List.filter_filter]
      refine List.filter_congr fun x hx => ?_
      rw [Bool.eq_iff_iff, Bool.and_eq_true, R _ _ (H x hx) (H t ht), R _ _ (H x hx) (H t' ht')]
      exact ⟨fun c => ⟨c, c.trans_le l⟩, fun c => c.1⟩
  constructor
  · intro l
    have S := mono ht ht' l.le
    refine lt_of_le_of_ne S.length_le fun e => ?_
    have e := S.eq_of_length e
    have m : t ∈ M.filter fun x => nlt x t' := List.mem_filter.mpr ⟨ht, (R _ _ (H t ht) (H t' ht')).mpr l⟩
    rw [← e] at m
    exact lt_irrefl _ ((R _ _ (H t ht) (H t ht)).mp (List.mem_filter.mp m).2)
  · intro l
    by_contra c
    exact absurd l (not_lt.mpr (mono ht' ht (not_lt.mp c)).length_le)

theorem ev_flat (M : Tm I) (N : Tx I) : ev s (flat M N) = (N.map fun L => ω ^ (L.map fun t => ω ^ ((rk M t : ℕ) : Ordinal.{u})).sum).sum := by
  have vl : ∀ L : Tm I, val.{u} (L.map (rk M)) = (L.map fun t => ω ^ ((rk M t : ℕ) : Ordinal.{u})).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons t L ih => rw [List.map_cons, val, ih, List.map_cons, List.sum_cons, MainCoitPart.W, opow_natCast]
  induction N with
  | nil => rfl
  | cons L N ih =>
    change ev s ((none, L.map (rk M)) :: flat M N) = _
    rw [ev, ih, List.map_cons, List.sum_cons, ← vl]; rfl

/-- **Ranks keep the order.** -/
theorem flat_lt (g : Fine h F s) {M : Tm I} (H : ∀ t ∈ M, Over F t) {N N' : Tx I} (hN : N.flatten ⊆ M) (hN' : N'.flatten ⊆ M) :
    evx s N < evx s N' ↔ ev s (flat M N) < ev s (flat M N') := by
  let E : Set P2.{u} := {q | ∃ t ∈ M, q = (ex s t, ((rk M t : ℕ) : Ordinal.{u}))}
  have o : Op E := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    exact (rk_lt g H ht ht').trans Nat.cast_lt.symm
  have mem {N : Tx I} (hN : N.flatten ⊆ M) : ((evx s N, ev s (flat M N)) : P2.{u}) ∈ Su (Su E) := by
    rw [ev_flat]
    have : evx s N = (N.map fun L => ω ^ (L.map fun t => ω ^ ex s t).sum).sum := by
      refine congrArg List.sum (List.map_congr_left fun L hL => ?_)
      rw [ev_ex fun t ht i hi => (g.1 i (H t (hN (List.mem_flatten.mpr ⟨L, hL, ht⟩)) i hi)).1]
    rw [this]
    exact Su.of_names fun L hL => Su.of_names fun t ht => ⟨t, hN (List.mem_flatten.mpr ⟨L, hL, ht⟩), rfl⟩
  exact Su.op (Su.op o) _ (mem hN) _ (mem hN')

theorem cmpx_fine {N N' : Tx I} (g : Fine h (supp (N.flatten ++ N'.flatten)) s) : cmpx N N' = true ↔ evx s N < evx s N' := by
  rw [flat_lt g (fun t ht => over_supp _ ht) (List.subset_append_left _ _) (List.subset_append_right _ _), cmpx]
  refine cmp_fine (h := h) (s := s) ?_
  have e (M : Tm I) (N : Tx I) : supp (flat M N) = ∅ := by
    unfold supp flat
    rw [List.filterMap_map, List.toFinset_eq_empty_iff, List.filterMap_eq_nil_iff]
    intro L _; rfl
  rw [e, e]
  exact ⟨fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp)⟩

end

/-! ### Points -/

section
variable {I : Type v} [LinearOrder I] {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {F : Finset I} {s : I → Pt θ}

/-- **The point with the name N.** -/
noncomputable def ptx (N : Tx I) : (times r h).Iter I := (times_point r h N).choose

theorem ptx_nm (N : Tx I) : (times r h).ae {s | ((times r h).nm (ptx r h N) s : Ordinal.{u}) = evx s N} := (times_point r h N).choose_spec

theorem fine_t (F : Finset I) : (times r h).ae {s : I → Pt θ | Fine h F s} := ae_fine r h F

theorem lt_iff_nm {p q : (times r h).Iter I} : p < q ↔ (times r h).ae {s | ((times r h).nm p s : Ordinal.{u}) < (times r h).nm q s} := by
  conv_lhs => rw [← (times r h).el_nm p, ← (times r h).el_nm q]
  exact (times r h).el_lt

theorem eq_iff_nm {p q : (times r h).Iter I} : p = q ↔ (times r h).ae {s | ((times r h).nm p s : Ordinal.{u}) = (times r h).nm q s} := by
  conv_lhs => rw [← (times r h).el_nm p, ← (times r h).el_nm q]
  exact (times r h).el_eq.trans ⟨fun H => AE.mono H fun s m => congrArg Subtype.val m, fun H => AE.mono H fun s m => Subtype.ext m⟩

theorem ptx_onto (p : (times r h).Iter I) : ∃ N, ptx r h N = p := by
  obtain ⟨N, hN⟩ := times_named r h p
  exact ⟨N, (eq_iff_nm r h).mpr (AE.mono (AE.inter hN (ptx_nm r h N)) fun s m => m.2.trans m.1.symm)⟩

/-- **The comparison is right in every iterate**, for every regular uncountable θ and every linear order of the indices. -/
theorem cmpx_iff (N N' : Tx I) : cmpx N N' = true ↔ ptx r h N < ptx r h N' := by
  have G := AE.inter (fine_t r h (supp (N.flatten ++ N'.flatten))) (AE.inter (ptx_nm r h N) (ptx_nm r h N'))
  rw [lt_iff_nm]
  constructor
  · intro c
    refine AE.mono G fun s m => ?_
    have g : Fine h (supp (N.flatten ++ N'.flatten)) s := m.1
    have a := (cmpx_fine g).mp c
    rw [← m.2.1, ← m.2.2] at a
    exact a
  · intro m
    obtain ⟨s, ⟨g, e1, e2⟩, l⟩ := (times r h).ae_ne (AE.inter G m)
    have g : Fine h (supp (N.flatten ++ N'.flatten)) s := g
    refine (cmpx_fine g).mpr ?_
    rw [← e1, ← e2]
    exact l

/-- Equality of points. -/
def eqx (N N' : Tx I) : Bool := !cmpx N N' && !cmpx N' N

theorem eqx_iff (N N' : Tx I) : eqx N N' = true ↔ ptx r h N = ptx r h N' := by
  rw [eqx, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, cmpx_iff r h, cmpx_iff r h, not_lt, not_lt]
  exact ⟨fun c => le_antisymm c.2 c.1, fun e => ⟨e.ge, e.le⟩⟩

/-! ### Sums and products -/

/-- x + y = z in the iterate. -/
def Add (p q t : (times r h).Iter I) : Prop :=
  (times r h).ae {s | ((times r h).nm p s : Ordinal.{u}) + (times r h).nm q s = (times r h).nm t s}

/-- x·y = z in the iterate. -/
def Mul (p q t : (times r h).Iter I) : Prop :=
  (times r h).ae {s | ((times r h).nm p s : Ordinal.{u}) * (times r h).nm q s = (times r h).nm t s}

/-- The name of the sum. -/
def addx (N N' : Tx I) : Tx I := N ++ N'

/-- The largest exponent of a name. -/
def lead (N : Tx I) : Tm I := N.foldr (fun L m => if cmp m L then L else m) []

/-- The product with one power. -/
def mulo (N : Tx I) (L : Tm I) : Tx I := if L = [] then N else [lead N ++ L]

/-- **The name of the product.** -/
def mulx (N N' : Tx I) : Tx I := if N = [] then [] else N'.flatMap (mulo N)

omit [LinearOrder I] in
theorem evx_append (N N' : Tx I) : evx s (N ++ N') = evx s N + evx s N' := by
  unfold evx; rw [List.map_append, List.sum_append]

omit [LinearOrder I] in
theorem evx_cons (L : Tm I) (N : Tx I) : evx s (L :: N) = ω ^ ev s L + evx s N := by
  unfold evx; rw [List.map_cons, List.sum_cons]

theorem lead_mem : ∀ {N : Tx I}, lead N ∈ N ∨ lead N = []
  | [] => .inr rfl
  | L :: N => by
    change (if cmp (lead N) L then L else lead N) ∈ _ ∨ (if cmp (lead N) L then L else lead N) = []
    split
    · exact .inl List.mem_cons_self
    · exact lead_mem.imp (List.mem_cons_of_mem _) id

variable {h} in
theorem lead_le (g : Fine h F s) : ∀ {N : Tx I}, (∀ L ∈ N, ∀ t ∈ L, Over F t) → ∀ L ∈ N, ev s L ≤ ev s (lead N)
  | [], _, _, hL => absurd hL List.not_mem_nil
  | K :: N, H, L, hL => by
    have ih := lead_le g (N := N) fun L hL => H L (List.mem_cons_of_mem _ hL)
    have oL : ∀ t ∈ lead N, Over F t := by
      rcases lead_mem (N := N) with c | c
      · exact H _ (List.mem_cons_of_mem _ c)
      · rw [c]; exact fun _ ht => absurd ht List.not_mem_nil
    have sub : supp (lead N) ∪ supp K ⊆ F := by
      intro i hi
      have go {L : Tm I} (o : ∀ t ∈ L, Over F t) (hi : i ∈ supp L) : i ∈ F := by
        rw [supp, List.mem_toFinset, List.mem_filterMap] at hi
        obtain ⟨t, ht, e⟩ := hi
        exact o t ht i e
      rcases Finset.mem_union.mp hi with c | c
      exacts [go oL c, go (H K List.mem_cons_self) c]
    have C := cmp_fine (h := h) (s := s) (L := lead N) (L' := K) ⟨fun i hi => g.1 i (sub hi), fun i hi j hj => g.2 i (sub hi) j (sub hj)⟩
    change ev s L ≤ ev s (if cmp (lead N) K then K else lead N)
    split
    · next c =>
      rcases List.mem_cons.mp hL with rfl | hL
      exacts [le_rfl, (ih L hL).trans (C.mp c).le]
    · next c =>
      rcases List.mem_cons.mp hL with rfl | hL
      exacts [not_lt.mp fun l => c (C.mpr l), ih L hL]

variable {h} in
theorem evx_mul (g : Fine h F s) {N : Tx I} (H : ∀ L ∈ N, ∀ t ∈ L, Over F t) (N' : Tx I) (H' : ∀ L ∈ N', ∀ t ∈ L, Over F t) :
    evx s (mulx N N') = evx s N * evx s N' := by
  by_cases z : N = []
  · subst z
    rw [mulx, if_pos rfl]
    exact (zero_mul _).symm
  have ld : lead N ∈ N := by
    rcases lead_mem (N := N) with c | c
    · exact c
    · -- the largest exponent is 0, so all are
      obtain ⟨L, N1, rfl⟩ := List.exists_cons_of_ne_nil z
      have all : ∀ L' ∈ L :: N1, L' = [] := by
        intro L' hL'
        have := lead_le g H L' hL'
        rw [c] at this
        cases L' with
        | nil => rfl
        | cons t L' =>
          rw [ev, ev, term_ex fun i hi => (g.1 i (H _ hL' t List.mem_cons_self i hi)).1] at this
          exact absurd (le_self_add.trans this) (not_le.mpr (opow_pos _ omega0_pos))
      rw [c, ← all L List.mem_cons_self]
      exact List.mem_cons_self
  have big : ω ^ ev s (lead N) ≤ evx s N := by
    have : ∀ {N : Tx I}, ∀ L ∈ N, ω ^ ev s L ≤ evx s N := by
      intro N
      induction N with
      | nil => intro L hL; exact absurd hL List.not_mem_nil
      | cons K N ih =>
        intro L hL
        rw [evx_cons]
        rcases List.mem_cons.mp hL with rfl | hL
        exacts [le_self_add, (ih L hL).trans le_add_self]
    exact this _ ld
  have small : evx s N < ω ^ (ev s (lead N) + 1) := by
    have l := lead_le g H
    generalize ev s (lead N) = c at l
    clear big ld z H
    induction N with
    | nil => exact opow_pos _ omega0_pos
    | cons K N ih =>
      rw [evx_cons]
      exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr (l K List.mem_cons_self)))
        (ih fun L hL => l L (List.mem_cons_of_mem _ hL))
  rw [mulx, if_neg z]
  induction N' with
  | nil => exact (mul_zero _).symm
  | cons L N' ih =>
    rw [List.flatMap_cons, evx_append, ih fun L hL => H' L (List.mem_cons_of_mem _ hL), evx_cons, mul_add]
    congr 1
    cases L with
    | nil => rw [mulo, if_pos rfl, ev, opow_zero, mul_one]
    | cons t L =>
      have ne : ev s (t :: L) ≠ 0 := by
        rw [ev, term_ex fun i hi => (g.1 i (H' _ List.mem_cons_self t List.mem_cons_self i hi)).1]
        exact ((opow_pos _ omega0_pos).trans_le le_self_add).ne'
      rw [mulo, if_neg (List.cons_ne_nil _ _), evx_cons, lead_mul ne big small]
      have ap : ∀ A B : Tm I, ev s (A ++ B) = ev s A + ev s B := by
        intro A B
        induction A with
        | nil => exact (zero_add _).symm
        | cons a A ih => rw [List.cons_append, ev, ih, ev, add_assoc]
      rw [ap]
      exact add_zero _

/-- **Sums of names.** -/
theorem addx_iff (N N' K : Tx I) : Add r h (ptx r h N) (ptx r h N') (ptx r h K) ↔ ptx r h (addx N N') = ptx r h K := by
  rw [eq_iff_nm]
  have G : (times r h).ae {s | ((times r h).nm (ptx r h (addx N N')) s : Ordinal.{u}) = (times r h).nm (ptx r h N) s + (times r h).nm (ptx r h N') s} :=
    AE.mono (AE.inter (ptx_nm r h (addx N N')) (AE.inter (ptx_nm r h N) (ptx_nm r h N'))) fun s m =>
      m.1.trans ((evx_append N N').trans (congrArg₂ _ m.2.1 m.2.2).symm)
  exact ⟨fun H => AE.mono (AE.inter G H) fun s m => m.1.trans m.2, fun H => AE.mono (AE.inter G H) fun s m => m.1.symm.trans m.2⟩

/-- **Products of names.** -/
theorem mulx_iff (N N' K : Tx I) : Mul r h (ptx r h N) (ptx r h N') (ptx r h K) ↔ ptx r h (mulx N N') = ptx r h K := by
  rw [eq_iff_nm]
  have G : (times r h).ae {s | ((times r h).nm (ptx r h (mulx N N')) s : Ordinal.{u}) = (times r h).nm (ptx r h N) s * (times r h).nm (ptx r h N') s} := by
    refine AE.mono (AE.inter (AE.inter (fine_t r h (supp (N.flatten ++ N'.flatten))) (ptx_nm r h (mulx N N'))) (AE.inter (ptx_nm r h N) (ptx_nm r h N')))
      fun s m => ?_
    have g : Fine h (supp (N.flatten ++ N'.flatten)) s := m.1.1
    exact m.1.2.trans ((evx_mul g (fun L hL t ht => over_supp _ (List.mem_append_left _ (List.mem_flatten.mpr ⟨L, hL, ht⟩))) N'
      fun L hL t ht => over_supp _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨L, hL, ht⟩))).trans (congrArg₂ _ m.2.1 m.2.2).symm)
  exact ⟨fun H => AE.mono (AE.inter G H) fun s m => m.1.trans m.2, fun H => AE.mono (AE.inter G H) fun s m => m.1.symm.trans m.2⟩

end

/-! ### The programs -/

section
variable {I : Type v} [LinearOrder I] [Primcodable I] (hI : PrimrecRel fun i j : I => i < j)
include hI

theorem rk_primrec : Primrec₂ (rk : Tm I → Nm I → ℕ) := by
  have f : Primrec fun p : Tm I × Nm I => p.1.foldr (fun x n => if nlt x p.2 = true then n + 1 else n) 0 := by
    have x : Primrec fun q : (Tm I × Nm I) × (Nm I × ℕ) => q.2.1 := Primrec.fst.comp Primrec.snd
    have n : Primrec fun q : (Tm I × Nm I) × (Nm I × ℕ) => q.2.2 := Primrec.snd.comp Primrec.snd
    have t : Primrec fun q : (Tm I × Nm I) × (Nm I × ℕ) => q.1.2 := Primrec.snd.comp Primrec.fst
    exact Primrec.list_foldr (h := fun (p : Tm I × Nm I) (q : Nm I × ℕ) => if nlt q.1 p.2 = true then q.2 + 1 else q.2) Primrec.fst (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp ((nlt_primrec hI).comp x t) (Primrec.const true)) (Primrec.succ.comp n) n).to₂
  refine f.of_eq fun p => ?_
  obtain ⟨M, t⟩ := p
  change _ = (M.filter fun x => nlt x t).length
  induction M with
  | nil => rfl
  | cons a M ih =>
    rw [List.foldr_cons, ih, List.filter_cons]
    split <;> rfl

theorem flat_primrec : Primrec₂ (flat : Tm I → Tx I → Tm I) := by
  have m : Primrec fun q : ((Tm I × Tx I) × Tm I) × Nm I => rk q.1.1.1 q.2 :=
    (rk_primrec hI).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have L : Primrec fun q : (Tm I × Tx I) × Tm I => ((none, q.2.map (rk q.1.1)) : Nm I) :=
    Primrec.pair (Primrec.const none) (Primrec.list_map Primrec.snd m.to₂)
  exact Primrec.list_map Primrec.snd L.to₂

/-- **The comparison is primitive recursive**, if the order of the indices is. -/
theorem cmpx_primrec : Primrec₂ (cmpx : Tx I → Tx I → Bool) := by
  have M : Primrec fun p : Tx I × Tx I => p.1.flatten ++ p.2.flatten :=
    Primrec.list_append.comp (Primrec.list_flatten.comp Primrec.fst) (Primrec.list_flatten.comp Primrec.snd)
  exact (MainMeasSum.cmp_primrec hI).comp ((flat_primrec hI).comp M Primrec.fst) ((flat_primrec hI).comp M Primrec.snd)

theorem eqx_primrec : Primrec₂ (eqx : Tx I → Tx I → Bool) :=
  Primrec.and.comp (Primrec.not.comp (cmpx_primrec hI)) (Primrec.not.comp ((cmpx_primrec hI).comp Primrec.snd Primrec.fst))

omit hI [LinearOrder I] in
theorem addx_primrec : Primrec₂ (addx : Tx I → Tx I → Tx I) := Primrec.list_append

theorem lead_primrec : Primrec (lead : Tx I → Tm I) := by
  have x : Primrec fun q : Tx I × (Tm I × Tm I) => q.2.1 := Primrec.fst.comp Primrec.snd
  have m : Primrec fun q : Tx I × (Tm I × Tm I) => q.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.list_foldr (h := fun (_ : Tx I) (q : Tm I × Tm I) => if cmp q.2 q.1 = true then q.1 else q.2) Primrec.id (Primrec.const [])
    (Primrec.ite (Primrec.eq.comp ((MainMeasSum.cmp_primrec hI).comp m x) (Primrec.const true)) x m).to₂

/-- **The product of names is primitive recursive**, if the order of the indices is. -/
theorem mulx_primrec : Primrec₂ (mulx : Tx I → Tx I → Tx I) := by
  have L : Primrec fun q : (Tx I × Tx I) × Tm I => q.2 := Primrec.snd
  have N : Primrec fun q : (Tx I × Tx I) × Tm I => q.1.1 := Primrec.fst.comp Primrec.fst
  have o : Primrec fun q : (Tx I × Tx I) × Tm I => mulo q.1.1 q.2 :=
    Primrec.ite (Primrec.eq.comp L (Primrec.const [])) N
      (Primrec.list_cons.comp (Primrec.list_append.comp ((lead_primrec hI).comp N) L) (Primrec.const []))
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const [])) (Primrec.const []) (Primrec.list_flatMap Primrec.snd o.to₂)

end

end LogicUnity.CrossRepo.MainMeasPrd
