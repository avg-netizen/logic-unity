import LogicUnity.CrossRepo.RoadCrossRootMainMeasLabMin
import LogicUnity.CrossRepo.RoadCrossRootMainMeasFinProg

/-!
# A program for the minimal copies of arbitrary patterns in the finite language

* `TstY`, `tstY_iff`: the facts of the finite language are decidable on names.
* `cndY`, `cndY_spec`: a finite list of names that contains all minimal copies along ω of the pattern (from `lift_min`).
* `minY`, `minY_iff`: **the list of the minimal copies along ω, for every finite set of signed facts**. The list does not depend on θ.
* `minY_primrec`: it is a primitive recursive function of the pattern.
-/

namespace LogicUnity.CrossRepo.MainMeasLab
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasMov (pr_all pr_ex pr_all_lt pr_ex_lt pr_imp pr_lt pr_le pr_eq)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Places on names -/

/-- The candidate for j in a name of ω^(ω^j). -/
def kk (N : Tm ℕ) : ℕ := ((N.head?.map Prod.snd).bind List.head?).getD 0

/-- v + 1 for the name of the point number v of 1, ω, ω^ω, …, and 0 otherwise, for normal names. -/
def plN (N : Tm ℕ) : ℕ := if N = [(none, [])] then 1 else if N = [(none, [kk N])] then kk N + 2 else 0

/-- The same for all names. -/
def plc (L : Tm ℕ) : ℕ := plN (nrm L)

/-- The normal name of the point number v. -/
def nq : ℕ → Tm ℕ
  | 0 => [(none, [])]
  | j+1 => [(none, [j])]

theorem plN_iff (N : Tm ℕ) (v : ℕ) : plN N = v + 1 ↔ N = nq v := by
  constructor
  · unfold plN
    split_ifs with h1 h2
    · intro e; obtain rfl : v = 0 := by omega
      exact h1
    · intro e; obtain rfl : v = kk N + 1 := by omega
      exact h2
    · intro e; exact absurd e (by simp)
  · rintro rfl
    cases v with
    | zero => rfl
    | succ j => simp [plN, nq, kk]

/-- The test of a fact on names. -/
def TstY (v : List (Tm ℕ)) (c : Cd) : Prop :=
  if c.1 < 5 then Tst v c else if c.1 = 5 then 2 ≤ plc (nmA v c.2.2.1) ∧ mulN (plc (nmA v c.2.2.1) - 2) (nmA v c.2.1) = nrm (nmA v c.2.2.2)
    else if c.1 = 6 then 2 ≤ plc (nmA v c.2.1) else 1 ≤ plc (nmA v c.2.1) ∧ plc (nmA v c.2.2.1) = plc (nmA v c.2.1) + 1

instance (v : List (Tm ℕ)) (c : Cd) : Decidable (TstY v c) := by unfold TstY; infer_instance

/-- The test of a pattern. -/
def IsY (D : Dat) (v : List (Tm ℕ)) : Prop := ∀ f ∈ D.2, In D.1 f.1 → (TstY v f.1 ↔ f.2 = true)

instance (D : Dat) (v : List (Tm ℕ)) : Decidable (IsY D v) := by unfold IsY; infer_instance

/-- **The search space**: from the copies of the patterns `T D K`, without the first point. -/
def cndY (D : Dat) : List (List (Tm ℕ)) :=
  (words (List.range (2 * D.1 + 2)) D.1).flatMap fun K => (cnd (bdN (T D K)) (T D K).1).map List.tail

/-- If w is a copy below v, then v is below w. -/
def StY (D : Dat) (v w : List (Tm ℕ)) : Prop := IsY D w → Le D.1 w v → Le D.1 v w

instance (D : Dat) (v w : List (Tm ℕ)) : Decidable (StY D v w) := by unfold StY; infer_instance

/-- v is a copy that is minimal among the candidates. -/
def LoY (v : List (Tm ℕ)) (D : Dat) : Prop := IsY D v ∧ ∀ w ∈ cndY D, StY D v w

instance (v : List (Tm ℕ)) (D : Dat) : Decidable (LoY v D) := by unfold LoY; infer_instance

/-- **The minimal copies along ω.** -/
def minY (D : Dat) : List (List (Tm ℕ)) := (cndY D).filter fun v => decide (LoY v D)

/-! ### They are right -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {n : ℕ}

theorem plc_iff (L : Tm ℕ) (v : ℕ) : plc L = v + 1 ↔ pt r h L = qp r h v := by
  refine (plN_iff _ v).trans ?_
  cases v with
  | zero => exact (pt_eq_iff r h L [(none, [])]).symm
  | succ j => exact (pt_eq_iff r h L [(none, [j])]).symm

theorem tstY_iff (v : List (Tm ℕ)) {c : Cd} (hc : In n c) : TstY v c ↔ yh r h (pts r h n v) c hc := by
  have P (a : Fin n) (k : ℕ) : plc (nmA v a) = k + 1 ↔ pts r h n v a = qp r h k := plc_iff r h _ k
  rw [yh_split]
  unfold TstY
  split_ifs with c1 c2 c3
  · exact tst_iff r h v hc
  · have m (j) : mulN j (nmA v c.2.1) = nrm (nmA v c.2.2.2) ↔ imul r h j (pts r h n v ⟨_, hc.1⟩) = pts r h n v ⟨_, hc.2.2⟩ := by
      change _ ↔ imul r h _ (pt r h _) = pt r h _
      rw [imul_name, pt_eq_iff, nrm_mulN]
    constructor
    · rintro ⟨l, e⟩
      exact ⟨_, (P ⟨_, hc.2.1⟩ _).mp (by simp only; omega), (m _).mp e⟩
    · rintro ⟨j, e, e'⟩
      have := (P ⟨_, hc.2.1⟩ (j+1)).mpr e
      simp only at this
      exact ⟨by omega, by rw [this]; exact (m j).mpr e'⟩
  · constructor
    · intro l; exact ⟨plc (nmA v c.2.1) - 2, (P ⟨_, hc.1⟩ _).mp (by simp only; omega)⟩
    · rintro ⟨j, e⟩
      have := (P ⟨_, hc.1⟩ (j+1)).mpr e
      simp only at this; omega
  · constructor
    · rintro ⟨l, e⟩
      exact ⟨plc (nmA v c.2.1) - 1, (P ⟨_, hc.1⟩ _).mp (by simp only; omega), (P ⟨_, hc.2.1⟩ _).mp (by simp only; omega)⟩
    · rintro ⟨k, e, e'⟩
      have h1 := (P ⟨_, hc.1⟩ _).mpr e
      have h2 := (P ⟨_, hc.2.1⟩ _).mpr e'
      simp only at h1 h2; omega

theorem isY_iff (D : Dat) (v : List (Tm ℕ)) : IsY D v ↔ CopY r h D (pts r h D.1 v) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hc => iff_congr (tstY_iff r h v hc) Iff.rfl

/-- **All minimal copies are in the search space.** -/
theorem cndY_spec {D : Dat} {x : Fin D.1 → (plus r h).Iter ℕ} (M : Minimal (CopY r h D) x) : ∃ v ∈ cndY D, x = pts r h D.1 v := by
  obtain ⟨K, len, bd, M'⟩ := lift_min r h M
  obtain ⟨w, hw, c, le⟩ := cop_cnd r h (T D K) M'.prop
  have eq : pts r h (T D K).1 w = pre r h x := le_antisymm le (M'.le_of_le ((isCp_iff r h _ w).mp c) le)
  refine ⟨w.tail, List.mem_flatMap.mpr ⟨K, mem_words.mpr ⟨len, fun k hk => List.mem_range.mpr (bd k hk)⟩, List.mem_map_of_mem hw⟩, funext fun a => ?_⟩
  rw [← pre_succ r h x a, ← eq]
  change pt r h (nmA w (a.1 + 1)) = pt r h (nmA w.tail a.1)
  congr 1
  cases w <;> simp [nmA]

theorem len_cndY {D : Dat} {v : List (Tm ℕ)} (hv : v ∈ cndY D) : v.length = D.1 := by
  obtain ⟨K, -, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  have : w.length = D.1 + 1 := (mem_words.mp hw).1
  simp [this]

theorem below_min {I : Type v} [LinearOrder I] [WellFoundedLT I] (D : Dat) {d : Fin D.1 → (plus r h).Iter I} (hd : CopY r h D d) :
    ∃ c ≤ d, Minimal (CopY r h D) c := by
  have := iter_wf r h I
  exact exists_minimal_le_of_wellFoundedLT (α := Fin D.1 → (plus r h).Iter I) (CopY r h D) d hd

/-- **The list of the minimal copies is right**, for every finite set of signed facts. -/
theorem minY_iff (D : Dat) (x : Fin D.1 → (plus r h).Iter ℕ) : Minimal (CopY r h D) x ↔ ∃ v ∈ minY D, x = pts r h D.1 v := by
  constructor
  · intro M
    obtain ⟨v, hv, rfl⟩ := cndY_spec r h M
    refine ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true ⟨(isY_iff r h D v).mpr M.prop, fun w _ hw l => ?_⟩⟩, rfl⟩
    rw [le_iff r h] at l ⊢
    exact M.le_of_le ((isY_iff r h D w).mp hw) l
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨-, hv⟩ := List.mem_filter.mp hv
    obtain ⟨c, H⟩ := of_decide_eq_true hv
    refine ⟨(isY_iff r h D v).mp c, fun y hy l => ?_⟩
    obtain ⟨z, le, M⟩ := below_min r h D hy
    obtain ⟨w, hw, rfl⟩ := cndY_spec r h M
    exact le_trans ((le_iff r h v w).mp (H w hw ((isY_iff r h D w).mpr M.prop) ((le_iff r h w v).mpr fun a => (le a).trans (l a)))) le

end

/-! ### It is primitive recursive -/

section
variable {α : Type} [Primcodable α]

theorem pr_one {β : Type} [Primcodable β] {f : α → β} (hf : Primrec f) : Primrec fun x => [f x] := Primrec.list_cons.comp hf (Primrec.const [])

theorem plc_primrec : Primrec plc := by
  have k : Primrec kk := Primrec.option_getD.comp (Primrec.option_bind (Primrec.option_map Primrec.list_head? (Primrec.snd.comp Primrec.snd))
    (Primrec.list_head?.comp Primrec.snd)) (Primrec.const 0)
  have e : Primrec fun N : Tm ℕ => ([(none, [kk N])] : Tm ℕ) := pr_one ((Primrec.const none).pair (pr_one k))
  have : Primrec plN := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _)) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp Primrec.id e) (Primrec.nat_add.comp k (Primrec.const 2)) (Primrec.const 0))
  exact this.comp nrm_pr

theorem tstY_primrec : PrimrecRel TstY := by
  have v : Primrec fun x : List (Tm ℕ) × Cd => x.1 := Primrec.fst
  have k : Primrec fun x : List (Tm ℕ) × Cd => x.2.1 := Primrec.fst.comp Primrec.snd
  have na := nmA_primrec v (Primrec.fst.comp (Primrec.snd.comp Primrec.snd) : Primrec fun x : List (Tm ℕ) × Cd => x.2.2.1)
  have nb := nmA_primrec v (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) : Primrec fun x : List (Tm ℕ) × Cd => x.2.2.2.1)
  have nc := nmA_primrec v (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) : Primrec fun x : List (Tm ℕ) × Cd => x.2.2.2.2)
  have pa := plc_primrec.comp na
  have pb := plc_primrec.comp nb
  exact pr_if (pr_lt k (Primrec.const 5)) tst_primrec (pr_if (pr_eq k (Primrec.const 5))
    ((pr_le (Primrec.const 2) pb).and (Primrec.eq.comp (mulN_primrec.comp (Primrec.nat_sub.comp pb (Primrec.const 2)) na) (nrm_pr.comp nc)))
    (pr_if (pr_eq k (Primrec.const 6)) (pr_le (Primrec.const 2) pa)
      ((pr_le (Primrec.const 1) pa).and (pr_eq pb (Primrec.succ.comp pa)))))

theorem isY_primrec : PrimrecRel IsY := by
  have n : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have f : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.2 := Primrec.snd
  have i : PrimrecPred fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => In x.1.1.1 x.2.1 := (pr_lt (p1 f) n).and ((pr_lt (p2 f) n).and (pr_lt (p3 f) n))
  exact pr_all (P := fun (x : Dat × List (Tm ℕ)) f => In x.1.1 f.1 → (TstY x.2 f.1 ↔ f.2 = true))
    (Primrec.snd.comp Primrec.fst) (pr_imp i (pr_iff (tstY_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp f)) (ps f)))

theorem qc_primrec {v a : α → ℕ} (hv : Primrec v) (ha : Primrec a) : Primrec fun x => qc (v x) (a x) :=
  Primrec.ite (pr_eq hv (Primrec.const 0)) ((Primrec.const 3).pair (ha.pair (ha.pair ha)))
    ((Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_sub.comp hv (Primrec.const 1))).pair ((Primrec.const 0).pair (ha.pair (Primrec.const 0))))

theorem T_primrec : Primrec₂ T := by
  have D : Primrec fun x : Dat × List ℕ => x.1 := Primrec.fst
  have g {β : Type} [Primcodable β] {K : β → List ℕ} {a : β → ℕ} (hK : Primrec K) (ha : Primrec a) : Primrec fun x => (K x).getD (a x) 0 :=
    (Primrec.list_getD 0).comp hK ha
  have hpf : Primrec fun x : (Dat × List ℕ) × ℕ => pf x.1.1 x.1.2 x.2 := by
    have k := g (Primrec.snd.comp Primrec.fst : Primrec fun x : (Dat × List ℕ) × ℕ => x.1.2) Primrec.snd
    refine Primrec.ite (pr_eq k (Primrec.const 0)) ?_ (pr_one ((qc_primrec (Primrec.nat_sub.comp k (Primrec.const 1)) (Primrec.succ.comp Primrec.snd)).pair (Primrec.const true)))
    refine Primrec.list_map (g := fun (x : (Dat × List ℕ) × ℕ) v => (qc v (x.2+1), false))
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))) ?_
    exact (qc_primrec Primrec.snd (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).pair (Primrec.const false)
  have hlf : Primrec fun x : (Dat × List ℕ) × (Cd × Bool) => lf x.1.2 x.2 := by
    have f : Primrec fun x : (Dat × List ℕ) × (Cd × Bool) => x.2 := Primrec.snd
    have k := g (Primrec.snd.comp Primrec.fst : Primrec fun x : (Dat × List ℕ) × (Cd × Bool) => x.1.2) (p2 f)
    have s {a : (Dat × List ℕ) × (Cd × Bool) → ℕ} (ha : Primrec a) : Primrec fun x => a x + 1 := Primrec.succ.comp ha
    refine Primrec.ite (pr_lt (p0 f) (Primrec.const 5)) (pr_one (((p0 f).pair ((s (p1 f)).pair ((s (p2 f)).pair (s (p3 f))))).pair (Primrec.snd.comp f))) ?_
    refine Primrec.ite ((pr_eq (p0 f) (Primrec.const 5)).and (pr_le (Primrec.const 2) k)) (pr_one (Primrec.pair ?_ (Primrec.snd.comp f))) (Primrec.const [])
    exact (Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_sub.comp k (Primrec.const 2))).pair ((s (p1 f)).pair ((s (p3 f)).pair (Primrec.const 0)))
  refine (Primrec.succ.comp (Primrec.fst.comp D)).pair (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp ?_ ?_))
  · exact Primrec.list_flatMap (g := fun (x : Dat × List ℕ) a => pf x.1 x.2 a) (Primrec.list_range.comp (Primrec.fst.comp D)) hpf
  · exact Primrec.list_flatMap (g := fun (x : Dat × List ℕ) f => lf x.2 f) (Primrec.snd.comp D) hlf

theorem cndY_primrec : Primrec cndY := by
  refine Primrec.list_flatMap (g := fun (D : Dat) K => (cnd (bdN (T D K)) (T D K).1).map List.tail)
    (words_primrec.comp (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 2))) Primrec.fst) ?_
  exact Primrec.list_map (f := fun x : Dat × List ℕ => cnd (bdN (T x.1 x.2)) (T x.1 x.2).1) (g := fun _ v => List.tail v)
    (cndD.comp T_primrec) (Primrec.list_tail.comp Primrec.snd)

/-- **The list of the minimal copies along ω is a primitive recursive function of the pattern.** -/
theorem minY_primrec : Primrec minY := by
  have D : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have v : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have w : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.2 := Primrec.snd
  have G : PrimrecRel LoY := (isY_primrec.comp Primrec.snd Primrec.fst).and
    (pr_all (P := fun (x : List (Tm ℕ) × Dat) w => StY x.2 x.1 w) (cndY_primrec.comp Primrec.snd)
      (pr_imp (isY_primrec.comp D w) (pr_imp (le_primrec (Primrec.fst.comp D) w v) (le_primrec (Primrec.fst.comp D) v w))))
  exact G.listFilter.comp cndY_primrec Primrec.id

end

end LogicUnity.CrossRepo.MainMeasLab

#print axioms LogicUnity.CrossRepo.MainMeasLab.minY_iff
#print axioms LogicUnity.CrossRepo.MainMeasLab.minY_primrec
