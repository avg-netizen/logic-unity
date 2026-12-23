import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpAgree

/-!
# Programs for patterns with the maps x ↦ x·ω^(ω^j)

A pattern is coded as in `MeasPatProg` (`Dat`): the kinds 0 to 3 are the old facts, 4 is "indecomposable", 5 + j is x a·ω^(ω^j) = x b.
So j is an input of the programs, not a variable of the pattern.
* `occ_iff`, `occ_infinite`, `occ_primrec`: whether a pattern has a copy along ω, equivalently along every infinite order.
* `occFin_iff`, `occFin_primrec`: the same along an order with m elements, m an input.
* `minCop_iff`, `minCop_primrec`: the list of the minimal copies along ω.
* `leastOf`, `leastOf_iff`, `leastOf_primrec`: the least copy, if there is one.
* `cmpName_iff`, `cmpName_primrec`: the comparison of names, a name being a pattern and one of its points.
-/

namespace LogicUnity.CrossRepo.MainMeasExp
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec Nm nf nf_idem nlt ren nf_primrec)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasMov (pr_all pr_ex pr_all_lt pr_ex_lt pr_imp pr_lt pr_le pr_eq)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### The code -/

/-- The fact of a code. -/
def factx {n : ℕ} (c : Cd) (h : In n c) : Fx n :=
  if c.1 < 4 then .base (fact c h) else if c.1 = 4 then .ind ⟨_, h.1⟩ else .mul (c.1 - 5) ⟨_, h.1⟩ ⟨_, h.2.1⟩

/-- The signed facts of a pattern. -/
def patx (D : Dat) : List (Fx D.1 × Bool) := D.2.filterMap fun f => if h : In D.1 f.1 then some (factx f.1 h, f.2) else none

theorem mem_patx {D : Dat} {g : Fx D.1 × Bool} : g ∈ patx D ↔ ∃ f ∈ D.2, ∃ h : In D.1 f.1, g = (factx f.1 h, f.2) := by
  simp only [patx, List.mem_filterMap]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  by_cases h : In D.1 f.1
  · simp only [h, dif_pos, Option.some.injEq, exists_true_left]; exact eq_comm
  · simp [h]

/-- The code of a fact. -/
def codex {n : ℕ} : Fx n → Cd
  | .base f => code f
  | .ind a => (4, a, a, a)
  | .mul j a b => (j + 5, a, b, a)

theorem factx_codex {n : ℕ} (f : Fx n) : ∃ h : In n (codex f), factx (codex f) h = f := by
  rcases f with (⟨a, b⟩ | ⟨a, b, c⟩ | a | a) | a | ⟨j, a, b⟩
  · exact ⟨⟨a.2, b.2, a.2⟩, rfl⟩
  · exact ⟨⟨a.2, b.2, c.2⟩, rfl⟩
  · exact ⟨⟨a.2, a.2, a.2⟩, rfl⟩
  · exact ⟨⟨a.2, a.2, a.2⟩, rfl⟩
  · exact ⟨⟨a.2, a.2, a.2⟩, rfl⟩
  · refine ⟨⟨a.2, b.2, a.2⟩, ?_⟩
    have h1 : ¬ j + 5 < 4 := by omega
    have h2 : j + 5 ≠ 4 := by omega
    simp only [factx, codex, h1, h2, if_false, Nat.add_sub_cancel]

/-- Every list of signed facts is the list of a pattern. -/
theorem patx_code {n : ℕ} (P : List (Fx n × Bool)) : patx (n, P.map fun f => (codex f.1, f.2)) = P := by
  unfold patx
  rw [List.filterMap_map]
  conv_rhs => rw [← List.filterMap_some (l := P)]
  refine List.filterMap_congr fun f _ => ?_
  obtain ⟨h, e⟩ := factx_codex f.1
  simp only [Function.comp, h, dif_pos, e]

/-- A bound for the numbers j of a pattern. -/
def bdN (D : Dat) : ℕ := (D.2.map fun f => f.1.1).foldr max 0

theorem le_foldr_max : ∀ {l : List ℕ} {k : ℕ}, k ∈ l → k ≤ l.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, k, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

theorem within_bdN (D : Dat) : Within (· < bdN D) (patx D) := by
  intro g hg
  obtain ⟨f, hf, h, rfl⟩ := mem_patx.mp hg
  have b : f.1.1 ≤ bdN D := le_foldr_max (List.mem_map_of_mem hf)
  simp only [factx]
  split_ifs with h1 h2
  · trivial
  · trivial
  · change f.1.1 - 5 < bdN D
    omega

/-! ### The tests -/

/-- The name of the product. -/
def mulN {I : Type v} [LinearOrder I] (j : ℕ) (L : Tm I) : Tm I := ((nrm L).take 1).map (mj j)

/-- The test of a fact on names. -/
def Tst (v : List (Tm ℕ)) (c : Cd) : Prop :=
  if c.1 < 4 then Test v c else if c.1 = 4 then (nrm (nmA v c.2.1)).length = 1 else mulN (c.1 - 5) (nmA v c.2.1) = nrm (nmA v c.2.2.1)

instance (v : List (Tm ℕ)) (c : Cd) : Decidable (Tst v c) := by unfold Tst; infer_instance

/-- The test of a pattern. -/
def IsCp (D : Dat) (v : List (Tm ℕ)) : Prop := ∀ f ∈ D.2, In D.1 f.1 → (Tst v f.1 ↔ f.2 = true)

instance (D : Dat) (v : List (Tm ℕ)) : Decidable (IsCp D v) := by unfold IsCp; infer_instance

/-- The terms that are used for n points and maps with j < N. -/
def termsN (N n : ℕ) : List (Nm ℕ) := (none :: (List.range (rb n)).map some).flatMap fun o =>
  (upto (List.range (pb (rb n) N)) (lb (rb n) N)).map fun l => (o, l)

/-- **The search space.** -/
def cnd (N n : ℕ) : List (List (Tm ℕ)) := words (upto (termsN N n) (rb n * vb n)) n

/-- The pattern has a copy along ω, as a program. -/
def Occ (D : Dat) : Prop := ∃ v ∈ cnd (bdN D) D.1, IsCp D v

instance (D : Dat) : Decidable (Occ D) := by unfold Occ; infer_instance

/-- The pattern has a copy along an order with m elements, as a program. -/
def OccFin (m : ℕ) (D : Dat) : Prop := ∃ v ∈ cnd (bdN D) D.1, IsCp D v ∧ Before D.1 m v

/-- If w is a copy below v, then v is below w. -/
def Sty (D : Dat) (v w : List (Tm ℕ)) : Prop := IsCp D w → Le D.1 w v → Le D.1 v w

instance (D : Dat) (v w : List (Tm ℕ)) : Decidable (Sty D v w) := by unfold Sty; infer_instance

/-- If w is a copy, then v is below w. -/
def Und (D : Dat) (v w : List (Tm ℕ)) : Prop := IsCp D w → Le D.1 v w

instance (D : Dat) (v w : List (Tm ℕ)) : Decidable (Und D v w) := by unfold Und; infer_instance

/-- v is a copy with the property R for all w in C. -/
def Good (R : Dat → List (Tm ℕ) → List (Tm ℕ) → Prop) (C : List (List (Tm ℕ))) (D : Dat) (v : List (Tm ℕ)) : Prop :=
  IsCp D v ∧ ∀ w ∈ C, R D v w

instance (R : Dat → List (Tm ℕ) → List (Tm ℕ) → Prop) [∀ D v w, Decidable (R D v w)] (C : List (List (Tm ℕ))) (D : Dat)
    (v : List (Tm ℕ)) : Decidable (Good R C D v) := @instDecidableAnd _ _ inferInstance inferInstance

/-- The good tuples of the search space. -/
def goodIn (R : Dat → List (Tm ℕ) → List (Tm ℕ) → Prop) [∀ D v w, Decidable (R D v w)] (D : Dat) : List (List (Tm ℕ)) :=
  (cnd (bdN D) D.1).filter fun v => decide (Good R (cnd (bdN D) D.1) D v)

/-- **The minimal copies along ω.** -/
def minCop (D : Dat) : List (List (Tm ℕ)) := goodIn Sty D

/-- **The least copy along ω**, if there is one. -/
def leastOf (D : Dat) : Option (List (Tm ℕ)) := (goodIn Und D).head?

/-- **The comparison of names**: is point a of the least copy of D smaller than point b of the least copy of D'? -/
def cmpName (D : Dat) (a : ℕ) (D' : Dat) (b : ℕ) : Bool := cmp (nmA ((leastOf D).getD []) a) (nmA ((leastOf D').getD []) b)

/-! ### They are right -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {n : ℕ}

theorem imul_name {I : Type v} [LinearOrder I] (j : ℕ) (L : Tm I) : imul r h j (pt r h L) = pt r h (mulN j L) := by
  rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm, mulN]
  have d := (nrm_iff _).mp (nrm_idem L)
  generalize nrm L = N at d
  match N, d with
  | [], _ => exact mul_zero' r h j
  | (o, l) :: N, d =>
    rw [imul_head r h j o l N d.2, pt_eq_iff]
    simp [nrm, mj, nf_idem]

theorem nrm_mulN {I : Type v} [LinearOrder I] (j : ℕ) (L : Tm I) : nrm (mulN j L) = mulN j L := by
  unfold mulN
  match nrm L with
  | [] => rfl
  | t :: N => simp [nrm, mj, nf_idem, MainMeasSum.put]

theorem ind_name {I : Type v} [LinearOrder I] (L : Tm I) : Ind r h (pt r h L) ↔ (nrm L).length = 1 := by
  rw [ind_iff]
  constructor
  · rintro ⟨t, e⟩
    rw [(pt_eq_iff r h _ _).mp e]; rfl
  · intro e
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp e
    exact ⟨t, by rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm, ht]⟩

theorem tst_iff (v : List (Tm ℕ)) {c : Cd} (hc : In n c) : Tst v c ↔ fholds r h (pts r h n v) (factx c hc) := by
  unfold Tst factx
  split_ifs
  · exact test_iff r h v hc
  · exact (ind_name r h _).symm
  · change _ ↔ imul r h _ (pt r h _) = pt r h _
    rw [imul_name, pt_eq_iff, nrm_mulN]

theorem isCp_iff (D : Dat) (v : List (Tm ℕ)) : IsCp D v ↔ Cop r h (patx D) (pts r h D.1 v) := by
  constructor
  · intro H g hg
    obtain ⟨f, hf, hi, rfl⟩ := mem_patx.mp hg
    exact (tst_iff r h v hi).symm.trans (H f hf hi)
  · intro H f hf hi
    exact (tst_iff r h v hi).trans (H _ (mem_patx.mpr ⟨f, hf, hi, rfl⟩))

/-- Low tables are in the search space. -/
theorem lw_cnd {N : ℕ} {T : List (Nm ℕ × (Fin n → ℕ))} (lw : Lw n N T) : ∃ v ∈ cnd N n, pts r h n v = ptT r h T := by
  refine ⟨List.ofFn fun a => nmT T a, mem_words.mpr ⟨List.length_ofFn, fun w hw => ?_⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw
    refine mem_upto.mpr ⟨?_, fun t ht => ?_⟩
    · have : ∀ T : List (Nm ℕ × (Fin n → ℕ)), (∀ y ∈ T, y.2 a ≤ vb n) → (nmT T a).length ≤ T.length * vb n := by
        intro T
        induction T with
        | nil => intro _; simp [nmT]
        | cons y T ih =>
          intro H
          have := ih fun z hz => H z (List.mem_cons_of_mem _ hz)
          have e : nmT (y :: T) a = List.replicate (y.2 a) y.1 ++ nmT T a := List.flatMap_cons
          rw [e, List.length_append, List.length_replicate, List.length_cons, Nat.add_mul]
          have := H y List.mem_cons_self
          omega
      exact (this T fun y hy => (lw.2 y hy).2.2.2 a).trans (Nat.mul_le_mul_right _ lw.1)
    · obtain ⟨x, hx, rfl, -⟩ := mem_nmT ht
      obtain ⟨h1, h2, h3, -⟩ := lw.2 x hx
      refine List.mem_flatMap.mpr ⟨x.1.1, ?_, List.mem_map.mpr ⟨x.1.2, mem_upto.mpr ⟨h2, fun k hk => List.mem_range.mpr (h3 k hk)⟩, rfl⟩⟩
      cases e : x.1.1 with
      | none => exact List.mem_cons_self
      | some i => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr (h1 i e)))
  · funext a
    simp [pts, nmA, ptT, List.getD_eq_getElem?_getD]

/-- Below every tuple along ω there is a tuple of the search space with the same facts. -/
theorem lower_cnd (N : ℕ) (x : Fin n → (plus r h).Iter ℕ) : ∃ v ∈ cnd N n, Alk r h r h (· < N) x (pts r h n v) ∧
    ∀ a, pts r h n v a ≤ x a := by
  obtain ⟨T, -, lw, al, le⟩ := lower_nat r h N x
  obtain ⟨v, hv, e⟩ := lw_cnd r h lw
  exact ⟨v, hv, e ▸ al, e ▸ le⟩

theorem cop_cnd (D : Dat) {x : Fin D.1 → (plus r h).Iter ℕ} (H : Cop r h (patx D) x) : ∃ v ∈ cnd (bdN D) D.1, IsCp D v ∧
    ∀ a, pts r h D.1 v a ≤ x a := by
  obtain ⟨v, hv, al, le⟩ := lower_cnd r h (bdN D) x
  exact ⟨v, hv, (isCp_iff r h D v).mpr (al.copy (within_bdN D) H), le⟩

/-- **The test for a copy along ω is right.** -/
theorem occ_iff (D : Dat) : Occ D ↔ ∃ x : Fin D.1 → (plus r h).Iter ℕ, Cop r h (patx D) x := by
  constructor
  · rintro ⟨v, -, H⟩; exact ⟨_, (isCp_iff r h D v).mp H⟩
  · rintro ⟨x, H⟩
    obtain ⟨v, hv, c, -⟩ := cop_cnd r h D H
    exact ⟨v, hv, c⟩

theorem in_all (D : Dat) : ∀ f ∈ patx D, f.1.In fun _ => True := fun f _ => by rcases f with ⟨f | a | ⟨j, a, b⟩, c⟩ <;> trivial

/-- **The same test is right for every infinite order.** -/
theorem occ_infinite {J : Type v} [LinearOrder J] [Infinite J] (D : Dat) :
    Occ D ↔ ∃ x : Fin D.1 → (plus r h).Iter J, Cop r h (patx D) x := by
  rw [occ_iff r h]
  constructor
  · rintro ⟨x, H⟩
    obtain ⟨y, s⟩ := alk_infinite r h r h (J := J) x
    exact ⟨y, s.copy (in_all D) H⟩
  · rintro ⟨x, H⟩
    obtain ⟨y, s⟩ := alk_infinite r h r h (J := ℕ) x
    exact ⟨y, s.copy (in_all D) H⟩

/-- **The list of minimal copies is right.** -/
theorem minCop_iff (D : Dat) (x : Fin D.1 → (plus r h).Iter ℕ) :
    IsMin r h (Cop r h (patx D)) x ↔ ∃ v ∈ minCop D, x = pts r h D.1 v := by
  constructor
  · intro m
    obtain ⟨v, hv, c, le⟩ := cop_cnd r h D m.1
    have e := m.2 _ ((isCp_iff r h D v).mp c) le
    refine ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true ⟨c, fun w _ hw l => ?_⟩⟩, e.symm⟩
    rw [le_iff r h] at l ⊢
    rw [e] at l ⊢
    rw [m.2 _ ((isCp_iff r h D w).mp hw) l]
    exact fun _ => le_rfl
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨-, hv⟩ := List.mem_filter.mp hv
    obtain ⟨c, H⟩ := of_decide_eq_true hv
    refine ⟨(isCp_iff r h D v).mp c, fun y hy l => ?_⟩
    obtain ⟨w, hw, cw, le⟩ := cop_cnd r h D hy
    have := (le_iff r h v w).mp (H w hw cw ((le_iff r h w v).mpr fun a => (le a).trans (l a)))
    exact funext fun a => le_antisymm (l a) ((this a).trans (le a))

theorem goodUnd (D : Dat) {v : List (Tm ℕ)} (hv : v ∈ goodIn Und D) : IsLeast' r h (patx D) (pts r h D.1 v) := by
  obtain ⟨-, hv⟩ := List.mem_filter.mp hv
  obtain ⟨c, H⟩ := of_decide_eq_true hv
  refine ⟨(isCp_iff r h D v).mp c, fun y hy a => ?_⟩
  obtain ⟨w, hw, cw, le⟩ := cop_cnd r h D hy
  exact ((le_iff r h v w).mp (H w hw cw) a).trans (le a)

/-- **The program for the least copy is right**: it finds names of the least copy if there is one, and nothing otherwise. -/
theorem leastOf_iff (D : Dat) : (∀ v, leastOf D = some v → IsLeast' r h (patx D) (pts r h D.1 v)) ∧
    ((∃ x : Fin D.1 → (plus r h).Iter ℕ, IsLeast' r h (patx D) x) → ∃ v, leastOf D = some v) := by
  constructor
  · intro v hv
    exact goodUnd r h D (List.mem_of_mem_head? hv)
  · rintro ⟨x, hx⟩
    obtain ⟨v, hv, c, le⟩ := cop_cnd r h D hx.1
    have : v ∈ goodIn Und D := List.mem_filter.mpr ⟨hv, decide_eq_true ⟨c, fun w _ hw => (le_iff r h v w).mpr fun a =>
      (le a).trans (hx.2 _ ((isCp_iff r h D w).mp hw) a)⟩⟩
    cases e : goodIn Und D with
    | nil => rw [e] at this; exact absurd this List.not_mem_nil
    | cons w C => exact ⟨w, by rw [leastOf, e]; rfl⟩

/-- For a closed pattern the program finds the least copy as soon as there is a copy. -/
theorem leastOf_full {D : Dat} (F : Full (patx D)) (ex : Occ D) : ∃ v, leastOf D = some v ∧ IsLeast' r h (patx D) (pts r h D.1 v) := by
  obtain ⟨v, e⟩ := (leastOf_iff r h D).2 (least_nat r h F ((occ_iff r h D).mp ex))
  exact ⟨v, e, (leastOf_iff r h D).1 v e⟩

/-- **The comparison of names is right.** -/
theorem cmpName_iff {D D' : Dat} {x : Fin D.1 → (plus r h).Iter ℕ} {y : Fin D'.1 → (plus r h).Iter ℕ} (hx : IsLeast' r h (patx D) x)
    (hy : IsLeast' r h (patx D') y) (a : Fin D.1) (b : Fin D'.1) : cmpName D a D' b = true ↔ x a < y b := by
  obtain ⟨v, e⟩ := (leastOf_iff r h D).2 ⟨x, hx⟩
  obtain ⟨w, e'⟩ := (leastOf_iff r h D').2 ⟨y, hy⟩
  rw [least_unique r h hx ((leastOf_iff r h D).1 v e), least_unique r h hy ((leastOf_iff r h D').1 w e'), cmpName, e, e']
  exact cmp_iff r h _ _

/-- **The test for a copy along an order with m elements is right.** -/
theorem occFin_iff (m : ℕ) (D : Dat) : OccFin m D ↔ ∃ x : Fin D.1 → (plus r h).Iter (Fin m), Cop r h (patx D) x := by
  have hσ : StrictMono (Fin.val : Fin m → ℕ) := fun _ _ l => l
  have shift (q : Fin D.1 → (plus r h).Iter (Fin m)) : Alk r h r h (fun _ => True) q fun a => (plus r h).ext hσ (q a) := by
    obtain ⟨T, t, rfl⟩ := exists_table r h q
    have := (alk_ren r h r h t Fin.val fun i _ j _ l => hσ l).2
    convert this using 2
    rw [ptT, ptT, ext_name, nmT_ren]
  constructor
  · rintro ⟨v, -, H, b⟩
    have ex (a : Fin D.1) : ∃ q : (plus r h).Iter (Fin m), (plus r h).ext hσ q = pts r h D.1 v a := by
      have l := (cmp_iff r h _ _).mp (b a a.2)
      rw [(pt_eq_iff r h (nmA v a) (nrm (nmA v a))).mpr (nrm_idem _).symm, before_iff r h _ m] at l
      obtain ⟨L', e⟩ := pull _ l
      refine ⟨pt r h L', ?_⟩
      rw [ext_name, e]
      exact (pt_eq_iff r h _ _).mpr (nrm_idem _)
    choose q hq using ex
    have s := shift q
    rw [show (fun a => (plus r h).ext hσ (q a)) = pts r h D.1 v from funext hq] at s
    exact ⟨q, s.symm.copy (in_all D) ((isCp_iff r h D v).mp H)⟩
  · rintro ⟨x, H⟩
    obtain ⟨v, hv, c, le⟩ := cop_cnd r h D ((shift x).copy (in_all D) H)
    refine ⟨v, hv, c, fun a ha => ?_⟩
    rw [cmp_iff r h]
    refine (le ⟨a, ha⟩).trans_lt ?_
    obtain ⟨L, e⟩ := all_named r h (x ⟨a, ha⟩)
    rw [← e, ext_name, before_iff r h _ m]
    intro t ht i hi
    obtain ⟨⟨o, k⟩, -, rfl⟩ := List.mem_map.mp ht
    cases o with
    | none => exact absurd hi (by simp [ren])
    | some j => rw [← Option.some.inj hi]; exact j.2

end

/-! ### They are primitive recursive -/

section
variable {α : Type*} [Primcodable α]

theorem mj_primrec : Primrec₂ (mj : ℕ → Nm ℕ → Nm ℕ) := by
  have : Primrec fun p : ℕ × Nm ℕ => ((p.2.1, p.2.2 ++ [p.1]) : Nm ℕ) :=
    Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp Primrec.fst (Primrec.const [])))
  exact nf_primrec.comp this

theorem take_one {A : Type*} (L : List A) : L.take 1 = (L.head?.map fun a => [a]).getD [] := by cases L <;> rfl

theorem mulN_primrec : Primrec₂ (mulN : ℕ → Tm ℕ → Tm ℕ) := by
  have hd : Primrec fun p : ℕ × Tm ℕ => (nrm p.2).head? := Primrec.list_head?.comp (nrm_pr.comp Primrec.snd)
  have : Primrec fun p : ℕ × Tm ℕ => ((nrm p.2).head?.map fun t => [mj p.1 t]).getD [] :=
    Primrec.option_getD.comp (Primrec.option_map hd (Primrec.list_cons.comp (mj_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const []))) (Primrec.const [])
  refine this.of_eq fun p => ?_
  rw [mulN, take_one]
  cases (nrm p.2).head? <;> rfl

theorem tst_primrec : PrimrecRel Tst := by
  have v : Primrec fun x : List (Tm ℕ) × Cd => x.1 := Primrec.fst
  have k : Primrec fun x : List (Tm ℕ) × Cd => x.2.1 := Primrec.fst.comp Primrec.snd
  have a : Primrec fun x : List (Tm ℕ) × Cd => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have b : Primrec fun x : List (Tm ℕ) × Cd => x.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have na := nmA_primrec v a
  have nb := nmA_primrec v b
  have t1 : PrimrecPred fun x : List (Tm ℕ) × Cd => (nrm (nmA x.1 x.2.2.1)).length = 1 :=
    pr_eq (Primrec.list_length.comp (nrm_pr.comp na)) (Primrec.const 1)
  have t2 : PrimrecPred fun x : List (Tm ℕ) × Cd => mulN (x.2.1 - 5) (nmA x.1 x.2.2.1) = nrm (nmA x.1 x.2.2.2.1) :=
    Primrec.eq.comp (mulN_primrec.comp (Primrec.nat_sub.comp k (Primrec.const 5)) na) (nrm_pr.comp nb)
  exact pr_if (pr_lt k (Primrec.const 4)) test_primrec (pr_if (pr_eq k (Primrec.const 4)) t1 t2)

theorem isCp_primrec : PrimrecRel IsCp := by
  have n : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have v : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.1.2 := Primrec.snd.comp Primrec.fst
  have c : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.2.1 := Primrec.fst.comp Primrec.snd
  have b : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.2.2 := Primrec.snd.comp Primrec.snd
  have c1 := Primrec.snd.comp c
  have c2 := Primrec.snd.comp c1
  have i : PrimrecPred fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => In x.1.1.1 x.2.1 :=
    (pr_lt (Primrec.fst.comp c1) n).and ((pr_lt (Primrec.fst.comp c2) n).and (pr_lt (Primrec.snd.comp c2) n))
  exact pr_all (P := fun (x : Dat × List (Tm ℕ)) f => In x.1.1 f.1 → (Tst x.2 f.1 ↔ f.2 = true))
    (Primrec.snd.comp Primrec.fst) (pr_imp i (pr_iff (tst_primrec.comp v c) (Primrec.eq.comp b (Primrec.const true))))

theorem bdN_primrec : Primrec bdN := by
  have m : Primrec fun D : Dat => D.2.map fun f => f.1.1 :=
    Primrec.list_map Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_foldr (h := fun (_ : Dat) (p : ℕ × ℕ) => max p.1 p.2) m (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- The bound for the powers. -/
theorem pb_primrec : Primrec₂ pb :=
  Primrec.nat_add.comp Primrec.snd (rb_primrec.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd))

theorem lb_primrec : Primrec₂ lb :=
  Primrec.nat_mul.comp pb_primrec (vb_primrec.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd))

theorem termsN_primrec : Primrec₂ termsN := by
  have rn : Primrec fun p : ℕ × ℕ => rb p.2 := rb_primrec.comp Primrec.snd
  have os : Primrec fun p : ℕ × ℕ => (none :: (List.range (rb p.2)).map some : List (Option ℕ)) :=
    Primrec.list_cons.comp (Primrec.const none)
      (Primrec.list_map (Primrec.list_range.comp rn) (Primrec.option_some.comp Primrec.snd))
  have ls : Primrec fun p : ℕ × ℕ => upto (List.range (pb (rb p.2) p.1)) (lb (rb p.2) p.1) :=
    upto_primrec.comp (Primrec.list_range.comp (pb_primrec.comp rn Primrec.fst)) (lb_primrec.comp rn Primrec.fst)
  refine Primrec.list_flatMap (g := fun (p : ℕ × ℕ) (o : Option ℕ) =>
    (upto (List.range (pb (rb p.2) p.1)) (lb (rb p.2) p.1)).map fun l => ((o, l) : Nm ℕ)) os ?_
  exact Primrec.list_map (f := fun z : (ℕ × ℕ) × Option ℕ => upto (List.range (pb (rb z.1.2) z.1.1)) (lb (rb z.1.2) z.1.1))
    (g := fun z l => ((z.2, l) : Nm ℕ)) (ls.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem cnd_primrec : Primrec₂ cnd :=
  words_primrec.comp (upto_primrec.comp termsN_primrec (Primrec.nat_mul.comp (rb_primrec.comp Primrec.snd) (vb_primrec.comp Primrec.snd)))
    Primrec.snd

theorem cndD : Primrec fun D : Dat => cnd (bdN D) D.1 := cnd_primrec.comp bdN_primrec Primrec.fst

/-- **Occurrence along ω is primitive recursive.** -/
theorem occ_primrec : PrimrecPred Occ :=
  pr_ex (P := fun D v => IsCp D v) cndD isCp_primrec

/-- **Occurrence along an order with m elements is primitive recursive**, in m and the pattern. -/
theorem occFin_primrec : PrimrecRel OccFin := by
  have D : Primrec fun x : (ℕ × Dat) × List (Tm ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have b : PrimrecPred fun x : (ℕ × Dat) × List (Tm ℕ) => Before x.1.2.1 x.1.1 x.2 := by
    refine pr_all_lt (P := fun (x : (ℕ × Dat) × List (Tm ℕ)) a => cmp (nmA x.2 a) [(some x.1.1, [])] = true) (Primrec.fst.comp D) ?_
    refine Primrec.eq.comp (cmp_pr.comp (nmA_primrec (Primrec.snd.comp Primrec.fst) Primrec.snd) ?_) (Primrec.const true)
    exact Primrec.list_cons.comp (Primrec.pair (Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const [])) (Primrec.const [])
  exact pr_ex (P := fun (x : ℕ × Dat) v => IsCp x.2 v ∧ Before x.2.1 x.1 v) (cndD.comp Primrec.snd)
    ((isCp_primrec.comp D Primrec.snd).and b)

theorem goodIn_primrec {R : Dat → List (Tm ℕ) → List (Tm ℕ) → Prop} [∀ D v w, Decidable (R D v w)]
    (hR : PrimrecPred fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => R x.1.2 x.1.1 x.2) : Primrec (goodIn R) := by
  have G : PrimrecRel fun (v : List (Tm ℕ)) (D : Dat) => Good R (cnd (bdN D) D.1) D v :=
    (isCp_primrec.comp Primrec.snd Primrec.fst).and
      (pr_all (P := fun (x : List (Tm ℕ) × Dat) w => R x.2 x.1 w) (cndD.comp Primrec.snd) hR)
  exact G.listFilter.comp cndD Primrec.id

/-- **The list of the minimal copies along ω is a primitive recursive function of the pattern.** -/
theorem minCop_primrec : Primrec minCop := by
  have D : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have v : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have w : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.2 := Primrec.snd
  exact goodIn_primrec (pr_imp (isCp_primrec.comp D w) (pr_imp (le_primrec (Primrec.fst.comp D) w v) (le_primrec (Primrec.fst.comp D) v w)))

/-- **The least copy is a primitive recursive function of the pattern.** -/
theorem leastOf_primrec : Primrec leastOf := by
  have D : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have v : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have w : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.2 := Primrec.snd
  exact Primrec.list_head?.comp (goodIn_primrec (pr_imp (isCp_primrec.comp D w) (le_primrec (Primrec.fst.comp D) v w)))

/-- **The comparison of names is primitive recursive.** -/
theorem cmpName_primrec : Primrec fun q : (Dat × ℕ) × (Dat × ℕ) => cmpName q.1.1 q.1.2 q.2.1 q.2.2 := by
  have nm : Primrec fun p : Dat × ℕ => nmA ((leastOf p.1).getD []) p.2 :=
    nmA_primrec (Primrec.option_getD.comp (leastOf_primrec.comp Primrec.fst) (Primrec.const [])) Primrec.snd
  exact cmp_pr.comp (nm.comp Primrec.fst) (nm.comp Primrec.snd)

end

end LogicUnity.CrossRepo.MainMeasExp
