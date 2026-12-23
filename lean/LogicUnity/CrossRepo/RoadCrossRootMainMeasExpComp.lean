import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpClo
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumFin

/-!
# The closure as a program, and the recovery theorem for patterns

* `clo_primrec`, `tyN_primrec`, `tyN_eq`: the closure of a tuple of names, and the pattern of all its facts, are primitive recursive.
* `closings`, `closings_spec`, `closings_primrec`: for each pattern a finite list of closed patterns that contain it; below each copy of the pattern along ω
  lies the restriction of the least copy of one of them.
* `isFull_iff`, `isFull_primrec`: whether a pattern is closed is decided by a primitive recursive test.
* `recover_facts`: a map between iterates is a shift iff it keeps the true facts of all finite tuples, with all j. `bounded_facts`: a bound for j is not enough.
-/

namespace LogicUnity.CrossRepo.MainMeasExp
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec norm_dec Nm nf nf_idem nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasMov (pr_all pr_ex pr_all_lt pr_ex_lt pr_imp pr_lt pr_le pr_eq)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### The closure -/

section
variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem ends_primrec : Primrec (ends : List β → List (List β)) :=
  Primrec.list_map (g := fun (L : List β) k => L.drop k) (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
    (Primrec.list_drop.comp Primrec.snd Primrec.fst)

theorem begs_primrec : Primrec (begs : List β → List (List β)) :=
  Primrec.list_map (g := fun (L : List β) k => L.take k) (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
    (Primrec.list_take.comp Primrec.snd Primrec.fst)

/-- **The closure is primitive recursive.** -/
theorem clo_primrec : Primrec (clo : List (Tm ℕ) → List (Tm ℕ)) := by
  have a : Primrec fun v : List (Tm ℕ) => v.flatMap fun L => ends (nrm L) :=
    Primrec.list_flatMap Primrec.id (ends_primrec.comp (nrm_pr.comp Primrec.snd))
  have b : Primrec fun v : List (Tm ℕ) => v.flatMap nrm := Primrec.list_flatMap Primrec.id (nrm_pr.comp Primrec.snd)
  have c : Primrec fun t : Nm ℕ => (begs t.2).map fun l => ([(t.1, l)] : Tm ℕ) :=
    Primrec.list_map (g := fun (t : Nm ℕ) l => ([(t.1, l)] : Tm ℕ)) (begs_primrec.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const []))
  have d : Primrec fun v : List (Tm ℕ) => (v.flatMap nrm).flatMap fun t => (begs t.2).map fun l => ([(t.1, l)] : Tm ℕ) :=
    Primrec.list_flatMap b (c.comp Primrec.snd)
  exact Primrec.list_append.comp Primrec.id (Primrec.list_append.comp a d)

theorem codes_primrec : Primrec₂ codes := by
  have rg : Primrec fun p : ℕ × ℕ => List.range p.2 := Primrec.list_range.comp Primrec.snd
  refine Primrec.list_flatMap (f := fun p : ℕ × ℕ => List.range (5 + p.1)) (g := fun p k => (List.range p.2).flatMap fun a =>
    (List.range p.2).flatMap fun b => (List.range p.2).map fun c => ((k, a, b, c) : Cd))
    (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.const 5) Primrec.fst)) ?_
  refine Primrec.list_flatMap (f := fun q : (ℕ × ℕ) × ℕ => List.range q.1.2) (g := fun q a =>
    (List.range q.1.2).flatMap fun b => (List.range q.1.2).map fun c => ((q.2, a, b, c) : Cd)) (rg.comp Primrec.fst) ?_
  refine Primrec.list_flatMap (f := fun q : ((ℕ × ℕ) × ℕ) × ℕ => List.range q.1.1.2) (g := fun q b =>
    (List.range q.1.1.2).map fun c => ((q.1.2, q.2, b, c) : Cd)) (rg.comp (Primrec.fst.comp Primrec.fst)) ?_
  refine Primrec.list_map (f := fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => List.range q.1.1.1.2) (g := fun q c =>
    ((q.1.1.2, q.1.2, q.2, c) : Cd)) (rg.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
  exact Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

/-- **All facts about the closure of v**, with maps j < N, as a program. -/
def tyN (N : ℕ) (v : List (Tm ℕ)) : Dat := allD N (clo v).length fun c => decide (Tst (clo v) c)

theorem tyN_primrec : Primrec₂ tyN := by
  have w : Primrec fun p : ℕ × List (Tm ℕ) => clo p.2 := clo_primrec.comp Primrec.snd
  have l : Primrec fun p : ℕ × List (Tm ℕ) => (clo p.2).length := Primrec.list_length.comp w
  refine Primrec.pair l (Primrec.list_map (g := fun (p : ℕ × List (Tm ℕ)) (c : Cd) => (c, decide (Tst (clo p.2) c)))
    (codes_primrec.comp Primrec.fst l) (Primrec.pair Primrec.snd ?_))
  exact (tst_primrec.comp (w.comp Primrec.fst) Primrec.snd).decide

end

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem pts_ptl (v : List (Tm ℕ)) : pts r h v.length v = ptl r h v := funext fun a => by
  simp [pts, nmA, ptl, List.getD_eq_getElem?_getD]

theorem patx_congr {N m : ℕ} {τ τ' : Cd → Bool} (H : ∀ c ∈ codes N m, τ c = τ' c) :
    (patx (allD N m τ) : List (Fx m × Bool)) = (patx (allD N m τ') : List (Fx m × Bool)) := by
  have : (codes N m).map (fun c => (c, τ c)) = (codes N m).map fun c => (c, τ' c) := List.map_congr_left fun c hc => by rw [H c hc]
  unfold allD
  rw [this]

/-- **The program gives the pattern of the closure.** -/
theorem tyN_eq (N : ℕ) (v : List (Tm ℕ)) : (patx (tyN N v) : List (Fx (clo v).length × Bool)) = ty r h N (ptl r h (clo v)) := by
  refine patx_congr fun c hc => ?_
  have hi := (mem_codes.mp hc).2
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ (sign_ty r h (ptl r h (clo v)) c hi).symm)
  rw [decide_eq_true_iff, ← pts_ptl]
  exact tst_iff r h (clo v) hi

/-- **The program for the closure is right**: the pattern is closed, and the points are a copy. -/
theorem tyN_full (N : ℕ) (v : List (Tm ℕ)) : Full (patx (tyN N v) : List (Fx (clo v).length × Bool)) ∧
    Cop r h (patx (tyN N v) : List (Fx (clo v).length × Bool)) (ptl r h (clo v)) := by
  rw [tyN_eq r h]
  exact ⟨ty_full r h N v, (cop_ty r h r h _).mpr fun _ _ => Iff.rfl⟩

/-- For seeds that are the first ones and all maps that occur, the closure is the least copy, and the program `leastOf` finds it. -/
theorem tyN_least {N : ℕ} {v : List (Tm ℕ)} (hN : Pw N v) (hv : ∀ i, Sd v i → ∀ k < i, Sd v k) :
    IsLeast' r h (patx (tyN N v) : List (Fx (clo v).length × Bool)) (ptl r h (clo v)) := by
  rw [tyN_eq r h]; exact closure_least r h hN hv

/-! ### The closed patterns that belong to a pattern -/

/-- The closed patterns for D: the closures of the copies in the search space. -/
def closings (D : Dat) : List Dat := ((cnd (bdN D) D.1).filter fun v => decide (IsCp D v)).map (tyN (bdN D))

/-- **Finitely many closed patterns are enough.** Each one on the list is closed, has a copy and contains D on its first points; and below each copy of D along ω
lies the restriction of the least copy of one of them. -/
theorem closings_spec (D : Dat) : (∀ Q ∈ closings D, Full (patx Q) ∧ Occ Q ∧ ∃ le : D.1 ≤ Q.1, ∀ f ∈ patx D, (f.1.map (Fin.castLE le), f.2) ∈ patx Q) ∧
    ∀ x : Fin D.1 → (plus r h).Iter ℕ, Cop r h (patx D) x → ∃ Q ∈ closings D, ∃ (le : D.1 ≤ Q.1) (X : Fin Q.1 → (plus r h).Iter ℕ),
      IsLeast' r h (patx Q) X ∧ Cop r h (patx D) (X ∘ Fin.castLE le) ∧ ∀ a, X (Fin.castLE le a) ≤ x a := by
  have part {v : List (Tm ℕ)} (hv : v ∈ cnd (bdN D) D.1) : ∃ le : D.1 ≤ (clo v).length, ptl r h (clo v) ∘ Fin.castLE le = pts r h D.1 v := by
    have len : v.length = D.1 := (mem_words.mp hv).1
    refine ⟨by rw [← len]; simp [clo], funext fun a => ?_⟩
    have ha : a.1 < v.length := by rw [len]; exact a.2
    change pt r h ((clo v)[a.1]'_) = pt r h (nmA v a)
    congr 1
    rw [List.getElem_of_eq (show clo v = v ++ _ from rfl), List.getElem_append_left ha]
    simp [nmA, List.getD_eq_getElem?_getD, ha]
  have sub {v : List (Tm ℕ)} (hv : v ∈ cnd (bdN D) D.1) (c : IsCp D v) : ∃ le : D.1 ≤ (clo v).length,
      ptl r h (clo v) ∘ Fin.castLE le = pts r h D.1 v ∧ ∀ f ∈ patx D, (f.1.map (Fin.castLE le), f.2) ∈ (patx (tyN (bdN D) v) : List (Fx (clo v).length × Bool)) := by
    obtain ⟨le, e⟩ := part hv
    refine ⟨le, e, fun f hf => ?_⟩
    have := (mem_ty r h (N := bdN D) (x := ptl r h (clo v)) (f := f.1.map (Fin.castLE le)) (b := f.2)).mpr
      ⟨in_map _ (within_bdN D f hf), by rw [fholds_map, e]; exact (isCp_iff r h D v).mp c f hf⟩
    rw [tyN_eq r h]
    exact this
  constructor
  · intro Q hQ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨hv, c⟩ := List.mem_filter.mp hv
    obtain ⟨le, -, s⟩ := sub hv (of_decide_eq_true c)
    obtain ⟨f1, f2⟩ := tyN_full r h (bdN D) v
    exact ⟨f1, (occ_iff r h _).mpr ⟨_, f2⟩, le, s⟩
  · intro x hx
    obtain ⟨v, hv, c, lx⟩ := cop_cnd r h D hx
    obtain ⟨le, e, s⟩ := sub hv c
    obtain ⟨f1, f2⟩ := tyN_full r h (bdN D) v
    obtain ⟨X, lX⟩ := least_nat r h f1 ⟨_, f2⟩
    refine ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨hv, decide_eq_true c⟩), le, X, lX, fun f hf => ?_, fun a => ?_⟩
    · rw [← fholds_map]; exact lX.1 _ (s f hf)
    · refine (lX.2 _ f2 (Fin.castLE le a)).trans ?_
      exact (congrFun e a).le.trans (lx a)

end

theorem closings_primrec : Primrec closings := by
  have G : PrimrecRel fun (v : List (Tm ℕ)) (D : Dat) => IsCp D v := isCp_primrec.comp Primrec.snd Primrec.fst
  have F : Primrec fun D : Dat => (cnd (bdN D) D.1).filter fun v => decide (IsCp D v) := G.listFilter.comp cndD Primrec.id
  exact Primrec.list_map F (tyN_primrec.comp (bdN_primrec.comp Primrec.fst) Primrec.snd)

/-! ### Is a pattern closed? -/

/-- The signed fact f shows that point a is built, if the points in S are. -/
def Shows (n : ℕ) (S : List ℕ) (a : ℕ) (f : Cd × Bool) : Prop :=
  f.2 = true ∧ In n f.1 ∧ ((f.1.1 = 4 ∧ f.1.2.1 = a) ∨
    (f.1.1 = 1 ∧ f.1.2.2.2 = a ∧ ((f.1.2.1 = a ∧ f.1.2.2.1 = a) ∨ (f.1.2.1 ∈ S ∧ f.1.2.2.1 ∈ S))))

instance (n : ℕ) (S : List ℕ) (a : ℕ) (f : Cd × Bool) : Decidable (Shows n S a f) := by unfold Shows; infer_instance

/-- The points built in k rounds. -/
def stage (D : Dat) : ℕ → List ℕ
  | 0 => []
  | k+1 => (List.range D.1).filter fun a => decide (∃ f ∈ D.2, Shows D.1 (stage D k) a f)

/-- If f and g say that two different points are indecomposable, then the pattern has a fact about their order. -/
def Dcd (D : Dat) (f g : Cd × Bool) : Prop := f.2 = true → g.2 = true → In D.1 f.1 → In D.1 g.1 →
  f.1.1 = 4 → g.1.1 = 4 → f.1.2.1 ≠ g.1.2.1 → ∃ k ∈ D.2, In D.1 k.1 ∧ k.1.1 = 0 ∧ k.1.2.1 = f.1.2.1 ∧ k.1.2.2.1 = g.1.2.1

instance (D : Dat) (f g : Cd × Bool) : Decidable (Dcd D f g) := by unfold Dcd; infer_instance

/-- **The test for a closed pattern.** -/
def IsFull (D : Dat) : Prop := (∀ a < D.1, a ∈ stage D D.1) ∧ ∀ f ∈ D.2, ∀ g ∈ D.2, Dcd D f g

instance (D : Dat) : Decidable (IsFull D) := by unfold IsFull; infer_instance

theorem mem_stage {D : Dat} {k a : ℕ} : a ∈ stage D (k+1) ↔ a < D.1 ∧ ∃ f ∈ D.2, Shows D.1 (stage D k) a f := by
  rw [stage, List.mem_filter, List.mem_range, decide_eq_true_iff]

theorem stage_step {D : Dat} {k m : ℕ} (H : ∀ a, a ∈ stage D k → a ∈ stage D m) : ∀ a, a ∈ stage D (k+1) → a ∈ stage D (m+1) := by
  intro a ha
  obtain ⟨h1, f, hf, h2, h3, h4⟩ := mem_stage.mp ha
  refine mem_stage.mpr ⟨h1, f, hf, h2, h3, h4.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.imp id fun ⟨b1, b2⟩ => ⟨H _ b1, H _ b2⟩⟩⟩

theorem stage_mono (D : Dat) : ∀ k, ∀ a, a ∈ stage D k → a ∈ stage D (k+1)
  | 0, _, ha => absurd ha List.not_mem_nil
  | k+1, a, ha => stage_step (stage_mono D k) a ha

/-- After as many rounds as there are points nothing new comes. -/
theorem stage_fix (D : Dat) : ∀ a, a ∈ stage D (D.1+1) → a ∈ stage D D.1 := by
  have key : ∀ k, (∀ a, a ∈ stage D (k+1) → a ∈ stage D k) ∨ k < (stage D (k+1)).toFinset.card := by
    intro k
    induction k with
    | zero =>
      by_cases c : ∀ a, a ∈ stage D 1 → a ∈ stage D 0
      · exact .inl c
      · push Not at c
        obtain ⟨a, ha, -⟩ := c
        exact .inr (Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr ha⟩)
    | succ k ih =>
      by_cases c : ∀ a, a ∈ stage D (k+1+1) → a ∈ stage D (k+1)
      · exact .inl c
      rcases ih with ih | ih
      · exact absurd (stage_step ih) c
      · push Not at c
        obtain ⟨a, ha, na⟩ := c
        have : (stage D (k+1)).toFinset.card < (stage D (k+1+1)).toFinset.card := Finset.card_lt_card
          ⟨fun x hx => List.mem_toFinset.mpr (stage_mono D _ x (List.mem_toFinset.mp hx)), fun s =>
            na (List.mem_toFinset.mp (s (List.mem_toFinset.mpr ha)))⟩
        exact .inr (by omega)
  rcases key D.1 with c | c
  · exact c
  · have : (stage D (D.1+1)).toFinset ⊆ Finset.range D.1 := fun a ha =>
      Finset.mem_range.mpr (mem_stage.mp (List.mem_toFinset.mp ha)).1
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    omega

/-- **The test is right.** -/
theorem isFull_iff (D : Dat) : IsFull D ↔ Full (patx D) := by
  have f4 {n : ℕ} {c : Cd} (hc : In n c) (e : c.1 = 4) : factx c hc = .ind ⟨_, hc.1⟩ := by
    rw [factx, if_neg (by omega), if_pos e]
  have f1 {n : ℕ} {c : Cd} (hc : In n c) (e : c.1 = 1) : factx c hc = .base (.sum ⟨_, hc.1⟩ ⟨_, hc.2.1⟩ ⟨_, hc.2.2⟩) := by
    simp [factx, fact, e]
  have f0 {n : ℕ} {c : Cd} (hc : In n c) (e : c.1 = 0) : factx c hc = .base (.lt ⟨_, hc.1⟩ ⟨_, hc.2.1⟩) := by
    simp [factx, fact, e]
  -- a fact of a given form has the matching code
  have inv {n : ℕ} {c : Cd} (hc : In n c) : (∀ a, factx c hc = .ind a → c.1 = 4 ∧ c.2.1 = a) ∧
      (∀ a b d, factx c hc = .base (.sum a b d) → c.1 = 1 ∧ c.2.1 = a ∧ c.2.2.1 = b ∧ c.2.2.2 = d) ∧
      ∀ a b, factx c hc = .base (.lt a b) → c.1 = 0 ∧ c.2.1 = a ∧ c.2.2.1 = b := by
    unfold factx fact
    refine ⟨fun a e => ?_, fun a b d e => ?_, fun a b e => ?_⟩ <;> split_ifs at e
    all_goals first
      | (cases e; done)
      | (cases e; exact ⟨by assumption, rfl⟩)
      | (cases e; exact ⟨by assumption, rfl, rfl⟩)
      | (cases e; exact ⟨by assumption, rfl, rfl, rfl⟩)
  have sound : ∀ k a, a ∈ stage D k → ∀ ha : a < D.1, Built (patx D) ⟨a, ha⟩ := by
    intro k
    induction k with
    | zero => exact fun a ha => absurd ha List.not_mem_nil
    | succ k ih =>
      intro a hs ha
      obtain ⟨-, ⟨c, b⟩, hf, h1, h2, h3⟩ := mem_stage.mp hs
      obtain rfl : b = true := h1
      have m := mem_patx.mpr ⟨_, hf, h2, rfl⟩
      rcases h3 with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · rw [f4 h2 e1] at m
        obtain rfl : c.2.1 = a := e2
        exact .ind _ m
      · rw [f1 h2 e1] at m
        obtain rfl : c.2.2.2 = a := e2
        rcases e3 with ⟨e3, e4⟩ | ⟨e3, e4⟩
        · have e3 : c.2.1 = c.2.2.2 := e3
          have e4 : c.2.2.1 = c.2.2.2 := e4
          refine .zero _ ?_
          simp only [e3, e4] at m
          exact m
        · exact .sum _ _ _ m (ih _ e3 h2.1) (ih _ e4 h2.2.1)
  have complete : ∀ a, Built (patx D) a → a.1 ∈ stage D D.1 := by
    intro a B
    induction B with
    | zero a m =>
      obtain ⟨f, hf, hi, e⟩ := mem_patx.mp m
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨c1, c2, c3, c4⟩ := (inv hi).2.1 _ _ _ e1.symm
      exact stage_fix D _ (mem_stage.mpr ⟨a.2, f, hf, e2.symm, hi, .inr ⟨c1, c4, .inl ⟨c2, c3⟩⟩⟩)
    | ind a m =>
      obtain ⟨f, hf, hi, e⟩ := mem_patx.mp m
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨c1, c2⟩ := (inv hi).1 _ e1.symm
      exact stage_fix D _ (mem_stage.mpr ⟨a.2, f, hf, e2.symm, hi, .inl ⟨c1, c2⟩⟩)
    | sum a b c m _ _ iha ihb =>
      obtain ⟨f, hf, hi, e⟩ := mem_patx.mp m
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨c1, c2, c3, c4⟩ := (inv hi).2.1 _ _ _ e1.symm
      exact stage_fix D _ (mem_stage.mpr ⟨c.2, f, hf, e2.symm, hi, .inr ⟨c1, c4, .inr ⟨c2 ▸ iha, c3 ▸ ihb⟩⟩⟩)
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨fun a => sound _ a (H1 a a.2) a.2, fun a b ne ha hb => ?_⟩
    obtain ⟨f, hf, hi, e⟩ := mem_patx.mp ha
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨g, hg, hi', e'⟩ := mem_patx.mp hb
    obtain ⟨e1', e2'⟩ := Prod.mk.inj e'
    obtain ⟨c1, c2⟩ := (inv hi).1 _ e1.symm
    obtain ⟨d1, d2⟩ := (inv hi').1 _ e1'.symm
    obtain ⟨k, hk, k1, k2, k3, k4⟩ := H2 f hf g hg e2.symm e2'.symm hi hi' c1 d1 fun q => ne (Fin.ext (c2.symm.trans (q.trans d2)))
    refine ⟨k.2, mem_patx.mpr ⟨k, hk, k1, Prod.ext ?_ rfl⟩⟩
    have a1 : (⟨k.1.2.1, k1.1⟩ : Fin D.1) = a := Fin.ext (k3.trans c2)
    have a2 : (⟨k.1.2.2.1, k1.2.1⟩ : Fin D.1) = b := Fin.ext (k4.trans d2)
    change _ = factx k.1 k1
    rw [f0 k1 k2, a1, a2]
  · rintro ⟨H1, H2⟩
    refine ⟨fun a ha => complete ⟨a, ha⟩ (H1 _), fun f hf g hg e e' hi hi' c d ne => ?_⟩
    obtain ⟨s, hs⟩ := H2 ⟨_, hi.1⟩ ⟨_, hi'.1⟩ (fun q => ne (congrArg Fin.val q)) (mem_patx.mpr ⟨f, hf, hi, Prod.ext (f4 hi c).symm e.symm⟩)
      (mem_patx.mpr ⟨g, hg, hi', Prod.ext (f4 hi' d).symm e'.symm⟩)
    obtain ⟨k, hk, k1, e2⟩ := mem_patx.mp hs
    obtain ⟨c1, c2, c3⟩ := (inv k1).2.2 _ _ (Prod.mk.inj e2).1.symm
    exact ⟨k, hk, k1, c1, c2, c3⟩

theorem mem_pr {α : Type*} [Primcodable α] {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a ∈ g a :=
  (pr_ex (P := fun a b => b = f a) hg (pr_eq Primrec.snd (hf.comp Primrec.fst))).of_eq fun a => by simp

theorem stage_primrec : Primrec₂ stage := by
  -- the relation between a point, the pattern and the last stage
  have f : Primrec fun x : (ℕ × (Dat × List ℕ)) × (Cd × Bool) => x.2.1 := Primrec.fst.comp Primrec.snd
  have a : Primrec fun x : (ℕ × (Dat × List ℕ)) × (Cd × Bool) => x.1.1 := Primrec.fst.comp Primrec.fst
  have S : Primrec fun x : (ℕ × (Dat × List ℕ)) × (Cd × Bool) => x.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have n : Primrec fun x : (ℕ × (Dat × List ℕ)) × (Cd × Bool) => x.1.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have k0 := Primrec.fst.comp f
  have k1 := Primrec.fst.comp (Primrec.snd.comp f)
  have k2 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp f))
  have k3 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp f))
  have sh : PrimrecPred fun x : (ℕ × (Dat × List ℕ)) × (Cd × Bool) => Shows x.1.2.1.1 x.1.2.2 x.1.1 x.2 :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true)).and
      (((pr_lt k1 n).and ((pr_lt k2 n).and (pr_lt k3 n))).and
        (((pr_eq k0 (Primrec.const 4)).and (pr_eq k1 a)).or
          ((pr_eq k0 (Primrec.const 1)).and ((pr_eq k3 a).and (((pr_eq k1 a).and (pr_eq k2 a)).or ((mem_pr k1 S).and (mem_pr k2 S)))))))
  have R : PrimrecRel fun (a : ℕ) (p : Dat × List ℕ) => ∃ f ∈ p.1.2, Shows p.1.1 p.2 a f :=
    pr_ex (P := fun (x : ℕ × (Dat × List ℕ)) f => Shows x.2.1.1 x.2.2 x.1 f)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) sh
  have g : Primrec₂ fun (D : Dat) (x : ℕ × List ℕ) => (List.range D.1).filter fun a => decide (∃ f ∈ D.2, Shows D.1 x.2 a f) :=
    R.listFilter.comp (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))
  refine (Primrec.nat_rec (f := fun _ : Dat => ([] : List ℕ)) (Primrec.const _) g).of_eq fun D k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp only [stage, ← ih]

/-- **Whether a pattern is closed is primitive recursive.** -/
theorem isFull_primrec : PrimrecPred IsFull := by
  have p1 : PrimrecPred fun D : Dat => ∀ a < D.1, a ∈ stage D D.1 :=
    pr_all_lt (P := fun (D : Dat) a => a ∈ stage D D.1) Primrec.fst
      (mem_pr Primrec.snd (stage_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.fst)))
  let E := ((Dat × (Cd × Bool)) × (Cd × Bool)) × (Cd × Bool)
  have D : Primrec fun x : E => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have cf : Primrec fun x : E => x.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have cg : Primrec fun x : E => x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ck : Primrec fun x : E => x.2.1 := Primrec.fst.comp Primrec.snd
  have inp {α : Type} [Primcodable α] {n : α → ℕ} {c : α → Cd} (hn : Primrec n) (hc : Primrec c) : PrimrecPred fun x => In (n x) (c x) :=
    (pr_lt (Primrec.fst.comp (Primrec.snd.comp hc)) hn).and ((pr_lt (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))) hn).and
      (pr_lt (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc))) hn))
  have last : PrimrecPred fun x : (Dat × (Cd × Bool)) × (Cd × Bool) => ∃ k ∈ x.1.1.2, In x.1.1.1 k.1 ∧ k.1.1 = 0 ∧ k.1.2.1 = x.1.2.1.2.1 ∧
      k.1.2.2.1 = x.2.1.2.1 :=
    pr_ex (P := fun (x : (Dat × (Cd × Bool)) × (Cd × Bool)) k => In x.1.1.1 k.1 ∧ k.1.1 = 0 ∧ k.1.2.1 = x.1.2.1.2.1 ∧ k.1.2.2.1 = x.2.1.2.1)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      ((inp (Primrec.fst.comp D) ck).and ((pr_eq (Primrec.fst.comp ck) (Primrec.const 0)).and
        ((pr_eq (Primrec.fst.comp (Primrec.snd.comp ck)) (Primrec.fst.comp (Primrec.snd.comp cf))).and
          (pr_eq (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ck))) (Primrec.fst.comp (Primrec.snd.comp cg))))))
  have D' : Primrec fun x : (Dat × (Cd × Bool)) × (Cd × Bool) => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have f' : Primrec fun x : (Dat × (Cd × Bool)) × (Cd × Bool) => x.1.2 := Primrec.snd.comp Primrec.fst
  have g' : Primrec fun x : (Dat × (Cd × Bool)) × (Cd × Bool) => x.2 := Primrec.snd
  have tr {α : Type} [Primcodable α] {c : α → Cd × Bool} (hc : Primrec c) : PrimrecPred fun x => (c x).2 = true :=
    Primrec.eq.comp (Primrec.snd.comp hc) (Primrec.const true)
  have fo {α : Type} [Primcodable α] {c : α → Cd × Bool} (hc : Primrec c) : PrimrecPred fun x => (c x).1.1 = 4 :=
    pr_eq (Primrec.fst.comp (Primrec.fst.comp hc)) (Primrec.const 4)
  have p2 := pr_all (P := fun (D : Dat) (f : Cd × Bool) => ∀ g ∈ D.2, f.2 = true → g.2 = true → In D.1 f.1 → In D.1 g.1 →
      f.1.1 = 4 → g.1.1 = 4 → f.1.2.1 ≠ g.1.2.1 → ∃ k ∈ D.2, In D.1 k.1 ∧ k.1.1 = 0 ∧ k.1.2.1 = f.1.2.1 ∧ k.1.2.2.1 = g.1.2.1) Primrec.snd
    (pr_all (P := fun (x : Dat × (Cd × Bool)) (g : Cd × Bool) => x.2.2 = true → g.2 = true → In x.1.1 x.2.1 → In x.1.1 g.1 →
      x.2.1.1 = 4 → g.1.1 = 4 → x.2.1.2.1 ≠ g.1.2.1 → ∃ k ∈ x.1.2, In x.1.1 k.1 ∧ k.1.1 = 0 ∧ k.1.2.1 = x.2.1.2.1 ∧ k.1.2.2.1 = g.1.2.1)
      (Primrec.snd.comp Primrec.fst)
      (pr_imp (tr f') (pr_imp (tr g') (pr_imp (inp D' (Primrec.fst.comp f')) (pr_imp (inp D' (Primrec.fst.comp g'))
        (pr_imp (fo f') (pr_imp (fo g') (pr_imp (pr_eq (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp f')))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp g')))).not last))))))))
  exact p1.and p2

/-! ### Recovery in terms of patterns -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I J : Type v} [LinearOrder I] [LinearOrder J]

/-- A shift keeps all facts, true or false. -/
theorem ext_alk {n : ℕ} {σ : I → J} (hσ : StrictMono σ) (x : Fin n → (plus r h).Iter I) :
    Alk r h r h (fun _ => True) x ((plus r h).ext hσ ∘ x) := by
  obtain ⟨T, t, rfl⟩ := exists_table r h x
  have := (alk_ren r h r h t σ fun i _ j _ l => hσ l).2
  have e : (plus r h).ext hσ ∘ ptT r h T = ptT r h (T.map fun x => (ren σ x.1, x.2)) := funext fun a => by
    change (plus r h).ext hσ (pt r h (nmT T a)) = pt r h _
    rw [ext_name, nmT_ren]
  rw [e]; exact this

/-- **A map between iterates is a shift iff it keeps the true facts of all finite tuples**, with all j. -/
theorem recover_facts (g : (plus r h).Iter I → (plus r h).Iter J) :
    (∀ (n : ℕ) (x : Fin n → (plus r h).Iter I) (f : Fx n), fholds r h x f → fholds r h (g ∘ x) f) ↔
      ∃ (σ : I → J) (hσ : StrictMono σ), g = (plus r h).ext hσ := by
  constructor
  · intro H
    refine (recover_plus r h g).mp ⟨fun p q => ?_, fun j p => ?_, ?_, fun p c => ?_⟩
    · exact (H 3 ![p, q, iadd r h p q] (.base (.sum 0 1 2)) rfl).symm
    · exact (H 2 ![p, imul r h j p] (.mul j 0 1) rfl).symm
    · exact H 1 ![pt r h [(none, [])]] (.base (.one 0)) rfl
    · exact H 1 ![p] (.base (.closed 0)) c
  · rintro ⟨σ, hσ, rfl⟩ n x f hf
    exact (ext_alk r h hσ x f (by rcases f with f | a | ⟨j, a, b⟩ <;> trivial)).mp hf

/-- **A bound for j is not enough**: for each N there is a map that is no shift and keeps all facts of all finite tuples with maps j < N, true or false. -/
theorem bounded_facts (I : Type v) [LinearOrder I] (N : ℕ) : ∃ g : (plus r h).Iter I → (plus r h).Iter I,
    (∀ (n : ℕ) (x : Fin n → (plus r h).Iter I), Alk r h r h (· < N) x (g ∘ x)) ∧
      ∀ (σ : I → I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  have T := tmap_pt r h (lift_nlt (I := I) N)
  let g := tmap r h (lift (I := I) N)
  have mono : StrictMono g := tmap_strict r h (lift_nlt N)
  have add : ∀ p q, g (iadd r h p q) = iadd r h (g p) (g q) := tmap_add r h (lift_nlt N)
  have mul : ∀ j < N, ∀ p, g (imul r h j p) = imul r h j (g p) := fun j hj =>
    tmap_mul_at r h (lift_nlt N) j fun o l => by simp [MainMeasSum.lift, skip, hj]
  have base (o : Option I) : g (pt r h [(o, [])]) = pt r h [(o, [])] := T _
  have zero : g (pt r h []) = pt r h [] := T _
  refine ⟨g, fun n x => ?_, ?_⟩
  · rintro ((⟨a, b⟩ | ⟨a, b, c⟩ | a | a) | a | ⟨j, a, b⟩) hN
    · exact mono.lt_iff_lt.symm
    · change iadd r h (x a) (x b) = x c ↔ iadd r h (g (x a)) (g (x b)) = g (x c)
      rw [← add, mono.injective.eq_iff]
    · change Closed r h (x a) ↔ Closed r h (g (x a))
      constructor
      · intro c
        rcases closed_cases r h c with e | ⟨o, e⟩
        · rw [e, zero]; exact closed_zero r h
        · rw [e, base]; exact closed_base r h o
      · intro c
        rcases closed_cases r h c with e | ⟨o, e⟩
        · rw [mono.injective (e.trans zero.symm)]; exact closed_zero r h
        · rw [mono.injective (e.trans (base o).symm)]; exact closed_base r h o
    · change x a = _ ↔ g (x a) = _
      rw [← base none, mono.injective.eq_iff, base]
    · change Ind r h (x a) ↔ Ind r h (g (x a))
      constructor
      · intro i
        obtain ⟨t, e⟩ := (ind_iff r h _).mp i
        rw [e, show g (pt r h [t]) = pt r h [lift N t] from T _]
        exact ind_pt r h _
      · rintro ⟨i1, i2⟩
        refine ⟨mono.lt_iff_lt.mp (zero.le.trans_lt i1), fun q hq q' hq' => mono.lt_iff_lt.mp ?_⟩
        rw [add]; exact i2 _ (mono hq) _ (mono hq')
    · have hj : j < N := hN
      change imul r h j (x a) = x b ↔ imul r h j (g (x a)) = g (x b)
      rw [← mul j hj, mono.injective.eq_iff]
  · intro σ hσ e
    have e := congrFun e (pt r h [(none, [N])])
    rw [show g (pt r h [(none, [N])]) = _ from T _, ext_name] at e
    have e := (pt_eq_iff r h _ _).mp e
    have e : [((none, norm [skip N N]) : Nm I)] = [(none, norm [N])] := e
    simp [MainMeasCalc.norm, MainMeasCalc.put, skip] at e

end

end LogicUnity.CrossRepo.MainMeasExp
