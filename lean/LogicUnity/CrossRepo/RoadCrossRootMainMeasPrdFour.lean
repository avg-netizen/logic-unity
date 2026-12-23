import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdRec

/-!
# Four relations are enough for recovery

`four_iff`: a map between iterates of (order, +, ·) is a renaming of the seeds by an increasing map iff it carries the true facts x + y = z, x·y = z and x^m = y,
and closed letters go to closed letters. Neither the order nor the two kinds of indecomposable points are needed, and no false facts. (The patterns of the level
use all seven relations: the order of the letters is needed for least copies, and the letters are given by the indecomposable points.)
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasSum (Tm ev ex Fine Over)
open LogicUnity.CrossRepo.MainMeasExp (mj nlt_iff)
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nf_idem nf_iff nlt ren nlt_ren)
open LogicUnity.CrossRepo.MainMeasFin
open RnKunenCoiterationFodor (Pt)

set_option autoImplicit false

universe u v w

/-- Every letter is replaced. -/
def gx {I : Type v} {J : Type w} (G : Nm I → Nm J) (N : Tx I) : Tx J := N.map (List.map G)

section
variable {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

omit [LinearOrder J] in
theorem tst_at {M M' : ℕ → Tx I} {k a b d : ℕ} (e0 : M a = M' 0) (e1 : M b = M' 1) (e2 : M d = M' 2) : tst M (k, a, b, d) ↔ tst M' (k, 0, 1, 2) := by
  unfold tst
  simp only [e0, e1, e2]

/-- **A map of letters that keeps their order keeps the tests of the facts of the kinds 0 to 4.** -/
theorem tst_gx {G : Nm I → Nm J} (hG : ∀ a b, nlt (G a) (G b) = true ↔ nlt a b = true) (N : ℕ → Tx I) (c : Cd) :
    tst (fun a => gx G (N a)) c ↔ tst N c := by
  obtain ⟨k, a, b, d⟩ := c
  let l := (N a).flatten ++ ((N b).flatten ++ (N d).flatten)
  obtain ⟨A, eA⟩ := as_sub (N a) l (List.subset_append_left _ _)
  obtain ⟨B, eB⟩ := as_sub (N b) l ((List.subset_append_left _ _).trans (List.subset_append_right _ _))
  obtain ⟨C, eC⟩ := as_sub (N d) l ((List.subset_append_right _ _).trans (List.subset_append_right _ _))
  generalize (fun k => l.getD k (none, [])) = τ at eA eB eC
  have key := tst_tr (τ := fun a => G (τ a)) (τ' := τ) (S := fun _ => True) (fun a b _ _ => hG _ _) (w := fun i => if i = 0 then A else if i = 1 then B else C)
    (c := (k, 0, 1, 2)) fun _ _ _ _ _ _ => trivial
  have e (W : Wd) : sub (fun a => G (τ a)) W = gx G (sub τ W) := by simp [gx, sub, Function.comp_def]
  have s1 := tst_at (M := fun a => gx G (N a)) (M' := fun i => sub (fun a => G (τ a)) (if i = 0 then A else if i = 1 then B else C)) (k := k) (a := a) (b := b)
    (d := d) (by rw [← eA, ← e]; rfl) (by rw [← eB, ← e]; rfl) (by rw [← eC, ← e]; rfl)
  have s2 := tst_at (M := N) (M' := fun i => sub τ (if i = 0 then A else if i = 1 then B else C)) (k := k) (a := a) (b := b) (d := d) eA.symm eB.symm eC.symm
  exact s1.trans (key.trans s2.symm)

/-- **Maps of letters**: order, closed letters and powers determine a renaming. -/
theorem letters_ren {G : Nm I → Nm J} (G0 : G (fn 0) = fn 0) (Glt : ∀ {τ τ'}, nlt τ τ' = true → nlt (G τ) (G τ') = true)
    (Gcl : ∀ i, (G (some i, [])).2 = []) (Gmj : ∀ {τ j}, G (fn j) = fn j → G (mj j τ) = mj j (G τ)) :
    ∃ σ : I → J, StrictMono σ ∧ ∀ τ, nf τ = τ → G τ = ren σ τ := by
  have Gfn (j : ℕ) : G (fn j) = fn j := by
    induction j with
    | zero => exact G0
    | succ j ih => rw [← mj_zero, Gmj G0, ih, mj_zero]
  have sd (i : I) : ∃ j : J, G (some i, []) = (some j, []) := by
    have l : nlt (fn 0) (G (some i, [])) = true := by rw [← G0]; exact Glt rfl
    have c := Gcl i
    generalize G (some i, []) = ρ at *
    obtain ⟨_ | j, l'⟩ := ρ
    · simp only at c; subst c
      rw [show ((none, []) : Nm J) = fn 0 from rfl, nlt_irrefl] at l; exact absurd l Bool.false_ne_true
    · exact ⟨j, Prod.ext rfl c⟩
  choose σ hσ using sd
  refine ⟨σ, fun i i' l => ?_, ?_⟩
  · have := Glt (τ := (some i, [])) (τ' := (some i', [])) ((nlt_iff _ _).mpr (.inl l))
    rw [hσ, hσ, nlt_iff] at this
    exact this.resolve_right fun c => lt_irrefl _ c.2
  · rintro ⟨o, l⟩
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      cases o with
      | none => exact G0
      | some i => exact hσ i
    | append_singleton l k ih =>
      intro n
      have n' : nf (o, l) = (o, l) := (nf_iff _).mpr (List.pairwise_append.mp ((nf_iff _).mp n)).1
      have e : mj k (o, l) = (o, l ++ [k]) := n
      rw [← e, Gmj (Gfn k), ih n', ren_mj]

variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ')

theorem add_self {p : (times r h).Iter I} (q : Add r h p p p) : p = ptx r h [] := by
  obtain ⟨N, rfl⟩ := ptx_onto r h p
  rw [addx_iff] at q
  obtain ⟨F, s, g, a1, a2, a3⟩ := three r h (addx N N) N []
  rw [eq_fine r h g a1 a2, addx, evx_append] at q
  rw [eq_fine r h g a2 a3]
  exact add_left_cancel (q.trans (add_zero _).symm)

theorem add_eq {A B : Tx I} {p : (times r h).Iter I} (H : Add r h (ptx r h A) (ptx r h B) p) : p = ptx r h (A ++ B) := by
  obtain ⟨C, rfl⟩ := ptx_onto r h p
  exact ((addx_iff r h _ _ _).mp H).symm

theorem mul_eq {A B : Tm I} {p : (times r h).Iter I} (H : Mul r h (ptx r h [A]) (ptx r h [B]) p) : p = ptx r h [A ++ B] := by
  obtain ⟨C, rfl⟩ := ptx_onto r h p
  exact ((mulx_iff r h _ _ _).mp H).symm.trans (mul_one_word r h A B)

/-- 1 is given by products. -/
theorem one_of {p : (times r h).Iter I} {t : Nm I} (q1 : Mul r h p p p) (q2 : Mul r h p (ptx r h [[t]]) (ptx r h [[t]])) : p = ptx r h [[]] := by
  obtain ⟨A, rfl⟩ := ptx_onto r h p
  rw [mulx_iff] at q1 q2
  obtain ⟨F, s, f, a1, a2, a3⟩ := three r h (mulx A A) (A ++ mulx A [[t]]) [[t], []]
  have sA : MainMeasSum.supp A.flatten ⊆ F := (supp_mono (by rw [List.flatten_append]; exact List.subset_append_left _ _)).trans a2
  have sB : MainMeasSum.supp (mulx A [[t]]).flatten ⊆ F := (supp_mono (by rw [List.flatten_append]; exact List.subset_append_right _ _)).trans a2
  have sC : MainMeasSum.supp ([[t]] : Tx I).flatten ⊆ F := (supp_mono (by simp)).trans a3
  have sD : MainMeasSum.supp ([[]] : Tx I).flatten ⊆ F := (supp_mono (by simp)).trans a3
  rw [eq_fine r h f a1 sA, mul_sub h _ _ f sA sA] at q1
  rw [eq_fine r h f sB sC, mul_sub h _ _ f sA sC] at q2
  rw [eq_fine r h f sA sD, evx_one, ev, opow_zero]
  by_cases z : evx s A = 0
  · rw [z, zero_mul, evx_one] at q2
    exact absurd q2.symm (opow_ne_zero _ omega0_ne_zero)
  · exact mul_left_cancel₀ z (q1.trans (mul_one _).symm)

/-- **The order of letters is given by products**: x·y = y iff x < y. -/
theorem let_abs (a b : Nm I) : Mul r h (ptx r h [[a]]) (ptx r h [[b]]) (ptx r h [[b]]) ↔ nlt a b = true := by
  rw [mulx_iff, mul_one_word]
  obtain ⟨F, s, g, c1, c2, -⟩ := three r h [[a] ++ [b]] [[b]] []
  have oa := over_fl c1 _ List.mem_cons_self a (by simp)
  have ob := over_fl c1 _ List.mem_cons_self b (by simp)
  rw [eq_fine r h g c1 c2, evx_one, evx_one, opow_right_inj one_lt_omega0, MainMeasSum.ev_append, ev_let h g oa, ev_let h g ob, MainMeasSum.ex_right h g a b oa ob]
  constructor
  · intro e
    by_contra c
    have : ω ^ ex s b < ω ^ ex s a + ω ^ ex s b :=
      (opow_le_opow_right omega0_pos (not_lt.mp c)).trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
    exact this.ne' e
  · intro l
    exact add_omega0_opow ((opow_lt_opow_iff_right one_lt_omega0).mpr l)

/-- The map keeps the true facts of the four relations. -/
def Four (g : (times r h).Iter I → (times r' h').Iter J) : Prop :=
  (∀ p q t, Add r h p q t → Add r' h' (g p) (g q) (g t)) ∧ (∀ p q t, Mul r h p q t → Mul r' h' (g p) (g q) (g t)) ∧
    (∀ p q t, PwT r h p q t → PwT r' h' (g p) (g q) (g t)) ∧ ∀ p, IndA r h p → IndM r h p → ClT r h p → ClT r' h' (g p)

/-- Letters go to letters, by a renaming. -/
theorem four_letters {g : (times r h).Iter I → (times r' h').Iter J} (H : Four r h r' h' g) :
    ∃ σ : I → J, StrictMono σ ∧ ∀ τ, g (ptx r h [[τ]]) = ptx r' h' [[ren σ τ]] := by
  obtain ⟨hA, hM, hP, hC⟩ := H
  have ex (τ : Nm I) : ∃ ρ : Nm J, nf ρ = ρ ∧ g (ptx r h [[τ]]) = ptx r' h' [[ρ]] := by
    obtain ⟨ρ, j, e, -, -⟩ := hP (ptx r h [[τ]]) (ptx r h [[fn 0]]) (ptx r h [[mj 0 τ]]) ⟨τ, 0, rfl, rfl, rfl⟩
    exact ⟨nf ρ, nf_idem ρ, e.trans (ptx_nf r' h' ρ)⟩
  choose G nG eG using ex
  have em (τ : Nm I) (j : ℕ) : Em (G τ) (G (fn j)) (G (mj j τ)) := by
    have := hP (ptx r h [[τ]]) (ptx r h [[fn j]]) (ptx r h [[mj j τ]]) ⟨τ, j, rfl, rfl, rfl⟩
    rwa [eG, eG, eG, let_pw r' h' (nG _) (nG _) (nG _)] at this
  have G0 : G (fn 0) = fn 0 := by
    obtain ⟨j, e1, e2⟩ := em (fn 0) 0
    obtain ⟨k, e3, -⟩ := em (fn 0) 1
    rw [mj_zero, e1] at e2
    rw [show (fn (0+1) : Nm I) = fn 1 from rfl, e3] at e2
    rw [e1, (mj_fin e2).1]
  have Gmj {τ : Nm I} {j : ℕ} (ej : G (fn j) = fn j) : G (mj j τ) = mj j (G τ) := by
    obtain ⟨i, e1, e2⟩ := em τ j
    rw [e2, ← fn_inj (ej.symm.trans e1)]
  have Glt {τ τ' : Nm I} (l : nlt τ τ' = true) : nlt (G τ) (G τ') = true := by
    have := hM _ _ _ ((let_abs r h τ τ').mpr l)
    rw [eG, eG] at this
    exact (let_abs r' h' _ _).mp this
  have Gcl (i : I) : (G (some i, [])).2 = [] := by
    have := hC (ptx r h [[(some i, [])]]) (indA_one r h _) (indM_let r h _) ((let_cl r h rfl).mpr rfl)
    rw [eG] at this
    exact (let_cl r' h' (nG _)).mp this
  obtain ⟨σ, mono, hσ⟩ := letters_ren G0 Glt Gcl Gmj
  refine ⟨σ, mono, fun τ => ?_⟩
  rw [ptx_nf r h τ, eG, hσ _ (nf_idem τ)]; exact (ptx_nf r' h' (ren σ τ)).symm

theorem four_ren {g : (times r h).Iter I → (times r' h').Iter J} (H : Four r h r' h' g) :
    ∃ σ : I → J, StrictMono σ ∧ ∀ N, g (ptx r h N) = ptx r' h' (rnx σ N) := by
  obtain ⟨σ, mono, Gn⟩ := four_letters r h r' h' H
  obtain ⟨hA, hM, -, -⟩ := H
  have g0 : g (ptx r h []) = ptx r' h' [] := add_self r' h' (hA _ _ _ ((addx_iff r h _ _ _).mpr rfl))
  -- 1 goes to 1
  have g1 : g (ptx r h [[]]) = ptx r' h' [[]] := by
    have q1 := hM (ptx r h [[]]) (ptx r h [[]]) (ptx r h [[]]) ((mulx_iff r h _ _ _).mpr (mul_one_word r h [] []))
    have q2 := hM (ptx r h [[]]) (ptx r h [[fn 0]]) (ptx r h [[fn 0]]) ((mulx_iff r h _ _ _).mpr (mul_one_word r h [] [fn 0]))
    rw [Gn (fn 0)] at q2
    exact one_of r' h' q1 q2
  have gL (L : Tm I) : g (ptx r h [L]) = ptx r' h' [L.map (ren σ)] := by
    induction L with
    | nil => exact g1
    | cons t L ih =>
      have := hM (ptx r h [[t]]) (ptx r h [L]) (ptx r h [t :: L]) ((mulx_iff r h _ _ _).mpr (mul_one_word r h [t] L))
      rw [Gn t, ih] at this
      exact mul_eq r' h' (A := [ren σ t]) (B := L.map (ren σ)) this
  refine ⟨σ, mono, fun N => ?_⟩
  induction N with
  | nil => exact g0
  | cons L N ih =>
    have := hA (ptx r h [L]) (ptx r h N) (ptx r h (L :: N)) ((addx_iff r h _ _ _).mpr rfl)
    rw [gL L, ih] at this
    exact add_eq r' h' (A := [L.map (ren σ)]) (B := rnx σ N) this

theorem ren_four {g : (times r h).Iter I → (times r' h').Iter J} {σ : I → J} (mono : StrictMono σ) (e : ∀ N, g (ptx r h N) = ptx r' h' (rnx σ N)) :
    Four r h r' h' g := by
  have T := tst_gx (G := ren σ) (fun a b => by rw [nlt_ren mono])
  refine ⟨fun p q t H => ?_, fun p q t H => ?_, ?_, ?_⟩
  · obtain ⟨A, rfl⟩ := ptx_onto r h p
    obtain ⟨B, rfl⟩ := ptx_onto r h q
    obtain ⟨C, rfl⟩ := ptx_onto r h t
    rw [e, e, e, addx_iff]
    rw [addx_iff] at H
    rw [← (ren_eq r h r' h' mono _ _).mpr H, addx, addx, rnx, rnx, rnx, List.map_append]
  · obtain ⟨A, rfl⟩ := ptx_onto r h p
    obtain ⟨B, rfl⟩ := ptx_onto r h q
    obtain ⟨C, rfl⟩ := ptx_onto r h t
    rw [e, e, e, mulx_iff, ← eqx_iff]
    rw [mulx_iff, ← eqx_iff] at H
    exact (T (fun i => if i = 0 then A else if i = 1 then B else C) (2, 0, 1, 2)).mpr H
  · rintro _ _ _ ⟨t, j, rfl, rfl, rfl⟩
    rw [e, e, e]
    exact ⟨ren σ t, j, rfl, rfl, rfl⟩
  · intro p a m c
    obtain ⟨t, n, rfl⟩ := (letter_iff r h p).mp ⟨a, m⟩
    rw [e]
    exact (let_cl r' h' (show nf (ren σ t) = ren σ t from congrArg (ren σ) n)).mpr ((let_cl r h n).mp c)

/-- **Sums, products, powers by marks and closed letters are enough for recovery.** -/
theorem four_iff (g : (times r h).Iter I → (times r' h').Iter J) :
    Four r h r' h' g ↔ ∃ σ : I → J, StrictMono σ ∧ ∀ N, g (ptx r h N) = ptx r' h' (rnx σ N) :=
  ⟨four_ren r h r' h', fun ⟨_, m, e⟩ => ren_four r h r' h' m e⟩

end

end LogicUnity.CrossRepo.MainMeasPrd
