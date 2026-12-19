import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonGridIdentity

namespace LogicUnity.CrossRepo.DotWilkenBridgeEvalCone
open Ordinal Order
open Wilken2021 hiding EvalCall evalStep evalO evalPlan
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation (O)
open Wilken2021W25Evaluator (EvalCall evalStep evalO)
noncomputable section

private abbrev PrincipalValue := {b : O // IsAddPrincipal b}

private def multiplier (s : List O) : O :=
  if IsAddPrincipal (evalStep s).2 then (evalStep s).2 else 1

private theorem multiplier_principal (s : List O) : IsAddPrincipal (multiplier s) := by
  unfold multiplier
  split
  · assumption
  · exact ⟨isPrincipal_add_one,one_ne_zero⟩

private def valueBody (s : List O) (rec : ∀ r, EvalCall r s → PrincipalValue) : PrincipalValue :=
  let b := multiplier s
  if e : ∃ r, EvalCall r s then
    let v := rec e.choose e.choose_spec
    ⟨v.val*b,eval_mul_principal v.property (multiplier_principal s)⟩
  else ⟨b,multiplier_principal s⟩

private def valueAcc (s : List O) (h : Acc EvalCall s) : PrincipalValue :=
  Acc.rec (motive := fun _ _ => PrincipalValue) (fun x _ ih => valueBody x ih) h

private theorem valueAcc_eq (s : List O) (h : Acc EvalCall s) :
    valueAcc s h=valueBody s (fun r e => valueAcc r (h.inv e)) := by cases h; rfl

private theorem eval_definitional (s : List O) :
    evalO s=(if h : Acc EvalCall s then (valueAcc s h).val else 1) := rfl

/-- Arithmetic closure of evaluation on any invariant cone of actual
calls, even if the starting list is not accepted by the TS grammar.
The obligation is about selected multipliers, not about the value. -/
theorem eval_below_of_call_cone {a : O} (a1 : 1 < a) (A : IsPrincipal (·*·) a)
    {Q : List O → Prop} (step : ∀ {r s}, Q s → EvalCall r s → Q r)
    (mul : ∀ s, Q s → (evalStep s).2 < a) {s : List O} (S : Q s) :
    evalO s < a := by
  rw [eval_definitional]
  split
  · rename_i h
    revert S
    induction h with
    | intro s ps ih =>
      intro S
      rw [valueAcc_eq]
      have b : multiplier s < a := by
        unfold multiplier
        split
        · exact mul s S
        · exact a1
      unfold valueBody
      dsimp only
      split
      · rename_i e
        exact A (ih e.choose e.choose_spec (step S e.choose_spec)) b
      · exact b
  · exact a1

open DotWilkenBridgePaperEnumeration (all_earlier_relative_caps_lt_epsilon_below_BHO)

def Below (a : O) (s : List O) : Prop := ∀ x∈s, x < a

private theorem below_getLast {a d : O} {s : List O} (S : Below a s) (D : d < a) :
    s.getLast?.getD d < a := by
  cases h : s.getLast? with
  | none => exact D
  | some y => exact S _ (List.mem_of_getLast? h)

private theorem trunc_mu_le (t a b : O) : truncMNF (muBase t a) b ≤ muBase t a := by
  let x := muBase t a
  have hp : IsAddPrincipal x := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  let l := (mnfFactors x).takeWhile fun y => decide (b ≤ y)
  obtain ⟨r,hr⟩ : l <+: mnfFactors x := List.takeWhile_prefix _
  have hn := mnf_normal x
  have he := mnf_prod hp
  rw [←hr,List.prod_append] at he
  rw [←hr] at hn
  have sub := List.sublist_append_right l r
  have h : InMNF r := ⟨hn.1.sublist sub,fun y hy => hn.2 y (sub.subset hy)⟩
  change l.prod ≤ x
  have hr1 := Order.one_le_iff_ne_zero.mpr (mnf_prod_principal h).2
  exact (by simpa using mul_le_mul_of_nonneg_left hr1 (show 0 ≤ l.prod from zero_le) : l.prod ≤ l.prod*r.prod).trans he.le

theorem skim_below_bho_epsilon {a : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1)
    (t b : O) : ∀ x < a, Below a (skAt t b x) := by
  intro x
  induction x using (InvImage.wf (fun x => arg0 (baseΩ t) x) Ordinal.lt_wf).induction with
  | h x IH =>
    intro X
    rw [skAt.eq_def]
    split
    · rename_i data
      dsimp only
      have le := trunc_mu_le t x b
      have u : skimNext t b x < a := le.trans_lt
        (all_earlier_relative_caps_lt_epsilon_below_BHO data.1 data.2.1 A data.2.2.1 X H).1
      split
      · rename_i q
        have d := evalArgDrop data.1 data.2.1 data.2.2.1 data.2.2.2.1
          q.1 q.2 le
        intro y Y
        rcases List.mem_cons.1 Y with rfl|Y
        · exact X
        · exact IH _ d u _ Y
      · intro y Y
        simp at Y
        rcases Y with rfl|rfl
        · exact X
        · exact u
    · intro y Y
      simp at Y
      exact Y.symm ▸ X

theorem mts_below {t g b a : O} (G : g < a) (B : b < a) : Below a (mts t g b) := by
  induction b using Ordinal.lt_wf.induction with
  | h b IH =>
    rw [mts.eq_def]
    split
    · rename_i ex
      have m := (Nat.find_spec ex).2.1
      intro y Y
      rcases List.mem_append.1 Y with Y|Y
      · exact IH _ m (m.trans B) _ Y
      · simp at Y
        exact Y.symm ▸ B
    · intro y Y
      simp at Y
      exact Y.symm ▸ G

theorem hOp_below_bho_epsilon {a g b : O} {s : List O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (G : g < a) (B : b < a) (S : Below a s) :
    Below a (hOp b s g) := by
  unfold hOp
  split
  · dsimp only
    let p := (mts (evalBase g) g b).dropLast
    have mp : Below a p := fun y Y => mts_below G B _ (List.dropLast_subset _ Y)
    intro y Y
    simp only [List.mem_append] at Y
    rcases Y with (Y|Y)|Y
    · exact S _ Y
    · exact mp _ (List.dropLast_subset _ Y)
    · let z := p.getLast?.getD g
      exact skim_below_bho_epsilon A H (evalBase z) b z (below_getLast mp G) _ Y
  · split
    · intro y Y
      rcases List.mem_append.1 Y with Y|Y
      · exact S _ Y
      · exact skim_below_bho_epsilon A H (evalBase g) b g G _ Y
    · intro y Y
      rcases List.mem_append.1 Y with Y|Y
      · exact S _ Y
      · simp at Y
        exact Y.symm ▸ G

private theorem factor_product_le {b : O} : (mnfFactors b).prod ≤ max b 1 := by
  have E : (mnfFactors b).prod=ω^log ω b := by
    unfold mnfFactors
    exact (@Classical.choose_spec (List O) (fun s => InMNF s ∧ s.prod=ω^log ω b ∧
      ∀ x∈s, x ≤ ω^ω^log ω (log ω b)) _).2.1
  rw [E]
  by_cases Z : b=0
  · simp [Z,log_zero_right]
  · exact (opow_log_le_self _ Z).trans (le_max_left _ _)

private theorem product_ge_one_of_factors {s : List O} (N : ∀ b∈s, 1 ≤ b) : 1 ≤ s.prod := by
  induction s with
  | nil => simp
  | cons b s ih =>
    rw [List.prod_cons]
    exact (N _ (by simp)).trans (le_mul_of_one_le_right zero_le (ih (fun x X => N x (by simp [X]))))

private theorem factor_le_prod {s : List O} (N : ∀ b∈s, 1 ≤ b) {y : O}
    (Y : y∈s) : y ≤ s.prod := by
  induction s with
  | nil => simp at Y
  | cons b s ih =>
    rw [List.prod_cons]
    have n : ∀ z∈s, 1 ≤ z := fun z Z => N z (by simp [Z])
    rcases List.mem_cons.1 Y with rfl|Y
    · exact le_mul_of_one_le_right zero_le (product_ge_one_of_factors n)
    · exact (ih n Y).trans (le_mul_of_one_le_left zero_le (N _ (by simp)))

private theorem factor_gt_one {b x : O} (H : x∈mnfFactors b) : 1 < x :=
  ((mnf_normal b).2 x H).1.2

theorem mnf_selected_parts_below {a b : O} (a1 : 1 < a) (B : b < a) :
    mnfHead b < a ∧ evalSecond b < a ∧ mnfTail b < a := by
  have p := (factor_product_le (b:=b)).trans_lt (max_lt B a1)
  have w : ∀ x∈mnfFactors b, x < a := fun _ X =>
    (factor_le_prod (fun _ Y => (factor_gt_one Y).le) X).trans_lt p
  generalize E : mnfFactors b=r at w p ⊢
  cases r with
  | nil => simpa [mnfHead,evalSecond,mnfTail,E] using a1
  | cons x xs =>
    have xp := (w x (by simp))
    have x1 : 1 ≤ x := (factor_gt_one (b:=b) (E.symm ▸ (by simp : x∈x::xs))).le
    have tx : xs.prod < a := (le_mul_of_one_le_left zero_le x1).trans_lt p
    cases xs with
    | nil => simpa [mnfHead,evalSecond,mnfTail,E,xp] using a1
    | cons y ys =>
      have yp := w y (by simp)
      simpa [mnfHead,evalSecond,mnfTail,E,xp,yp] using tx

theorem eval_selected_multiplier_below {a : O} (A : 1 < a) {s : List O}
    (S : Below a s) : (evalStep s).2 < a := by
  have last : evalLast s < a := below_getLast S A
  unfold evalStep Wilken2021W25Evaluator.evalPlan
  split
  · exact last
  · split
    · exact (mnf_selected_parts_below A last).2.2
    · exact last

open Wilken2021W24Case42 (repairedFourth)

def FourthCasePreserves (a : O) : Prop :=
  ∀ p b r, Below a p → b < a → ¬EvalC2 p b → ¬EvalC3 p b →
    repairedFourth p b=some r → Below a r

theorem eval_call_closure_from_fourth {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (F : FourthCasePreserves a)
    {s r : List O} (S : Below a s) (E : EvalCall r s) : Below a r := by
  let p := s.dropLast
  let b := evalLast s
  have P : Below a p := fun y Y => S y (List.dropLast_subset _ Y)
  have B : b < a := below_getLast S (one_lt_of_eps A)
  change (Wilken2021W25Evaluator.evalPlan p b).1=some r at E
  unfold Wilken2021W25Evaluator.evalPlan at E
  split at E
  · have J : p=r := Option.some.inj E
    exact J ▸ P
  · rename_i N
    split at E
    · have J : hOp (evalSecond b) p (mnfHead b)=r := Option.some.inj E
      obtain ⟨g,b2,_⟩ := mnf_selected_parts_below (one_lt_of_eps A) B
      exact J ▸ hOp_below_bho_epsilon A H g b2 P
    · rename_i N'
      exact F p b r P B N N' E

theorem eval_closure_from_fourth {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (F : FourthCasePreserves a)
    {s : List O} (S : Below a s) : evalO s < a :=
  eval_below_of_call_cone (one_lt_of_eps A) (epsMult₁₉ A).1
    (eval_call_closure_from_fourth A H F) (fun _ => eval_selected_multiplier_below (one_lt_of_eps A)) S

open Wilken2021W23LexCover (coverCandidates lexCover select_spec repairedH)

private theorem loc_frozen {Ω : ℕ→O} {b : O} {i : ℕ} (B : b ≤ loc Ω b i) :
    ∀ j, i ≤ j → loc Ω b j=loc Ω b i := by
  intro j J
  induction j,J using Nat.le_induction with
  | base => rfl
  | succ j J IH =>
    rw [loc_succ_of_not_lt (show ¬ loc Ω b j < b by rw [IH]; exact B.not_gt),IH]

theorem loc_list_below {a g b : O} (G : g < a) (B : b < a) :
    Below a (locList g b) := by
  intro y Y
  obtain ⟨i,I,rfl⟩ := List.mem_map.1 Y
  have L : i ≤ locLen (baseΩ g) b := by simp at I; omega
  by_cases h : ({n | loc (baseΩ g) b n=b} : Set ℕ).Nonempty
  · have E : loc (baseΩ g) b (locLen (baseΩ g) b)=b := Nat.sInf_mem h
    by_contra! not
    have Z := loc_frozen (B.le.trans not) _ L
    rw [E] at Z
    exact B.not_ge (Z ▸ not)
  · have E : locLen (baseΩ g) b=0 := by
      unfold locLen
      rw [Set.not_nonempty_iff_eq_empty.1 h]
      simp
    have i0 : i=0 := by omega
    simpa [i0,loc_zero,baseΩ_zero] using G

private theorem lexCover_below {a t g b : O} (G : g < a) (B : b < a) :
    Below a (lexCover t g b) := by
  unfold lexCover
  split
  · intro y Y
    simp at Y
    exact Y.symm ▸ G
  · rename_i x xs eq
    have H := eq.symm ▸ (select_spec x xs).1
    have H' : (Wilken2021W23LexCover.select x xs).Sublist (locList g b) := by
      simpa [coverCandidates] using (List.mem_filter.1 H).1
    exact fun y Y => loc_list_below G B y (H'.subset Y)

private theorem repairedH_below {a g b : O} {p : List O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (G : g < a) (B : b < a) (P : Below a p) :
    Below a (repairedH b p g) := by
  unfold repairedH
  split
  · dsimp only
    let s := (lexCover (evalBase g) g b).dropLast
    have S : Below a s := fun y Y => lexCover_below G B y (List.dropLast_subset _ Y)
    intro y Y
    simp only [List.mem_append] at Y
    rcases Y with (Y|Y)|Y
    · exact P _ Y
    · exact S _ (List.dropLast_subset _ Y)
    · let z := s.getLast?.getD g
      exact skim_below_bho_epsilon A H (evalBase z) b z (below_getLast S G) _ Y
  · split
    · intro y Y
      rcases List.mem_append.1 Y with Y|Y
      · exact P _ Y
      · exact skim_below_bho_epsilon A H (evalBase g) b g G _ Y
    · intro y Y
      rcases List.mem_append.1 Y with Y|Y
      · exact P _ Y
      · simp at Y
        exact Y.symm ▸ G

private theorem tsBase_below_of_argument_below {a t b : O} (B : b < a) :
    Below a (tsBase t b) :=
  fun y Y => ((tsAt_bnd (max t 1) b).1 y Y).trans_lt B

private theorem evalBlocks_below {a b : O} {p : List O} (A : 1 < a)
    (P : Below a p) (B : b < a) :
    ∀ z∈evalBlocks p b, Below a z.1 ∧ Below a z.2 := by
  intro z Z
  unfold evalBlocks at Z
  dsimp only at Z
  rcases List.mem_append.1 Z with Z|Z
  · obtain ⟨i,I,rfl⟩ := List.mem_map.1 Z
    have j := List.mem_range.1 I
    refine ⟨fun y Y => P _ (List.take_subset _ _ Y),?_⟩
    apply tsBase_below_of_argument_below
    change ((List.dropWhile _ p)[i]?.getD 1) < a
    rw [List.getElem?_eq_getElem j,Option.getD_some]
    exact P _ (List.dropWhile_subset _ (List.getElem_mem j))
  · simp only [List.mem_singleton] at Z
    subst z
    refine ⟨P,?_⟩
    obtain ⟨h,k,_⟩ := mnf_selected_parts_below A B
    unfold evalFinalBlock
    split
    · intro y Y
      simp at Y
      exact Y.symm ▸ B
    · split
      · intro y Y
        rcases List.mem_append.1 Y with Y|Y
        · exact tsBase_below_of_argument_below h _ Y
        · simp at Y
          exact Y.symm ▸ k
      · exact tsBase_below_of_argument_below h

theorem fourth_preserves_bho_epsilon {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) : FourthCasePreserves a := by
  intro p b r P B _ _ R
  unfold repairedFourth at R
  obtain ⟨z,Z,rfl⟩ := Option.map_eq_some_iff.1 R
  have W := (List.mem_filter.1 (List.mem_of_getLast? Z)).1
  obtain ⟨L,M⟩ := evalBlocks_below (one_lt_of_eps A) P B z W
  apply repairedH_below A H _ (mnf_selected_parts_below (one_lt_of_eps A) B).1 L
  exact below_getLast (fun y Y => M y (List.dropLast_subset _ Y)) (one_lt_of_eps A)

theorem actual_eval_below_bho_epsilon {a : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) {s : List O} (S : Below a s) : evalO s < a :=
  eval_closure_from_fourth A H (fourth_preserves_bho_epsilon A H) S

#print axioms actual_eval_below_bho_epsilon
#print axioms eval_closure_from_fourth
#print axioms mnf_selected_parts_below
#print axioms eval_selected_multiplier_below
#print axioms skim_below_bho_epsilon
#print axioms mts_below
#print axioms hOp_below_bho_epsilon
#print axioms eval_below_of_call_cone
end
end LogicUnity.CrossRepo.DotWilkenBridgeEvalCone
