import LogicUnity.CrossRepo.Wilken2021W24Case42
open Ordinal Order
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021W25Evaluator
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W23LexCover
open LogicUnity.CrossRepo.Wilken2021W24Case42 (repairedFourth repaired_case42)
noncomputable section

theorem lex_head (t g b : TSOrd) : ∃ w, lexCover t g b=g::w := by
  have ph {s : List TSOrd} {x : TSOrd} (h : CovPath t g x s) : ∃ w, s=g::w := by
    induction h with
    | start => exact ⟨[],rfl⟩
    | step _ _ _ ih => obtain ⟨v,rfl⟩ := ih; exact ⟨v++[_],rfl⟩
  unfold lexCover
  split
  next => exact ⟨[],rfl⟩
  next a as e =>
    have p := (select_spec a as).1
    rw [←e] at p
    exact ph ((List.mem_filter.mp p).2 |> of_decide_eq_true)

private theorem skim_head (b g : TSOrd) (p : List TSOrd) (hp : p = [] ∨ p.head? = some g) :
    ∃ w, p.dropLast ++ sk b (p.getLast?.getD g) = g :: w := by
  rcases hp with rfl | hp
  · obtain ⟨w, hw⟩ := skAt_head (evalBase g) b g
    exact ⟨w, by simp [sk, hw]⟩
  · cases p with
    | nil => simp at hp
    | cons x p =>
      simp only [List.head?_cons, Option.some.injEq] at hp
      subst hp
      cases p with
      | nil =>
        obtain ⟨w, hw⟩ := skAt_head (evalBase x) b x
        exact ⟨w, by simp [sk, hw]⟩
      | cons y p => exact ⟨_, by rw [List.dropLast_cons_cons, List.cons_append]⟩

/-- **Every `h_β(α⌢γ)` has the form `α⌢(γ,…)`** (Def. 3.34, W15 `repairedH`). -/
theorem repairedH_shape (b : TSOrd) (s : List TSOrd) (g : TSOrd) : ∃ w, repairedH b s g = s ++ g :: w := by
  unfold repairedH
  split
  · obtain ⟨w, hw⟩ := lex_head (evalBase g) g b
    have hp : (g :: w).dropLast = [] ∨ (g :: w).dropLast.head? = some g := by
      cases w with
      | nil => left; rfl
      | cons y w => right; rw [List.dropLast_cons_cons]; rfl
    obtain ⟨v, hv⟩ := skim_head b g _ hp
    refine ⟨v, ?_⟩
    simp only [hw, List.append_assoc, hv]
  · split
    · obtain ⟨w, hw⟩ := skAt_head (evalBase g) b g
      exact ⟨w, by simp [sk, hw]⟩
    · exact ⟨[], rfl⟩

theorem case4_lex {p : List TSOrd} {b : TSOrd} {r : List TSOrd} (pb : IsAddPrincipal b)
    (c3 : ¬ EvalC3 p b) (hF : repairedFourth p b = some r) : SeqLexLT r (p ++ [b]) := by
  unfold repairedFourth at hF
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hF
  unfold evalPivot at hz
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hz
  have zf : z ∈ (evalBlocks p b).filter (fun z => decide (1 < z.2.length)) := by
    rw [hys]; simp
  obtain ⟨zm, zl⟩ := List.mem_filter.mp zf
  have zl' : 1 < z.2.length := by simpa using zl
  unfold evalBlocks at zm
  rcases List.mem_append.mp zm with h | h
  · -- a block `γ^i` with `i ≤ n`
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hi
    dsimp only at zl' ⊢
    set rr := p.dropWhile fun a => decide (a = evalRoot a) with hrr
    set m := p.length - rr.length with hm
    obtain ⟨f, hf⟩ : ∃ f : TSOrd → Bool, rr = p.dropWhile f := ⟨_, hrr⟩
    have dr : p.drop m = rr := by
      have e : p.takeWhile f ++ rr = p := by rw [hf]; exact List.takeWhile_append_dropWhile
      have lt : (p.takeWhile f).length = m := by
        have k := congrArg List.length e
        rw [List.length_append] at k
        omega
      have k := List.drop_left (l₁ := p.takeWhile f) (l₂ := rr)
      rw [e, lt] at k
      exact k
    have hd : p.drop (m + i) = rr[i] :: rr.drop (i + 1) := by
      rw [← List.drop_drop, dr]
      exact List.drop_eq_getElem_cons hi
    have hp : p = p.take (m + i) ++ rr[i] :: rr.drop (i + 1) := by
      rw [← hd, List.take_append_drop]
    have ga : rr[i]?.getD 1 = rr[i] := by rw [List.getElem?_eq_getElem hi]; rfl
    rw [ga] at zl' ⊢
    obtain ⟨w, hw⟩ := repairedH_shape (mnfHead b) (p.take (m + i))
      (evalLast (tsBase (evalPrev (p.take (m + i)) rr[i]) rr[i]).dropLast)
    rw [hw]
    conv_rhs => rw [hp]
    rw [List.append_assoc, List.cons_append]
    exact SeqLexLT.mid _ (pivot_lt zl') w _
  · -- the final block `γ^{n+1}`
    rw [List.mem_singleton] at h
    subst h
    dsimp only at zl' ⊢
    unfold evalFinalBlock at zl' ⊢
    split_ifs at zl' ⊢ with h1
    · simp at zl'
    · obtain ⟨w, hw⟩ := repairedH_shape (mnfHead b) p
        (evalLast (tsBase (evalPrev p b) (mnfHead b)).dropLast)
      rw [hw]
      exact SeqLexLT.mid p ((pivot_lt zl').trans_le (mnfHead_le_self pb)) w []

def evalPlan (p : EvalSeq) (b : TSOrd) : Option EvalSeq × TSOrd :=
  if EvalC2 p b then (some p, b)
  else if EvalC3 p b then (some (hOp (evalSecond b) p (mnfHead b)), mnfTail b)
  else (repairedFourth p b,b)

def evalStep (s : EvalSeq) := evalPlan s.dropLast (evalLast s)

def EvalCall (r s : EvalSeq) := (evalStep s).1 = some r

private def principalPart (b : TSOrd) := if IsAddPrincipal b then b else 1

private theorem principalPart_ok (b : TSOrd) : IsAddPrincipal (principalPart b) := by
  unfold principalPart
  split
  · assumption
  exact ⟨isPrincipal_add_one,one_ne_zero⟩

/-- Recursion on finite call trees. No arbitrary fuel and no dependence on a chosen width. -/
private abbrev PrincipalValue := {b : TSOrd // IsAddPrincipal b}

private def evalBody (s : EvalSeq) (rec : ∀ r, EvalCall r s → PrincipalValue) : PrincipalValue :=
  let b := principalPart (evalStep s).2
  if e : ∃ r, EvalCall r s then
    let v := rec e.choose e.choose_spec
    ⟨v.val * b, eval_mul_principal v.property (principalPart_ok _)⟩
  else ⟨b,principalPart_ok _⟩

private def evalAcc (s : EvalSeq) (hs : Acc EvalCall s) : PrincipalValue :=
  Acc.rec (motive := fun _ _ => PrincipalValue) (fun x _ ih => evalBody x ih) hs

private theorem unfoldAcc (s : EvalSeq) (h : Acc EvalCall s) :
    evalAcc s h = evalBody s (fun r e => evalAcc r (h.inv e)) := by cases h; rfl

def evalO (s : EvalSeq) := if h : Acc EvalCall s then (evalAcc s h).val else 1

theorem evalO_isAddPrincipal (s : EvalSeq) : IsAddPrincipal (evalO s) := by
  unfold evalO
  split
  · exact (evalAcc _ _).property
  exact ⟨isPrincipal_add_one,one_ne_zero⟩

private theorem step_append (p : EvalSeq) (b : TSOrd) : evalStep (p ++ [b]) = evalPlan p b := by
  simp [evalStep,evalLast]

private theorem evalStop {s : EvalSeq} {b : TSOrd} (hp : IsAddPrincipal b)
    (e : evalStep s = (none,b)) : evalO s = b := by
  have hn : ¬ ∃ r, EvalCall r s := by simp [EvalCall,e]
  have h : Acc EvalCall s := .intro _ fun r hr => (hn ⟨r,hr⟩).elim
  rw [evalO, dif_pos h, unfoldAcc, evalBody, dif_neg hn]
  simp [e,principalPart,hp]

private theorem evalGo {s r : EvalSeq} {b : TSOrd} (hp : IsAddPrincipal b)
    (e : evalStep s = (some r,b)) (h : Acc EvalCall r) : evalO s = evalO r * b := by
  have he : ∃ q, EvalCall q s := ⟨r,by simp [EvalCall,e]⟩
  have unique : ∀ q, EvalCall q s → q = r := by simp [EvalCall,e,eq_comm]
  have hs : Acc EvalCall s := .intro _ fun q hq => (unique q hq).symm ▸ h
  rw [evalO, dif_pos hs, unfoldAcc, evalBody, dif_pos he, evalO, dif_pos h]
  have eq := unique _ he.choose_spec
  subst r
  simp [principalPart,e,hp]

private theorem evalO_of_go {s r : List TSOrd} {c : TSOrd} (_ : s ≠ [])
    (e : evalStep s = (some r,c)) (hc : IsAddPrincipal c) (h : Acc EvalCall r) :
    evalO s = evalO r * c ∧ Acc EvalCall s := by
  refine ⟨evalGo hc e h,.intro _ fun q hq => ?_⟩
  have k : (evalStep s).1 = some q := hq
  rw [e] at k
  cases k
  exact h

private theorem evalO_of_stop {s : List TSOrd} {c : TSOrd} (_ : s ≠ [])
    (e : evalStep s = (none,c)) (hc : IsAddPrincipal c) : evalO s = c ∧ Acc EvalCall s :=
  ⟨evalStop hc e,.intro _ fun q hq => by simp [EvalCall,e] at hq⟩

def StepOK (l : TSOrd) (s : List TSOrd) : Prop :=
  (∀ c, evalStep s = (none, c) → IsAddPrincipal c ∧ tsExt c = s) ∧
  (∀ r c, evalStep s = (some r, c) → IsLamTS l r ∧ SeqLexLT r s ∧ IsAddPrincipal c ∧
    ∀ x, IsAddPrincipal x → tsExt x = r → tsExt (x * c) = s)

/-- **Thm. 3.36(2) on `λ-TS` from the local obligations**, by induction along `<lex`.
Termination of `o` comes out of the same induction. -/
theorem thm_3_36_of_steps {l : TSOrd} (H : ∀ s, IsLamTS l s → StepOK l s) :
    ∀ s, IsLamTS l s → Acc EvalCall s ∧ tsExt (evalO s) = s := by
  intro s hs
  have A := lamTS_acc l s hs
  revert hs
  induction A with
  | intro s _ ih =>
    intro hs
    obtain ⟨Hstop, Hgo⟩ := H s hs
    have ne := lamTS_ne_nil hs
    rcases e : evalStep s with ⟨_ | r, c⟩
    · obtain ⟨pc, T⟩ := Hstop c e
      obtain ⟨v, A⟩ := evalO_of_stop ne e pc
      exact ⟨A, by rw [v, T]⟩
    · obtain ⟨hr, lt, pc, lift⟩ := Hgo r c e
      obtain ⟨Ar, Tr⟩ := ih r ⟨hr, lt⟩ hr
      obtain ⟨v, A⟩ := evalO_of_go ne e pc Ar
      exact ⟨A, by rw [v]; exact lift _ (evalO_isAddPrincipal r) Tr⟩

def CoreOK (l : TSOrd) (s : List TSOrd) : Prop :=
  ∀ p b, s = p ++ [b] →
    (EvalC2 p b → ∀ x, IsAddPrincipal x → tsExt x = p → tsExt (x * b) = p ++ [b]) ∧
    (¬ EvalC2 p b → EvalC3 p b →
      IsLamTS l (hOp (evalSecond b) p (mnfHead b)) ∧
      ∀ x, IsAddPrincipal x → tsExt x = hOp (evalSecond b) p (mnfHead b) →
        tsExt (x * mnfTail b) = p ++ [b]) ∧
    (¬ EvalC2 p b → ¬ EvalC3 p b →
      (repairedFourth p b = none → tsExt b = p ++ [b]) ∧
      ∀ r, repairedFourth p b = some r → IsLamTS l r ∧ SeqLexLT r (p ++ [b]) ∧
        ∀ x, IsAddPrincipal x → tsExt x = r → tsExt (x * b) = p ++ [b])

/-- The shape obligations are discharged, so `CoreOK` is all that `StepOK` needs. -/
theorem stepOK_of_core {l : TSOrd} {s : List TSOrd} (hs : IsLamTS l s) (H : CoreOK l s) :
    StepOK l s := by
  obtain ⟨p, b, rfl⟩ := snoc_of_ne (lamTS_ne_nil hs)
  obtain ⟨H2, H3, H4⟩ := H p b rfl
  by_cases c2 : EvalC2 p b
  · obtain ⟨_, hp, lt, pb⟩ := step_case2 hs c2
    have e : evalStep (p++[b])=(some p,b) := by rw [step_append,evalPlan,if_pos c2]
    refine ⟨fun c ec => (by rw [e] at ec; simp at ec), fun r c ec => ?_⟩
    rw [e] at ec
    simp only [Prod.mk.injEq, Option.some.injEq] at ec
    obtain ⟨rfl, rfl⟩ := ec
    exact ⟨hp, lt, pb, H2 c2⟩
  by_cases c3 : EvalC3 p b
  · obtain ⟨_, lt, pc⟩ := step_case3 hs c2 c3
    have e : evalStep (p++[b])=(some (hOp (evalSecond b) p (mnfHead b)),mnfTail b) := by rw [step_append,evalPlan,if_neg c2,if_pos c3]
    obtain ⟨T, L⟩ := H3 c2 c3
    refine ⟨fun c ec => (by rw [e] at ec; simp at ec), fun r c ec => ?_⟩
    rw [e] at ec
    simp only [Prod.mk.injEq, Option.some.injEq] at ec
    obtain ⟨rfl, rfl⟩ := ec
    exact ⟨T, lt, pc, L⟩
  · obtain ⟨_, pb⟩ := step_case4 hs c2 c3
    have e : evalStep (p++[b])=(repairedFourth p b,b) := by rw [step_append,evalPlan,if_neg c2,if_neg c3]
    obtain ⟨S, G⟩ := H4 c2 c3
    refine ⟨fun c ec => ?_, fun r c ec => ?_⟩
    · rw [e] at ec
      simp only [Prod.mk.injEq] at ec
      obtain ⟨hF, rfl⟩ := ec
      exact ⟨pb, S hF⟩
    · rw [e] at ec
      simp only [Prod.mk.injEq] at ec
      obtain ⟨hF, rfl⟩ := ec
      obtain ⟨T, lt, L⟩ := G r hF
      exact ⟨T, lt, pb, L⟩

/-- `CoreOK` at every node of `TS`. -/
def CoreAll : Prop := ∀ l s, IsLamTS l s → CoreOK l s

/-- Termination of `o` and Thm. 3.36(2) on all of `TS`, from `CoreAll`. -/
theorem thm_3_36_2_of_core (H : CoreAll) :
    ∀ s, IsExtTS s → Acc EvalCall s ∧ tsExt (evalO s) = s := by
  rintro s ⟨l, hs⟩
  exact thm_3_36_of_steps (fun s hs => stepOK_of_core hs (H l s hs)) s hs

theorem evalO_strictMono_of
    (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s)
    (H3 : ∀ a g, IsAddPrincipal a → IsAddPrincipal g → a < g → SeqLexLT (tsExt a) (tsExt g))
    {s u : List TSOrd} (hs : IsExtTS s) (hu : IsExtTS u) (h : SeqLexLT s u) :
    evalO s < evalO u := by
  rcases lt_trichotomy (evalO s) (evalO u) with k | k | k
  · exact k
  · have e : s = u := by rw [← H2 s hs, k, H2 u hu]
    rw [e] at h
    exact absurd h (SeqLexLT.irrefl _)
  · have c := H3 _ _ (evalO_isAddPrincipal u) (evalO_isAddPrincipal s) k
    rw [H2 s hs, H2 u hu] at c
    exact absurd (h.trans c) (SeqLexLT.irrefl _)

private theorem omegaP : IsAddPrincipal (ω : TSOrd) := by
  have h : IsAddPrincipal ((ω : TSOrd) ^ (1 : TSOrd)) :=
    ⟨isPrincipal_add_omega0_opow 1, (opow_pos 1 omega0_pos).ne'⟩
  rwa [opow_one] at h

private theorem powlog' (p : IsAddPrincipal a) : ω ^ log ω a = a := by
  obtain ⟨w, e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  rw [← e, log_opow one_lt_omega0]

private theorem dropWhile_nil {q : TSOrd → Bool} :
    ∀ {l : List TSOrd}, (∀ x ∈ l, q x) → l.dropWhile q = []
  | [], _ => rfl
  | x :: l, h => by
    rw [List.dropWhile_cons_of_pos (h x (by simp))]
    exact dropWhile_nil (fun y hy => h y (by simp [hy]))

/-- **Thm 3.36(3)**, continuity of `o` in the last component, from **3.36(1)**,
**3.36(2)** and **Lemma 3.22** for `ts`: for `r⌢β ∈ TS`, `r ≠ ()`, `β` a limit of `P`,
`o(r⌢β) = sup {o(r⌢ξ) | ξ ∈ P ∩ (1, β)}`. -/
theorem evalO_continuous_of
    (H1 : ∀ a, IsAddPrincipal a → evalO (tsExt a) = a)
    (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s)
    (H3 : ∀ a g, IsAddPrincipal a → IsAddPrincipal g → a < g → SeqLexLT (tsExt a) (tsExt g))
    {r : List TSOrd} {β : TSOrd} (hr : r ≠ []) (hs : IsExtTS (r ++ [β])) (wβ : ω < β)
    (lim : ∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) :
    evalO (r ++ [β]) =
      sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}) := by
  have mem : ∀ x, IsAddPrincipal x → 1 < x → x < β → IsExtTS (r ++ [x]) :=
    fun x px gx lx => IsExtTS.snoc_le hr hs px gx lx.le
  have below : ∀ z ∈ (fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β},
      z < evalO (r ++ [β]) := by
    rintro _ ⟨x, ⟨px, gx, lx⟩, rfl⟩
    exact evalO_strictMono_of H2 H3 (mem x px gx lx) hs (SeqLexLT.mid r lx [] [])
  have wmem : evalO (r ++ [ω]) ∈
      (fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β} :=
    ⟨ω, ⟨omegaP, one_lt_omega0, wβ⟩, rfl⟩
  have bdd : BddAbove ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}) :=
    ⟨_, fun z hz => (below z hz).le⟩
  apply le_antisymm _ (csSup_le ⟨_, wmem⟩ fun z hz => (below z hz).le)
  by_contra hlt
  rw [not_le] at hlt
  generalize hζ : sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}) = ζ
    at hlt
  have k0 := le_csSup bdd wmem
  rw [hζ] at k0
  have z0 : ζ ≠ 0 := fun h => (evalO_isAddPrincipal (r ++ [ω])).2 (le_antisymm (h ▸ k0) zero_le)
  have εle : ω ^ log ω ζ ≤ ζ := opow_log_le_self ω z0
  have pε : IsAddPrincipal (ω ^ log ω ζ) :=
    ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  have c := H3 _ _ pε (evalO_isAddPrincipal _) (εle.trans_lt hlt)
  rw [H2 _ hs] at c
  obtain ⟨y, py, gy, ly, cy⟩ : ∃ y, IsAddPrincipal y ∧ 1 < y ∧ y < β ∧
      SeqLexLT (tsExt (ω ^ log ω ζ)) (r ++ [y]) := by
    rcases c.below_snoc with k | k | ⟨x, v, k, xl⟩
    · exact ⟨ω, omegaP, one_lt_omega0, wβ, k.append_right _⟩
    · exact ⟨ω, omegaP, one_lt_omega0, wβ, by rw [k]; exact SeqLexLT.of_prefix _ (by simp)⟩
    · obtain ⟨y, py, xy, yb⟩ := lim (max x 1) (max_lt xl (one_lt_omega0.trans wβ))
      exact ⟨y, py, (le_max_right _ _).trans_lt xy, yb,
        by rw [k]; exact SeqLexLT.mid r ((le_max_left _ _).trans_lt xy) v []⟩
  have v := evalO_strictMono_of H2 H3 (tsExt_mem_ExtTS pε) (mem y py gy ly) cy
  rw [H1 _ pε] at v
  have zl := le_csSup bdd (⟨y, ⟨py, gy, ly⟩, rfl⟩ :
    evalO (r ++ [y]) ∈ (fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})
  rw [hζ] at zl
  obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp
    (evalO_isAddPrincipal (r ++ [y])).1).resolve_left (evalO_isAddPrincipal _).2
  rw [← he] at v zl
  have le' : log ω ζ < e := (opow_lt_opow_iff_right one_lt_omega0).mp v
  have : ζ < ω ^ e := (lt_opow_succ_log_self one_lt_omega0 ζ).trans_le
    (opow_le_opow_right omega0_pos (Order.succ_le_of_lt le'))
  exact absurd zl (not_le.mpr this)

/-! ## Part B — unconditional instances -/

variable {a b : TSOrd}
theorem evalO_tsExt_iff (pa : IsAddPrincipal a) :
    evalO (tsExt a) = a ↔ tsExt (evalO (tsExt a)) = tsExt a :=
  ⟨fun h => by rw [h], fun h => tsExt_injective (evalO_isAddPrincipal _) pa h⟩

/-- **Thm 3.36(2) ⟹ 3.36(1)** (injectivity of `ts`, from Lemma 3.22). -/
theorem thm_3_36_1_of_2 (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s) (pa : IsAddPrincipal a) :
    evalO (tsExt a) = a :=
  (evalO_tsExt_iff pa).mpr (H2 _ (tsExt_mem_ExtTS pa))

/-- **Thm 3.36(2) ⟺ 3.36(1) ∧ surjectivity of `ts : P → TS`.** -/
theorem thm_3_36_2_iff :
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ↔
      ((∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
        ∀ s, IsExtTS s → ∃ a, IsAddPrincipal a ∧ tsExt a = s) := by
  constructor
  · intro H2
    exact ⟨fun a pa => thm_3_36_1_of_2 H2 pa,
      fun s hs => ⟨evalO s, evalO_isAddPrincipal s, H2 s hs⟩⟩
  · rintro ⟨H1, S⟩ s hs
    obtain ⟨a, pa, rfl⟩ := S s hs
    rw [H1 a pa]

/-- **Thm 3.36(3), monotone half**, from 3.36(2) alone. -/
theorem thm_3_36_3_mono_of_2 (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s) {s u : List TSOrd}
    (hs : IsExtTS s) (hu : IsExtTS u) (h : SeqLexLT s u) : evalO s < evalO u :=
  evalO_strictMono_of H2 (fun _ _ pa pg d => tsExt_strictMono pa pg d) hs hu h

/-- **Thm 3.36(3), continuity in the last component**, from 3.36(2) alone. -/
theorem thm_3_36_3_cont_of_2 (H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s) {r : List TSOrd}
    {β : TSOrd} (hr : r ≠ []) (hs : IsExtTS (r ++ [β])) (wβ : ω < β)
    (lim : ∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) :
    evalO (r ++ [β]) =
      sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β}) :=
  evalO_continuous_of (fun _ pa => thm_3_36_1_of_2 H2 pa) H2
    (fun _ _ pa pg d => tsExt_strictMono pa pg d) hr hs wβ lim

theorem thm_3_36_full_of_core (H : CoreAll) :
    (∀ s, IsExtTS s → Acc EvalCall s) ∧
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
    (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
    (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
    (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})) := by
  have H2 : ∀ s, IsExtTS s → tsExt (evalO s) = s := fun s hs => (thm_3_36_2_of_core H s hs).2
  refine ⟨fun s hs => (thm_3_36_2_of_core H s hs).1, H2,
    fun a pa => thm_3_36_1_of_2 H2 pa, fun s u hs hu => ⟨thm_3_36_3_mono_of_2 H2 hs hu, ?_⟩,
    fun r β hr hs wβ lim => thm_3_36_3_cont_of_2 H2 hr hs wβ lim⟩
  intro lt
  rcases SeqLexLT.trichotomy s u with h | rfl | h
  · exact h
  · exact absurd lt (lt_irrefl _)
  · exact absurd (thm_3_36_3_mono_of_2 H2 hu hs h) (not_lt.mpr lt.le)

theorem repaired_core : CoreAll := by
  intro l s hs p b e
  subst e
  refine ⟨core_case2 hs,fun _ c3 => core_case3 hs c3,fun c2 c3 => ⟨?_,?_⟩⟩
  · intro no
    apply core_case4_zero hs c2 c3
    unfold repairedFourth at no
    unfold Wilken2021.evalFourth
    cases h : evalPivot p b <;> simp_all
  · intro r f
    obtain ⟨h,k⟩ := repaired_case42 hs c2 c3 f
    exact ⟨h,case4_lex (lamTS_last_principal hs) c3 f,k⟩

theorem repaired_thm336 :
    (∀ s, IsExtTS s → Acc EvalCall s) ∧
    (∀ s, IsExtTS s → tsExt (evalO s) = s) ∧
    (∀ a, IsAddPrincipal a → evalO (tsExt a) = a) ∧
    (∀ s u, IsExtTS s → IsExtTS u → (SeqLexLT s u ↔ evalO s < evalO u)) ∧
    (∀ (r : List TSOrd) (β : TSOrd), r ≠ [] → IsExtTS (r ++ [β]) → ω < β →
      (∀ x < β, ∃ y, IsAddPrincipal y ∧ x < y ∧ y < β) →
      evalO (r ++ [β]) =
        sSup ((fun x => evalO (r ++ [x])) '' {x | IsAddPrincipal x ∧ 1 < x ∧ x < β})) :=
  thm_3_36_full_of_core repaired_core
theorem concrete_collision_removed :
    evalO [Wilken2021W22Witness.c, Wilken2021W22Witness.u, Wilken2021W22Witness.w] <
    evalO [Wilken2021W22Witness.y, Wilken2021W22Witness.u, Wilken2021W22Witness.w] := by
  let E := Wilken2021W22Witness.concrete_eval
  exact (repaired_thm336.2.2.2.1 _ _ E.ext_cuw E.ext_yuw).1 E.lex_lt

end
end LogicUnity.CrossRepo.Wilken2021W25Evaluator

#print axioms LogicUnity.CrossRepo.Wilken2021W25Evaluator.lex_head
#print axioms LogicUnity.CrossRepo.Wilken2021W25Evaluator.repairedH_shape
#print axioms LogicUnity.CrossRepo.Wilken2021W25Evaluator.case4_lex
#print axioms LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO_isAddPrincipal
#print axioms LogicUnity.CrossRepo.Wilken2021W25Evaluator.thm_3_36_of_steps
#print axioms LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_core
#print axioms LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336
#print axioms LogicUnity.CrossRepo.Wilken2021W25Evaluator.concrete_collision_removed
