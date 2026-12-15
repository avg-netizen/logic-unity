import LogicUnity.CrossRepo.Gain2CollapseSem

/-! Structural facts about the collapse reading (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-COLLAPSE-draft.md`, §2):

* `val_lift`: the reading is invariant under `Term.lift`. A list moved deeper, with its
  internal frame levels raised, has the same value: its internal frames get their symbols
  from their own prefixes, and its outer reads are unchanged. This is why the levels are
  chosen from prefix values and not from depth (a depth-indexed collapse would raise a
  copied unit to a higher level).
* `val_lt_Om`: every Items value lies below `Ω_(M+1)` when every symbol of the
  environment is at most `M`; so every prefix has a level.
* `envOf`: the environment of a frame stack, and its prefix laws. -/
namespace LogicUnity.CrossRepo.Gain2Collapse
open Ordinal
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

variable (S : CollapseSys)

/-- The owner form after `Term.lift a δ`. -/
def liftF (a δ : ℕ) : Form → Form
  | none => none
  | some c => some (if c < a then c else c + δ)

section lift
variable {E Ef Ei : List ℕ}

/-- Reads commute with lifting. -/
theorem getD_lift (hl : E.length ≤ Ef.length)
    (hE : ∀ c < E.length, Ef.getD c 0 = E.getD c 0) (c : ℕ) :
    (Ef ++ Ei).getD (if c < E.length then c else c + (Ef.length - E.length)) 0 =
      (E ++ Ei).getD c 0 := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (lt_of_lt_of_le h hl), List.getD_append _ _ _ _ h, hE c h]
  · replace h := not_lt.mp h
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ h]
    congr 1; omega

theorem top_lift (hl : E.length ≤ Ef.length) (hEi : Ei ≠ []) :
    top S (Ef ++ Ei) = top S (E ++ Ei) := by
  have h1 : 1 ≤ Ei.length := List.length_pos_iff.mpr hEi
  unfold top sym
  simp only [List.length_append]
  rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
  congr 2; omega

theorem cap_lift (hl : E.length ≤ Ef.length)
    (hE : ∀ c < E.length, Ef.getD c 0 = E.getD c 0) (own : Form) :
    cap (Ef ++ Ei) (liftF E.length (Ef.length - E.length) own) = cap (E ++ Ei) own := by
  cases own with
  | none => rfl
  | some c => exact getD_lift hl hE c

theorem sym_lift (hl : E.length ≤ Ef.length)
    (hE : ∀ c < E.length, Ef.getD c 0 = E.getD c 0) (c : ℕ) :
    sym S (Ef ++ Ei) (if c < E.length then c else c + (Ef.length - E.length)) =
      sym S (E ++ Ei) c := by
  unfold sym; rw [getD_lift hl hE]

end lift

/-- **Lift invariance.** -/
theorem val_lift : ∀ {z : Zone} (t : Term z) (E Ef Ei : List ℕ) (own : Form),
    E.length ≤ Ef.length → (∀ c < E.length, Ef.getD c 0 = E.getD c 0) →
    (z = .items ∨ z = .roots ∨ z = .kids ∨ Ei ≠ []) →
    val S (t.lift E.length (Ef.length - E.length)) (Ef ++ Ei)
        (liftF E.length (Ef.length - E.length) own) = val S t (E ++ Ei) own := by
  intro z t
  induction t with
  | @nil z =>
    intro E Ef Ei own hl hE hz
    cases z with
    | body =>
      have hEi : Ei ≠ [] := by simpa using hz
      simp only [Term.lift, val]; rw [top_lift S hl hEi]
    | _ => rfl
  | @node z i k ihi ihk =>
    intro E Ef Ei own hl hE hz
    have hk := ihk E Ef Ei none hl hE (by cases z <;> simp_all [Zone.under])
    cases z with
    | forest =>
      have hEi : Ei ≠ [] := by simpa using hz
      simp only [Term.lift, val]
      rw [ihi E Ef Ei own hl hE hz, top_lift S hl hEi]; simp only [liftF] at hk; rw [hk]
    | body =>
      simp only [Term.lift, val]
      rw [ihi E Ef Ei own hl hE hz]; simp only [liftF] at hk; rw [hk]
    | _ =>
      simp only [Term.lift, val]
      rw [ihi E Ef Ei own hl hE hz]; simp only [liftF] at hk; rw [hk]
  | @req z c i k ihi ihk =>
    intro E Ef Ei own hl hE hz
    have hk := ihk E Ef Ei (some c) hl hE (Or.inl rfl)
    simp only [liftF] at hk
    cases z with
    | forest =>
      have hEi : Ei ≠ [] := by simpa using hz
      simp only [Term.lift, val]
      rw [ihi E Ef Ei own hl hE hz, top_lift S hl hEi, sym_lift S hl hE, hk]
    | body =>
      simp only [Term.lift, val]
      rw [ihi E Ef Ei own hl hE hz, sym_lift S hl hE, hk]
    | _ =>
      simp only [Term.lift, val]
      rw [ihi E Ef Ei own hl hE hz, sym_lift S hl hE, hk]
  | unit i l ihi ihl =>
    intro E Ef Ei own hl hE hz
    have hI := ihi E Ef Ei own hl hE (Or.inl rfl)
    simp only [Term.lift, val]
    rw [hI]
    have hlv : lvl S (Ef ++ Ei) (liftF E.length (Ef.length - E.length) own) (val S i (E ++ Ei) own) =
        lvl S (E ++ Ei) own (val S i (E ++ Ei) own) := by
      unfold lvl; rw [cap_lift hl hE]
    rw [hlv]
    have := ihl E Ef (Ei ++ [lvl S (E ++ Ei) own (val S i (E ++ Ei) own) + 1]) own hl hE
      (Or.inr (Or.inr (Or.inr (by simp))))
    simp only [← List.append_assoc] at this
    rw [this]
  | mark l b ihl ihb =>
    intro E Ef Ei own hl hE hz
    simp only [Term.lift, val]
    rw [ihl E Ef Ei own hl hE hz, ihb E Ef Ei own hl hE (by simpa using hz)]
  | copy b k ihb ihk =>
    intro E Ef Ei own hl hE hz
    have hEi : Ei ≠ [] := by simpa using hz
    have h1 : 1 ≤ Ei.length := List.length_pos_iff.mpr hEi
    simp only [Term.lift, val]
    rw [ihb E Ef Ei own hl hE hz, top_lift S hl hEi]
    have hk := ihk E Ef Ei (some ((E ++ Ei).length - 1)) hl hE (Or.inl rfl)
    have hf : liftF E.length (Ef.length - E.length) (some ((E ++ Ei).length - 1)) =
        some ((Ef ++ Ei).length - 1) := by
      simp only [liftF, List.length_append]
      rw [if_neg (by omega)]; congr 1; omega
    rw [hf] at hk; rw [hk]
  | om i ihi =>
    intro E Ef Ei own hl hE hz
    have hI := ihi E Ef Ei own hl hE (Or.inl rfl)
    simp only [Term.lift, val]
    rw [hI]
    have hlv : lvl S (Ef ++ Ei) (liftF E.length (Ef.length - E.length) own) (val S i (E ++ Ei) own) =
        lvl S (E ++ Ei) own (val S i (E ++ Ei) own) := by
      unfold lvl; rw [cap_lift hl hE]
    rw [hlv]
    cases own with
    | none => rfl
    | some c => simp only [liftF, omK]; rw [sym_lift S hl hE]
  | kf =>
    intro E Ef Ei own hl hE hz
    have hEi : Ei ≠ [] := by simpa using hz
    simp only [Term.lift, val]; rw [top_lift S hl hEi]

/-- Lifting by `δ` frames at the list's own depth, landing in any extension `Ef`. -/
theorem val_lift_items (k : Items) (E Ef : List ℕ) (own : Form) (hl : E.length ≤ Ef.length)
    (hE : ∀ c < E.length, Ef.getD c 0 = E.getD c 0) :
    val S (k.lift E.length (Ef.length - E.length)) Ef
        (liftF E.length (Ef.length - E.length) own) = val S k E own := by
  have := val_lift S k E Ef [] own hl hE (Or.inl rfl)
  simpa using this

/-! ### Every Items value has a level -/

/-- The largest symbol index of an environment. -/
def maxE (E : List ℕ) : ℕ := E.foldr max 0

theorem getD_le_maxE (E : List ℕ) (c : ℕ) : E.getD c 0 ≤ maxE E := by
  induction E generalizing c with
  | nil => simp
  | cons a E ih =>
    cases c with
    | zero => simp [maxE]
    | succ c => simp only [List.getD_cons_succ, maxE, List.foldr_cons]; exact (ih c).trans (le_max_right _ _)

theorem psi_unit_lt {E : List ℕ} {own : Form} {I α : O} {M : ℕ}
    (hM : ∀ c, E.getD c 0 ≤ M) (hI : I < S.Om (M+1)) :
    S.psi (lvl S E own I) α I < S.Om (M+1) := by
  have hlev : S.lev I ≤ M := S.lev_le hI
  have hcap : cap E own ≤ M := by
    cases own with
    | none => exact Nat.zero_le _
    | some c => exact hM c
  have hμ : lvl S E own I ≤ M := max_le hcap hlev
  exact lt_of_lt_of_le (S.psi_lt (lt_Om_lvl S ⟨M, hI⟩)) (S.Om_mono (Nat.succ_le_succ hμ))

/-- **Items values are bounded by the next level above the environment.** -/
theorem val_lt_Om : ∀ {z : Zone} (t : Term z) (E : List ℕ) (own : Form) (M : ℕ),
    (∀ c, E.getD c 0 ≤ M) → (z = .items ∨ z = .roots ∨ z = .kids) →
    val S t E own < S.Om (M+1) := by
  intro z t
  induction t with
  | @nil z =>
    intro E own M hM hz
    rcases hz with rfl | rfl | rfl <;> exact S.Om_pos M
  | @node z i k ihi ihk =>
    intro E own M hM hz
    have hi := ihi E own M hM hz
    have hk := ihk E none M hM (by rcases hz with rfl | rfl | rfl <;> simp [Zone.under])
    rcases hz with rfl | rfl | rfl <;>
      exact S.Om_add M _ _ hi (S.Om_opow M _ hk)
  | @req z c i k ihi ihk =>
    intro E own M hM hz
    have hi := ihi E own M hM hz
    have hk := ihk E (some c) M hM (Or.inl rfl)
    have hc : sym S E c < S.Om (M+1) :=
      lt_of_le_of_lt (S.Om_mono (hM c)) (S.Om_lt_succ M)
    rcases hz with rfl | rfl | rfl <;>
      exact S.Om_add M _ _ hi (S.Om_opow M _ (S.Om_add M _ _ hc hk))
  | unit i l ihi _ =>
    intro E own M hM _
    exact psi_unit_lt S hM (ihi E own M hM (Or.inl rfl))
  | om i ihi =>
    intro E own M hM _
    exact psi_unit_lt S hM (ihi E own M hM (Or.inl rfl))
  | mark _ _ _ _ => intro E own M hM hz; simp at hz
  | copy _ _ _ _ => intro E own M hM hz; simp at hz
  | kf => intro E own M hM hz; simp at hz

theorem items_level (i : Items) (E : List ℕ) (own : Form) :
    ∃ v, val S i E own < S.Om (v+1) :=
  ⟨maxE E, val_lt_Om S i E own (maxE E) (getD_le_maxE E) (Or.inl rfl)⟩

/-- A prefix lies below its own frame symbol. -/
theorem prefix_lt (i : Items) (E : List ℕ) (own : Form) :
    val S i E own < S.Om (lvl S E own (val S i E own) + 1) :=
  lt_Om_lvl S (items_level S i E own)

/-! ### The environment of a frame stack -/

/-- One frame: its symbol is one above the level of its list. -/
noncomputable def step (E : List ℕ) (F : Cap) : List ℕ :=
  E ++ [lvl S E F.form (val S F.list E F.form) + 1]

/-- The environment of a frame stack, outermost first. -/
noncomputable def envOf (fs : List Cap) : List ℕ := fs.foldl (step S) []

theorem envOf_append (fs : List Cap) (F : Cap) :
    envOf S (fs ++ [F]) = envOf S fs ++ [lvl S (envOf S fs) F.form
      (val S F.list (envOf S fs) F.form) + 1] := by
  simp [envOf, List.foldl_append, step]

theorem length_envOf (fs : List Cap) : (envOf S fs).length = fs.length := by
  induction fs using List.reverseRecOn with
  | nil => rfl
  | append_singleton fs F ih => rw [envOf_append]; simp [ih]

theorem envOf_prefix (fs gs : List Cap) : ∃ R, envOf S (fs ++ gs) = envOf S fs ++ R := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton gs G ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R ++ [lvl S (envOf S (fs ++ gs)) G.form (val S G.list (envOf S (fs ++ gs)) G.form) + 1], ?_⟩
    rw [← List.append_assoc, envOf_append, hR]; simp

theorem envOf_getD_take (fs : List Cap) (c : ℕ) {d : ℕ} (hd : d < c) :
    (envOf S fs).getD d 0 = (envOf S (fs.take c)).getD d 0 := by
  by_cases hc : c ≤ fs.length
  · obtain ⟨R, hR⟩ := envOf_prefix S (fs.take c) (fs.drop c)
    rw [List.take_append_drop] at hR
    rw [hR, List.getD_append]
    rw [length_envOf, List.length_take]; omega
  · replace hc := (not_le.mp hc)
    rw [List.take_of_length_le hc.le]

theorem envOf_getD_frame (fs : List Cap) (c : ℕ) (hc : c < fs.length) :
    (envOf S fs).getD c 0 = lvl S (envOf S (fs.take c)) (fs[c]).form
      (val S (fs[c]).list (envOf S (fs.take c)) (fs[c]).form) + 1 := by
  have hsplit : fs = fs.take c ++ [fs[c]] ++ fs.drop (c+1) := by
    simp
  obtain ⟨R, hR⟩ := envOf_prefix S (fs.take c ++ [fs[c]]) (fs.drop (c+1))
  rw [← hsplit] at hR
  rw [hR, envOf_append, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [length_envOf]; simp only [List.length_take]; omega)]
  simp [length_envOf, List.length_take, Nat.min_eq_left hc.le]

end LogicUnity.CrossRepo.Gain2Collapse
