import LogicUnity.CrossRepo.RnRespectingForestWQO
import LogicUnity.CrossRepo.RoadMixedRecogThmA

/-!
# Recognized Mixed tapes, part 5: Theorem B on forests

`en F`: the trees of F over nine labels, in the ordered trees of the library (`GTree`), where a node goes below another one only if its label is not larger. The marks are nodes with the largest label, so a
marked item can only go to a marked item; the labels whose parent has to be kept come next. **`inc_of_gap`**: an embedding of these trees gives `Inc`, if below the rows b, c, nc, nb there are no further
such rows except the leaf nb below b (`Ok`). `ct_ok`: the forests of sources have this property. **`ct_wqo`** (Theorem B on forests).
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.RnRespectingForestWQO
open LogicUnity.CrossRepo.MixedRows (Lab)
open FF

def nu : Lab → Fin 9 | .n => 0 | .a => 1 | .k => 2 | .g => 3 | .b => 4 | .nc => 5 | .nb => 6 | .c => 7
theorem nu_inj {l l' : Lab} (h : nu l = nu l') : l = l' := by cases l <;> cases l' <;> first | rfl | (exact absurd h (by decide))
theorem nu_lt (l : Lab) : nu l < 8 := by cases l <;> decide
theorem nu_dir {l l' : Lab} (h : nu l ≤ nu l') (d : l.dir = true) : l'.dir = true := by revert h d; cases l <;> cases l' <;> decide
def en : FF → List (GTree 9 Empty)
  | .nil => []
  | .cons l false k r => .node (nu l) (en k) :: en r
  | .cons l true k r => .node 8 [.node (nu l) (en k)] :: en r
/-- The tree with the root l and the items k. -/
def nd (l : Lab) (k : FF) : GTree 9 Empty := .node (nu l) (en k)
abbrev GE := GEmb (k := 9) (Q := Empty) (fun _ _ => True)

/-- What may stand below a row whose parent is kept. -/
def Bel (l : Lab) : FF → Prop | .nil => True | .cons l' x k r => (x = false ∧ (l'.dir = false ∨ l = .b ∧ l' = .nb ∧ k = .nil)) ∧ Bel l r
def Ok : FF → Prop | .nil => True | .cons l x k r => (x = true → l.dir = false) ∧ (l.dir = true → Bel l k) ∧ Ok k ∧ Ok r

theorem ge_le {l l' : Fin 9} {c c' : List (GTree 9 Empty)} (h : GE (.node l c) (.node l' c')) : l ≤ l' := by
  cases h with
  | diveNode a _ _ => exact a
  | matchNode _ => exact le_rfl

theorem ge_inv {a b : Fin 9} {c c' : List (GTree 9 Empty)} (h : GE (.node a c) (.node b c')) : (a = b ∧ List.SublistForall₂ GE c c') ∨ a ≤ b ∧ ∃ t ∈ c', GE (.node a c) t := by
  cases h with
  | diveNode q m e => exact .inr ⟨q, _, m, e⟩
  | matchNode h => exact .inl ⟨rfl, h⟩
/-- The marks. -/
theorem ge_right {l : Lab} {k : FF} {c : GTree 9 Empty} (h : GE (nd l k) (.node 8 [c])) : GE (nd l k) c := by
  rcases ge_inv h with ⟨e, _⟩ | ⟨_, t, m, h⟩
  · exact absurd (nu_lt l) (by rw [e]; decide)
  · rw [List.mem_singleton.mp m] at h; exact h
theorem ge_both {l l' : Lab} {k k' : FF} (h : GE (.node 8 [nd l k]) (.node 8 [nd l' k'])) : GE (nd l k) (nd l' k') := by
  rcases ge_inv h with ⟨_, h⟩ | ⟨_, t, m, h⟩
  · cases h with
    | cons e _ => exact e
    | cons_right h => cases h
  · rw [List.mem_singleton.mp m] at h
    exact absurd (ge_le h) (not_le.mpr (nu_lt l'))

/-- For an unmarked tree whose root has no kept parent, the mode is of no importance. -/
theorem Inc.free {m : Md} {F G : FF} (h : Inc m F G) : ∀ {l : Lab} {k : FF}, l.dir = false → F = .cons l false k .nil → ∀ m', Inc m' F G := by
  induction h with
  | nil => exact fun _ _ m' => .nil _ _
  | mat a b h h' _ _ =>
    intro l k d e m'
    simp only [FF.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact .mat (fun q => by rw [d] at q; cases q) nofun h (.nil _ _)
  | @down _ _ _ X Y _ _ _ e h h' i i' =>
    intro l k d e' m'
    subst e
    cases X with
    | nil => rw [nil_app] at e' ⊢; exact skip (i' d e' m')
    | cons l₁ x₁ k₁ r₁ =>
      simp only [cons_app, FF.cons.injEq] at e'
      obtain ⟨rfl, rfl, rfl, e'⟩ := e'
      cases r₁ with
      | nil =>
        rw [nil_app] at e'; subst e'
        exact under (i d rfl _)
      | cons => cases e'
/-- Below an exponent item the roots may get marks. -/
theorem Inc.remark {m : Md} {F G : FF} (h : Inc m F G) : m ≠ .top → Inc .exp (mark F) G := by
  have app : ∀ X Y : FF, mark (X ++ Y) = mark X ++ mark Y := by
    intro X Y
    induction X with
    | nil => rfl
    | cons l x k r _ i => rw [cons_app, mark, mark, i, cons_app]
  induction h with
  | nil => exact fun _ => .nil _ _
  | mat a b h _ _ i => exact fun q => .mat (fun d => (q (a d)).elim) (fun _ => rfl) h (i q)
  | down e _ _ i i' => exact fun q => by rw [e, app]; exact .down rfl (i (sub_top _ _)) (i' q)

/-- One tree, unmarked, into an unmarked one; and lists of trees. By the size of the target. -/
theorem gap_main (n : ℕ) :
    (∀ (l l' : Lab) (k k' : FF), (nd l' k').size ≤ n → Ok (.cons l false k .nil) → Ok (.cons l' false k' .nil) → GE (nd l k) (nd l' k') → Inc .top (.cons l false k .nil) (.cons l' false k' .nil)) ∧
    ∀ F G : FF, GTree.sizeList (en G) ≤ n → Ok F → Ok G → List.SublistForall₂ GE (en F) (en G) → Inc .top F G := by
  induction n with
  | zero =>
    refine ⟨fun l l' k k' s => absurd (GTree.size_pos (nd l' k')) (by omega), fun F G s _ _ h => ?_⟩
    cases G with
    | nil => cases F with
      | nil => exact .nil _ _
      | cons l x k r => cases x <;> cases h
    | cons l x k r =>
      cases x <;> (rw [en, GTree.sizeList, GTree.size] at s; omega)
  | succ n ih =>
    obtain ⟨T, S⟩ := ih
    -- an unmarked tree into a tree of the list k'
    have into : ∀ (l : Lab) (k : FF), Ok (.cons l false k .nil) → ∀ k' : FF, GTree.sizeList (en k') ≤ n → Ok k' → ∀ c ∈ en k', GE (nd l k) c →
        l.dir = false ∧ Inc .oth (.cons l false k .nil) k' ∨ ∃ (l'' : Lab) (k'' : FF), l''.dir = true ∧ c = nd l'' k'' := by
      intro l k ok k' s ok' c m e
      induction k' with
      | nil => cases m
      | cons l' y k₁ r _ i =>
        have sz : (nd l' k₁).size ≤ n := by cases y <;> (simp only [en, GTree.sizeList, GTree.size] at s; simp only [nd, GTree.size]; omega)
        have oT : Ok (.cons l' false k₁ .nil) := ⟨nofun, ok'.2.1, ok'.2.2.1, trivial⟩
        have hr : GTree.sizeList (en r) ≤ n := by cases y <;> (simp only [en, GTree.sizeList] at s; omega)
        have tail : c ∈ en r → l.dir = false ∧ Inc .oth (.cons l false k .nil) (.cons l' y k₁ r) ∨ ∃ (l'' : Lab) (k'' : FF), l''.dir = true ∧ c = nd l'' k'' := fun m =>
          (i hr ok'.2.2.2 m).imp (fun h => ⟨h.1, .skip h.2⟩) id
        have here : GE (nd l k) (nd l' k₁) → l.dir = false → Inc .oth (.cons l false k .nil) (.cons l' y k₁ r) := fun e d => by
          have h := (T l l' k k₁ sz ok oT e).free d rfl .oth
          rcases h.one with ⟨rfl, h'⟩ | h | h
          · exact .mat (fun q => by rw [d] at q; cases q) nofun h' (.nil _ _)
          · exact .under (h.free d rfl _)
          · exact (Inc.not_nil h).elim
        cases y with
        | false =>
          rcases List.mem_cons.mp m with rfl | m
          · cases d : l'.dir with
            | true => exact .inr ⟨l', k₁, d, rfl⟩
            | false =>
              have d' : l.dir = false := by
                cases q : l.dir with
                | false => rfl
                | true => rw [nu_dir (ge_le e) q] at d; cases d
              exact .inl ⟨d', here e d'⟩
          · exact tail m
        | true =>
          rcases List.mem_cons.mp m with rfl | m
          · have e' : GE (nd l k) (nd l' k₁) := by exact ge_right e
            have d := ok'.1 rfl
            have d' : l.dir = false := by
              cases q : l.dir with
              | false => rfl
              | true => rw [nu_dir (ge_le e') q] at d; cases d
            exact .inl ⟨d', here e' d'⟩
          · exact tail m
    have T' : ∀ (l l' : Lab) (k k' : FF), (nd l' k').size ≤ n+1 → Ok (.cons l false k .nil) → Ok (.cons l' false k' .nil) → GE (nd l k) (nd l' k') → Inc .top (.cons l false k .nil) (.cons l' false k' .nil) := by
      intro l l' k k' s₀ ok ok' e₀
      have s' : GTree.sizeList (en k') ≤ n := by rw [nd, GTree.size] at s₀; omega
      rcases ge_inv e₀ with ⟨q, h⟩ | ⟨q, c, m, e⟩
      · obtain rfl := nu_inj q
        exact .mat (fun _ => rfl) nofun (S k k' s' ok.2.2.1 ok'.2.2.1 h) (.nil _ _)
      · rcases into l k ok k' s' ok'.2.2.1 _ m e with ⟨_, h⟩ | ⟨l'', k'', d, rfl⟩
        · exact .under h
        · by_cases d' : l'.dir = true
          · -- below a row with a kept parent: only nb below b
            have B := ok'.2.1 d'
            have : l' = .b ∧ l'' = .nb ∧ en k'' = [] := by
              clear s₀ s' ok' T S into e e₀ q
              induction k' with
              | nil => cases m
              | cons l₁ y k₁ r _ i =>
                obtain ⟨⟨rfl, u⟩, B⟩ := B
                rcases List.mem_cons.mp m with m | m
                · simp only [nd, GTree.node.injEq] at m
                  obtain ⟨m, m'⟩ := m
                  obtain rfl := nu_inj m
                  rcases u with u | ⟨u, rfl, rfl⟩
                  · rw [d] at u; cases u
                  · exact ⟨u, rfl, m'⟩
                · exact i m B
            obtain ⟨rfl, rfl, z⟩ := this
            unfold nd at e
            rw [z] at e
            rcases ge_inv e with ⟨h, _⟩ | ⟨_, _, m, _⟩
            · exact absurd q (by rw [h]; decide)
            · cases m
          · -- no such row can go below another one
            have : l.dir = false := by
              cases r : l.dir with
              | false => rfl
              | true => exact (d' (nu_dir q r)).elim
            -- the child l'' stands below a row without a kept parent
            have go : ∀ k' : FF, GTree.sizeList (en k') ≤ n → Ok k' → nd l'' k'' ∈ en k' → Inc .oth (.cons l false k .nil) k' := by
              intro k'
              induction k' with
              | nil => intro _ _ m; cases m
              | cons l₁ y k₁ r _ i =>
                intro s ok' m
                have hr : GTree.sizeList (en r) ≤ n := by cases y <;> (simp only [en, GTree.sizeList] at s; omega)
                have sz : (nd l₁ k₁).size ≤ n := by cases y <;> (simp only [en, GTree.sizeList, GTree.size] at s; simp only [nd, GTree.size]; omega)
                cases y with
                | false =>
                  rcases List.mem_cons.mp m with m | m
                  · rw [m] at e
                    have h := (T l l₁ k k₁ sz ok ⟨nofun, ok'.2.1, ok'.2.2.1, trivial⟩ e).free this rfl .oth
                    rcases h.one with ⟨rfl, h'⟩ | h | h
                    · exact .mat (fun q => by rw [this] at q; cases q) nofun h' (.nil _ _)
                    · exact .under h
                    · exact (Inc.not_nil h).elim
                  · exact .skip (i hr ok'.2.2.2 m)
                | true =>
                  rcases List.mem_cons.mp m with m | m
                  · simp only [nd, GTree.node.injEq] at m
                    exact absurd (nu_lt l'') (by rw [m.1]; decide)
                  · exact .skip (i hr ok'.2.2.2 m)
            exact .under (go k' s' ok'.2.2.1 m)
    refine ⟨T', ?_⟩
    intro F G
    induction G generalizing F with
    | nil =>
      intro _ _ _ h
      cases F with
      | nil => exact .nil _ _
      | cons l x k r => cases x <;> cases h
    | cons l' y k' r' _ i =>
      intro s okF okG h
      have hr : GTree.sizeList (en r') ≤ n+1 := by cases y <;> (simp only [en, GTree.sizeList] at s; omega)
      have sz : (nd l' k').size ≤ n+1 := by cases y <;> (simp only [en, GTree.sizeList, GTree.size] at s; simp only [nd, GTree.size]; omega)
      have oT : Ok (.cons l' false k' .nil) := ⟨nofun, okG.2.1, okG.2.2.1, trivial⟩
      cases F with
      | nil => exact .nil _ _
      | cons l x k r =>
        have oF : Ok (.cons l false k .nil) := ⟨nofun, okF.2.1, okF.2.2.1, trivial⟩
        have skip' : List.SublistForall₂ GE (en (.cons l x k r)) (en r') → Inc .top (.cons l x k r) (.cons l' y k' r') := fun h => .skip (i _ hr okF okG.2.2.2 h)
        -- the first trees
        have first : (x = true → y = true) → GE (nd l k) (nd l' k') → List.SublistForall₂ GE (en r) (en r') → Inc .top (.cons l x k r) (.cons l' y k' r') := by
          intro xy e h
          have t := T' l l' k k' sz oF oT e
          have j := i r hr okF.2.2.2 okG.2.2.2 h
          rcases t.one with ⟨rfl, t'⟩ | t | t
          · exact .mat (fun _ => rfl) (fun q => by rw [xy q]; rfl) t' j
          · refine .down (X := .cons l x k .nil) rfl ?_ j
            cases x with
            | false =>
              have d : l.dir = false := by
                cases q : l.dir with
                | false => rfl
                | true =>
                  have := (t.top_le q).2 (by simp [Md.sub])
                  simp [top] at this
              exact t.free d rfl _
            | true => rw [xy rfl]; exact t.remark (by simp [Md.sub])
          · exact (Inc.not_nil t).elim
        cases x with
        | false =>
          cases y with
          | false =>
            cases h with
            | cons e h => exact first nofun e h
            | cons_right h => exact skip' h
          | true =>
            cases h with
            | cons e h =>
              exact first nofun (ge_right e) h
            | cons_right h => exact skip' h
        | true =>
          cases y with
          | false =>
            cases h with
            | cons e h => exact absurd (ge_le e) (not_le.mpr (nu_lt l'))
            | cons_right h => exact skip' h
          | true =>
            cases h with
            | cons e h =>
              exact first (fun _ => rfl) (ge_both e) h
            | cons_right h => exact skip' h

/-- **An embedding of the trees gives `Inc`.** -/
theorem inc_of_gap {F G : FF} (a : Ok F) (b : Ok G) (h : List.SublistForall₂ GE (en F) (en G)) : Inc .top F G := (gap_main _).2 F G le_rfl a b h

/-! ### The forests of sources -/

/-- No root has a kept parent. -/
def Nd : FF → Prop | .nil => True | .cons l _ _ r => l.dir = false ∧ Nd r
theorem nd_app : ∀ {F G : FF}, Nd F → Nd G → Nd (F ++ G) | .nil, _, _, h => h | .cons _ _ _ _, _, h, h' => ⟨h.1, nd_app h.2 h'⟩
theorem ok_app : ∀ {F G : FF}, Ok F → Ok G → Ok (F ++ G) | .nil, _, _, h => h | .cons _ _ _ _, _, ⟨a, b, c, h⟩, h' => ⟨a, b, c, ok_app h h'⟩
theorem ok_mark : ∀ {F : FF}, Nd F → Ok F → Ok (mark F) | .nil, _, _ => trivial | .cons _ _ _ _, n, ⟨_, b, c, h⟩ => ⟨fun _ => n.1, b, c, ok_mark n.2 h⟩
theorem bel_of {l : Lab} : ∀ {F : FF}, Nd F → Unf F → Bel l F | .nil, _, _ => trivial | .cons _ _ _ _, n, u => ⟨⟨u.1, .inl n.1⟩, bel_of n.2 u.2⟩
theorem pad_ok : ∀ j, Ok (pad j) | 0 => by simp [pad, Ok, Bel, Lab.dir] | j+1 => ok_app (pad_ok j) (by simp [Ok, Bel, Lab.dir])
section
variable {j d : ℕ} {C : Fin d → FF}
theorem fo_ok (h : ∀ i, Ok (C i)) : ∀ t : Tm, Nd (fo j d C t) ∧ Ok (fo j d C t)
  | .nil => ⟨trivial, trivial⟩
  | .ev _ p => by
    rw [fo]
    split_ifs with q
    · exact ⟨⟨rfl, trivial⟩, nofun, nofun, ok_app (pad_ok j) ⟨nofun, nofun, h ⟨p, q⟩, trivial⟩, trivial⟩
    · exact ⟨⟨rfl, trivial⟩, nofun, nofun, trivial, trivial⟩
  | .sq s t => by rw [fo]; exact ⟨nd_app (fo_ok h s).1 (fo_ok h t).1, ok_app (fo_ok h s).2 (fo_ok h t).2⟩
  | .ex s a => by
    obtain ⟨n, o⟩ := fo_ok h s
    obtain ⟨n', o'⟩ := fo_ok h a
    rw [fo]
    cases e : fo j d C s with
    | nil => exact ⟨trivial, trivial⟩
    | cons l x k r =>
      rw [e] at n o
      exact ⟨⟨n.1, trivial⟩, o.1, fun q => (by rw [n.1] at q; cases q), ok_app (ok_app o.2.2.1 o.2.2.2) (ok_mark n' o'), trivial⟩
  | .dr s _ => by rw [fo]; exact fo_ok h s
end
theorem fp_ok : Nd fp ∧ Unf fp ∧ Ok fp := by simp [fp, Nd, Unf, Ok, Bel, Lab.dir]
theorem pc_ok : ∀ (p : Mixed) (j : ℕ), Nd (pc p j) ∧ Unf (pc p j) ∧ Ok (pc p j)
  | .seed, _ => ⟨trivial, trivial, trivial⟩
  | .raise t, j => pc_ok t (j+1)
  | .move a b d K w, j => by
    obtain ⟨n, u, o⟩ := pc_ok a j
    obtain ⟨n', u', o'⟩ := pc_ok b j
    obtain ⟨m, v, q⟩ := fp_ok
    rw [pc_move]
    refine ⟨nd_app n ⟨rfl, trivial⟩, (unf_app _ _).mpr ⟨u, rfl, trivial⟩, ok_app o ⟨nofun, nofun, ok_app (pad_ok j) ?_, trivial⟩⟩
    exact ⟨nofun, fun _ => bel_of (nd_app m n) ((unf_app _ _).mpr ⟨v, u⟩), ok_app q o, nofun, fun _ => bel_of (nd_app m n') ((unf_app _ _).mpr ⟨v, u'⟩), ok_app q o',
      (fo_ok (fun i => ok_app q (pc_ok (K i) j).2.2) _).2⟩
/-- The forest of a tape that carries the source p. -/
def fr (p : Mixed) : FF := .cons .n false (ct p 0) .nil
theorem fr_ok (p : Mixed) : Ok (fr p) := ⟨nofun, nofun, ok_app fp_ok.2.2 (pc_ok p 0).2.2, trivial⟩
/-- **Theorem B on forests.** -/
theorem fr_wqo : WellQuasiOrdered fun p q : Mixed => Inc .top (fr p) (fr q) := fun f => by
  obtain ⟨i, j, l, h⟩ := gTree_wqo 9 (Q := Empty) (R := fun _ _ => True) (fun f => (f 0).elim) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun n => nd .n (ct (f n) 0))
  exact ⟨i, j, l, inc_of_gap (fr_ok _) (fr_ok _) (.cons h .nil)⟩
/-- Theorem A on forests, with this name. -/
theorem fr_le {p q : Mixed} (l : p.legal) (k : q.legal) (h : Inc .top (fr p) (fr q)) : p.cmp q ≠ .gt := le_of_inc l k h
#print axioms fr_wqo
end LogicUnity.CrossRepo.MixedRecog
