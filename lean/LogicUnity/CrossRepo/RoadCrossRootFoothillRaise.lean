import LogicUnity.CrossRepo.RoadCrossRootFoothillLimit
import LogicUnity.CrossRepo.RoadCrossRootFoothillTables

/-!
# Raised copies only: without a loop all runs end

Systems of `RoadFootReachMono`, one row; leaves of kind 0 only fall away, so there are no copies beside
each other. A leaf of kind `i + 1` passes points `A`, becomes a point of kind `i`, and copies `A`.

* `raise_wf`: if a leaf never passes a point of the kind which it becomes, **all runs end**, for any
  number of kinds, and whatever else the rule allows. Cycles of length two or more do no harm here.

*Proof.* The path to the last leaf is a word. Its letters are pieces of forest: the point with all that
stands before it and with what it contained *when the path entered it*. A call replaces the end
`t a` of the path by `t b t b … t c₁ c₂ …`, where `b` is the letter of the new point and `c₁, c₂, …`
is the way into the old piece before the leaf. All of `b, c₁, c₂, …` are smaller pieces than `a`, each
smaller than the one before; so this is a chain of steps of a copying system for words. The letter `b`
does not occur in `t`: that is rareness with count 0 (`FoothillLimit.count_wf`).
-/

namespace LogicUnity.FoothillRaise
open Relation LogicUnity.CrossRepo.RoadFootReachMono LogicUnity.CrossRepo.RoadFootReachMono.F
  LogicUnity.CrossRepo.RoadFootBack LogicUnity.FoothillLimit LogicUnity.FoothillKinds

/-- One call; leaves of kind 0, or any leaf, may fall away. -/
inductive Up (Ok : ℕ → Ctx → Ctx → Prop) : F → F → Prop
  | off (C S i) : Up Ok (plug C (pt S i nil)) (plug C S)
  | go (A B S i k) (h : Ok (i + 1) A B) : Up Ok (plug (A ++ B) (pt S (i + 1) nil)) (plug (A ++ B) (it S i A k))

/-! ### Letters: pieces of forest, ordered by size -/

def wt : F → ℕ | nil => 0 | pt S k X => wt S + wt X + k + 1
theorem wt_fin (n : ℕ) : {X : F | wt X ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton nil).subset fun X h => ?_
    cases X with
    | nil => rfl
    | pt S k X => simp [wt] at h
  | succ n ih =>
    refine ((((ih.prod (Set.finite_le_nat n)).prod ih).image fun q => pt q.1.1 q.1.2 q.2).insert nil).subset fun X h => ?_
    cases X with
    | nil => exact .inl rfl
    | pt S k X =>
      simp only [Set.mem_setOf_eq, wt] at h
      exact .inr ⟨((S, k), X), ⟨⟨by simp; omega, by simp; omega⟩, by simp; omega⟩, rfl⟩

/-- Injective numbering. -/
def en : F → ℕ | nil => 0 | pt S k X => Nat.pair (en S) (Nat.pair k (en X)) + 1
theorem en_inj : Function.Injective en := by
  intro X
  induction X with
  | nil => intro Y h; cases Y with | nil => rfl | pt => simp [en] at h
  | pt S k X i1 i2 =>
    intro Y h
    cases Y with
    | nil => simp [en] at h
    | pt S' k' X' =>
      simp only [en, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [i1 h.1, h.2.1, i2 h.2.2]

noncomputable instance : LinearOrder F :=
  LinearOrder.lift' (fun X => toLex (wt X, en X)) fun X Y h => en_inj (by simpa using congrArg (fun q => (ofLex q).2) h)
theorem lt_of_wt {X Y : F} (h : wt X < wt Y) : X < Y := by
  show toLex (wt X, en X) < toLex (wt Y, en Y)
  exact Prod.Lex.toLex_lt_toLex.2 (.inl h)
theorem le_wt {X Y : F} (h : X ≤ Y) : wt X ≤ wt Y := by
  by_contra q; exact absurd (lt_of_wt (not_le.1 q)) (not_lt.2 h)
theorem iic_fin (a : F) : (Set.Iic a).Finite := (wt_fin (wt a)).subset fun _ h => le_wt h
instance : WellFoundedLT F := ⟨InvImage.wf (fun X => toLex (wt X, en X)) (wellFounded_lt (α := ℕ ×ₗ ℕ))⟩

/-- The copying system on words of pieces: the new letter must not be in the copied part. -/
abbrev Wd := Cp fun (b : F) t => t.count b ≤ 0
theorem wd_wf : WellFounded Wd := count_wf iic_fin fun _ => 0

/-! ### The path as a word -/

/-- The way into a piece: the pieces entered one after the other. -/
def way : F → List F | nil => [] | pt S k X => pt S k X :: way X
/-- The points of a word as a path (the innermost first). -/
def cx : List F → Ctx | [] => [] | nil :: u => cx u | pt S k _ :: u => cx u ++ [(S, k)]
/-- The forest that a word stands for: what the pieces contained once is forgotten. -/
def dec : List F → F | [] => nil | nil :: u => dec u | pt S k _ :: u => pt S k (dec u)

theorem dec_app (u v : List F) : dec (u ++ v) = plug (cx u) (dec v) := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    cases l with
    | nil => exact ih
    | pt S k X => simp only [List.cons_append, dec, cx, plug_app, ih]; rfl
theorem dec_way (X : F) : dec (way X) = X := by
  induction X with
  | nil => rfl
  | pt S k X _ ih => simp [way, dec, ih]
theorem way_ne (X : F) : ∀ l ∈ way X, l ≠ nil := by
  induction X with
  | nil => simp [way]
  | pt S k X _ ih => simpa [way] using ih
theorem cx_app (u v : List F) : cx (u ++ v) = cx v ++ cx u := by
  induction u with
  | nil => simp [cx]
  | cons l u ih => cases l <;> simp [cx, ih]
theorem cx_split : ∀ (u : List F) (A B : Ctx), (∀ l ∈ u, l ≠ nil) → cx u = A ++ B →
    ∃ v w, u = v ++ w ∧ cx w = A ∧ cx v = B
  | [], A, B, _, h => by
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
    exact ⟨[], [], rfl, rfl, rfl⟩
  | nil :: u, _, _, h, _ => absurd rfl (h nil (by simp))
  | pt S k X :: u, A, B, h, e => by
    rcases List.eq_nil_or_concat B with rfl | ⟨B', f, rfl⟩
    · exact ⟨[], pt S k X :: u, rfl, by simpa using e, rfl⟩
    · have e' : cx u ++ [(S, k)] = (A ++ B') ++ [f] := by
        rw [List.append_assoc]; exact e.trans (by rw [List.concat_eq_append])
      obtain ⟨e1, e2⟩ := List.append_inj' e' rfl
      obtain ⟨v, w, rfl, h1, h2⟩ := cx_split u A B' (fun l hl => h l (by simp [hl])) e1
      refine ⟨pt S k X :: v, w, rfl, h1, ?_⟩
      show cx v ++ [(S, k)] = _
      rw [h2, e2, List.concat_eq_append]
theorem mem_cx {S k X} : ∀ {u : List F}, pt S k X ∈ u → (S, k) ∈ cx u
  | l :: u, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [cx]
    · have := mem_cx h
      cases l <;> simp [cx, this]

/-- **The path enters an old piece.** -/
theorem enter (Y : F) : ∀ (h : List F) (a : F), wt Y < wt a → TransGen Wd (h ++ way Y) (h ++ [a]) := by
  induction Y with
  | nil => intro h a _; simpa [way] using TransGen.single (Cp.del h a)
  | pt S k X _ ih =>
    intro h a ha
    have h1 := ih (h ++ [pt S k X]) (pt S k X) (by simp [wt]; omega)
    have h2 : Wd (h ++ [pt S k X] ++ [pt S k X]) (h ++ [a]) := by
      have := Cp.cp (F := fun (b : F) t => t.count b ≤ 0) h [] a (pt S k X) 1 (lt_of_wt ha) (by simp)
      have e : h ++ [pt S k X] ++ [pt S k X] = h ++ cp ([] ++ [pt S k X]) (1 + 1) := by
        simp [cp, List.replicate_succ]
      rw [e]; simpa only [List.append_nil] using this
    simpa [way] using h1.tail h2

/-- The word of the copies. -/
def wi (ua : List F) (b S : F) : ℕ → List F | 0 => way S | n + 1 => b :: (ua ++ wi ua b S n)
theorem dec_wi (ua S i) (X : F) : ∀ n, dec (wi ua (pt S i X) S n) = it S i (cx ua) n
  | 0 => dec_way S
  | n + 1 => by simp only [wi, dec, dec_app, dec_wi ua S i X n, it]
theorem wi_cp (ua : List F) (b S) : ∀ n, ua ++ wi ua b S n = cp (ua ++ [b]) n ++ ua ++ way S
  | 0 => by simp [wi, cp]
  | n + 1 => by rw [wi, cp_succ', wi_cp ua b S n]; simp

theorem lift {Ok : ℕ → Ctx → Ctx → Prop} (no : ∀ i A B, Ok (i + 1) A B → ∀ f ∈ A, f.2 ≠ i) {w v : F}
    (s : Up Ok w v) (u : List F) (hu : ∀ l ∈ u, l ≠ nil) (e : dec u = w) :
    ∃ u', (∀ l ∈ u', l ≠ nil) ∧ dec u' = v ∧ TransGen Wd u' u := by
  have last : ∀ C S i, dec u = plug C (pt S i nil) → ∃ u0 X, u = u0 ++ [pt S i X] ∧ cx u0 = C := by
    intro C S i e
    rcases List.eq_nil_or_concat u with rfl | ⟨u0, l, rfl⟩
    · exact absurd e.symm (plug_ne C (by simp))
    · cases l with
      | nil => exact absurd rfl (hu nil (by simp))
      | pt S' i' X =>
        rw [List.concat_eq_append, dec_app] at e
        obtain ⟨rfl, rfl, rfl⟩ := plug_inj e
        exact ⟨u0, X, by simp, rfl⟩
  cases s with
  | off C S i =>
    obtain ⟨u0, X, rfl, rfl⟩ := last _ _ _ e
    refine ⟨u0 ++ way S, fun l hl => ?_, by rw [dec_app, dec_way], enter S u0 _ (by simp [wt]; omega)⟩
    rcases List.mem_append.1 hl with q | q
    · exact hu l (by simp [q])
    · exact way_ne S l q
  | go A B S i k h =>
    obtain ⟨u0, X, rfl, h0⟩ := last _ _ _ e
    obtain ⟨ub, ua, rfl, rfl, rfl⟩ := cx_split u0 A B (fun l hl => hu l (by simp [hl])) h0
    have nw : ∀ n, ∀ l ∈ wi ua (pt S i nil) S n, l ≠ nil := by
      intro n
      induction n with
      | zero => exact way_ne S
      | succ n ih =>
        intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · simp
        · rcases List.mem_append.1 hl with q | q
          · exact hu l (by simp [q])
          · exact ih l q
    refine ⟨ub ++ ua ++ wi ua (pt S i nil) S k, fun l hl => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hl with q | q
      · exact hu l (List.mem_append_left _ q)
      · exact nw k l q
    · rw [dec_app, dec_wi, cx_app]
    · have h1 : Wd (ub ++ cp (ua ++ [pt S i nil]) (k + 1)) (ub ++ ua ++ [pt S (i + 1) X]) := by
        refine Cp.cp ub ua _ (pt S i nil) k (lt_of_wt (by simp only [wt]; omega)) ?_
        rw [Nat.le_zero, List.count_eq_zero]
        exact fun q => no i _ _ h _ (mem_cx q) rfl
      have h2 := enter S (ub ++ cp (ua ++ [pt S i nil]) k ++ ua) (pt S i nil) (by simp only [wt]; omega)
      have e1 : ub ++ ua ++ wi ua (pt S i nil) S k =
          ub ++ cp (ua ++ [pt S i nil]) k ++ ua ++ way S := by
        rw [List.append_assoc, wi_cp]; simp
      have e2 : ub ++ cp (ua ++ [pt S i nil]) (k + 1) =
          ub ++ cp (ua ++ [pt S i nil]) k ++ ua ++ [pt S i nil] := by
        rw [cp_succ]; simp
      rw [e1]; rw [e2] at h1
      exact h2.tail h1

/-- **Raised copies only: if no leaf passes a point of the kind which it becomes, all runs end.** -/
theorem raise_wf {Ok : ℕ → Ctx → Ctx → Prop} (no : ∀ i A B, Ok (i + 1) A B → ∀ f ∈ A, f.2 ≠ i) :
    WellFounded fun v w => Up Ok w v := by
  have key : ∀ u : List F, (∀ l ∈ u, l ≠ nil) → Acc (fun v w => Up Ok w v) (dec u) := by
    intro u
    induction u using wd_wf.transGen.induction with
    | _ u ih =>
      intro hu
      refine ⟨_, fun v s => ?_⟩
      obtain ⟨u', h1, rfl, h2⟩ := lift no s u hu rfl
      exact ih u' h2 h1
  exact ⟨fun w => by simpa [dec_way] using key (way w) (way_ne w)⟩

/-- For tables: exactly the tables without a loop, for greatest reach and for free choice. -/
theorem raise_tab (P : ℕ → ℕ → Prop) (h : ∀ i, ¬ P (i + 1) i) :
    (WellFounded fun v w => Up (FoothillTables.Tab P) w v) ∧
      WellFounded fun v w => Up (FoothillTables.TabF P) w v :=
  ⟨raise_wf fun i _ _ q f hf e => h i (e ▸ q.1 f hf), raise_wf fun i _ _ q f hf e => h i (e ▸ q f hf)⟩

end LogicUnity.FoothillRaise

#print axioms LogicUnity.FoothillRaise.raise_wf
#print axioms LogicUnity.FoothillRaise.raise_tab
