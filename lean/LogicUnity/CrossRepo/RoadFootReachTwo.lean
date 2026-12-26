import LogicUnity.CrossRepo.RoadFootReachOne

/-!
# Lifting contents, and less reach, for jumps at most 2 and every bound

Same general system as in `RoadFootReachMono`, kinds 0 and 1 only. A last leaf of kind 1 passes over at most `m 1` points of kind 1,
`m 1` arbitrary, finite or not.

The order `Rl none X X'`: insert points; lift a beginning of a row onto a new point of kind 1; and `dp`: a point `T 1(X)` may be
compared with `G 1(X')` although `T` has no counterpart in `G`, if it had one before `X` and `X'` grew: `T 1(A)` against `G 1(A')`,
and `X`, `X'` arise from `A`, `A'` by related additions (`Rl (some (A, A'))`).

The point of the proof (`shift`): a leaf below too many points is moved out of the innermost ones, until it passes as many points as
in the smaller word. The points passed are then paired off in a shifted way, and this is what `dp` allows.
-/

namespace LogicUnity.CrossRepo.RoadFootReachTwo
open Relation RoadFootReachMono RoadFootReachMono.F

inductive Rl : Option (F × F) → F → F → Prop
  | bot (X) : Rl none nil X
  | ins {S S'} (k X) : Rl none S S' → Rl none S (pt S' k X)
  | lift {S X'} (T) : Rl none S X' → Rl none S (pt T 1 X')
  | pt {S S' k Z Z'} : k ≤ 1 → Rl none S S' → Rl none Z Z' → Rl none (pt S k Z) (pt S' k Z')
  | dp {T G A A' X X'} : Rl none (pt T 1 A) (pt G 1 A') → Rl (some (A, A')) X X' → Rl none (pt T 1 X) (pt G 1 X')
  | sb0 {A A' k Z Z'} : k ≤ 1 → Rl none A A' → Rl none Z Z' → Rl (some (A, A')) (pt A k Z) (pt A' k Z')
  | sb {A A' X X' k Z Z'} : k ≤ 1 → Rl (some (A, A')) X X' → Rl none Z Z' → Rl (some (A, A')) (pt X k Z) (pt X' k Z')
  | dd {T G A A' X X'} : Rl none (pt T 1 A) (pt G 1 A') → Rl (some (A, A')) X X' →
      Rl (some (pt T 1 A, pt G 1 A')) (pt T 1 X) (pt G 1 X')
theorem Rl.toNone {o X X'} (h : Rl o X X') : Rl none X X' := by
  induction h with
  | bot X => exact .bot X
  | ins k X _ ih => exact .ins k X ih
  | lift T _ ih => exact .lift T ih
  | pt hk _ _ i j => exact .pt hk i j
  | dp h1 h2 _ _ => exact .dp h1 h2
  | sb0 hk _ _ i j => exact .pt hk i j
  | sb hk _ _ i j => exact .pt hk i j
  | dd h1 h2 _ _ => exact .dp h1 h2
theorem Rl.ne {o X X'} (h : Rl o X X') (ho : o ≠ none) : X ≠ nil := by
  cases h <;> simp_all
theorem Rl.refl (X) (h : RoadFootReachCount.Kd 1 X) : Rl none X X := by
  induction X with
  | nil => exact .bot _
  | pt S k X i j => exact .pt h.2.1 (i h.1) (j h.2.2)

/-- As `Rl`, but the additions may be missing. -/
def Rb : Option (F × F) → F → F → Prop
  | none, X, X' => Rl none X X'
  | some (A, A'), X, X' => (X = A ∧ X' = A' ∧ Rl none A A') ∨ Rl (some (A, A')) X X'
theorem Rb.toNone {o X X'} (h : Rb o X X') : Rl none X X' := by
  rcases o with _ | ⟨A, A'⟩
  · exact h
  · rcases h with ⟨rfl, rfl, h⟩ | h
    · exact h
    · exact h.toNone
theorem Rl.toRb {o X X'} (h : Rl o X X') : Rb o X X' := by
  rcases o with _ | ⟨A, A'⟩
  · exact h
  · exact .inr h
theorem add {o P P' k V V'} (hk : k ≤ 1) (h : Rb o P P') (h' : Rl none V V') : Rl o (pt P k V) (pt P' k V') := by
  rcases o with _ | ⟨A, A'⟩
  · exact .pt hk h h'
  · rcases h with ⟨rfl, rfl, h⟩ | h
    · exact .sb0 hk h h'
    · exact .sb hk h h'
/-- The frame `T 1(·)` against `G 1(·)` with the additions `A`, `A'` stands in a row with the condition `o`. -/
def Fit (o : Option (F × F)) (T G A A' : F) : Prop := o = none ∨ o = some (pt T 1 A, pt G 1 A')
theorem deep {o T G A A' V V'} (ho : Fit o T G A A') (h : Rl none (pt T 1 A) (pt G 1 A')) (h' : Rl (some (A, A')) V V') :
    Rl o (pt T 1 V) (pt G 1 V') := by
  rcases ho with rfl | rfl
  · exact .dp h h'
  · exact .dd h h'
theorem deep' {o T G A A' V V'} (ho : Fit o T G A A') (h : Rl none (pt T 1 A) (pt G 1 A')) (h' : Rb (some (A, A')) V V') :
    Rb o (pt T 1 V) (pt G 1 V') := by
  rcases h' with ⟨rfl, rfl, _⟩ | h'
  · rcases ho with rfl | rfl
    · exact h
    · exact .inl ⟨rfl, rfl, h⟩
  · exact (deep ho h h').toRb

inductive CR : Option (F × F) → Ctx → Ctx → Prop
  | nil : CR none [] []
  | wrap {C C'} (T) : CR none C C' → CR none C ((T, 1) :: C')
  | same {o C C' P P' k} : k ≤ 1 → CR o C C' → Rb o P P' → CR none ((P, k) :: C) ((P', k) :: C')
  | deep {o C C' T G A A'} : CR o C C' → Fit o T G A A' → Rl none (pt T 1 A) (pt G 1 A') →
      CR (some (A, A')) ((T, 1) :: C) ((G, 1) :: C')
theorem plug_CR {o C C'} (h : CR o C C') : ∀ {Z Z'}, Rb o Z Z' → Rl none (plug C Z) (plug C' Z') := by
  induction h with
  | nil => exact fun h => h
  | wrap T _ ih => exact fun h => ih (.lift T h)
  | same hk _ hP ih => exact fun h => ih (add hk hP h).toRb
  | deep _ ho hA ih => exact fun h => ih (deep' ho hA h)
theorem CR.kd {o C C'} (h : CR o C C') : ∀ f ∈ C', f.2 ≤ 1 := by
  induction h with
  | nil => simp
  | wrap T _ ih => simpa using ih
  | same hk _ _ ih => simpa [hk] using ih
  | deep _ _ _ ih => simpa using ih

inductive Stk : Ctx → F → Ctx → F → Prop
  | nil {S Y} : Rl none S Y → Stk [] S [] Y
  | snoc {D S E Y P G} : Stk D S E Y → Rl none (pt P 1 (plug D S)) (pt G 1 (plug E Y)) → Stk (D ++ [(P, 1)]) S (E ++ [(G, 1)]) Y
theorem Stk.shift {D S E Y} (h : Stk D S E Y) : ∀ {T G E'}, E ++ [(T, 1)] = (G, 1) :: E' → Stk D S E' (pt G 1 Y) := by
  induction h with
  | nil h =>
    intro T G E' e
    simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e; exact .nil (.lift _ h)
  | @snoc D S E Y P G0 _ hr ih =>
    intro T G E' e
    obtain ⟨E0, h0⟩ : ∃ E0, E ++ [(G0, 1)] = (G, 1) :: E0 := by
      cases E with
      | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e; exact ⟨[], by simp [e.1]⟩
      | cons g E => simp only [List.cons_append, List.cons.injEq] at e; exact ⟨E ++ [(G0, 1)], by simp [e.1]⟩
    rw [h0, List.cons_append] at e
    obtain rfl := (List.cons.inj e).2
    refine .snoc (ih h0) (.lift _ ?_)
    have : plug E0 (pt G 1 Y) = pt G0 1 (plug E Y) := by
      change plug ((G, 1) :: E0) Y = _
      rw [← h0, plug_app]; rfl
    rw [this]; exact hr
theorem Stk.top {D S E Y} (h : Stk D S E Y) {Z Z'} (hZ : Rl none Z Z') :
    Rl (some (plug D S, plug E Y)) (plug D (pt S 0 Z)) (plug E (pt Y 0 Z')) := by
  induction h with
  | nil h => exact .sb0 (Nat.zero_le _) h hZ
  | snoc _ hr ih => simp only [plug_app]; exact .dd hr ih
theorem Stk.base {D S E Y} (h : Stk D S E Y) : Rl none (plug D S) (plug E Y) := by
  cases h with
  | nil h => exact h
  | snoc _ hr => simp only [plug_app]; exact hr

section sim
variable {m : ℕ → ℕ∞} (ex : ∀ i C, ∃ A B, C = A ++ B ∧ Bd m i A B)
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
include ex
theorem out (C S k X) : plug C (pt S k X) ⟶* plug C S := (erase' ex C S k X).tail (rem' ex C S k)
theorem popOne (C T Y) {i} (hi : i ≤ 1) : plug ((T, 1) :: C) (pt Y i nil) ⟶* plug C (pt (pt T 1 Y) i nil) :=
  ((lower ex ((T, 1) :: C) Y (Nat.zero_le i)).tail (.zero T 1 C Y 1)).trans
    ((erase' ex C (pt T 1 Y) 1 Y).trans (lower ex _ _ hi))

theorem pl {o W V} (h : Rl o W V) : ∀ {P k Y C C'}, W = pt P k Y → CR o C C' → ∃ o' C'' P' Y',
    (plug C' V ⟶* plug C'' (pt P' k Y')) ∧ k ≤ 1 ∧ CR o' C C'' ∧ ((Rb o' P P' ∧ Rl none Y Y') ∨
      (k = 1 ∧ ∃ A A', Fit o' P P' A A' ∧ Rl none (pt P 1 A) (pt P' 1 A') ∧ Rl (some (A, A')) Y Y')) := by
  induction h with
  | bot => intro _ _ _ _ _ h; cases h
  | ins k X _ ih =>
    intro _ _ _ _ C' h c
    obtain ⟨o', C'', P', Y', r, rest⟩ := ih h c
    exact ⟨o', C'', P', Y', (out ex _ _ _ _).trans r, rest⟩
  | lift T _ ih => intro _ _ _ _ C' h c; exact ih h (C' := (T, 1) :: C') (.wrap T c)
  | pt hk h1 h2 => intro _ _ _ _ C' h c; cases h; exact ⟨_, C', _, _, .refl, hk, c, .inl ⟨h1, h2⟩⟩
  | dp h1 h2 => intro _ _ _ _ C' h c; cases h; exact ⟨_, C', _, _, .refl, le_rfl, c, .inr ⟨rfl, _, _, .inl rfl, h1, h2⟩⟩
  | sb0 hk h1 h2 => intro _ _ _ _ C' h c; cases h; exact ⟨_, C', _, _, .refl, hk, c, .inl ⟨.inl ⟨rfl, rfl, h1⟩, h2⟩⟩
  | sb hk h1 h2 => intro _ _ _ _ C' h c; cases h; exact ⟨_, C', _, _, .refl, hk, c, .inl ⟨.inr h1, h2⟩⟩
  | dd h1 h2 => intro _ _ _ _ C' h c; cases h; exact ⟨_, C', _, _, .refl, le_rfl, c, .inr ⟨rfl, _, _, .inr rfl, h1, h2⟩⟩
theorem dec (C) : ∀ {Y W}, Y ≠ nil → Rl none (plug C Y) W → ∃ o C' Y', (W ⟶* plug C' Y') ∧ CR o C C' ∧ Rl o Y Y' := by
  induction C with
  | nil => exact fun {Y W} _ h => ⟨none, [], W, .refl, .nil, h⟩
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    intro Y W hY h
    obtain ⟨o, C', V, r, c, e⟩ := ih (by simp) h
    obtain ⟨o', C'', P', Y', r', hk, c', e'⟩ := pl ex e rfl c
    rcases e' with ⟨h1, h2⟩ | ⟨rfl, A, A', h1, h2, h3⟩
    · exact ⟨none, (P', k) :: C'', Y', r.trans r', .same hk c' h1, h2⟩
    · exact ⟨some (A, A'), (P', 1) :: C'', Y', r.trans r', .deep c' h1 h2, h3⟩
theorem leaf {C S i w'} (e : Rl none (plug C (pt S i nil)) w') :
    ∃ o C' S', (w' ⟶* plug C' (pt S' i nil)) ∧ i ≤ 1 ∧ CR o C C' ∧ Rb o S S' := by
  obtain ⟨o, C', Y', r, c, e⟩ := dec ex C (by simp) e
  obtain ⟨o', C'', S', X', r', hi, c', e'⟩ := pl ex e rfl c
  rcases e' with ⟨h1, _⟩ | ⟨_, A, A', _, _, h3⟩
  · exact ⟨o', C'', S', (r.trans r').trans (erase' ex _ _ _ _), hi, c', h1⟩
  · exact absurd rfl (h3.ne (by simp))

theorem zeros {o C C'} (h : CR o C C') : ∀ {P j B S S'} (k), C = (P, j) :: B → Rb o S S' →
    ∃ v, TransGen (Step (Bd m)) (plug C' (pt S' 0 nil)) v ∧ Rl none (plug B (rep P j S k)) v := by
  have reps : ∀ {o P P' j S S'}, Rl o (pt P j S) (pt P' j S') → j ≤ 1 → Rl none S S' → ∀ k,
      Rl o (rep P j S k) (rep P' j S' k) := by
    intro o P P' j S S' h1 hj h k
    induction k with
    | zero => exact h1
    | succ k ih => exact add hj ih.toRb h
  induction h with
  | nil => intro _ _ _ _ _ _ h; cases h
  | @wrap C C' T c ih =>
    intro P j B S S' k h e
    obtain ⟨v, r, e'⟩ := ih k h (.lift T e)
    exact ⟨v, TransGen.trans_right (popOne ex C' T S' (Nat.zero_le _)) r, e'⟩
  | @same o C C' P P' k0 hk c hP ih =>
    intro _ _ _ S S' k h e
    cases h
    exact ⟨_, .single (.zero P' k0 C' S' k), plug_CR c (reps (add hk hP e) hk e k).toRb⟩
  | @deep o C C' T G A A' c ho hA ih =>
    intro _ _ _ S S' k h e
    cases h
    refine ⟨_, .single (.zero G 1 C' S' k), plug_CR c ?_⟩
    cases k with
    | zero => exact deep' ho hA e
    | succ k =>
      have h1 := deep' ho hA e
      have : ∀ k, Rl o (rep T 1 S (k + 1)) (rep G 1 S' (k + 1)) := fun k => by
        induction k with
        | zero => exact add le_rfl h1 e.toNone
        | succ k ih => exact add le_rfl ih.toRb e.toNone
      exact (this k).toRb

/-- The leaf is moved outwards until the points `A` and equally many points of the greater word are left. -/
theorem shift {o C C'} (h : CR o C C') : ∀ {A B D S E Y}, C = A ++ B → (∀ f ∈ A, 1 ≤ f.2) → Stk D S E Y →
    (∀ f ∈ E, f.2 = 1) → Rb o (plug D S) (plug E Y) →
    (∀ Z Z', Rl none Z Z' → Rl o (plug D (pt S 0 Z)) (plug E (pt Y 0 Z'))) →
    ∃ o' E' Y' B', (plug (E ++ C') (pt Y 1 nil) ⟶* plug (E' ++ B') (pt Y' 1 nil)) ∧ E'.length = E.length + A.length ∧
      (∀ f ∈ E', f.2 = 1) ∧ CR o' B B' ∧ Rb o' (plug (D ++ A) S) (plug E' Y') ∧
      ∀ Z Z', Rl none Z Z' → Rl o' (plug (D ++ A) (pt S 0 Z)) (plug E' (pt Y' 0 Z')) := by
  induction h with
  | nil =>
    intro A B D S E Y h hA _ hE hb ht
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
    exact ⟨_, E, Y, [], .refl, rfl, hE, .nil, by simpa using hb, by simpa using ht⟩
  | @wrap C C' T c ih =>
    intro A B D S E Y h hA hs hE hb ht
    obtain ⟨G, E', e⟩ : ∃ G E', E ++ [(T, 1)] = (G, 1) :: E' := by
      cases E with
      | nil => exact ⟨T, [], rfl⟩
      | cons g E => obtain ⟨a, b⟩ := g; have : b = 1 := hE (a, b) (by simp); subst this; exact ⟨a, E ++ [(T, 1)], rfl⟩
    have hs' := hs.shift e
    have hE' : ∀ f ∈ E', f.2 = 1 := fun f hf => by
      have : f ∈ E ++ [(T, 1)] := by rw [e]; exact List.mem_cons_of_mem _ hf
      rcases List.mem_append.1 this with q | q
      · exact hE f q
      · rw [List.mem_singleton.1 q]
    obtain ⟨o', E2, Y2, B2, r, hl, rest⟩ := ih h hA hs' hE' hs'.base fun _ _ hZ => (hs'.top hZ).toNone
    refine ⟨o', E2, Y2, B2, ReflTransGen.trans ?_ r, ?_, rest⟩
    · have : E ++ (T, 1) :: C' = (G, 1) :: (E' ++ C') := by
        rw [← List.cons_append, ← e]; simp
      rw [this]; exact popOne ex _ _ _ le_rfl
    · have := congrArg List.length e
      simp at this; omega
  | @same o C C' P P' k hk c hP ih =>
    intro A B D S E Y h hA hs hE hb ht
    cases A with
    | nil => subst h; exact ⟨_, E, Y, _, .refl, rfl, hE, .same hk c hP, by simpa using hb, by simpa using ht⟩
    | cons f A =>
      cases h
      obtain rfl : k = 1 := le_antisymm hk (hA (P, k) (by simp))
      have q := add le_rfl hP hb
      obtain ⟨o', E2, Y2, B2, r, hl, h1, h2, h3, h4⟩ := ih (D := D ++ [(P, 1)]) (E := E ++ [(P', 1)]) rfl
        (fun g hg => hA g (by simp [hg])) (hs.snoc q.toNone) (by simpa [or_imp, forall_and] using hE)
        (by simp only [plug_app]; exact q.toRb) (fun _ _ hZ => by simp only [plug_app]; exact add le_rfl hP (ht _ _ hZ))
      refine ⟨o', E2, Y2, B2, by simpa using r, by simp at hl ⊢; omega, h1, h2, by simpa using h3, fun _ _ hZ => by simpa using h4 _ _ hZ⟩
  | @deep o C C' T G A0 A0' c ho hA0 ih =>
    intro A B D S E Y h hA hs hE hb ht
    cases A with
    | nil => subst h; exact ⟨_, E, Y, _, .refl, rfl, hE, .deep c ho hA0, by simpa using hb, by simpa using ht⟩
    | cons f A =>
      cases h
      have q := deep' ho hA0 hb
      obtain ⟨o', E2, Y2, B2, r, hl, h1, h2, h3, h4⟩ := ih (D := D ++ [(T, 1)]) (E := E ++ [(G, 1)]) rfl
        (fun g hg => hA g (by simp [hg])) (hs.snoc q.toNone) (by simpa [or_imp, forall_and] using hE)
        (by simp only [plug_app]; exact q) (fun _ _ hZ => by simp only [plug_app]; exact deep ho hA0 (ht _ _ hZ))
      refine ⟨o', E2, Y2, B2, by simpa using r, by simp at hl ⊢; omega, h1, h2, by simpa using h3, fun _ _ hZ => by simpa using h4 _ _ hZ⟩

omit ex in
theorem wraps (A : Ctx) : (∀ f ∈ A, f.2 = 1) → ∀ {Z Z'}, Rl none Z Z' → Rl none Z (plug A Z') := by
  induction A with
  | nil => exact fun _ _ _ h => h
  | cons f A ih =>
    intro h Z Z' e
    obtain ⟨a, b⟩ := f
    obtain rfl : b = 1 := h (a, b) (by simp)
    exact ih (fun g hg => h g (by simp [hg])) (.lift a e)

theorem sim {w v w'} (h : Step (RoadFootReachOne.Fr m) w v) (e : Rl none w w') :
    ∃ v', TransGen (Step (Bd m)) w' v' ∧ Rl none v v' := by
  cases h with
  | top =>
    obtain ⟨o, C', S', r, _, c, eS⟩ := leaf ex (C := []) e
    exact ⟨_, TransGen.trans_right r (.single (rem' ex C' S' 0)), plug_CR c eS⟩
  | zero P j B S k =>
    obtain ⟨o, C', S', r, _, c, eS⟩ := leaf ex e
    obtain ⟨v, r', e'⟩ := zeros ex c k rfl eS
    exact ⟨v, TransGen.trans_right r r', e'⟩
  | go A B S i k h =>
    obtain ⟨o, C', S', r, hi, c, eS⟩ := leaf ex e
    obtain rfl : i = 0 := by omega
    obtain ⟨o', E, Y, B', r', hl, hE, c', hb, ht⟩ := shift ex c (D := []) (E := []) rfl h.1 (.nil eS.toNone) (by simp) eS
      (fun _ _ hZ => add (Nat.zero_le _) eS hZ)
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at r' hl hb ht
    obtain ⟨A', B2, e2, hB⟩ := ex 1 (E ++ B')
    obtain ⟨A2, rfl, rfl⟩ : ∃ A2, A' = E ++ A2 ∧ B' = A2 ++ B2 := by
      rcases List.append_eq_append_iff.1 e2 with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
      · exact ⟨a, h1, h2⟩
      · cases a with
        | nil => exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
        | cons f a =>
          exfalso
          have h3 := hB.2.2 f _ h2 (hE f (by rw [h1]; simp)).ge
          have h4 := h.2
          rw [show 0 + 1 = 1 from rfl, ← h3, ← hl, h1] at h4
          have := Nat.cast_le.1 h4
          simp at this
    have hA2 : ∀ f ∈ A2, f.2 = 1 := fun f hf =>
      le_antisymm (c'.kd f (by simp [hf])) (hB.1 f (by simp [hf]))
    have key : ∀ k, Rb o' (plug A (it S 0 A k)) (plug E (it Y 0 (E ++ A2) k)) := fun k => by
      induction k with
      | zero => exact hb
      | succ k ih => rw [it, it, plug_app]; exact (ht _ _ (wraps A2 hA2 ih.toNone)).toRb
    have st : TransGen (Step (Bd m)) (plug (E ++ (A2 ++ B2)) (pt Y 1 nil)) (plug (E ++ A2 ++ B2) (it Y 0 (E ++ A2) k)) := by
      rw [e2]; exact TransGen.single (.go (E ++ A2) B2 Y 0 k hB)
    refine ⟨_, TransGen.trans_right (r.trans r') st, ?_⟩
    rw [← e2, plug_app, plug_app]
    exact plug_CR c' (key k)
end sim

/-- **Lifting never lowers the rank**, for kinds 0 and 1 and every bound. The smaller side may use any rule within the bound. -/
theorem lift_rank {m : ℕ → ℕ∞} {Ok : ℕ → Ctx → Ctx → Prop} (hO : ∀ i A B, Ok i A B → RoadFootReachOne.Fr m i A B) {w w'}
    (h' : Acc (Dn (Bd m)) w') (e : Rl none w w') : ∃ h : Acc (Dn Ok) w, h.rank ≤ h'.rank := by
  induction o : h'.rank using WellFoundedLT.induction generalizing w w' with
  | _ o ih =>
    subst o
    have st : ∀ v, Dn Ok v w → ∃ h : Acc (Dn Ok) v, h.rank < h'.rank := fun v s => by
      have s' : Step (RoadFootReachOne.Fr m) w v := by
        cases s with
        | top => exact .top _
        | zero => exact .zero ..
        | go A B S i k h => exact .go _ _ _ _ _ (hO _ _ _ h)
      obtain ⟨v', t, e'⟩ := sim (RoadFootReachCount.ex_bd m) s' e
      obtain ⟨a, l⟩ := rank_trans h' t
      obtain ⟨b, l'⟩ := ih _ l a e' rfl
      exact ⟨b, l'.trans_lt l⟩
    refine ⟨⟨_, fun v s => (st v s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (st v s).2
/-- **Less reach, no greater rank, for jumps at most 2 and all bounds.** -/
theorem less_reach2 {m m' : ℕ → ℕ∞} (h : ∀ i, m i ≤ m' i) {w} (hw : RoadFootReachCount.Kd 1 w) (a : Acc (Dn (Bd m')) w) :
    ∃ b : Acc (Dn (Bd m)) w, b.rank ≤ a.rank :=
  lift_rank (fun i _ _ b => ⟨b.1, b.2.1.trans (h i)⟩) a (.refl w hw)
end LogicUnity.CrossRepo.RoadFootReachTwo
