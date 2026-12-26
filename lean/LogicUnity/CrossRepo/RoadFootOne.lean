import LogicUnity.CrossRepo.RoadFootWords

/-!
# A kind with bound 1 below an unlimited kind is swallowed: the smallest case

Kinds 0, 1, 2. A last leaf of kind 1 passes over one point, a last leaf of kind 2 over at least two, or without a bound. Theorem
`swallow`: the word 0 4 has the same rank as 0 3 without any bound, so the same as if the leaves of kind 1 stopped at the parent.

`swallow_word` is the same for plain words, with the definitions of `RoadFootWords`.

*The code* `c` into forests with kinds 0 and 1, both without a bound. A point of kind 2 becomes a point of kind 1 whose contents begin
with `1(1)`. In the contents `X` of a point of kind 1 a child of kind 1 or 2 is coded **together with all that stands before it in `X`**,
closed off: `1(0(V))`, `V` the code of `X` up to this child, read as contents of the ground. This is right since a leaf in this child
gets no farther than to `X`. A leaf of kind 1 directly in `X` does get out, and `1(0(V))` can be made a leaf.
-/

namespace LogicUnity.CrossRepo.RoadFootOne
open Relation RoadFootReachMono RoadFootReachMono.F
open RoadFootReachCount (ex_bd cong wrapAll)
open RoadFootTwoEnough (some_leaf le_of_lt)
def pi : F := pt nil 1 (pt nil 1 nil)
/-- `c (some b)`: contents of the ground or of a point of kind 2, put behind `b`; `c none`: contents of a point of kind 1. -/
def c : Option F → F → F
  | some b, nil => b
  | none, nil => nil
  | o, pt S 0 X => pt (c o S) 0 (c (some nil) X)
  | some b, pt S 1 X => pt (c (some b) S) 1 (c none X)
  | some b, pt S (_ + 2) X => pt (c (some b) S) 1 (c (some pi) X)
  | none, pt S 1 X => pt (c none S) 1 (pt nil 0 (pt (c (some nil) S) 1 (c none X)))
  | none, pt S (_ + 2) X => pt (c none S) 1 (pt nil 0 (pt (c (some nil) S) 1 (c (some pi) X)))
def md : ℕ → Option F | 0 => some nil | 1 => none | _ + 2 => some pi
def fr : Option F → F → ℕ → Ctx
  | o, S, 0 => [(c o S, 0)]
  | some b, S, _ + 1 => [(c (some b) S, 1)]
  | none, S, _ + 1 => [(c (some nil) S, 1), (nil, 0), (c none S, 1)]
theorem c_pt (o S j X) : c o (pt S j X) = plug (fr o S j) (c (md j) X) := by
  match j with
  | 0 => cases o <;> rfl
  | 1 => cases o <;> rfl
  | j + 2 => cases o <;> rfl
def mo : Ctx → Option F | [] => some nil | (_, j) :: _ => md j
def cx : Ctx → Ctx | [] => [] | (P, j) :: C => fr (mo C) P j ++ cx C
theorem c_plug (C X) : c (some nil) (plug C X) = plug (cx C) (c (mo C) X) := by
  induction C generalizing X with
  | nil => rfl
  | cons f C ih => obtain ⟨P, j⟩ := f; rw [plug, ih, cx, plug_app, c_pt]; rfl

theorem congN (D : Ctx) : ∀ {Y Y'}, Emb none Y Y' → Emb none (plug D Y) (plug D Y') := by
  induction D with
  | nil => exact fun h => h
  | cons f D ih => exact fun h => ih (.pt (.refl _) le_rfl (.of _ h))
theorem rl (X) : Emb none X X := .refl X
/-- Behind `nil` is less than behind `b`. -/
theorem base (b X) : Emb none (c (some nil) X) (c (some b) X) := by
  induction X with
  | nil => exact .bot b
  | pt S j X ih _ =>
    match j with
    | 0 => exact .pt ih le_rfl (.of _ (rl _))
    | 1 => exact .pt ih le_rfl (.of _ (rl _))
    | j + 2 => exact .pt ih le_rfl (.of _ (rl _))

section red
local notation "T" => Step (Max Set.univ)
local notation:50 a " ⟶* " b => ReflTransGen (Step (Max Set.univ)) a b
theorem dup1 (P k C X) : plug ((P, k) :: C) (pt X 0 nil) ⟶* plug C (pt (pt P k X) 0 nil) :=
  ((ReflTransGen.single (.zero P k C X 1)).trans (era' _ _ _ _)).trans (low _ _ (Nat.zero_le _))
theorem through (A : Ctx) : ∀ C X, plug (A ++ C) (pt X 0 nil) ⟶* plug C (pt (plug A X) 0 nil) := by
  induction A with
  | nil => exact fun _ _ => .refl
  | cons f A ih => exact fun C X => (dup1 f.1 f.2 (A ++ C) X).trans (ih C _)
/-- `n` points of kind 1 with the contents `0(B)`. -/
def cop (B : F) : ℕ → F | 0 => nil | n + 1 => pt (cop B n) 1 (pt nil 0 B)
theorem cop_rep (B n) : rep nil 1 (pt nil 0 B) n = cop B (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep, ih]; rfl
theorem many (C B n) : plug ((nil, 0) :: (nil, 1) :: C) (pt B 0 nil) ⟶* plug C (pt (cop B n) 0 nil) := by
  refine (dup1 nil 0 ((nil, 1) :: C) B).trans ((ReflTransGen.single (.zero nil 1 C (pt nil 0 B) n)).trans ?_)
  rw [cop_rep]; exact (era' _ _ _ _).trans (low _ _ (Nat.zero_le _))
end red

/-- All points of the lowest row have kind at least 1. -/
def Hi : F → Prop | nil => True | pt S k _ => 1 ≤ k ∧ Hi S
def len : F → ℕ | nil => 0 | pt S _ _ => len S + 1
theorem fst0 {S k X B} (h : Emb none (pt S k X) B) : Emb none S B := by
  generalize e : pt S k X = W at h
  generalize ho : (none : Option ℕ) = o at h
  induction h with
  | nil => cases e
  | pt h1 _ _ => cases e; exact .ins _ _ h1
  | ins l V _ ih => exact .ins l V (ih e ho)
  | of => cases ho
  | wrap => cases ho
theorem fst {S k X B} (h : Emb (some 0) (pt S k X) B) : Emb (some 0) S B := by
  generalize e : pt S k X = W at h
  generalize ho : (some 0 : Option ℕ) = o at h
  induction h with
  | nil => cases ho
  | pt => cases ho
  | ins => cases ho
  | of q h => cases ho; cases e; exact .of _ (fst0 h)
  | wrap U hq _ ih => exact .wrap U hq (ih e ho)
/-- Contents of a point of kind 1 are bounded by many copies of `1(0(B))`, if `B` bounds them as contents of the ground. -/
theorem inn {B} (Y) (hY : Hi Y) (h : Emb (some 0) (c (some nil) Y) B) : Emb none (c none Y) (cop B (len Y)) := by
  induction Y with
  | nil => exact .nil
  | pt S k X ih _ =>
    have h' := h
    match k, hY with
    | 1, hY => exact .pt (ih hY.2 (fst h')) le_rfl (.of _ (.pt .nil le_rfl h))
    | k + 2, hY => exact .pt (ih hY.2 (fst h')) le_rfl (.of _ (.pt .nil le_rfl h))

section sim
local notation "T" => Step (Max Set.univ)
local notation:50 a " ⟶* " b => ReflTransGen (Step (Max Set.univ)) a b
def Wall (B : Ctx) : Prop := ∀ f B', B = f :: B' → f.2 = 0
theorem wall_max {A B} (hA : ∀ f ∈ A, 1 ≤ f.2) (hB : Wall B) : Max Set.univ (0 + 1) A B :=
  ⟨fun h => absurd trivial h, fun _ => ⟨hA, fun f B' e => by rw [hB f B' e]; exact Nat.one_pos⟩⟩
theorem md_pos (j) : md (j + 1) = none ∨ md (j + 1) = some pi := by cases j <;> simp [md]
/-- The frames from a point of kind at least 1 down to the next wall. -/
theorem frames (P j B) : ∃ ρ A B1, fr (mo B) P (j + 1) ++ cx B = (ρ, 1) :: A ++ B1 ∧ (∀ f ∈ A, 1 ≤ f.2) ∧ Wall B1 ∧
    Emb none (c (some nil) P) ρ := by
  induction B generalizing P j with
  | nil => exact ⟨c (some nil) P, [], [], rfl, by simp, (by intro _ _ h; cases h), rl _⟩
  | cons f B ih =>
    obtain ⟨Q, l⟩ := f
    match l with
    | 0 => exact ⟨c (some nil) P, [], _, rfl, by simp, (by intro _ _ h; cases h; rfl), rl _⟩
    | 1 => exact ⟨c (some nil) P, [], _, rfl, by simp, (by intro _ _ h; cases h; rfl), rl _⟩
    | l + 2 =>
      obtain ⟨ρ, A, B1, e, hA, hB, _⟩ := ih Q (l + 1)
      refine ⟨c (some pi) P, (ρ, 1) :: A, B1, ?_, ?_, hB, base _ _⟩
      · change (c (some pi) P, 1) :: (fr (mo B) Q (l + 1 + 1) ++ cx B) = _
        rw [e]; rfl
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact le_rfl
        · exact hA g hg
/-- For the frames of kind 2 above a wall: the contents of the ground are bounded by what the frames hold. -/
theorem frames2 (S i) (A B : Ctx) (hA : ∀ f ∈ A, 2 ≤ f.2) :
    ∃ σ A1 B1, fr (mo (A ++ B)) S (i + 1) ++ cx (A ++ B) = (σ, 1) :: A1 ++ B1 ∧ (∀ f ∈ A1, 1 ≤ f.2) ∧ Wall B1 ∧
      (∀ X', Emb (some 0) (c (some nil) (plug A S)) (plug A1 (pt σ 1 X'))) ∧
      ∀ j X X', Emb (some 1) (c (md (j + 1)) X) X' →
        Emb (some 0) (c (some nil) (plug A (pt S (j + 1) X))) (plug A1 (pt σ 1 X')) := by
  induction A generalizing S i with
  | nil =>
    have key : ∀ b j X X', Emb (some 1) (c (md (j + 1)) X) X' →
        Emb none (c (some nil) (pt S (j + 1) X)) (pt (c (some b) S) 1 X') := by
      intro b j X X' h
      rw [c_pt]; exact .pt (base _ _) le_rfl h
    have low1 : ∀ b X', Emb none (c (some nil) S) (pt (c (some b) S) 1 X') := fun b X' => .ins _ _ (base _ _)
    cases B with
    | nil => exact ⟨c (some nil) S, [], [], rfl, by simp, (by intro _ _ h; cases h), fun _ => .of _ (low1 _ _),
        fun j X X' h => .of _ (key _ j X X' h)⟩
    | cons f B =>
      obtain ⟨Q, l⟩ := f
      match l with
      | 0 => exact ⟨c (some nil) S, [], _, rfl, by simp, (by intro _ _ h; cases h; rfl), fun _ => .of _ (low1 _ _),
          fun j X X' h => .of _ (key _ j X X' h)⟩
      | 1 => exact ⟨c (some nil) S, [], _, rfl, by simp, (by intro _ _ h; cases h; rfl), fun _ => .of _ (low1 _ _),
          fun j X X' h => .of _ (key _ j X X' h)⟩
      | l + 2 =>
        obtain ⟨ρ, A1, B1, e, hA1, hB1, _⟩ := frames Q (l + 1) B
        have h1 : ∀ f ∈ (ρ, 1) :: A1, 1 ≤ f.2 := by
          intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact le_rfl
          · exact hA1 g hg
        refine ⟨c (some pi) S, (ρ, 1) :: A1, B1, ?_, h1, hB1, fun X' => ?_, fun j X X' h => ?_⟩
        · change (c (some pi) S, 1) :: (fr (mo B) Q (l + 1 + 1) ++ cx B) = _
          rw [e]; rfl
        · exact wrapAll _ (fun _ _ => Nat.zero_le _) (.of _ (low1 _ _))
        · exact wrapAll _ (fun _ _ => Nat.zero_le _) (.of _ (key _ j X X' h))
  | cons f A ih =>
    obtain ⟨Q, l⟩ := f
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by have := hA (Q, l) (by simp); simp only at this; omega⟩
    obtain ⟨σ, A1, B1, e, h1, h2, _, h3⟩ := ih Q (l + 1) fun f hf => hA f (by simp [hf])
    refine ⟨c (some pi) S, (σ, 1) :: A1, B1, ?_, ?_, h2, fun X' => h3 (l + 1) S _ (.of _ (.ins _ _ (rl _))), ?_⟩
    · change (c (some pi) S, 1) :: (fr (mo (A ++ B)) Q (l + 1 + 1) ++ cx (A ++ B)) = _
      rw [e]; rfl
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact le_rfl
      · exact h1 g hg
    · intro j X X' h
      refine h3 (l + 1) (pt S (j + 1) X) _ (.of _ ?_)
      change Emb none (c (some pi) (pt S (j + 1) X)) _
      rw [c_pt]; exact .pt (rl _) le_rfl h
/-- The leaf of kind 2. -/
theorem climb2 {σ A1 S A} (Y : ℕ → F) (hY : ∀ k, Y (k + 1) = plug A (pt S 1 (Y k))) (hH : ∀ k, Hi (Y k))
    (h0 : ∀ X, Emb (some 0) (c (some nil) (Y 0)) (plug A1 (pt σ 1 X)))
    (h : ∀ X X', Emb (some 1) (c none X) X' → Emb (some 0) (c (some nil) (plug A (pt S 1 X))) (plug A1 (pt σ 1 X'))) :
    ∀ k D, ∃ B, (plug ((nil, 1) :: (σ, 1) :: A1 ++ D) (it nil 0 ((nil, 1) :: (σ, 1) :: A1) (k + 1)) ⟶* plug D (pt B 0 nil)) ∧
      Emb (some 0) (c (some nil) (Y k)) B := by
  intro k
  induction k with
  | zero =>
    intro D
    refine ⟨plug A1 (pt σ 1 (pt nil 1 nil)), ?_, h0 _⟩
    refine (era' ((nil, 1) :: (σ, 1) :: A1 ++ D) nil 0 _).trans ((dup1 nil 1 ((σ, 1) :: A1 ++ D) nil).trans ?_)
    exact (dup1 σ 1 (A1 ++ D) _).trans (through A1 D _)
  | succ k ih =>
    intro D
    obtain ⟨B, r, e⟩ := ih ((nil, 0) :: ((nil, 1) :: (σ, 1) :: A1 ++ D))
    refine ⟨plug A1 (pt σ 1 (cop B (len (Y k)))), ?_, by rw [hY]; exact h _ _ (.of _ (inn _ (hH k) e))⟩
    rw [plug_app] at r
    refine ReflTransGen.trans r ((many ((σ, 1) :: A1 ++ D) B (len (Y k))).trans ?_)
    exact (dup1 σ 1 (A1 ++ D) _).trans (through A1 D _)
theorem plug_hi {A X} (hA : ∀ f ∈ A, 1 ≤ f.2 ∧ Hi f.1) (h : Hi X) : Hi (plug A X) := by
  induction A generalizing X with
  | nil => exact h
  | cons f A ih => exact ih (fun g hg => hA g (by simp [hg])) (hA f (by simp))

/-- Kinds at most 2; before a point of kind at least 1 only such points stand in its row. -/
def Ok : F → Prop | nil => True | pt S k X => Ok S ∧ k ≤ 2 ∧ (1 ≤ k → Hi S) ∧ Ok X
def Oc (C : Ctx) : Prop := ∀ f ∈ C, Ok f.1 ∧ f.2 ≤ 2 ∧ (1 ≤ f.2 → Hi f.1)
theorem ok_plug {C X} : Ok (plug C X) ↔ Oc C ∧ Ok X := by
  induction C generalizing X with
  | nil => simp [Oc, plug]
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    simp only [plug, ih, Ok, Oc, List.mem_cons, forall_eq_or_imp]
    tauto
theorem ok_step {m w v} (hs : Ok w) (h : Step (Bd m) w v) : Ok v := by
  cases h with
  | top => exact hs.1
  | zero P j B S k =>
    obtain ⟨c, h⟩ := ok_plug.1 hs
    refine ok_plug.2 ⟨fun f hf => c f (by simp [hf]), ?_⟩
    have cP := c (P, j) (by simp)
    have o : ∀ k, 1 ≤ j → Hi (rep P j S k) := fun k hj => by
      induction k with
      | zero => exact ⟨hj, cP.2.2 hj⟩
      | succ k ih => exact ⟨hj, ih⟩
    induction k with
    | zero => exact ⟨cP.1, cP.2.1, cP.2.2, h.1⟩
    | succ k ih => exact ⟨ih, cP.2.1, o k, h.1⟩
  | go A B S i k _ =>
    obtain ⟨c, h⟩ := ok_plug.1 hs
    refine ok_plug.2 ⟨c, ?_⟩
    have := h.2.1
    induction k with
    | zero => exact h.1
    | succ k ih => exact ⟨h.1, by omega, fun _ => h.2.2.1 (by omega), ok_plug.2 ⟨fun f hf => c f (by simp [hf]), ih⟩⟩

/-- **The code answers each call.** -/
theorem code_sim {m : ℕ → ℕ∞} (h1 : m 1 = 1) {w v} (hw : Ok w) (h : Step (Bd m) w v) :
    ∃ u, TransGen T (c (some nil) w) u ∧ Emb (some 0) (c (some nil) v) u := by
  cases h with
  | top => exact ⟨_, .single (.top _), .of _ (rl _)⟩
  | zero P j B S k =>
    have e0 : c (mo ((P, j) :: B)) (pt S 0 nil) = pt (c (mo ((P, j) :: B)) S) 0 nil := by rw [c_pt]; rfl
    rw [c_plug, c_plug, e0, cx]
    match j with
    | 0 =>
      have : c (mo B) (rep P 0 S k) = rep (c (mo B) P) 0 (c (some nil) S) k := by
        induction k with
        | zero => rw [rep, c_pt]; rfl
        | succ k ih => rw [rep, c_pt, rep, ← ih]; rfl
      rw [this]; exact ⟨_, .single (.zero _ _ _ _ k), .of _ (rl _)⟩
    | j + 1 =>
      cases hB : mo B with
      | some b =>
        have : c (some b) (rep P (j + 1) S k) = rep (c (some b) P) 1 (c (md (j + 1)) S) k := by
          induction k with
          | zero => rw [rep, c_pt]; rfl
          | succ k ih => rw [rep, c_pt, rep, ← ih]; rfl
        rw [this]; exact ⟨_, .single (.zero _ _ _ _ k), .of _ (rl _)⟩
      | none =>
        have hr : ∀ k, c (some nil) (rep P (j + 1) S k) = rep (c (some nil) P) 1 (c (md (j + 1)) S) k := fun k => by
          induction k with
          | zero => rw [rep, c_pt]; rfl
          | succ k ih => rw [rep, c_pt, rep, ← ih]; rfl
        let V := rep (c (some nil) P) 1 (c (md (j + 1)) S) k
        have grow : ∀ q ≤ k, Emb none (rep (c (some nil) P) 1 (c (md (j + 1)) S) q) V := by
          intro q hq
          change Emb none _ (rep (c (some nil) P) 1 (c (md (j + 1)) S) k)
          induction k with
          | zero => rw [Nat.le_zero.1 hq]; exact rl _
          | succ k ih =>
            rcases Nat.lt_or_ge k q with h | h
            · rw [show q = k + 1 by omega]; exact rl _
            · exact .ins _ _ (ih h)
        have item : ∀ q, c none (pt (rep P (j + 1) S q) (j + 1) S) =
            pt (c none (rep P (j + 1) S q)) 1 (pt nil 0 (rep (c (some nil) P) 1 (c (md (j + 1)) S) (q + 1))) := fun q => by
          rw [c_pt, rep, ← hr q]; rfl
        have all : ∀ q ≤ k, Emb none (c none (rep P (j + 1) S q)) (rep (c none P) 1 (pt nil 0 V) q) := by
          intro q
          induction q with
          | zero =>
            intro h
            have : c none (rep P (j + 1) S 0) = pt (c none P) 1 (pt nil 0 (rep (c (some nil) P) 1 (c (md (j + 1)) S) 0)) := by
              rw [rep, c_pt]; rfl
            rw [this]; exact .pt (rl _) le_rfl (.of _ (.pt .nil le_rfl (.of _ (grow 0 h))))
          | succ q ih =>
            intro h
            rw [rep, item]
            exact .pt (ih (by omega)) le_rfl (.of _ (.pt .nil le_rfl (.of _ (grow _ h))))
        refine ⟨plug (cx B) (rep (c none P) 1 (pt nil 0 V) k), ?_, cong _ 0 (all k le_rfl)⟩
        refine TransGen.head' (.zero (c (some nil) P) 1 ((nil, 0) :: (c none P, 1) :: cx B) (c (md (j + 1)) S) (k + 1)) ?_
        refine (era' ((nil, 0) :: (c none P, 1) :: cx B) V 1 _).trans ((low _ _ (Nat.zero_le _)).trans ?_)
        exact (dup1 nil 0 ((c none P, 1) :: cx B) V).tail (.zero _ _ _ _ k)
  | go A B S i k h =>
    obtain ⟨hc, hS⟩ := ok_plug.1 hw
    rw [c_plug, c_plug, c_pt]
    have hi2 := hS.2.1
    match i, hi2 with
    | 0, _ =>
      rcases h1' : A with _ | ⟨⟨P, e⟩, A⟩
      · -- on a wall
        subst h1'
        have hB : ∃ b, mo B = some b ∧ Wall (cx B) := by
          cases B with
          | nil => exact ⟨nil, rfl, by intro _ _ h; cases h⟩
          | cons f B =>
            obtain ⟨Q, l⟩ := f
            have : l = 0 := by
              by_contra q
              have := h.2.2 _ _ rfl (Nat.one_le_iff_ne_zero.2 q)
              rw [show (0 : ℕ) + 1 = 1 from rfl, h1] at this; simp at this
            subst this
            exact ⟨nil, rfl, by intro _ _ h; cases h; rfl⟩
        obtain ⟨b, hb, hw⟩ := hB
        rw [List.nil_append, hb]
        refine ⟨_, .single (.go [] (cx B) (c (some b) S) 0 k (wall_max (by simp) hw)), cong _ 0 ?_⟩
        have E0 : ∀ k, Emb none (c (some nil) (it S 0 [] k)) (it (c (some b) S) 0 [] k) := fun k => by
          induction k with
          | zero => exact base _ _
          | succ k ih => exact .pt (base _ _) le_rfl (.of _ ih)
        cases k with
        | zero => exact rl _
        | succ k => rw [it, c_pt]; exact .pt (rl _) le_rfl (.of _ (E0 k))
      · -- over one point
        subst h1'
        obtain rfl : A = [] := by
          have := h.2.1
          rw [show (0 : ℕ) + 1 = 1 from rfl, h1] at this
          have : (A.length + 1 : ℕ) ≤ 1 := by exact_mod_cast this
          exact List.eq_nil_of_length_eq_zero (by omega)
        obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by have := h.1 (P, e) (by simp); simp only at this; omega⟩
        obtain ⟨ρ, A1, B1, hf, hA, hB, hP⟩ := frames P e B
        change ∃ u, TransGen T (plug (cx ((P, e + 1) :: B)) (plug (fr (md (e + 1)) S 1) nil)) u ∧
          Emb (some 0) (plug (cx ((P, e + 1) :: B)) (c (md (e + 1)) (it S 0 [(P, e + 1)] k))) u
        rw [cx, hf]
        have r : ReflTransGen T (plug ((ρ, 1) :: A1 ++ B1) (plug (fr (md (e + 1)) S 1) nil))
            (plug ((ρ, 1) :: A1 ++ B1) (pt (c (md (e + 1)) S) 1 nil)) := by
          rcases md_pos e with h | h <;> rw [h]
          · exact era' _ _ _ _
          · exact .refl
        refine ⟨_, TransGen.trans_right r (.single (.go ((ρ, 1) :: A1) B1 (c (md (e + 1)) S) 0 k (wall_max (by
          intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact le_rfl
          · exact hA g hg) hB))), cong _ 0 ?_⟩
        induction k with
        | zero => exact rl _
        | succ k ih =>
          rw [it, c_pt, it]
          have : fr (md (e + 1)) S 0 = [(c (md (e + 1)) S, 0)] := by rcases md_pos e with h | h <;> rw [h] <;> rfl
          rw [this]
          refine .pt (rl _) le_rfl ?_
          change Emb (some 0) (c (some nil) (pt P (e + 1) (it S 0 [(P, e + 1)] k))) (plug A1 (pt ρ 1 _))
          rw [c_pt]
          exact wrapAll A1 (fun f hf => (Nat.zero_le _)) (.of _ (.pt hP le_rfl (.of _ ih)))
    | 1, _ =>
      have hA2 : ∀ f ∈ A, 2 ≤ f.2 := h.1
      obtain ⟨σ, A1, B1, hf, hA, hB, low0, hE⟩ := frames2 S 1 A B hA2
      have hf1 : fr (mo (A ++ B)) S 1 ++ cx (A ++ B) = (σ, 1) :: A1 ++ B1 := by
        rw [← hf]; cases mo (A ++ B) <;> rfl
      rw [← plug_app, hf]
      cases k with
      | zero =>
        refine ⟨plug (cx (A ++ B)) (c (mo (A ++ B)) S), ?_, .of _ (rl _)⟩
        rw [← hf, plug_app]
        cases mo (A ++ B) with
        | none => exact TransGen.trans_right (era' _ _ _ _) (.single (rem _ _ _))
        | some b => exact TransGen.trans_right (era' _ _ _ _) (.single (rem _ _ _))
      | succ k =>
        rw [it, c_pt, ← plug_app, hf1]
        change ∃ u, TransGen T (plug ((nil, 1) :: ((σ, 1) :: A1) ++ B1) (pt nil 1 nil)) u ∧
          Emb (some 0) (plug ((σ, 1) :: A1 ++ B1) (c none (plug A (it S 1 A k)))) u
        have hHA : ∀ f ∈ A, 1 ≤ f.2 ∧ Hi f.1 := fun f hf =>
          ⟨(Nat.le_succ 1).trans (hA2 f hf), (hc f (by simp [hf])).2.2 ((Nat.le_succ 1).trans (hA2 f hf))⟩
        have hHS : Hi S := hS.2.2.1 (by omega)
        have hit : ∀ k, Hi (it S 1 A k) := fun k => by
          cases k with
          | zero => exact hHS
          | succ k => exact ⟨le_rfl, hHS⟩
        obtain ⟨Bk, r, e⟩ := climb2 (σ := σ) (A1 := A1) (S := S) (A := A) (fun k => plug A (it S 1 A k)) (fun k => rfl)
          (fun k => plug_hi hHA (hit k)) low0 (fun X X' h => hE 0 X X' h) k ((nil, 0) :: (nil, 1) :: (σ, 1) :: A1 ++ B1)
        have g : Max Set.univ (0 + 1) ((nil, 1) :: (σ, 1) :: A1) B1 := wall_max (by
          intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact le_rfl
          rcases List.mem_cons.1 hg with rfl | hg
          · exact le_rfl
          · exact hA g hg) hB
        refine ⟨plug ((σ, 1) :: A1 ++ B1) (cop Bk (len (plug A (it S 1 A k)))), ?_, cong _ 0 (inn _ (plug_hi hHA (hit k)) e)⟩
        refine TransGen.head' (.go ((nil, 1) :: (σ, 1) :: A1) B1 nil 0 (k + 2) g) ?_
        rw [plug_app] at r
        exact (ReflTransGen.trans r (many ((σ, 1) :: A1 ++ B1) Bk _)).tail (rem _ _ _)
end sim

section rank
variable {m : ℕ → ℕ∞}
/-- The rank of a word is at most that of its code. -/
theorem code_rank (h1 : m 1 = 1) {w} (hw : Ok w) (h' : Acc (Dn (Max Set.univ)) (c (some nil) w)) :
    ∃ h : Acc (Dn (Bd m)) w, h.rank ≤ h'.rank := by
  induction o : h'.rank using WellFoundedLT.induction generalizing w with
  | _ o ih =>
    subst o
    have st : ∀ v, Dn (Bd m) v w → ∃ h : Acc (Dn (Bd m)) v, h.rank < h'.rank := fun v s => by
      obtain ⟨u, t, e⟩ := code_sim h1 hw s
      obtain ⟨a, l⟩ := rank_trans h' t
      obtain ⟨b, l'⟩ := rank_mono (I := Set.univ) (fun _ _ _ => max_free) a e
      obtain ⟨c, l''⟩ := ih _ (l'.trans_lt l) (ok_step hw s) b rfl
      exact ⟨c, l''.trans_lt (l'.trans_lt l)⟩
    refine ⟨⟨_, fun v s => (st v s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (st v s).2

/-- From 0 3, without any bound, one gets to a word above the code of 0(2(2(…))). -/
theorem tower (k) : ∀ C, ∃ B, ReflTransGen (Step (Max Set.univ)) (plug C (it nil 1 [] (k + 3))) (plug C (pt B 0 nil)) ∧
    Emb none (pt nil 1 nil) B ∧ Emb none (c (some pi) (it nil 2 [] k)) B ∧ Emb none (c (some nil) (it nil 2 [] k)) B := by
  induction k with
  | zero =>
    intro C
    refine ⟨pi, ?_, .pt .nil le_rfl (.of _ (.bot _)), rl _, .bot _⟩
    have a1 := low (I := Set.univ) ((nil, 1) :: (nil, 1) :: C) nil (Nat.zero_le 1)
    have a2 := dup1 nil 1 ((nil, 1) :: C) nil
    have a3 := dup1 nil 1 C (pt nil 1 nil)
    exact (a1.trans a2).trans a3
  | succ k ih =>
    intro C
    obtain ⟨X, r, e1, e2, e3⟩ := ih ((nil, 1) :: C)
    refine ⟨pt (pt nil 1 X) 1 X, ?_, .pt (.bot _) le_rfl (.of _ (.bot _)), ?_, ?_⟩
    · have b1 : Step (Max Set.univ) (plug ((nil, 1) :: C) (pt X 0 nil)) (plug C (rep nil 1 X 2)) := .zero nil 1 C X 2
      have b2 := era' (I := Set.univ) C (pt (pt nil 1 X) 1 X) 1 X
      have b3 := low (I := Set.univ) C (pt (pt nil 1 X) 1 X) (Nat.zero_le 1)
      exact ((r.tail b1).trans b2).trans b3
    · exact .pt (.pt .nil le_rfl (.of _ e1)) le_rfl (.of _ e2)
    · exact .pt (.bot _) le_rfl (.of _ e2)
theorem ok_it (k) : Ok (it nil 2 [] k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨trivial, le_rfl, fun _ => trivial, ih⟩
open RoadFootTwoAll RoadFootReachEnds RoadFootReachCount
theorem rank_up {r : F → F → Prop} {x : F} {o : Ordinal} (h : Acc r x) (H : ∀ v (q : r v x), (h.inv q).rank < o) : h.rank ≤ o := by
  rw [Acc.rank_eq]; exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (H v s)
/-- The first call of a word 0 N, for arbitrary bounds. -/
theorem first {R n w v} (h : Step (Bd R) w v) (e : w = start n) : ∃ k, v = pt nil 0 (it nil n [] k) := by
  cases h with
  | top => cases e
  | zero P j B S k => exact start_step (I := Set.univ) (.zero P j B S k) e
  | go A B S i k h =>
    have h2 := congrArg RoadFootTwoEnough.dl e
    rw [RoadFootTwoEnough.dl_plug] at h2
    have h3 : (A ++ B).length = 1 := by simpa [RoadFootTwoEnough.dl, start] using h2
    cases A with
    | nil => exact start_step (I := ∅) (.go [] B S i k ⟨fun _ => rfl, fun h => absurd h (Set.notMem_empty _)⟩) e
    | cons f A =>
      obtain rfl : B = [] := by simp at h3; exact h3.2
      exact start_step (I := Set.univ) (.go (f :: A) [] S i k ⟨fun h => absurd trivial h, fun _ => ⟨h.1, by simp⟩⟩) e
/-- From above; the bound for kind 2 is arbitrary. -/
theorem upper (h1 : m 1 = 1) : (ends_bd m (start 2)).rank ≤ (ends (start 1)).rank := by
  refine rank_up _ fun v s => ?_
  obtain ⟨k, rfl⟩ := first s rfl
  obtain ⟨B, r, _, _, e⟩ := tower k [(nil, 0)]
  have g : Max Set.univ (1 + 1) [] [(nil, 0)] :=
    ⟨fun h => absurd trivial h, fun _ => ⟨by simp, by intro f B' e; cases e; simp⟩⟩
  have t0 : Step (Max Set.univ) (start 1) (plug [(nil, 0)] (it nil 1 [] (k + 3))) := .go [] [(nil, 0)] nil 1 (k + 3) g
  have t1 := dup1 nil 0 [] B
  have t2 : Step (Max Set.univ) (pt (pt nil 0 B) 0 nil) (pt nil 0 B) := .top _
  obtain ⟨a, l⟩ := rank_trans (ends (start 1)) (TransGen.head' t0 ((r.trans t1).tail t2))
  have em : Emb (some 0) (c (some nil) (pt nil 0 (it nil 2 [] k))) (pt nil 0 B) := .of _ (.pt .nil le_rfl (.of _ e))
  obtain ⟨b, l'⟩ := rank_mono (I := Set.univ) (fun _ _ _ => max_free) a em
  have o : Ok (pt nil 0 (it nil 2 [] k)) := ⟨trivial, Nat.zero_le _, fun h => absurd h (by simp), ok_it k⟩
  obtain ⟨d, l''⟩ := code_rank h1 o b
  exact l''.trans_lt (l'.trans_lt l)
theorem lm_it (k) : lm {2} (it nil 2 [] k) = it nil 1 [] k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : lv {2} 2 = 1 := by simp [lv]
    rw [it, it, lm, plug, ih, this]; rfl
theorem lower (h2 : m 2 = ⊤) : (ends (start 1)).rank ≤ (ends_bd m (start 2)).rank := by
  refine rank_up _ fun v s => ?_
  obtain ⟨k, rfl⟩ := start_step s rfl
  have b0 : Bd m (2 + 1) [] [(nil, 0)] := ⟨by simp, by simp, fun f B' e k => by cases e; simp at k⟩
  have s0 : Step (Bd m) (start 2) (pt nil 0 (it nil 2 [] k)) := .go [] [(nil, 0)] nil 2 k b0
  obtain ⟨y, l⟩ := rank_trans (ends_bd m (start 2)) (.single s0)
  obtain ⟨x, l'⟩ := lm_rank (I := {2}) (ex_bd m) (fun i hi A B h => by
    obtain rfl : i = 2 := hi
    refine ⟨fun q => absurd (Set.mem_singleton _) q, fun _ => ⟨h.1, fun f B' e => ?_⟩⟩
    by_contra q
    have := h.2.2 f B' e (by omega)
    rw [h2] at this
    exact absurd this (ENat.coe_ne_top _)) y
  have e : lm {2} (pt nil 0 (it nil 2 [] k)) = pt nil 0 (it nil 1 [] k) := by rw [lm, lm_it]; rfl
  revert x
  rw [e]
  exact fun x l' => l'.trans_lt l
/-- **A bound 1 below a kind with a bound from 2 on is swallowed.** Kind 1 passes over one point, kind 2 over at least two or without
a bound: the word 0 4 has the rank of 0 3 without any bound. -/
theorem swallow (h1 : m 1 = 1) (h2 : 2 ≤ m 2) : (ends_bd m (start 2)).rank = (ends (start 1)).rank := by
  classical
  refine le_antisymm (upper h1) ?_
  let t : ℕ → ℕ∞ := fun i => if i ∈ ({2} : Set ℕ) then ⊤ else 0
  have e : Bd t = RoadFootReachMono.Max ({2} : Set ℕ) := by
    ext i A B
    exact bd_max (fun i q => if_neg q) (fun i q => if_pos q) i A B
  have H := start_ge (I := {2}) (m := m) (fun i hi => by obtain rfl : i = 2 := hi; exact h2) 2 (ends_bd m (start 2))
  rw [← e] at H
  obtain ⟨_, l⟩ := H
  exact (lower (m := t) (by simp [t])).trans l
/-- Without a bound on the kinds from 1 on; kind 0 plays no part in the rule. -/
theorem no_bound (h : ∀ i, m (i + 1) = ⊤) (w) : (ends_bd m w).rank = (ends w).rank := by
  have e : Dn (Bd m) = Dn (RoadFootReachMono.Max Set.univ) := by
    have q : ∀ i A B, Bd m (i + 1) A B ↔ RoadFootReachMono.Max Set.univ (i + 1) A B := fun i A B => by
      refine ⟨fun H => ⟨fun h => absurd trivial h, fun _ => ⟨H.1, fun f B' e => ?_⟩⟩, fun H => ⟨(H.2 trivial).1, by rw [h]; exact le_top,
        fun f B' e l => absurd ((H.2 trivial).2 f B' e) (by omega)⟩⟩
      by_contra c
      have := H.2.2 f B' e (by omega)
      rw [h] at this
      exact absurd this (ENat.coe_ne_top _)
    funext v w
    refine propext ⟨fun s => ?_, fun s => ?_⟩
    · cases s with
      | top => exact .top _
      | zero => exact .zero ..
      | go A B S i k h => exact .go _ _ _ _ _ ((q _ _ _).1 h)
    · cases s with
      | top => exact .top _
      | zero => exact .zero ..
      | go A B S i k h => exact .go _ _ _ _ _ ((q _ _ _).2 h)
  have : ∀ {R R' : F → F → Prop} (e : R = R') (a : Acc R w) (b : Acc R' w), a.rank = b.rank := by
    intro R R' e a b; subst e; rfl
  exact this e _ _
/-- **For words.** Limit 1 for jump 2 and at least 2, or none, for jump 3: the word 0 4 has the rank that 0 3 has without any limit.
The limits for greater jumps play no part. -/
theorem swallow_word {m : ℕ → Option ℕ} (h2 : m 2 = some 1) (h3 : ∀ b, m 3 = some b → 2 ≤ b) :
    (RoadFootWords.ends m (N := 4) (by omega)).rank = (RoadFootWords.ends (fun _ => none) (N := 3) (by omega)).rank := by
  rw [RoadFootWords.rank_start m 2, RoadFootWords.rank_start _ 1, no_bound (m := RoadFootWords.bound fun _ => none) (fun i => rfl)]
  refine swallow ?_ ?_
  · change (m 2).elim ⊤ _ = 1
    rw [h2]; rfl
  · change 2 ≤ (m 3).elim ⊤ _
    cases h : m 3 with
    | none => exact le_top
    | some b => exact (show ((2 : ℕ) : ℕ∞) ≤ (b : ℕ∞) from Nat.cast_le.2 (h3 b h))
end rank
end LogicUnity.CrossRepo.RoadFootOne

