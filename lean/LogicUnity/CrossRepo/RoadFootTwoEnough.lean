import LogicUnity.CrossRepo.RoadFootReachTwo

/-!
# For jumps at most 2, two points of reach are enough

Same general system as in `RoadFootReachMono`: one row of letters, changed at the end only. A last leaf of kind 1 (jump 2) passes over
at most `m 1` points. Here: for `2 ≤ m 1` the word 0 3 has the same rank as with no bound at all (`top_rank`).

* `q`: contents of points of kind 1 get one more leaf of kind 1 behind their last child of kind 1.
* `claim`: with two points of reach, a content far up can be given a part `Y` of the ground, although no leaf there reaches the
  ground: the spare leaves bring `Y` up, two points at a time. A rank is not lowered on the way; three comparisons are used: calls,
  `lift_rank` of `RoadFootReachTwo`, and `le_un` (contents of a point of kind 0 may stand above a new point of kind 0).
* `two_enough`: the rank of a word without a bound is at most the rank of its image under `q` with the bound 2.

Where a rank is said to exist on one side, it exists on the other: nothing about termination is assumed or proved.
-/

namespace LogicUnity.CrossRepo.RoadFootTwoEnough
open Relation RoadFootReachMono RoadFootReachMono.F RoadFootReachTwo
open RoadFootReachCount (Kd ex_bd)

/-! ## Comparison of ranks -/
/-- `y` has a rank only if `x` has one, not greater. -/
def Le (r : F → F → Prop) (x y : F) : Prop := ∀ h : Acc r y, ∃ h' : Acc r x, h'.rank ≤ h.rank
def Lt (r : F → F → Prop) (x y : F) : Prop := ∀ h : Acc r y, ∃ h' : Acc r x, h'.rank < h.rank
theorem Le.trans {r x y z} (a : Le r x y) (b : Le r y z) : Le r x z := fun h => by
  obtain ⟨h1, l1⟩ := b h
  obtain ⟨h2, l2⟩ := a h1
  exact ⟨h2, l2.trans l1⟩
theorem Le.lt {r x y z} (a : Le r x y) (b : Lt r y z) : Lt r x z := fun h => by
  obtain ⟨h1, l1⟩ := b h
  obtain ⟨h2, l2⟩ := a h1
  exact ⟨h2, l2.trans_lt l1⟩
theorem Lt.le {r x y z} (a : Lt r x y) (b : Le r y z) : Lt r x z := fun h => by
  obtain ⟨h1, l1⟩ := b h
  obtain ⟨h2, l2⟩ := a h1
  exact ⟨h2, l2.trans_le l1⟩
theorem lt_of {r : F → F → Prop} {x y} (t : TransGen (fun a b => r b a) y x) : Lt r x y := fun h => rank_trans h t
theorem le_of {r : F → F → Prop} {x y} (t : ReflTransGen (fun a b => r b a) y x) : Le r x y := fun h => by
  rcases reflTransGen_iff_eq_or_transGen.1 t with rfl | t
  · exact ⟨h, le_rfl⟩
  · obtain ⟨a, l⟩ := rank_trans h t; exact ⟨a, l.le⟩
theorem le_of_lt {r r' : F → F → Prop} {w w'} (H : ∀ v, r v w → ∀ h : Acc r' w', ∃ h' : Acc r v, h'.rank < h.rank) (h : Acc r' w') :
    ∃ h' : Acc r w, h'.rank ≤ h.rank := by
  refine ⟨⟨_, fun v s => (H v s h).1⟩, ?_⟩
  rw [Acc.rank_eq]
  exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (H v s h).2
theorem le_of_sim {r r' : F → F → Prop} (E : F → F → Prop)
    (H : ∀ w v w', r v w → E w w' → ∃ v', TransGen (fun a b => r' b a) w' v' ∧ E v v') {w w'} (e : E w w') (h' : Acc r' w') :
    ∃ h : Acc r w, h.rank ≤ h'.rank := by
  induction o : h'.rank using WellFoundedLT.induction generalizing w w' with
  | _ o ih =>
    subst o
    refine le_of_lt (fun v s h => ?_) h'
    obtain ⟨v', t, e'⟩ := H _ _ _ s e
    obtain ⟨a, l⟩ := rank_trans h t
    obtain ⟨b, l'⟩ := ih _ l e' a rfl
    exact ⟨b, l'.trans_lt l⟩

/-! ## Contents of a point of kind 0 may stand above a new point of kind 0 -/
inductive Un : ℕ → F → F → Prop
  | nil (k) : Un k nil nil
  | pt {k S S' j X X'} : j ≤ 1 → Un k S S' → Un j X X' → Un k (pt S j X) (pt S' j X')
  | wrap {X X'} (T) : Un 0 X X' → Un 0 X (pt T 0 X')
theorem Un.refl (k X) (h : Kd 1 X) : Un k X X := by
  induction X generalizing k with
  | nil => exact .nil k
  | pt S j X a b => exact .pt h.2.1 (a k h.1) (b j h.2.2)
theorem Un.zero {k X X'} (h : Un k X X') : Un 0 X X' := by
  induction h with
  | nil k => exact .nil 0
  | pt hj _ h2 i _ => exact .pt hj i h2
  | wrap T _ i => exact .wrap T i
inductive CU : Ctx → Ctx → Prop
  | nil : CU [] []
  | same {C C' P P' k} : k ≤ 1 → CU C C' → Un (ik C) P P' → CU ((P, k) :: C) ((P', k) :: C')
  | wrap {C C'} (T) : CU C C' → ik C = 0 → CU C ((T, 0) :: C')
theorem plug_CU {C C'} (h : CU C C') : ∀ {Z Z'}, Un (ik C) Z Z' → Un 0 (plug C Z) (plug C' Z') := by
  induction h with
  | nil => exact fun h => h
  | same hk _ hP ih => exact fun h => ih (.pt hk hP h)
  | wrap T _ h0 ih => exact fun h => ih (by rw [h0] at h ⊢; exact .wrap T h)

section un
variable {m : ℕ → ℕ∞}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
theorem un_pl {o W V} (h : Un o W V) : ∀ {P k X C C'}, W = pt P k X → CU C C' → o = ik C →
    ∃ C'' P' X', (plug C' V = plug C'' (pt P' k X')) ∧ CU C C'' ∧ Un (ik C) P P' ∧ k ≤ 1 ∧ Un k X X' := by
  induction h with
  | nil => intro _ _ _ _ _ h; cases h
  | pt hj h1 h2 => intro _ _ _ _ C' h c o; cases h; subst o; exact ⟨C', _, _, rfl, c, h1, hj, h2⟩
  | wrap T _ ih =>
    intro _ _ _ _ C' h c o
    exact ih h (C' := (T, 0) :: C') (.wrap T c o.symm) o
theorem un_dec (C) : ∀ {Y W}, Un 0 (plug C Y) W → ∃ C' Y', W = plug C' Y' ∧ CU C C' ∧ Un (ik C) Y Y' := by
  induction C with
  | nil => exact fun {Y W} h => ⟨[], W, rfl, .nil, h⟩
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    intro Y W h
    obtain ⟨C', V, rfl, c, e⟩ := ih h
    obtain ⟨C'', P', X', r', c', eP, hk, eX⟩ := un_pl e rfl c rfl
    exact ⟨(P', k) :: C'', X', r', .same hk c' eP, eX⟩
theorem rep_un {i P P' j S S'} (hj : j ≤ 1) (hP : Un i P P') (hS : Un j S S') (k) : Un i (rep P j S k) (rep P' j S' k) := by
  induction k with
  | zero => exact .pt hj hP hS
  | succ k ih => exact .pt hj ih hS
theorem un_zero {C C'} (h : CU C C') : ∀ {P j B S S'} (k), C = (P, j) :: B → Un j S S' →
    ∃ v, TransGen (Step (Bd m)) (plug C' (pt S' 0 nil)) v ∧ Un 0 (plug B (rep P j S k)) v := by
  induction h with
  | nil => intro _ _ _ _ _ _ h; cases h
  | @wrap C C' T c hp ih =>
    intro P j B S S' k h e
    subst h
    have hp : j = 0 := hp
    subst hp
    obtain ⟨v, r, e'⟩ := ih k rfl (.wrap T e)
    refine ⟨v, TransGen.trans_right ?_ r, e'⟩
    exact (ReflTransGen.single (.zero T 0 C' S' 1)).trans (erase' (ex_bd m) C' (pt T 0 S') 0 S')
  | @same C C' P P' k hk c hP ih =>
    intro _ _ _ S S' n h e
    cases h
    exact ⟨_, .single (.zero P' k C' S' n), plug_CU c (rep_un hk hP e n)⟩
theorem un_split {C C'} (h : CU C C') : ∀ {A B}, C = A ++ B → (∀ f ∈ A, 1 ≤ f.2) → A ≠ [] →
    ∃ A' B', C' = A' ++ B' ∧ CU B B' ∧ A'.length = A.length ∧ (∀ f ∈ A', 1 ≤ f.2) ∧
      ∀ {Z Z'}, Un (ik C) Z Z' → Un 0 (plug A Z) (plug A' Z') := by
  induction h with
  | nil => intro A B h _ h0; exact absurd (List.append_eq_nil_iff.1 h.symm).1 h0
  | @wrap C C' T c hp ih =>
    intro A B h hA h0
    cases A with
    | nil => exact absurd rfl h0
    | cons f A => subst h; have := hA f (by simp); change f.2 = 0 at hp; omega
  | @same C C' P P' k hk c hP ih =>
    intro A B h hA h0
    cases A with
    | nil => exact absurd rfl h0
    | cons f A =>
      cases h
      have hk1 : 1 ≤ k := hA (P, k) (by simp)
      by_cases q : A = []
      · subst q
        exact ⟨[(P', k)], C', rfl, c, rfl, by simpa using hk1, fun e => .pt hk hP.zero e⟩
      · obtain ⟨A', B', rfl, cB, l, hA', H⟩ := ih rfl (fun g hg => hA g (by simp [hg])) q
        refine ⟨(P', k) :: A', B', rfl, cB, by simp [l], ?_, fun e => H (.pt hk hP e)⟩
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hk1
        · exact hA' g hg
theorem CU.head {C C'} (h : CU C C') : ∀ f B', C' = f :: B' → 1 ≤ f.2 → ∃ g B, C = g :: B ∧ 1 ≤ g.2 := by
  cases h with
  | nil => intro _ _ h; cases h
  | same hk c hP => intro f B' h h1; cases h; exact ⟨_, _, rfl, h1⟩
  | wrap T c h0 => intro f B' h h1; cases h; exact absurd h1 (by simp)
theorem un_sim {w v w'} (h : Step (Bd m) w v) (e : Un 0 w w') : ∃ v', TransGen (Step (Bd m)) w' v' ∧ Un 0 v v' := by
  have ex := ex_bd m
  have key : ∀ C S i, Un 0 (plug C (pt S i nil)) w' →
      ∃ C' S', (w' ⟶* plug C' (pt S' i nil)) ∧ CU C C' ∧ Un (ik C) S S' ∧ i ≤ 1 := fun C S i e => by
    obtain ⟨C', Y', rfl, c, e⟩ := un_dec C e
    obtain ⟨C'', S', X', r', c', eS, hi, _⟩ := un_pl e rfl c rfl
    rw [r']
    exact ⟨C'', S', erase' ex _ _ _ _, c', eS, hi⟩
  cases h with
  | top =>
    obtain ⟨C', S', r, c, eS, _⟩ := key [] v 0 e
    exact ⟨_, TransGen.trans_right r (.single (rem' ex C' S' 0)), plug_CU c eS⟩
  | zero P j B S k =>
    obtain ⟨C', S', r, c, eS, _⟩ := key _ S 0 e
    obtain ⟨v, r', e'⟩ := un_zero c k rfl eS
    exact ⟨v, TransGen.trans_right r r', e'⟩
  | go A B S i k h =>
    obtain ⟨C', S', r, c, eS, hi⟩ := key _ S (i + 1) e
    obtain rfl : i = 0 := by omega
    by_cases q : A = []
    · subst q
      have b : Bd m (0 + 1) [] C' := by
        refine ⟨by simp, by simp, fun f B' e k => ?_⟩
        obtain ⟨g, B1, rfl, hg⟩ := c.head f B' e k
        exact h.2.2 g B1 rfl hg
      refine ⟨_, TransGen.trans_right r (.single (.go [] C' S' 0 k b)), plug_CU c ?_⟩
      have R : Un 0 (it S 0 [] k) (it S' 0 [] k) := by
        induction k with
        | zero => exact eS.zero
        | succ k ih => exact .pt (by omega) eS.zero ih
      cases k with
      | zero => exact eS
      | succ k =>
        refine .pt (by omega) eS ?_
        clear R
        induction k with
        | zero => exact eS.zero
        | succ k ih => exact .pt (by omega) eS.zero ih
    · obtain ⟨A', B', rfl, cB, l, hA', H⟩ := un_split c rfl h.1 q
      have b : Bd m (0 + 1) A' B' := by
        refine ⟨hA', by rw [l]; exact h.2.1, fun f B1 e k => ?_⟩
        obtain ⟨g, B2, rfl, hg⟩ := cB.head f B1 e k
        rw [l]; exact h.2.2 g B2 rfl hg
      refine ⟨_, TransGen.trans_right r (.single (.go A' B' S' 0 k b)), plug_CU c ?_⟩
      induction k with
      | zero => exact eS
      | succ k ih => exact .pt (by omega) eS (H ih)
end un

/-! ## The map `q` -/
/-- Contents of a point of kind 1 (`b = true`) get one more leaf of kind 1 behind their last child of kind 1. -/
def q : Bool → F → F
  | _, nil => nil
  | b, pt S 0 X => pt (q b S) 0 (q false X)
  | true, pt S (_ + 1) X => pt (pt (q false S) 1 (q true X)) 1 nil
  | false, pt S (_ + 1) X => pt (q false S) 1 (q true X)
theorem q_kd (S) : ∀ b, Kd 1 (q b S) := by
  induction S with
  | nil => intro b; cases b <;> trivial
  | pt S k X i j =>
    intro b
    cases k with
    | zero => cases b <;> exact ⟨i _, by omega, j _⟩
    | succ k =>
      cases b
      · exact ⟨i _, le_rfl, j _⟩
      · exact ⟨⟨i _, le_rfl, j _⟩, le_rfl, trivial⟩
def ty (b0 : Bool) : Ctx → Bool | [] => b0 | (_, 0) :: _ => false | (_, _ + 1) :: _ => true
def qc (b0 : Bool) : Ctx → Ctx
  | [] => []
  | (P, 0) :: C => (q (ty b0 C) P, 0) :: qc b0 C
  | (P, _ + 1) :: C => (q false P, 1) :: qc b0 C
def KC (C : Ctx) : Prop := ∀ f ∈ C, f.2 ≤ 1 ∧ Kd 1 f.1
theorem qc_kc (b0 C) : KC (qc b0 C) := by
  induction C with
  | nil => intro f h; cases h
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    cases k <;> (intro g hg; rcases List.mem_cons.1 hg with rfl | hg)
    · exact ⟨by simp, q_kd _ _⟩
    · exact ih g hg
    · exact ⟨le_rfl, q_kd _ _⟩
    · exact ih g hg
theorem KC.app {A B} (a : KC A) (b : KC B) : KC (A ++ B) := fun f hf => (List.mem_append.1 hf).elim (a f) (b f)
theorem KC.cons {P k C} (hP : Kd 1 P) (hk : k ≤ 1) (c : KC C) : KC ((P, k) :: C) := fun f hf => by
  rcases List.mem_cons.1 hf with rfl | hf
  · exact ⟨hk, hP⟩
  · exact c f hf
theorem kd_plug {C X} (c : KC C) (h : Kd 1 X) : Kd 1 (plug C X) := by
  induction C generalizing X with
  | nil => exact h
  | cons f C ih =>
    exact ih (fun g hg => c g (by simp [hg])) ⟨(c f (by simp)).2, (c f (by simp)).1, h⟩
theorem qc_app (b0 A B) : qc b0 (A ++ B) = qc (ty b0 B) A ++ qc b0 B := by
  induction A with
  | nil => rfl
  | cons f A ih =>
    obtain ⟨P, k⟩ := f
    have : ty b0 (A ++ B) = ty (ty b0 B) A := by
      cases A with
      | nil => rfl
      | cons g A => obtain ⟨Q, l⟩ := g; cases l <;> rfl
    cases k <;> simp [qc, ih, this]
theorem ty_app (b0 A B) : ty b0 (A ++ B) = ty (ty b0 B) A := by
  cases A with
  | nil => rfl
  | cons g A => obtain ⟨Q, l⟩ := g; cases l <;> rfl
theorem rep_q {j} (P S k) : rep (q false P) 1 (q true S) k = q false (rep P (j + 1) S k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep, ih]; rfl

section red
variable {m : ℕ → ℕ∞}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
theorem inside (b0 C X) : ∀ Y, plug X (q b0 (plug C Y)) ⟶* plug (qc b0 C ++ X) (q (ty b0 C) Y) := by
  induction C with
  | nil => exact fun Y => .refl
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    intro Y
    refine (ih (pt P k Y)).trans ?_
    cases k with
    | zero => exact .refl
    | succ k =>
      cases h : ty b0 C
      · simp only [qc]; exact .refl
      · exact .single (rem' (ex_bd m) _ _ _)
theorem some_leaf (C N k N') : plug C (pt N k N') ⟶* plug C (pt nil 0 nil) := by
  induction N generalizing k N' with
  | nil => exact (erase' (ex_bd m) _ _ _ _).trans (lower (ex_bd m) _ _ (Nat.zero_le _))
  | pt N l N2 i _ => exact ((erase' (ex_bd m) _ _ _ _).tail (rem' (ex_bd m) _ _ _)).trans (i _ _)
theorem two' (C X S) : plug C (pt (pt X 1 S) 1 S) ⟶* plug C (pt (pt X 1 nil) 1 nil) := by
  cases S with
  | nil => exact .refl
  | pt N k N' =>
    refine (erase' (ex_bd m) _ _ _ _).trans ?_
    refine ((rem' (ex_bd m) C (pt X 1 (pt N k N')) 1 |> ReflTransGen.single)).trans ?_
    refine (some_leaf ((X, 1) :: C) N k N').trans ?_
    exact ReflTransGen.single (.zero X 1 C nil 1)
theorem two (C X S) : plug C (pt (pt X 1 S) 1 S) ⟶* plug C (pt (pt X 1 nil) 0 nil) :=
  (two' C X S).trans (lower (ex_bd m) _ _ (Nat.zero_le _))
/-- One spare leaf of kind 0 inside gives back what is lost on the way out. -/
theorem outside (b0 C X) : ∀ Y, plug (qc b0 C ++ X) (pt (q (ty b0 C) Y) 0 nil) ⟶* plug X (pt (q b0 (plug C Y)) 0 nil) := by
  induction C with
  | nil => exact fun Y => .refl
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    intro Y
    refine ReflTransGen.trans ?_ (ih (pt P k Y))
    cases k with
    | zero => exact (ReflTransGen.single (.zero (q (ty b0 C) P) 0 (qc b0 C ++ X) (q false Y) 1)).trans (erase' (ex_bd m) _ _ _ _)
    | succ k =>
      cases h : ty b0 C
      · exact ((ReflTransGen.single (.zero (q false P) 1 (qc b0 C ++ X) (q true Y) 1)).trans (erase' (ex_bd m) _ _ _ _)).trans
          (lower (ex_bd m) _ _ (Nat.zero_le _))
      · exact (ReflTransGen.single (.zero (q false P) 1 (qc b0 C ++ X) (q true Y) 2)).trans (two _ _ _)
theorem outside' (b0 C) (Y) : plug (qc b0 C) (pt (q (ty b0 C) Y) 0 nil) ⟶* q b0 (plug C Y) := by
  have := outside (m := m) b0 C [] Y
  rw [List.append_nil] at this
  exact this.tail (.top _)
end red

/-! ## Order lemmas -/
section ord
variable {m : ℕ → ℕ∞}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
theorem crefl {C} (c : KC C) : CR none C C := by
  induction C with
  | nil => exact .nil
  | cons f C ih => exact .same (c f (by simp)).1 (ih fun g hg => c g (by simp [hg])) (.refl _ (c f (by simp)).2)
theorem cu_refl {C} (c : KC C) : CU C C := by
  induction C with
  | nil => exact .nil
  | cons f C ih => exact .same (c f (by simp)).1 (ih fun g hg => c g (by simp [hg])) (.refl _ _ (c f (by simp)).2)
theorem le_rl {C Z Z'} (c : KC C) (h : Rl none Z Z') : Le (Dn (Bd m)) (plug C Z) (plug C Z') := fun a =>
  lift_rank (fun _ _ _ b => ⟨b.1, b.2.1⟩) a (plug_CR (crefl c) h)
theorem le_un {C Z Z'} (c : KC C) (h : Un (ik C) Z Z') : Le (Dn (Bd m)) (plug C Z) (plug C Z') := fun a =>
  le_of_sim (Un 0) (fun _ _ _ s e => un_sim s e) (plug_CU (cu_refl c) h) a
end ord

/-- Points of kind 1 one above the other, the lowest first, each followed by one more leaf of kind 1. -/
def kk : List F → F → F | [], v => v | P :: L, v => pt (pt P 1 (kk L v)) 1 nil
theorem kk_kd {L v} (h : ∀ P ∈ L, Kd 1 P) (hv : Kd 1 v) : Kd 1 (kk L v) := by
  induction L with
  | nil => exact hv
  | cons P L ih => exact ⟨⟨h P (by simp), le_rfl, ih fun Q hQ => h Q (by simp [hQ])⟩, le_rfl, trivial⟩
theorem kk_rl {L v v'} (h : ∀ P ∈ L, Kd 1 P) (hv : Rl none v v') : Rl none (kk L v) (kk L v') := by
  induction L with
  | nil => exact hv
  | cons P L ih => exact .pt le_rfl (.pt le_rfl (.refl _ (h P (by simp))) (ih fun Q hQ => h Q (by simp [hQ]))) (.bot _)
theorem kk_app (L P v) : kk (L ++ [P]) v = kk L (pt (pt P 1 v) 1 nil) := by
  induction L with
  | nil => rfl
  | cons Q L ih => simp only [List.cons_append, kk, ih]

section claim
variable {m : ℕ → ℕ∞} (hm : m 1 = 2)
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
include hm
/-- A leaf that passes two points and finds there a content with `Y` in it, brings `Y` up. -/
theorem diag {z Z Y P R C} (hz : Kd 1 z) (hZ : Kd 1 Z) (hY : Kd 1 Y) (hP : Kd 1 P) (hR : Kd 1 R) (hC : KC C) :
    Le (Dn (Bd m)) (plug ((P, 1) :: (pt R 1 (pt Z 0 Y), 1) :: C) (pt (pt z 0 Y) 0 nil))
      (plug ((P, 1) :: (pt R 1 (pt Z 0 Y), 1) :: C) (pt z 1 nil)) := by
  have hM : Kd 1 (pt Z 0 Y) := ⟨hZ, by omega, hY⟩
  have c : KC ((P, 1) :: (pt R 1 (pt Z 0 Y), 1) :: C) := .cons hP le_rfl (.cons ⟨hR, le_rfl, hM⟩ le_rfl hC)
  have b : Bd m (0 + 1) [(P, 1), (pt R 1 (pt Z 0 Y), 1)] C := by
    refine ⟨by simp, ?_, fun _ _ _ _ => ?_⟩ <;> simp [hm]
  have r1 := Step.go (Ok := Bd m) [(P, 1), (pt R 1 (pt Z 0 Y), 1)] C z 0 1 b
  have r2 : plug ((P, 1) :: (pt R 1 (pt Z 0 Y), 1) :: C) (pt z 1 nil) ⟶*
      plug ((P, 1) :: (pt R 1 (pt Z 0 Y), 1) :: C) (pt (pt z 0 (pt R 1 (pt Z 0 Y))) 0 nil) := by
    refine (ReflTransGen.single r1).trans ?_
    refine (erase' (ex_bd m) ((z, 0) :: (P, 1) :: (pt R 1 (pt Z 0 Y), 1) :: C) (pt R 1 (pt Z 0 Y)) 1 (pt P 1 z)).trans ?_
    refine (lower (ex_bd m) _ _ (Nat.zero_le _)).trans ?_
    exact (ReflTransGen.single (.zero z 0 _ (pt R 1 (pt Z 0 Y)) 1)).trans (erase' (ex_bd m) _ _ _ _)
  refine Le.trans ?_ (le_of r2)
  refine Le.trans (y := plug ((P, 1) :: (pt R 1 (pt Z 0 Y), 1) :: C) (pt (pt z 0 (pt Z 0 Y)) 0 nil)) ?_ ?_
  · refine le_un c (.pt (by omega) (.pt (by omega) (.refl _ _ hz) ?_) (.nil _))
    exact .wrap Z (.refl _ _ hY)
  · exact le_rl c (.pt (by omega) (.pt (by omega) (.refl _ hz) (.lift _ (.refl _ hM))) (.bot _))
omit hm in
theorem fin {N P R M C} (hN : Kd 1 N) (hP : Kd 1 P) (hR : Kd 1 R) (hC : KC C) :
    Le (Dn (Bd m)) (plug ((R, 1) :: C) (pt (pt (pt P 1 N) 1 nil) 0 nil)) (plug ((P, 1) :: (pt R 1 M, 1) :: C) (pt N 0 nil)) := by
  refine Le.trans ?_ (le_of ((ReflTransGen.single (.zero P 1 ((pt R 1 M, 1) :: C) N 2)).trans (two _ _ _)))
  refine le_rl (C := C) hC (.pt le_rfl (.ins _ _ (.refl _ hR)) (.refl _ ⟨⟨⟨hP, le_rfl, hN⟩, le_rfl, trivial⟩, by omega, trivial⟩))
theorem claim {s Y} (hs : Kd 1 s) (hY : Kd 1 Y) : ∀ L P R C, (∀ p ∈ L, Kd 1 p) → Kd 1 P → Kd 1 R → KC C →
    Le (Dn (Bd m)) (plug ((R, 1) :: C) (pt (pt (pt P 1 (kk L (pt s 0 Y))) 1 nil) 0 nil))
      (plug ((R, 1) :: C) (pt (pt (pt P 1 (kk L (pt s 1 nil))) 0 Y) 0 nil)) := by
  intro L
  induction L with
  | nil =>
    intro P R C _ hP hR hC
    have r : plug ((R, 1) :: C) (pt (pt (pt P 1 (pt s 1 nil)) 0 Y) 0 nil) ⟶*
        plug ((P, 1) :: (pt R 1 (pt (pt P 1 (pt s 1 nil)) 0 Y), 1) :: C) (pt s 1 nil) :=
      (ReflTransGen.single (.zero R 1 C _ 1)).trans
        ((erase' (ex_bd m) ((pt R 1 (pt (pt P 1 (pt s 1 nil)) 0 Y), 1) :: C) _ _ _).tail (rem' (ex_bd m) _ _ _))
    refine Le.trans ?_ (le_of r)
    refine Le.trans ?_ (diag hm hs ⟨hP, le_rfl, hs, le_rfl, trivial⟩ hY hP hR hC)
    exact fin ⟨hs, by omega, hY⟩ hP hR hC
  | cons P' L ih =>
    intro P R C hL hP hR hC
    have hL' : ∀ p ∈ L, Kd 1 p := fun p hp => hL p (by simp [hp])
    have hP' := hL P' (by simp)
    have h1 : Kd 1 (kk L (pt s 1 nil)) := kk_kd hL' ⟨hs, le_rfl, trivial⟩
    have h2 : Kd 1 (kk L (pt s 0 Y)) := kk_kd hL' ⟨hs, by omega, hY⟩
    have hK : Kd 1 (kk (P' :: L) (pt s 1 nil)) := kk_kd hL ⟨hs, le_rfl, trivial⟩
    have r : plug ((R, 1) :: C) (pt (pt (pt P 1 (kk (P' :: L) (pt s 1 nil))) 0 Y) 0 nil) ⟶*
        plug ((P, 1) :: (pt R 1 (pt (pt P 1 (kk (P' :: L) (pt s 1 nil))) 0 Y), 1) :: C) (kk (P' :: L) (pt s 1 nil)) :=
      (ReflTransGen.single (.zero R 1 C _ 1)).trans
        ((erase' (ex_bd m) ((pt R 1 (pt (pt P 1 (kk (P' :: L) (pt s 1 nil))) 0 Y), 1) :: C) _ _ _).tail (rem' (ex_bd m) _ _ _))
    refine Le.trans ?_ (le_of r)
    refine Le.trans ?_ (diag hm (z := pt P' 1 (kk L (pt s 1 nil))) ⟨hP', le_rfl, h1⟩ ⟨hP, le_rfl, hK⟩ hY hP hR hC)
    refine Le.trans ?_ (ih P' P ((pt R 1 (pt (pt P 1 (kk (P' :: L) (pt s 1 nil))) 0 Y), 1) :: C) hL' hP' hP
      (.cons ⟨hR, le_rfl, ⟨hP, le_rfl, hK⟩, by omega, hY⟩ le_rfl hC))
    exact fin (N := kk (P' :: L) (pt s 0 Y)) ⟨⟨hP', le_rfl, h2⟩, le_rfl, trivial⟩ hP hR hC
end claim

/-! ## Rows with the points of kind 1 first -/
def Ones : F → Prop | nil => True | pt S k _ => k ≠ 0 ∧ Ones S
/-- Kinds 0 and 1 only, and in each row the points of kind 1 come first. -/
def Srt : F → Prop | nil => True | pt S k X => Srt S ∧ k ≤ 1 ∧ (k ≠ 0 → Ones S) ∧ Srt X
def Cs (C : Ctx) : Prop := ∀ f ∈ C, Srt f.1 ∧ f.2 ≤ 1 ∧ (f.2 ≠ 0 → Ones f.1)
theorem srt_plug {C X} : Srt (plug C X) ↔ Cs C ∧ Srt X := by
  induction C generalizing X with
  | nil => simp [Cs, plug]
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    simp only [plug, ih, Srt, Cs, List.mem_cons, forall_eq_or_imp]
    tauto
theorem srt_step {I w v} (hs : Srt w) (h : Step (Max I) w v) : Srt v := by
  cases h with
  | top => exact hs.1
  | zero P j B S k =>
    obtain ⟨c, h⟩ := srt_plug.1 hs
    refine srt_plug.2 ⟨fun f hf => c f (by simp [hf]), ?_⟩
    have cP := c (P, j) (by simp)
    have o : ∀ k, j ≠ 0 → Ones (rep P j S k) := fun k hj => by
      induction k with
      | zero => exact ⟨hj, cP.2.2 hj⟩
      | succ k ih => exact ⟨hj, ih⟩
    induction k with
    | zero => exact ⟨cP.1, cP.2.1, cP.2.2, h.1⟩
    | succ k ih => exact ⟨ih, cP.2.1, o k, h.1⟩
  | go A B S i k _ =>
    obtain ⟨c, h⟩ := srt_plug.1 hs
    refine srt_plug.2 ⟨c, ?_⟩
    obtain rfl : i = 0 := by have := h.2.1; omega
    induction k with
    | zero => exact h.1
    | succ k ih => exact ⟨h.1, by omega, by simp, srt_plug.2 ⟨fun f hf => c f (by simp [hf]), ih⟩⟩
theorem q_ones {S} (h : Ones S) : q true S = nil ∧ q false S = nil ∨ q true S = pt (q false S) 1 nil := by
  cases S with
  | nil => exact .inl ⟨rfl, rfl⟩
  | pt S k X =>
    cases k with
    | zero => exact absurd rfl h.1
    | succ k => exact .inr rfl
theorem leaf_rl {S} (h : Ones S) : Rl none (pt (q true S) 1 nil) (q true (pt S 1 nil)) := by
  change Rl none _ (pt (pt (q false S) 1 nil) 1 nil)
  rcases q_ones h with ⟨h1, h2⟩ | h1
  · rw [h1, h2]; exact .ins _ _ (.pt le_rfl (.bot _) (.bot _))
  · rw [h1]; exact .refl _ ⟨⟨q_kd _ _, le_rfl, trivial⟩, le_rfl, trivial⟩
theorem rep_q0 (b P S k) : rep (q b P) 0 (q false S) k = q b (rep P 0 S k) := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih => simp only [rep, ih]; cases b <;> rfl
theorem q0 (b S X) : q b (pt S 0 X) = pt (q b S) 0 (q false X) := by cases b <;> rfl
theorem q_rep1 (P S j k) : q true (rep P (j + 1) S k) = pt (rep (q false P) 1 (q true S) k) 1 nil := by
  cases k with
  | zero => rfl
  | succ k =>
    change pt (pt (q false (rep P (j + 1) S k)) 1 (q true S)) 1 nil = _
    rw [← rep_q]; rfl

section main
variable {m : ℕ → ℕ∞}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
theorem inside' (b0 C Y) : q b0 (plug C Y) ⟶* plug (qc b0 C) (q (ty b0 C) Y) := by
  have := inside (m := m) b0 C [] Y
  rwa [List.append_nil] at this
theorem key_zero (P j B S k) : TransGen (Step (Bd m)) (q false (plug ((P, j) :: B) (pt S 0 nil))) (q false (plug B (rep P j S k))) := by
  refine TransGen.trans_right (inside' false _ _) ?_
  refine TransGen.trans_left ?_ (outside' false B _)
  rw [q0]
  cases j with
  | zero =>
    refine TransGen.trans_left (.single (.zero (q (ty false B) P) 0 (qc false B) (q false S) (k + 1))) ?_
    rw [rep, rep_q0]
    exact erase' (ex_bd m) _ _ _ _
  | succ j =>
    refine TransGen.trans_left (.single (.zero (q false P) 1 (qc false B) (q true S) (k + 2))) ?_
    refine (two _ _ _).trans ?_
    cases ty false B with
    | true => rw [q_rep1]
    | false =>
      rw [rep_q]
      exact (ReflTransGen.single (rem' (ex_bd m) _ _ _)).trans (lower (ex_bd m) _ _ (Nat.zero_le _))
/-- Short way: at most two points between the leaf and the ground. -/
theorem short (A S) : ∀ k X, plug (qc false A ++ X) (it (q (ty false A) S) 0 (qc false A) (k + 1)) ⟶*
    plug X (pt (q false (plug A (it S 0 A k))) 0 nil) := by
  intro k
  induction k with
  | zero => exact fun X => (erase' (ex_bd m) _ _ _ _).trans (outside false A X S)
  | succ k ih =>
    intro X
    refine ReflTransGen.trans ?_ (outside false A X _)
    have := ih ((q (ty false A) S, 0) :: (qc false A ++ X))
    rw [plug_app] at this
    refine this.trans ?_
    rw [it, q0]
    exact (ReflTransGen.single (.zero _ 0 _ _ 1)).trans (erase' (ex_bd m) _ _ _ _)
def low (A : Ctx) : List F := (A.map fun f => q false f.1).reverse
theorem low_kd (A) : ∀ P ∈ low A, Kd 1 P := by
  intro P h
  simp only [low, List.mem_reverse, List.mem_map] at h
  obtain ⟨f, _, rfl⟩ := h; exact q_kd _ _
theorem q_plug {A : Ctx} (h : ∀ f ∈ A, f.2 = 1) (Y) : q true (plug A Y) = kk (low A) (q true Y) := by
  induction A generalizing Y with
  | nil => rfl
  | cons f A ih =>
    obtain ⟨P, k⟩ := f
    obtain rfl : k = 1 := h (P, k) (by simp)
    have e : low ((P, 1) :: A) = low A ++ [q false P] := by simp [low]
    rw [plug, ih fun g hg => h g (by simp [hg]), e, kk_app]; rfl
variable (hm : m 1 = 2)
include hm
theorem long {A4 : Ctx} (h4 : ∀ f ∈ A4, f.2 = 1) (P3 P2 P1 S) : ∀ k X, KC X →
    Le (Dn (Bd m)) (plug X (pt (q false (plug (A4 ++ [(P3, 1), (P2, 1), (P1, 1)]) (it S 0 (A4 ++ [(P3, 1), (P2, 1), (P1, 1)]) k))) 0 nil))
      (plug ([(q false P2, 1), (q false P1, 1)] ++ X) (it (pt (q false P3) 1 (kk (low A4) (pt (q true S) 1 nil))) 0
        [(q false P2, 1), (q false P1, 1)] (k + 2))) := by
  have fine : ∀ X, KC X → ∀ W Y, Kd 1 Y → Rl none (q true W) (pt (q true S) 0 Y) →
      Le (Dn (Bd m)) (plug X (pt (q false (plug (A4 ++ [(P3, 1), (P2, 1), (P1, 1)]) W)) 0 nil))
        (plug ([(q false P2, 1), (q false P1, 1)] ++ X)
          (pt (pt (pt (q false P3) 1 (kk (low A4) (pt (q true S) 1 nil))) 0 Y) 0 nil)) := by
    intro X hX W Y hY hW
    refine Le.trans ?_ (claim hm (q_kd S true) hY (low A4) (q false P3) (q false P2) ((q false P1, 1) :: X) (low_kd _)
      (q_kd _ _) (q_kd _ _) (.cons (q_kd _ _) le_rfl hX))
    have r := outside (m := m) false [(P2, 1), (P1, 1)] X (pt P3 1 (plug A4 W))
    have e : plug (A4 ++ [(P3, 1), (P2, 1), (P1, 1)]) W = plug [(P2, 1), (P1, 1)] (pt P3 1 (plug A4 W)) := by
      rw [plug_app]; rfl
    rw [e]
    refine Le.trans (le_of r) ?_
    refine le_rl (C := (q false P2, 1) :: (q false P1, 1) :: X) (.cons (q_kd _ _) le_rfl (.cons (q_kd _ _) le_rfl hX)) ?_
    refine .pt (by omega) ?_ (.bot _)
    change Rl none (pt (pt (q false P3) 1 (q true (plug A4 W))) 1 nil) _
    rw [q_plug h4]
    exact .pt le_rfl (.pt le_rfl (.refl _ (q_kd _ _)) (kk_rl (low_kd _) hW)) (.bot _)
  intro k
  induction k with
  | zero =>
    intro X hX
    refine (fine X hX S nil trivial (.ins _ _ (.refl _ (q_kd _ _)))).trans (le_of ?_)
    exact (some_leaf ((pt (q false P3) 1 (kk (low A4) (pt (q true S) 1 nil)), 0) :: (q false P2, 1) :: (q false P1, 1) :: X)
      (q false P1) 1 _).tail (.zero _ 0 _ nil 1)
  | succ k ih =>
    intro X hX
    have hZ : Kd 1 (pt (q false P3) 1 (kk (low A4) (pt (q true S) 1 nil))) :=
      ⟨q_kd _ _, le_rfl, kk_kd (low_kd _) ⟨q_kd _ _, le_rfl, trivial⟩⟩
    refine (fine X hX _ (q false (plug (A4 ++ [(P3, 1), (P2, 1), (P1, 1)]) (it S 0 (A4 ++ [(P3, 1), (P2, 1), (P1, 1)]) k)))
      (q_kd _ _) (by rw [it, q0]; exact .refl _ ⟨q_kd _ _, by omega, q_kd _ _⟩)).trans ?_
    refine Le.trans ?_ (ih ((pt (q false P3) 1 (kk (low A4) (pt (q true S) 1 nil)), 0) :: ([(q false P2, 1), (q false P1, 1)] ++ X))
      (.cons hZ (by omega) (.cons (q_kd _ _) le_rfl (.cons (q_kd _ _) le_rfl hX))))
    exact le_of ((ReflTransGen.single (.zero _ 0 _ _ 1)).trans (erase' (ex_bd m) _ _ _ _))
theorem key {I w v} (h1 : 1 ∈ I) (hs : Srt w) (h : Step (Max I) w v) : Lt (Dn (Bd m)) (q false v) (q false w) := by
  cases h with
  | top => exact lt_of (.single (.top _))
  | zero P j B S k => exact lt_of (key_zero P j B S k)
  | go A B S i k h =>
    obtain ⟨c, hS⟩ := srt_plug.1 hs
    obtain rfl : i = 0 := by have := hS.2.1; omega
    have hA : ∀ f ∈ A, f.2 = 1 := fun f hf => le_antisymm (c f (by simp [hf])).2.1 ((h.2 h1).1 f hf)
    have hO : Ones S := hS.2.2.1 (by simp)
    have tB : ty false B = false := by
      cases B with
      | nil => rfl
      | cons f B => obtain ⟨P, k⟩ := f; have := (h.2 h1).2 _ _ rfl; obtain rfl : k = 0 := by simpa using this
                    rfl
    have bB : ∀ f B', qc false B = f :: B' → ¬ 1 ≤ f.2 := by
      cases B with
      | nil => intro _ _ h; cases h
      | cons f B => obtain ⟨P, k⟩ := f; have := (h.2 h1).2 _ _ rfl; obtain rfl : k = 0 := by simpa using this
                    intro _ _ h; cases h; simp
    have e : qc false (A ++ B) = qc false A ++ qc false B := by rw [qc_app, tB]
    by_cases l : A.length ≤ 2
    · have hq : (∀ f ∈ qc false A, 0 + 1 ≤ f.2) ∧ (qc false A).length = A.length := by
        clear e l h hs c
        induction A with
        | nil => simp [qc]
        | cons f A ih =>
          obtain ⟨P, k⟩ := f
          obtain rfl : k = 1 := hA (P, k) (by simp)
          have := ih fun g hg => hA g (by simp [hg])
          simpa [qc] using this
      have b : Bd m (0 + 1) (qc false A) (qc false B) := by
        refine ⟨hq.1, ?_, fun f B' e k => absurd k (bB f B' e)⟩
        rw [hq.2, zero_add, hm]; exact_mod_cast l
      have r1 : Le (Dn (Bd m)) (plug (qc false A ++ qc false B) (pt (q (ty false A) S) 1 nil))
          (q false (plug (A ++ B) (pt S (0 + 1) nil))) := by
        refine Le.trans ?_ (le_of (inside' false (A ++ B) _))
        rw [e, ty_app, tB]
        refine le_rl ((qc_kc _ _).app (qc_kc _ _)) ?_
        cases ty false A with
        | true => exact leaf_rl hO
        | false => exact .refl _ ⟨q_kd _ _, le_rfl, trivial⟩
      refine Lt.le ?_ r1
      refine lt_of (TransGen.trans_left (.single (.go _ _ _ 0 (k + 1) b)) ?_)
      refine (short A S k (qc false B)).trans ?_
      have := outside' (m := m) false B (plug A (it S 0 A k))
      rw [tB] at this
      rw [plug_app]; exact this
    · obtain ⟨A4, P3, P2, P1, rfl⟩ : ∃ A4 P3 P2 P1, A = A4 ++ [(P3, 1), (P2, 1), (P1, 1)] := by
        have h3 : (A.drop (A.length - 3)).length = 3 := by rw [List.length_drop]; omega
        have hd := List.take_append_drop (A.length - 3) A
        generalize A.drop (A.length - 3) = D at h3 hd
        match D, h3 with
        | [(P3, a), (P2, b), (P1, c)], _ =>
          obtain rfl : a = 1 := hA (P3, a) (by rw [← hd]; simp)
          obtain rfl : b = 1 := hA (P2, b) (by rw [← hd]; simp)
          obtain rfl : c = 1 := hA (P1, c) (by rw [← hd]; simp)
          exact ⟨_, P3, P2, P1, hd.symm⟩
      have h4 : ∀ f ∈ A4, f.2 = 1 := fun f hf => hA f (by simp [hf])
      have b : Bd m (0 + 1) [(q false P2, 1), (q false P1, 1)] (qc false B) := by
        refine ⟨by simp, ?_, fun f B' e k => absurd k (bB f B' e)⟩
        simp [hm]
      have kC : KC ([(q false P2, 1), (q false P1, 1)] ++ qc false B) :=
        .cons (q_kd _ _) le_rfl (.cons (q_kd _ _) le_rfl (qc_kc _ _))
      have r1 : Le (Dn (Bd m)) (plug ([(q false P2, 1), (q false P1, 1)] ++ qc false B)
          (pt (pt (q false P3) 1 (kk (low A4) (pt (q true S) 1 nil))) 1 nil))
          (q false (plug (A4 ++ [(P3, 1), (P2, 1), (P1, 1)] ++ B) (pt S (0 + 1) nil))) := by
        have e1 : plug (A4 ++ [(P3, 1), (P2, 1), (P1, 1)] ++ B) (pt S (0 + 1) nil) =
            plug ([(P2, 1), (P1, 1)] ++ B) (pt P3 1 (plug A4 (pt S 1 nil))) := by
          rw [plug_app, plug_app, plug_app]; rfl
        rw [e1]
        refine Le.trans ?_ (le_of (inside' false ([(P2, 1), (P1, 1)] ++ B) _))
        rw [qc_app, tB]
        refine le_rl kC ?_
        change Rl none _ (pt (pt (q false P3) 1 (q true (plug A4 (pt S 1 nil)))) 1 nil)
        rw [q_plug h4]
        exact .pt le_rfl (.pt le_rfl (.refl _ (q_kd _ _)) (kk_rl (low_kd _) (leaf_rl hO))) (.bot _)
      refine Lt.le ?_ r1
      refine Le.lt ?_ (lt_of (.single (.go _ _ _ 0 (k + 2) b)))
      refine Le.trans ?_ (long hm h4 P3 P2 P1 S k (qc false B) (qc_kc _ _))
      have := outside' (m := m) false B (plug (A4 ++ [(P3, 1), (P2, 1), (P1, 1)]) (it S 0 (A4 ++ [(P3, 1), (P2, 1), (P1, 1)]) k))
      rw [tB] at this
      rw [plug_app]; exact le_of this
/-- **Two points are enough.** A word without a bound on the reach has at most the rank of its image for the bound 2. -/
theorem two_enough {I w} (h1 : 1 ∈ I) (hs : Srt w) (h : Acc (Dn (Bd m)) (q false w)) :
    ∃ a : Acc (Dn (Max I)) w, a.rank ≤ h.rank := by
  induction o : h.rank using WellFoundedLT.induction generalizing w with
  | _ o ih =>
    subst o
    refine le_of_lt (fun v s h' => ?_) h
    obtain ⟨a, l⟩ := key hm h1 hs s h'
    obtain ⟨b, l'⟩ := ih _ l (srt_step hs s) a rfl
    exact ⟨b, l'.trans_lt l⟩
end main

/-! ## The word 0 3 -/
/-- The word 0 3: a leaf of kind 2 on a point of kind 0. -/
def top : F := pt nil 0 (pt nil 2 nil)
def lk : F → ℕ | nil => 0 | pt _ k nil => k | pt _ _ (pt S k X) => lk (pt S k X)
def dl : F → ℕ | nil => 0 | pt _ _ X => dl X + 1
theorem lk_plug (C S i) : ∀ X, lk (plug C (pt S i X)) = lk (pt S i X) := by
  induction C generalizing S i with
  | nil => exact fun _ => rfl
  | cons f C ih => exact fun X => ih _ _ _
theorem dl_plug (C X) : dl (plug C X) = C.length + dl X := by
  induction C generalizing X with
  | nil => simp [plug]
  | cons f C ih => simp only [plug, ih, dl, List.length_cons]; omega
theorem top_step {I w v} (h : Step (Max I) w v) (e : w = top) : ∃ k, v = pt nil 0 (it nil 1 [] k) := by
  cases h with
  | top => cases e
  | zero P j B S k => have := congrArg lk e; rw [lk_plug] at this; simp [lk, top] at this
  | go A B S i k h =>
    have h1 := congrArg lk e
    rw [lk_plug] at h1
    obtain rfl : i = 1 := by simpa [lk, top] using h1
    have h2 := congrArg dl e
    rw [dl_plug] at h2
    have h3 : (A ++ B).length = 1 := by simpa [dl, top] using h2
    obtain ⟨⟨P, j⟩, hf⟩ := List.length_eq_one_iff.1 h3
    rw [hf] at e
    simp only [plug, top, F.pt.injEq] at e
    obtain ⟨rfl, rfl, rfl, _⟩ := e
    cases A with
    | nil => rw [List.nil_append] at hf; subst hf; exact ⟨k, rfl⟩
    | cons f A =>
      simp only [List.cons_append, List.cons.injEq] at hf
      obtain ⟨rfl, _⟩ := hf
      by_cases q : 1 + 1 ∈ I
      · have := (h.2 q).1 (nil, 0) (by simp); simp at this
      · exact absurd (h.1 q) (by simp)
def hh : ℕ → F | 0 => nil | n + 1 => pt (pt nil 1 (hh n)) 1 nil
theorem q_it (k) : q true (it nil 1 [] k) = hh k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pt (pt nil 1 (q true (it nil 1 [] k))) 1 nil = _
    rw [ih]; rfl
theorem chain {m} (k) : ∀ C S, ReflTransGen (Step (Bd m)) (plug C (pt S 1 (it nil 1 [] (k + 2))))
    (plug C (pt (pt (pt S 1 (hh k)) 1 nil) 1 nil)) := by
  induction k with
  | zero =>
    intro C S
    refine (erase' (ex_bd m) ((S, 1) :: C) nil 1 _).trans ?_
    exact (lower (ex_bd m) ((S, 1) :: C) nil (Nat.zero_le 1)).tail (.zero S 1 C nil 2)
  | succ k ih =>
    intro C S
    refine (ih ((S, 1) :: C) nil).trans ((lower (ex_bd m) ((S, 1) :: C) _ (Nat.zero_le 1)).trans ?_)
    exact (ReflTransGen.single (.zero S 1 C (hh (k + 1)) 2)).trans (two' _ _ _)
/-- **For jumps at most 2 every bound from 2 on is as good as none**: the word 0 3 has the same rank. -/
theorem top_rank {m : ℕ → ℕ∞} (hm : 2 ≤ m 1) :
    (∀ a : Acc (Dn (Max Set.univ)) top, ∃ b : Acc (Dn (Bd m)) top, b.rank = a.rank) ∧
    ∀ b : Acc (Dn (Bd m)) top, ∃ a : Acc (Dn (Max Set.univ)) top, a.rank = b.rank := by
  have le1 : ∀ a : Acc (Dn (Max Set.univ)) top, ∃ b : Acc (Dn (Bd m)) top, b.rank ≤ a.rank :=
    rank_reach fun _ _ _ b => .inr ⟨trivial, b.1⟩
  have le2 : ∀ b : Acc (Dn (Bd m)) top, ∃ a : Acc (Dn (Max Set.univ)) top, a.rank ≤ b.rank := by
    refine fun b => le_of_lt (fun v s b => ?_) b
    obtain ⟨k, rfl⟩ := top_step s rfl
    have t : TransGen (Step (Bd m)) top (q false (pt nil 0 (it nil 1 [] k))) := by
      have b0 : Bd m (1 + 1) [] [(nil, 0)] := ⟨by simp, by simp, fun f B' e k => by cases e; simp at k⟩
      refine TransGen.trans_left (.single (.go [] [(nil, 0)] nil 1 (k + 2) b0)) ?_
      cases k with
      | zero => exact erase (ex_bd m) _ [(nil, 0)]
      | succ k =>
        refine (chain k [(nil, 0)] nil).trans ?_
        change ReflTransGen _ _ (pt nil 0 (pt nil 1 (q true (it nil 1 [] k))))
        rw [q_it]
        exact (ReflTransGen.single (rem' (ex_bd m) [(nil, 0)] _ _)).tail (rem' (ex_bd m) [(nil, 0)] _ _)
    obtain ⟨c, l⟩ := rank_trans b t
    obtain ⟨d, l'⟩ := less_reach2 (m := fun i => if i = 1 then 2 else m i) (m' := m)
      (fun i => by by_cases h : i = 1 <;> simp [h, hm]) (q_kd _ _) c
    have hs : ∀ k, Srt (it nil 1 [] k) := fun k => by
      induction k with
      | zero => trivial
      | succ k ih => exact ⟨trivial, le_rfl, fun _ => trivial, ih⟩
    obtain ⟨e, l2⟩ := two_enough (by simp) (I := Set.univ) trivial (w := pt nil 0 (it nil 1 [] k))
      ⟨trivial, by omega, by simp, hs k⟩ d
    exact ⟨e, (l2.trans l').trans_lt l⟩
  refine ⟨fun a => ?_, fun b => ?_⟩
  · obtain ⟨b, l⟩ := le1 a; obtain ⟨a', l'⟩ := le2 b; exact ⟨b, l.antisymm l'⟩
  · obtain ⟨a, l⟩ := le2 b; obtain ⟨b', l'⟩ := le1 a; exact ⟨a, l.antisymm l'⟩
end LogicUnity.CrossRepo.RoadFootTwoEnough
