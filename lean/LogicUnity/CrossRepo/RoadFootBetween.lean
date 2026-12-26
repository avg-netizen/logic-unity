import LogicUnity.CrossRepo.RoadFootSwallow

/-!
# One kind with bound 1 between kinds without a bound

Kinds 1, …, t. Kind `s = l + 1 < t` has the bound 1, the kinds below it have no bound, those above it one of at least 2, or none.
Theorem `between`: the word 0 (t + 2) has the rank of 0 (t + 1) without any bound. So kind `s` does not count. `between_words` says this for
plain words, `none_one_none` is the smallest case.

*The code.* Kinds above `s` go down by one. The kinds `s` and `s + 1` both become `s`. A row is coded in two ways: `c true`, as contents of
the ground or of a point of a kind other than `s`; all these begin with `pi = s(s)`; and `c false`, as contents of a point of kind `s`: there a child of kind
at least `s` becomes `s(l(V))`, where `V` codes the row up to and with this child by `c true`. Children of smaller kinds are kept.
-/

namespace LogicUnity.CrossRepo.RoadFootBetween
open Relation RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds
open RoadFootReachCount (cong wrapAll Kd)
open RoadFootOne (congN dup1 through len)
open RoadFootSwallow (rk rk_lt rk_le rk_emb rl)
local notation "T" => Step (Max Set.univ)
local notation:50 a " ⟶* " b => ReflTransGen (Step (Max Set.univ)) a b
variable (l : ℕ)
def pi : F := pt nil (l + 1) (pt nil (l + 1) nil)
def tau (k : ℕ) : ℕ := if k ≤ l + 1 then k else k - 1
/-- The type of the contents of a point of kind `k`. -/
def ty (k : ℕ) : Bool := decide (k ≠ l + 1)
def c : F → Bool → F
  | nil => fun b => if b then pi l else nil
  | pt S j X => fun b => if b = true ∨ j < l + 1 then pt (c S b) (tau l j) (c X (ty l j))
    else pt (c S false) (l + 1) (pt nil l (pt (c S true) (tau l j) (c X (ty l j))))
/-- The frames under a child of kind `j` that has `S` before it. -/
def fr (b : Bool) (S : F) (j : ℕ) : Ctx := if b = true ∨ j < l + 1 then [(c l S b, tau l j)]
  else [(c l S true, tau l j), (nil, l), (c l S false, l + 1)]
theorem c_pt (b S j X) : c l (pt S j X) b = plug (fr l b S j) (c l X (ty l j)) := by
  simp only [c, fr]; split <;> rfl
def mo : Ctx → Bool | [] => true | (_, j) :: _ => ty l j
def cx : Ctx → Ctx | [] => [] | (P, j) :: C => fr l (mo l C) P j ++ cx C
theorem c_plug (C X) : c l (plug C X) true = plug (cx l C) (c l X (mo l C)) := by
  induction C generalizing X with
  | nil => rfl
  | cons f C ih => obtain ⟨P, j⟩ := f; rw [plug, ih, cx, plug_app, c_pt]; rfl
variable {l}
theorem tau_lo {k} (h : k ≤ l + 1) : tau l k = k := if_pos h
theorem tau_hi {k} (h : l + 1 < k) : tau l k = k - 1 := if_neg (by omega)
theorem tau_ge {k j} (h : l + 1 < k) (h' : k ≤ j) : k - 1 ≤ tau l j := by rw [tau_hi (by omega)]; omega
theorem tau_ge' {j} (h : l + 1 ≤ j) : l + 1 ≤ tau l j := by unfold tau; split <;> omega
theorem ty_ne {k} (h : k ≠ l + 1) : ty l k = true := by simp [ty, h]
theorem ty_eq : ty l (l + 1) = false := by simp [ty]
theorem fr_lo {b S j} (h : b = true ∨ j < l + 1) : fr l b S j = [(c l S b, tau l j)] := if_pos h
theorem fr_hi {S j} (h : l + 1 ≤ j) : fr l false S j = [(c l S true, tau l j), (nil, l), (c l S false, l + 1)] := if_neg (by simp; omega)
theorem bot' (X) : Emb none nil X := .bot X

/-- The row under the frames `A` is coded as contents of the ground, whatever stands below. -/
theorem split (A B : Ctx) (h : A ≠ []) (hA : (∀ f ∈ A, l + 1 ≤ f.2) ∨ mo l B = true) :
    mo l (A ++ B) = mo l A ∧ ∃ R, cx l (A ++ B) = cx l A ++ R := by
  induction A with
  | nil => exact absurd rfl h
  | cons f A ih =>
    obtain ⟨P, j⟩ := f
    refine ⟨rfl, ?_⟩
    cases A with
    | nil =>
      change ∃ R, fr l (mo l B) P j ++ cx l B = (fr l true P j ++ []) ++ R
      rw [fr_lo (.inl rfl)]
      cases hb : mo l B with
      | true => rw [fr_lo (.inl rfl)]; exact ⟨_, rfl⟩
      | false =>
        rcases hA with hA | hA
        · rw [fr_hi (hA (P, j) (by simp))]; exact ⟨_, rfl⟩
        · rw [hA] at hb; cases hb
    | cons g A =>
      obtain ⟨_, R, e⟩ := ih (by simp) (hA.imp (fun h f hf => h f (by simp [hf])) id)
      refine ⟨R, ?_⟩
      change fr l (mo l ((g :: A) ++ B)) P j ++ cx l ((g :: A) ++ B) = (fr l (mo l (g :: A)) P j ++ cx l (g :: A)) ++ R
      rw [e, List.append_assoc]; rfl

/-! ## Rows -/
/-- All points of the lowest row have kind at least `k`. -/
def Hi (k : ℕ) : F → Prop | nil => True | pt S j _ => k ≤ j ∧ Hi k S
theorem Hi.mono {k k' X} (h : k' ≤ k) (hX : Hi k X) : Hi k' X := by
  induction X with
  | nil => trivial
  | pt S j X ih _ => exact ⟨h.trans hX.1, ih hX.2⟩
/-- In each row the kinds do not rise. -/
def Ok : F → Prop | nil => True | pt S k X => Ok S ∧ Hi k S ∧ Ok X
theorem ok_plug {C X} : Ok (plug C X) ↔ (∀ f ∈ C, Ok f.1 ∧ Hi f.2 f.1) ∧ Ok X := by
  induction C generalizing X with
  | nil => simp [plug]
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    simp only [plug, ih, Ok, List.mem_cons, forall_eq_or_imp]
    tauto
theorem ok_step {O w v} (hs : Ok w) (h : Step O w v) : Ok v := by
  cases h with
  | top => exact hs.1
  | zero P j B S k =>
    obtain ⟨c, h⟩ := ok_plug.1 hs
    refine ok_plug.2 ⟨fun f hf => c f (by simp [hf]), ?_⟩
    have cP := c (P, j) (by simp)
    have o : ∀ k, Hi j (rep P j S k) := fun k => by
      induction k with
      | zero => exact ⟨le_rfl, cP.2⟩
      | succ k ih => exact ⟨le_rfl, ih⟩
    induction k with
    | zero => exact ⟨cP.1, cP.2, h.1⟩
    | succ k ih => exact ⟨ih, o k, h.1⟩
  | go A B S i k _ =>
    obtain ⟨c, h⟩ := ok_plug.1 hs
    refine ok_plug.2 ⟨c, ?_⟩
    induction k with
    | zero => exact h.1
    | succ k ih => exact ⟨h.1, h.2.1.mono (Nat.le_succ i), ok_plug.2 ⟨fun f hf => c f (by simp [hf]), ih⟩⟩
theorem hi_plug {k A X} (hA : ∀ f ∈ A, k ≤ f.2 ∧ Hi k f.1) (h : Hi k X) : Hi k (plug A X) := by
  induction A generalizing X with
  | nil => exact h
  | cons f A ih => exact ih (fun g hg => hA g (by simp [hg])) (hA f (by simp))

theorem emb_up {o X Y} (h : Emb o X Y) : ∀ {q}, o = some q → Emb (some 0) X Y := by
  induction h with
  | nil => intro q h; cases h
  | pt => intro q h; cases h
  | ins => intro q h; cases h
  | of q h => exact fun _ => .of _ h
  | wrap U _ _ ih => exact fun h => .wrap U (Nat.zero_le _) (ih rfl)
variable (l) in
/-- `n` points of kind `l + 1` with the contents `l(B)`. -/
def cop (B : F) : ℕ → F | 0 => nil | n + 1 => pt (cop B n) (l + 1) (pt nil l B)
theorem many (C B n) : plug ((nil, l) :: (nil, l + 1) :: C) (pt B 0 nil) ⟶* plug C (pt (cop l B n) 0 nil) := by
  have e : ∀ n, rep nil (l + 1) (pt nil l B) n = cop l B (n + 1) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [rep, ih]; rfl
  refine (dup1 nil l ((nil, l + 1) :: C) B).trans ((ReflTransGen.single (.zero nil (l + 1) C (pt nil l B) n)).trans ?_)
  rw [e]; exact (era' _ _ _ _).trans (low _ _ (Nat.zero_le _))
theorem fst0 {S k X B} (h : Emb none (pt S k X) B) : Emb none S B := RoadFootOne.fst0 h
theorem fstl {S k X B} (h : Emb (some l) (pt S k X) B) : Emb (some l) S B := by
  generalize e : pt S k X = W at h
  generalize ho : (some l : Option ℕ) = o at h
  induction h with
  | nil => cases ho
  | pt => cases ho
  | ins => cases ho
  | of q h => cases ho; cases e; exact .of _ (fst0 h)
  | wrap U hq _ ih => cases ho; exact .wrap U hq (ih e rfl)
/-- Contents of a point of kind `l + 1` are bounded by copies of `l(B)`, if `B` bounds them as contents of the ground. -/
theorem inn {B} (Y) (hY : Hi (l + 1) Y) (h : Emb (some l) (c l Y true) B) : Emb none (c l Y false) (cop l B (len Y)) := by
  induction Y with
  | nil => exact .nil
  | pt S j X ih _ =>
    have h' := h
    rw [c_pt, fr_lo (.inl rfl)] at h'
    rw [c_pt, fr_hi hY.1]
    refine .pt (ih hY.2 (fstl h')) le_rfl (.of _ (.pt .nil le_rfl ?_))
    exact h'

/-! ## The calls -/
theorem rem_at (C P k X) : TransGen T (plug C (pt P k X)) (plug C P) := TransGen.trans_right (era' _ _ _ _) (.single (rem _ _ _))
/-- A leaf of kind `n + 1` with frames `A` of at least its kind, and what follows. -/
theorem shoot (A R : Ctx) (S n X k) (hA : ∀ f ∈ A, n + 1 ≤ f.2) : ∃ A2 B2, R = A2 ++ B2 ∧ (∀ f ∈ A2, n + 1 ≤ f.2) ∧
    TransGen T (plug (A ++ R) (pt S (n + 1) X)) (plug (A ++ R) (it S n (A ++ A2) k)) := by
  obtain ⟨A2, B2, rfl, h⟩ := ex_max Set.univ (n + 1) R
  refine ⟨A2, B2, rfl, (h.2 trivial).1, TransGen.trans_right (era' _ _ _ _) (.single ?_)⟩
  rw [← List.append_assoc]
  refine .go (A ++ A2) B2 S n k ⟨fun h => absurd trivial h, fun _ => ⟨fun f hf => ?_, (h.2 trivial).2⟩⟩
  exact (List.mem_append.1 hf).elim (hA f) ((h.2 trivial).1 f)
/-- A row and the frames of its way in the code. -/
theorem way_emb {n A A2 Z Z'} (hA2 : ∀ f ∈ A2, n ≤ f.2) (h : Emb none (c l Z (mo l A)) Z') :
    Emb (some n) (c l (plug A Z) true) (plug (cx l A ++ A2) Z') := by
  rw [c_plug, plug_app]; exact wrapAll A2 hA2 (.of _ (congN _ h))
theorem cx_hi {n A} (hA : ∀ f ∈ A, l + 1 < f.2 ∧ n ≤ tau l f.2) : (∀ f ∈ cx l A, n ≤ f.2) ∧ mo l A = true := by
  induction A with
  | nil => exact ⟨by simp [cx], rfl⟩
  | cons f A ih =>
    obtain ⟨P, j⟩ := f
    obtain ⟨h1, h2⟩ := ih fun f hf => hA f (by simp [hf])
    have hj := hA (P, j) (by simp)
    refine ⟨?_, ty_ne (by simp only at hj; omega)⟩
    rw [cx, h2, fr_lo (.inl rfl)]
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · rw [List.mem_singleton.1 hg]; exact hj.2
    · exact h1 g hg

/-- The copies in the code are at least the codes of the copies. -/
theorem it_emb {S n n' A A2} (hn : ∀ X, c l (pt S n X) (mo l A) = pt (c l S (mo l A)) n' (c l X true)) (hA2 : ∀ f ∈ A2, n' ≤ f.2) (k) :
    Emb none (c l (it S n A k) (mo l A)) (it (c l S (mo l A)) n' (cx l A ++ A2) k) := by
  induction k with
  | zero => exact rl _
  | succ k ih => rw [it, hn, it]; exact .pt (rl _) le_rfl (way_emb hA2 ih)
/-- The leaf of kind `l + 2`, which becomes a leaf of kind `l + 1`, makes points of kind `l + 1`. -/
theorem climb2 {σ : F} {A1 : Ctx} (Y : ℕ → F) (hH : ∀ k, Hi (l + 1) (Y k)) (h0 : ∀ X, Emb (some l) (c l (Y 0) true) (plug A1 (pt σ (l + 1) X)))
    (h : ∀ k X, Emb none (c l (Y k) false) X → Emb (some l) (c l (Y (k + 1)) true) (plug A1 (pt σ (l + 1) X))) :
    ∀ k D, ∃ B, (plug ((nil, l + 1) :: (σ, l + 1) :: A1 ++ D) (it nil l ((nil, l + 1) :: (σ, l + 1) :: A1) (k + 1)) ⟶* plug D (pt B 0 nil)) ∧
      Emb (some l) (c l (Y k) true) B := by
  intro k
  induction k with
  | zero =>
    intro D
    refine ⟨plug A1 (pt σ (l + 1) (pt nil (l + 1) nil)), ?_, h0 _⟩
    refine ((era' ((nil, l + 1) :: (σ, l + 1) :: A1 ++ D) nil l _).trans (low _ _ (Nat.zero_le _))).trans
      ((dup1 nil (l + 1) ((σ, l + 1) :: A1 ++ D) nil).trans ?_)
    exact (dup1 σ (l + 1) (A1 ++ D) _).trans (through A1 D _)
  | succ k ih =>
    intro D
    obtain ⟨B, r, e⟩ := ih ((nil, l) :: ((nil, l + 1) :: (σ, l + 1) :: A1 ++ D))
    refine ⟨plug A1 (pt σ (l + 1) (cop l B (len (Y k)))), ?_, h k _ (inn _ (hH k) e)⟩
    rw [plug_app] at r
    refine ReflTransGen.trans r ((many ((σ, l + 1) :: A1 ++ D) B (len (Y k))).trans ?_)
    exact (dup1 σ (l + 1) (A1 ++ D) _).trans (through A1 D _)

/-- **The code answers each call.** -/
theorem code_sim {m : ℕ → ℕ∞} (h1 : m (l + 1) = 1) (h2 : ∀ i, 0 < i → i ≤ l → m i = ⊤) {w v} (hw : Ok w) (h : Step (Bd m) w v) :
    ∃ u, TransGen T (c l w true) u ∧ Emb (some 0) (c l v true) u := by
  cases h with
  | top => exact ⟨c l v true, rem_at [] _ _ _, .of _ (rl _)⟩
  | zero P j B S k =>
    have e0 : c l (pt S 0 nil) (ty l j) = pt (c l S (ty l j)) 0 (pi l) := by
      rw [c_pt, fr_lo (.inr (Nat.succ_pos l)), tau_lo (Nat.zero_le _), ty_ne (k := 0) (by omega)]; rfl
    have e1 : mo l ((P, j) :: B) = ty l j := rfl
    rw [c_plug, c_plug, e1, e0, cx]
    by_cases q : mo l B = true ∨ j < l + 1
    · rw [fr_lo q]
      have : ∀ k, c l (rep P j S k) (mo l B) = rep (c l P (mo l B)) (tau l j) (c l S (ty l j)) k := fun k => by
        induction k with
        | zero => rw [rep, c_pt, fr_lo q]; rfl
        | succ k ih => rw [rep, c_pt, fr_lo q, ih]; rfl
      rw [this]
      exact ⟨_, TransGen.trans_right (era' _ _ _ _) (.single (.zero _ _ _ _ k)), .of _ (rl _)⟩
    · have hb : mo l B = false := by simpa using fun h => q (.inl h)
      have hj : l + 1 ≤ j := by omega
      rw [hb, fr_hi hj]
      have hr : ∀ k, c l (rep P j S k) true = rep (c l P true) (tau l j) (c l S (ty l j)) k := fun k => by
        induction k with
        | zero => rw [rep, c_pt, fr_lo (.inl rfl)]; rfl
        | succ k ih => rw [rep, c_pt, fr_lo (.inl rfl), ih]; rfl
      let V := rep (c l P true) (tau l j) (c l S (ty l j)) k
      have grow : ∀ q ≤ k, Emb none (rep (c l P true) (tau l j) (c l S (ty l j)) q) V := by
        intro q hq
        change Emb none _ (rep (c l P true) (tau l j) (c l S (ty l j)) k)
        clear e0
        induction k with
        | zero => rw [Nat.le_zero.1 hq]; exact rl _
        | succ k ih =>
          rcases Nat.lt_or_ge k q with h | h
          · rw [show q = k + 1 by omega]; exact rl _
          · exact .ins _ _ (ih h)
      have all : ∀ q ≤ k, Emb none (c l (rep P j S q) false) (rep (c l P false) (l + 1) (pt nil l V) q) := by
        intro q
        induction q with
        | zero =>
          intro h
          have : c l (rep P j S 0) false = pt (c l P false) (l + 1) (pt nil l (rep (c l P true) (tau l j) (c l S (ty l j)) 0)) := by
            rw [rep, c_pt, fr_hi hj]; rfl
          rw [this]; exact .pt (rl _) le_rfl (.of _ (.pt .nil le_rfl (.of _ (grow 0 h))))
        | succ q ih =>
          intro h
          have : c l (rep P j S (q + 1)) false = pt (c l (rep P j S q) false) (l + 1)
              (pt nil l (rep (c l P true) (tau l j) (c l S (ty l j)) (q + 1))) := by
            rw [rep, c_pt, fr_hi hj, hr]; rfl
          rw [this]
          exact .pt (ih (by omega)) le_rfl (.of _ (.pt .nil le_rfl (.of _ (grow _ h))))
      refine ⟨plug (cx l B) (rep (c l P false) (l + 1) (pt nil l V) k), ?_, cong _ 0 (all k le_rfl)⟩
      refine TransGen.trans_right (era' _ _ _ _) ?_
      refine TransGen.head' (.zero (c l P true) (tau l j) ((nil, l) :: (c l P false, l + 1) :: cx l B) (c l S (ty l j)) (k + 1)) ?_
      refine (era' ((nil, l) :: (c l P false, l + 1) :: cx l B) V _ _).trans ((low _ _ (Nat.zero_le _)).trans ?_)
      exact (dup1 nil l ((c l P false, l + 1) :: cx l B) V).tail (.zero _ _ _ _ k)
  | go A B S i k h =>
    obtain ⟨hc, hS⟩ := ok_plug.1 hw
    rw [c_plug, c_plug, c_pt]
    rcases lt_trichotomy i l with hi | rfl | hi
    · -- a kind below `l + 1`, without a bound
      have hB : mo l B = true := by
        cases B with
        | nil => rfl
        | cons f B =>
          refine ty_ne fun q => ?_
          have := h.2.2 f B rfl (by omega)
          rw [h2 (i + 1) (Nat.succ_pos i) hi] at this
          exact absurd this (ENat.coe_ne_top _)
      have hwall : ∀ f B', cx l B = f :: B' → f.2 < i + 1 := by
        intro f B' e
        cases B with
        | nil => cases e
        | cons g B =>
          have hg : g.2 < i + 1 := by
            by_contra q
            have := h.2.2 g B rfl (by omega)
            rw [h2 (i + 1) (Nat.succ_pos i) hi] at this
            exact absurd this (ENat.coe_ne_top _)
          obtain ⟨P, j⟩ := g
          simp only at hg
          rw [cx, fr_lo (.inr (by omega)), tau_lo (by omega)] at e
          cases e; exact hg
      have hs : mo l (A ++ B) = mo l A ∧ cx l (A ++ B) = cx l A ++ cx l B := by
        clear h hc hw
        induction A with
        | nil => exact ⟨hB, rfl⟩
        | cons f A ih =>
          obtain ⟨P, j⟩ := f
          refine ⟨rfl, ?_⟩
          change fr l (mo l (A ++ B)) P j ++ cx l (A ++ B) = (fr l (mo l A) P j ++ cx l A) ++ cx l B
          rw [ih.1, ih.2, List.append_assoc]
      have hA : ∀ f ∈ cx l A, i + 1 ≤ f.2 := by
        have h' := h.1
        clear hs hwall hc hw h
        induction A with
        | nil => simp [cx]
        | cons f A ih =>
          obtain ⟨P, j⟩ := f
          have hj : i + 1 ≤ j := h' (P, j) (by simp)
          intro g hg
          rcases List.mem_append.1 (show g ∈ fr l (mo l A) P j ++ cx l A from hg) with hg | hg
          · have ht : i + 1 ≤ tau l j := by unfold tau; split <;> omega
            unfold fr at hg
            split at hg <;> simp at hg
            · rw [hg]; exact ht
            · rcases hg with rfl | rfl | rfl
              · exact ht
              · exact hi
              · exact Nat.succ_le_succ hi.le
          · exact ih (fun f hf => h' f (by simp [hf])) g hg
      rw [hs.1, hs.2, fr_lo (.inr (by omega)), tau_lo (by omega), ty_ne (by omega)]
      refine ⟨_, TransGen.trans_right (era' _ _ _ _) (.single (.go (cx l A) (cx l B) (c l S (mo l A)) i k
        ⟨fun h => absurd trivial h, fun _ => ⟨hA, hwall⟩⟩)), cong _ 0 ?_⟩
      have : c l (it S i A k) (mo l A) = it (c l S (mo l A)) i (cx l A) k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [it, c_pt, fr_lo (.inr (by omega)), tau_lo (by omega), ty_ne (by omega), c_plug, ih]; rfl
      rw [this]; exact rl _
    · -- the kind with bound 1
      have hlen : A.length ≤ 1 := by have := h.2.1; rw [h1] at this; exact_mod_cast this
      have hs : mo i (A ++ B) = mo i A ∧ (∃ R, cx i (A ++ B) = cx i A ++ R) ∧ ∀ f ∈ cx i A, i + 1 ≤ f.2 := by
        rcases A with _ | ⟨⟨P, e⟩, A⟩
        · refine ⟨?_, ⟨_, rfl⟩, by simp [cx]⟩
          cases B with
          | nil => rfl
          | cons f B =>
            refine ty_ne fun q => ?_
            have := h.2.2 f B rfl (by omega)
            rw [h1] at this; simp at this
        · obtain rfl : A = [] := by simpa using hlen
          obtain ⟨a, b⟩ := split (l := i) [(P, e)] B (by simp) (.inl h.1)
          refine ⟨a, b, ?_⟩
          have he : i + 1 ≤ e := h.1 (P, e) (by simp)
          intro f hf
          rw [cx, show mo i [] = true from rfl, fr_lo (.inl rfl)] at hf
          simp [cx] at hf
          rw [hf]; exact tau_ge' he
      obtain ⟨hm, ⟨R, hR⟩, hA⟩ := hs
      have hf : ∃ X, plug (fr i (mo i A) S (i + 1)) (c i nil (ty i (i + 1))) = pt (c i S (mo i A)) (i + 1) X := by
        cases mo i A with
        | true => rw [fr_lo (.inl rfl), tau_lo le_rfl]; exact ⟨_, rfl⟩
        | false => rw [fr_hi le_rfl]; exact ⟨_, rfl⟩
      obtain ⟨X, hX⟩ := hf
      rw [hm, hR, hX]
      obtain ⟨A2, B2, rfl, hA2, r⟩ := shoot (cx i A) R (c i S (mo i A)) i X k hA
      refine ⟨_, r, cong _ 0 (it_emb (fun X => ?_) (fun f hf => (Nat.le_succ i).trans (hA2 f hf)) k)⟩
      rw [c_pt, fr_lo (.inr (Nat.lt_succ_self i)), tau_lo (Nat.le_succ i), ty_ne (Nat.lt_succ_self i).ne]; rfl
    · -- greater kinds
      obtain ⟨hA, hmA⟩ := cx_hi (l := l) (n := i) (A := A) fun f hf => by
        have := h.1 f hf
        exact ⟨by omega, by rw [tau_hi (by omega)]; omega⟩
      have hs : ∃ R, (∀ j, l + 1 ≤ j → ∀ Y, plug (cx l (A ++ B)) (plug (fr l (mo l (A ++ B)) S j) Y) =
          plug (cx l A ++ R) (pt (c l S true) (tau l j) Y)) ∧
          (plug (cx l A ++ R) (c l S true) ⟶* plug (cx l (A ++ B)) (c l S (mo l (A ++ B)))) := by
        by_cases q : A = []
        · subst q
          rw [List.nil_append]
          cases mo l B with
          | true => exact ⟨cx l B, fun j _ Y => by rw [fr_lo (.inl rfl)]; rfl, .refl⟩
          | false =>
            refine ⟨(nil, l) :: (c l S false, l + 1) :: cx l B, fun j hj Y => by rw [fr_hi hj]; rfl, ?_⟩
            exact eraS (cx l B) _ _ _
        · obtain ⟨a, R, b⟩ := split (l := l) A B q (.inl fun f hf => by have := h.1 f hf; omega)
          rw [a, hmA, b]
          exact ⟨R, fun j _ Y => by rw [fr_lo (.inl rfl)]; rfl, .refl⟩
      obtain ⟨R, hR, hR0⟩ := hs
      rw [hR (i + 1) (by omega)]
      cases k with
      | zero => exact ⟨_, TransGen.trans_left (rem_at _ _ _ _) hR0, .of _ (rl _)⟩
      | succ k =>
        rw [it, c_pt, hR i (by omega)]
        rcases Nat.lt_or_ge (l + 1) i with q | q
        · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
          have t1 : tau l (n + 1 + 1) = n + 1 := tau_hi (by omega)
          have t2 : tau l (n + 1) = n := tau_hi (by omega)
          rw [t1, t2, ty_ne (k := n + 1) (by omega)]
          obtain ⟨A2, B2, rfl, hA2, r⟩ := shoot (cx l A) R (c l S true) n (c l nil (ty l (n + 1 + 1))) (k + 1) hA
          refine ⟨_, r, cong _ 0 (.pt (rl _) le_rfl (way_emb (fun f hf => (Nat.le_succ n).trans (hA2 f hf)) ?_))⟩
          have := it_emb (l := l) (S := S) (n := n + 1) (n' := n) (A := A) (A2 := A2) (fun X => by
            rw [hmA, c_pt, fr_lo (.inl rfl), t2, ty_ne (k := n + 1) (by omega)]; rfl) (fun f hf => (Nat.le_succ n).trans (hA2 f hf)) k
          rw [hmA] at this ⊢; exact this
        · obtain rfl : i = l + 1 := by omega
          have t1 : tau l (l + 1 + 1) = l + 1 := tau_hi (by omega)
          rw [t1, tau_lo le_rfl, ty_eq, ty_ne (k := l + 1 + 1) (by omega)]
          have hA' : ∀ f ∈ (nil, l + 1) :: (c l S true, l + 1) :: cx l A, l + 1 ≤ f.2 := by
            intro f hf
            rcases List.mem_cons.1 hf with rfl | hf
            · exact le_rfl
            rcases List.mem_cons.1 hf with rfl | hf
            · exact le_rfl
            · exact hA f hf
          obtain ⟨A2, B2, rfl, hA2, r⟩ := shoot ((nil, l + 1) :: (c l S true, l + 1) :: cx l A) R nil l nil (k + 2) hA'
          have hA2' : ∀ f ∈ A2, l ≤ f.2 := fun f hf => (Nat.le_succ l).trans (hA2 f hf)
          have hH : ∀ k, Hi (l + 1) (plug A (it S (l + 1) A k)) := fun k => by
            refine hi_plug (fun f hf => ?_) ?_
            · have := h.1 f hf
              exact ⟨by omega, (hc f (by simp [hf])).2.mono (by omega)⟩
            · have := hS.2.1.mono (Nat.le_succ (l + 1))
              cases k with
              | zero => exact this
              | succ k => exact ⟨le_rfl, this⟩
          obtain ⟨Bk, r', e⟩ := climb2 (l := l) (σ := c l S true) (A1 := cx l A ++ A2) (fun k => plug A (it S (l + 1) A k)) hH
            (fun X => way_emb hA2' (by rw [hmA]; exact .ins _ _ (rl _)))
            (fun k X hX => way_emb hA2' (by
              rw [it, hmA, c_pt, fr_lo (.inl rfl), tau_lo le_rfl, ty_eq]; exact .pt (rl _) le_rfl (.of _ hX)))
            k ((nil, l) :: (nil, l + 1) :: (c l S true, l + 1) :: (cx l A ++ A2) ++ B2)
          refine ⟨plug (cx l A ++ (A2 ++ B2)) (pt (c l S true) (l + 1) (cop l Bk (len (plug A (it S (l + 1) A k))))), ?_,
            cong _ 0 (.pt (rl _) le_rfl (.of _ (inn _ (hH k) e)))⟩
          have e1 : ∀ X, plug ((nil, l + 1) :: (c l S true, l + 1) :: cx l A ++ (A2 ++ B2)) X =
              plug ((nil, l + 1) :: (c l S true, l + 1) :: (cx l A ++ A2) ++ B2) X := fun X => by simp
          have e2 : ∀ X, plug (cx l A ++ (A2 ++ B2)) (pt (c l S true) (l + 1) X) =
              plug ((c l S true, l + 1) :: (cx l A ++ A2) ++ B2) X := fun X => by
            rw [← List.append_assoc]; rfl
          rw [e1, e1, it] at r
          rw [show (nil, l + 1) :: (c l S true, l + 1) :: cx l A ++ A2 = (nil, l + 1) :: (c l S true, l + 1) :: (cx l A ++ A2) by simp] at r
          have r2 : TransGen T (plug ((nil, l + 1) :: (c l S true, l + 1) :: (cx l A ++ A2) ++ B2) (pt nil (l + 1) nil))
              (plug ((c l S true, l + 1) :: (cx l A ++ A2) ++ B2) (pt (cop l Bk (len (plug A (it S (l + 1) A k)))) 0 nil)) := by
            refine TransGen.trans_left r (ReflTransGen.trans ?_ (many ((c l S true, l + 1) :: (cx l A ++ A2) ++ B2) Bk _))
            have e3 := plug_app ((nil, l + 1) :: (c l S true, l + 1) :: (cx l A ++ A2))
              ((nil, l) :: (nil, l + 1) :: (c l S true, l + 1) :: (cx l A ++ A2) ++ B2)
              (it nil l ((nil, l + 1) :: (c l S true, l + 1) :: (cx l A ++ A2)) (k + 1))
            exact (e3 ▸ r' : _)
          have r3 := r2.tail (rem _ _ 0)
          rw [e2, e2]
          exact r3

/-! ## Ranks -/
section ranks
open RoadFootTwoAll RoadFootReachCount RoadFootSwallow
variable {m : ℕ → ℕ∞}
theorem code_rank (h1 : m (l + 1) = 1) (h2 : ∀ i, 0 < i → i ≤ l → m i = ⊤) {w} (hw : Ok w) : (ends_bd m w).rank ≤ rk (c l w true) := by
  induction o : rk (c l w true) using WellFoundedLT.induction generalizing w with
  | _ o ih =>
    subst o
    refine RoadFootOne.rank_up _ fun v s => ?_
    obtain ⟨u, t, e⟩ := code_sim h1 h2 hw s
    have := (rk_emb e).trans_lt (rk_lt t)
    exact (ih _ this (ok_step hw s) rfl).trans_lt this
/-- `n` points of kind `K` with the contents `E`. -/
def rw' (K : ℕ) (E : F) : ℕ → F | 0 => nil | n + 1 => pt (rw' K E n) K E
def Gk (K L : ℕ) : ℕ → F | 0 => nil | d + 1 => rw' K (Gk K L d) (L + 1)
theorem rw_emb {K E n n'} (h : n ≤ n') : Emb none (rw' K E n) (rw' K E n') := by
  induction n' with
  | zero => rw [Nat.le_zero.1 h]; exact rl _
  | succ n' ih =>
    rcases Nat.lt_or_ge n' n with q | q
    · rw [show n = n' + 1 by omega]; exact rl _
    · exact .ins _ _ (ih q)
theorem under {K} (W) (hW : Kd K W) : ∃ N, ∀ L ≥ N, ∀ d ≥ N, ∀ n ≥ N, Emb none W (rw' K (Gk K L d) n) := by
  induction W with
  | nil => exact ⟨0, fun _ _ _ _ _ _ => .bot _⟩
  | pt S j X i1 i2 =>
    obtain ⟨N1, a⟩ := i1 hW.1
    obtain ⟨N2, b⟩ := i2 hW.2.2
    refine ⟨N1 + N2 + 1, fun L hL d hd n hn => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact .pt (a L (by omega) _ (by omega) n (by omega)) hW.2.1 (.of _ (b L (by omega) d (by omega) (L + 1) (by omega)))
theorem tower (K L d) : ∀ C, plug C (it nil K [] (d + 1)) ⟶* plug C (pt (Gk K L d) 0 nil) := by
  induction d with
  | zero => exact fun C => low C nil (Nat.zero_le K)
  | succ d ih =>
    intro C
    have e : ∀ n, rep nil K (Gk K L d) n = rw' K (Gk K L d) (n + 1) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [rep, ih]; rfl
    refine (ih ((nil, K) :: C)).trans ((ReflTransGen.single (.zero nil K C (Gk K L d) (L + 1))).trans ?_)
    rw [e]; exact (era' _ _ _ _).trans (low _ _ (Nat.zero_le _))
/-- Every forest with kinds at most `K` has a smaller rank than the word 0 (K + 2). -/
theorem below_start {K W} (hW : Kd K W) : rk W < rk (start K) := by
  obtain ⟨N, h⟩ := under W hW
  have a : Emb none W (Gk K N (N + 1)) := (h N le_rfl N le_rfl (N + 1) (Nat.le_succ N))
  have b : rk W ≤ rk (pt nil 0 (Gk K N (N + 1))) := rk_emb (.wrap nil le_rfl (.of _ a))
  refine b.trans_lt (rk_lt ?_)
  have g : Max Set.univ (K + 1) [] [(nil, 0)] :=
    ⟨fun h => absurd trivial h, fun _ => ⟨by simp, by intro f B' e; cases e; simp⟩⟩
  have t0 : Step (Max Set.univ) (start K) (plug [(nil, 0)] (it nil K [] (N + 1 + 1))) := .go [] [(nil, 0)] nil K (N + 1 + 1) g
  exact TransGen.head' t0 ((tower K N (N + 1) [(nil, 0)]).tail (rem [(nil, 0)] _ 0))

/-- From below: the number of kinds with a bound of at least 2, whatever the others do. -/
theorem lower {I : Set ℕ} (hI : ∀ i ∈ I, 2 ≤ m i) (t) : (ends (start (lv I t))).rank ≤ (ends_bd m (start t)).rank := by
  classical
  let u : ℕ → ℕ∞ := fun i => if i ∈ I then ⊤ else 0
  have e : Bd u = RoadFootReachMono.Max I := by
    ext i A B
    exact bd_max (fun i q => if_neg q) (fun i q => if_pos q) i A B
  have H := start_ge (I := I) (m := m) hI t (ends_bd m (start t))
  rw [← e] at H
  obtain ⟨_, l⟩ := H
  refine le_trans (RoadFootOne.rank_up _ fun v s => ?_) l
  obtain ⟨k, rfl⟩ := start_step s rfl
  have b0 : Bd u (t + 1) [] [(nil, 0)] := ⟨by simp, by simp, fun f B' e k => by cases e; simp at k⟩
  have s0 : Step (Bd u) (start t) (pt nil 0 (it nil t [] k)) := .go [] [(nil, 0)] nil t k b0
  obtain ⟨y, l⟩ := rank_trans (ends_bd u (start t)) (.single s0)
  obtain ⟨x, l'⟩ := lm_rank (I := I) (ex_bd u) (fun i hi A B h => by rw [e] at h; exact h) y
  have e : lm I (pt nil 0 (it nil t [] k)) = pt nil 0 (it nil (lv I t) [] k) := by
    have : ∀ k, lm I (it nil t [] k) = it nil (lv I t) [] k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [it, it, lm, RoadFootReachMono.plug, ih]; rfl
    rw [lm, this]; rfl
  revert x
  rw [e]
  exact fun x l' => l'.trans_lt l

theorem kd_code {t} (ht : l + 2 ≤ t) (w) (hw : Kd t w) : ∀ b, Kd (t - 1) (c l w b) := by
  induction w with
  | nil =>
    intro b
    cases b with
    | false => trivial
    | true => exact ⟨trivial, by omega, trivial, by omega, trivial⟩
  | pt S j X i1 i2 =>
    intro b
    have hj : tau l j ≤ t - 1 := by have := hw.2.1; unfold tau; split <;> omega
    simp only [c]
    split
    · exact ⟨i1 hw.1 b, hj, i2 hw.2.2 _⟩
    · exact ⟨i1 hw.1 _, by omega, trivial, by omega, i1 hw.1 _, hj, i2 hw.2.2 _⟩
theorem ok_it {t} (k) : Ok (it nil t [] k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨trivial, trivial, ih⟩
/-- **One kind with bound 1 between kinds without a bound does not count.** The bounds of the kinds above it may also be finite, from
2 on. The kinds are 1, …, t, and kind `t` is above it. -/
theorem between {t} (ht : l + 2 ≤ t) (h1 : m (l + 1) = 1) (h2 : ∀ i, 0 < i → i ≤ l → m i = ⊤) (h3 : ∀ i, l + 1 < i → i ≤ t → 2 ≤ m i) :
    (ends_bd m (start t)).rank = (ends (start (t - 1))).rank := by
  apply le_antisymm
  · refine RoadFootOne.rank_up _ fun v s => ?_
    obtain ⟨k, rfl⟩ := RoadFootOne.first s rfl
    refine (code_rank h1 h2 (w := pt nil 0 (it nil t [] k)) ⟨trivial, trivial, ok_it k⟩).trans_lt (below_start ?_)
    exact kd_code ht (pt nil 0 (it nil t [] k)) ⟨trivial, Nat.zero_le _, kd_it k⟩ true
  · let I : Set ℕ := {i | 0 < i ∧ i ≤ t ∧ i ≠ l + 1}
    have hI : ∀ i ∈ I, 2 ≤ m i := by
      rintro i ⟨a, b, d⟩
      rcases Nat.lt_or_ge (l + 1) i with q | q
      · exact h3 i q b
      · rw [h2 i a (by omega)]; exact le_top
    have e : ∀ k ≤ t, lv I k = tau l k - if k = l + 1 then 1 else 0 := by
      intro k
      induction k with
      | zero => intro _; simp [lv, tau]
      | succ k ih =>
        intro hk
        by_cases q : k = l
        · subst q
          rw [lv_out I (fun h => h.2.2 rfl), ih (by omega)]
          simp [tau]
        · rw [lv_in I ⟨Nat.succ_pos k, hk, by omega⟩, ih (by omega), if_neg (by omega : ¬ k + 1 = l + 1)]
          unfold tau; split_ifs <;> omega
    have := lower hI t
    rwa [e t le_rfl, if_neg (by omega), tau_hi (by omega)] at this
/-- **For words**, with the definitions of `RoadFootWords`: no limit for the jumps 2, …, l + 1, limit 1 for the jump l + 2, and at least 2
or none for the jumps from l + 3 to t + 1. Then 0 (t + 2) has the rank that 0 (t + 1) has without any limit. -/
theorem between_words {m : ℕ → Option ℕ} {t} (ht : l + 2 ≤ t) (h1 : m (l + 2) = some 1) (h2 : ∀ j, 2 ≤ j → j ≤ l + 1 → m j = none)
    (h3 : ∀ j, l + 2 < j → j ≤ t + 1 → ∀ b, m j = some b → 2 ≤ b) :
    (RoadFootWords.ends m (N := t + 2) (by omega)).rank = (RoadFootWords.ends (fun _ => none) (N := t - 1 + 2) (by omega)).rank := by
  rw [RoadFootWords.rank_start m t, RoadFootWords.rank_start _ (t - 1),
    RoadFootOne.no_bound (m := RoadFootWords.bound fun _ => none) (fun i => rfl)]
  refine between ht ?_ (fun i h0 hi => ?_) (fun i h0 hi => ?_)
  · change (m (l + 2)).elim ⊤ _ = 1
    rw [h1]; rfl
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    change (m (i + 2)).elim ⊤ _ = ⊤
    rw [h2 (i + 2) (by omega) (by omega)]; rfl
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    change 2 ≤ (m (i + 2)).elim ⊤ _
    cases h : m (i + 2) with
    | none => exact le_top
    | some b => exact (show ((2 : ℕ) : ℕ∞) ≤ (b : ℕ∞) from Nat.cast_le.2 (h3 (i + 2) (by omega) (by omega) b h))
/-- The smallest case: jumps 2 and 4 without a limit, jump 3 with the limit 1. The word 0 5 has the rank of 0 4 without any limit. -/
theorem none_one_none : (RoadFootWords.ends (fun j => if j = 3 then some 1 else none) (N := 5) (by omega)).rank =
    (RoadFootWords.ends (fun _ => none) (N := 4) (by omega)).rank :=
  between_words (l := 1) (t := 3) (by omega) (by simp) (fun j _ _ => if_neg (by omega)) (fun j _ _ b h => by
    rw [if_neg (by omega)] at h; cases h)
end ranks
end LogicUnity.CrossRepo.RoadFootBetween
