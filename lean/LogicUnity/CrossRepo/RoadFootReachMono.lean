import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic

/-!
# Less reach, no greater rank

A general system, one row of letters, changed at the end only, written as ordered forests. The last leaf of kind `i + 1` goes down
over points of at least its kind and is replaced by raised copies of what it passed, with a point of kind `i` in its place; a leaf
of kind 0 copies its parent. How far a leaf goes is a rule of its own (`Ok`).

* `Emb`: an order between forests: kinds may grow, points may be inserted, and all contents of a point of kind `q` may be lifted
  above a new point of kind at least `q`.
* `sim`: in that order each call with a freely chosen stopping place is answered by calls with greatest reach.
* `rank_mono`, `rank_free`, `less_reach`: so greatest reach has the greatest rank, and free choice has the same rank.

Termination of the greater system is a hypothesis (`Acc`); it is not proved here.
-/

namespace LogicUnity.CrossRepo.RoadFootReachMono
open Relation

/-- Ordered forests: `pt S k X` is `S` and then a point of kind `k` (jump `k + 1`) with contents `X`. -/
inductive F | nil | pt (S : F) (k : ℕ) (X : F)
open F
/-- The points between a place and the bottom, the nearest first, each with what stands before it. -/
abbrev Ctx := List (F × ℕ)
def plug : Ctx → F → F | [], X => X | (P, k) :: C, X => plug C (pt P k X)
def it (S : F) (i : ℕ) (A : Ctx) : ℕ → F | 0 => S | n + 1 => pt S i (plug A (it S i A n))
def rep (P : F) (j : ℕ) (S : F) : ℕ → F | 0 => pt P j S | n + 1 => pt (rep P j S n) j S
theorem plug_app (A B : Ctx) (X : F) : plug (A ++ B) X = plug B (plug A X) := by
  induction A generalizing X with
  | nil => rfl
  | cons f A ih => exact ih _

/-- One call. A leaf of kind `i + 1` passes over the points `A` and stops there; `Ok (i + 1) A B` says whether it may, with `B` below.
The stopping place is the first point of `B`, or the bottom. A leaf of kind 0 copies its parent. -/
inductive Step (Ok : ℕ → Ctx → Ctx → Prop) : F → F → Prop
  | top (S) : Step Ok (pt S 0 nil) S
  | zero (P j B S k) : Step Ok (plug ((P, j) :: B) (pt S 0 nil)) (plug B (rep P j S k))
  | go (A B S i k) (h : Ok (i + 1) A B) : Step Ok (plug (A ++ B) (pt S (i + 1) nil)) (plug (A ++ B) (it S i A k))

/-- Free choice: leaves with a kind in `I` may stop wherever they like, over points of at least their kind; the others at the parent. -/
def Free (I : Set ℕ) (i : ℕ) (A _B : Ctx) : Prop := A = [] ∨ i ∈ I ∧ ∀ f ∈ A, i ≤ f.2
/-- Greatest reach: leaves with a kind in `I` go down to the first point of smaller kind. -/
def Max (I : Set ℕ) (i : ℕ) (A B : Ctx) : Prop :=
  (i ∉ I → A = []) ∧ (i ∈ I → (∀ f ∈ A, i ≤ f.2) ∧ ∀ f B', B = f :: B' → f.2 < i)
theorem max_free {I i A B} (h : Max I i A B) : Free I i A B := by
  by_cases q : i ∈ I
  · exact .inr ⟨q, (h.2 q).1⟩
  · exact .inl (h.1 q)
theorem ex_max (I i) (C : Ctx) : ∃ A B, C = A ++ B ∧ Max I i A B := by
  by_cases q : i ∈ I
  · induction C with
    | nil => exact ⟨[], [], rfl, fun h => absurd q h, fun _ => ⟨by simp, by simp⟩⟩
    | cons f C ih =>
      by_cases h : i ≤ f.2
      · obtain ⟨A, B, rfl, _, h2⟩ := ih
        refine ⟨f :: A, B, rfl, fun h => absurd q h, fun _ => ⟨?_, (h2 q).2⟩⟩
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact h
        · exact (h2 q).1 g hg
      · refine ⟨[], f :: C, rfl, fun h => absurd q h, fun _ => ⟨by simp, ?_⟩⟩
        intro g B' e; cases e; omega
  · exact ⟨[], C, rfl, fun _ => rfl, fun h => absurd h q⟩

section reduce
variable {Ok : ℕ → Ctx → Ctx → Prop} (ex : ∀ i C, ∃ A B, C = A ++ B ∧ Ok i A B)
local notation:50 a " ⟶* " b => ReflTransGen (Step Ok) a b
include ex
theorem rem' (C S i) : Step Ok (plug C (pt S i nil)) (plug C S) := by
  cases i with
  | zero =>
    cases C with
    | nil => exact .top S
    | cons f C => exact .zero f.1 f.2 C S 0
  | succ i => obtain ⟨A, B, rfl, h⟩ := ex (i + 1) C; exact .go A B S i 0 h
theorem erase (X) : ∀ C, plug C X ⟶* plug C nil := by
  induction X with
  | nil => exact fun _ => .refl
  | pt S k X ih1 ih2 => exact fun C => ((ih2 ((S, k) :: C)).tail (rem' ex C S k)).trans (ih1 C)
theorem erase' (C S k X) : plug C (pt S k X) ⟶* plug C (pt S k nil) := erase ex X ((S, k) :: C)
theorem lower (C S) {i k} (h : i ≤ k) : plug C (pt S k nil) ⟶* plug C (pt S i nil) := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.lt_or_ge k i with q | q
    · rw [show i = k + 1 by omega]
    · obtain ⟨A, B, rfl, h⟩ := ex (k + 1) C
      exact (ReflTransGen.single (.go A B S k 1 h)).trans ((erase' ex (A ++ B) S k _).trans (ih q))
end reduce
section
variable {I : Set ℕ}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Max I)) a b
theorem rem (C S i) : Step (Max I) (plug C (pt S i nil)) (plug C S) := rem' (ex_max I) C S i
theorem era (X C) : plug C X ⟶* plug C nil := erase (ex_max I) X C
theorem era' (C S k X) : plug C (pt S k X) ⟶* plug C (pt S k nil) := erase' (ex_max I) C S k X
theorem eraS (C S k X) : plug C (pt S k X) ⟶* plug C S := (era' C S k X).tail (rem C S k)
theorem low (C S) {i k} (h : i ≤ k) : plug C (pt S k nil) ⟶* plug C (pt S i nil) := lower (ex_max I) C S h
end

/-- `Emb none X X'`: `X'` comes from `X` by raising kinds and inserting points. `Emb (some q) X X'`, for contents of a point of kind
`q`: moreover all of it may stand above a new point of kind at least `q`, again and again. -/
inductive Emb : Option ℕ → F → F → Prop
  | nil : Emb none nil nil
  | pt {S S' k k' X X'} : Emb none S S' → k ≤ k' → Emb (some k) X X' → Emb none (pt S k X) (pt S' k' X')
  | ins {S S'} (k X) : Emb none S S' → Emb none S (pt S' k X)
  | of {X X'} (q) : Emb none X X' → Emb (some q) X X'
  | wrap {q p X X'} (T) : q ≤ p → Emb (some q) X X' → Emb (some q) X (pt T p X')
theorem Emb.refl (X) : Emb none X X := by
  induction X with
  | nil => exact .nil
  | pt S k X i j => exact .pt i le_rfl (.of _ j)
theorem Emb.bot (X) : Emb none F.nil X := by
  induction X with
  | nil => exact .nil
  | pt S k X i _ => exact .ins _ _ i

def ik : Ctx → ℕ | [] => 0 | (_, k) :: _ => k
inductive CE : Ctx → Ctx → Prop
  | nil : CE [] []
  | wrap {C C' p} (T) : CE C C' → ik C ≤ p → CE C ((T, p) :: C')
  | same {C C' P P' k k'} : CE C C' → Emb none P P' → k ≤ k' → CE ((P, k) :: C) ((P', k') :: C')
theorem plug_CE {C C'} (h : CE C C') : ∀ {Z Z'}, Emb (some (ik C)) Z Z' → Emb (some 0) (plug C Z) (plug C' Z') := by
  induction h with
  | nil => exact fun h => h
  | wrap T _ hp ih => exact fun h => ih (.wrap T hp h)
  | same _ hP hk ih => exact fun h => ih (.of _ (.pt hP hk h))

section sim
variable {I : Set ℕ}
local notation:50 a " ⟶* " b => ReflTransGen (Step (Max I)) a b
theorem pl {o W V} (h : Emb o W V) : ∀ {P k X C C'}, W = pt P k X → CE C C' → (o = none ∨ o = some (ik C)) →
    ∃ C'' P' k' X', (plug C' V ⟶* plug C'' (pt P' k' X')) ∧ CE C C'' ∧ Emb none P P' ∧ k ≤ k' ∧ Emb (some k) X X' := by
  induction h with
  | nil => intro _ _ _ _ _ h; cases h
  | pt h1 hk h2 => intro _ _ _ _ C' h c _; cases h; exact ⟨C', _, _, _, .refl, c, h1, hk, h2⟩
  | ins k X _ ih =>
    intro _ _ _ _ C' h c _
    obtain ⟨C'', P', k', X', r, rest⟩ := ih h c (.inl rfl)
    exact ⟨C'', P', k', X', (eraS _ _ _ _).trans r, rest⟩
  | of q _ ih => intro _ _ _ _ C' h c _; exact ih h c (.inl rfl)
  | wrap T hp _ ih =>
    intro _ _ _ _ C' h c o
    rcases o with o | o
    · cases o
    · refine ih h (C' := (T, _) :: C') (.wrap T c ?_) (.inr o)
      cases o; exact hp
theorem dec (C) : ∀ {Y W}, Emb (some 0) (plug C Y) W → ∃ C' Y', (W ⟶* plug C' Y') ∧ CE C C' ∧ Emb (some (ik C)) Y Y' := by
  induction C with
  | nil => exact fun {Y W} h => ⟨[], W, .refl, .nil, h⟩
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    intro Y W h
    obtain ⟨C', V, r, c, e⟩ := ih h
    obtain ⟨C'', P', k', X', r', c', eP, hk, eX⟩ := pl e rfl c (.inr rfl)
    exact ⟨(P', k') :: C'', X', r.trans r', .same c' eP hk, eX⟩

theorem rep_emb {P P' j j' S S'} (hP : Emb none P P') (hj : j ≤ j') (hS : Emb (some j) S S') (k) :
    Emb none (rep P j S k) (rep P' j' S' k) := by
  induction k with
  | zero => exact .pt hP hj hS
  | succ k ih => exact .pt ih hj hS
theorem sim_zero {C C'} (h : CE C C') : ∀ {P j B S S'} (k), C = (P, j) :: B → Emb (some j) S S' →
    ∃ v, TransGen (Step (Max I)) (plug C' (pt S' 0 nil)) v ∧ Emb (some 0) (plug B (rep P j S k)) v := by
  induction h with
  | nil => intro _ _ _ _ _ _ h; cases h
  | @wrap C C' p T c hp ih =>
    intro P j B S S' k h e
    subst h
    obtain ⟨v, r, e'⟩ := ih k rfl (.wrap T hp e)
    refine ⟨v, TransGen.trans_right ?_ r, e'⟩
    exact (ReflTransGen.single (.zero T p C' S' 1)).trans ((era' C' (pt T p S') p S').trans (low _ _ (Nat.zero_le _)))
  | @same C C' P P' k k' c hP hk ih =>
    intro _ _ _ S S' n h e
    cases h
    exact ⟨_, .single (.zero P' k' C' S' n), plug_CE c (.of _ (rep_emb hP hk e n))⟩

theorem reach {i C C'} (hi : i + 1 ∈ I) (h : CE C C') : ∀ {A B A' B'}, C = A ++ B → C' = A' ++ B' → (∀ f ∈ A, i + 1 ≤ f.2) →
    Max I (i + 1) A' B' → ∀ {Z Z'}, Emb (some (if A = [] then i else ik C)) Z Z' → Emb (some i) (plug A Z) (plug A' Z') := by
  induction h with
  | nil =>
    intro A B A' B' h h' _ _ Z Z' e
    obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 h.symm
    obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 h'.symm
    simpa [plug] using e
  | @wrap C C' p T c hp ih =>
    intro A B A' B' h h' hA hm Z Z' e
    cases A' with
    | nil =>
      have q : p < i + 1 := (hm.2 hi).2 _ _ h'.symm
      cases A with
      | nil => simpa [plug] using e
      | cons f A => subst h; have := hA f (by simp); change f.2 ≤ p at hp; omega
    | cons f A' =>
      cases h'
      have q : i + 1 ≤ p := (hm.2 hi).1 (T, p) (by simp)
      refine ih h rfl hA ⟨fun h => absurd hi h, fun h => ⟨fun g hg => (hm.2 hi).1 g (by simp [hg]), (hm.2 hi).2⟩⟩ (.wrap T ?_ e)
      split_ifs
      · omega
      · exact hp
  | @same C C' P P' k k' c hP hk ih =>
    intro A B A' B' h h' hA hm Z Z' e
    cases A' with
    | nil =>
      have q : k' < i + 1 := (hm.2 hi).2 _ _ h'.symm
      cases A with
      | nil => simpa [plug] using e
      | cons f A => cases h; have := hA (P, k) (by simp); simp only at this; omega
    | cons f A' =>
      cases h'
      have q : i + 1 ≤ k' := (hm.2 hi).1 (P', k') (by simp)
      have hm' : Max I (i + 1) A' B' :=
        ⟨fun h => absurd hi h, fun h => ⟨fun g hg => (hm.2 hi).1 g (by simp [hg]), (hm.2 hi).2⟩⟩
      cases A with
      | nil =>
        have := ih (A := []) (B := C) rfl rfl (by simp) hm' (Z := Z) (Z' := pt P' k' Z')
          (by simpa using Emb.wrap P' (by omega) (by simpa using e))
        exact this
      | cons f A =>
        cases h
        exact ih rfl rfl (fun g hg => hA g (by simp [hg])) hm' (.of _ (.pt hP hk (by simpa [ik] using e)))

/-- **Simulation.** A call with free choice is answered by calls with greatest reach. -/
theorem sim {w v w'} (h : Step (Free I) w v) (e : Emb (some 0) w w') :
    ∃ v', TransGen (Step (Max I)) w' v' ∧ Emb (some 0) v v' := by
  have key : ∀ C S i, Emb (some 0) (plug C (pt S i nil)) w' →
      ∃ C' S', (w' ⟶* plug C' (pt S' i nil)) ∧ CE C C' ∧ Emb none S S' := fun C S i e => by
    obtain ⟨C', Y', r, c, e⟩ := dec C e
    obtain ⟨C'', S', i', X', r', c', eS, hi, _⟩ := pl e rfl c (.inr rfl)
    exact ⟨C'', S', (r.trans r').trans ((era' _ _ _ _).trans (low _ _ hi)), c', eS⟩
  cases h with
  | top =>
    obtain ⟨C', S', r, c, eS⟩ := key [] v 0 e
    exact ⟨_, TransGen.trans_right r (.single (rem C' S' 0)), plug_CE c (.of _ eS)⟩
  | zero P j B S k =>
    obtain ⟨C', S', r, c, eS⟩ := key _ S 0 e
    obtain ⟨v, r', e'⟩ := sim_zero c k rfl (.of _ eS)
    exact ⟨v, TransGen.trans_right r r', e'⟩
  | go A B S i k h =>
    obtain ⟨C', S', r, c, eS⟩ := key _ S (i + 1) e
    obtain ⟨A', B', rfl, hm⟩ := ex_max I (i + 1) C'
    refine ⟨_, TransGen.trans_right r (.single (.go A' B' S' i k hm)), plug_CE c (.of _ ?_)⟩
    have R : ∀ {Z Z'}, Emb none Z Z' → Emb (some i) (plug A Z) (plug A' Z') := by
      intro Z Z' eZ
      by_cases hi : i + 1 ∈ I
      · refine reach hi c rfl rfl ?_ hm (.of _ eZ)
        rcases h with rfl | h
        · simp
        · exact h.2
      · rcases h with rfl | h
        · rw [hm.1 hi]; exact .of _ eZ
        · exact absurd h.1 hi
    induction k with
    | zero => exact eS
    | succ k ih => exact .pt eS le_rfl (R ih)
end sim

/-- `w` calls `v`, written as a relation that descends. -/
def Dn (Ok : ℕ → Ctx → Ctx → Prop) (v w : F) : Prop := Step Ok w v
theorem rank_trans {r : F → F → Prop} {x y : F} (h : Acc r x) (t : TransGen (fun a b => r b a) x y) :
    ∃ h' : Acc r y, h'.rank < h.rank := by
  induction t with
  | single t => exact ⟨h.inv t, Acc.rank_lt_of_rel h t⟩
  | tail _ t ih => obtain ⟨h', l⟩ := ih; exact ⟨h'.inv t, (Acc.rank_lt_of_rel h' t).trans l⟩

/-- **More points, greater kinds and greater reach give no smaller rank.** `Ok` is any rule within free choice. -/
theorem rank_mono {I Ok} (hO : ∀ i A B, Ok i A B → Free I i A B) {w w'} (h' : Acc (Dn (Max I)) w') (e : Emb (some 0) w w') :
    ∃ h : Acc (Dn Ok) w, h.rank ≤ h'.rank := by
  induction o : h'.rank using WellFoundedLT.induction generalizing w w' with
  | _ o ih =>
    subst o
    have st : ∀ v, Dn Ok v w → ∃ h : Acc (Dn Ok) v, h.rank < h'.rank := fun v s => by
      have s' : Step (Free I) w v := by
        cases s with
        | top => exact .top _
        | zero => exact .zero ..
        | go A B S i k h => exact .go _ _ _ _ _ (hO _ _ _ h)
      obtain ⟨v', t, e'⟩ := sim s' e
      obtain ⟨a, l⟩ := rank_trans h' t
      obtain ⟨b, l'⟩ := ih _ l a e' rfl
      exact ⟨b, l'.trans_lt l⟩
    refine ⟨⟨_, fun v s => (st v s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (st v s).2
/-- The case of one and the same word: greatest reach has the greatest rank among all rules within free choice. -/
theorem rank_reach {I Ok} (hO : ∀ i A B, Ok i A B → Free I i A B) {w} (h' : Acc (Dn (Max I)) w) :
    ∃ h : Acc (Dn Ok) w, h.rank ≤ h'.rank := rank_mono hO h' (.of _ (.refl w))
/-- Free choice and greatest reach have the same rank. -/
theorem rank_free {I w} (h' : Acc (Dn (Max I)) w) : ∃ h : Acc (Dn (Free I)) w, h.rank = h'.rank := by
  obtain ⟨h, l⟩ := rank_reach (Ok := Free I) (fun _ _ _ h => h) h'
  refine ⟨h, l.antisymm ?_⟩
  clear l
  induction h' with
  | intro w a ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨v, s⟩ => ?_
    have s' : Dn (Free I) v w := by
      cases s with
      | top => exact .top _
      | zero => exact .zero ..
      | go A B S i k q => exact .go _ _ _ _ _ (max_free q)
    exact Order.succ_le_of_lt ((ih v s (h.inv s')).trans_lt (Acc.rank_lt_of_rel h s'))
/-- The rule with bounds: a leaf of kind `i` passes over points of at least its kind, at most `m i` of them, as many as possible. -/
def Bd (m : ℕ → ℕ∞) (i : ℕ) (A B : Ctx) : Prop :=
  (∀ f ∈ A, i ≤ f.2) ∧ (A.length : ℕ∞) ≤ m i ∧ ∀ f B', B = f :: B' → i ≤ f.2 → (A.length : ℕ∞) = m i
theorem bd_free {m I} (h : ∀ i ∉ I, m i = 0) (i A B) (b : Bd m i A B) : Free I i A B := by
  by_cases q : i ∈ I
  · exact .inr ⟨q, b.1⟩
  · have := b.2.1; rw [h i q] at this
    exact .inl (by simpa using this)
theorem bd_max {m : ℕ → ℕ∞} {I} (h : ∀ i ∉ I, m i = 0) (h' : ∀ i ∈ I, m i = ⊤) (i A B) : Bd m i A B ↔ Max I i A B := by
  by_cases q : i ∈ I
  · rw [Bd, Max, h' i q]
    refine ⟨fun b => ⟨fun h => absurd q h, fun _ => ⟨b.1, fun f B' e => ?_⟩⟩, fun b => ⟨(b.2 q).1, le_top, fun f B' e k => ?_⟩⟩
    · by_contra c; exact absurd (b.2.2 f B' e (by omega)) (by simp)
    · have := (b.2 q).2 f B' e; omega
  · rw [Bd, Max, h i q]
    refine ⟨fun b => ⟨fun _ => by simpa using b.2.1, fun h => absurd h q⟩, fun b => ?_⟩
    rw [b.1 q]; simp
/-- **Less reach, no greater rank**, if the greater bounds `m'` are all 0 or infinite. -/
theorem less_reach {m m' : ℕ → ℕ∞} (h : ∀ i, m i ≤ m' i) (h' : ∀ i, m' i = 0 ∨ m' i = ⊤) {w} (a : Acc (Dn (Bd m')) w) :
    ∃ b : Acc (Dn (Bd m)) w, b.rank ≤ a.rank := by
  have e : Bd m' = Max {i | m' i = ⊤} := by
    ext i A B
    exact bd_max (fun i q => (h' i).resolve_right q) (fun i q => q) i A B
  revert a; rw [e]; intro a
  exact rank_reach (bd_free fun i q => le_antisymm (((h i)).trans_eq ((h' i).resolve_right q)) zero_le) a
end LogicUnity.CrossRepo.RoadFootReachMono
