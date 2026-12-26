import LogicUnity.CrossRepo.RoadCrossRootFoothillLabels

/-!
# Hydras with labels: greatest reach has the greatest rank

`FoothillLabels.St` lets a leaf copy any part of its path on which the labels are greater than the new one. `Mx`: the same with the longest such part.
`Emb`: labels may grow, points may be inserted, and all contents of a point of label `q` may be lifted above a new point of label at least `q`.

* `sim`: each call is answered by calls with greatest reach. `rank_le`: so the ranks for `St` are at most those for `Mx`.

This is the argument of `RoadFootReachMono` (labels numbers, leaves go down by one) for labels from any linear order and leaves that take any
smaller label.
-/

namespace LogicUnity.CrossRepo.RoadFootIndexReach
open Relation FoothillLabels
open FoothillLabels.G
variable {ι : Type*} [LinearOrder ι]

def Lg (i : ι) (A B : Cx ι) : Prop := (∀ f ∈ A, i < f.2) ∧ ∀ f B', B = f :: B' → f.2 ≤ i
theorem ex_lg (i : ι) : ∀ C : Cx ι, ∃ A B, C = A ++ B ∧ Lg i A B
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | f :: C => by
    by_cases h : i < f.2
    · obtain ⟨A, B, rfl, h1, h2⟩ := ex_lg i C
      exact ⟨f :: A, B, rfl, by simpa [h] using h1, h2⟩
    · exact ⟨[], f :: C, rfl, by simp, fun g B' e => by cases e; exact not_lt.1 h⟩
/-- One call with greatest reach. -/
inductive Mx : G ι → G ι → Prop
  | off (C S κ) : Mx (plug C (pt S κ nil)) (plug C S)
  | side (P j B S κ k) : Mx (plug ((P, j) :: B) (pt S κ nil)) (plug B (rep P j S k))
  | go (A B S κ i n) : i < κ → Lg i A B → Mx (plug (A ++ B) (pt S κ nil)) (plug (A ++ B) (it S i A n))
theorem Mx.st {x y : G ι} (h : Mx x y) : St x y := by
  cases h with
  | off => exact .off ..
  | side => exact .side ..
  | go A B S κ i n h h' => exact .go _ _ _ _ _ _ h h'.1

local notation:50 a " ⟶* " b => ReflTransGen Mx a b
theorem erase (X : G ι) : ∀ C, plug C X ⟶* plug C nil := by
  induction X with
  | nil => exact fun _ => .refl
  | pt S k X ih1 ih2 => exact fun C => ((ih2 ((S, k) :: C)).tail (.off C S k)).trans (ih1 C)
theorem era' (C) (S : G ι) (k X) : plug C (pt S k X) ⟶* plug C (pt S k nil) := erase X ((S, k) :: C)
theorem eraS (C) (S : G ι) (k X) : plug C (pt S k X) ⟶* plug C S := (era' C S k X).tail (.off C S k)
theorem low (C) (S : G ι) {i k} (h : i ≤ k) : plug C (pt S k nil) ⟶* plug C (pt S i nil) := by
  rcases h.eq_or_lt with rfl | h
  · exact .refl
  · obtain ⟨A, B, rfl, l⟩ := ex_lg i C
    exact (ReflTransGen.single (.go A B S k i 1 h l)).trans (era' _ S i _)

inductive Emb : Option ι → G ι → G ι → Prop
  | nil : Emb none nil nil
  | pt {S S' k k' X X'} : Emb none S S' → k ≤ k' → Emb (some k) X X' → Emb none (pt S k X) (pt S' k' X')
  | ins {S S'} (k X) : Emb none S S' → Emb none S (pt S' k X)
  | of {X X'} (q) : Emb none X X' → Emb (some q) X X'
  | wrap {q p X X'} (T) : q ≤ p → Emb (some q) X X' → Emb (some q) X (pt T p X')
theorem Emb.refl (X : G ι) : Emb none X X := by
  induction X with
  | nil => exact .nil
  | pt S k X i j => exact .pt i le_rfl (.of _ j)

section bot
variable [OrderBot ι]
def ik : Cx ι → ι | [] => ⊥ | (_, k) :: _ => k
inductive CE : Cx ι → Cx ι → Prop
  | nil : CE [] []
  | wrap {C C' p} (T) : CE C C' → ik C ≤ p → CE C ((T, p) :: C')
  | same {C C' P P' k k'} : CE C C' → Emb none P P' → k ≤ k' → CE ((P, k) :: C) ((P', k') :: C')
theorem plug_CE {C C' : Cx ι} (h : CE C C') : ∀ {Z Z'}, Emb (some (ik C)) Z Z' → Emb (some ⊥) (plug C Z) (plug C' Z') := by
  induction h with
  | nil => exact fun h => h
  | wrap T _ hp ih => exact fun h => ih (.wrap T hp h)
  | same _ hP hk ih => exact fun h => ih (.of _ (.pt hP hk h))

theorem pl {o} {W V : G ι} (h : Emb o W V) : ∀ {P k X C C'}, W = pt P k X → CE C C' → (o = none ∨ o = some (ik C)) →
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
theorem dec (C : Cx ι) : ∀ {Y W}, Emb (some ⊥) (plug C Y) W → ∃ C' Y', (W ⟶* plug C' Y') ∧ CE C C' ∧ Emb (some (ik C)) Y Y' := by
  induction C with
  | nil => exact fun {Y W} h => ⟨[], W, .refl, .nil, h⟩
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    intro Y W h
    obtain ⟨C', V, r, c, e⟩ := ih h
    obtain ⟨C'', P', k', X', r', c', eP, hk, eX⟩ := pl e rfl c (.inr rfl)
    exact ⟨(P', k') :: C'', X', r.trans r', .same c' eP hk, eX⟩

omit [OrderBot ι] in
theorem rep_emb {P P' : G ι} {j j' S S'} (hP : Emb none P P') (hj : j ≤ j') (hS : Emb (some j) S S') (k) :
    Emb none (rep P j S k) (rep P' j' S' k) := by
  induction k with
  | zero => exact .pt hP hj hS
  | succ k ih => exact .pt ih hj hS
theorem sim_side {C C' : Cx ι} (h : CE C C') : ∀ {P j B S S'} (κ k), C = (P, j) :: B → Emb (some j) S S' →
    ∃ v, TransGen Mx (plug C' (pt S' κ nil)) v ∧ Emb (some ⊥) (plug B (rep P j S k)) v := by
  induction h with
  | nil => intro _ _ _ _ _ _ _ h; cases h
  | @wrap C C' p T c hp ih =>
    intro P j B S S' κ k h e
    subst h
    obtain ⟨v, r, e'⟩ := ih p k rfl (.wrap T hp e)
    refine ⟨v, TransGen.trans_right ?_ r, e'⟩
    exact (ReflTransGen.single (.side T p C' S' κ 1)).trans (era' C' (pt T p S') p S')
  | @same C C' P P' k k' c hP hk ih =>
    intro _ _ _ S S' κ n h e
    cases h
    exact ⟨_, .single (.side P' k' C' S' κ n), plug_CE c (.of _ (rep_emb hP hk e n))⟩

theorem reach {i : ι} {C C'} (h : CE C C') : ∀ {A B A' B'}, C = A ++ B → C' = A' ++ B' → (∀ f ∈ A, i < f.2) →
    Lg i A' B' → ∀ {Z Z'}, Emb (some (if A = [] then i else ik C)) Z Z' → Emb (some i) (plug A Z) (plug A' Z') := by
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
      have q : p ≤ i := hm.2 _ _ h'.symm
      cases A with
      | nil => simpa [plug] using e
      | cons f A => subst h; have := hA f (by simp); exact absurd (this.trans_le (hp.trans q)) (lt_irrefl _)
    | cons f A' =>
      cases h'
      have q : i < p := hm.1 (T, p) (by simp)
      refine ih h rfl hA ⟨fun g hg => hm.1 g (by simp [hg]), hm.2⟩ (.wrap T ?_ e)
      split_ifs
      · exact q.le
      · exact hp
  | @same C C' P P' k k' c hP hk ih =>
    intro A B A' B' h h' hA hm Z Z' e
    cases A' with
    | nil =>
      have q : k' ≤ i := hm.2 _ _ h'.symm
      cases A with
      | nil => simpa [plug] using e
      | cons f A => cases h; exact absurd ((hA (P, k) (by simp)).trans_le (hk.trans q)) (lt_irrefl _)
    | cons f A' =>
      cases h'
      have q : i < k' := hm.1 (P', k') (by simp)
      have hm' : Lg i A' B' := ⟨fun g hg => hm.1 g (by simp [hg]), hm.2⟩
      cases A with
      | nil =>
        have := ih (A := []) (B := C) rfl rfl (by simp) hm' (Z := Z) (Z' := pt P' k' Z')
          (by simpa using Emb.wrap P' q.le (by simpa using e))
        exact this
      | cons f A =>
        cases h
        exact ih rfl rfl (fun g hg => hA g (by simp [hg])) hm' (.of _ (.pt hP hk (by simpa [ik] using e)))

/-- **Simulation.** Each call is answered by calls with greatest reach. -/
theorem sim {w v w' : G ι} (h : St w v) (e : Emb (some ⊥) w w') : ∃ v', TransGen Mx w' v' ∧ Emb (some ⊥) v v' := by
  have key : ∀ C S i, Emb (some ⊥) (plug C (pt S i nil)) w' →
      ∃ C' S', (w' ⟶* plug C' (pt S' i nil)) ∧ CE C C' ∧ Emb none S S' := fun C S i e => by
    obtain ⟨C', Y', r, c, e⟩ := dec C e
    obtain ⟨C'', S', i', X', r', c', eS, hi, _⟩ := pl e rfl c (.inr rfl)
    exact ⟨C'', S', (r.trans r').trans ((era' _ _ _ _).trans (low _ _ hi)), c', eS⟩
  cases h with
  | off C S κ =>
    obtain ⟨C', S', r, c, eS⟩ := key C S κ e
    exact ⟨_, TransGen.trans_right r (.single (.off C' S' κ)), plug_CE c (.of _ eS)⟩
  | side P j B S κ k =>
    obtain ⟨C', S', r, c, eS⟩ := key _ S κ e
    obtain ⟨v, r', e'⟩ := sim_side c κ k rfl (.of _ eS)
    exact ⟨v, TransGen.trans_right r r', e'⟩
  | go A B S κ i k hi h =>
    obtain ⟨C', S', r, c, eS⟩ := key _ S κ e
    obtain ⟨A', B', rfl, hm⟩ := ex_lg i C'
    refine ⟨_, TransGen.trans_right r (.single (.go A' B' S' κ i k hi hm)), plug_CE c (.of _ ?_)⟩
    induction k with
    | zero => exact eS
    | succ k ih => exact .pt eS le_rfl (reach c rfl rfl h hm (.of _ ih))

omit [LinearOrder ι] [OrderBot ι] in
theorem rank_trans {r : G ι → G ι → Prop} {x y : G ι} (h : Acc r x) (t : TransGen (fun a b => r b a) x y) :
    ∃ h' : Acc r y, h'.rank < h.rank := by
  induction t with
  | single t => exact ⟨h.inv t, Acc.rank_lt_of_rel h t⟩
  | tail _ t ih => obtain ⟨h', l⟩ := ih; exact ⟨h'.inv t, (Acc.rank_lt_of_rel h' t).trans l⟩
theorem rank_mono {w w' : G ι} (h' : Acc (fun v w => Mx w v) w') (e : Emb (some ⊥) w w') :
    ∃ h : Acc (fun v w => St w v) w, h.rank ≤ h'.rank := by
  induction o : h'.rank using WellFoundedLT.induction generalizing w w' with
  | _ o ih =>
    subst o
    have st : ∀ v, St w v → ∃ h : Acc (fun v w => St w v) v, h.rank < h'.rank := fun v s => by
      obtain ⟨v', t, e'⟩ := sim s e
      obtain ⟨a, l⟩ := rank_trans h' t
      obtain ⟨b, l'⟩ := ih _ l a e' rfl
      exact ⟨b, l'.trans_lt l⟩
    refine ⟨⟨_, fun v s => (st v s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (st v s).2
/-- **Calls with any reach give no greater rank than calls with greatest reach.** -/
theorem rank_le {w : G ι} (h' : Acc (fun v w => Mx w v) w) : ∃ h : Acc (fun v w => St w v) w, h.rank ≤ h'.rank :=
  rank_mono h' (.of _ (.refl w))
end bot
end LogicUnity.CrossRepo.RoadFootIndexReach
