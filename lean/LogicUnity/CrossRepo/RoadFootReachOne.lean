import LogicUnity.CrossRepo.RoadFootReachCount

/-!
# Lifting contents, and less reach, for bounds 0, 1 and infinity

Same general system as in `RoadFootReachMono`: a last leaf of kind `i` passes over at most `m i` points of at least its kind.
Here each `m i` is 0, 1 or infinite.

* `Li q X X'`, for contents of a point of kind `q`: kinds may grow, points may be inserted, and any beginning `S` of a row may be lifted
  onto a new point `p`, if `p` is at least `q` and at least the kind of what follows `S` in the row.
* `sim`: a call with at most the reach `m`, stopping where it likes, is answered by calls with reach exactly `m`.
* `lift_rank`: lifting never lowers the rank. `less_reach1`: less reach gives no greater rank.

The new point in the proof: a leaf that has got one level too high can be moved out of a lifted part before it calls.
-/

namespace LogicUnity.CrossRepo.RoadFootReachOne
open Relation RoadFootReachMono RoadFootReachMono.F

inductive Li : ℕ → F → F → Prop
  | bot (q X) : Li q nil X
  | ins {q S S'} (k X) : Li q S S' → Li q S (pt S' k X)
  | pt {q S S' k k' X X'} : Li (max q k) S S' → k ≤ k' → Li k X X' → Li q (pt S k X) (pt S' k' X')
  | lift {q p S X'} (T) : q ≤ p → Li q S X' → Li q S (pt T p X')
theorem Li.anti {q X X'} (h : Li q X X') : ∀ {r}, r ≤ q → Li r X X' := by
  induction h with
  | bot => exact fun _ => .bot _ _
  | ins k X _ ih => exact fun hr => .ins k X (ih hr)
  | pt _ hk hX ih _ => exact fun hr => .pt (ih (max_le_max hr le_rfl)) hk hX
  | lift T hp _ ih => exact fun hr => .lift T (hr.trans hp) (ih hr)
theorem Li.refl (X) : ∀ q, Li q X X := by
  induction X with
  | nil => exact fun q => .bot q _
  | pt S k X i j => exact fun q => .pt (i _) le_rfl (j _)

inductive CL : Ctx → Ctx → Prop
  | nil : CL [] []
  | wrap {C C' p} (T) : CL C C' → ik C ≤ p → CL C ((T, p) :: C')
  | same {C C' P P' k k'} : CL C C' → Li (max (ik C) k) P P' → k ≤ k' → CL ((P, k) :: C) ((P', k') :: C')
theorem plug_CL {C C'} (h : CL C C') : ∀ {Z Z'}, Li (ik C) Z Z' → Li 0 (plug C Z) (plug C' Z') := by
  induction h with
  | nil => exact fun h => h
  | wrap T _ hp ih => exact fun h => ih (.lift T hp h)
  | same _ hP hk ih => exact fun h => ih (.pt hP hk h)

/-- A rule with the bounds `m` where the leaf may stop earlier. -/
def Fr (m : ℕ → ℕ∞) (i : ℕ) (A _B : Ctx) : Prop := (∀ f ∈ A, i ≤ f.2) ∧ (A.length : ℕ∞) ≤ m i

section sim
variable {m : ℕ → ℕ∞} (ex : ∀ i C, ∃ A B, C = A ++ B ∧ Bd m i A B)
local notation:50 a " ⟶* " b => ReflTransGen (Step (Bd m)) a b
include ex
theorem out (C S k X) : plug C (pt S k X) ⟶* plug C S := (erase' ex C S k X).tail (rem' ex C S k)
theorem pl {q W V} (h : Li q W V) : ∀ {P k X C C'}, W = pt P k X → CL C C' → q = ik C →
    ∃ C'' P' k' X', (plug C' V ⟶* plug C'' (pt P' k' X')) ∧ CL C C'' ∧ Li (max (ik C) k) P P' ∧ k ≤ k' ∧ Li k X X' := by
  induction h with
  | bot => intro _ _ _ _ _ h; cases h
  | pt h1 hk h2 => intro _ _ _ _ C' h c e; cases h; subst e; exact ⟨C', _, _, _, .refl, c, h1, hk, h2⟩
  | ins k X _ ih =>
    intro _ _ _ _ C' h c e
    obtain ⟨C'', P', k', X', r, rest⟩ := ih h c e
    exact ⟨C'', P', k', X', (out ex _ _ _ _).trans r, rest⟩
  | lift T hp _ ih => intro _ _ _ _ C' h c e; exact ih h (C' := (T, _) :: C') (.wrap T c (e ▸ hp)) e
theorem dec (C) : ∀ {Y W}, Li 0 (plug C Y) W → ∃ C' Y', (W ⟶* plug C' Y') ∧ CL C C' ∧ Li (ik C) Y Y' := by
  induction C with
  | nil => exact fun {Y W} h => ⟨[], W, .refl, .nil, h⟩
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    intro Y W h
    obtain ⟨C', V, r, c, e⟩ := ih h
    obtain ⟨C'', P', k', X', r', c', eP, hk, eX⟩ := pl ex e rfl c rfl
    exact ⟨(P', k') :: C'', X', r.trans r', .same c' eP hk, eX⟩

omit ex in
theorem rep_li {q P P' j j' S S'} (hP : Li (max q j) P P') (hj : j ≤ j') (hS : Li j S S') (k) :
    Li q (rep P j S k) (rep P' j' S' k) := by
  induction k generalizing q with
  | zero => exact .pt hP hj hS
  | succ k ih => exact .pt (ih (by simpa using hP)) hj hS

/-- A leaf of kind `i ≤ j` is moved out of the lifted parts right below it. -/
theorem pop {C C'} (h : CL C C') : ∀ {P j B S S' i}, C = (P, j) :: B → i ≤ j → Li j S S' →
    ∃ B' P' j' S'', (plug C' (pt S' i nil) ⟶* plug ((P', j') :: B') (pt S'' i nil)) ∧ CL B B' ∧ Li (max (ik B) j) P P' ∧ j ≤ j' ∧
      Li j S S'' := by
  induction h with
  | nil => intro _ _ _ _ _ _ h; cases h
  | @wrap C C' p T c hp ih =>
    intro P j B S S' i h hi e
    subst h
    obtain ⟨B', P', j', S'', r, rest⟩ := ih rfl hi (.lift T hp e)
    refine ⟨B', P', j', S'', ReflTransGen.trans ?_ r, rest⟩
    exact ((lower ex ((T, p) :: C') S' (Nat.zero_le i)).tail (.zero T p C' S' 1)).trans
      ((erase' ex C' (pt T p S') p S').trans (lower ex _ _ (hi.trans hp)))
  | @same C C' P P' k k' c hP hk ih =>
    intro _ _ _ S S' i h _ e
    cases h
    exact ⟨C', P', k', S', .refl, c, hP, hk, e⟩

omit ex in
theorem wrapA {i} (A : Ctx) : (∀ f ∈ A, i ≤ f.2) → ∀ {Z Z'}, Li i Z Z' → Li i Z (plug A Z') := by
  induction A with
  | nil => exact fun _ _ _ h => h
  | cons f A ih => exact fun h _ _ e => ih (fun g hg => h g (by simp [hg])) (.lift f.1 (h f (by simp)) e)

omit ex in
theorem reach {i C C'} (h : CL C C') : ∀ {A B A' B'}, C = A ++ B → C' = A' ++ B' → (∀ f ∈ A, i + 1 ≤ f.2) →
    (∀ f ∈ A', i + 1 ≤ f.2) → (∀ f D, B' = f :: D → f.2 < i + 1) →
    ∀ {Z Z'}, Li (if A = [] then i else ik C) Z Z' → Li i (plug A Z) (plug A' Z') := by
  induction h with
  | nil =>
    intro A B A' B' h h' _ _ _ Z Z' e
    obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 h.symm
    obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 h'.symm
    simpa [plug] using e
  | @wrap C C' p T c hp ih =>
    intro A B A' B' h h' hA hA' hB Z Z' e
    cases A' with
    | nil =>
      have q : p < i + 1 := hB _ _ h'.symm
      cases A with
      | nil => simpa [plug] using e
      | cons f A => subst h; have := hA f (by simp); change f.2 ≤ p at hp; omega
    | cons f A' =>
      cases h'
      have q : i + 1 ≤ p := hA' (T, p) (by simp)
      refine ih h rfl hA (fun g hg => hA' g (by simp [hg])) hB (.lift T ?_ e)
      split_ifs
      · omega
      · exact hp
  | @same C C' P P' k k' c hP hk ih =>
    intro A B A' B' h h' hA hA' hB Z Z' e
    cases A' with
    | nil =>
      have q : k' < i + 1 := hB _ _ h'.symm
      cases A with
      | nil => simpa [plug] using e
      | cons f A => cases h; have := hA (P, k) (by simp); simp only at this; omega
    | cons f A' =>
      cases h'
      have q : i + 1 ≤ k' := hA' (P', k') (by simp)
      have hA'' : ∀ f ∈ A', i + 1 ≤ f.2 := fun g hg => hA' g (by simp [hg])
      cases A with
      | nil =>
        have := ih (A := []) (B := C) rfl rfl (by simp) hA'' hB (Z := Z) (Z' := pt P' k' Z')
          (by simpa using Li.lift P' (by omega) (by simpa using e))
        exact this
      | cons f A =>
        cases h
        have hk1 : i + 1 ≤ k := hA (P, k) (by simp)
        refine ih rfl rfl (fun g hg => hA g (by simp [hg])) hA'' hB (.pt (hP.anti ?_) hk (by simpa [ik] using e))
        split_ifs
        · exact max_le (by omega) (le_max_right _ _)
        · exact le_rfl

theorem sim (h01 : ∀ i, m i = 0 ∨ m i = 1 ∨ m i = ⊤) {w v w'} (h : Step (Fr m) w v) (e : Li 0 w w') :
    ∃ v', TransGen (Step (Bd m)) w' v' ∧ Li 0 v v' := by
  have key : ∀ C S i, Li 0 (plug C (pt S i nil)) w' →
      ∃ C' S', (w' ⟶* plug C' (pt S' i nil)) ∧ CL C C' ∧ Li (max (ik C) i) S S' := fun C S i e => by
    obtain ⟨C', Y', r, c, e⟩ := dec ex C e
    obtain ⟨C'', S', i', X', r', c', eS, hi, _⟩ := pl ex e rfl c rfl
    exact ⟨C'', S', (r.trans r').trans ((erase' ex _ _ _ _).trans (lower ex _ _ hi)), c', eS⟩
  cases h with
  | top =>
    obtain ⟨C', S', r, c, eS⟩ := key [] v 0 e
    exact ⟨_, TransGen.trans_right r (.single (rem' ex C' S' 0)), plug_CL c (eS.anti (Nat.zero_le _))⟩
  | zero P j B S k =>
    obtain ⟨C', S', r, c, eS⟩ := key _ S 0 e
    obtain ⟨B', P', j', S'', r', c', hP, hj, eS'⟩ := pop ex c rfl (Nat.zero_le j) (eS.anti (le_max_left _ _))
    exact ⟨_, TransGen.trans_right (r.trans r') (.single (.zero P' j' B' S'' k)), plug_CL c' (rep_li hP hj eS' k)⟩
  | go A B S i k h =>
    obtain ⟨C', S', r, c, eS⟩ := key _ S (i + 1) e
    -- it is enough to answer the contents of the new points
    have fin : ∀ {C'' S''}, CL (A ++ B) C'' → Li (max (ik (A ++ B)) (i + 1)) S S'' → (w' ⟶* plug C'' (pt S'' (i + 1) nil)) →
        (∃ A' B', C'' = A' ++ B' ∧ Bd m (i + 1) A' B' ∧
          ∀ {Z Z'}, Li (max (ik (A ++ B)) i) Z Z' → Li i (plug A Z) (plug A' Z')) →
        ∃ v', TransGen (Step (Bd m)) w' v' ∧ Li 0 (plug (A ++ B) (it S i A k)) v' := by
      rintro C'' S'' c eS r ⟨A', B', rfl, hb, R⟩
      refine ⟨_, TransGen.trans_right r (.single (.go A' B' S'' i k hb)), plug_CL c (Li.anti ?_ (le_max_left _ i))⟩
      induction k with
      | zero => exact eS.anti (max_le_max le_rfl (Nat.le_succ i))
      | succ k ih => exact .pt (eS.anti (by omega)) le_rfl (R ih)
    cases A with
    | nil =>
      obtain ⟨A', B', rfl, hb⟩ := ex (i + 1) C'
      exact fin c eS r ⟨A', B', rfl, hb, fun e => wrapA A' (fun f hf => (Nat.le_succ i).trans (hb.1 f hf))
        (e.anti (le_max_right _ _))⟩
    | cons f A =>
      obtain ⟨P, j⟩ := f
      have hj : i + 1 ≤ j := h.1 (P, j) (by simp)
      rcases h01 (i + 1) with h0 | h1 | hT
      · have := h.2; rw [h0] at this; simp at this
      · have hA : A = [] := by
          have := h.2; rw [h1] at this
          have : ((A.length + 1 : ℕ) : ℕ∞) ≤ (1 : ℕ) := by simpa using this
          have := Nat.cast_le.1 this
          exact List.length_eq_zero_iff.1 (by omega)
        subst hA
        obtain ⟨B', P', j', S'', r', c', hP, hj', eS'⟩ := pop ex c rfl hj (eS.anti (le_max_left _ _))
        refine fin (C'' := (P', j') :: B') (.same c' hP hj') (by simpa [ik, hj] using eS') (r.trans r')
          ⟨[(P', j')], B', rfl, ⟨by simp; omega, by simp [h1], fun _ _ _ _ => by simp [h1]⟩, fun e => ?_⟩
        refine .pt (hP.anti ?_) hj' (e.anti (le_max_left _ _))
        exact max_le (le_max_of_le_right (by omega)) (le_max_right _ _)
      · obtain ⟨A', B', rfl, hb⟩ := ex (i + 1) C'
        refine fin c eS r ⟨A', B', rfl, hb, fun e => reach c rfl rfl h.1 hb.1 (fun f D e' => ?_) ?_⟩
        · by_contra q
          have := hb.2.2 f D e' (by omega)
          rw [hT] at this; simp at this
        · simpa using e.anti (le_max_left _ _)
end sim

/-- **Lifting, more points, greater kinds and greater reach give no smaller rank**, if the greater bounds are 0, 1 or infinite. -/
theorem lift_rank {m : ℕ → ℕ∞} (h01 : ∀ i, m i = 0 ∨ m i = 1 ∨ m i = ⊤) {Ok : ℕ → Ctx → Ctx → Prop}
    (hO : ∀ i A B, Ok i A B → Fr m i A B) {w w'} (h' : Acc (Dn (Bd m)) w') (e : Li 0 w w') :
    ∃ h : Acc (Dn Ok) w, h.rank ≤ h'.rank := by
  induction o : h'.rank using WellFoundedLT.induction generalizing w w' with
  | _ o ih =>
    subst o
    have st : ∀ v, Dn Ok v w → ∃ h : Acc (Dn Ok) v, h.rank < h'.rank := fun v s => by
      have s' : Step (Fr m) w v := by
        cases s with
        | top => exact .top _
        | zero => exact .zero ..
        | go A B S i k h => exact .go _ _ _ _ _ (hO _ _ _ h)
      obtain ⟨v', t, e'⟩ := sim (RoadFootReachCount.ex_bd m) h01 s' e
      obtain ⟨a, l⟩ := rank_trans h' t
      obtain ⟨b, l'⟩ := ih _ l a e' rfl
      exact ⟨b, l'.trans_lt l⟩
    refine ⟨⟨_, fun v s => (st v s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (st v s).2
/-- **Less reach, no greater rank**, if the greater bounds `m'` are 0, 1 or infinite; `m` may be any smaller bounds. -/
theorem less_reach1 {m m' : ℕ → ℕ∞} (h : ∀ i, m i ≤ m' i) (h01 : ∀ i, m' i = 0 ∨ m' i = 1 ∨ m' i = ⊤) {w}
    (a : Acc (Dn (Bd m')) w) : ∃ b : Acc (Dn (Bd m)) w, b.rank ≤ a.rank :=
  lift_rank h01 (fun i _ _ b => ⟨b.1, b.2.1.trans (h i)⟩) a (.refl w 0)
/-- The lift itself, in any place: contents `X` of a point of kind `q`, and a new point of kind `p ≥ q`. -/
theorem lift_one (C P q X T p) (h : q ≤ p) : Li 0 (plug C (pt P q X)) (plug C (pt P q (pt T p X))) := by
  suffices H : ∀ C Y Y', (∀ r, Li r Y Y') → ∀ r, Li r (plug C Y) (plug C Y') from
    H C _ _ (fun r => .pt (.refl _ _) le_rfl (.lift T h (.refl _ _))) 0
  intro C
  induction C with
  | nil => exact fun _ _ h => h
  | cons f C ih => exact fun Y Y' h => ih _ _ fun r => .pt (.refl _ _) le_rfl (h _)
end LogicUnity.CrossRepo.RoadFootReachOne
