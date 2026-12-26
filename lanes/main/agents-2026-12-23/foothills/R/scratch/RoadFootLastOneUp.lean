import LogicUnity.CrossRepo.RoadFootTermRank

/-!
# The last bound is 1: values that fall

Kinds 1, …, K without a bound, the kind K + 1 with the bound 1. `v K j X`: the value of X as contents of a point of kind `j ≤ K`, as in `RoadFootRowAll`.
As contents of a point of kind K + 1 (`v K (K + 1)`), children are added one after the other; a further point of kind K + 1 is worth the row up to it, closed one level
below (`g`, with children of kind ≤ K only). `q`: what a point of kind K + 1 shows to level K.

`step_lt`: every call lowers all values that the place can see. So the terms of values have no more than two points of kind K + 1 right above each other.
-/

namespace LogicUnity.CrossRepo.RoadFootLastOne
open RoadFootRowOrder (T Ch ch ch_lt Mem nil_le nil_lt not_lt_nil lt_add put later later_fst add add_nil add_mono_right add_add put_le lt_put put_ge
  put_seen put_seen' put_down put_form mem_add mem_self o)
open RoadFootRowOrder.T
open RoadFootRowAll (lev M Dn put_dn dn_later later_ge later_lt copy_v copy_s put_put later_later Sq sq_later not_nil Nc)
open RoadFootReachMono RoadFootReachEnds RoadFootReachCount

structure Dt where
  v : ℕ → T
  s : ℕ → T × Bool
  g : T
  q : T × Bool
def mk (K j k : ℕ) (d : Dt) : T × Bool :=
  if k < j then (nil, false) else if k = j then (d.v j, true) else if k = K + 1 ∧ j = K then d.q else d.s j
noncomputable def up (K : ℕ) (a d : Dt) (k j : ℕ) : T :=
  if k ≤ j + 1 then put (a.v j) (ch k (d.v k)) (mk K j k d) else put (a.v j) (ch (j + 1) (up K a d k (j + 1))) (mk K j k d)
termination_by k - j
noncomputable def gg (K : ℕ) (a d : Dt) (k : ℕ) : T := add a.g (if k ≤ K then ch k (d.v k) else ch K (up K a d k K))
noncomputable def da (K : ℕ) : F → Dt
  | F.nil => ⟨fun _ => nil, fun _ => (nil, false), nil, (nil, false)⟩
  | F.pt S k X =>
    ⟨fun j => if j = K + 1 then add ((da K S).v (K + 1)) (if k ≤ K then ch k ((da K X).v k) else ch (K + 1) (gg K (da K S) (da K X) k))
        else up K (da K S) (da K X) k j,
      fun j => later ((da K S).s j) (mk K j k (da K X)), gg K (da K S) (da K X) k,
      later (da K S).q (if k ≤ K then mk K K k (da K X) else (up K (da K S) (da K X) k K, true))⟩
noncomputable def v (K j : ℕ) (X : F) : T := (da K X).v j
noncomputable def s (K j : ℕ) (X : F) : T × Bool := (da K X).s j
noncomputable def g (K : ℕ) (X : F) : T := (da K X).g
noncomputable def q (K : ℕ) (X : F) : T × Bool := (da K X).q
noncomputable def m (K j k : ℕ) (X : F) : T × Bool := mk K j k (da K X)
variable {K : ℕ}
noncomputable def e (K j : ℕ) (S : F) (k : ℕ) (X : F) : Ch := if k ≤ j + 1 then ch k (v K k X) else ch (j + 1) (v K (j + 1) (F.pt S k X))
theorem v_up {j S k X} (h : j ≤ K) : v K j (F.pt S k X) = up K (da K S) (da K X) k j := if_neg (by omega)
theorem v_pt {j S k X} (h : j ≤ K) (hk : k ≤ K + 1) : v K j (F.pt S k X) = put (v K j S) (e K j S k X) (m K j k X) := by
  rw [v_up h, up]; unfold e
  split_ifs with c
  · rfl
  · rw [v_up (by omega)]; rfl
theorem t_le {S k X} (h : k ≤ K) : v K (K + 1) (F.pt S k X) = add (v K (K + 1) S) (ch k (v K k X)) := by
  unfold v; simp only [da, if_pos h, if_true]
theorem g_le {S k X} (h : k ≤ K) : g K (F.pt S k X) = add (g K S) (ch k (v K k X)) := by
  unfold g v; simp only [da, gg, if_pos h]
theorem q_le {S k X} (h : k ≤ K) : q K (F.pt S k X) = later (q K S) (m K K k X) := by
  unfold q m; simp only [da, if_pos h]
theorem g_top {S X} : g K (F.pt S (K + 1) X) = add (g K S) (ch K (v K K (F.pt S (K + 1) X))) := by
  rw [v_up le_rfl]; unfold g; simp only [da, gg, if_neg (Nat.not_succ_le_self K)]
theorem t_top {S X} : v K (K + 1) (F.pt S (K + 1) X) = add (v K (K + 1) S) (ch (K + 1) (g K (F.pt S (K + 1) X))) := by
  unfold v g; simp only [da, if_neg (Nat.not_succ_le_self K), if_true]
theorem q_top {S X} : q K (F.pt S (K + 1) X) = later (q K S) (v K K (F.pt S (K + 1) X), true) := by
  rw [v_up le_rfl]; unfold q; simp only [da, if_neg (Nat.not_succ_le_self K)]
theorem s_pt (j S k X) : s K j (F.pt S k X) = later (s K j S) (m K j k X) := rfl
theorem e_le {j k} (h : k ≤ j + 1) (S X) : e K j S k X = ch k (v K k X) := if_pos h
theorem e_gt {j k} (h : j + 1 < k) (S X) : e K j S k X = ch (j + 1) (v K (j + 1) (F.pt S k X)) := if_neg h.not_ge
theorem m_lt {j k} (h : k < j) (X) : m K j k X = (nil, false) := if_pos h
theorem m_eq (j X) : m K j j X = (v K j X, true) := by unfold m mk; rw [if_neg (lt_irrefl _), if_pos rfl]; rfl
theorem m_gt {j k} (h : j < k) (h' : ¬ (k = K + 1 ∧ j = K)) (X) : m K j k X = s K j X := by
  unfold m mk; rw [if_neg h.not_gt, if_neg h.ne', if_neg h']; rfl
theorem m_top (X) : m K K (K + 1) X = q K X := by
  unfold m mk; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, rfl⟩]; rfl
theorem v_nil (j) : v K j F.nil = nil := rfl
theorem m_nil (j k) : (m K j k F.nil).1 = nil := by unfold m mk; split_ifs <;> rfl
theorem kinds {k : ℕ} (h : k ≤ K + 1) : k ≤ K ∨ k = K + 1 := by omega

theorem dn_refl (a : T) : Dn (a, false) (a, false) := ⟨le_rfl, fun h => absurd h (by simp)⟩
/-- Something greater at the end. -/
theorem dn_end {a x : T × Bool} {c d : T} (h : c < d) (hx : x.1 ≤ max a.1 c) : Dn (later a (d, true)) x := by
  refine ⟨by rw [later_fst]; exact hx.trans (max_le_max_left _ h.le), fun r => .inl ?_⟩
  rcases le_or_gt d a.1 with t | t
  · rw [later_ge (b := (d, true)) t] at r; exact absurd r (by simp)
  · rw [later_lt (b := (d, true)) t]; exact hx.trans_lt (max_lt t h)

/-! ## Lower on all levels from t on -/
structure Lo (K t : ℕ) (X Y : F) : Prop where
  v : ∀ j, t ≤ j → j ≤ K + 1 → v K j Y < v K j X
  s : ∀ j, t ≤ j → j ≤ K → Dn (s K j X) (s K j Y)
  g : g K Y < g K X
  q : Dn (q K X) (q K Y)
theorem lo_in {t k X Y} (tk : t ≤ K) (hk : k ≤ K + 1) (h : v K k Y < v K k X) (hm : ∀ j, t ≤ j → j ≤ K → Dn (m K j k X) (m K j k Y)) (P) :
    Lo K t (F.pt P k X) (F.pt P k Y) := by
  have hv : ∀ j, t ≤ j → j ≤ K → v K j (F.pt P k Y) < v K j (F.pt P k X) := by
    refine lev k (fun j r hj hj' => ?_) (fun j r ih hj hj' => ?_) <;> rw [v_pt hj' hk, v_pt hj' hk]
    · rw [e_le r, e_le r]; exact put_dn (ch_lt.2 (.inr ⟨rfl, h⟩)) (hm j hj hj')
    · rw [e_gt r, e_gt r]; exact put_dn (ch_lt.2 (.inr ⟨rfl, ih (by omega) (by omega)⟩)) (hm j hj hj')
  have hg : LogicUnity.CrossRepo.RoadFootLastOne.g K (F.pt P k Y) < LogicUnity.CrossRepo.RoadFootLastOne.g K (F.pt P k X) := by
    rcases kinds hk with c | rfl
    · rw [g_le c, g_le c]; exact add_mono_right (ch_lt.2 (.inr ⟨rfl, h⟩))
    · rw [g_top, g_top]; exact add_mono_right (ch_lt.2 (.inr ⟨rfl, hv K tk le_rfl⟩))
  refine ⟨fun j hj hj' => ?_, fun j hj hj' => dn_later (hm j hj hj'), hg, ?_⟩
  · rcases kinds hj' with c | rfl
    · exact hv j hj c
    · rcases kinds hk with c | rfl
      · rw [t_le c, t_le c]; exact add_mono_right (ch_lt.2 (.inr ⟨rfl, h⟩))
      · rw [t_top, t_top]; exact add_mono_right (ch_lt.2 (.inr ⟨rfl, hg⟩))
  · rcases kinds hk with c | rfl
    · rw [q_le c, q_le c]; exact dn_later (hm K tk le_rfl)
    · rw [q_top, q_top]; exact dn_end (hv K tk le_rfl) (later_fst _ _).le
theorem lo_m {t k X Y} (h : Lo K t X Y) (hk : k ≤ K + 1) : ∀ j, t ≤ j → j ≤ K → Dn (m K j k X) (m K j k Y) := fun j hj hj' => by
  rcases lt_trichotomy k j with r | rfl | r
  · rw [m_lt r, m_lt r]; exact dn_refl _
  · rw [m_eq, m_eq]; exact ⟨(h.v k hj hk).le, fun _ => .inl (h.v k hj hk)⟩
  · by_cases c : k = K + 1 ∧ j = K
    · obtain ⟨rfl, rfl⟩ := c; rw [m_top, m_top]; exact h.q
    · rw [m_gt r c, m_gt r c]; exact h.s j hj hj'
theorem lo_wrap {t k X Y} (tk : t ≤ K) (h : Lo K t X Y) (r : t ≤ k) (hk : k ≤ K + 1) (P) : Lo K t (F.pt P k X) (F.pt P k Y) :=
  lo_in tk hk (h.v k r hk) (lo_m h hk) P
theorem lo_chain {t X Y} (tk : t ≤ K) (h : Lo K t X Y) {A : Ctx} (hA : ∀ f ∈ A, t ≤ f.2 ∧ f.2 ≤ K + 1) : Lo K t (plug A X) (plug A Y) := by
  induction A generalizing X Y with
  | nil => exact h
  | cons f A ih => exact ih (lo_wrap tk h (hA f (by simp)).1 (hA f (by simp)).2 f.1) fun f hf => hA f (by simp [hf])
theorem s_leaf (j S k) : s K j (F.pt S k F.nil) = ((s K j S).1, false) := by
  rw [s_pt, later_ge (by rw [m_nil]; exact nil_le _)]
theorem lo_zero (S) {k} (hk : k ≤ K + 1) : Lo K 0 (F.pt S k F.nil) S := by
  refine ⟨fun j _ hj => ?_, fun j _ _ => by rw [s_leaf]; exact ⟨le_rfl, fun h => absurd h (by simp)⟩, ?_, ?_⟩
  · rcases kinds hj with c | rfl
    · rw [v_pt c hk]; exact lt_put _ _ _
    · rcases kinds hk with c | rfl
      · rw [t_le c]; exact lt_add _ _
      · rw [t_top]; exact lt_add _ _
  · rcases kinds hk with c | rfl
    · rw [g_le c]; exact lt_add _ _
    · rw [g_top]; exact lt_add _ _
  · rcases kinds hk with c | rfl
    · rw [q_le c, later_ge (by rw [m_nil]; exact nil_le _)]; exact ⟨le_rfl, fun h => absurd h (by simp)⟩
    · rw [q_top]; exact dn_end (c := v K K S) (by rw [v_pt le_rfl le_rfl]; exact lt_put _ _ _) (le_max_left _ _)

/-! ## A leaf of kind 0 -/
theorem v_leaf {j S} (h : j ≤ K + 1) : v K j (F.pt S 0 F.nil) = add (v K j S) o := by
  rcases kinds h with c | rfl
  · rw [v_pt c (Nat.zero_le _), e_le (Nat.zero_le _), put_le (by rw [m_nil]; exact nil_le _)]; rfl
  · rw [t_le (Nat.zero_le _)]; rfl
theorem g_leaf {S} : g K (F.pt S 0 F.nil) = add (g K S) o := by rw [g_le (Nat.zero_le _)]; rfl
theorem q_leaf {S} : q K (F.pt S 0 F.nil) = ((q K S).1, false) := by
  rw [q_le (Nat.zero_le _), later_ge (by rw [m_nil]; exact nil_le _)]
theorem dn_of {j a w} (h : M j a w) (n : ℕ) : Dn a (w n) := by
  rcases h with ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
  · exact ⟨(h2 n).le, fun r => h1.elim (fun c => by rw [c] at r; exact absurd r (by simp)) .inr⟩
  · exact ⟨(h2 n).le, fun _ => .inl (h2 n)⟩
theorem below_o {p x} : ∀ g, Nc g → g < ch p (add x o) → g ≤ ch p x := fun g _ h => by
  obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective g
  rcases ch_lt.1 h with h | ⟨rfl, l⟩
  · exact (ch_lt.2 (.inl h)).le
  · exact (RoadFootRowOrder.le_of_lt_succ l).lt_or_eq.elim (fun h => (ch_lt.2 (.inr ⟨rfl, h⟩)).le) fun h => by rw [show X = _ from h]
theorem lt_o {p x} : ch p x < ch p (add x o) := ch_lt.2 (.inr ⟨rfl, lt_add _ _⟩)
theorem v_put {j S k X} (h : j ≤ K) : ∃ e, v K j (F.pt S k X) = put (v K j S) e (m K j k X) := by
  rw [v_up h, up]; split_ifs
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
theorem sv {j} (h : j ≤ K) (X) : (s K j X).1 ≤ v K j X := by
  induction X with
  | nil => exact le_rfl
  | pt S k X ih _ =>
    obtain ⟨e, he⟩ := v_put (K := K) (S := S) (k := k) (X := X) h
    rw [s_pt, later_fst, he]
    exact max_le (ih.trans (lt_put _ _ _).le) (put_seen _ _ _)
theorem v_grow {j S k X} (h : j ≤ K) : v K j S < v K j (F.pt S k X) := by
  obtain ⟨e, he⟩ := v_put (K := K) (S := S) (k := k) (X := X) h
  rw [he]; exact lt_put _ _ _
theorem v_pt' {j S k X} (h : j ≤ K) (hk : k ≤ K + 1) : v K j (F.pt S k X) = put (v K j S) (e K j S k X) (s K j (F.pt S k X)) := by
  rw [v_pt h hk, s_pt, RoadFootRowAll.put_later (sv h S)]
theorem lo_copy (P : F) {p} (hp : p ≤ K + 1) (S : F) (n) : Lo K 0 (F.pt P p (F.pt S 0 F.nil)) (rep P p S n) := by
  have H3 : ∀ j, m K j p (F.pt S 0 F.nil) = ((m K j p S).1, false) ∨ p = j ∧ m K j p (F.pt S 0 F.nil) = (add (m K j p S).1 o, true) := fun j => by
    rcases lt_trichotomy p j with r | rfl | r
    · left; rw [m_lt r, m_lt r]
    · right; rw [m_eq, m_eq, v_leaf hp]; exact ⟨rfl, rfl⟩
    · left
      by_cases c : p = K + 1 ∧ j = K
      · obtain ⟨rfl, rfl⟩ := c; rw [m_top, m_top, q_leaf]
      · rw [m_gt r c, m_gt r c, s_leaf]
  have hs : ∀ j n, Dn (s K j (F.pt P p (F.pt S 0 F.nil))) (s K j (rep P p S n)) := fun j n =>
    dn_of (copy_s (j := j) (w := fun n => s K j (rep P p S n)) rfl (fun _ => rfl) ((H3 j).imp id And.right)) n
  have hp0 : ∀ j, p = j ∧ m K j p (F.pt S 0 F.nil) = (add (m K j p S).1 o, true) → m K j p (F.pt S 0 F.nil) = (add (m K j p S).1 o, true) ∧ o < ch p (add (v K p S) o) := fun j h =>
    ⟨h.2, ch_lt.2 <| by
      rcases Nat.eq_zero_or_pos p with h | h
      · exact .inr ⟨h.symm, (nil_le _).trans_lt (lt_add _ _)⟩
      · exact .inl h⟩
  have hv : ∀ j, j ≤ K → ∀ n, v K j (rep P p S n) < v K j (F.pt P p (F.pt S 0 F.nil)) := by
    refine lev p (fun j r hj n => ?_) (fun j r ih hj n => ?_)
    · refine (copy_v (j := j) (V := v K j P) (d := ch p (v K p S)) (d' := ch p (add (v K p S) o)) (m := m K j p S) (m' := m K j p (F.pt S 0 F.nil)) (w := fun n => v K j (rep P p S n))
        ?_ (fun n => ?_) lt_o below_o ((H3 j).imp id (hp0 j))).lt n |>.trans_eq ?_
      · change v K j (F.pt P p S) = _; rw [v_pt hj hp, e_le r]
      · change v K j (F.pt (rep P p S n) p S) = _; rw [v_pt hj hp, e_le r]
      · rw [v_pt hj hp, e_le r, v_leaf hp]
    · have hr : ∀ n, v K j (rep P p S n) = put (v K j P) (ch (j + 1) (v K (j + 1) (rep P p S n))) (s K j (rep P p S n)) := fun n => by
        induction n with
        | zero => rw [rep, v_pt' hj hp, e_gt r]
        | succ n ihn => rw [rep, v_pt' hj hp, e_gt r, ihn, put_put (ch_lt.2 (.inr ⟨rfl, v_grow (by omega)⟩)), s_pt, later_later]
      rw [hr, v_pt' hj hp, e_gt r]
      exact put_dn (ch_lt.2 (.inr ⟨rfl, ih (by omega) n⟩)) (hs j n)
  have iter : ∀ {f : F → T}, p ≤ K → (∀ S X, f (F.pt S p X) = add (f S) (ch p (v K p X))) → f (rep P p S n) < f (F.pt P p (F.pt S 0 F.nil)) := fun {f} c hf => by
    refine (copy_v (j := 0) (V := f P) (d := ch p (v K p S)) (d' := ch p (add (v K p S) o)) (m := (nil, false)) (m' := (nil, false)) (w := fun n => f (rep P p S n))
      ?_ (fun n => ?_) lt_o below_o (.inl rfl)).lt n |>.trans_eq ?_
    · rw [put_le (nil_le _)]; exact hf _ _
    · rw [put_le (nil_le _)]; exact hf _ _
    · rw [put_le (nil_le _), hf, v_leaf hp]
  have gt : p = K + 1 → ∀ n, g K (rep P p S n) = add (g K P) (ch K (v K K (rep P p S n))) := by
    rintro rfl n
    induction n with
    | zero => rw [rep, g_top]
    | succ n ih => rw [rep, g_top, ih, add_add (ch_lt.2 (.inr ⟨rfl, v_grow le_rfl⟩))]
  have g_grow : ∀ n, p = K + 1 → g K (rep P p S n) < g K (rep P p S (n + 1)) := by
    rintro n rfl
    rw [show rep P (K + 1) S (n + 1) = F.pt (rep P (K + 1) S n) (K + 1) S from rfl, g_top]; exact lt_add _ _
  have hg : g K (rep P p S n) < g K (F.pt P p (F.pt S 0 F.nil)) := by
    rcases kinds hp with c | c
    · exact iter c fun S X => g_le c
    · rw [gt c, c, g_top]; exact add_mono_right (ch_lt.2 (.inr ⟨rfl, c ▸ hv K le_rfl n⟩))
  refine ⟨fun j _ hj => ?_, fun j _ _ => hs j n, hg, ?_⟩
  · rcases kinds hj with c | rfl
    · exact hv j c n
    · rcases kinds hp with c | c
      · exact iter c fun S X => t_le c
      · have tt : ∀ n, v K (K + 1) (rep P p S n) = add (v K (K + 1) P) (ch (K + 1) (g K (rep P p S n))) := fun n => by
          subst c
          induction n with
          | zero => rw [rep, t_top]
          | succ n ih => rw [rep, t_top, ih]; exact add_add (ch_lt.2 (.inr ⟨rfl, g_grow n rfl⟩))
        rw [tt]
        subst c
        rw [t_top]; exact add_mono_right (ch_lt.2 (.inr ⟨rfl, hg⟩))
  · rcases kinds hp with c | c
    · rw [q_le c]
      exact dn_of (copy_s (j := K) (m := m K K p S) (w := fun n => q K (rep P p S n)) (q_le c) (fun _ => q_le c) ((H3 K).imp id And.right)) n
    · subst c
      rw [q_top]
      refine dn_end (hv K le_rfl n) ?_
      clear hg iter
      induction n with
      | zero => rw [rep, q_top, later_fst]
      | succ n ih =>
        rw [rep, q_top, later_fst]
        exact max_le (ih.trans (max_le_max_left _ (v_grow le_rfl).le)) (le_max_right _ _)

/-! ## A leaf of kind i + 1 -/
theorem lo_base (S : F) {i} (hi : i + 1 ≤ K) (Z) : Lo K (i + 1) (F.pt S (i + 1) F.nil) (F.pt S i Z) := by
  have a : ∀ j, i + 1 ≤ j → Dn (m K j (i + 1) F.nil) (m K j i Z) := fun j hj => by
    rw [m_lt (by omega : i < j)]; exact ⟨nil_le _, fun _ => .inr (m_nil _ _)⟩
  have c : ch i (v K i Z) < ch (i + 1) (v K (i + 1) F.nil) := ch_lt.2 (.inl (Nat.lt_succ_self i))
  refine ⟨fun j hj hj' => ?_, fun j hj _ => dn_later (a j hj), ?_, ?_⟩
  · rcases kinds hj' with r | rfl
    · rw [v_pt r (by omega), v_pt r (by omega), e_le (by omega), e_le (by omega)]; exact put_dn c (a j hj)
    · rw [t_le hi, t_le (by omega)]; exact add_mono_right c
  · rw [g_le hi, g_le (by omega)]; exact add_mono_right c
  · rw [q_le hi, q_le (by omega)]; exact dn_later (a K hi)
section leaf
set_option linter.unusedSectionVars false
variable {i : ℕ} (hi : i ≤ K) (S : F) {A : Ctx} (hA : ∀ f ∈ A, i + 1 ≤ f.2 ∧ f.2 ≤ K + 1)
include hi hA
theorem sq_chain {j Z} (hj : j ≤ i) (jK : j < K) :
    Sq (m K j i Z).1 (s K j (plug A (F.pt S (i + 1) F.nil))) (s K j (plug A (F.pt S i Z))) := by
  have : ∀ {X Y}, Sq (m K j i Z).1 (s K j X) (s K j Y) → Sq (m K j i Z).1 (s K j (plug A X)) (s K j (plug A Y)) := by
    clear hi
    induction A with
    | nil => exact id
    | cons f A ih =>
      intro X Y h
      refine ih (fun f hf => hA f (by simp [hf])) ?_
      have hj : j < f.2 := by have := (hA f (by simp)).1
                              omega
      change Sq _ (s K j (F.pt f.1 f.2 X)) (s K j (F.pt f.1 f.2 Y))
      rw [s_pt, s_pt, m_gt hj (by omega) X, m_gt hj (by omega) Y]; exact sq_later h
  refine this ?_
  rw [s_leaf, s_pt]
  refine ⟨.inl rfl, later_fst _ _, fun q => .inl ?_⟩
  rw [later_ge (show (m K j i Z).1 ≤ (s K j S).1 from q)]
theorem s0_chain {j} (hj : j ≤ i) (jK : j < K) : (s K j (plug A S)).1 = (s K j (plug A (F.pt S (i + 1) F.nil))).1 := by
  have : ∀ {X Y}, (s K j X).1 = (s K j Y).1 → (s K j (plug A X)).1 = (s K j (plug A Y)).1 := by
    clear hi
    induction A with
    | nil => exact id
    | cons f A ih =>
      intro X Y h
      refine ih (fun f hf => hA f (by simp [hf])) ?_
      have := (hA f (by simp)).1
      rw [s_pt, s_pt, m_gt (by omega) (by omega), m_gt (by omega) (by omega), later_fst, later_fst, h]
  refine this ?_
  rw [s_leaf]
/-- On levels below i the same is seen. -/
theorem go_s {j} (hj : j < i) (n) : Dn (s K j (plug A (F.pt S (i + 1) F.nil))) (s K j (plug A (it S i A n))) := by
  have Q : ∀ n, _ := fun n => sq_chain hi S hA (Z := plug A (it S i A n)) hj.le (by omega)
  have h1 : ∀ n, (s K j (plug A (it S i A n))).1 = (s K j (plug A (F.pt S (i + 1) F.nil))).1 := fun n => by
    induction n with
    | zero => exact s0_chain hi S hA hj.le (by omega)
    | succ n ih =>
      have := (Q n).2.1
      rw [m_gt hj (by omega), ih, max_self] at this
      exact this
  exact ⟨(h1 n).le, fun r => (Q 0).1.elim (fun c => by rw [c] at r; exact absurd r (by simp)) .inr⟩
/-- Level i, for i < K. -/
theorem go_i (iK : i < K) (n) : v K i (plug A (it S i A n)) < v K i (plug A (F.pt S (i + 1) F.nil)) := by
  induction n with
  | zero => exact (lo_chain (Nat.zero_le _) (lo_zero S (by omega)) fun f hf => ⟨Nat.zero_le _, (hA f hf).2⟩).v i (Nat.zero_le _) (by omega)
  | succ n ih =>
    set Z := plug A (it S i A n) with hZ
    change v K i (plug A (F.pt S i Z)) < _
    obtain ⟨V, e, e', h1, h2, l⟩ : ∃ V e e', v K i (plug A (F.pt S (i + 1) F.nil)) = put V e (s K i (plug A (F.pt S (i + 1) F.nil))) ∧
        v K i (plug A (F.pt S i Z)) = put V e' (s K i (plug A (F.pt S i Z))) ∧ e' < e := by
      clear ih
      rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P, k⟩, rfl⟩
      · refine ⟨v K i S, ch (i + 1) (v K (i + 1) F.nil), ch i (v K i Z), ?_, ?_, ch_lt.2 (.inl (Nat.lt_succ_self i))⟩
        · change v K i (F.pt _ _ _) = _; rw [v_pt' hi (by omega), e_le le_rfl]; rfl
        · change v K i (F.pt _ _ _) = _; rw [v_pt' hi (by omega), e_le (Nat.le_succ i)]; rfl
      · rw [List.concat_eq_append] at hA ⊢
        obtain ⟨hk, hk'⟩ := hA (P, k) (by simp)
        have hk : i + 1 ≤ k := hk
        have hk' : k ≤ K + 1 := hk'
        have b := lo_chain (t := i + 1) iK (lo_base S iK Z) hA
        have b' := lo_chain (t := i + 1) iK (lo_base S iK Z) (A := A) fun f hf => hA f (by simp [hf])
        simp only [plug_app] at b ⊢
        change ∃ V e e', v K i (F.pt P k _) = put V e (s K i (F.pt P k _)) ∧ v K i (F.pt P k _) = put V e' (s K i (F.pt P k _)) ∧ e' < e
        rw [v_pt' hi hk', v_pt' hi hk']
        refine ⟨_, _, _, rfl, rfl, ?_⟩
        rcases hk.lt_or_eq with q | rfl
        · rw [e_gt q, e_gt q]; exact ch_lt.2 (.inr ⟨rfl, b.v (i + 1) le_rfl (by omega)⟩)
        · rw [e_le le_rfl, e_le le_rfl]; exact ch_lt.2 (.inr ⟨rfl, b'.v (i + 1) le_rfl (by omega)⟩)
    obtain ⟨q1, q2, _⟩ := sq_chain hi S hA (Z := Z) (le_refl i) iK
    rw [m_eq] at q2
    rw [h1] at ih
    rw [h1, h2]
    set a := s K i (plug A (F.pt S (i + 1) F.nil))
    set a' := s K i (plug A (F.pt S i Z))
    have hm : a.1 < put V e a := q1.elim (put_seen' _ _) fun h => by rw [h]; exact (nil_le _).trans_lt (lt_put _ _ _)
    obtain ⟨B, hB, hV, _⟩ : ∃ B, put V e a = add B e ∧ V ≤ B ∧ (B = V ∨ B = a.1 ∧ add V e ≤ B) := by
      rcases q1 with q | q
      · exact put_form (.inl q)
      · exact ⟨V, put_le (by rw [q]; exact nil_le _), le_rfl, .inl rfl⟩
    rw [hB] at hm ih ⊢
    exact put_down hV l (by rw [q2]; exact max_lt hm ih)
/-- Down to level 0. -/
theorem go_l (H : ∀ n, v K i (plug A (it S i A n)) < v K i (plug A (F.pt S (i + 1) F.nil))) :
    ∀ d j, j + d = i → ∀ n, v K j (plug A (it S i A n)) < v K j (plug A (F.pt S (i + 1) F.nil)) := by
  intro d
  induction d with
  | zero => rintro j rfl; exact H
  | succ d ih =>
    intro j hj n
    have ih := ih (j + 1) (by omega)
    have hs := go_s hi S hA (show j < i by omega)
    cases n with
    | zero => exact (lo_chain (Nat.zero_le _) (lo_zero S (by omega)) fun f hf => ⟨Nat.zero_le _, (hA f hf).2⟩).v j (Nat.zero_le _) (by omega)
    | succ n =>
      have hs := hs (n + 1)
      have ihn := ih n
      have ih := ih (n + 1)
      change v K j (plug A (F.pt S i (plug A (it S i A n)))) < _
      change Dn _ (s K j (plug A (F.pt S i (plug A (it S i A n))))) at hs
      change v K (j + 1) (plug A (F.pt S i (plug A (it S i A n)))) < _ at ih
      generalize plug A (it S i A n) = Z at *
      clear H
      rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P, k⟩, rfl⟩
      · change v K j (F.pt S i Z) < v K j (F.pt S (i + 1) F.nil)
        rw [v_pt' (by omega) (by omega), v_pt' (by omega) (by omega), e_gt (show j + 1 < i + 1 by omega)]
        refine put_dn ?_ hs
        rcases (show j + 1 ≤ i by omega).lt_or_eq with r | r
        · rw [e_gt r]; exact ch_lt.2 (.inr ⟨rfl, ih⟩)
        · subst r; rw [e_le le_rfl]; exact ch_lt.2 (.inr ⟨rfl, ihn⟩)
      · rw [List.concat_eq_append] at *
        obtain ⟨hk, hk'⟩ := hA (P, k) (by simp)
        have hk : i + 1 ≤ k := hk
        have hk' : k ≤ K + 1 := hk'
        simp only [plug_app] at hs ih ⊢
        change v K j (F.pt P k _) < v K j (F.pt P k _)
        rw [v_pt' (by omega) hk', v_pt' (by omega) hk', e_gt (by omega), e_gt (by omega)]
        exact put_dn (ch_lt.2 (.inr ⟨rfl, ih⟩)) hs
end leaf
/-- Level K, a leaf of kind K + 1 that stops at its point. -/
theorem go_K0 (S : F) (n) : v K K (it S K [] n) < v K K (F.pt S (K + 1) F.nil) := by
  induction n with
  | zero => exact v_grow le_rfl
  | succ n ih =>
    have h1 : v K K (F.pt S (K + 1) F.nil) = add (v K K S) (ch (K + 1) nil) := by
      rw [v_pt le_rfl le_rfl, e_le le_rfl, put_le (by rw [m_nil]; exact nil_le _)]; rfl
    change v K K (F.pt S K (it S K [] n)) < _
    rw [h1] at ih ⊢
    rw [v_pt le_rfl (Nat.le_succ K), e_le (Nat.le_succ K), m_eq]
    exact put_down le_rfl (ch_lt.2 (.inl (Nat.lt_succ_self K))) ih
/-- Level K, a leaf of kind K + 1 that passes one point. -/
theorem go_K1 (P S : F) (n) : v K K (F.pt P (K + 1) (it S K [(P, K + 1)] n)) < v K K (F.pt P (K + 1) (F.pt S (K + 1) F.nil)) := by
  induction n with
  | zero => exact (lo_wrap (t := 0) (Nat.zero_le _) (lo_zero S le_rfl) (Nat.zero_le _) le_rfl P).v K (Nat.zero_le _) (Nat.le_succ K)
  | succ n ih =>
    change v K K (F.pt P (K + 1) (F.pt S K (F.pt P (K + 1) (it S K [(P, K + 1)] n)))) < _
    generalize F.pt P (K + 1) (it S K [(P, K + 1)] n) = Z at *
    have h1 : v K K (F.pt S (K + 1) F.nil) = add (v K K S) (ch (K + 1) nil) := by
      rw [v_pt le_rfl le_rfl, e_le le_rfl, put_le (by rw [m_nil]; exact nil_le _)]; rfl
    have t1 : v K (K + 1) (F.pt S K Z) < v K (K + 1) (F.pt S (K + 1) F.nil) := by
      rw [t_top, t_le le_rfl]; exact add_mono_right (ch_lt.2 (.inl (Nat.lt_succ_self K)))
    have R1 : v K K (F.pt P (K + 1) (F.pt S (K + 1) F.nil)) = put (v K K P) (ch (K + 1) (v K (K + 1) (F.pt S (K + 1) F.nil)))
        (later (q K S) (v K K (F.pt S (K + 1) F.nil), true)) := by rw [v_pt le_rfl le_rfl, e_le le_rfl, m_top, q_top]
    have R2 : v K K (F.pt P (K + 1) (F.pt S K Z)) = put (v K K P) (ch (K + 1) (v K (K + 1) (F.pt S K Z))) (later (q K S) (v K K Z, true)) := by
      rw [v_pt le_rfl le_rfl, e_le le_rfl, m_top, q_le le_rfl, m_eq]
    rw [R1] at ih ⊢
    rw [R2]
    have nb : (later (q K S) (v K K (F.pt S (K + 1) F.nil), true)).2 = false ∨ ¬ RoadFootRowOrder.Big (ch (K + 1) (v K (K + 1) (F.pt S (K + 1) F.nil))) (later (q K S) (v K K (F.pt S (K + 1) F.nil), true)).1 := by
      unfold later; split_ifs
      · exact .inl rfl
      · refine .inr fun b => ?_
        have b := b (ch (K + 1) nil) (by rw [h1]; exact mem_self _ _)
        refine absurd b (not_le.2 (ch_lt.2 (.inr ⟨rfl, ?_⟩)))
        exact (nil_le _).trans_lt t1
    obtain ⟨B, hB, hV, hB'⟩ := put_form (V := v K K P) (e := ch (K + 1) (v K (K + 1) (F.pt S (K + 1) F.nil))) nb
    have seen : (later (q K S) (v K K (F.pt S (K + 1) F.nil), true)).1 < add B (ch (K + 1) (v K (K + 1) (F.pt S (K + 1) F.nil))) := by
      rcases nb with c | c
      · rw [← hB]; exact put_seen' _ _ c
      · by_contra h
        have r : ¬ (later (q K S) (v K K (F.pt S (K + 1) F.nil), true)).1 < add (v K K P) (ch (K + 1) (v K (K + 1) (F.pt S (K + 1) F.nil))) := fun t =>
          h (t.trans_le (RoadFootRowOrder.add_mono_left hV _))
        have := hB
        unfold put at this
        rw [if_neg r, if_neg fun h => c h.2] at this
        rw [← this] at h; exact h (lt_add _ _)
    rw [hB] at ih ⊢
    refine put_down hV (ch_lt.2 (.inr ⟨rfl, t1⟩)) ?_
    rw [later_fst] at seen ⊢
    exact max_lt ((le_max_left _ _).trans_lt seen) ih
end LogicUnity.CrossRepo.RoadFootLastOne
