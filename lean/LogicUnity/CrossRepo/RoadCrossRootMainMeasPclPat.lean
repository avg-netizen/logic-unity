import LogicUnity.CrossRepo.RoadCrossRootMainMeasPclRel

/-!
# The patterns of closed sets for order, sums and products

* `typN v`: all facts of the seven relations between the points named by v. `CopR D x`: x has the facts of D.
* `Sh D`: the closure as a condition on facts. `nm D a`: **the name of the place a, read from the facts** by recursion on the places, without a search.
* `CP D`: **the patterns**: `Sh D`, and D consists of all facts between the names read from D.
* `read`: in every copy the points are the names read from D, after the closed letters are moved.
* `cop_char`: **the copies of D are the increasing choices of closed letters**, with ω fixed if a letter occurs that is not closed.
-/

namespace LogicUnity.CrossRepo.MainMeasPcl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt ren norm norm_dec norm_of_dec val val_norm)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff begs mem_begs codes mem_codes)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Facts -/

/-- The fact is a true one of D. -/
def Tru (D : Dat) (c : Cd) : Prop := (c, true) ∈ D.2

instance (D : Dat) (c : Cd) : Decidable (Tru D c) := by unfold Tru; infer_instance

/-- **All facts between the points named by v.** -/
def typN {I : Type v} [LinearOrder I] (v : List (Tx I)) : Dat :=
  (v.length, (codes 2 v.length).map fun c => (c, decide (tsx c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2))))

theorem mem_typN {I : Type v} [LinearOrder I] {v : List (Tx I)} {f : Cd × Bool} :
    f ∈ (typN v).2 ↔ (f.1.1 < 7 ∧ In v.length f.1) ∧ (f.2 = true ↔ tsx f.1.1 (E v f.1.2.1) (E v f.1.2.2.1) (E v f.1.2.2.2)) := by
  obtain ⟨c, s⟩ := f
  simp only [typN, List.mem_map, mem_codes, Prod.mk.injEq]
  constructor
  · rintro ⟨c', m, rfl, rfl⟩; exact ⟨m, decide_eq_true_iff⟩
  · rintro ⟨m, e⟩
    refine ⟨c, m, rfl, ?_⟩
    cases s
    · exact decide_eq_false fun k => Bool.false_ne_true (e.mpr k)
    · exact decide_eq_true (e.mp rfl)

theorem typN_eq {I : Type v} {I' : Type w} [LinearOrder I] [LinearOrder I'] {v : List (Tx I)} {v' : List (Tx I')} (l : v.length = v'.length)
    (H : ∀ c : Cd, c.1 < 7 → In v.length c → (tsx c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2) ↔ tsx c.1 (E v' c.2.1) (E v' c.2.2.1) (E v' c.2.2.2))) :
    typN v = typN v' := by
  unfold typN
  rw [← l]
  refine Prod.ext rfl (List.map_congr_left fun c hc => ?_)
  have m := mem_codes.mp hc
  exact Prod.ext rfl (decide_eq_decide.mpr (H c m.1 m.2))

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

/-- **The tuple x has the facts of D.** -/
def CopR (D : Dat) (x : Fin D.1 → (times r h).Iter J) : Prop :=
  ∀ f ∈ D.2, ∀ hc : In D.1 f.1, rel r h f.1.1 (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩) ↔ f.2 = true

/-- The tuple continued by 0. -/
noncomputable def px {n : ℕ} (x : Fin n → (times r h).Iter J) (a : ℕ) : (times r h).Iter J := if l : a < n then x ⟨a, l⟩ else ptx r h []

theorem px_eq {n : ℕ} (x : Fin n → (times r h).Iter J) {a : ℕ} (l : a < n) : px r h x a = x ⟨a, l⟩ := dif_pos l

/-- D decides all facts. -/
def Fu (D : Dat) : Prop := ∀ c : Cd, c.1 < 7 → In D.1 c → ∃ s, (c, s) ∈ D.2

theorem typN_full {I : Type v} [LinearOrder I] (v : List (Tx I)) : Fu (typN v) := fun c k hc => by
  by_cases t : tsx c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2)
  · exact ⟨true, mem_typN.mpr ⟨⟨k, hc⟩, iff_of_true rfl t⟩⟩
  · exact ⟨false, mem_typN.mpr ⟨⟨k, hc⟩, iff_of_false Bool.false_ne_true t⟩⟩

theorem copy_tru {D : Dat} (F : Fu D) {x : Fin D.1 → (times r h).Iter J} (H : CopR r h D x) (c : Cd) (k : c.1 < 7) (hc : In D.1 c) :
    Tru D c ↔ rel r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2) := by
  rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2]
  constructor
  · intro t; exact (H _ t hc).mpr rfl
  · intro t
    obtain ⟨s, hs⟩ := F c k hc
    have := (H _ hs hc).mp t
    have e : s = true := this
    subst e; exact hs

theorem copy_typN {I : Type v} [LinearOrder I] (v : List (Tx I)) (x : Fin v.length → (times r h).Iter J) : CopR r h (typN v) x ↔ ∀ c : Cd, c.1 < 7 → In v.length c →
    (rel r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2) ↔ tsx c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2)) := by
  constructor
  · intro H c k hc
    refine (copy_tru r h (typN_full v) H c k hc).symm.trans ?_
    rw [Tru, mem_typN]
    simp only [true_iff]
    exact and_iff_right ⟨k, hc⟩
  · intro H f hf hc
    obtain ⟨⟨k, _⟩, e⟩ := mem_typN.mp hf
    have hc : In v.length f.1 := hc
    have := H f.1 k hc
    rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2] at this
    exact this.trans e.symm

end

/-! ### The closure as a condition on facts, and the names -/

/-- **The closure in the facts.** The places increase, 0 and 1 are there, and every place is 0, 1, a closed letter, or a sum, product or power of earlier places. -/
def Sh (D : Dat) : Prop := (∀ a < D.1, ∀ b < a, Tru D (0, b, a, b)) ∧ (∃ a < D.1, Tru D (1, a, a, a)) ∧
  (∃ a < D.1, Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) ∧ ∀ a < D.1, Tru D (1, a, a, a) ∨ Tru D (5, a, a, a) ∨ (Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) ∨
    (∃ b < a, ∃ c < a, Tru D (1, b, c, a) ∧ Tru D (3, c, c, c)) ∨
    (∃ b < a, ∃ c < a, Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ Tru D (4, c, c, c)) ∨ ∃ b < a, ∃ c < a, Tru D (6, b, c, a)

instance (D : Dat) : Decidable (Sh D) := by unfold Sh; infer_instance

/-- The number of closed letters before the place a. -/
def cnt (D : Dat) (a : ℕ) : ℕ := ((List.range a).filter fun b => Tru D (5, b, b, b)).length

/-- The name from one fact, if the names of the earlier places are given. -/
def wr (D : Dat) (v : List (Tx ℕ)) (a : ℕ) (f : Cd × Bool) : List (Tx ℕ) :=
  if f.2 = true ∧ f.1.2.2.2 = a ∧ f.1.2.1 < a ∧ f.1.2.2.1 < a then
    (if f.1.1 = 1 then [E v f.1.2.1 ++ E v f.1.2.2.1]
      else if f.1.1 = 2 ∧ Tru D (3, f.1.2.1, f.1.2.1, f.1.2.1) ∧ Tru D (3, f.1.2.2.1, f.1.2.2.1, f.1.2.2.1) then
        [[(E v f.1.2.1).flatten ++ (E v f.1.2.2.1).flatten]]
      else if f.1.1 = 6 then [[[mj ((E v f.1.2.2.1).flatten.flatMap Prod.snd).length ((E v f.1.2.1).flatten.head?.getD (none, []))]]] else [])
  else []

/-- The name of the place a, if the names of the earlier places are given. -/
def rd1 (D : Dat) (v : List (Tx ℕ)) (a : ℕ) : Tx ℕ :=
  if Tru D (1, a, a, a) then [] else if Tru D (5, a, a, a) then [[(op (cnt D a), [])]]
    else if Tru D (2, a, a, a) ∧ Tru D (3, a, a, a) then [[]] else (D.2.flatMap (wr D v a)).head?.getD []

/-- The names of the first k places. -/
def rdl (D : Dat) : ℕ → List (Tx ℕ)
  | 0 => []
  | k+1 => rdl D k ++ [rd1 D (rdl D k) k]

/-- **The name of a place.** -/
def nm (D : Dat) (a : ℕ) : Tx ℕ := E (rdl D D.1) a

/-- **The patterns of closed sets.** -/
def CP (D : Dat) : Prop := D = typN (rdl D D.1) ∧ Sh D

instance (D : Dat) : Decidable (CP D) := by unfold CP; infer_instance

theorem rdl_len (D : Dat) : ∀ k, (rdl D k).length = k
  | 0 => rfl
  | k+1 => by rw [rdl, List.length_append, rdl_len D k]; rfl

theorem rdl_E (D : Dat) {a : ℕ} : ∀ {k : ℕ}, a < k → E (rdl D k) a = rd1 D (rdl D a) a
  | 0, l => absurd l (Nat.not_lt_zero _)
  | k+1, l => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp l) with l | rfl
    · rw [← rdl_E D l, rdl, E, E, List.getD_append _ _ _ _ (by rw [rdl_len]; exact l)]
    · rw [rdl, E, List.getD_append_right _ _ _ _ (by rw [rdl_len]), rdl_len, Nat.sub_self]; rfl

theorem nm_eq (D : Dat) {a : ℕ} (ha : a < D.1) : nm D a = rd1 D (rdl D a) a := rdl_E D ha

theorem nm_low (D : Dat) {a b : ℕ} (ha : a < D.1) (hb : b < a) : E (rdl D a) b = nm D b := by rw [nm, rdl_E D hb, rdl_E D (hb.trans ha)]

/-- **How the name of a place is built.** -/
theorem nm_cases {D : Dat} (S : Sh D) {a : ℕ} (ha : a < D.1) : (Tru D (1, a, a, a) ∧ nm D a = []) ∨ (Tru D (5, a, a, a) ∧ nm D a = [[(op (cnt D a), [])]]) ∨
    ((Tru D (2, a, a, a) ∧ Tru D (3, a, a, a)) ∧ nm D a = [[]]) ∨ (∃ b < a, ∃ c < a, Tru D (1, b, c, a) ∧ nm D a = nm D b ++ nm D c) ∨
    (∃ b < a, ∃ c < a, Tru D (2, b, c, a) ∧ Tru D (3, b, b, b) ∧ Tru D (3, c, c, c) ∧ nm D a = [(nm D b).flatten ++ (nm D c).flatten]) ∨
    ∃ b < a, ∃ c < a, Tru D (6, b, c, a) ∧ nm D a = [[mj ((nm D c).flatten.flatMap Prod.snd).length ((nm D b).flatten.head?.getD (none, []))]] := by
  rw [nm_eq D ha]
  unfold rd1
  split_ifs with c1 c2 c3
  · exact .inl ⟨c1, rfl⟩
  · exact .inr (.inl ⟨c2, rfl⟩)
  · exact .inr (.inr (.inl ⟨c3, rfl⟩))
  refine .inr (.inr (.inr ?_))
  have ne : D.2.flatMap (wr D (rdl D a) a) ≠ [] := by
    have go {f : Cd × Bool} {W : Tx ℕ} (hf : f ∈ D.2) (hW : W ∈ wr D (rdl D a) a f) : D.2.flatMap (wr D (rdl D a) a) ≠ [] :=
      List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨f, hf, hW⟩)
    rcases S.2.2.2 a ha with c | c | c | ⟨b, hb, c, hc, t, -⟩ | ⟨b, hb, c, hc, t, t1, t2, -⟩ | ⟨b, hb, c, hc, t⟩
    · exact absurd c c1
    · exact absurd c c2
    · exact absurd c c3
    · refine go t (W := E (rdl D a) b ++ E (rdl D a) c) ?_
      simp [wr, hb, hc]
    · refine go t (W := [(E (rdl D a) b).flatten ++ (E (rdl D a) c).flatten]) ?_
      simp [wr, hb, hc, t1, t2]
    · refine go t (W := [[mj ((E (rdl D a) c).flatten.flatMap Prod.snd).length ((E (rdl D a) b).flatten.head?.getD (none, []))]]) ?_
      simp [wr, hb, hc]
  obtain ⟨W, l, e⟩ := List.exists_cons_of_ne_nil ne
  have m : W ∈ D.2.flatMap (wr D (rdl D a) a) := by rw [e]; exact List.mem_cons_self
  rw [e]
  change (∃ b < a, ∃ c < a, _ ∧ W = _) ∨ (∃ b < a, ∃ c < a, _ ∧ _ ∧ _ ∧ W = _) ∨ ∃ b < a, ∃ c < a, _ ∧ W = _
  obtain ⟨⟨⟨k, b, c, d⟩, s⟩, hf, hW⟩ := List.mem_flatMap.mp m
  unfold wr at hW
  simp only at hW
  split_ifs at hW with q k1 k2 k6
  · obtain ⟨rfl, rfl, hb, hc⟩ := q
    subst k1
    rw [List.mem_singleton.mp hW, nm_low D ha hb, nm_low D ha hc]
    exact .inl ⟨b, hb, c, hc, hf, rfl⟩
  · obtain ⟨rfl, rfl, hb, hc⟩ := q
    obtain ⟨rfl, t1, t2⟩ := k2
    rw [List.mem_singleton.mp hW, nm_low D ha hb, nm_low D ha hc]
    exact .inr (.inl ⟨b, hb, c, hc, hf, t1, t2, rfl⟩)
  · obtain ⟨rfl, rfl, hb, hc⟩ := q
    subst k6
    rw [List.mem_singleton.mp hW, nm_low D ha hb, nm_low D ha hc]
    exact .inr (.inr ⟨b, hb, c, hc, hf, rfl⟩)
  · exact absurd hW List.not_mem_nil
  · exact absurd hW List.not_mem_nil

/-! ### Counting the closed letters -/

theorem cnt_succ (D : Dat) (a : ℕ) : cnt D (a+1) = cnt D a + if Tru D (5, a, a, a) then 1 else 0 := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases c : Tru D (5, a, a, a) <;> simp [c]

theorem cnt_mono (D : Dat) {a b : ℕ} (l : a ≤ b) : cnt D a ≤ cnt D b := by
  induction l with
  | refl => exact le_rfl
  | step _ ih => rw [cnt_succ]; exact ih.trans (Nat.le_add_right _ _)

theorem cnt_lt {D : Dat} {a b : ℕ} (t : Tru D (5, a, a, a)) (l : a < b) : cnt D a < cnt D b := by
  have := cnt_mono D (show a + 1 ≤ b from l)
  rw [cnt_succ, if_pos t] at this; omega

theorem cnt_ex (D : Dat) : ∀ (n k : ℕ), k < cnt D n → ∃ a < n, Tru D (5, a, a, a) ∧ cnt D a = k
  | 0, k, l => absurd l (by simp [cnt])
  | n+1, k, l => by
    by_cases c : k < cnt D n
    · obtain ⟨a, ha, t, e⟩ := cnt_ex D n k c
      exact ⟨a, by omega, t, e⟩
    · rw [cnt_succ] at l
      split_ifs at l with t
      · exact ⟨n, by omega, t, by omega⟩
      · omega

/-- The number of closed letters of the pattern. -/
def nc (D : Dat) : ℕ := cnt D D.1

/-! ### Reading a copy -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type w} [LinearOrder J]

theorem mj_nf (j : ℕ) (t : Nm J) : mj j (nf t) = mj j t := by
  refine (mj_iff (t := t) (t' := mj j (nf t)) (nf_idem _)).mpr ⟨rfl, ?_⟩
  refine Eq.trans ?_ ((mj_iff (t := nf t) (t' := mj j (nf t)) (nf_idem _)).mp rfl).2
  congr 1; exact (val_norm t.2).symm

theorem gx_app {I : Type v} (F : Nm I → Nm J) (A B : Tx I) : gx F (A ++ B) = gx F A ++ gx F B := List.map_append

/-- A letter that is closed. -/
theorem rel5 {p : (times r h).Iter J} (H : IndA r h p ∧ IndM r h p ∧ ClT r h p) : ∃ o : Option J, p = ptx r h [[(o, [])]] := by
  obtain ⟨t, n, rfl⟩ := (letter_iff r h p).mp ⟨H.1, H.2.1⟩
  have := (let_cl r h n).mp H.2.2
  exact ⟨t.1, by congr; exact Prod.ext rfl this⟩

/-- **A copy is given by its closed letters.** -/
theorem read {D : Dat} (F : Fu D) (S : Sh D) {z : Fin D.1 → (times r h).Iter J} (H : CopR r h D z) : ∃ g : ℕ → WithBot J, Mono g (nc D) ∧
    ∀ a < D.1, px r h z a = ptx r h (gx (G g) (nm D a)) ∧ Us g (nc D) (nm D a) := by
  classical
  have T (c : Cd) (k : c.1 < 7) (hc : In D.1 c) := copy_tru r h F H c k hc
  have inc {a b : ℕ} (ha : a < D.1) (l : b < a) : px r h z b < px r h z a := (T (0, b, a, b) (by norm_num) ⟨l.trans ha, ha, l.trans ha⟩).mp (S.1 a ha b l)
  have t3 {a : ℕ} (ha : a < D.1) (t : Tru D (3, a, a, a)) : IndA r h (px r h z a) := (T (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t
  -- the closed letters
  have clo (k : ℕ) : ∃ o : WithBot J, ∀ a < D.1, Tru D (5, a, a, a) → cnt D a = k → px r h z a = ptx r h [[((o : Option J), [])]] := by
    by_cases ex : ∃ a < D.1, Tru D (5, a, a, a) ∧ cnt D a = k
    · obtain ⟨a, ha, t, e⟩ := ex
      obtain ⟨o, ho⟩ := rel5 r h ((T (5, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t)
      refine ⟨o, fun b _ tb eb => ?_⟩
      have : a = b := by
        rcases lt_trichotomy a b with l | l | l
        · have := cnt_lt t l; omega
        · exact l
        · have := cnt_lt tb l; omega
      rw [← this]; exact ho
    · exact ⟨⊥, fun a ha t e => absurd ⟨a, ha, t, e⟩ ex⟩
  choose g hg using clo
  have m : Mono g (nc D) := by
    intro k k' l l'
    obtain ⟨a, ha, t, e⟩ := cnt_ex D D.1 k (l.trans l')
    obtain ⟨b, hb, t', e'⟩ := cnt_ex D D.1 k' l'
    have ab : a < b := by
      by_contra c
      have := cnt_mono D (not_lt.mp c); omega
    have := inc hb ab
    rw [hg k a ha t e, hg k' b hb t' e', let_lt, nlt_lex] at this
    rcases this with c | ⟨-, c⟩
    · exact c
    · exact absurd c (lt_irrefl _)
  refine ⟨g, m, ?_⟩
  have key : ∀ a, a < D.1 → px r h z a = ptx r h (gx (G g) (nm D a)) ∧ (IndA r h (px r h z a) → ∃ L, nm D a = [L]) ∧
      (IndA r h (px r h z a) → IndM r h (px r h z a) → ∃ t, nm D a = [[t]] ∧ nf t = t) ∧ Us g (nc D) (nm D a) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
    intro ha
    rcases nm_cases S ha with ⟨t, e⟩ | ⟨t, e⟩ | ⟨t, e⟩ | ⟨b, hb, c, hc, t, e⟩ | ⟨b, hb, c, hc, t, tb, tc, e⟩ | ⟨b, hb, c, hc, t, e⟩
    · have z0 : px r h z a = ptx r h [] := add_self r h ((T (1, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t)
      have no : ¬ IndA r h (px r h z a) := fun i => lt_irrefl _ (z0 ▸ i.1)
      rw [e]
      exact ⟨z0, fun i => absurd i no, fun i => absurd i no, fun t ht => absurd ht (by simp)⟩
    · rw [e]
      refine ⟨?_, fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl, rfl⟩, fun t' ht => ?_⟩
      · rw [hg _ a ha t rfl]
        change _ = ptx r h [[((g (cr (op (cnt D a)))), [])]]
        rw [cr_op]
      · have : t' = (op (cnt D a), []) := by simpa using ht
        rw [this]
        exact ⟨by rw [cr_op]; exact cnt_lt t ha, fun c => absurd rfl c⟩
    · have i := t3 ha t.2
      obtain ⟨L, nL, eL⟩ := ind_name r h i
      have q := (T (2, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mp t.1
      have q : Mul r h (px r h z a) (px r h z a) (px r h z a) := q
      have z1 : px r h z a = ptx r h [[]] := by
        rw [eL] at q ⊢
        have q := (mul_name r h _ _ _).mp q
        obtain ⟨F', s, g', c1, c2, -⟩ := three r h [L] [L ++ L] []
        rw [eq_fine r h g' c1 c2, evx_one, evx_one, opow_right_inj one_lt_omega0, MainMeasSum.ev_append] at q
        have q0 : ev s L = 0 := by
          have : ev s L + 0 = ev s L + ev s L := by rw [add_zero]; exact q
          exact (add_left_cancel this).symm
        cases L with
        | nil => rfl
        | cons t L => exact absurd q0 (by
            rw [ev]
            refine (lt_of_lt_of_le ?_ le_self_add).ne'
            rw [term_ex fun i hi => (g'.1 i (over_fl c1 _ List.mem_cons_self t List.mem_cons_self i hi)).1]
            exact opow_pos _ omega0_pos)
      rw [e]
      exact ⟨z1, fun _ => ⟨_, rfl⟩, fun _ i => absurd i.1 (by rw [z1]; exact lt_irrefl _), fun t ht => absurd ht (by simp)⟩
    · have hb' := hb.trans ha
      have hc' := hc.trans ha
      obtain ⟨b1, -, -, b4⟩ := ih b hb hb'
      obtain ⟨c1, -, -, c4⟩ := ih c hc hc'
      have q : Add r h (px r h z b) (px r h z c) (px r h z a) := (T (1, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp t
      have no : ¬ IndA r h (px r h z a) := fun i => lt_irrefl _ (i.2 _ (inc ha hb) _ (inc ha hc) _ q)
      refine ⟨?_, fun i => absurd i no, fun i => absurd i no, ?_⟩
      · rw [e, gx_app]; rw [b1, c1] at q; exact add_eq r h q
      · rw [e]; intro t ht
        rw [List.flatten_append] at ht
        exact (List.mem_append.mp ht).elim (b4 t) (c4 t)
    · have hb' := hb.trans ha
      have hc' := hc.trans ha
      obtain ⟨b1, b2, -, b4⟩ := ih b hb hb'
      obtain ⟨c1, c2, -, c4⟩ := ih c hc hc'
      obtain ⟨B, eB⟩ := b2 (t3 hb' tb)
      obtain ⟨C, eC⟩ := c2 (t3 hc' tc)
      have q : Mul r h (px r h z b) (px r h z c) (px r h z a) := (T (2, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp t
      have no : ¬ IndM r h (px r h z a) := fun i => lt_irrefl _ (i.2 _ (inc ha hb) _ (inc ha hc) _ q)
      rw [eB, eC] at e
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at e
      refine ⟨?_, fun _ => ⟨_, e⟩, fun _ i => absurd i no, ?_⟩
      · rw [e]; rw [b1, c1, eB, eC] at q
        exact (mul_eq r h (A := B.map (G g)) (B := C.map (G g)) q).trans (by simp [gx])
      · rw [e]; intro t ht
        have ht : t ∈ B ++ C := by simpa using ht
        rcases List.mem_append.mp ht with ht | ht
        · exact b4 t (by rw [eB]; simpa using ht)
        · exact c4 t (by rw [eC]; simpa using ht)
    · have hb' := hb.trans ha
      have hc' := hc.trans ha
      obtain ⟨b1, -, b3, b4⟩ := ih b hb hb'
      obtain ⟨c1, -, c3, c4⟩ := ih c hc hc'
      have q : PwT r h (px r h z b) (px r h z c) (px r h z a) := (T (6, b, c, a) (by norm_num) ⟨hb', hc', ha⟩).mp t
      obtain ⟨x, j, e1, e2, e3⟩ := id q
      obtain ⟨t, et, nt⟩ := b3 (e1 ▸ indA_one r h _) (e1 ▸ indM_let r h _)
      obtain ⟨w, ew, nw⟩ := c3 (e2 ▸ indA_one r h _) (e2 ▸ indM_let r h _)
      have nG {t : Nm ℕ} (n : nf t = t) : nf (G g t) = G g t := Prod.ext rfl (show norm t.2 = t.2 from congrArg Prod.snd n)
      have k2 : G g w = fn j := by
        rw [c1, ew] at e2
        exact (let_eq r h (nG nw) (fn_nf j)).mp e2
      have k1 : G g t = nf x := by
        rw [b1, et, ptx_nf r h x] at e1
        exact (let_eq r h (nG nt) (nf_idem x)).mp e1
      have w2 : w.2 = List.replicate j 0 := congrArg Prod.snd k2
      have bw := c4 w (by rw [ew]; simp)
      have g0 : g 0 = ⊥ := by
        by_cases c : w.2 = []
        · have w1 : g (cr w.1) = ⊥ := congrArg Prod.fst k2
          by_contra ne
          have : 0 < cr w.1 := Nat.pos_of_ne_zero fun c => ne (by rw [← c]; exact w1)
          have := m 0 _ this bw.1
          rw [w1] at this; exact absurd this (by simp)
        · exact bw.2 c
      have e : nm D a = [[mj j t]] := by
        rw [e, et, ew]; simp [w2]
      rw [e]
      refine ⟨?_, fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl, nf_idem _⟩, fun x' hx => ?_⟩
      · rw [b1, c1, et, ew] at q
        have q : PwT r h (ptx r h [[G g t]]) (ptx r h [[G g w]]) (px r h z a) := q
        rw [k2] at q
        obtain ⟨x', j', f1, f2, f3⟩ := q
        have := fn_inj (((let_eq r h (fn_nf j) (fn_nf j')).mp f2))
        subst this
        rw [f3]
        change _ = ptx r h [[G g (mj j t)]]
        have k3 : G g t = nf x' := by
          rw [ptx_nf r h x'] at f1
          exact (let_eq r h (nG nt) (nf_idem x')).mp f1
        have : G g (mj j t) = mj j (G g t) := rfl
        rw [this, k3, mj_nf]
      · have : x' = mj j t := by simpa using hx
        rw [this]
        exact ⟨(b4 t (by rw [et]; simp)).1, fun _ => g0⟩
  exact fun a ha => ⟨(key a ha).1, (key a ha).2.2.2⟩

/-- There is a letter that is not closed. -/
def Pw (D : Dat) : Prop := ∃ a < D.1, ∃ t ∈ (nm D a).flatten, t.2 ≠ []

theorem gx_id (g : ℕ → WithBot ℕ) (hg : ∀ k, g k = op k) (A : Tx ℕ) : gx (G g) A = A := by
  have : ∀ t : Nm ℕ, G g t = t := fun t => Prod.ext (by change (g (cr t.1) : Option ℕ) = t.1; rw [hg]; exact cr_inj (cr_op _)) rfl
  unfold gx
  rw [show (G g : Nm ℕ → Nm ℕ) = id from funext this]
  simp

/-- The names of a pattern use only its closed letters. -/
theorem nm_low_nc {D : Dat} (P : CP D) : ∀ a < D.1, ∀ t ∈ (nm D a).flatten, cr t.1 < nc D := by
  have r := isRegular_aleph_one.{0}
  have h := aleph0_lt_aleph_one.{0}
  have F : Fu D := by rw [P.1]; exact typN_full _
  have H : CopR r h D (fun a => ptx r h (nm D a)) := by
    have := (copy_typN r h (rdl D D.1) (fun a => ptx r h (E (rdl D D.1) a))).mpr fun c _ hc => by
      rw [px_eq r h _ hc.1, px_eq r h _ hc.2.1, px_eq r h _ hc.2.2]
      exact rel_tsx r h _ _ _ _
    intro f hf hc
    have hf' : f ∈ (typN (rdl D D.1)).2 := P.1 ▸ hf
    exact this f hf' (by change In (rdl D D.1).length f.1; rw [rdl_len]; exact hc)
  obtain ⟨g, -, K⟩ := read r h F P.2 H
  exact fun a ha t ht => ((K a ha).2 t ht).1

/-- **The copies of a pattern** are given by the increasing choices of its closed letters, with ω fixed if there is a letter that is not closed. -/
theorem cop_char {D : Dat} (P : CP D) (z : Fin D.1 → (times r h).Iter J) :
    CopR r h D z ↔ ∃ g : ℕ → WithBot J, Mono g (nc D) ∧ (Pw D → g 0 = ⊥) ∧ z = fun a : Fin D.1 => ptx r h (gx (G g) (nm D a)) := by
  constructor
  · intro H
    have F : Fu D := by rw [P.1]; exact typN_full _
    obtain ⟨g, m, K⟩ := read r h F P.2 H
    refine ⟨g, m, fun ⟨a, ha, t, ht, ne⟩ => ((K a ha).2 t ht).2 ne, funext fun a => ?_⟩
    exact (px_eq r h z a.2).symm.trans (K a a.2).1
  · rintro ⟨g, m, g0, rfl⟩
    have us (a : ℕ) (ha : a < D.1) : Us g (nc D) (nm D a) := fun t ht => ⟨nm_low_nc P a ha t ht, fun ne => g0 ⟨a, ha, t, ht, ne⟩⟩
    intro f hf hc
    have hf' : f ∈ (typN (rdl D D.1)).2 := P.1 ▸ hf
    refine (rel_tsx r h _ _ _ _).trans ?_
    rw [tsx_G m _ (us _ hc.1) (us _ hc.2.1) (us _ hc.2.2)]
    exact (mem_typN.mp hf').2.symm

end

end LogicUnity.CrossRepo.MainMeasPcl
