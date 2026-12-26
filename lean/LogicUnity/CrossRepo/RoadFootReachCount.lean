import LogicUnity.CrossRepo.RoadFootReachMono

/-!
# Only the number of kinds with unlimited reach counts

Same general system as in `RoadFootReachMono`. `I` is the set of kinds (at least 1) with unlimited reach.

* `count_above`: if all other leaves stop at the parent and `I` has `K` elements, every forest has at most the rank of a forest with
  kinds at most `K + 1`, all of them unlimited.
* `count_below`: whatever the other leaves do, every forest with kinds at most `K`, all unlimited, has at most the rank of a forest
  of the given system.
-/

namespace LogicUnity.CrossRepo.RoadFootReachCount
open Relation RoadFootReachMono RoadFootReachMono.F
open Classical

section level
variable (I : Set ℕ)
/-- The number of elements of `I` among `1, …, k`. -/
noncomputable def lv : ℕ → ℕ | 0 => 0 | k + 1 => if k + 1 ∈ I then lv k + 1 else lv k
/-- The distance from the last element of `I`, or from 0. -/
noncomputable def off : ℕ → ℕ | 0 => 0 | k + 1 => if k + 1 ∈ I then 0 else off k + 1
theorem lv_mono : Monotone (lv I) := monotone_nat_of_le_succ fun k => by rw [lv]; split_ifs <;> omega
theorem lv_in {k} (h : k + 1 ∈ I) : lv I (k + 1) = lv I k + 1 := by rw [lv, if_pos h]
theorem lv_out {k} (h : k + 1 ∉ I) : lv I (k + 1) = lv I k := by rw [lv, if_neg h]
theorem lv_card (k) : lv I k = ((Finset.Icc 1 k).filter (· ∈ I)).card := by
  induction k with
  | zero => simp [lv]
  | succ k ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), lv_in I h, ih]
    · rw [lv_out I h, ih]
end level

def adl (P : F) (m : ℕ) : ℕ → F | 0 => P | f + 1 => pt (adl P m f) m nil
theorem adl_emb (P m f) : Emb none (adl nil m f) (adl P m f) := by
  induction f with
  | zero => exact .bot P
  | succ f ih => exact .pt ih le_rfl (.of _ (.refl _))

section code
variable (I : Set ℕ) (pi : F)
/-- The code of a point of kind `k`: for `k` in `I` the point itself; `e + 1` steps above an element of `I`, a point one level higher,
with `e` such leaves and then a point that keeps the contents apart. -/
noncomputable def fr (k : ℕ) (S : F) : Ctx := match off I k with
  | 0 => [(S, lv I k)]
  | e + 1 => [(adl nil (lv I k + 1) e, lv I k), (S, lv I k + 1)]
/-- The code of a forest. All contents begin with the fixed forest `pi`. -/
noncomputable def code : F → F | nil => pi | pt S k X => plug (fr I k (code S)) (code X)
noncomputable def cc : Ctx → Ctx | [] => [] | (P, k) :: C => fr I k (code I pi P) ++ cc C
theorem code_plug (C X) : code I pi (plug C X) = plug (cc I pi C) (code I pi X) := by
  induction C generalizing X with
  | nil => rfl
  | cons f C ih => rw [plug, ih, cc, plug_app]; rfl
theorem cc_app (A B) : cc I pi (A ++ B) = cc I pi A ++ cc I pi B := by
  induction A with
  | nil => rfl
  | cons f A ih => simp only [List.cons_append, cc, ih, List.append_assoc]
end code

theorem cong (D : Ctx) : ∀ {Y Y'} (r), Emb none Y Y' → Emb (some r) (plug D Y) (plug D Y') := by
  induction D with
  | nil => exact fun r h => .of r h
  | cons f D ih => exact fun r h => ih r (.pt (.refl _) le_rfl (.of _ h))
theorem wrapAll {n} (A : Ctx) : (∀ f ∈ A, n ≤ f.2) → ∀ {Z Z'}, Emb (some n) Z Z' → Emb (some n) Z (plug A Z') := by
  induction A with
  | nil => exact fun _ _ _ h => h
  | cons f A ih => exact fun h _ _ e => ih (fun g hg => h g (by simp [hg])) (.wrap f.1 (h f (by simp)) e)

section above
variable {I : Set ℕ} {pi : F}
local notation "T" => Step (Max Set.univ)
/-- `pi` contains what the leaves of kinds in `I` need. -/
def Good (I : Set ℕ) (pi : F) : Prop :=
  ∀ i, i + 1 ∈ I → ∃ r, ∀ C, ReflTransGen T (plug C pi) (plug C (adl r (lv I i + 1) (off I i)))

theorem frames {i A B} (h : Max I (i + 1) A B) : ∃ A' B', cc I pi (A ++ B) = A' ++ B' ∧ Max Set.univ (lv I i + 1) A' B' ∧
    ∀ {Z Z'}, Emb none Z Z' → Emb (some (lv I i)) (plug (cc I pi A) Z) (plug A' Z') := by
  by_cases q : i + 1 ∈ I
  · refine ⟨_, _, cc_app I pi A B, ⟨fun h => absurd trivial h, fun _ => ⟨?_, ?_⟩⟩, fun e => cong _ _ e⟩
    · have hA := (h.2 q).1
      clear h
      induction A with
      | nil => intro f hf; cases hf
      | cons f A ih =>
        intro g hg
        rw [cc] at hg
        rcases List.mem_append.1 hg with hg | hg
        · have h1 := lv_mono I (hA f (by simp))
          rw [lv_in I q] at h1
          unfold fr at hg
          split at hg <;> simp at hg
          · rw [hg]; exact h1
          · rcases hg with rfl | rfl
            · exact h1
            · exact h1.trans (Nat.le_succ _)
        · exact ih (fun g hg => hA g (by simp [hg])) g hg
    · intro f B' e
      cases B with
      | nil => cases e
      | cons g B =>
        have h1 := (h.2 q).2 g B rfl
        have h2 := lv_mono I (Nat.lt_succ_iff.1 h1)
        rw [cc] at e
        unfold fr at e
        split at e <;> (cases e; exact Nat.lt_succ_of_le h2)
  · rw [h.1 q]
    obtain ⟨A', B', e, hm⟩ := ex_max Set.univ (lv I i + 1) (cc I pi ([] ++ B))
    exact ⟨A', B', e, hm, fun e => wrapAll A' (fun f hf => (Nat.le_succ _).trans ((hm.2 trivial).1 f hf)) (.of _ e)⟩

theorem arrive (hp : Good I pi) (C S i) : ∃ r, ReflTransGen T (plug C (plug (fr I (i + 1) S) pi))
    (plug C (pt S (lv I i + 1) (adl r (lv I i + 1) (off I i)))) := by
  by_cases q : i + 1 ∈ I
  · obtain ⟨r, h⟩ := hp i q
    have : fr I (i + 1) S = [(S, lv I i + 1)] := by simp only [fr, off, if_pos q, lv_in I q]
    rw [this]; exact ⟨r, h ((S, lv I i + 1) :: C)⟩
  · have : fr I (i + 1) S = [(adl nil (lv I i + 1) (off I i), lv I i), (S, lv I i + 1)] := by
      simp only [fr, off, if_neg q, lv_out I q]
    rw [this]; exact ⟨nil, eraS ((S, lv I i + 1) :: C) _ _ _⟩

theorem code_sim (hp : Good I pi) {w v} (h : Step (Max I) w v) :
    ∃ u, TransGen T (code I pi w) u ∧ Emb (some 0) (code I pi v) u := by
  have f0 : ∀ S, fr I 0 S = [(S, 0)] := fun S => rfl
  cases h with
  | top =>
    exact ⟨_, TransGen.trans_right (era' [] _ 0 pi) (.single (rem [] _ 0)), .of _ (.refl _)⟩
  | zero P j B S k =>
    rw [code_plug, code_plug]
    have e0 : code I pi (pt S 0 nil) = pt (code I pi S) 0 pi := rfl
    rw [e0, cc]
    refine ⟨_, TransGen.trans_right (era' _ _ 0 pi) ?_, .of _ (.refl _)⟩
    rcases o : off I j with _ | e
    · have h1 : ∀ S, fr I j S = [(S, lv I j)] := fun S => by simp only [fr, o]
      have : code I pi (rep P j S k) = rep (code I pi P) (lv I j) (code I pi S) k := by
        induction k with
        | zero => rw [rep, code, h1]; rfl
        | succ k ih => rw [rep, code, h1, ih]; rfl
      rw [this, h1]; exact .single (.zero _ _ _ _ k)
    · have h1 : ∀ S, fr I j S = [(adl nil (lv I j + 1) e, lv I j), (S, lv I j + 1)] := fun S => by simp only [fr, o]
      have : code I pi (rep P j S k) =
          rep (code I pi P) (lv I j + 1) (pt (adl nil (lv I j + 1) e) (lv I j) (code I pi S)) k := by
        induction k with
        | zero => rw [rep, code, h1]; rfl
        | succ k ih => rw [rep, code, h1, ih]; rfl
      rw [this, h1]
      refine TransGen.trans_right ?_ (.single (.zero (code I pi P) (lv I j + 1) (cc I pi B) _ k))
      exact (ReflTransGen.single (.zero _ _ ((code I pi P, lv I j + 1) :: cc I pi B) (code I pi S) 1)).trans
        ((era' ((code I pi P, lv I j + 1) :: cc I pi B) _ _ _).trans (low _ _ (Nat.zero_le _)))
  | go A B S i k h =>
    rw [code_plug, code_plug]
    have e0 : code I pi (pt S (i + 1) nil) = plug (fr I (i + 1) (code I pi S)) pi := rfl
    rw [e0]
    obtain ⟨r, h1⟩ := arrive hp (cc I pi (A ++ B)) (code I pi S) i
    obtain ⟨A', B', e, hm, R⟩ := frames (pi := pi) h
    rw [e] at h1 ⊢
    rcases o : off I i with _ | d
    · rw [o] at h1
      refine ⟨_, TransGen.trans_right (h1.trans (era' _ _ _ _)) (.single (.go A' B' _ _ k hm)), cong _ _ ?_⟩
      have h2 : ∀ S, fr I i S = [(S, lv I i)] := fun S => by simp only [fr, o]
      induction k with
      | zero => exact .refl _
      | succ k ih => rw [it, it, code, h2, code_plug]; exact .pt (.refl _) le_rfl (R ih)
    · rw [o] at h1
      have hm' : Max Set.univ (lv I i + 1) ((code I pi S, lv I i + 1) :: A') B' :=
        ⟨fun h => absurd trivial h, fun _ => ⟨fun f hf => by
          rcases List.mem_cons.1 hf with rfl | hf
          · exact le_rfl
          · exact (hm.2 trivial).1 f hf, (hm.2 trivial).2⟩⟩
      refine ⟨_, TransGen.trans_right h1 (.single (.go ((code I pi S, lv I i + 1) :: A') B' _ _ k hm')), cong (A' ++ B') _ ?_⟩
      have h2 : ∀ S, fr I i S = [(adl nil (lv I i + 1) d, lv I i), (S, lv I i + 1)] := fun S => by simp only [fr, o]
      induction k with
      | zero => exact .ins _ _ (.refl _)
      | succ k ih =>
        rw [it, it, code, h2, code_plug]
        exact .pt (.refl _) le_rfl (.of _ (.pt (adl_emb _ _ _) le_rfl (R ih)))

theorem code_rank (hp : Good I pi) {w} (h' : Acc (Dn (Max Set.univ)) (code I pi w)) :
    ∃ h : Acc (Dn (Max I)) w, h.rank ≤ h'.rank := by
  induction o : h'.rank using WellFoundedLT.induction generalizing w with
  | _ o ih =>
    subst o
    have st : ∀ v, Dn (Max I) v w → ∃ h : Acc (Dn (Max I)) v, h.rank < h'.rank := fun v s => by
      obtain ⟨u, t, e⟩ := code_sim hp s
      obtain ⟨a, l⟩ := rank_trans h' t
      obtain ⟨b, l'⟩ := rank_mono (I := Set.univ) (fun _ _ _ => max_free) a e
      obtain ⟨c, l''⟩ := ih _ (l'.trans_lt l) b rfl
      exact ⟨c, l''.trans_lt (l'.trans_lt l)⟩
    refine ⟨⟨_, fun v s => (st v s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (st v s).2

/-- All kinds in a forest are at most `b`. -/
def Kd (b : ℕ) : F → Prop | nil => True | pt S k X => Kd b S ∧ k ≤ b ∧ Kd b X
theorem kd_adl {b P m} (h : Kd b P) (hm : m ≤ b) (f) : Kd b (adl P m f) := by
  induction f with
  | zero => exact h
  | succ f ih => exact ⟨ih, hm, trivial⟩
theorem ex_good {K} (hK : ∀ k, lv I k ≤ K) (N) : ∃ pi, Kd (K + 1) pi ∧ ∀ i < N, i + 1 ∈ I →
    ∃ r, ∀ C, ReflTransGen T (plug C pi) (plug C (adl r (lv I i + 1) (off I i))) := by
  induction N with
  | zero => exact ⟨nil, trivial, fun i h => absurd h (by omega)⟩
  | succ N ih =>
    obtain ⟨p, h1, h2⟩ := ih
    refine ⟨adl p (lv I N + 1) (off I N), kd_adl h1 (Nat.succ_le_succ (hK N)) _, fun i hi q => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · obtain ⟨r, h⟩ := h2 i hi q
      have back : ∀ f C, ReflTransGen T (plug C (adl p (lv I N + 1) f)) (plug C p) := fun f C => by
        induction f with
        | zero => exact .refl
        | succ f ih => exact (ReflTransGen.single (rem C _ _)).trans ih
      exact ⟨r, fun C => (back _ C).trans (h C)⟩
    · exact ⟨p, fun C => .refl⟩

/-- **From above.** `s` holds the `K` kinds with unlimited reach, all other leaves stop at the parent (or `Ok` is any rule with less
reach). Then every forest has at most the rank of a forest with kinds at most `K + 1`, all of them with unlimited reach. -/
theorem count_above (s : Finset ℕ) {Ok} (hO : ∀ i A B, Ok i A B → Free (s : Set ℕ) i A B) :
    ∃ c : F → F, ∀ w, Kd (s.card + 1) (c w) ∧
      ∀ a : Acc (Dn (Max Set.univ)) (c w), ∃ b : Acc (Dn Ok) w, b.rank ≤ a.rank := by
  have hK : ∀ k, lv (s : Set ℕ) k ≤ s.card := fun k => by
    rw [lv_card]
    refine Finset.card_le_card fun x hx => ?_
    exact ((@Finset.mem_filter _ _ (_) _ _).1 hx).2
  obtain ⟨p, h1, h2⟩ := ex_good hK (s.sup id)
  have hp : Good (s : Set ℕ) p := fun i hi => h2 i (Nat.lt_of_succ_le (Finset.le_sup (f := id) hi)) hi
  refine ⟨code s p, fun w => ⟨?_, fun a => ?_⟩⟩
  · induction w with
    | nil => exact h1
    | pt S k X i j =>
      have := hK k
      rw [code, fr]
      split
      · exact ⟨i, by omega, j⟩
      · exact ⟨i, by omega, kd_adl (P := nil) trivial (by omega) _, by omega, j⟩
  · obtain ⟨b, l⟩ := code_rank hp a
    obtain ⟨c, l'⟩ := rank_reach hO b
    exact ⟨c, l'.trans l⟩
end above

section below
variable {I : Set ℕ} {Ok : ℕ → Ctx → Ctx → Prop}
/-- Each kind is replaced by the number of elements of `I` up to it. -/
noncomputable def lm (I : Set ℕ) : F → F | nil => nil | pt S k X => pt (lm I S) (lv I k) (lm I X)
noncomputable def lc (I : Set ℕ) (C : Ctx) : Ctx := C.map fun f => (lm I f.1, lv I f.2)
theorem lm_plug (C X) : lm I (plug C X) = plug (lc I C) (lm I X) := by
  induction C generalizing X with
  | nil => rfl
  | cons f C ih => exact ih _
theorem lm_dec (D) : ∀ {w Y}, lm I w = plug D Y → ∃ C X, w = plug C X ∧ lc I C = D ∧ lm I X = Y := by
  induction D with
  | nil => exact fun {w Y} h => ⟨[], w, rfl, rfl, h⟩
  | cons f D ih =>
    obtain ⟨P, n⟩ := f
    intro w Y h
    obtain ⟨C, X, rfl, rfl, h'⟩ := ih h
    clear h
    cases X with
    | nil => cases h'
    | pt S k X => cases h'; exact ⟨(S, k) :: C, X, rfl, rfl, rfl⟩
theorem last_in (k) (h : 0 < lv I k) : ∃ i < k, i + 1 ∈ I ∧ lv I (i + 1) = lv I k := by
  induction k with
  | zero => cases h
  | succ k ih =>
    by_cases q : k + 1 ∈ I
    · exact ⟨k, by omega, q, rfl⟩
    · rw [lv_out I q] at h ⊢
      obtain ⟨i, h1, h2⟩ := ih h; exact ⟨i, by omega, h2⟩

theorem lm_sim (ex : ∀ i C, ∃ A B, C = A ++ B ∧ Ok i A B) (hO : ∀ i ∈ I, ∀ A B, Ok i A B → Max I i A B) {w b b'}
    (hw : lm I w = b) (h : Step (Max Set.univ) b b') : ∃ w', TransGen (Step Ok) w w' ∧ lm I w' = b' := by
  have leaf : ∀ C S n, lm I w = plug C (pt S n nil) → ∃ C' S' k, w = plug C' (pt S' k nil) ∧ lc I C' = C ∧ lm I S' = S ∧
      lv I k = n := fun C S n h => by
    obtain ⟨C', X, rfl, h1, h2⟩ := lm_dec C h
    cases X with
    | nil => cases h2
    | pt S' k X =>
      cases X with
      | nil => cases h2; exact ⟨C', S', k, rfl, h1, rfl, rfl⟩
      | pt => cases h2
  subst hw
  generalize hb : lm I w = b at h
  cases h with
  | top =>
    obtain ⟨C', S', k, rfl, h1, h2, _⟩ := leaf [] _ _ hb
    exact ⟨_, .single (rem' ex C' S' k), by rw [lm_plug, h1, h2]; rfl⟩
  | zero P j B S n =>
    obtain ⟨C', S', k, rfl, h1, rfl, _⟩ := leaf ((P, j) :: B) _ _ hb
    cases C' with
    | nil => cases h1
    | cons f C' =>
      cases h1
      refine ⟨_, TransGen.trans_right (lower ex _ _ (Nat.zero_le k)) (.single (.zero f.1 f.2 C' S' n)), ?_⟩
      rw [lm_plug]
      have : lm I (rep f.1 f.2 S' n) = rep (lm I f.1) (lv I f.2) (lm I S') n := by
        induction n with
        | zero => rfl
        | succ n ih => rw [rep, lm, ih]; rfl
      rw [this]; rfl
  | go A B S n t h =>
    obtain ⟨C', S', k, rfl, h1, rfl, h3⟩ := leaf _ _ _ hb
    obtain ⟨i, hi, q, h4⟩ := last_in (I := I) k (by omega)
    rw [h3, lv_in I q] at h4
    obtain ⟨A', B', rfl, hm⟩ := ex (i + 1) C'
    have hM := (hO _ q _ _ hm).2 q
    have key : ∀ (A' B' A B : Ctx), lc I (A' ++ B') = A ++ B → ((∀ f ∈ A', i + 1 ≤ f.2) ∧ ∀ f D, B' = f :: D → f.2 < i + 1) →
        ((∀ f ∈ A, n + 1 ≤ f.2) ∧ ∀ f D, B = f :: D → f.2 < n + 1) → lc I A' = A ∧ lc I B' = B := by
      intro A'
      induction A' with
      | nil =>
        intro B' A B h1 h2 h3
        cases A with
        | nil => exact ⟨rfl, h1⟩
        | cons f A =>
          exfalso
          cases B' with
          | nil => simp [lc] at h1
          | cons g B' =>
            have h5 := (List.cons.inj h1).1
            have a := h2.2 g B' rfl
            have b := h3.1 f (by simp)
            have := lv_mono I (Nat.lt_succ_iff.1 a)
            rw [← h5] at b; simp only at b; omega
      | cons g A' ih =>
        intro B' A B h1 h2 h3
        have a := lv_mono I (h2.1 g (by simp))
        rw [lv_in I q] at a
        cases A with
        | nil =>
          exfalso
          have b := h3.2 _ _ h1.symm
          simp only at b; omega
        | cons f A =>
          have h5 := (List.cons.inj h1).1
          obtain ⟨h6, h7⟩ := ih B' A B (List.cons.inj h1).2 ⟨fun f hf => h2.1 f (by simp [hf]), h2.2⟩
            ⟨fun f hf => h3.1 f (by simp [hf]), h3.2⟩
          exact ⟨by rw [← h5, ← h6]; rfl, h7⟩
    obtain ⟨rfl, rfl⟩ := key A' B' A B h1 hM (h.2 trivial)
    refine ⟨_, TransGen.trans_right (lower ex _ _ (by omega)) (.single (.go A' B' S' i t hm)), ?_⟩
    have : lm I (it S' i A' t) = it (lm I S') n (lc I A') t := by
      induction t with
      | zero => rfl
      | succ t ih => rw [it, lm, lm_plug, ih]; congr 1; omega
    rw [lm_plug, this, h1]

theorem lm_rank (ex : ∀ i C, ∃ A B, C = A ++ B ∧ Ok i A B) (hO : ∀ i ∈ I, ∀ A B, Ok i A B → Max I i A B) {w}
    (h' : Acc (Dn Ok) w) : ∃ h : Acc (Dn (Max Set.univ)) (lm I w), h.rank ≤ h'.rank := by
  induction o : h'.rank using WellFoundedLT.induction generalizing w with
  | _ o ih =>
    subst o
    have st : ∀ v, Dn (Max Set.univ) v (lm I w) → ∃ h : Acc (Dn (Max Set.univ)) v, h.rank < h'.rank := fun v s => by
      obtain ⟨u, t, rfl⟩ := lm_sim ex hO rfl s
      obtain ⟨a, l⟩ := rank_trans h' t
      obtain ⟨c, l'⟩ := ih _ l a rfl
      exact ⟨c, l'.trans_lt l⟩
    refine ⟨⟨_, fun v s => (st v s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (st v s).2

theorem lv_onto (k) : ∀ n ≤ lv I k, ∃ j, lv I j = n := by
  induction k with
  | zero => exact fun n h => ⟨0, (Nat.le_zero.1 h).symm⟩
  | succ k ih =>
    intro n h
    by_cases q : n ≤ lv I k
    · exact ih n q
    · refine ⟨k + 1, le_antisymm ?_ h⟩
      rw [lv]; split_ifs <;> omega

/-- **From below.** Leaves with a kind in `I` have unlimited reach, the others may do what they like. If `I` has at least `K` elements
up to `k`, every forest with kinds at most `K`, all unlimited, has at most the rank of a forest of this system. -/
theorem count_below (ex : ∀ i C, ∃ A B, C = A ++ B ∧ Ok i A B) (hO : ∀ i ∈ I, ∀ A B, Ok i A B → Max I i A B) {K k}
    (hK : K ≤ lv I k) (b : F) (hb : Kd K b) :
    ∃ w, ∀ a : Acc (Dn Ok) w, ∃ h : Acc (Dn (Max Set.univ)) b, h.rank ≤ a.rank := by
  have : ∃ w, lm I w = b := by
    induction b with
    | nil => exact ⟨nil, rfl⟩
    | pt S n X i j =>
      obtain ⟨S', rfl⟩ := i hb.1
      obtain ⟨X', rfl⟩ := j hb.2.2
      obtain ⟨m, rfl⟩ := lv_onto k n (hb.2.1.trans hK)
      exact ⟨pt S' m X', rfl⟩
  obtain ⟨w, rfl⟩ := this
  exact ⟨w, fun a => lm_rank ex hO a⟩

theorem ex_bd (m : ℕ → ℕ∞) (i) (C : Ctx) : ∃ A B, C = A ++ B ∧ Bd m i A B := by
  suffices h : ∀ (C : Ctx) (n : ℕ∞), ∃ A B, C = A ++ B ∧ (∀ f ∈ A, i ≤ f.2) ∧ (A.length : ℕ∞) ≤ n ∧
      ∀ f B', B = f :: B' → i ≤ f.2 → (A.length : ℕ∞) = n from h C (m i)
  intro C
  induction C with
  | nil => exact fun n => ⟨[], [], rfl, by simp, by simp, by simp⟩
  | cons f C ih =>
    intro n
    by_cases h : i ≤ f.2 ∧ n ≠ 0
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (tsub_add_cancel_of_le (Order.one_le_iff_ne_zero.2 h.2)).symm⟩
      obtain ⟨A, B, rfl, h1, h2, h3⟩ := ih n
      refine ⟨f :: A, B, rfl, ?_, ?_, fun g B' e l => ?_⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact h.1
        · exact h1 g hg
      · push_cast [List.length_cons]; gcongr
      · push_cast [List.length_cons]; rw [h3 g B' e l]
    · refine ⟨[], f :: C, rfl, by simp, by simp, fun g B' e l => ?_⟩
      cases e
      by_contra c
      exact h ⟨l, fun q => c (by simp [q])⟩

/-- **Only the number counts**, for rules with bounds. Leaves with a kind in the finite set `s` have no bound, all others stop at the
parent. Then the ranks lie between those of the unlimited system with kinds at most `s.card` and with kinds at most `s.card + 1`.
The first half holds for arbitrary bounds outside `s`. -/
theorem count (s : Finset ℕ) (h0 : 0 ∉ s) (m : ℕ → ℕ∞) (h1 : ∀ i ∈ s, m i = ⊤) :
    (∀ b, Kd s.card b → ∃ w, ∀ a : Acc (Dn (Bd m)) w, ∃ h : Acc (Dn (Max Set.univ)) b, h.rank ≤ a.rank) ∧
    ((∀ i ∉ s, m i = 0) → ∃ c : F → F, ∀ w, Kd (s.card + 1) (c w) ∧
      ∀ a : Acc (Dn (Max Set.univ)) (c w), ∃ b : Acc (Dn (Bd m)) w, b.rank ≤ a.rank) := by
  constructor
  · refine fun b hb => count_below (I := s) (k := s.sup id) (ex_bd m) (fun i hi A B h => ?_) ?_ b hb
    · refine ⟨fun q => absurd hi q, fun _ => ⟨h.1, fun f B' e => ?_⟩⟩
      by_contra c
      have := h.2.2 f B' e (by omega)
      rw [h1 i hi] at this; simp at this
    · rw [lv_card]
      refine Finset.card_le_card fun x hx => (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, hx⟩
      · exact Nat.one_le_iff_ne_zero.2 fun q => h0 (q ▸ hx)
      · exact Finset.le_sup (f := id) hx
  · exact fun h => count_above s (bd_free fun i hi => h i hi)
end below
end LogicUnity.CrossRepo.RoadFootReachCount
