import RoadMixedCostScript

/-!
# MIXED, COST 6: with equal parts shared the script of a word is small

The tree of a script can be exponentially large (`RoadMixedCostScript`). Here the number of its *different* parts is bounded, and the values of all parts.

* `subs t`: the set of the parts of a script, the exponents included. `ac t`: the nodes outside the exponents.
* `read_ac`: outside the exponents the script of a word with `n` letters has at most `2n+1` nodes. An elimination step enters no exponent.
* `read_subs`: the script has at most `3n²+n+1` different parts.
* `read_val`: the value of every part is a notation whose word has at most `n` letters.

So with a table for the parts the sum of a word is computed with quadratically many additions and multiplications of short notations.
-/

namespace LogicUnity.CrossRepo.RoadMixedCost

open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Script

/-- Nodes outside the exponents. -/
def ac : Script → ℕ
  | .nil => 1
  | .say _ => 1
  | .seq s t => 1 + ac s + ac t
  | .loop s _ => 1 + ac s

/-- The different parts of a script. -/
def subs : Script → Finset Script
  | .nil => {.nil}
  | .say p => {.say p}
  | .seq s t => insert (.seq s t) (subs s ∪ subs t)
  | .loop s a => insert (.loop s a) (subs s ∪ subs a)

variable {i d m n N : ℕ} {s t a x : Script} {w : ℕ → ℕ}

theorem ac_select (i : ℕ) (b : Bool) (s : Script) : ac (select i b s) = ac s := by
  induction s with
  | nil => rfl
  | say p => simp only [select]; split <;> rfl
  | seq s t u v => simp only [select, ac, u, v]
  | loop s a u _ => simp only [select, ac, u]

theorem ac_process (i : ℕ) (t : Script) : ∀ x, ac (process i x t) ≤ ac x + ac t + 1 := by
  induction t with
  | nil => intro x; simp only [process]; omega
  | say p => intro x; simp only [process]; split <;> simp only [ac] <;> omega
  | seq s t u v => intro x; have := u x; have := v (process i x s); simp only [process, ac]; omega
  | loop s a u _ =>
    intro x
    have := u x
    simp only [process]
    split
    · split <;> simp only [ac, ac_select] <;> omega
    · simp only [ac]; omega

/-- **Outside the exponents the script is linear.** -/
theorem read_ac : ∀ (u : List ℕ) (i : ℕ), ac (Script.read i u) ≤ 2 * u.length + 1
  | [], _ => le_rfl
  | p :: u, i => by
    have := ac_process i (Script.read (i + 1) u) (.say p)
    have := read_ac u (i + 1)
    rw [Script.read, List.length_cons]; simp only [ac] at *; omega

theorem self_subs (s : Script) : s ∈ subs s := by cases s <;> simp [subs]

theorem select_subs (i : ℕ) (b : Bool) (s : Script) : ∃ F : Finset Script, F.card ≤ ac s ∧ subs (select i b s) ⊆ subs s ∪ F := by
  induction s with
  | nil => exact ⟨∅, by simp, by simp [select]⟩
  | say p =>
    refine ⟨{.nil}, by simp [ac], ?_⟩
    simp only [select]; split <;> simp [subs]
  | seq s t u v =>
    obtain ⟨F, hF, f⟩ := u; obtain ⟨G, hG, g⟩ := v
    refine ⟨insert (.seq (select i b s) (select i b t)) (F ∪ G), ?_, ?_⟩
    · have := Finset.card_insert_le (.seq (select i b s) (select i b t)) (F ∪ G); have := Finset.card_union_le F G; simp only [ac]; omega
    · intro z hz
      simp only [select, subs, Finset.mem_insert, Finset.mem_union] at hz ⊢
      rcases hz with h | h | h
      · tauto
      · have := f h; simp only [Finset.mem_union] at this; tauto
      · have := g h; simp only [Finset.mem_union] at this; tauto
  | loop s a u _ =>
    obtain ⟨F, hF, f⟩ := u
    refine ⟨insert (.loop (select i b s) a) F, ?_, ?_⟩
    · have := Finset.card_insert_le (.loop (select i b s) a) F; simp only [ac]; omega
    · intro z hz
      simp only [select, subs, Finset.mem_insert, Finset.mem_union] at hz ⊢
      rcases hz with h | h | h
      · tauto
      · have := f h; simp only [Finset.mem_union] at this; tauto
      · tauto

/-- One elimination makes at most three new parts for each node outside the exponents. -/
theorem process_subs (i : ℕ) (t : Script) : ∀ x, ∃ F : Finset Script, F.card ≤ 3 * ac t ∧ subs (process i x t) ⊆ subs x ∪ subs t ∪ F := by
  induction t with
  | nil => intro x; exact ⟨∅, by simp, fun z hz => by simp only [process] at hz; simp [hz]⟩
  | say p =>
    intro x
    refine ⟨{.loop x one, one, .seq x (.say p)}, Finset.card_le_three, fun z hz => ?_⟩
    simp only [process] at hz
    split at hz <;> simp only [subs, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hz ⊢ <;> tauto
  | seq s t u v =>
    intro x
    obtain ⟨F, hF, f⟩ := u x; obtain ⟨G, hG, g⟩ := v (process i x s)
    refine ⟨F ∪ G, by have := Finset.card_union_le F G; simp only [ac]; omega, fun z hz => ?_⟩
    have := g hz
    simp only [subs, Finset.mem_insert, Finset.mem_union] at this ⊢
    rcases this with (h | h) | h
    · have := f h; simp only [Finset.mem_union] at this; tauto
    · tauto
    · tauto
  | loop s a u _ =>
    intro x
    obtain ⟨B, hB, b⟩ := select_subs i true s; obtain ⟨C, hC, c⟩ := select_subs i false s
    simp only [process]
    split
    · split
      · refine ⟨{.loop (.seq x (select i false s)) (.loop (select i true s) a), .seq x (select i false s), .loop (select i true s) a} ∪ (B ∪ C), ?_, fun z hz => ?_⟩
        · have h1 := Finset.card_union_le {Script.loop (.seq x (select i false s)) (.loop (select i true s) a), .seq x (select i false s), .loop (select i true s) a} (B ∪ C)
          have h2 := Finset.card_union_le B C
          have h3 : ({Script.loop (.seq x (select i false s)) (.loop (select i true s) a), .seq x (select i false s), .loop (select i true s) a} : Finset Script).card ≤ 3 := Finset.card_le_three
          simp only [ac]; omega
        · simp only [subs, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hz ⊢
          rcases hz with h | (h | h | h) | (h | h | h)
          · tauto
          · tauto
          · tauto
          · have := c h; simp only [Finset.mem_union] at this; tauto
          · tauto
          · have := b h; simp only [Finset.mem_union] at this; tauto
          · tauto
      · refine ⟨{.seq x (.loop (select i false s) a), .loop (select i false s) a} ∪ C, ?_, fun z hz => ?_⟩
        · have h1 := Finset.card_union_le {Script.seq x (.loop (select i false s) a), .loop (select i false s) a} C
          have h3 : ({Script.seq x (.loop (select i false s) a), .loop (select i false s) a} : Finset Script).card ≤ 2 := Finset.card_le_two
          simp only [ac]; omega
        · simp only [subs, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hz ⊢
          rcases hz with h | h | h | h | h
          · tauto
          · tauto
          · tauto
          · have := c h; simp only [Finset.mem_union] at this; tauto
          · tauto
    · obtain ⟨F, hF, f⟩ := u x
      refine ⟨F, by simp only [ac]; omega, fun z hz => ?_⟩
      have := f hz
      simp only [subs, Finset.mem_insert, Finset.mem_union] at this ⊢
      tauto

/-- **The script of a word with `n` letters has at most `3n²+n+1` different parts.** -/
theorem read_subs : ∀ (u : List ℕ) (i : ℕ), (subs (Script.read i u)).card ≤ 3 * u.length ^ 2 + u.length + 1
  | [], _ => by simp [Script.read, subs]
  | p :: u, i => by
    obtain ⟨F, hF, f⟩ := process_subs i (Script.read (i + 1) u) (.say p)
    have h1 := Finset.card_le_card f
    have h2 := Finset.card_union_le (subs (.say p) ∪ subs (Script.read (i + 1) u)) F
    have h3 := Finset.card_union_le (subs (.say p)) (subs (Script.read (i + 1) u))
    have h4 : (subs (.say p)).card = 1 := rfl
    have h5 := read_ac u (i + 1)
    have h6 := read_subs u (i + 1)
    rw [Script.read, List.length_cons]
    have : 3 * (u.length + 1) ^ 2 = 3 * u.length ^ 2 + 6 * u.length + 3 := by ring
    omega

/-! ### The values of the parts -/

/-- Every part has a value of size at most `N`. -/
def Vb (N : ℕ) (t : Script) : Prop := ∀ s ∈ subs t, pl (cnf s).1 ≤ N

/-- The price of `Pay`, kept for all parts outside the exponents. -/
inductive Hq (w : ℕ → ℕ) (d N : ℕ) : Script → ℕ → Prop
  | nil : Hq w d N .nil 0
  | say (p : ℕ) : Hq w d N (.say p) (w p)
  | seq {s t : Script} {m n : ℕ} : Hq w d N s m → Hq w d N t n → Hq w d N (.seq s t) (m + n)
  | dead {s a : Script} {n : ℕ} : a.live = false → Hq w d N s n → Vb N a → Hq w d N (.loop s a) n
  | loop {s a : Script} {n k : ℕ} : a.live = true → U w d (.loop s a) n → Hq w d N s k → k ≤ n → Vb N a → Hq w d N (.loop s a) n

theorem Hq.pay (h : Hq w d N t n) : Pay w d t n := by
  induction h with
  | nil => exact .nil
  | say p => exact .say p
  | seq _ _ u v => exact .seq u v
  | dead h _ _ u => exact .dead h u
  | loop h u _ _ _ _ => exact .loop h u

/-- The value of a script is at most its price. -/
theorem Pay.value (hw : ∀ p, 1 ≤ w p) (h : Pay w d t n) : pl (cnf t).1 ≤ n := by
  induction h with
  | nil => exact le_rfl
  | say p => exact hw p
  | @seq s t m n _ _ u v =>
    have := rd_add 0 (cnf s).1 (cnf t).1
    rw [rd_zero, rd_zero, rd_zero] at this
    change pl ((cnf s).1 + (cnf t).1) ≤ _; omega
  | @dead s a n h _ u =>
    rw [cnf, GeminiFiniteProofS2.cnf_eq_zero_of_live_false h, GeminiFiniteProofS2.nonote_pow_zero, GeminiFiniteProofS2.nonote_mul_one]; exact u
  | @loop s a n ha hs =>
    by_cases l : s.live = true
    · obtain ⟨y, my, e⟩ := loop_pow l ha
      have c := hs [sft (cnf a) y] (fun z q => by rw [List.mem_singleton.mp q]; exact occ_loop.mpr ⟨y, my, rfl⟩) (List.pairwise_singleton _ _)
      change w y.1 + rd 0 (y.2 + cnf a).1 + 0 ≤ n at c
      have := hw y.1
      rw [rd_zero] at c
      rw [e, pl_pow]; omega
    · have : cnf (.loop s a) = 0 := GeminiFiniteProofS2.cnf_eq_zero_of_live_false (by simpa [live] using l)
      rw [this]; exact Nat.zero_le _

theorem Hq.vb (hw : ∀ p, 1 ≤ w p) (h : Hq w d N t n) : n ≤ N → Vb N t := by
  induction h with
  | nil => intro _ s hs; rw [Finset.mem_singleton.mp hs]; exact Nat.zero_le _
  | say p => intro l s hs; rw [Finset.mem_singleton.mp hs]; exact (hw p).trans l
  | seq h1 h2 u v =>
    intro l s hs
    simp only [subs, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | h | h
    · exact ((Hq.seq h1 h2).pay.value hw).trans l
    · exact u (by omega) s h
    · exact v (by omega) s h
  | dead ha h1 h2 u =>
    intro l s hs
    simp only [subs, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | h | h
    · exact ((Hq.dead ha h1 h2).pay.value hw).trans l
    · exact u l s h
    · exact h2 s h
  | loop ha hu h1 hk h2 u =>
    intro l s hs
    simp only [subs, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | h | h
    · exact ((Pay.loop ha hu).value hw).trans l
    · exact u (hk.trans l) s h
    · exact h2 s h

theorem Hq.select (i : ℕ) (b : Bool) (h : Hq w d N t n) : ∃ k ≤ n, Hq w d N (select i b t) k := by
  induction h with
  | nil => exact ⟨0, le_rfl, .nil⟩
  | say p =>
    simp only [Script.select]; split
    · exact ⟨_, le_rfl, .say p⟩
    · exact ⟨0, Nat.zero_le _, .nil⟩
  | seq _ _ u v =>
    obtain ⟨k, hk, u⟩ := u; obtain ⟨l, hl, v⟩ := v
    exact ⟨k + l, by omega, .seq u v⟩
  | dead ha _ hv u =>
    obtain ⟨k, hk, u⟩ := u
    exact ⟨k, hk, .dead ha u hv⟩
  | loop ha hu _ hkn hv u =>
    obtain ⟨l, hl, u⟩ := u
    refine ⟨_, le_rfl, .loop ha (hu.mono fun y hy => ?_) u (hl.trans hkn) hv⟩
    obtain ⟨z, k', e⟩ := occ_loop.mp hy
    exact occ_loop.mpr ⟨z, ((occ_select i b).mp k').1, e⟩

theorem Hq.process (hw : ∀ p, 1 ≤ w p) (one : w i = 1) (hd : d ≤ i) (ht : Hq w d N t n) : ∀ {x m}, (∀ y ∈ occ x, y.1 < i) → (∀ y ∈ occ t, y.1 ≤ i) → m + n ≤ N →
    Hq w d N x m → Hq w d N (process i x t) (m + n) := by
  induction ht with
  | nil => intro x m _ _ _ h; exact h
  | say p =>
    intro x m lx lt l h
    have P := (Pay.say p).process one hd lx lt h.pay
    simp only [Script.process] at P ⊢
    split at P
    · next e =>
      rw [if_pos e]
      refine .loop rfl P.chains h (Nat.le_add_right _ _) fun s hs => ?_
      rw [Finset.mem_singleton.mp hs]
      have := hw p
      change 1 ≤ N; omega
    · next e => rw [if_neg e]; exact .seq h (.say p)
  | @seq s t k n _ _ u v =>
    intro x m lx lt l h
    have a := u lx (fun y k => lt y (List.mem_append_left _ k)) (by omega) h
    rw [← Nat.add_assoc] at l ⊢
    refine v ?_ (fun y k => lt y (List.mem_append_right _ k)) l a
    intro y k
    rcases occ_process i _ k with ⟨z, k, e⟩ | ⟨z, k, e, f⟩
    · rw [← e]; exact lx z k
    · have := lt z (List.mem_append_left _ k); omega
  | dead ha _ _ u =>
    intro x m lx lt l h
    simp only [Script.process, ha, Bool.false_eq_true, ↓reduceIte]
    rw [occ_dead ha] at lt
    exact u lx lt l h
  | @loop s a n k ha hs h1 hk hv u =>
    intro x m lx lt l h
    have P := (Pay.loop ha hs).process one hd lx lt h.pay
    obtain ⟨c, hc, C⟩ := h1.select i false
    obtain ⟨b, hb, B⟩ := h1.select i true
    have sub : ∀ β, ∀ y ∈ occ (.loop (Script.select i β s) a), y ∈ occ (.loop s a) := fun β y hy => by
      obtain ⟨z, k', e⟩ := occ_loop.mp hy
      exact occ_loop.mpr ⟨z, ((occ_select i β).mp k').1, e⟩
    simp only [Script.process, ha, ↓reduceIte] at P ⊢
    split
    · next q =>
      rw [if_pos q] at P
      refine .loop (by simpa [live] using q) P.chains (.seq h C) (by omega) ?_
      exact (Hq.loop ha (hs.mono (sub true)) B (hb.trans hk) hv).vb hw (by omega)
    · exact .seq h (.loop ha (hs.mono (sub false)) C (hc.trans hk) hv)

theorem Hq.read : ∀ (u : List ℕ) (i N : ℕ), (∀ k (h : k < u.length), u[k] < i + k) → u.length ≤ N → Hq (fun _ => 1) 0 N (Script.read i u) u.length
  | [], _, _, _, _ => .nil
  | p :: u, i, N, sc, l => by
    have sc' : ∀ k (h : k < u.length), u[k] < i + 1 + k := fun k h => by
      have := sc (k + 1) (Nat.succ_lt_succ h); simp only [List.getElem_cons_succ] at this; omega
    have hp : p < i := sc 0 (Nat.succ_pos _)
    rw [List.length_cons] at l ⊢
    have a := Hq.read u (i + 1) N sc' (by omega)
    have b := (Pay.read (w := fun _ => 1) (d := 0) (fun _ _ => rfl) u (i + 1) (Nat.zero_le _) sc').2
    rw [Script.read, Nat.add_comm u.length 1]
    exact a.process (fun _ => le_rfl) rfl (Nat.zero_le _) (fun y k => by rw [List.mem_singleton.mp k]; exact hp)
      (fun y k => Nat.lt_succ_iff.mp (b y k)) (by omega) (.say p)

/-- **The value of every part of the script of a word with `n` letters has a word of at most `n` letters.** -/
theorem read_val (u : List ℕ) (i : ℕ) (sc : ∀ k (h : k < u.length), u[k] < i + k) : Vb u.length (Script.read i u) :=
  (Hq.read u i u.length sc le_rfl).vb (fun _ => le_rfl) le_rfl

#print axioms read_ac
#print axioms read_subs
#print axioms read_val

end LogicUnity.CrossRepo.RoadMixedCost
