import LogicUnity.CrossRepo.RoadPatMatVal

/-!
# From N = 2 on, the standard matrices do not have all values of patterns

`gA = (0,0)(1,1)(1,0)`: x ≤₂ y, x ≤₁ z. Its expansions are the rows of blocks (0,0)(1,1), two points in ≤₂.
`gQ = (0,0)(1,0)(2,1)(1,0)`: a ≤₁ b ≤₂ c, a ≤₁ d. (Further rows are 0.)

* `gap_low`: every `gA[n]` has a smaller value than `gQ`: `a ≤₁ d` copies the pair b, c below a as often as one likes.
* `gap_high`: `gQ` has a smaller value than `gA`: `x ≤₂ y` gives x' ≤₁ x, then `x ≤₁ z` gives a pair ≤₂ between x' and
  x; so x', the pair and x cover `gQ`, below z.
* `gap_val`: so the value of `gQ` is not that of a standard matrix (`gap_two`, `gap_three` for N = 2, 3).
-/

namespace LogicUnity.CrossRepo.PatMat

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push

variable {N : ℕ}

def gA (N : ℕ) : Mx N := [fun _ => 0, fun m => if m.val < 2 then 1 else 0, fun m => if m.val < 1 then 1 else 0]
def gQ (N : ℕ) : Mx N := [fun _ => 0, fun m => if m.val < 1 then 1 else 0,
  fun m => if m.val < 1 then 2 else if m.val < 2 then 1 else 0, fun m => if m.val < 1 then 1 else 0]

theorem Anc.entry {a : ℕ → ℕ → ℕ} {k i j m : ℕ} (h : Anc a k i j) (hm : m < k) : a i m < a j m :=
  (h.mono (show m + 1 ≤ k by omega)).2.1

theorem anc_one {a : ℕ → ℕ → ℕ} {i j : ℕ} (h : i < j) (h0 : a i 0 < a j 0) (h' : ∀ x, i < x → x < j → a i 0 < a x 0) :
    Anc a 1 i j := ⟨h, h0, fun x hx hi _ => h' x hi hx⟩

theorem anc_two {a : ℕ → ℕ → ℕ} {i j : ℕ} (h : j = i + 1) (h0 : a i 0 < a j 0) (h1 : a i 1 < a j 1) : Anc a 2 i j :=
  ⟨anc_one (by omega) h0 fun x _ _ => by omega, h1, fun x _ _ _ => by omega⟩

theorem entA (p m : ℕ) (hm : m < N) : ent (gA N) p m =
    if p = 1 ∧ m < 2 then 1 else if p = 2 ∧ m < 1 then 1 else 0 := by
  rcases p with _ | _ | _ | p <;> simp [ent, gA, hm]

theorem entQ (p m : ℕ) (hm : m < N) : ent (gQ N) p m =
    if p = 1 ∧ m < 1 then 1 else if p = 2 ∧ m < 1 then 2 else if p = 2 ∧ m < 2 then 1
      else if p = 3 ∧ m < 1 then 1 else 0 := by
  rcases p with _ | _ | _ | _ | p <;> simp [ent, gQ, hm]

/-- The blocks (0,0)(1,1), without end. -/
def alt (p m : ℕ) : ℕ := if p % 2 = 1 ∧ m < 2 then 1 else 0

theorem alt_anc {k i j : ℕ} (hk : 1 ≤ k) (h : Anc alt k i j) : k ≤ 2 ∧ i % 2 = 0 ∧ j = i + 1 := by
  have h0 := h.entry (m := 0) hk
  have hl := h.lt
  have e : i % 2 = 0 ∧ j % 2 = 1 := by unfold alt at h0; split_ifs at h0 <;> omega
  refine ⟨?_, e.1, ?_⟩
  · by_contra hc
    have := h.entry (m := 2) (by omega)
    simp [alt] at this
  · by_contra hc
    have h1 := (h.mono (show 0 + 1 ≤ k by omega)).min (show i < i + 2 by omega) (show i + 2 < j by omega)
    unfold alt at h1; split_ifs at h1 <;> omega

theorem root_gA (hN : 2 ≤ N) : root (ent (gA N)) 2 N = some (0, 0) := by
  have p0 : Par (ent (gA N)) 0 0 2 := by
    refine ⟨show 0 < 2 by omega, ?_, fun x hx h0 _ => ?_⟩
    · rw [entA _ _ (by omega), entA _ _ (by omega)]; simp
    · obtain rfl : x = 1 := by omega
      rw [entA _ _ (by omega), entA _ _ (by omega)]; simp
  rcases h : root (ent (gA N)) 2 N with _ | ⟨m, r⟩
  · exact absurd p0 (root_none h 0 (by omega) 0)
  · obtain ⟨h1, h2, h3, -⟩ := root_some h
    simp only at h1 h2 h3
    have := h3.2.1
    rw [entA _ _ h1, entA _ _ h1] at this
    have hm : m = 0 := by split_ifs at this <;> omega
    subst hm
    have hr : r = 0 := by split_ifs at this <;> omega
    rw [hr]

theorem expand_gA_length (hN : 2 ≤ N) (n : ℕ) : (expand (gA N) n).length = 2 * (n + 1) := by
  rw [expand_some (root_gA hN)]; simp [gA]; omega

theorem expand_gA_ent (hN : 2 ≤ N) (n : ℕ) {p m : ℕ} (hp : p < 2 * (n + 1)) (hm : m < N) :
    ent (expand (gA N) n) p m = alt p m := by
  have h2 : p < (expand (gA N) n).length := by rw [expand_gA_length hN]; exact hp
  rw [ent_eq h2 ⟨m, hm⟩, List.getElem_of_eq (expand_some (root_gA hN) n) h2, List.getElem_map, List.getElem_range]
  have e : (gA N).length - 1 = 2 := rfl
  have hq := Nat.mod_lt p (show 0 < 2 by omega)
  simp only [e, Ex, Nat.not_lt_zero, if_false, false_and, Nat.sub_zero, Nat.zero_add, Nat.add_zero]
  rw [entA _ _ hm, alt]
  split_ifs <;> first | rfl | omega

/-- **All expansions of `gA` lie below `gQ`.** -/
theorem gap_low (hN : 2 ≤ N) (n : ℕ) : val (expand (gA N) n) < val (gQ N) := by
  obtain ⟨f, hf, hv⟩ := exists_cov (gQ N)
  have hl : (gQ N).length = 4 := rfl
  rw [hl] at hf hv
  have ad : Rw 1 (f 0) (f 3) := hf.2 1 le_rfl (by omega) 0 3 (by omega) (anc_one (by omega) (by
    rw [entQ _ _ (by omega), entQ _ _ (by omega)]; simp) fun x h0 hx => by
    rw [entQ _ _ (by omega), entQ _ _ (by omega)]
    have : x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl <;> simp)
  have bc : Rw 2 (f 1) (f 2) := hf.2 2 (by omega) hN 1 2 (by omega) (anc_two rfl
    (by rw [entQ _ _ (by omega), entQ _ _ (by omega)]; simp) (by rw [entQ _ _ (by omega), entQ _ _ (by omega)]; simp))
  have l01 := hf.1 0 1 (by omega) (by omega)
  have l12 := hf.1 1 2 (by omega) (by omega)
  have l23 := hf.1 2 3 (by omega) (by omega)
  have key : ∀ t, ∃ g, CovF Rw N alt (2 * t) g ∧ ∀ i < 2 * t, g i < f 0 := by
    intro t
    induction t with
    | zero => exact ⟨fun _ => 0, ⟨fun _ _ _ h => by omega, fun _ _ _ _ _ h => by omega⟩, fun _ h => by omega⟩
    | succ t ih =>
      obtain ⟨g, hg, hga⟩ := ih
      obtain ⟨y', t1, t2, t3, -, t5, -⟩ := reflect hRw (n := 1) le_rfl (fun _ _ _ => trivial)
        (l01.trans (l12.trans l23)) ad (s := 2 * t) (t := 2) (K := N) (fun _ _ _ => trivial) (fun i => g i)
        (fun j => f (1 + j)) (fun i => hga i i.isLt)
        (fun j => by fin_cases j <;> [exact l01.le; exact (l01.trans l12).le])
        (fun j => by fin_cases j <;> [exact l12.trans l23; exact l23])
      have c0 : y' 0 < y' 1 := t3 0 1 l12
      have c1 : Rw 2 (y' 0) (y' 1) := t5 2 (by omega) hN 0 1 bc
      have c2 : Rw 1 (y' 0) (y' 1) := presented_row_down hRw trivial trivial (by omega) c1
      let g' : ℕ → Ord := fun p => if p < 2 * t then g p else if p = 2 * t then y' 0 else y' 1
      have v1 : ∀ p < 2 * t, g' p = g p := fun p hp => if_pos hp
      have v2 : g' (2 * t) = y' 0 := by simp [g']
      have v3 : g' (2 * t + 1) = y' 1 := by simp [g']
      have cs : ∀ p < 2 * (t + 1), p < 2 * t ∨ p = 2 * t ∨ p = 2 * t + 1 := fun p hp => by omega
      refine ⟨g', ⟨fun i j hij hj => ?_, fun k h1 h2 i j hj hij => ?_⟩, fun i hi => ?_⟩
      · rcases cs i (by omega) with hi | rfl | rfl <;> rcases cs j hj with h | rfl | rfl
        · rw [v1 i hi, v1 j h]; exact hg.1 i j hij h
        · rw [v1 i hi, v2]; exact t2 ⟨i, hi⟩ 0
        · rw [v1 i hi, v3]; exact t2 ⟨i, hi⟩ 1
        · omega
        · omega
        · rw [v2, v3]; exact c0
        · omega
        · omega
        · omega
      · obtain ⟨k2, he, rfl⟩ := alt_anc h1 hij
        rcases cs (i + 1) hj with h | h | h
        · rw [v1 i (by omega), v1 _ h]; exact hg.2 k h1 h2 i (i + 1) h hij
        · omega
        · obtain rfl : i = 2 * t := by omega
          rw [v2, v3]
          have : k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl
          · exact c2
          · exact c1
      · rcases cs i hi with h | rfl | rfl
        · rw [v1 i h]; exact hga i h
        · rw [v2]; exact t1 0
        · rw [v3]; exact t1 1
  obtain ⟨g, hg, hga⟩ := key (n + 1)
  have hle : val (expand (gA N) n) ≤ f 0 := by
    refine val_le _ (f := g) ?_ ?_
    · rw [expand_gA_length hN]
      exact hg.congr fun p hp m hm => (expand_gA_ent hN n hp hm).symm
    · rw [expand_gA_length hN]; exact hga
  exact hle.trans_lt (hv 0 (by omega))

/-- **`gQ` lies below `gA`.** -/
theorem gap_high (hN : 2 ≤ N) : val (gQ N) < val (gA N) := by
  obtain ⟨f, hf, hv⟩ := exists_cov (gA N)
  have hl : (gA N).length = 3 := rfl
  rw [hl] at hf hv
  have xz : Rw 1 (f 0) (f 2) := hf.2 1 le_rfl (by omega) 0 2 (by omega) (anc_one (by omega) (by
    rw [entA _ _ (by omega), entA _ _ (by omega)]; simp) fun x h0 hx => by
    rw [entA _ _ (by omega), entA _ _ (by omega)]
    obtain rfl : x = 1 := by omega
    simp)
  have xy : Rw 2 (f 0) (f 1) := hf.2 2 (by omega) hN 0 1 (by omega) (anc_two rfl
    (by rw [entA _ _ (by omega), entA _ _ (by omega)]; simp) (by rw [entA _ _ (by omega), entA _ _ (by omega)]; simp))
  have l01 := hf.1 0 1 (by omega) (by omega)
  have l12 := hf.1 1 2 (by omega) (by omega)
  -- a below x with a ≤₁ x
  obtain ⟨u, u1, -, -, -, -, u6⟩ := reflect hRw (n := 2) (by omega) (fun _ _ _ => trivial) l01 xy (s := 0) (t := 1)
    (K := 0) (fun _ _ _ => trivial) (fun i => i.elim0) (fun _ => f 0) (fun i => i.elim0) (fun _ => le_rfl)
    (fun _ => l01)
  have ax : Rw 1 (u 0) (f 0) := u6 1 le_rfl (by omega) 0 (presented_row_down hRw trivial trivial (by omega) xy)
  have ay : Rw 1 (u 0) (f 1) := row_tr hRw le_rfl trivial ax (presented_row_down hRw trivial trivial (by omega) xy)
  -- a pair ≤₂ between them
  obtain ⟨w, w1, w2, w3, w4, w5, -⟩ := reflect hRw (n := 1) le_rfl (fun _ _ _ => trivial) (l01.trans l12) xz (s := 1)
    (t := 2) (K := 2) (fun _ _ _ => trivial) (fun _ => u 0) (fun j => f j) (fun _ => u1 0)
    (fun j => by fin_cases j <;> [exact le_rfl; exact l01.le])
    (fun j => by fin_cases j <;> [exact l01.trans l12; exact l12])
  have ab : Rw 1 (u 0) (w 0) := w4 1 le_rfl (by omega) 0 0 ax
  have ac : Rw 1 (u 0) (w 1) := w4 1 le_rfl (by omega) 0 1 ay
  have bc : Rw 2 (w 0) (w 1) := w5 2 (by omega) le_rfl 0 1 xy
  have bc1 : Rw 1 (w 0) (w 1) := presented_row_down hRw trivial trivial (by omega) bc
  have m1 : u 0 < w 0 := w2 0 0
  have m2 : w 0 < w 1 := w3 0 1 l01
  have m3 : w 1 < f 0 := w1 1
  let g : ℕ → Ord := fun p => if p = 0 then u 0 else if p = 1 then w 0 else if p = 2 then w 1 else f 0
  have g0 : g 0 = u 0 := by simp [g]
  have g1 : g 1 = w 0 := by simp [g]
  have g2 : g 2 = w 1 := by simp [g]
  have g3 : g 3 = f 0 := by simp [g]
  have hQ : (gQ N).length = 4 := rfl
  have cov : CovF Rw N (ent (gQ N)) (gQ N).length g := by
    rw [hQ]
    refine ⟨fun i j hij hj => ?_, fun k h1 h2 i j hj hij => ?_⟩
    · interval_cases j <;> interval_cases i <;> simp only [g0, g1, g2, g3]
      · exact m1
      · exact m1.trans m2
      · exact m2
      · exact u1 0
      · exact m2.trans m3
      · exact m3
    · have hlt := hij.lt
      have e0 := hij.entry (m := 0) h1
      rw [entQ _ _ (by omega), entQ _ _ (by omega)] at e0
      have k2 : k ≤ 2 := by
        by_contra hc
        have := hij.entry (m := 2) (by omega)
        rw [entQ _ _ (by omega), entQ _ _ (by omega)] at this
        simp at this
      have e1 : k = 2 → i = 1 ∧ j = 2 := fun hk => by
        have h' := hij.entry (m := 1) (by omega)
        rw [entQ _ _ (by omega), entQ _ _ (by omega)] at h'
        have hj2 : j = 2 := by split_ifs at h' <;> omega
        refine ⟨?_, hj2⟩
        by_contra hi
        obtain rfl : i = 0 := by omega
        subst hk hj2
        have h3 := hij.min (show 0 < 1 by omega) (show Anc (ent (gQ N)) 1 1 2 from
          anc_one (by omega) (by rw [entQ _ _ (by omega), entQ _ _ (by omega)]; simp) fun x _ _ => by omega)
        rw [entQ _ _ (by omega), entQ _ _ (by omega)] at h3
        simp at h3
      have hk : k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl
      · interval_cases j <;> interval_cases i <;> simp only [g0, g1, g2, g3]
        · exact ab
        · exact ac
        · exact bc1
        · exact ax
        · simp at e0
        · simp at e0
      · obtain ⟨rfl, rfl⟩ := e1 rfl
        rw [g1, g2]; exact bc
  refine (val_le _ cov (γ := f 1) fun i hi => ?_).trans_lt (hv 1 (by omega))
  rw [hQ] at hi
  interval_cases i <;> simp only [g0, g1, g2, g3]
  · exact (u1 0).trans l01
  · exact (m2.trans m3).trans l01
  · exact m3.trans l01
  · exact l01

/-- **No standard matrix has the value of `gQ`.** -/
theorem gap_val (hN : 2 ≤ N) (hA : Std N (gA N)) {M : Mx N} (hM : Std N M) : val M ≠ val (gQ N) := by
  rcases std_total hM hA with h | rfl | h
  · rcases Relation.TransGen.tail'_iff.1 h with ⟨B, h1, -, n, rfl⟩
    have : val M ≤ val (expand (gA N) n) := by
      rcases le_iff.1 h1 with rfl | h1
      · exact le_rfl
      · exact (val_lt h1).le
    exact (this.trans_lt (gap_low hN n)).ne
  · exact (gap_high hN).ne'
  · exact ((gap_high hN).trans (val_lt h)).ne'

theorem std_gA_two : Std 2 (gA 2) := by
  have h : gA 2 = expand (expand (expand (expand (expand (expand (chain 2 2) 1) 1) 0) 1) 1) 0 := by decide
  rw [h]; exact .expand _ (.expand _ (.expand _ (.expand _ (.expand _ (.expand _ (.chain 2))))))

theorem std_gA_three : Std 3 (gA 3) := by
  have h : gA 3 = expand (expand (expand (expand (expand (expand (expand (chain 3 1) 2) 1) 1) 0) 1) 1) 0 := by decide
  rw [h]; exact .expand _ (.expand _ (.expand _ (.expand _ (.expand _ (.expand _ (.expand _ (.chain 1)))))))

/-- **For N = 2 and N = 3 there is a pattern whose value is not that of a standard matrix.** -/
theorem gap_two : ∃ c, pattern 2 c ∧ ∀ M, Std 2 M → val M ≠ canonicalValue 2 c :=
  ⟨code (gQ 2), pattern_code _, fun _ hM => gap_val le_rfl std_gA_two hM⟩

theorem gap_three : ∃ c, pattern 3 c ∧ ∀ M, Std 3 M → val M ≠ canonicalValue 3 c :=
  ⟨code (gQ 3), pattern_code _, fun _ hM => gap_val (by omega) std_gA_three hM⟩

#print axioms gap_two
#print axioms gap_three

end LogicUnity.CrossRepo.PatMat
