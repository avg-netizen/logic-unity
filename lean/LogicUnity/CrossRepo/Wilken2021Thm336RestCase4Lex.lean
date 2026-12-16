import LogicUnity.CrossRepo.Wilken2021Thm336RestCase3Lift
/-!
# W19 — Def. 3.35 case 4: the recursive call is `<lex`-below (`case4_lex`)

In case 4 with `n₀ > 0`, `o(α⌢β) = o(h_{β₁}(α↾_{n₀-1}⌢γ))·β`, where `γ = γ_{n₀,m_{n₀}-1}` is the
second-to-last entry of the pivot block `γ^{n₀} = ts^{α_{n₀-1}}(α_{n₀})`, or of
`γ^{n+1} = ts^{αₙ}(β₁)`. By `hOp_shape`, `h_{β₁}(α↾_{n₀-1}⌢γ) = α↾_{n₀-1}⌢(γ,…)`. So it is
enough to show `γ < α_{n₀}` (resp. `γ < β₁ ≤ β`).

`tsAt_bnd` shows that **every entry of `tsτ(a)` is `≤ a` and every non-last entry is `< a`**.
This holds for all `τ` and `a`, with no side conditions, by induction along Def. 3.20 (W16's
`tsBase_bounded` needs `a ∈ [τ, τ^∞) ∩ P`). As a result `case4_lex` holds for every
`α⌢β`, not only on `TS`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-- All entries `≤ a`, all non-last entries `< a`. -/
def Bnd (a : TSOrd) (s : List TSOrd) : Prop := (∀ y ∈ s, y ≤ a) ∧ ∀ y ∈ s.dropLast, y < a

theorem Bnd.mono {a a' : TSOrd} {s : List TSOrd} (h : Bnd a s) (le : a ≤ a') : Bnd a' s :=
  ⟨fun y hy => (h.1 y hy).trans le, fun y hy => (h.2 y hy).trans_le le⟩

theorem tsMult_bnd (t : TSOrd) : ∀ a, Bnd a (tsMult t a) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [tsMult.eq_def]
    dsimp only
    split
    · next h =>
      obtain ⟨A, _⟩ := ih _ h.2
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_append.mp hy with k | k
        · exact (A y k).trans h.2.le
        · rw [List.mem_singleton.mp k]
      · rw [List.dropLast_concat] at hy; exact (A y hy).trans_lt h.2
    · exact ⟨by simp, by simp⟩

theorem tsCandidate_bnd {x b a : TSOrd} (ba : b ≤ a) (xba : x * b ≤ a) :
    Bnd a (tsCandidate x b) := by
  unfold tsCandidate
  split
  · exact (tsMult_bnd x b).mono ba
  · exact ⟨by simpa using xba, by simp⟩

theorem tsCandidate_ne_nil (x b : TSOrd) : tsCandidate x b ≠ [] := by
  unfold tsCandidate
  split
  · rw [tsMult.eq_def]; dsimp only; split <;> simp
  · simp

theorem bnd_append {a p : TSOrd} {u v : List TSOrd} (hu : ∀ y ∈ u, y ≤ p) (pa : p < a)
    (hv : Bnd a v) (vn : v ≠ []) : Bnd a (u ++ v) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases List.mem_append.mp hy with k | k
    · exact (hu y k).trans pa.le
    · exact hv.1 y k
  · rw [List.dropLast_append_of_ne_nil vn] at hy
    rcases List.mem_append.mp hy with k | k
    · exact (hu y k).trans_lt pa
    · exact hv.2 y k

theorem tsInsertRev_bnd (t b : TSOrd) {a p : TSOrd} (pa : p < a) (ba : b ≤ a)
    (xba : ∀ x ≤ p, x * b ≤ a) : ∀ l : List TSOrd, (∀ x ∈ l, x ≤ p) →
      Bnd a (tsInsertRev t b l) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨by simp [tsInsertRev], by simp [tsInsertRev]⟩
  | cons x l ih =>
    intro hl
    cases l with
    | nil => exact tsCandidate_bnd ba (xba x (hl x (by simp)))
    | cons y r =>
      rw [tsInsertRev_cons_cons]
      split
      · refine bnd_append (p := p) (fun z hz => hl z ?_) pa
          (tsCandidate_bnd ba (xba x (hl x (by simp)))) (tsCandidate_ne_nil x b)
        simp only [List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_singleton] at hz
        rcases hz with hz | hz
        · simp [hz]
        · simp [hz]
      · exact ih (fun z hz => hl z (by simp [hz]))

theorem tsJoin_bnd (t : TSOrd) {a p : TSOrd} {s : List TSOrd} (hs : ∀ y ∈ s, y ≤ p) (pa : p < a) :
    Bnd a (tsJoin t (a / p) s) := by
  have da : a / p ≤ a := by
    rcases eq_or_ne p 0 with h | h
    · rw [h, Ordinal.div_zero]; exact zero_le
    · apply Ordinal.div_le_of_le_mul
      simpa using mul_le_mul_of_nonneg_right (Order.one_le_iff_ne_zero.mpr h) (zero_le (a := a))
  have xba : ∀ x ≤ p, x * (a / p) ≤ a := fun x hx =>
    (mul_le_mul_of_nonneg_right hx zero_le).trans (Ordinal.mul_div_le a p)
  unfold tsJoin
  split
  · exact ⟨by simp, by simp⟩
  · next x r e =>
    split
    · refine bnd_append (p := p) hs pa ⟨by simpa using da, by simp⟩ (by simp)
    · refine tsInsertRev_bnd t _ pa da xba _ (fun z hz => hs z ?_)
      have k : z ∈ s.reverse := by rw [e]; exact hz
      simpa using k

/-- **Every entry of `tsτ(a)` is `≤ a`, every non-last entry `< a`** (no side conditions). -/
theorem tsAt_bnd (t : TSOrd) : ∀ a, Bnd a (tsAt t a) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [tsAt]
    split_ifs with h1 h2 h3
    · exact ⟨by simp, by simp⟩
    · exact tsMult_bnd t a
    · exact ⟨by simp, by simp⟩
    · dsimp only
      split
      · next h =>
        exact tsJoin_bnd t (ih _ h).1 h
      · exact ⟨by simp, by simp⟩

theorem tsBase_dropLast_lt (t a : TSOrd) : ∀ y ∈ (tsBase t a).dropLast, y < a :=
  (tsAt_bnd (max t 1) a).2

/-! ### The order drop -/

theorem evalLast_mem {s : List TSOrd} (h : s ≠ []) : evalLast s ∈ s := by
  rcases List.eq_nil_or_concat s with h0 | ⟨s', y, h0⟩
  · exact absurd h0 h
  · rw [List.concat_eq_append] at h0
    subst h0
    simp [evalLast]

/-- The second-to-last entry of a block of length `> 1` is `< a` if the block is `tsτ(a)`. -/
theorem pivot_lt {t a : TSOrd} (h : 1 < (tsBase t a).length) :
    evalLast (tsBase t a).dropLast < a := by
  apply tsBase_dropLast_lt t a
  apply evalLast_mem
  intro e
  have k := congrArg List.length e
  rw [List.length_dropLast] at k
  simp at k
  omega

theorem mnfHead_le_self {b : TSOrd} (pb : IsAddPrincipal b) : mnfHead b ≤ b := by
  have t1 : 1 ≤ mnfTail b := Order.one_le_iff_ne_zero.mpr (mnfTail_principal b).2
  have k := mul_le_mul_of_nonneg_left t1 (zero_le (a := mnfHead b))
  rwa [mul_one, mnf_split pb] at k

/-- **Def. 3.35 case 4: the recursive call is `<lex`-below** `α⌢β`. -/
theorem case4_lex {p : List TSOrd} {b : TSOrd} {r : List TSOrd} (pb : IsAddPrincipal b)
    (c3 : ¬ EvalC3 p b) (hF : evalFourth p b = some r) : SeqLexLT r (p ++ [b]) := by
  unfold evalFourth at hF
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hF
  unfold evalPivot at hz
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hz
  have zf : z ∈ (evalBlocks p b).filter (fun z => decide (1 < z.2.length)) := by
    rw [hys]; simp
  obtain ⟨zm, zl⟩ := List.mem_filter.mp zf
  have zl' : 1 < z.2.length := by simpa using zl
  unfold evalBlocks at zm
  rcases List.mem_append.mp zm with h | h
  · -- a block `γ^i` with `i ≤ n`
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hi
    dsimp only at zl' ⊢
    set rr := p.dropWhile fun a => decide (a = evalRoot a) with hrr
    set m := p.length - rr.length with hm
    obtain ⟨f, hf⟩ : ∃ f : TSOrd → Bool, rr = p.dropWhile f := ⟨_, hrr⟩
    have dr : p.drop m = rr := by
      have e : p.takeWhile f ++ rr = p := by rw [hf]; exact List.takeWhile_append_dropWhile
      have lt : (p.takeWhile f).length = m := by
        have k := congrArg List.length e
        rw [List.length_append] at k
        omega
      have k := List.drop_left (l₁ := p.takeWhile f) (l₂ := rr)
      rw [e, lt] at k
      exact k
    have hd : p.drop (m + i) = rr[i] :: rr.drop (i + 1) := by
      rw [← List.drop_drop, dr]
      exact List.drop_eq_getElem_cons hi
    have hp : p = p.take (m + i) ++ rr[i] :: rr.drop (i + 1) := by
      rw [← hd, List.take_append_drop]
    have ga : rr[i]?.getD 1 = rr[i] := by rw [List.getElem?_eq_getElem hi]; rfl
    rw [ga] at zl' ⊢
    obtain ⟨w, hw⟩ := hOp_shape (mnfHead b) (p.take (m + i))
      (evalLast (tsBase (evalPrev (p.take (m + i)) rr[i]) rr[i]).dropLast)
    rw [hw]
    conv_rhs => rw [hp]
    rw [List.append_assoc, List.cons_append]
    exact SeqLexLT.mid _ (pivot_lt zl') w _
  · -- the final block `γ^{n+1}`
    rw [List.mem_singleton] at h
    subst h
    dsimp only at zl' ⊢
    unfold evalFinalBlock at zl' ⊢
    split_ifs at zl' ⊢ with h1
    · simp at zl'
    · obtain ⟨w, hw⟩ := hOp_shape (mnfHead b) p
        (evalLast (tsBase (evalPrev p b) (mnfHead b)).dropLast)
      rw [hw]
      exact SeqLexLT.mid p ((pivot_lt zl').trans_le (mnfHead_le_self pb)) w []

#print axioms Bnd.mono
#print axioms tsMult_bnd
#print axioms tsCandidate_bnd
#print axioms tsCandidate_ne_nil
#print axioms bnd_append
#print axioms tsInsertRev_bnd
#print axioms tsJoin_bnd
#print axioms tsAt_bnd
#print axioms tsBase_dropLast_lt
#print axioms evalLast_mem
#print axioms pivot_lt
#print axioms mnfHead_le_self
#print axioms case4_lex
end LogicUnity.CrossRepo.Wilken2021
