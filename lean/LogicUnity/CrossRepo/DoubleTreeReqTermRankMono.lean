import LogicUnity.CrossRepo.DoubleTreeRequestGrammar
import LogicUnity.Lanes.AstraA3.Rank
import R1Calculator

/-!
# DOUBLETREE: Rank-Reversal Obstruction for `ReqTermCover` on Well-Scoped Request Terms

Settles `ROADMAP.md` Queue target `DOUBLETREE` (the `ReqTermCover` half, after A-R1538
`DoubleTreeRequestGrammar`):

1. **Explicit well-scoped counterexample pair (`counter0`, `counter1`).**
   In `DotConeForest.Roots`, `counter0` and `counter1` are both well-scoped (`Ok Top 0`),
   satisfy `ReqTermCover counter0 counter1` (their `toGTree` encodings agree everywhere
   except at the innermost `.req 0 .nil .nil` vs `.req 1 .nil .nil`, with `0 ≤ 1`),
   and have exact raw ranks `α` and `β` (via one `Move.reqLeaf` step into the
   request-free `AstraA3` fragment and `AstraA3.Term.rank`) with **`β < α`**.
   Hence `ReqTermCover` is **not** rank-monotone on well-scoped request terms
   (`reqTermCover_not_rank_monotone`).

2. **Arbitrary captured-list family (`counterTerm (ofOrdinary x)`).**
   For every nonempty ordinary forest `x : F`, `ReqTermCover (counterTerm (ofOrdinary x) 0)
   (counterTerm (ofOrdinary x) 1)` holds while raw rank strictly reverses.

3. **General no-go for every WQO leaf order `R` on `ℕ` (`no_wqo_gEmb_rank_monotone`).**
   For any well-quasi-order `R : ℕ → ℕ → Prop` on `ℕ`, there exist `m < n` with `R m n`
   and `R 0 0`. Placing a nonempty captured list at outer frame `m` and `.nil` at inner
   frame `n` inside `n + 1` nested `.unit`/`.mark`/`.node` frames yields well-scoped
   `nestedTerm m n m` and `nestedTerm m n n` related by `GEmb R (toGTree ·) (toGTree ·)`
   whose exact raw ranks strictly reverse. Thus no WQO leaf preorder `R` on `toGTree`
   can simultaneously be a WQO and rank-monotone on well-scoped request terms.
-/

namespace LogicUnity.CrossRepo.DoubleTreeReqTermRankMono

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes
open LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)
open LogicUnity.CrossRepo.DotConeForest
open LogicUnity.CrossRepo.DoubleTreeRequestGrammar
open LogicUnity.CrossRepo.RnRespectingForestWQO
open scoped Ordinal

/-! ### 1. Exact Bridge from Request-Free `DotConeForest` Terms to `AstraA3` Terms -/

/-- Embed an `AstraA3.Term z` (`.nil`, `.node`, `.unit`, `.mark`, `.copy`) into
`DotConeForest.Term z` (mapping `AstraA3.Term.copy b` to `DotConeForest.Term.copy b .nil`). -/
def ofAstra : {z : Zone} → AstraA3.Term z → DotConeForest.Term z
  | _, .nil => .nil
  | _, .node i k => .node (ofAstra i) (ofAstra k)
  | _, .unit i l => .unit (ofAstra i) (ofAstra l)
  | _, .mark l b => .mark (ofAstra l) (ofAstra b)
  | _, .copy b => .copy (ofAstra b) .nil

theorem ofAstra_width : ∀ {z : Zone} (t : AstraA3.Term z), (ofAstra t).width = t.word.size
  | _, .nil => rfl
  | _, .node i k => by
    simp [ofAstra, DotConeForest.Term.width, AstraA3.Term.word, AstraA3.Word.join,
      AstraA3.Word.headed, ofAstra_width i, ofAstra_width k]
    omega
  | _, .unit i l => by
    simp [ofAstra, DotConeForest.Term.width, AstraA3.Term.word, AstraA3.Word.join,
      AstraA3.Word.headed, ofAstra_width i, ofAstra_width l]
    omega
  | _, .mark l b => by
    simp [ofAstra, DotConeForest.Term.width, AstraA3.Term.word, AstraA3.Word.join,
      AstraA3.Word.headed, ofAstra_width l, ofAstra_width b]
    omega
  | _, .copy b => by
    simp [ofAstra, DotConeForest.Term.width, AstraA3.Term.word, AstraA3.Word.join,
      AstraA3.Word.headed, AstraA3.Word.empty, ofAstra_width b]

/-- Request-free `AstraA3` terms emit the exact same raw Qi rows in `DotConeForest`. -/
theorem ofAstra_emit : ∀ {z : Zone} (t : AstraA3.Term z) (e : Regs) (st : List Fr) (j : ℕ),
    (ofAstra t).word.emit e st j = t.word.emit e j
  | _, .nil, _, _, _ => rfl
  | _, .node i k, e, st, j => by
    simp only [ofAstra, DotConeForest.Term.word, FWord.join, FWord.headed,
      DotConeForest.Term.word_size, ofAstra_width, AstraA3.Term.word, AstraA3.Word.join,
      AstraA3.Word.headed, Head.row, Head.down, AstraA3.Tag.row, AstraA3.Tag.down]
    rw [ofAstra_emit i, ofAstra_emit k]
  | _, .unit i l, e, st, j => by
    simp only [ofAstra, DotConeForest.Term.word, FWord.join, FWord.headed,
      DotConeForest.Term.word_size, ofAstra_width, AstraA3.Term.word, AstraA3.Word.join,
      AstraA3.Word.headed, Head.row, Head.down, AstraA3.Tag.row, AstraA3.Tag.down]
    rw [ofAstra_emit i, ofAstra_emit l]
  | _, .mark l b, e, st, j => by
    simp only [ofAstra, DotConeForest.Term.word, FWord.join, FWord.headed,
      DotConeForest.Term.word_size, ofAstra_width, AstraA3.Term.word, AstraA3.Word.join,
      AstraA3.Word.headed, Head.row, Head.down, AstraA3.Tag.row, AstraA3.Tag.down]
    rw [ofAstra_emit l, ofAstra_emit b]
  | _, .copy b, e, st, j => by
    simp only [ofAstra, DotConeForest.Term.word, FWord.join, FWord.headed, FWord.empty,
      DotConeForest.Term.word_size, ofAstra_width, AstraA3.Term.word, AstraA3.Word.join,
      AstraA3.Word.headed, AstraA3.Word.empty, Head.row, Head.down, AstraA3.Tag.row,
      AstraA3.Tag.down]
    rw [ofAstra_emit b]

theorem ofAstra_rows (t : AstraA3.Roots) : (ofAstra t).rows = t.rows := by
  simp only [DotConeForest.Term.rows, AstraA3.Term.rows, ofAstra_emit]

theorem ofAstra_lift : ∀ {z : Zone} (t : AstraA3.Term z) (a δ : ℕ),
    (ofAstra t).lift a δ = ofAstra t
  | _, .nil, _, _ => rfl
  | _, .node i k, a, δ => by simp [ofAstra, DotConeForest.Term.lift, ofAstra_lift i, ofAstra_lift k]
  | _, .unit i l, a, δ => by simp [ofAstra, DotConeForest.Term.lift, ofAstra_lift i, ofAstra_lift l]
  | _, .mark l b, a, δ => by simp [ofAstra, DotConeForest.Term.lift, ofAstra_lift l, ofAstra_lift b]
  | _, .copy b, a, δ => by simp [ofAstra, DotConeForest.Term.lift, ofAstra_lift b]

/-- Lift an `DotConeForest.Term.Move [] none t u` to exact `HasRankRaw` transfer. -/
theorem rank_of_root_move {t u : Roots} (hm : DotConeForest.Term.Move [] none t u)
    (ht : t.Ok Top 0) {α : Ordinal.{0}} (hu : HasRankRaw u.rows α) :
    HasRankRaw t.rows α := by
  let c : Cursor := ⟨[], emptyRegs, []⟩
  have hb : c.Bounded := by
    have h3 := c.start_ge
    refine ⟨?_, by simp [c]⟩
    change 0 < c.start ∧ 0 < c.start ∧ 0 < c.start ∧ 0 < c.start
    omega
  have hc : Placed .roots [] none Top c :=
    ⟨⟨hb, by simp [c], by simp, fun _ => rfl, by simp, by simp, by simp⟩, rfl,
      fun r h => by simp at h, fun _ h => h.elim, by simp, by simp, by simp⟩
  have hs : Stable (base ++ []) := stable_of_local (by decide)
  obtain ⟨k, _, hM⟩ := hm.raw hc ht hs
  have ht_eq : c.read t = t.rows := by
    simp [c, DotConeForest.Term.rows, Cursor.read, Cursor.extra, Cursor.start, Cursor.front, base]
  have hu_eq : c.read u = u.rows := by
    simp [c, DotConeForest.Term.rows, Cursor.read, Cursor.extra, Cursor.start, Cursor.front, base]
  rw [ht_eq, hu_eq] at hM
  exact rank_of_moves hM hu

/-! ### 2. Nested Unit-Mark Frames and Strict Monotonicity in the Innermost Body -/

/-- Wrap a `DotConeForest.Body` inside a stack of `k` nested `.unit` / `.mark` / `.node`
frames, where frame `d` (`0 ≤ d < k`) captures `cap d : Items`. -/
def dotFrames (cap : ℕ → Items) : ℕ → ℕ → DotConeForest.Body → DotConeForest.Items
  | d, 0, b => .unit (cap d) (.mark .nil b)
  | d, rem + 1, b => .unit (cap d) (.mark .nil (.node .nil (dotFrames cap (d + 1) rem b)))

/-- The root wrapper `.node .nil (.node .nil (dotFrames cap 0 n b))` (has `n + 1` frames `0..n`). -/
def dotWrap (cap : ℕ → Items) (n : ℕ) (b : DotConeForest.Body) : Roots :=
  .node .nil (.node .nil (dotFrames cap 0 n b))

/-- Request-free `AstraA3` counterpart of `dotFrames`. -/
def astraFrames (cap : ℕ → AstraA3.Items) : ℕ → ℕ → AstraA3.Body → AstraA3.Items
  | d, 0, b => .unit (cap d) (.mark .nil b)
  | d, rem + 1, b => .unit (cap d) (.mark .nil (.node .nil (astraFrames cap (d + 1) rem b)))

def astraWrap (cap : ℕ → AstraA3.Items) (n : ℕ) (b : AstraA3.Body) : AstraA3.Roots :=
  .node .nil (.node .nil (astraFrames cap 0 n b))

theorem ofAstra_astraFrames (cap : ℕ → AstraA3.Items) :
    ∀ (d rem : ℕ) (b : AstraA3.Body),
      ofAstra (astraFrames cap d rem b) = dotFrames (fun r => ofAstra (cap r)) d rem (ofAstra b)
  | _, 0, _ => rfl
  | d, rem + 1, b =>
    congrArg (DotConeForest.Term.unit (ofAstra (cap d)))
      (congrArg (DotConeForest.Term.mark .nil)
        (congrArg (DotConeForest.Term.node .nil) (ofAstra_astraFrames cap (d + 1) rem b)))

theorem ofAstra_astraWrap (cap : ℕ → AstraA3.Items) (n : ℕ) (b : AstraA3.Body) :
    ofAstra (astraWrap cap n b) = dotWrap (fun r => ofAstra (cap r)) n (ofAstra b) :=
  congrArg (DotConeForest.Term.node .nil)
    (congrArg (DotConeForest.Term.node .nil) (ofAstra_astraFrames cap 0 n b))

/-- Strict monotonicity of `AstraA3.Term.eval` in the innermost body when `stem = Delta`. -/
theorem astraFrames_eval_strict (cap : ℕ → AstraA3.Items) :
    ∀ (d rem : ℕ) {b₁ b₂ : AstraA3.Body},
      b₁.eval.stem = Delta →
      b₂.eval.stem = Delta →
      b₁.eval.val < b₂.eval.val →
      (astraFrames cap d rem b₁).eval.val < (astraFrames cap d rem b₂).eval.val
  | d, 0, b₁, b₂, hs₁, hs₂, hlt => by
    simp only [astraFrames, AstraA3.Term.eval, AstraA3.Data.act, hs₁, hs₂]
    exact it_strict (raises_B 0) (calibrates 0).expansive (cap d).eval.val
      ((isNormal_opow one_lt_omega0).strictMono hlt)
  | d, rem + 1, b₁, b₂, hs₁, hs₂, hlt => by
    have ih := astraFrames_eval_strict cap (d + 1) rem hs₁ hs₂ hlt
    simp only [astraFrames, AstraA3.Term.eval, AstraA3.Data.act, zero_add]
    exact it_strict (raises_B 0) (calibrates 0).expansive (cap d).eval.val
      ((isNormal_opow one_lt_omega0).strictMono
        ((isNormal_opow one_lt_omega0).strictMono ih))

theorem astraWrap_eval_strict (cap : ℕ → AstraA3.Items) (n : ℕ) {b₁ b₂ : AstraA3.Body}
    (hs₁ : b₁.eval.stem = Delta) (hs₂ : b₂.eval.stem = Delta) (hlt : b₁.eval.val < b₂.eval.val) :
    (astraWrap cap n b₁).eval.val < (astraWrap cap n b₂).eval.val := by
  have h := astraFrames_eval_strict cap 0 n hs₁ hs₂ hlt
  simp only [astraWrap, AstraA3.Term.eval, zero_add]
  exact (isNormal_opow one_lt_omega0).strictMono ((isNormal_opow one_lt_omega0).strictMono h)

/-- Scoping for `dotFrames`. -/
theorem dotFrames_ok (cap : ℕ → Items) (hcap : ∀ r d, (cap r).Ok Top d) :
    ∀ (d rem : ℕ) (A : ℕ → Prop) (b : DotConeForest.Body),
      b.Ok (fun r => A r ∨ d ≤ r ∧ r ≤ d + rem) (d + rem + 1) →
      (dotFrames cap d rem b).Ok A d
  | d, 0, A, b, hb => by
    simp only [dotFrames, DotConeForest.Term.Ok]
    refine ⟨DotConeForest.Term.Ok.mono (hcap d d) (fun _ h => h.elim), trivial, ?_⟩
    exact DotConeForest.Term.Ok.mono hb (fun r hr => by
      rcases hr with hA | ⟨h1, h2⟩
      · exact Or.inl hA
      · exact Or.inr (by omega))
  | d, rem + 1, A, b, hb => by
    simp only [dotFrames, DotConeForest.Term.Ok]
    refine ⟨DotConeForest.Term.Ok.mono (hcap d d) (fun _ h => h.elim), trivial, trivial, ?_⟩
    have ih := dotFrames_ok cap hcap (d + 1) rem (fun r => A r ∨ r + 1 = d + 1) b
      (DotConeForest.Term.Ok.mono (by rwa [show d + 1 + rem + 1 = d + (rem + 1) + 1 by omega])
        (fun r hr => by
          rcases hr with hA | ⟨h1, h2⟩
          · exact Or.inl (Or.inl hA)
          · by_cases hEq : r = d
            · exact Or.inl (Or.inr (by omega))
            · exact Or.inr ⟨by omega, by omega⟩))
    exact ih

theorem dotWrap_ok (cap : ℕ → Items) (hcap : ∀ r d, (cap r).Ok Top d) (n : ℕ)
    (b : DotConeForest.Body) (hb : b.Ok (fun r => r ≤ n) (n + 1)) :
    (dotWrap cap n b).Ok Top 0 := by
  simp only [dotWrap, DotConeForest.Term.Ok]
  refine ⟨trivial, trivial, dotFrames_ok cap hcap 0 n Top b ?_⟩
  exact DotConeForest.Term.Ok.mono (by simpa only [Nat.zero_add] using hb)
    (fun r hr => Or.inr ⟨Nat.zero_le r, hr⟩)

/-- Pushing a move down through `dotFrames` accumulates frames `[⟨none, cap d⟩, ..., ⟨none, cap (d+rem)⟩]`. -/
def capPrefix (cap : ℕ → Items) : ℕ → ℕ → List Cap
  | _, 0 => []
  | d, k + 1 => ⟨none, cap d⟩ :: capPrefix cap (d + 1) k

theorem capPrefix_length (cap : ℕ → Items) : ∀ d k, (capPrefix cap d k).length = k
  | _, 0 => rfl
  | d, k + 1 => by simp [capPrefix, capPrefix_length cap (d + 1) k]

theorem capPrefix_getElem (cap : ℕ → Items) : ∀ d k r (hr : r < k),
    (capPrefix cap d k)[r]'(by rw [capPrefix_length]; exact hr) = ⟨none, cap (d + r)⟩
  | d, 0, _, hr => by omega
  | d, k + 1, 0, _ => by simp [capPrefix]
  | d, k + 1, r + 1, hr => by
    simp only [capPrefix, List.getElem_cons_succ]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      capPrefix_getElem cap (d + 1) k r (by omega)

theorem dotFrames_move (cap : ℕ → Items) :
    ∀ (d rem : ℕ) (fs : List Cap) {b b' : DotConeForest.Body},
      DotConeForest.Term.Move (fs ++ capPrefix cap d (rem + 1)) none b b' →
      DotConeForest.Term.Move fs none (dotFrames cap d rem b) (dotFrames cap d rem b')
  | d, 0, fs, b, b', hm => by
    simp only [dotFrames, capPrefix] at hm ⊢
    exact .unit (.mark hm)
  | d, rem + 1, fs, b, b', hm => by
    dsimp only [dotFrames]
    have hm' : DotConeForest.Term.Move
        ((fs ++ [⟨none, cap d⟩]) ++ capPrefix cap (d + 1) (rem + 1)) none b b' := by
      simpa [capPrefix, List.append_assoc] using hm
    exact .unit (.mark (.node (dotFrames_move cap (d + 1) rem (fs ++ [⟨none, cap d⟩]) hm')))

theorem dotWrap_move_req (cap : ℕ → Items) (n c : ℕ) (hc : c ≤ n) :
    DotConeForest.Term.Move [] none
      (dotWrap cap n (.req c .nil .nil))
      (dotWrap cap n (.node .nil ((cap c).lift c (n + 1 - c)))) := by
  apply DotConeForest.Term.Move.node
  apply DotConeForest.Term.Move.node
  apply dotFrames_move cap 0 n []
  simp only [List.nil_append]
  have hlt : c < (capPrefix cap 0 (n + 1)).length := by rw [capPrefix_length]; omega
  have hmv := DotConeForest.Term.Move.reqLeaf (z := .body) (fs := capPrefix cap 0 (n + 1))
    (own := none) (c := c) (i := .nil) hlt
  have hget : (capPrefix cap 0 (n + 1))[c]'hlt = ⟨none, cap c⟩ := by
    simpa using capPrefix_getElem cap 0 (n + 1) c (by omega)
  rw [hget, capPrefix_length] at hmv
  exact hmv

/-! ### 3. `GEmb R` Congruence Through `dotWrap` -/

theorem gEmb_dotFrames_congr {R : ℕ → ℕ → Prop} (h0 : R 0 0) (cap : ℕ → Items)
    (hcap : ∀ r, GEmb (k := 6) R (toGTree (cap r)) (toGTree (cap r))) :
    ∀ (d rem : ℕ) {b₁ b₂ : DotConeForest.Body},
      GEmb (k := 6) R (toGTree b₁) (toGTree b₂) →
      GEmb (k := 6) R (toGTree (dotFrames cap d rem b₁)) (toGTree (dotFrames cap d rem b₂))
  | d, 0, b₁, b₂, hb => by
    simp only [dotFrames, toGTree]
    exact .matchNode (.cons (hcap d) (.cons (.matchNode (.cons (.leaf h0) (.cons hb .nil))) .nil))
  | d, rem + 1, b₁, b₂, hb => by
    simp only [dotFrames, toGTree]
    have ih := gEmb_dotFrames_congr h0 cap hcap (d + 1) rem hb
    exact .matchNode (.cons (hcap d) (.cons (.matchNode (.cons (.leaf h0)
      (.cons (.matchNode (.cons (.leaf h0) (.cons ih .nil))) .nil))) .nil))

theorem gEmb_dotWrap_req {R : ℕ → ℕ → Prop} (h0 : R 0 0) (cap : ℕ → Items)
    (hcap : ∀ r, GEmb (k := 6) R (toGTree (cap r)) (toGTree (cap r)))
    (n c₁ c₂ : ℕ) (hc : R c₁ c₂) :
    GEmb (k := 6) R
      (toGTree (dotWrap cap n (.req c₁ .nil .nil)))
      (toGTree (dotWrap cap n (.req c₂ .nil .nil))) := by
  simp only [dotWrap, toGTree]
  refine .matchNode (.cons (.leaf h0) (.cons (.matchNode (.cons (.leaf h0) (.cons ?_ .nil))) .nil))
  refine gEmb_dotFrames_congr h0 cap hcap 0 n ?_
  simp only [toGTree]
  exact .matchNode (.cons (.leaf hc) (.cons (.leaf h0) (.cons (.leaf h0) .nil)))

/-! ### 4. Main Counterexample & General WQO No-Go Theorem -/

/-- For `m < n`, build the frame-capture map placing `x` at frame `m` and `.nil` everywhere else. -/
def pickCap (m : ℕ) (x : AstraA3.Items) (r : ℕ) : AstraA3.Items :=
  if r = m then x else .nil

/-- Well-scoped `DotConeForest.Roots` term with `n + 1` nested frames (`x` at frame `m`,
`.nil` elsewhere) and innermost `.req c .nil .nil`. -/
def nestedTerm (m n : ℕ) (x : AstraA3.Items) (c : ℕ) : Roots :=
  dotWrap (fun r => ofAstra (pickCap m x r)) n (.req c .nil .nil)

theorem ofAstra_ok : ∀ {z : Zone} (t : AstraA3.Term z) (A : ℕ → Prop) (n : ℕ),
    (ofAstra t).Ok A n
  | _, .nil, _, _ => trivial
  | _, .node i k, A, n => ⟨ofAstra_ok i A n, ofAstra_ok k A n⟩
  | _, .unit i l, A, n => ⟨ofAstra_ok i A n, ofAstra_ok l A (n + 1)⟩
  | _, .mark l b, A, n => ⟨ofAstra_ok l A n, ofAstra_ok b _ n⟩
  | _, .copy b, A, n => ⟨ofAstra_ok b A n, trivial⟩

theorem nestedTerm_ok (m n : ℕ) (x : AstraA3.Items) (c : ℕ) (hc : c ≤ n) :
    (nestedTerm m n x c).Ok Top 0 := by
  apply dotWrap_ok
  · intro r d; exact ofAstra_ok _ Top d
  · exact ⟨hc, trivial, trivial⟩

theorem nestedTerm_rank_at (m n : ℕ) (x : AstraA3.Items) (c : ℕ) (hc : c ≤ n) :
    HasRankRaw (nestedTerm m n x c).rows
      (astraWrap (pickCap m x) n (.node .nil (pickCap m x c))).eval.val := by
  have hmv := dotWrap_move_req (fun r => ofAstra (pickCap m x r)) n c hc
  have hEq : dotWrap (fun r => ofAstra (pickCap m x r)) n
      (.node .nil (DotConeForest.Term.lift c (n + 1 - c) (ofAstra (pickCap m x c)))) =
      dotWrap (fun r => ofAstra (pickCap m x r)) n
      (.node .nil (ofAstra (pickCap m x c))) :=
    congrArg (dotWrap (fun r => ofAstra (pickCap m x r)) n)
      (congrArg (DotConeForest.Term.node .nil) (ofAstra_lift (pickCap m x c) c (n + 1 - c)))
  have hmv' : DotConeForest.Term.Move [] none (nestedTerm m n x c)
      (dotWrap (fun r => ofAstra (pickCap m x r)) n
        (.node .nil (ofAstra (pickCap m x c)))) := hEq ▸ hmv
  have hrows : (dotWrap (fun r => ofAstra (pickCap m x r)) n
      (.node .nil (ofAstra (pickCap m x c)))).rows =
      (astraWrap (pickCap m x) n (.node .nil (pickCap m x c))).rows := by
    rw [← ofAstra_rows]
    congr 1
    exact (ofAstra_astraWrap (pickCap m x) n (.node .nil (pickCap m x c))).symm
  apply rank_of_root_move hmv' (nestedTerm_ok m n x c hc)
  rw [hrows]
  exact AstraA3.Term.rank _

/-- Helper: any `AstraA3` term made only of `.nil` and `.node` has `toGTree` reflexive under
any `R` with `R 0 0`. -/
def astraLeaf : AstraA3.Items := .node .nil .nil

theorem gEmb_ofAstra_pickCap_refl {R : ℕ → ℕ → Prop} (h0 : R 0 0) (m r : ℕ) :
    GEmb (k := 6) R
      (toGTree (ofAstra (pickCap m astraLeaf r)))
      (toGTree (ofAstra (pickCap m astraLeaf r))) := by
  unfold pickCap astraLeaf
  split_ifs
  · simp only [ofAstra, toGTree]
    exact .matchNode (.cons (.leaf h0) (.cons (.leaf h0) .nil))
  · exact .leaf h0

/-- **Strict rank reversal for any `m < n` and any `R` with `R 0 0` and `R m n`.** -/
theorem nestedTerm_rank_reversal {R : ℕ → ℕ → Prop} (h0 : R 0 0) {m n : ℕ}
    (hmn : m < n) (hR : R m n) :
    let t₁ := nestedTerm m n astraLeaf m
    let t₂ := nestedTerm m n astraLeaf n
    t₁.Ok Top 0 ∧ t₂.Ok Top 0 ∧
    GEmb (k := 6) R (toGTree t₁) (toGTree t₂) ∧
    ∃ α β : Ordinal.{0}, HasRankRaw t₁.rows α ∧ HasRankRaw t₂.rows β ∧ β < α := by
  refine ⟨nestedTerm_ok m n astraLeaf m (by omega), nestedTerm_ok m n astraLeaf n le_rfl,
    gEmb_dotWrap_req h0 _ (gEmb_ofAstra_pickCap_refl h0 m) n m n hR,
    (astraWrap (pickCap m astraLeaf) n (.node .nil (pickCap m astraLeaf m))).eval.val,
    (astraWrap (pickCap m astraLeaf) n (.node .nil (pickCap m astraLeaf n))).eval.val,
    nestedTerm_rank_at m n astraLeaf m (by omega),
    nestedTerm_rank_at m n astraLeaf n le_rfl, ?_⟩
  apply astraWrap_eval_strict (pickCap m astraLeaf) n rfl rfl
  simp only [pickCap, ↓reduceIte, if_neg (Nat.ne_of_gt hmn), astraLeaf,
    AstraA3.Term.eval, zero_add, opow_zero, opow_one]
  exact one_lt_omega0

/-- **Concrete minimal counterexample pair** (`m = 0`, `n = 1`, `i₀ = .node .nil .nil`). -/
def counter0 : Roots := nestedTerm 0 1 astraLeaf 0
def counter1 : Roots := nestedTerm 0 1 astraLeaf 1

theorem counter0_ok : counter0.Ok Top 0 := nestedTerm_ok 0 1 astraLeaf 0 (by omega)
theorem counter1_ok : counter1.Ok Top 0 := nestedTerm_ok 0 1 astraLeaf 1 le_rfl

theorem counter_reqTermCover : ReqTermCover counter0 counter1 :=
  gEmb_dotWrap_req (le_refl 0) _ (gEmb_ofAstra_pickCap_refl (le_refl 0) 0) 1 0 1 (by omega)

theorem counter_rank_reversal :
    ∃ α β : Ordinal.{0}, HasRankRaw counter0.rows α ∧ HasRankRaw counter1.rows β ∧ β < α :=
  (nestedTerm_rank_reversal (R := (· ≤ ·)) (le_refl 0) (show 0 < 1 by omega) (by omega)).2.2.2

/-- **Main Refutation (`DOUBLETREE`):** `ReqTermCover` is **not** rank-monotone on
well-scoped `DotConeForest.Roots`. -/
theorem reqTermCover_not_rank_monotone :
    ¬ (∀ t₁ t₂ : Roots, t₁.Ok Top 0 → t₂.Ok Top 0 → ReqTermCover t₁ t₂ →
      ∀ α β : Ordinal.{0}, HasRankRaw t₁.rows α → HasRankRaw t₂.rows β → α ≤ β) := by
  intro hmono
  obtain ⟨α, β, hα, hβ, hlt⟩ := counter_rank_reversal
  exact hlt.not_ge (hmono counter0 counter1 counter0_ok counter1_ok counter_reqTermCover α β hα hβ)

/-- **General WQO No-Go Theorem:** For **every** well-quasi-order `R` on `ℕ`, the
induced typed Kruskal cover `GEmb R (toGTree ·) (toGTree ·)` fails rank monotonicity
on well-scoped `DotConeForest.Roots`. -/
theorem no_wqo_gEmb_rank_monotone (R : ℕ → ℕ → Prop) (hwqo : WellQuasiOrdered R) :
    ¬ (∀ t₁ t₂ : Roots, t₁.Ok Top 0 → t₂.Ok Top 0 →
      GEmb (k := 6) R (toGTree t₁) (toGTree t₂) →
      ∀ α β : Ordinal.{0}, HasRankRaw t₁.rows α → HasRankRaw t₂.rows β → α ≤ β) := by
  intro hmono
  obtain ⟨_, _, _, h0⟩ := hwqo (fun _ : ℕ => 0)
  obtain ⟨m, n, hmn, hR⟩ := hwqo (fun k : ℕ => k)
  obtain ⟨ok1, ok2, hcov, α, β, hα, hβ, hlt⟩ := nestedTerm_rank_reversal h0 hmn hR
  exact hlt.not_ge (hmono _ _ ok1 ok2 hcov α β hα hβ)

/-! ### 5. Arbitrary Ordinary-Forest Captured-List Family -/

/-- Embed an ordinary forest `F` into `AstraA3.Term z`. -/
def astraOfOrdinary {z : Zone} : F → AstraA3.Term z
  | .nil => .nil
  | .snoc i k => .node (astraOfOrdinary i) (astraOfOrdinary k)

theorem astraOfOrdinary_eval_val : ∀ {z : Zone} (x : F),
    (astraOfOrdinary (z := z) x).eval.val = x.o
  | _, .nil => rfl
  | _, .snoc i k => by
    simp [astraOfOrdinary, AstraA3.Term.eval, F.o, astraOfOrdinary_eval_val i,
      astraOfOrdinary_eval_val k]

/-- For every nonempty ordinary forest `x : F`, `nestedTerm 0 1 (astraOfOrdinary x) 0`
covers `nestedTerm 0 1 (astraOfOrdinary x) 1` under `ReqTermCover` while strictly
reversing raw rank. -/
theorem ordinary_family_rank_reversal (x : F) (hx : x ≠ .nil) :
    let t₁ := nestedTerm 0 1 (astraOfOrdinary x) 0
    let t₂ := nestedTerm 0 1 (astraOfOrdinary x) 1
    t₁.Ok Top 0 ∧ t₂.Ok Top 0 ∧ ReqTermCover t₁ t₂ ∧
    ∃ α β : Ordinal.{0}, HasRankRaw t₁.rows α ∧ HasRankRaw t₂.rows β ∧ β < α := by
  have hrefl : ∀ r, GEmb (k := 6) (· ≤ ·)
      (toGTree (ofAstra (pickCap 0 (astraOfOrdinary x) r)))
      (toGTree (ofAstra (pickCap 0 (astraOfOrdinary x) r))) :=
    fun r => GEmb.refl (fun _ => le_refl _) _
  refine ⟨nestedTerm_ok 0 1 _ 0 (by omega), nestedTerm_ok 0 1 _ 1 le_rfl,
    gEmb_dotWrap_req (le_refl 0) _ hrefl 1 0 1 (by omega),
    (astraWrap (pickCap 0 (astraOfOrdinary x)) 1 (.node .nil (pickCap 0 (astraOfOrdinary x) 0))).eval.val,
    (astraWrap (pickCap 0 (astraOfOrdinary x)) 1 (.node .nil (pickCap 0 (astraOfOrdinary x) 1))).eval.val,
    nestedTerm_rank_at 0 1 _ 0 (by omega),
    nestedTerm_rank_at 0 1 _ 1 le_rfl, ?_⟩
  apply astraWrap_eval_strict (pickCap 0 (astraOfOrdinary x)) 1 rfl rfl
  simp only [pickCap, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, AstraA3.Term.eval, zero_add]
  have hpos : (0 : Ordinal.{0}) < x.o := by
    cases x with
    | nil => exact absurd rfl hx
    | snoc i k =>
      simp only [F.o]
      exact lt_of_lt_of_le (opow_pos k.o omega0_pos) le_add_self
  exact (isNormal_opow one_lt_omega0).strictMono
    (by change (0 : Ordinal.{0}) < (astraOfOrdinary (z := .items) x).eval.val
        rw [astraOfOrdinary_eval_val]
        exact hpos)

/-! ### 6. Sub-`ε₀` `R1Calculator` Corroboration of Innermost Body Values (`1 < ω`) -/

section R1Checks
open R1Calculator

private def n0 : ONote := .zero
private def n1 : ONote := .oadd n0 1 n0
private def nω : ONote := .oadd n1 1 n0

private def n1NF : NONote := ⟨n1, by decide⟩
private def nωNF : NONote := ⟨nω, by decide⟩

/-- Corroborates the sub-`ε₀` innermost body values `1` (`b₁.eval.val`) and `ω` (`b₀.eval.val`)
with `R1Calculator.endpoint` and `intervalCheck` (`by decide`): `endpoint 1 = 1`,
`endpoint ω = ω + 1`, and `intervalCheck 1 ω = false`. -/
theorem r1calc_inner_body_values :
    endpoint n1 = n1 ∧
    endpoint nω = .oadd n1 1 n1 ∧
    intervalCheck n1NF nωNF = false := by
  decide

end R1Checks

#print axioms ofAstra_rows
#print axioms counter0_ok
#print axioms counter1_ok
#print axioms counter_reqTermCover
#print axioms counter_rank_reversal
#print axioms reqTermCover_not_rank_monotone
#print axioms no_wqo_gEmb_rank_monotone
#print axioms ordinary_family_rank_reversal
#print axioms r1calc_inner_body_values

end LogicUnity.CrossRepo.DoubleTreeReqTermRankMono
