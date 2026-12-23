import LogicUnity.CrossRepo.RoadCrossRootSameTwo
import LogicUnity.CrossRepo.RoadCrossRootTreeJoint

/-!
# CROSS-ROOT: Raw-tape reader, walk-name compiler, and joint translator for arbitrary row lists after a described word

Closes the open reader and words-between-rows items from `RoadCrossRootSameRank`
(`lanes/main/agents-2026-12-22/cross-root-same/NOTE.md`):

1. **Computable start-list extractor (`Wd.startsA`, `Wd.opensS`)**: computes the exact cut and
   enclosing-start slots `opens m.1 L j` directly from `(w, p, j)` (`Wd.markS_opens`), and proves
   that `opens m.1 L j` is strictly decreasing (`opensS_strict`), hence duplicate-free.
2. **Exact description (`rows_reads`, `rows_desc_total`)**: connects `RoadCrossRootSameRank.rows_rank`
   directly to `finS .opn k D (cnfMulPow c (rowOrd m.1 m.2 r))`, giving every `rows_rank` tape a
   valid `Desc`, exact comparison without names, and a gap-free walk name via `nameC_total`.
3. **Words between rows at the tape level (`words_rows_rank`, `words_rows_reads`)**: lifts
   `Moves.every_exp` to tape-level `Block` and `Reads` theorems allowing arbitrary bounded words
   between the rows without changing the exponent `rowOrd`.
4. **Sound-and-complete raw-tape reader (`rdAO`, `rdTO`, `parseTargets`, `readRows`)**: continuation-passing
   reader with no depth/repeat/start-list enumeration loops, proved sound and complete at every
   leaf budget (`readRows_iff`).
5. **Joint translator extension (`rowsC`, `allZR`, `nameZR` on `JointInput WideZR`)**: extends
   `nameZ` / `WideZ` with `RowsIn`, plus a concrete depth-2 intermediate-start example verified
   in the kernel.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootRowsReader
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Walk hiding Wd
open LogicUnity.CrossRepo.RoadCrossRoot.Calc hiding Desc powN Reads
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## 1. Computable start-list extractor (`startsA`, `opensS`) and `markS_opens` -/

/-- Outermost-first list of remaining enclosing starts and the cut slot for `Wd.dep`. -/
def startsA : Wd → List Dir → Bool → ℕ → List ℕ
  | .cat x _, [], _, j => [j + (x.den j).length]
  | .cat x _, .l :: p, o, j => startsA x p o j
  | .cat x y, .r :: p, _, j => startsA y p false (j + (x.den j).length)
  | .cap _ a, .c :: p, o, j => if o = true then startsA a p true j else j :: startsA a p true j
  | _, _, _, _ => []

/-- Outermost-first list of all enclosing starts and the cut slot for `Wd.dS`. -/
def opensS : Wd → List Dir → ℕ → List ℕ
  | .cat x _, .l :: p, j => opensS x p j
  | .cap _ a, .c :: p, j =>
      match a.dep p true with
      | some _ => j :: startsA a p true j
      | none => opensS a p j
  | .mk _ w p _, [.s], j => opensS w p j
  | _, _, _ => []

/-- Outermost-first list of `d` enclosing starts followed by the cut `ct d L j`. -/
def stList : ℕ → (ℕ → Lvl) → ℕ → List ℕ
  | 0, _, j => [j]
  | d + 1, L, j => j :: stList d (fun i => L (i + 1)) (j + ((L 0).1.1.1 j).length)

theorem stList_eq_opens_rev : ∀ (n : ℕ) (L : ℕ → Lvl) (j : ℕ),
    stList (n + 1) L j = (opens n L j).reverse
  | 0, L, j => by
      simp [stList, opens, flA, ct]
  | n + 1, L, j => by
      rw [stList, stList_eq_opens_rev n (fun i => L (i + 1)) (j + ((L 0).1.1.1 j).length)]
      simp [opens, flA, ct]

theorem startsA_len : ∀ (e : Wd) (p : List Dir) (o : Bool) {d : ℕ} (j : ℕ),
    e.dep p o = some d → (startsA e p o j).length = d + 1
  | .cat x _, [], _, _, j, hd => by
      simp [Wd.dep] at hd; subst hd; rfl
  | .cat x _, .l :: p, o, _, j, hd => startsA_len x p o j hd
  | .cat x y, .r :: p, _, _, j, hd => startsA_len y p false (j + (x.den j).length) hd
  | .cap _ a, .c :: p, o, d, j, hd => by
      rw [Wd.dep] at hd
      obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp hd
      cases o with
      | true => simpa [startsA] using startsA_len a p true j hd'
      | false => simpa [startsA] using startsA_len a p true j hd'
  | .one _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .put _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .sm _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .inn _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .ptr _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .ovr _ _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .nst _ _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .hi _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .mk _ _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cat _ _, .c :: _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cat _ _, .s :: _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cap _ _, [], _, _, _, hd => by simp [Wd.dep] at hd
  | .cap _ _, .l :: _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cap _ _, .r :: _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cap _ _, .s :: _, _, _, _, hd => by simp [Wd.dep] at hd

theorem opensS_len : ∀ (e : Wd) (p : List Dir) {m : ℕ × ℕ} (j : ℕ),
    e.dS p = some m → (opensS e p j).length = m.1 + 2
  | .cat x _, .l :: p, _, j, hd => opensS_len x p j hd
  | .cap _ a, .c :: p, m, j, hd => by
      rw [Wd.dS] at hd
      cases h : a.dep p true with
      | some d =>
          rw [h] at hd
          obtain rfl := Option.some.inj hd
          simp [opensS, h, startsA_len a p true j h]
      | none =>
          rw [h] at hd
          simpa [opensS, h] using opensS_len a p j hd
  | .mk _ w p _, [.s], m, j, hd => by
      rw [Wd.dS] at hd
      obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hd
      simpa [opensS] using opensS_len w p j hm'
  | .one _, _, _, _, hd => by simp [Wd.dS] at hd
  | .put _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .sm _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .inn _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .ptr _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .ovr _ _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .nst _ _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .hi _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, [], _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, .r :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, .c :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, .s :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, [], _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, .l :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, .r :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, .s :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, [], _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .l :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .r :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .c :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .s :: _ :: _, _, _, hd => by simp [Wd.dS] at hd

theorem startsA_strict : ∀ (e : Wd) (p : List Dir) (o : Bool) {d : ℕ} (j : ℕ),
    e.dep p o = some d →
    (∀ s ∈ startsA e p o j, j < s ∨ (o = false ∧ s = j)) ∧
    (startsA e p o j).Pairwise (· < ·)
  | .cat x _, [], _, _, j, hd => by
      simp [Wd.dep] at hd; subst hd
      refine ⟨fun s hs => ?_, List.pairwise_singleton _ _⟩
      obtain rfl := List.mem_singleton.mp hs
      exact .inl (Nat.lt_add_of_pos_right (x.pos j))
  | .cat x _, .l :: p, o, _, j, hd => startsA_strict x p o j hd
  | .cat x y, .r :: p, _, _, j, hd => by
      obtain ⟨h1, h2⟩ := startsA_strict y p false (j + (x.den j).length) hd
      refine ⟨fun s hs => .inl ?_, h2⟩
      have hx : 0 < (x.den j).length := x.pos j
      rcases h1 s hs with hlt | ⟨_, rfl⟩ <;> omega
  | .cap _ a, .c :: p, o, d, j, hd => by
      rw [Wd.dep] at hd
      obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨h1, h2⟩ := startsA_strict a p true j hd'
      have hgt : ∀ s ∈ startsA a p true j, j < s := fun s hs =>
        (h1 s hs).resolve_right (fun h => by cases h.1)
      cases o with
      | true =>
          simp only [startsA, ↓reduceIte]
          exact ⟨fun s hs => .inl (hgt s hs), h2⟩
      | false =>
          simp only [startsA, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun s hs => ?_, List.pairwise_cons.mpr ⟨hgt, h2⟩⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact .inr ⟨trivial, rfl⟩
          · exact .inl (hgt s hs)
  | .one _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .put _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .sm _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .inn _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .ptr _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .ovr _ _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .nst _ _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .hi _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .mk _ _ _ _, _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cat _ _, .c :: _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cat _ _, .s :: _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cap _ _, [], _, _, _, hd => by simp [Wd.dep] at hd
  | .cap _ _, .l :: _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cap _ _, .r :: _, _, _, _, hd => by simp [Wd.dep] at hd
  | .cap _ _, .s :: _, _, _, _, hd => by simp [Wd.dep] at hd

theorem opensS_strict : ∀ (e : Wd) (p : List Dir) {m : ℕ × ℕ} (j : ℕ),
    e.dS p = some m → (opensS e p j).Pairwise (· < ·)
  | .cat x _, .l :: p, _, j, hd => opensS_strict x p j hd
  | .cap _ a, .c :: p, m, j, hd => by
      rw [Wd.dS] at hd
      cases h : a.dep p true with
      | some d =>
          rw [h] at hd
          obtain ⟨h1, h2⟩ := startsA_strict a p true j h
          simp only [opensS, h]
          exact List.pairwise_cons.mpr ⟨fun s hs => (h1 s hs).resolve_right (fun q => by cases q.1), h2⟩
      | none =>
          rw [h] at hd
          simpa [opensS, h] using opensS_strict a p j hd
  | .mk _ w p _, [.s], m, j, hd => by
      rw [Wd.dS] at hd
      obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hd
      simpa [opensS] using opensS_strict w p j hm'
  | .one _, _, _, _, hd => by simp [Wd.dS] at hd
  | .put _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .sm _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .inn _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .ptr _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .ovr _ _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .nst _ _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .hi _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, [], _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, .r :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, .c :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, .s :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, [], _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, .l :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, .r :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, .s :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, [], _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .l :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .r :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .c :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .s :: _ :: _, _, _, hd => by simp [Wd.dS] at hd

theorem opensS_rev_nodup {e : Wd} {p : List Dir} {m : ℕ × ℕ} {j : ℕ}
    (hd : e.dS p = some m) : (opensS e p j).reverse.Nodup :=
  List.nodup_reverse.mpr ((opensS_strict e p j hd).imp fun h => ne_of_lt h)

/-- `Wd.mark` enriched with the exact start-list equality `stList d L (j + (wr0 W j).length) = startsA e p o j`. -/
theorem mark_starts : ∀ (e : Wd) (p : List Dir) (o : Bool) {d : ℕ} {D : Desc} {k : SKey} {c : Cnf},
    e.dep p o = some d → e.inc D k = some c →
    ∃ (W : Option Mw) (L : ℕ → Lvl) (b : Mw) (Is : List Itm),
      (o = true → W ≠ none) ∧
      (∀ s j, (o = true → j = s) → e.den j = wr0 W j ++ fr d L b.1.1 (j + (wr0 W j).length) ++
        itR Is s (j + (wr0 W j).length + (fr d L b.1.1 (j + (wr0 W j).length)).length)) ∧
      (∀ j, e.mkpos p j = ct d L (j + (wr0 W j).length)) ∧
      (∀ j, stList d L (j + (wr0 W j).length) = startsA e p o j) ∧
      (∀ i, i < d → none ∈ (L i).2) ∧
      ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω : O) ^ r = r →
        ∃ c : Mw, (W = some c ∨ InL d L b c ∨ some c ∈ Is) ∧ ρ ≤ c.1.2 r
  | .cat x y, [], o, d, D, k, c, hd, h => by
      rw [Wd.inc] at h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨f, mf, rf⟩ := Wd.moves x hu
      obtain ⟨g, mg, rg⟩ := Wd.moves y hv
      rw [Wd.dep] at hd
      obtain rfl := Option.some.inj hd
      refine ⟨some ⟨(x.den, f), mf⟩, fun _ => (⟨(x.den, f), mf⟩, []), ⟨(y.den, g), mg⟩, [],
        fun _ q => (by cases q), fun s j _ => ?_, fun j => ?_, fun j => ?_,
        fun i l => absurd l (Nat.not_lt_zero _), fun X ρ hX hs r er => ?_⟩
      · rw [Wd.den, itR, List.append_nil]; rfl
      · rw [Wd.mkpos]; rfl
      · rfl
      · rcases Bool.or_eq_true_iff.mp hs with hs | hs
        · exact ⟨_, .inl rfl, rf hX hs r er⟩
        · exact ⟨_, .inr (.inl (.inl rfl)), rg hX hs r er⟩
  | .cat x y, .l :: p, o, d, D, k, c, hd, h => by
      rw [Wd.inc] at h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp h
      rw [Wd.dep] at hd
      obtain ⟨W, L, b, Is, wo, de, pe, se, cl, rg⟩ := mark_starts x p o hd hu
      obtain ⟨g, mg, rg'⟩ := Wd.moves y hv
      refine ⟨W, L, b, Is ++ [some ⟨(y.den, g), mg⟩], wo, fun s j q => ?_,
        fun j => by rw [Wd.mkpos, pe], fun j => by rw [startsA, se], cl, fun X ρ hX hs r er => ?_⟩
      · have q := de s j q
        rw [Wd.den, two, q, itR_append, itR, itR]
        simp only [List.length_append, List.append_assoc, Nat.add_assoc, List.append_nil]
      · rcases Bool.or_eq_true_iff.mp hs with hs | hs
        · obtain ⟨c, m, l⟩ := rg hX hs r er
          exact ⟨c, m.imp id fun m => m.imp id fun m => List.mem_append_left _ m, l⟩
        · exact ⟨_, .inr (.inr (List.mem_append_right _ (List.mem_singleton_self _))), rg' hX hs r er⟩
  | .cat x y, .r :: p, o, d, D, k, c, hd, h => by
      rw [Wd.inc] at h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp h
      rw [Wd.dep] at hd
      obtain ⟨f, mf, rf⟩ := Wd.moves x hu
      obtain ⟨W, L, b, Is, wo, de, pe, se, cl, rg⟩ := mark_starts y p false hd hv
      refine ⟨some (consW ⟨(x.den, f), mf⟩ W), L, b, Is, fun _ q => (by cases q),
        fun s j _ => ?_, fun j => ?_, fun j => ?_, cl, fun X ρ hX hs r er => ?_⟩
      · have q := de s (j + (x.den j).length) (fun q => by cases q)
        rw [Wd.den, two, q, wr0_cons]
        simp only [List.length_append, List.append_assoc, Nat.add_assoc]
      · rw [Wd.mkpos, pe, wr0_cons]
        simp only [List.length_append, Nat.add_assoc]
      · rw [startsA, ← se, wr0_cons]
        simp only [List.length_append, Nat.add_assoc]
      · rcases Bool.or_eq_true_iff.mp hs with hs | hs
        · exact ⟨_, .inl rfl, (rf hX hs r er).trans (consW_ge _ W r).1⟩
        · obtain ⟨c, m, l⟩ := rg hX hs r er
          rcases m with m | m
          · exact ⟨_, .inl rfl, l.trans ((consW_ge ⟨(x.den, f), mf⟩ W r).2 c m)⟩
          · exact ⟨c, .inr m, l⟩
  | .cap s a, .c :: p, o, d, D, k, c, hd, h => by
      rw [Wd.inc] at h
      obtain ⟨k', hk, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c', hc, _⟩ := Option.bind_eq_some_iff.mp h
      rw [Wd.dep] at hd
      obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨W, L, b, Is, wo, de, pe, se, cl, rg⟩ := mark_starts a p true hd' hc
      cases o with
      | true =>
          refine ⟨W, L, b, Is ++ [none], wo, fun s0 j q => ?_, fun j => by rw [Wd.mkpos, pe]; rfl,
            fun j => by rw [startsA, if_pos rfl, se]; rfl, cl, fun X ρ hX hs r er => ?_⟩
          · obtain rfl := q rfl
            have q := de j j (fun _ => rfl)
            rw [Wd.den, capStep, if_pos rfl, q, itR_append, itR, itR]
            simp only [List.length_append, List.append_assoc, Nat.add_assoc]
          · obtain ⟨c, m, l⟩ := rg hX hs r er
            exact ⟨c, m.imp id fun m => m.imp id fun m => List.mem_append_left _ m, l⟩
      | false =>
          cases W with
          | none => exact absurd rfl (wo rfl)
          | some A =>
              rw [if_neg Bool.false_ne_true]
              refine ⟨none, consL (A, Is ++ [none]) L, b, [], fun q => (by cases q),
                fun s j _ => ?_, fun j => ?_, fun j => ?_, fun i l => ?_, fun X ρ hX hs r er => ?_⟩
              · have q := de j j (fun _ => rfl)
                exact lvl_cap q
              · rw [Wd.mkpos, pe]; rfl
              · rw [startsA, if_neg Bool.false_ne_true, ← se]
                simp [wr0, stList, consL]
              · cases i with
                | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
                | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
              · obtain ⟨c, m, l⟩ := rg hX hs r er
                exact ⟨c, .inr (.inl (inL_cons m)), l⟩
  | .one _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .put _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .sm _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .inn _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .ptr _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .ovr _ _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .nst _ _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .hi _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .mk _ _ _ _, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cat _ _, .c :: _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cat _ _, .s :: _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, [], _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, .l :: _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, .r :: _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, .s :: _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd

/-- `Wd.markS` enriched with `opens n.1 L j = (opensS e p j).reverse`. -/
theorem markS_opens : ∀ (e : Wd) (p : List Dir) {n : ℕ × ℕ} {D : Desc} {k : SKey} {c : Cnf},
    e.dS p = some n → e.inc D k = some c → ∃ (L : ℕ → Lvl) (b : Mw) (l : List Post),
      (∀ j, e.den j = fr (n.1 + 1) L b.1.1 j ++ poR (opens n.1 L j) l (j + (fr (n.1 + 1) L b.1.1 j).length)) ∧
      (∀ j, e.mkpos p j = ct (n.1 + 1) L j) ∧
      (∀ j, opens n.1 L j = (opensS e p j).reverse) ∧
      (∀ i, i < n.1 + 1 → none ∈ (L i).2) ∧
      (∀ t, .inl t ∈ l → t ≤ n.1 + 1) ∧ zp l = n.2 ∧
      ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω : O) ^ r = r →
        ∃ c : Mw, (InL (n.1 + 1) L b c ∨ .inr c ∈ l) ∧ ρ ≤ c.1.2 r
  | .cat x y, .l :: p, n, D, k, c, hd, h => by
      rw [Wd.inc] at h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp h
      rw [Wd.dS] at hd
      obtain ⟨L, b, l, de, pe, oe, cl, lt, z, rg⟩ := markS_opens x p hd hu
      obtain ⟨g, mg, rg'⟩ := Wd.moves y hv
      refine ⟨L, b, l ++ [.inr ⟨(y.den, g), mg⟩], fun j => ?_, fun j => by rw [Wd.mkpos, pe],
        fun j => by rw [opensS, oe], cl, fun t m => ?_, by rw [zp_append, z]; rfl, fun X ρ hX hs r er => ?_⟩
      · rw [Wd.den, two, de, poR_append, poR, poR]
        simp only [List.length_append, List.append_assoc, Nat.add_assoc, List.append_nil]
      · rcases List.mem_append.mp m with m | m
        · exact lt t m
        · cases List.mem_singleton.mp m
      · rcases Bool.or_eq_true_iff.mp hs with hs | hs
        · obtain ⟨c, m, q⟩ := rg hX hs r er
          exact ⟨c, m.imp id fun m => List.mem_append_left _ m, q⟩
        · exact ⟨_, .inr (List.mem_append_right _ (List.mem_singleton_self _)), rg' hX hs r er⟩
  | .cap s a, .c :: p, n, D, k, c, hd, h => by
      rw [Wd.inc] at h
      obtain ⟨k', hk, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c', hc, _⟩ := Option.bind_eq_some_iff.mp h
      rw [Wd.dS] at hd
      cases hdep : a.dep p true with
      | some d =>
          rw [hdep] at hd
          obtain rfl := Option.some.inj hd
          obtain ⟨W, L, b, Is, wo, de, pe, se, cl, rg⟩ := mark_starts a p true hdep hc
          cases W with
          | none => exact absurd rfl (wo rfl)
          | some A =>
              refine ⟨consL (A, Is ++ [none]) L, b, [], fun j => ?_, fun j => by rw [Wd.mkpos, pe]; rfl,
                fun j => ?_, fun i l => ?_, fun _ m => absurd m List.not_mem_nil, rfl, fun X ρ hX hs r er => ?_⟩
              · have q := de j j (fun _ => rfl)
                have t := lvl_cap (s := s) (s0 := j) q
                rw [poR, List.append_nil]
                simpa only [wr0, List.nil_append, itR, List.append_nil, List.length_nil, Nat.add_zero] using t
              · rw [opensS, hdep, ← se]
                have hst := stList_eq_opens_rev d (consL (A, Is ++ [none]) L) j
                rw [← List.reverse_reverse (opens d (consL (A, Is ++ [none]) L) j), ← hst]
                simp [stList, consL, wr0]
              · cases i with
                | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
                | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
              · obtain ⟨c, m, l⟩ := rg hX hs r er
                exact ⟨c, .inl (inL_cons m), l⟩
      | none =>
          rw [hdep] at hd
          obtain ⟨L, b, l, de, pe, oe, cl, lt, z, rg⟩ := markS_opens a p hd hc
          refine ⟨L, b, l ++ [.inl (n.1 + 1)], fun j => ?_, fun j => by rw [Wd.mkpos, pe],
            fun j => by rw [opensS, hdep, oe], cl, fun t m => ?_, by rw [zp_append, z]; rfl,
            fun X ρ hX hs r er => ?_⟩
          · rw [Wd.den, capStep, de, poR_append, poR, poR, opens_last]
            simp only [List.length_append, List.append_assoc, Nat.add_assoc]
          · rcases List.mem_append.mp m with m | m
            · exact lt t m
            · exact (Sum.inl.inj (List.mem_singleton.mp m)).le
          · obtain ⟨c, m, q⟩ := rg hX hs r er
            exact ⟨c, m.imp id fun m => List.mem_append_left _ m, q⟩
  | .mk s w p v, [.s], n, D, k, c, hd, h => by
      rw [Wd.inc] at h
      obtain ⟨n', hn, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k', hk, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c', hc, _⟩ := Option.bind_eq_some_iff.mp h
      rw [Wd.dS, hn] at hd
      obtain rfl := Option.some.inj hd
      obtain ⟨L, b, l, de, pe, oe, cl, lt, z, rg⟩ := markS_opens w p hn hc
      refine ⟨L, b, l ++ List.replicate (v + 1) (.inl 0), fun j => ?_, fun j => by rw [Wd.mkpos, pe],
        fun j => by rw [opensS, oe], cl, fun t m => ?_, by rw [zp_append, z, zp_rows]; rfl,
        fun X ρ hX hs r er => ?_⟩
      · rw [Wd.mk_den hn, pe, de, poR_append]
        conv_rhs => rw [opens, poR_rows]
        simp only [opens, List.length_append, List.append_assoc, Nat.add_assoc]
      · rcases List.mem_append.mp m with m | m
        · exact lt t m
        · obtain rfl := Sum.inl.inj (List.eq_of_mem_replicate m); exact Nat.zero_le _
      · obtain ⟨c, m, q⟩ := rg hX hs r er
        exact ⟨c, m.imp id fun m => List.mem_append_left _ m, q⟩
  | .one _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .put _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .sm _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .inn _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .ptr _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .ovr _ _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .nst _ _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .hi _ _ _, _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, [], _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, .r :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, .c :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, .s :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, [], _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, .l :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, .r :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, .s :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, [], _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .l :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .r :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .c :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .s :: _ :: _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd

/-- Cut-first, nearest-enclosing-start-first list matching `opens m.1 L j`. -/
abbrev opensR (e : Wd) (p : List Dir) (j : ℕ) : List ℕ := (opensS e p j).reverse

theorem opensS_dep : ∀ (e : Wd) (p : List Dir) {t : ℕ × ℕ} {m : ℕ} (j : ℕ),
    e.dS p = some t → e.dep p true = some m → opensS e p j = j :: startsA e p true j
  | .cat x _, .l :: p, _, _, j, hd, hdep => opensS_dep x p j hd hdep
  | .cap _ a, .c :: p, _, _, j, _, hdep => by
      rw [Wd.dep] at hdep
      obtain ⟨d', hd', _⟩ := Option.map_eq_some_iff.mp hdep
      simp [opensS, startsA, hd']
  | .mk _ _ _ _, [.s], _, _, _, _, hdep => by simp [Wd.dep] at hdep
  | .one _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .put _ _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .sm _ _ _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .inn _ _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .ptr _ _ _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .ovr _ _ _ _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .nst _ _ _ _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .hi _ _ _, _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, [], _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, .r :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, .c :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cat _ _, .s :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, [], _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, .l :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, .r :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .cap _ _, .s :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, [], _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .l :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .r :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .c :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .s :: _ :: _, _, _, _, hd, _ => by simp [Wd.dS] at hd

theorem opensS_cap_of_dS {s : Sp} {a : Wd} {p : List Dir} {t : ℕ × ℕ} (j : ℕ) (hd : a.dS p = some t) :
    opensS (.cap s a) (.c :: p) j = opensS a p j := by
  rw [opensS]
  cases hdep : a.dep p true with
  | none => rfl
  | some m => exact (opensS_dep a p j hd hdep).symm

/-! ## 2. Exact descriptions for `rows_rank` tapes (`rows_rank_opens`, `rows_reads`) -/

theorem opAmt_opn_mul {c : Cnf} {f : NONote} (hf : (0 : NONote) < f) :
    opAmt .opn (cnfMulPow c f) = some (cnfMulPow c f) := by
  unfold opAmt
  refine if_pos ?_
  rw [List.all_eq_true]
  rintro ⟨o, e⟩ hd
  cases o with
  | some _ => simp
  | none =>
      have hpos : (0 : NONote) < e := pos_mul hf c e hd
      simp [decide_eq_true hpos]

theorem cnfMulPow_isEmpty {c : Cnf} {f : NONote} : (cnfMulPow c f).isEmpty = c.isEmpty := by
  cases c with
  | nil => rfl
  | cons a t =>
      change (if (0 : NONote) < f then [(a.1, a.2 + f)] else a :: t).isEmpty = false
      split <;> rfl

theorem rowE_pos (n z : ℕ) (r : List ℕ) : (0 : NONote) < rowOrd n z r := by
  change (0 : NONote).repr < (rowOrd n z r).repr
  exact pos_iff_ne_zero.mpr (rowOrd_ne n z r)

/-- **Computable-slot rank theorem**: `RoadCrossRootSameRank.rows_rank` with the start list computed
directly by `opensR w p (slot B.rows)` instead of an existential `L`. -/
theorem rows_rank_opens {B : Tr} {s : Sp} {w : Wd} {p : List Dir} {D : Desc} {k : SKey} {c : Cnf}
    {m : ℕ × ℕ} (hB : B.desc = some D) (hk : s.key = some k) (hd : w.dS p = some m)
    (hc : w.inc D k = some c) (ne : c.isEmpty ≠ true)
    (r : List ℕ) (hr : ∀ t ∈ r, t ≤ m.1 + 1) :
    Block (B.rows ++ (w.den (slot B.rows) ++
      poR (opensR w p (slot B.rows)) ((0 :: r).map .inl) (slot B.rows + (w.den (slot B.rows)).length)))
      (fnS k (offset (fnS k) D.rank + cnfVal εF c * (ω : O) ^ (rowOrd m.1 m.2 r).repr)) := by
  have R := Tr.reads B hB
  obtain ⟨g, jl⟩ := s.jumps hk
  obtain ⟨L, b, l, de, _, oe, cl, lt, z, _⟩ := markS_opens w p hd hc
  obtain ⟨h, mS, all⟩ := Moves.all_rows m.1 L b cl l lt de
  obtain ⟨r0, u, e, q, mV⟩ := all r hr
  have ee : (exN m.1 r0 (powN (natN (zp l + 1)))).repr + ((u : ℕ) : O) = (rowOrd m.1 m.2 r).repr := by
    rw [rowOrd, e, outS_eq q u, addN_repr, natN_repr, z]
  rw [ee] at mV
  have x0 := val_pos_ne ne
  have E0 := rowOrd_ne m.1 m.2 r
  have x := pow_exact jl D.rank_eps mV mS (Wd.spec w R.ok g jl le_rfl D.rank_eps hc).pass x0 E0
    (cutOf_spec (rowOrd m.1 m.2 r)).1
  have y := x R.block R.len (.start jl D.rank_eps)
  rw [zero_add] at y
  have om : ω ≤ cnfVal εF c * (ω : O) ^ (rowOrd m.1 m.2 r).repr := by
    have a : (ω : O) ≤ (ω : O) ^ (rowOrd m.1 m.2 r).repr := by
      have t := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr E0))
      rwa [opow_one] at t
    exact a.trans (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.mpr x0))
  have q' : tailF (fnS k) D.rank (cnfVal εF c * (ω : O) ^ (rowOrd m.1 m.2 r).repr) =
      fnS k (offset (fnS k) D.rank + cnfVal εF c * (ω : O) ^ (rowOrd m.1 m.2 r).repr) :=
    pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)
  rw [← q', opensR, ← oe (slot B.rows)]
  exact y

/-- **Exact description**: every `rows_rank` tape whose step `k` accepts `finS .opn k D (cnfMulPow c (rowOrd ...))`
is read by that `Desc`. -/
theorem rows_reads {B : Tr} {s : Sp} {w : Wd} {p : List Dir} {D E : Desc} {k : SKey} {c : Cnf}
    {m : ℕ × ℕ} (hB : B.desc = some D) (hk : s.key = some k) (hd : w.dS p = some m)
    (hc : w.inc D k = some c) (r : List ℕ) (hr : ∀ t ∈ r, t ≤ m.1 + 1)
    (hE : finS .opn k D (cnfMulPow c (rowOrd m.1 m.2 r)) = some E) :
    Reads (B.rows ++ (w.den (slot B.rows) ++
      poR (opensR w p (slot B.rows)) ((0 :: r).map .inl) (slot B.rows + (w.den (slot B.rows)).length))) E := by
  have R := Tr.reads B hB
  obtain ⟨g, jl⟩ := s.jumps hk
  have gc : Good c := (Wd.spec w R.ok g jl le_rfl D.rank_eps hc).good
  have hlen : 0 < (B.rows ++ (w.den (slot B.rows) ++
      poR (opensR w p (slot B.rows)) ((0 :: r).map .inl) (slot B.rows + (w.den (slot B.rows)).length))).length := by
    rw [List.length_append]; exact Nat.lt_of_lt_of_le R.len (Nat.le_add_right _ _)
  refine finS_reads g R.ok (gc.mul (rowOrd m.1 m.2 r)) hlen hE fun ne d hd' => ?_
  rw [opAmt_opn_mul (rowE_pos m.1 m.2 r)] at hd'
  obtain rfl := Option.some.inj hd'
  rw [(cnfMulPow_spec gc.sorted (rowOrd m.1 m.2 r)).2]
  have nec : c.isEmpty ≠ true := by rwa [cnfMulPow_isEmpty] at ne
  exact rows_rank_opens hB hk hd hc nec r hr

/-- For the `ε`-step (`s = .eps`), `finS` always succeeds whenever `c` is non-empty. -/
theorem rows_reads_eps {B : Tr} {w : Wd} {p : List Dir} {D : Desc} {c : Cnf} {m : ℕ × ℕ}
    (hB : B.desc = some D) (hd : w.dS p = some m) (hc : w.inc D none = some c) (ne : c.isEmpty ≠ true)
    (r : List ℕ) (hr : ∀ t ∈ r, t ≤ m.1 + 1) :
    Reads (B.rows ++ (w.den (slot B.rows) ++
      poR (opensR w p (slot B.rows)) ((0 :: r).map .inl) (slot B.rows + (w.den (slot B.rows)).length)))
      (D.add (cnfMulPow c (rowOrd m.1 m.2 r))) := by
  refine rows_reads (s := .eps) hB rfl hd hc r hr ?_
  unfold finS
  rw [if_neg (by rwa [cnfMulPow_isEmpty]), opAmt_opn_mul (rowE_pos m.1 m.2 r)]
  rfl

/-! ## 3. Words between rows at the tape level (`words_rows_rank`, `words_rows_reads`) -/

/-- **Words between rows at the level of ranks**: lifts `Moves.every_exp` (+ trailing outermost rows)
to a tape-level `Block` theorem. Any `h`-bounded words inserted between the rows leave the rank unchanged. -/
theorem words_rows_rank {B : Tr} {s : Sp} {w : Wd} {p : List Dir} {D : Desc} {sk : SKey} {c : Cnf}
    {m : ℕ × ℕ} (hB : B.desc = some D) (hk : s.key = some sk) (hd : w.dS p = some m)
    (hc : w.inc D sk = some c) (ne : c.isEmpty ≠ true) :
    ∃ h : O → O, Moves w.den h ∧
      ∀ (mid : List Post) (t u : ℕ), t ≤ m.1 →
        (∀ s', .inl s' ∈ mid → s' ≤ m.1 + 1) →
        (∀ mw : Mw, .inr mw ∈ mid → ∀ r, mw.1.2 r ≤ h r) →
        Block (B.rows ++ (w.den (slot B.rows) ++
          poR (opensR w p (slot B.rows))
            (.inl 0 :: (mid ++ [.inl t] ++ (List.replicate u (m.1 + 1)).map .inl))
            (slot B.rows + (w.den (slot B.rows)).length)))
          (fnS sk (offset (fnS sk) D.rank +
            cnfVal εF c * (ω : O) ^ (rowOrd m.1 m.2 (skR mid ++ [t] ++ List.replicate u (m.1 + 1))).repr)) := by
  have R := Tr.reads B hB
  obtain ⟨g, jl⟩ := s.jumps hk
  obtain ⟨L, b, l, de, _, oe, cl, lt, z, _⟩ := markS_opens w p hd hc
  obtain ⟨h, mS, every⟩ := Moves.every_exp m.1 L b cl l lt de
  refine ⟨h, mS, fun mid t u ht hmid hmw => ?_⟩
  have base := every mid t ht hmid hmw
  have mV0 := Moves.closes mS.mono mS.le base u
  have mV : Moves (fun j => w.den j ++ poR (opens m.1 L j)
      (.inl 0 :: (mid ++ [.inl t] ++ (List.replicate u (m.1 + 1)).map .inl))
      (j + (w.den j).length))
      (powF h ((exN m.1 (skR mid ++ [t]) (powN (natN (zp l + 1)))).repr + (u : O))) := by
    refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) mV0
    conv_rhs => rw [← List.cons_append, poR_append, poR_outer]
    simp only [List.length_append, List.append_assoc, Nat.add_assoc]
  have ee : (exN m.1 (skR mid ++ [t]) (powN (natN (zp l + 1)))).repr + ((u : ℕ) : O) =
      (rowOrd m.1 m.2 (skR mid ++ [t] ++ List.replicate u (m.1 + 1))).repr := by
    have hq : skR mid ++ [t] = [] ∨ ∃ k t', t' ≤ m.1 ∧ skR mid ++ [t] = k ++ [t'] :=
      .inr ⟨skR mid, t, ht, rfl⟩
    rw [rowOrd, outS_eq hq u, addN_repr, natN_repr, z]
  rw [ee] at mV
  have x0 := val_pos_ne ne
  have E0 := rowOrd_ne m.1 m.2 (skR mid ++ [t] ++ List.replicate u (m.1 + 1))
  have x := pow_exact jl D.rank_eps mV mS (Wd.spec w R.ok g jl le_rfl D.rank_eps hc).pass x0 E0
    (cutOf_spec (rowOrd m.1 m.2 (skR mid ++ [t] ++ List.replicate u (m.1 + 1)))).1
  have y := x R.block R.len (.start jl D.rank_eps)
  rw [zero_add] at y
  have om : ω ≤ cnfVal εF c * (ω : O) ^ (rowOrd m.1 m.2 (skR mid ++ [t] ++ List.replicate u (m.1 + 1))).repr := by
    have a : (ω : O) ≤ (ω : O) ^ (rowOrd m.1 m.2 (skR mid ++ [t] ++ List.replicate u (m.1 + 1))).repr := by
      have t' := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr E0))
      rwa [opow_one] at t'
    exact a.trans (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.mpr x0))
  have q' : tailF (fnS sk) D.rank
      (cnfVal εF c * (ω : O) ^ (rowOrd m.1 m.2 (skR mid ++ [t] ++ List.replicate u (m.1 + 1))).repr) =
      fnS sk (offset (fnS sk) D.rank +
        cnfVal εF c * (ω : O) ^ (rowOrd m.1 m.2 (skR mid ++ [t] ++ List.replicate u (m.1 + 1))).repr) :=
    pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)
  rw [← q', opensR, ← oe (slot B.rows)]
  exact y

/-- **Description invariance under bounded words between rows**: any tape from `words_rows_rank`
gets the exact same `Desc` as the word-free row list `skR mid ++ [t] ++ List.replicate u (m.1 + 1)`. -/
theorem words_rows_reads {B : Tr} {s : Sp} {w : Wd} {p : List Dir} {D : Desc} {sk : SKey} {c : Cnf}
    {m : ℕ × ℕ} (hB : B.desc = some D) (hk : s.key = some sk) (hd : w.dS p = some m)
    (hc : w.inc D sk = some c) :
    ∃ h : O → O, Moves w.den h ∧
      ∀ (mid : List Post) (t u : ℕ) {E : Desc}, t ≤ m.1 →
        (∀ s', .inl s' ∈ mid → s' ≤ m.1 + 1) →
        (∀ mw : Mw, .inr mw ∈ mid → ∀ r, mw.1.2 r ≤ h r) →
        finS .opn sk D (cnfMulPow c (rowOrd m.1 m.2 (skR mid ++ [t] ++ List.replicate u (m.1 + 1)))) = some E →
        Reads (B.rows ++ (w.den (slot B.rows) ++
          poR (opensR w p (slot B.rows))
            (.inl 0 :: (mid ++ [.inl t] ++ (List.replicate u (m.1 + 1)).map .inl))
            (slot B.rows + (w.den (slot B.rows)).length))) E := by
  by_cases ne : c.isEmpty = true
  · obtain ⟨L, b, l, de, _, _, cl, lt, _, _⟩ := markS_opens w p hd hc
    obtain ⟨h, mS, _⟩ := Moves.every_exp m.1 L b cl l lt de
    refine ⟨h, mS, fun mid t u E _ _ _ hE => ?_⟩
    exfalso
    unfold finS at hE
    rw [if_pos (by rw [cnfMulPow_isEmpty, ne])] at hE
    cases hE
  · have R := Tr.reads B hB
    obtain ⟨g, jl⟩ := s.jumps hk
    have gc : Good c := (Wd.spec w R.ok g jl le_rfl D.rank_eps hc).good
    obtain ⟨h, mS, wr⟩ := words_rows_rank hB hk hd hc ne
    refine ⟨h, mS, fun mid t u E ht hmid hmw hE => ?_⟩
    have hlen : 0 < (B.rows ++ (w.den (slot B.rows) ++
        poR (opensR w p (slot B.rows))
          (.inl 0 :: (mid ++ [.inl t] ++ (List.replicate u (m.1 + 1)).map .inl))
          (slot B.rows + (w.den (slot B.rows)).length))).length := by
      rw [List.length_append]; exact Nat.lt_of_lt_of_le R.len (Nat.le_add_right _ _)
    refine finS_reads g R.ok (gc.mul _) hlen hE fun _ d hd' => ?_
    rw [opAmt_opn_mul (rowE_pos m.1 m.2 _)] at hd'
    obtain rfl := Option.some.inj hd'
    rw [(cnfMulPow_spec gc.sorted _).2]
    exact wr mid t u ht hmid hmw

/-! ## 4. Sound-and-complete continuation-passing raw-tape reader (`readRows`, `readRows_iff`) -/

theorem nodeRow_getD3 {s m : ℕ} (hs : s ≠ 0) : (nodeRow s m).1.getD 3 0 = s := by
  rw [nodeRow, if_neg hs]; rfl

theorem opensS_ge : ∀ (e : Wd) (p : List Dir) {m : ℕ × ℕ} (j : ℕ),
    e.dS p = some m → ∀ s ∈ opensS e p j, j ≤ s
  | .cat x _, .l :: p, _, j, hd => opensS_ge x p j hd
  | .cap _ a, .c :: p, _, j, hd => by
      rw [Wd.dS] at hd
      cases hdep : a.dep p true with
      | some d =>
          intro s hs
          rw [opensS, hdep] at hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact le_rfl
          · have h1 := (startsA_strict a p true j hdep).1 s hs
            exact (h1.resolve_right (fun h => by cases h.1)).le
      | none =>
          rw [hdep] at hd
          rw [opensS, hdep]
          exact opensS_ge a p j hd
  | .mk _ w p _, [.s], _, j, hd => by
      rw [Wd.dS] at hd
      obtain ⟨m', hm', _⟩ := Option.map_eq_some_iff.mp hd
      exact opensS_ge w p j hm'
  | .one _, _, _, _, hd => by simp [Wd.dS] at hd
  | .put _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .sm _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .inn _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .ptr _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .ovr _ _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .nst _ _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .hi _ _ _, _, _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, [], _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, .r :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, .c :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cat _ _, .s :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, [], _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, .l :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, .r :: _, _, _, hd => by simp [Wd.dS] at hd
  | .cap _ _, .s :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, [], _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .l :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .r :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .c :: _, _, _, hd => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .s :: _ :: _, _, _, hd => by simp [Wd.dS] at hd

theorem opensR_ne_zero {e : Wd} {p : List Dir} {m : ℕ × ℕ} {j : ℕ} (hj : j ≠ 0) (hd : e.dS p = some m) :
    ∀ s ∈ opensR e p j, s ≠ 0 := by
  intro s hs
  have hge := opensS_ge e p j hd s (List.mem_reverse.mp hs)
  omega

/-- Find the index `t < os.length` whose `nodeRow (os.getD t 0) p` matches row `x`. -/
def findTarget (os : List ℕ) (p : ℕ) (x : Row × ℕ) : Option ℕ :=
  (List.range os.length).find? fun t => decide (nodeRow (os.getD t 0) p = x)

theorem findTarget_sound {os : List ℕ} {p : ℕ} {x : Row × ℕ} {t : ℕ}
    (h : findTarget os p x = some t) : t < os.length ∧ nodeRow (os.getD t 0) p = x := by
  unfold findTarget at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  exact ⟨List.mem_range.mp hmem, of_decide_eq_true hpred⟩

theorem findTarget_complete {os : List ℕ} {p t : ℕ} (hnd : os.Nodup) (hnz : ∀ s ∈ os, s ≠ 0)
    (ht : t < os.length) : findTarget os p (nodeRow (os.getD t 0) p) = some t := by
  have hex : (findTarget os p (nodeRow (os.getD t 0) p)).isSome = true := by
    unfold findTarget
    rw [List.find?_isSome]
    exact ⟨t, List.mem_range.mpr ht, decide_eq_true rfl⟩
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hex
  obtain ⟨hlt', heq⟩ := findTarget_sound ht'
  have hs1 : os.getD t' 0 = os[t'] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
  have hs2 : os.getD t 0 = os[t] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  have hnz1 : os.getD t' 0 ≠ 0 := by rw [hs1]; exact hnz _ (List.getElem_mem hlt')
  have hnz2 : os.getD t 0 ≠ 0 := by rw [hs2]; exact hnz _ (List.getElem_mem ht)
  have hval : os[t'] = os[t] := by
    have h1 := congrArg (fun r : Row × ℕ => r.1.getD 3 0) heq
    rw [nodeRow_getD3 hnz1, nodeRow_getD3 hnz2, hs1, hs2] at h1
    exact h1
  have hteq : t' = t := (List.Nodup.getElem_inj_iff hnd).mp hval
  rwa [hteq] at ht'

theorem rowsTo_len' (a : ℕ) : ∀ (p u : ℕ), (rowsTo a p u).length = u
  | _, 0 => rfl
  | p, u + 1 => by simp [rowsTo, rowsTo_len' a (p + 1) u]

theorem poR_inl_len (os : List ℕ) : ∀ (r : List ℕ) (p : ℕ),
    (poR os (r.map .inl) p).length = r.length
  | [], _ => rfl
  | _ :: tl, p => by simp [poR, poR_inl_len os tl (p + 1)]

/-- Parse a suffix `R` of rows targeting slots in `os` starting at tape position `p`. -/
def parseTargets (os : List ℕ) : ℕ → Pat → Option (List ℕ)
  | _, [] => some []
  | p, x :: xs => (findTarget os p x).bind fun t => (parseTargets os (p + 1) xs).map (t :: ·)

theorem parseTargets_sound {os : List ℕ} : ∀ {p : ℕ} {R : Pat} {r : List ℕ},
    parseTargets os p R = some r → (∀ t ∈ r, t < os.length) ∧ poR os (r.map .inl) p = R
  | _, [], r, h => by
      obtain rfl := Option.some.inj h
      exact ⟨fun _ hm => absurd hm List.not_mem_nil, rfl⟩
  | p, x :: xs, r, h => by
      rw [parseTargets] at h
      obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlt, hrow⟩ := findTarget_sound ht
      obtain ⟨hlts, hpo⟩ := parseTargets_sound hrs
      refine ⟨fun t' hm => ?_, ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hlt
        · exact hlts t' hm
      · rw [List.map_cons, poR, hrow, hpo]

theorem parseTargets_complete {os : List ℕ} (hnd : os.Nodup) (hnz : ∀ s ∈ os, s ≠ 0) :
    ∀ {p : ℕ} {r : List ℕ}, (∀ t ∈ r, t < os.length) →
      parseTargets os p (poR os (r.map .inl) p) = some r
  | _, [], _ => rfl
  | p, t :: rs, hr => by
      rw [List.map_cons, poR, parseTargets]
      rw [findTarget_complete hnd hnz (hr t List.mem_cons_self), Option.bind_some]
      rw [parseTargets_complete hnd hnz (fun t' ht' => hr t' (List.mem_cons_of_mem _ ht'))]
      rfl

/-- Continuation-passing reader for `Wd.dep` + `startsA`, avoiding any `d` or `starts` enumeration. -/
def rdAO {β : Type} (rec : SKey → ℕ → Pat → Option Cnf) (cs : List SCand) (D : Desc) :
    ℕ → Bool → SKey → ℕ → Pat → (List ℕ → ℕ → Cnf → Option β) → Option β
  | 0, _, _, _, _, _ => none
  | f + 1, o, k, j, S, cont =>
      ((List.range S.length).findSome? fun m =>
        (rec k j (S.take m)).bind fun c1 =>
          (rec k (j + m) (S.drop m)).bind fun c2 =>
            cont [j + m] 0 (cnfAdd c1 c2)).orElse fun _ =>
      ((List.range S.length).findSome? fun m =>
        (rec k (j + m) (S.drop m)).bind fun c2 =>
          rdAO rec cs D f o k j (S.take m) fun st d c1 =>
            cont st d (cnfAdd c1 c2)).orElse fun _ =>
      ((List.range S.length).findSome? fun m =>
        (rec k j (S.take m)).bind fun c1 =>
          rdAO rec cs D f false k (j + m) (S.drop m) fun st d c2 =>
            cont st d (cnfAdd c1 c2)).orElse fun _ =>
      if S = S.dropLast ++ [nodeRow j (j + S.dropLast.length)] then
        cs.findSome? fun x =>
          rdAO rec cs D f true x.key j S.dropLast fun st d c1 =>
            if c1.isEmpty = true then none
            else (absorbS D k x.key (cnfMulPow c1 nOne)).bind fun c =>
              cont (if o then st else j :: st) (if o then d else d + 1) c
      else none

/-- Continuation-passing reader for `Wd.dS` + `opensR`, avoiding any `d`, `z`, or `opens` loops. -/
def rdTO {β : Type} (rec : SKey → ℕ → Pat → Option Cnf) (cs : List SCand) (D : Desc) :
    ℕ → SKey → ℕ → Pat → (List ℕ → ℕ × ℕ → Cnf → Option β) → Option β
  | 0, _, _, _, _ => none
  | f + 1, k, j, S, cont =>
      ((List.range S.length).findSome? fun m =>
        (rec k (j + m) (S.drop m)).bind fun c2 =>
          rdTO rec cs D f k j (S.take m) fun os mn c1 =>
            cont os mn (cnfAdd c1 c2)).orElse fun _ =>
      (if S = S.dropLast ++ [nodeRow j (j + S.dropLast.length)] then
        cs.findSome? fun x =>
          (rdAO rec cs D f true x.key j S.dropLast fun st d c1 =>
            if c1.isEmpty = true then none
            else (absorbS D k x.key (cnfMulPow c1 nOne)).bind fun c =>
              cont (j :: st).reverse (d, 0) c).orElse fun _ =>
          rdTO rec cs D f x.key j S.dropLast fun os mn c1 =>
            if c1.isEmpty = true then none
            else (absorbS D k x.key (cnfMulPow c1 nOne)).bind fun c =>
              cont os mn c
      else none).orElse fun _ =>
      (List.range S.length).findSome? fun q =>
        let V := S.take q
        let v := S.length - q - 1
        cs.findSome? fun x =>
          rdTO rec cs D f x.key j V fun os mn c1 =>
            if S = V ++ rowsTo (os.getD 0 0) (j + q) (v + 1) ∧ c1.isEmpty ≠ true then
              (absorbS D k x.key (cnfMulPow c1 (rpN mn.1 (mn.2 + v)))).bind fun c =>
                cont os (mn.1, mn.2 + v + 1) c
            else none

theorem rdAO_tree {β : Type} {n : ℕ} {D : Desc} {rec : SKey → ℕ → Pat → Option Cnf} {cs : List SCand}
    (hc : ∀ x ∈ cs, StepOK n x)
    (hr : ∀ k j S {c : Cnf}, rec k j S = some c → ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c) :
    ∀ (f : ℕ) (o : Bool) (k : SKey) (j : ℕ) (S : Pat) (cont : List ℕ → ℕ → Cnf → Option β) {b : β},
      rdAO rec cs D f o k j S cont = some b →
      ∃ (e : Wd) (p : List Dir) (d : ℕ) (c : Cnf),
        e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ e.dep p o = some d ∧
        cont (startsA e p o j) d c = some b
  | 0, _, _, _, _, _, _, h => by cases h
  | f + 1, o, k, j, S, cont, b, h => by
      rw [rdAO] at h
      rcases orElse_split h with h | h
      · obtain ⟨m, hm, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨c2, h2, hc'⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x, ax, dx, ix⟩ := hr k j (S.take m) h1
        obtain ⟨y, ay, dy, iy⟩ := hr k (j + m) (S.drop m) h2
        have lm : (x.den j).length = m := by rw [dx, take_len hm]
        refine ⟨.cat x y, [], 0, cnfAdd c1 c2, by rw [Wd.At]; exact ⟨ax, ay⟩, ?_, ?_, ?_, ?_⟩
        · rw [Wd.den, two, lm, dx, dy, List.take_append_drop]
        · rw [Wd.inc, ix, Option.bind_some, iy]; rfl
        · rw [Wd.dep]
        · rw [startsA, lm]; exact hc'
      rcases orElse_split h with h | h
      · obtain ⟨m, hm, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨c2, h2, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨y, ay, dy, iy⟩ := hr k (j + m) (S.drop m) h2
        obtain ⟨x, p, d, c1, ax, dx, ix, px, hc'⟩ := rdAO_tree hc hr f o k j (S.take m) _ h
        have lm : (x.den j).length = m := by rw [dx, take_len hm]
        refine ⟨.cat x y, .l :: p, d, cnfAdd c1 c2, by rw [Wd.At]; exact ⟨ax, ay⟩, ?_, ?_, ?_, ?_⟩
        · rw [Wd.den, two, lm, dx, dy, List.take_append_drop]
        · rw [Wd.inc, ix, Option.bind_some, iy]; rfl
        · rw [Wd.dep]; exact px
        · rw [startsA]; exact hc'
      rcases orElse_split h with h | h
      · obtain ⟨m, hm, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x, ax, dx, ix⟩ := hr k j (S.take m) h1
        obtain ⟨y, p, d, c2, ay, dy, iy, py, hc'⟩ := rdAO_tree hc hr f false k (j + m) (S.drop m) _ h
        have lm : (x.den j).length = m := by rw [dx, take_len hm]
        refine ⟨.cat x y, .r :: p, d, cnfAdd c1 c2, by rw [Wd.At]; exact ⟨ax, ay⟩, ?_, ?_, ?_, ?_⟩
        · rw [Wd.den, two, lm, dx, dy, List.take_append_drop]
        · rw [Wd.inc, ix, Option.bind_some, iy]; rfl
        · rw [Wd.dep]; exact py
        · rw [startsA, lm]; exact hc'
      · split at h
        swap
        · cases h
        next er =>
        obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨s, as, _, ks, _⟩ := hc x hx
        obtain ⟨a, p, d, c1, aa, da, ia, pa, h⟩ := rdAO_tree hc hr f true x.key j S.dropLast _ h
        split at h
        · cases h
        next ne =>
        obtain ⟨c, hab, hc'⟩ := Option.bind_eq_some_iff.mp h
        refine ⟨.cap s a, .c :: p, if o then d else d + 1, c, by rw [Wd.At]; exact ⟨as, aa⟩, ?_, ?_, ?_, ?_⟩
        · rw [Wd.den, capStep, da]; exact er.symm
        · rw [Wd.inc, ks, Option.bind_some, ia, Option.bind_some, if_neg ne]; exact hab
        · rw [Wd.dep, pa]; cases o <;> rfl
        · rw [startsA]; exact hc'

theorem rdTO_tree {β : Type} {n : ℕ} {D : Desc} {rec : SKey → ℕ → Pat → Option Cnf} {cs : List SCand}
    (hc : ∀ x ∈ cs, StepOK n x)
    (hr : ∀ k j S {c : Cnf}, rec k j S = some c → ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c) :
    ∀ (f : ℕ) (k : SKey) (j : ℕ) (S : Pat) (cont : List ℕ → ℕ × ℕ → Cnf → Option β) {b : β},
      rdTO rec cs D f k j S cont = some b →
      ∃ (e : Wd) (p : List Dir) (mn : ℕ × ℕ) (c : Cnf),
        e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ e.dS p = some mn ∧
        cont (opensR e p j) mn c = some b
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, k, j, S, cont, b, h => by
      rw [rdTO] at h
      rcases orElse_split h with h | h
      · obtain ⟨m, hm, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨c2, h2, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨y, ay, dy, iy⟩ := hr k (j + m) (S.drop m) h2
        obtain ⟨x, p, mn, c1, ax, dx, ix, px, hc'⟩ := rdTO_tree hc hr f k j (S.take m) _ h
        have lm : (x.den j).length = m := by rw [dx, take_len hm]
        refine ⟨.cat x y, .l :: p, mn, cnfAdd c1 c2, by rw [Wd.At]; exact ⟨ax, ay⟩, ?_, ?_, ?_, ?_⟩
        · rw [Wd.den, two, lm, dx, dy, List.take_append_drop]
        · rw [Wd.inc, ix, Option.bind_some, iy]; rfl
        · rw [Wd.dS]; exact px
        · rw [opensR, opensS]; exact hc'
      rcases orElse_split h with h | h
      · split at h
        swap
        · cases h
        next er =>
        obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨s, as, _, ks, _⟩ := hc x hx
        rcases orElse_split h with h | h
        · obtain ⟨a, p, d, c1, aa, da, ia, pa, h⟩ := rdAO_tree hc hr f true x.key j S.dropLast _ h
          split at h
          · cases h
          next ne =>
          obtain ⟨c, hab, hc'⟩ := Option.bind_eq_some_iff.mp h
          refine ⟨.cap s a, .c :: p, (d, 0), c, by rw [Wd.At]; exact ⟨as, aa⟩, ?_, ?_, ?_, ?_⟩
          · rw [Wd.den, capStep, da]; exact er.symm
          · rw [Wd.inc, ks, Option.bind_some, ia, Option.bind_some, if_neg ne]; exact hab
          · rw [Wd.dS, pa]
          · rw [opensR, opensS, pa]; exact hc'
        · obtain ⟨a, p, mn, c1, aa, da, ia, pa, h⟩ := rdTO_tree hc hr f x.key j S.dropLast _ h
          split at h
          · cases h
          next ne =>
          obtain ⟨c, hab, hc'⟩ := Option.bind_eq_some_iff.mp h
          refine ⟨.cap s a, .c :: p, mn, c, by rw [Wd.At]; exact ⟨as, aa⟩, ?_, ?_, ?_, ?_⟩
          · rw [Wd.den, capStep, da]; exact er.symm
          · rw [Wd.inc, ks, Option.bind_some, ia, Option.bind_some, if_neg ne]; exact hab
          · exact Wd.dS_cap.mpr (.inr pa)
          · rw [opensR, opensS_cap_of_dS j pa]; exact hc'
      · obtain ⟨q, hq, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨s, as, _, ks, _⟩ := hc x hx
        obtain ⟨w, p, mn, c1, aw, dw, iw, pw, h⟩ := rdTO_tree hc hr f x.key j (S.take q) _ h
        split at h
        swap
        · cases h
        next hcond =>
        obtain ⟨hS, ne⟩ := hcond
        obtain ⟨c, hab, hc'⟩ := Option.bind_eq_some_iff.mp h
        have lq : (w.den j).length = q := by rw [dw, take_len hq]
        have hhead : (opensR w p j).getD 0 0 = w.mkpos p j := by
          obtain ⟨L, _, _, _, pe, oe, _, _, _, _⟩ := markS_opens w p pw iw
          rw [opensR, ← oe j, pe j, opens]; rfl
        refine ⟨.mk s w p (S.length - q - 1), [.s], (mn.1, mn.2 + (S.length - q - 1) + 1), c,
          by rw [Wd.At]; exact ⟨as, aw⟩, ?_, ?_, ?_, ?_⟩
        · rw [Wd.mk_den pw, lq, dw, ← hhead]; exact hS.symm
        · rw [Wd.inc, pw, Option.bind_some, ks, Option.bind_some, iw, Option.bind_some, if_neg ne]
          exact hab
        · rw [Wd.dS, pw]; rfl
        · rw [opensR, opensS]; exact hc'

theorem rdAO_complete {β : Type} {n K : ℕ} {D : Desc} {cs : List SCand}
    {rec : SKey → ℕ → Pat → Option Cnf}
    (ok : D.Ok)
    (hr : ∀ (e : Wd) (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf},
      KGoodS k → Jumps L (fnS k) → AtT D.rank j → e.At n → e.In cs → e.inc D k = some c →
      (e.den j).length ≤ K → rec k j (e.den j) = some c) :
    ∀ (e : Wd) (p : List Dir) (f : ℕ) (o : Bool) (d : ℕ) (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf}
      (cont : List ℕ → ℕ → Cnf → Option β),
      KGoodS k → Jumps L (fnS k) → AtT D.rank j → e.At n → e.In cs → e.dep p o = some d →
      e.inc D k = some c → (e.den j).length < f → (e.den j).length ≤ K →
      (cont (startsA e p o j) d c).isSome = true →
      (rdAO rec cs D f o k j (e.den j) cont).isSome = true
  | _, _, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, _, _ => by omega
  | .cat x y, [], f + 1, o, d, k, L, j, c, cont, gk, jl, hat, ha, hmem, hdep, hinc, hl, hK, hcont => by
      rw [Wd.dep] at hdep; obtain rfl := Option.some.inj hdep
      rw [Wd.inc] at hinc
      obtain ⟨c1, h1, hinc⟩ := Option.bind_eq_some_iff.mp hinc
      obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.mp hinc
      rw [Wd.At] at ha
      have px := x.pos j; have py := y.pos (j + (x.den j).length)
      have ed : (Wd.cat x y).den j = x.den j ++ y.den (j + (x.den j).length) := by rw [Wd.den, two]
      rw [ed] at hl hK ⊢
      rw [List.length_append] at hl hK
      have hx_mem : x.In cs := fun s hs => hmem s (List.mem_append_left _ hs)
      have hy_mem : y.In cs := fun s hs => hmem s (List.mem_append_right _ hs)
      have hat2 : AtT D.rank (j + (x.den j).length) :=
        hat.next jl fun r a b => (x.spec ok gk jl a b h1).pass
      rw [rdAO]
      refine isSome_orElse' ?_
      rw [List.findSome?_isSome_iff]
      refine ⟨(x.den j).length, List.mem_range.mpr (by rw [List.length_append]; omega), ?_⟩
      rw [List.take_left, List.drop_left,
        hr x k L j gk jl hat ha.1 hx_mem h1 (by omega), Option.bind_some,
        hr y k L (j + (x.den j).length) gk jl hat2 ha.2 hy_mem h2 (by omega), Option.bind_some]
      simpa [startsA] using hcont
  | .cat x y, .l :: p, f + 1, o, d, k, L, j, c, cont, gk, jl, hat, ha, hmem, hdep, hinc, hl, hK, hcont => by
      rw [Wd.dep] at hdep
      rw [Wd.inc] at hinc
      obtain ⟨c1, h1, hinc⟩ := Option.bind_eq_some_iff.mp hinc
      obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.mp hinc
      rw [Wd.At] at ha
      have px := x.pos j; have py := y.pos (j + (x.den j).length)
      have ed : (Wd.cat x y).den j = x.den j ++ y.den (j + (x.den j).length) := by rw [Wd.den, two]
      rw [ed] at hl hK ⊢
      rw [List.length_append] at hl hK
      have hx_mem : x.In cs := fun s hs => hmem s (List.mem_append_left _ hs)
      have hy_mem : y.In cs := fun s hs => hmem s (List.mem_append_right _ hs)
      have hat2 : AtT D.rank (j + (x.den j).length) :=
        hat.next jl fun r a b => (x.spec ok gk jl a b h1).pass
      rw [rdAO]
      refine isSome_orElse (isSome_orElse' ?_)
      rw [List.findSome?_isSome_iff]
      refine ⟨(x.den j).length, List.mem_range.mpr (by rw [List.length_append]; omega), ?_⟩
      rw [List.take_left, List.drop_left,
        hr y k L (j + (x.den j).length) gk jl hat2 ha.2 hy_mem h2 (by omega), Option.bind_some]
      exact rdAO_complete ok hr x p f o d k L j _ gk jl hat ha.1 hx_mem hdep h1 (by omega) (by omega)
        (by simpa [startsA] using hcont)
  | .cat x y, .r :: p, f + 1, o, d, k, L, j, c, cont, gk, jl, hat, ha, hmem, hdep, hinc, hl, hK, hcont => by
      rw [Wd.dep] at hdep
      rw [Wd.inc] at hinc
      obtain ⟨c1, h1, hinc⟩ := Option.bind_eq_some_iff.mp hinc
      obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.mp hinc
      rw [Wd.At] at ha
      have px := x.pos j; have py := y.pos (j + (x.den j).length)
      have ed : (Wd.cat x y).den j = x.den j ++ y.den (j + (x.den j).length) := by rw [Wd.den, two]
      rw [ed] at hl hK ⊢
      rw [List.length_append] at hl hK
      have hx_mem : x.In cs := fun s hs => hmem s (List.mem_append_left _ hs)
      have hy_mem : y.In cs := fun s hs => hmem s (List.mem_append_right _ hs)
      have hat2 : AtT D.rank (j + (x.den j).length) :=
        hat.next jl fun r a b => (x.spec ok gk jl a b h1).pass
      rw [rdAO]
      refine isSome_orElse (isSome_orElse (isSome_orElse' ?_))
      rw [List.findSome?_isSome_iff]
      refine ⟨(x.den j).length, List.mem_range.mpr (by rw [List.length_append]; omega), ?_⟩
      rw [List.take_left, List.drop_left,
        hr x k L j gk jl hat ha.1 hx_mem h1 (by omega), Option.bind_some]
      exact rdAO_complete ok hr y p f false d k L (j + (x.den j).length) _ gk jl hat2 ha.2 hy_mem hdep h2
        (by omega) (by omega) (by simpa [startsA] using hcont)
  | .cap s a, .c :: p, f + 1, o, d, k, L, j, c, cont, gk, jl, hat, ha, hmem, hdep, hinc, hl, hK, hcont => by
      rw [Wd.dep] at hdep
      obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp hdep
      rw [Wd.inc] at hinc
      obtain ⟨k', hk', hinc⟩ := Option.bind_eq_some_iff.mp hinc
      obtain ⟨c1, h1, hinc⟩ := Option.bind_eq_some_iff.mp hinc
      split at hinc
      · cases hinc
      next ne =>
      rw [Wd.At] at ha
      obtain ⟨g', jl'⟩ := s.jumps hk'
      obtain ⟨y, hy, ky⟩ := a.occ g' h1 ne
      obtain ⟨x, hx, _, kx, _⟩ := hmem y hy k' ky
      have ha_mem : a.In cs := fun s' hs' => hmem s' hs'
      have ed : (Wd.cap s a).den j = a.den j ++ [nodeRow j (j + (a.den j).length)] := by
        rw [Wd.den, capStep]
      rw [ed] at hl hK ⊢
      rw [List.length_append, List.length_singleton] at hl hK
      rw [rdAO]
      refine isSome_orElse (isSome_orElse (isSome_orElse ?_))
      rw [List.dropLast_concat, if_pos rfl, List.findSome?_isSome_iff]
      refine ⟨x, hx, ?_⟩
      rw [kx]
      refine rdAO_complete ok hr a p f true d' k' s.step j _ g' jl' hat ha.2 ha_mem hd' h1
        (by omega) (by omega) ?_
      rw [if_neg ne, hinc, Option.bind_some]
      simpa [startsA] using hcont
  | .one _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .put _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .sm _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .inn _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .ptr _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .ovr _ _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .nst _ _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .hi _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .mk _ _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .cat _ _, .c :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .cat _ _, .s :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .cap _ _, [], _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .cap _ _, .l :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .cap _ _, .r :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep
  | .cap _ _, .s :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, hdep, _, _, _, _ => by simp [Wd.dep] at hdep

theorem rdTO_complete {β : Type} {n K : ℕ} {D : Desc} {cs : List SCand}
    {rec : SKey → ℕ → Pat → Option Cnf}
    (ok : D.Ok)
    (hr : ∀ (e : Wd) (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf},
      KGoodS k → Jumps L (fnS k) → AtT D.rank j → e.At n → e.In cs → e.inc D k = some c →
      (e.den j).length ≤ K → rec k j (e.den j) = some c) :
    ∀ (e : Wd) (p : List Dir) (f : ℕ) (mn : ℕ × ℕ) (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf}
      (cont : List ℕ → ℕ × ℕ → Cnf → Option β),
      KGoodS k → Jumps L (fnS k) → AtT D.rank j → e.At n → e.In cs → e.dS p = some mn →
      e.inc D k = some c → (e.den j).length < f → (e.den j).length ≤ K →
      (cont (opensR e p j) mn c).isSome = true →
      (rdTO rec cs D f k j (e.den j) cont).isSome = true
  | _, _, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, _, _ => by omega
  | .cat x y, .l :: p, f + 1, mn, k, L, j, c, cont, gk, jl, hat, ha, hmem, hd, hinc, hl, hK, hcont => by
      rw [Wd.dS] at hd
      rw [Wd.inc] at hinc
      obtain ⟨c1, h1, hinc⟩ := Option.bind_eq_some_iff.mp hinc
      obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.mp hinc
      rw [Wd.At] at ha
      have px := x.pos j; have py := y.pos (j + (x.den j).length)
      have ed : (Wd.cat x y).den j = x.den j ++ y.den (j + (x.den j).length) := by rw [Wd.den, two]
      rw [ed] at hl hK ⊢
      rw [List.length_append] at hl hK
      have hx_mem : x.In cs := fun s hs => hmem s (List.mem_append_left _ hs)
      have hy_mem : y.In cs := fun s hs => hmem s (List.mem_append_right _ hs)
      have hat2 : AtT D.rank (j + (x.den j).length) :=
        hat.next jl fun r a b => (x.spec ok gk jl a b h1).pass
      rw [rdTO]
      refine isSome_orElse' ?_
      rw [List.findSome?_isSome_iff]
      refine ⟨(x.den j).length, List.mem_range.mpr (by rw [List.length_append]; omega), ?_⟩
      rw [List.take_left, List.drop_left,
        hr y k L (j + (x.den j).length) gk jl hat2 ha.2 hy_mem h2 (by omega), Option.bind_some]
      exact rdTO_complete ok hr x p f mn k L j _ gk jl hat ha.1 hx_mem hd h1 (by omega) (by omega)
        (by simpa [opensR, opensS] using hcont)
  | .cap s a, .c :: p, f + 1, mn, k, L, j, c, cont, gk, jl, hat, ha, hmem, hd, hinc, hl, hK, hcont => by
      rw [Wd.inc] at hinc
      obtain ⟨k', hk', hinc⟩ := Option.bind_eq_some_iff.mp hinc
      obtain ⟨c1, h1, hinc⟩ := Option.bind_eq_some_iff.mp hinc
      split at hinc
      · cases hinc
      next ne =>
      rw [Wd.At] at ha
      obtain ⟨g', jl'⟩ := s.jumps hk'
      obtain ⟨y, hy, ky⟩ := a.occ g' h1 ne
      obtain ⟨x, hx, _, kx, _⟩ := hmem y hy k' ky
      have ha_mem : a.In cs := fun s' hs' => hmem s' hs'
      have ed : (Wd.cap s a).den j = a.den j ++ [nodeRow j (j + (a.den j).length)] := by
        rw [Wd.den, capStep]
      rw [ed] at hl hK ⊢
      rw [List.length_append, List.length_singleton] at hl hK
      rw [rdTO]
      refine isSome_orElse (isSome_orElse' ?_)
      rw [List.dropLast_concat, if_pos rfl, List.findSome?_isSome_iff]
      refine ⟨x, hx, ?_⟩
      rw [kx]
      rw [Wd.dS] at hd
      cases hdep : a.dep p true with
      | some d =>
          rw [hdep] at hd
          obtain rfl := Option.some.inj hd
          refine isSome_orElse' ?_
          refine rdAO_complete ok hr a p f true d k' s.step j _ g' jl' hat ha.2 ha_mem hdep h1
            (by omega) (by omega) ?_
          rw [if_neg ne, hinc, Option.bind_some]
          simpa [opensR, opensS, hdep] using hcont
      | none =>
          rw [hdep] at hd
          refine isSome_orElse ?_
          refine rdTO_complete ok hr a p f mn k' s.step j _ g' jl' hat ha.2 ha_mem hd h1
            (by omega) (by omega) ?_
          rw [if_neg ne, hinc, Option.bind_some]
          simpa [opensR, opensS, hdep] using hcont
  | .mk s w p v, [.s], f + 1, mn, k, L, j, c, cont, gk, jl, hat, ha, hmem, hd, hinc, hl, hK, hcont => by
      rw [Wd.inc] at hinc
      obtain ⟨m', hm', hinc⟩ := Option.bind_eq_some_iff.mp hinc
      obtain ⟨k', hk', hinc⟩ := Option.bind_eq_some_iff.mp hinc
      obtain ⟨c1, h1, hinc⟩ := Option.bind_eq_some_iff.mp hinc
      split at hinc
      · cases hinc
      next ne =>
      rw [Wd.dS, hm'] at hd
      obtain rfl := Option.some.inj hd
      rw [Wd.At] at ha
      obtain ⟨g', jl'⟩ := s.jumps hk'
      obtain ⟨y, hy, ky⟩ := w.occ g' h1 ne
      obtain ⟨x, hx, _, kx, _⟩ := hmem y hy k' ky
      have hw_mem : w.In cs := fun s' hs' => hmem s' hs'
      have ed : (Wd.mk s w p v).den j = w.den j ++ rowsTo (w.mkpos p j) (j + (w.den j).length) (v + 1) :=
        Wd.mk_den hm' j
      have hrl : (rowsTo (w.mkpos p j) (j + (w.den j).length) (v + 1)).length = v + 1 :=
        rowsTo_len' _ _ _
      rw [ed] at hl hK ⊢
      rw [List.length_append, hrl] at hl hK
      rw [rdTO]
      refine isSome_orElse (isSome_orElse ?_)
      rw [List.findSome?_isSome_iff]
      refine ⟨(w.den j).length, List.mem_range.mpr (by rw [List.length_append, hrl]; omega), ?_⟩
      dsimp only
      rw [List.take_left, List.length_append, hrl,
        show (w.den j).length + (v + 1) - (w.den j).length - 1 = v by omega]
      rw [List.findSome?_isSome_iff]
      refine ⟨x, hx, ?_⟩
      rw [kx]
      refine rdTO_complete ok hr w p f m' k' s.step j _ g' jl' hat ha.2 hw_mem hm' h1
        (by omega) (by omega) ?_
      have hhead : (opensR w p j).getD 0 0 = w.mkpos p j := by
        obtain ⟨L', _, _, _, pe, oe, _, _, _, _⟩ := markS_opens w p hm' h1
        rw [opensR, ← oe j, pe j, opens]; rfl
      rw [if_pos ⟨by rw [hhead], ne⟩, hinc, Option.bind_some]
      simpa [opensR, opensS] using hcont
  | .one _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .put _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .sm _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .inn _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .ptr _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .ovr _ _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .nst _ _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .hi _ _ _, _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .cat _ _, [], _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .cat _ _, .r :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .cat _ _, .c :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .cat _ _, .s :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .cap _ _, [], _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .cap _ _, .l :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .cap _ _, .r :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .cap _ _, .s :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, [], _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .l :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .r :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .c :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd
  | .mk _ _ _ _, .s :: _ :: _, _ + 1, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _ => by simp [Wd.dS] at hd

/-- Raw-tape reader for `RoadCrossRootSameRank.rows_rank` tapes at leaf budget `n`. -/
def readRows (n : ℕ) (U : Pat) : Option Desc :=
  (List.range U.length).findSome? fun mB =>
    let B_rows := U.take mB
    let rest := U.drop mB
    (treeD n B_rows).bind fun D =>
      let j := slot B_rows
      (List.range rest.length).findSome? fun mW =>
        let W := rest.take mW
        let R := rest.drop mW
        let cs : List SCand := none :: (cands (treeD n) j W).map some
        let rdW := wordT n (treeD n) cs D (W.length + 1) false none
        cs.findSome? fun x =>
          rdTO rdW cs D (W.length + 1) x.key j W fun os mn c =>
            (parseTargets os (j + W.length) R).bind fun ts =>
              match ts with
              | 0 :: r => finS .opn x.key D (cnfMulPow c (rowOrd mn.1 mn.2 r))
              | _ => none

/-- Exact semantic predicate for a raw tape of `RoadCrossRootSameRank.rows_rank` at leaf budget `n`. -/
def RowsAt (n : ℕ) (U : Pat) (E : Desc) : Prop :=
  ∃ (B : Tr) (s : Sp) (w : Wd) (p : List Dir) (D : Desc) (k : SKey) (c : Cnf) (m : ℕ × ℕ) (r : List ℕ),
    B.At n ∧ w.At n ∧ B.desc = some D ∧ s.key = some k ∧ w.dS p = some m ∧ w.inc D k = some c ∧
    (∀ t ∈ r, t ≤ m.1 + 1) ∧
    finS .opn k D (cnfMulPow c (rowOrd m.1 m.2 r)) = some E ∧
    U = B.rows ++ (w.den (slot B.rows) ++
      poR (opensR w p (slot B.rows)) ((0 :: r).map .inl) (slot B.rows + (w.den (slot B.rows)).length))

theorem treeD_treesT (n : ℕ) : TreesT n (treeD n) :=
  fun _ _ h => (treeD_iff n _ _).mp h

theorem treeD_fullT (n K : ℕ) : FullT n K (treeD n) :=
  fun s D ha hd _ => (treeD_iff n s.rows D).mpr ⟨s, ha, rfl, hd⟩

theorem readRows_sound {n : ℕ} {U : Pat} {E : Desc} (h : readRows n U = some E) : RowsAt n U E := by
  unfold readRows at h
  obtain ⟨mB, hmB, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B, aB, eB, dB⟩ := (treeD_iff n _ _).mp hD
  obtain ⟨mW, hmW, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
  have tr := treeD_treesT n
  have hcs := steps_ok tr (j := slot (U.take mB)) (S := (U.drop mB).take mW)
  obtain ⟨s, _, _, ks, _⟩ := hcs x hx
  obtain ⟨w, p, mn, c, aw, dw, iw, pw, h⟩ := rdTO_tree hcs
    (fun k j S c hw => by
      obtain ⟨e, ae, de, ie, _, _⟩ := wordT_tree tr hcs _ _ _ _ _ _ hw
      exact ⟨e, ae, de, ie⟩) _ _ _ _ _ h
  obtain ⟨ts, hts, hfin⟩ := Option.bind_eq_some_iff.mp h
  rcases ts with _ | ⟨t0, r⟩
  · cases hfin
  cases t0 with
  | succ _ => cases hfin
  | zero =>
      obtain ⟨hlts, hpo⟩ := parseTargets_sound hts
      have holen : (opensR w p (slot (U.take mB))).length = mn.1 + 2 := by
        rw [opensR, List.length_reverse, opensS_len w p (slot (U.take mB)) pw]
      refine ⟨B, s, w, p, D, x.key, c, mn, r, aB, aw, dB, ks, pw, iw, ?_, hfin, ?_⟩
      · intro t ht
        have := hlts t (List.mem_cons_of_mem _ ht)
        omega
      · rw [eB, dw, hpo, List.take_append_drop, List.take_append_drop]

theorem readRows_reads {n : ℕ} {U : Pat} {E : Desc} (h : readRows n U = some E) : Reads U E := by
  obtain ⟨B, s, w, p, D, k, c, m, r, _, _, dB, ks, pw, iw, hr, hfin, rfl⟩ := readRows_sound h
  exact rows_reads dB ks pw iw r hr hfin

/-- **Exact at each leaf budget `n`**: `readRows n U = some E` if and only if `U` is a
`RoadCrossRootSameRank.rows_rank` tape at leaf budget `n` with description `E`. -/
theorem readRows_iff (n : ℕ) (U : Pat) (E : Desc) : readRows n U = some E ↔ RowsAt n U E := by
  constructor
  · exact readRows_sound
  · rintro ⟨B, s, w, p, D, k, c, m, r, aB, aw, dB, ks, pw, iw, hr, hfin, rfl⟩
    have ne : c.isEmpty ≠ true := by
      intro hc'
      unfold finS at hfin
      rw [if_pos (by rw [cnfMulPow_isEmpty, hc'])] at hfin
      cases hfin
    have R := Tr.reads B dB
    obtain ⟨gk, jl⟩ := s.jumps ks
    have tr := treeD_treesT n
    have fu := treeD_fullT n (w.den (slot B.rows)).length
    have hcs := steps_ok tr (j := slot B.rows) (S := w.den (slot B.rows))
    have all := w.in_cands (j := slot B.rows) fu le_rfl aw
    obtain ⟨y, hy, ky⟩ := w.occ gk iw ne
    obtain ⟨x, hx, _, kx, _⟩ := all y hy k ky
    have pW := w.pos (slot B.rows)
    have hpo_len : (poR (opensR w p (slot B.rows)) ((0 :: r).map .inl)
        (slot B.rows + (w.den (slot B.rows)).length)).length = (0 :: r).length :=
      poR_inl_len _ _ _
    have hex : (readRows n (B.rows ++ (w.den (slot B.rows) ++
        poR (opensR w p (slot B.rows)) ((0 :: r).map .inl)
          (slot B.rows + (w.den (slot B.rows)).length)))).isSome = true := by
      unfold readRows
      rw [List.findSome?_isSome_iff]
      refine ⟨B.rows.length, List.mem_range.mpr (by rw [List.length_append, List.length_append, hpo_len]; simp), ?_⟩
      dsimp only
      rw [List.take_left, List.drop_left, (treeD_iff n B.rows D).mpr ⟨B, aB, rfl, dB⟩, Option.bind_some]
      rw [List.findSome?_isSome_iff]
      refine ⟨(w.den (slot B.rows)).length, List.mem_range.mpr (by rw [List.length_append, hpo_len]; simp), ?_⟩
      rw [List.take_left, List.drop_left, List.findSome?_isSome_iff]
      refine ⟨x, hx, ?_⟩
      rw [kx]
      have hat : AtT D.rank (slot B.rows) :=
        ⟨B.rows, D.rank, R.block, R.len, slot_gt R.len, le_rfl, D.rank_eps, le_rfl⟩
      refine rdTO_complete R.ok
        (fun e' k' L' j' c' gk' jl' hat' ae' mem' he' lK' =>
          wordT_complete tr fu hcs R.ok e' _ false none k' L' j' gk' jl' hat' ae' mem'
            (fun q => by cases q) rfl he' (by omega) lK')
        w p ((w.den (slot B.rows)).length + 1) m k s.step (slot B.rows) _ gk jl hat aw all pw iw
        (Nat.lt_succ_self _) le_rfl ?_
      have hnd : (opensR w p (slot B.rows)).Nodup := opensS_rev_nodup pw
      have hnz : ∀ q ∈ opensR w p (slot B.rows), q ≠ 0 :=
        opensR_ne_zero (by have := slot_gt R.len; omega) pw
      have holen : (opensR w p (slot B.rows)).length = m.1 + 2 := by
        rw [opensR, List.length_reverse, opensS_len w p (slot B.rows) pw]
      have hts : ∀ t ∈ (0 :: r), t < (opensR w p (slot B.rows)).length := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · omega
        · have := hr t ht; omega
      rw [parseTargets_complete hnd hnz hts, Option.bind_some]
      change (finS .opn k D (cnfMulPow c (rowOrd m.1 m.2 r))).isSome = true
      rw [hfin]
      rfl
    obtain ⟨E', hE'⟩ := Option.isSome_iff_exists.mp hex
    have r1 := readRows_reads hE'
    have r2 := rows_reads dB ks pw iw r hr hfin
    rw [hE', r1.unique r2]

/-! ## 5. Gap-free walk-name compiler (`rowsC`), joint translator (`nameZR`), and concrete depth-2 witness -/

/-- Fuel-monotone raw-tape reader across leaf budgets `0 .. fuel`. -/
def readRowsG (fuel : ℕ) (U : Pat) : Option Desc :=
  (List.range (fuel + 1)).findSome? fun n => readRows n U

theorem readRowsG_reads {fuel : ℕ} {U : Pat} {E : Desc} (h : readRowsG fuel U = some E) :
    Reads U E := by
  unfold readRowsG at h
  obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
  exact readRows_reads hn

/-- A suffix `U` belongs to the `rows_rank` class if it is read at some leaf budget `n`. -/
def RowsBase (U : Pat) : Prop := ∃ n E, RowsAt n U E

theorem RowsBase.found {U : Pat} (h : RowsBase U) :
    ∃ E, Reads U E ∧ ∃ N, ∀ fuel, N ≤ fuel → readRowsG fuel U = some E := by
  obtain ⟨n, E, hAt⟩ := h
  have hread : readRows n U = some E := (readRows_iff n U E).mpr hAt
  have rE : Reads U E := readRows_reads hread
  refine ⟨E, rE, n, fun fuel hf => ?_⟩
  have hex : (readRowsG fuel U).isSome = true := by
    unfold readRowsG
    rw [List.findSome?_isSome_iff]
    exact ⟨n, List.mem_range.mpr (by omega), by rw [hread]; rfl⟩
  obtain ⟨E', hE'⟩ := Option.isSome_iff_exists.mp hex
  rw [hE', (readRowsG_reads hE').unique rE]

/-- Full tape (`stem ++ U`) in the `rows_rank` class. -/
def RowsIn (P : Pat) : Prop := ∃ U, P = stem ++ U ∧ RowsBase U

/-- Computable walk-name compiler for raw `rows_rank` tapes. -/
def rowsC (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then (readRowsG fuel (P.drop 3)).bind (nameC fuel) else none

theorem rowsC_sound {fuel : ℕ} {P : Pat} {a : CutAddr} (h : rowsC fuel P = some a) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep a x := by
  unfold rowsC at h
  split at h
  next c =>
    obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.mp h
    have r := readRowsG_reads hE
    refine ⟨E.rank, ?_, nameC_sound r.ok h⟩
    rw [c]
    exact r.block.rank
  next => cases h

theorem rowsC_settles {P : Pat} (h : RowsIn P) :
    LogicUnity.CrossRepo.RoadCrossRoot.Compose.Some' fun fuel => rowsC fuel P := by
  obtain ⟨U, rfl, hB⟩ := h
  obtain ⟨E, r, N, f⟩ := hB.found
  obtain ⟨M, b⟩ := nameC_total r.ok
  refine ⟨max N M, fun fuel hf => ?_⟩
  have d : (stem ++ U).drop 3 = U := rfl
  dsimp only
  rw [rowsC, d, if_pos rfl, f fuel (by omega)]
  exact b fuel (by omega)

/-- Joint clause extending `RoadCrossRoot.Joint.allZ` with `rowsC`. -/
def allZR : LogicUnity.CrossRepo.RoadCrossRoot.Joint.Clause :=
  fun n P => (LogicUnity.CrossRepo.RoadCrossRoot.Joint.allZ n P).orElse fun _ => rowsC n P

theorem allZR_sound :
    LogicUnity.CrossRepo.RoadCrossRoot.Joint.SoundOn LogicUnity.CrossRepo.RoadCrossRoot.Joint.Low allZR := by
  intro P n i l h
  rcases orElse_split h with h | h
  · exact LogicUnity.CrossRepo.RoadCrossRoot.Joint.allZ_sound l h
  · exact rowsC_sound h

/-- Extended prime-tape class `WideZ ∨ RowsIn`. -/
def WideZR (P : Pat) : Prop := LogicUnity.CrossRepo.RoadCrossRoot.Joint.WideZ P ∨ RowsIn P

theorem allZR_settles :
    LogicUnity.CrossRepo.RoadCrossRoot.Joint.SettlesOn
      (fun P => Valid P ∧ LogicUnity.CrossRepo.RoadCrossRoot.Joint.Low P ∧ WideZR P) allZR := by
  rintro P ⟨v, l, h | h⟩
  · obtain ⟨N, a⟩ := LogicUnity.CrossRepo.RoadCrossRoot.Joint.allZ_settles ⟨v, l, h⟩
    exact ⟨N, fun n hn => orElse_some' (a n hn)⟩
  · obtain ⟨N, a⟩ := rowsC_settles h
    exact ⟨N, fun n hn => orElse_some (a n hn)⟩

/-- Extended joint translator naming `JointInput WideZR`. -/
def nameZR : ℕ → Pat → Option CutAddr :=
  LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameJ allZR

theorem nameZR_sound {f : ℕ} {P : Pat} {i : CutAddr}
    (l : LogicUnity.CrossRepo.RoadCrossRoot.Joint.Low P) (h : nameZR f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameJ_sound
    LogicUnity.CrossRepo.RoadCrossRoot.Joint.low_closed allZR_sound l h

/-- **Completeness on the closure**: every target in `JointInput WideZR` receives a gap-free walk name. -/
theorem nameZR_total {P : Pat} {x : O}
    (h : LogicUnity.CrossRepo.RoadCrossRoot.Joint.JointInput WideZR P) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameZR fuel P = some i ∧ denotesE epsStep i x := by
  have low : LogicUnity.CrossRepo.RoadCrossRoot.Joint.Low P := ⟨x, t.2⟩
  obtain ⟨N, a⟩ := LogicUnity.CrossRepo.RoadCrossRoot.Joint.nameJ_halts
    LogicUnity.CrossRepo.RoadCrossRoot.Joint.low_closed allZR_sound allZR_settles
    (LogicUnity.CrossRepo.RoadCrossRoot.Joint.low_leaves h low) low
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨i, e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_, y, r, d⟩ := nameZR_sound low e
  exact ⟨i, e, hasRankRaw_unique t.2.1 r ▸ d⟩

/-- **Exact residual**: any valid ranked tape outside `JointInput WideZR` has a prime part outside
`WideZR` that reaches a transient call. -/
theorem translator_restZR {P : Pat} (v : Valid P) (r : Ranked P)
    (h : ¬ LogicUnity.CrossRepo.RoadCrossRoot.Joint.JointInput WideZR P) :
    ∃ Q, LogicUnity.CrossRepo.RoadCrossRoot.Joint.Part P Q ∧
      LogicUnity.CrossRepo.RoadCrossRoot.Joint.Prime Q ∧ ¬ WideZR Q ∧
      ∃ R, Reaches Q R ∧ Raw.case R = .M := by
  by_contra c
  refine h (LogicUnity.CrossRepo.RoadCrossRoot.Joint.joint_of_primes v r fun Q p q => ?_)
  by_contra k
  refine c ⟨Q, p, q, k, ?_⟩
  by_contra m
  exact k (.inl (.inl (.inl (.inl (.inr (.inl fun R hR e => m ⟨R, hR, e⟩))))))

/-! ### Concrete depth-2 intermediate-start witness verified in the kernel -/

/-- A concrete depth-2 marked word (`d = 1`, `z = 0`, 2 enclosing starts + 1 cut). -/
def exWord : Wd :=
  .cap .eps (.cat (.one .eps) (.cap .eps (.cat (.one .eps) (.one .eps))))

def exPath : List Dir := [.c, .r, .c]

/-- Row list ending at the intermediate start `1` (neither the cut `0` nor outermost start `2`). -/
def exTargets : List ℕ := [1, 2, 1]

def exBase : Tr := .leaf (mRows epsStep) 0

def exTape : Pat :=
  exBase.rows ++ (exWord.den (slot exBase.rows) ++
    poR (opensR exWord exPath (slot exBase.rows)) ((0 :: exTargets).map .inl)
      (slot exBase.rows + (exWord.den (slot exBase.rows)).length))

theorem exWord_dS : exWord.dS exPath = some (1, 0) := rfl

theorem exOpens_len : (opensR exWord exPath (slot exBase.rows)).length = 3 := by
  rw [opensR, List.length_reverse, opensS_len exWord exPath (slot exBase.rows) exWord_dS]

theorem exBase_desc_isSome : exBase.desc.isSome = true := by
  decide +kernel

theorem exTape_rowsAt_zero : ∃ E, RowsAt 0 exTape E := by
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp exBase_desc_isSome
  have hne1 : (cnfAdd [(none, 0)] [(none, 0)]).isEmpty ≠ true := by decide +kernel
  have hne2 : (cnfAdd [(none, 0)] (cnfMulPow (cnfAdd [(none, 0)] [(none, 0)]) nOne)).isEmpty ≠ true := by
    decide +kernel
  have hinc : ∃ c, exWord.inc D none = some c ∧ c.isEmpty ≠ true := by
    refine ⟨cnfMulPow (cnfAdd [(none, 0)] (cnfMulPow (cnfAdd [(none, 0)] [(none, 0)]) nOne)) nOne, ?_, ?_⟩
    · simp only [exWord, Wd.inc, Sp.key, Option.bind_some, Option.map_some, absorbS]
      rw [if_neg hne1, Option.map_some, Option.bind_some, if_neg hne2]
    · decide +kernel
  obtain ⟨c, hc, hne⟩ := hinc
  refine ⟨D.add (cnfMulPow c (rowOrd 1 0 exTargets)),
    exBase, .eps, exWord, exPath, D, none, c, (1, 0), exTargets,
    by rw [exBase, Tr.At], by simp [exWord, Wd.At, Sp.At], hD, rfl, exWord_dS, hc,
    by decide +kernel, ?_, rfl⟩
  unfold finS
  rw [if_neg (by rwa [cnfMulPow_isEmpty]), opAmt_opn_mul (rowE_pos 1 0 exTargets)]
  rfl

theorem exTape_in_rowsBase : RowsBase exTape :=
  let ⟨E, h⟩ := exTape_rowsAt_zero; ⟨0, E, h⟩

theorem exTape_readRows_isSome : (readRows 0 exTape).isSome = true := by
  obtain ⟨E, h⟩ := exTape_rowsAt_zero
  rw [(readRows_iff 0 exTape E).mpr h]
  rfl

end LogicUnity.CrossRepo.GeminiCrossRootRowsReader

#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.markS_opens
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.rows_reads
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.words_rows_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.words_rows_reads
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.readRows_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.rowsC_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.rowsC_settles
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.nameZR_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.nameZR_total
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.translator_restZR
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.exTape_in_rowsBase
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowsReader.exTape_readRows_isSome
