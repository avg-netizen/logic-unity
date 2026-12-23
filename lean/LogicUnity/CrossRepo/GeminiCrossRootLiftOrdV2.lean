import LogicUnity.CrossRepo.RoadCrossRootOpsHighOrd

/-!
# CROSS-ROOT (Item #19, Round 2): Unconditional `NoVInit`, `WUMap`, and `red5` Reduction for `LiftOrd`

This module advances `LiftOrd` (`LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.LiftOrd`):
`∀ P Q : Pat, InCh P → InCh Q → LiftEmb P Q → Dl Q P → Shape.VStep P Q`.

Main Lean-checked results (all proved without `sorry` or `native_decide`):
1. `inCh_noVInit` and `liftOrd_of_prefix`: Every tape in `InCh` has no interior `V` rows
   (`NoVInit`), removing the `NoVInit` hypothesis from Round 1's `P = X a` prefix reduction.
2. `noDropChild_of_lw`: Under `Shape.Lw g n` alone, no row dropped by `isDrop5` has any child.
3. `WUMap.not_lx`: A weakly-increasing row map satisfying the leaf-collision law `col`
   cannot map into a lexicographically smaller sequence (`¬ Lx`), completely bypassing the
   Round 1 `ZFAIL` obstruction (where raw `UpMap` fails to induce a strictly-increasing `UMap`
   on `red5`).
4. `rt_red5_of_good`, `upMap_to_wumap`, and `liftOrd_of_red5_laws`: Under `Shape.Lw` and
   `Dp5`, `Rt` holds on `red5`, every raw `UpMap` induces a `WUMap` on `red5`, and full
   `LiftOrd` reduces cleanly to the four remaining `red5` invariants (`Red5Laws`: `Dp5`, `SL`,
   `SU`, and `dl_lx`).
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2

open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest
open Kd

/-! ## 1. Unconditional `NoVInit` on `InCh` and the `P = X a` prefix reduction -/

/-- No interior `V` rows on a raw `Kd` sequence of length `n`. -/
def NoVInitKd (g : ℕ → Kd) (n : ℕ) : Prop := ∀ i, 3 ≤ i → i < n → g i ≠ .V

/-- No interior `V` rows on a tape `P`. -/
def NoVInit (P : Pat) : Prop := ∀ k < P.length, 3 ≤ k → kdAt P k ≠ .V

theorem rootKd_noVInit (n : ℕ) : NoVInitKd Shape.rootKd n := by
  intro i hi3 hin hV
  rcases Nat.lt_or_ge i 10 with hlt | hge
  · have hcases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Shape.rootKd] at hV
  · by_cases hev : i % 2 = 0
    · rw [Shape.rk_even hge hev] at hV; cases hV
    · by_cases h6 : i % 6 = 5
      · rw [Shape.rk_F hge h6] at hV; cases hV
      · rw [Shape.rk_S hge (by omega) h6] at hV; cases hV

private theorem up_ne_V {k : Kd} {a d : ℕ} (hk : k ≠ .V) : k.up a d ≠ .V := by
  cases k <;> simp [Kd.up] at hk ⊢

private theorem glue_noVInit {g : ℕ → Kd} {st d n en : ℕ} {k' : Kd}
    (hG : ∀ i, 3 ≤ i → i ≤ n → g i ≠ .V) (hk' : k' ≠ .V) (hst : 3 ≤ st)
    (hd : d = n + 1 - st) (hen : en ≤ n + 1) :
    NoVInitKd (Shape.glue g st d (n + 1) k') (n + (en - st)) := by
  intro i hi3 him
  rcases Nat.lt_trichotomy i (n + 1) with hlt | rfl | hgt
  · rw [Shape.glue_old hlt]; exact hG i hi3 (by omega)
  · rw [Shape.glue_at]; exact hk'
  · have hsub : i = (i - d) + d := by omega
    rw [hsub, Shape.glue_new (by omega) (by omega)]
    exact up_ne_V (hG (i - d) (by omega) (by omega))

private theorem rounds_noVInit : ∀ (k : ℕ) {g : ℕ → Kd} {n a : ℕ},
    Lw g n → Wide g a (n + 1) → JW g a n → 3 ≤ a → a < n + 1 →
    (∀ i, 3 ≤ i → i ≤ n → g i ≠ .V) →
    ∀ {Q}, Eiter a k (tape g n) = some Q →
      ∃ h m, Q = tape h m ∧ Lw h m ∧ (∀ i, 3 ≤ i → i ≤ m → h i ≠ .V)
  | 0, g, n, _, T, _, _, _, _, hnoV, _, e => by
    obtain rfl := Option.some.inj e
    exact ⟨g, n, rfl, T, hnoV⟩
  | k + 1, g, n, a, T, W, Wj, ha3, han, hnoV, Q, e => by
    have G := T.good
    let h : ℕ → Kd := fun i => if i < n + 1 then g i else (g (i - (n + 1 - a))).up a (n + 1 - a)
    obtain ⟨h1, m1, e1, T1, W1, Wj1, l1, o1, nm1, _⟩ := Shape.round_lw T W Wj ha3 han
    have hnoV1 : ∀ i, 3 ≤ i → i ≤ m1 → h1 i ≠ .V := by
      -- Compare `tape h1 m1` with the explicit `round_lw` construction via `Estep`
      have hRound : ∃ h' m', Estep a (tape g n) = some (tape h' m') ∧
          Good h' (m' + 1) ∧ (∀ i, 3 ≤ i → i ≤ m' → h' i ≠ .V) := by
        refine ⟨h, n + (n + 1 - a), ?_, ?_, ?_⟩
        · have C : Shape.Round g h a (n + 1) (n + 1 - a) :=
            ⟨ha3, han, by omega, fun i c => if_pos c, fun i u v => by
              show (if _ then _ else _) = _; rw [if_neg (by omega), Nat.add_sub_cancel], W⟩
          have split : tape g n = tape g (a - 1) ++ (List.range (n + 1 - a)).map fun i => row g (a + i) := by
            conv_lhs => rw [show n = (a - 1) + (n + 1 - a) by omega]
            unfold tape; rw [List.range_add, List.map_append, List.map_map]; congr 1
            refine List.map_congr_left fun i _ => ?_
            simp only [Function.comp]; rw [show a - 1 + i + 1 = a + i by omega]
          unfold Estep; rw [tape_length]
          conv_lhs => rw [split]
          rw [copied_snoc (blk' := (List.range (n + 1 - a)).map fun i => row h (a + i + (n + 1 - a)))
            (by rw [tape_length]; omega) (by simp; omega) (by omega), ← split]
          · congr 1
            rw [← tape_old G (fun i l => C.old i (by omega))]
            unfold tape; rw [List.range_add, List.map_append, List.map_map]; congr 1
            refine List.map_congr_left fun i _ => ?_
            simp only [Function.comp]; rw [show a + i + (n + 1 - a) = n + i + 1 by omega]
          · refine optMap_map _ _ _ _ fun i m => ?_
            have := List.mem_range.mp m
            show Option.map _ _ = _
            have e' : n + 1 = a + (n + 1 - a) := by omega
            have := ap_shift (a := a) (d := n + 1 - a) (by omega) (s := (row g (a + i)).1) fun x m => by
              have := row_le G (by omega) (by omega) x m; omega
            rw [← e'] at this
            rw [this, Option.map_some, ← open_row G C (by omega) (by omega)]; rfl
        · have C : Shape.Round g h a (n + 1) (n + 1 - a) :=
            ⟨ha3, han, by omega, fun i c => if_pos c, fun i u v => by
              show (if _ then _ else _) = _; rw [if_neg (by omega), Nat.add_sub_cancel], W⟩
          simpa [Nat.add_right_comm] using open_good G C
        · intro i hi3 him
          show (if i < n + 1 then g i else (g (i - (n + 1 - a))).up a (n + 1 - a)) ≠ .V
          split_ifs with hlt
          · exact hnoV i hi3 (by omega)
          · exact up_ne_V (hnoV (i - (n + 1 - a)) (by omega) (by omega))
      obtain ⟨h', m', e', G', hnoV'⟩ := hRound
      rw [e'] at e1
      have hTapeEq : tape h' m' = tape h1 m1 := Option.some.inj e1
      have hLenEq : m' = m1 := by
        have := congrArg List.length hTapeEq
        simpa [tape_length] using this
      subst hLenEq
      intro i hi3 him
      have hkd : h1 i = h' i := by
        rw [← kdAt_tape T1.good (by omega) him, ← hTapeEq, kdAt_tape G' (by omega) him]
      rw [hkd]; exact hnoV' i hi3 him
    rw [Eiter, e1, Option.bind_some] at e
    exact rounds_noVInit k T1 W1 Wj1 ha3 l1 hnoV1 e

/-- Every `rawStep` preserves `Lw` and `NoVInitKd`. -/
theorem Lw.step_noVInit {g : ℕ → Kd} {n j : ℕ} {Q : Pat} (T : Lw g n) (two' : 2 ≤ n) (hNoV : NoVInitKd g n)
    (e : rawStep (tape g n) j = some Q) :
    ∃ h m, Q = tape h m ∧ Lw h m ∧ NoVInitKd h m := by
  have G := T.good
  rcases Nat.lt_or_ge n 3 with small | big
  · obtain rfl : n = 2 := by omega
    unfold rawStep at e
    rw [show Raw.case (tape g 2) = .zero by unfold Raw.case; rw [if_pos (by simp)]] at e
    cases e
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have n2 : 2 ≤ n := by omega
  have L := G (n + 1) (by omega) (by omega)
  have hNoV' : ∀ i, 3 ≤ i → i ≤ n → g i ≠ .V := fun i hi3 hin => hNoV i hi3 (by omega)
  have dropped : ∀ {Q}, some (tape g (n + 1)).dropLast = some Q →
      ∃ h m, Q = tape h m ∧ Lw h m ∧ NoVInitKd h m := fun q => by
    obtain rfl := Option.some.inj q
    exact ⟨g, n, tape_dropLast, T.pre (by omega), fun i hi3 hin => hNoV i hi3 (by omega)⟩
  have ifz : ∀ {o : Option Pat} {Q}, (if j = 0 then o else none) = some Q → o = some Q := fun q => by
    split at q
    · exact q
    · cases q
  unfold rawStep at e
  by_cases cd : Raw.case (tape g (n + 1)) = .del
  · rw [cd] at e; exact dropped (ifz e)
  obtain ⟨ck, cn⟩ := case_last n2 cd
  have two : (tape g n).length ≠ 1 := by simp; omega
  have hd : (∀ a, g (n + 1) ≠ N a) → g (n + 1) ≠ R → Raw.case (tape g (n + 1)) = .M := fun hN hR => by
    have q := head_three' G n2 hN hR
    obtain ⟨s, l', re⟩ : ∃ s l, row g (n + 1) = (s, l) := ⟨_, _, rfl⟩
    rw [ck, tape_succ, re, kind_concat two]
    rw [re] at q
    have ne : s.take 3 ≠ [0, 1, 2] := fun e => by
      cases s with
      | nil => cases e
      | cons x xs =>
        rw [List.take_succ_cons] at e
        have := (List.cons.inj e).1
        simp at *; omega
    rw [if_neg (fun h => ne h.1), if_neg (fun h => ne h.1)]
  have fin : ∀ {h m}, Goes g n h m → Raw.case (tape g (n + 1)) = .M → Lw h m → NoVInitKd h m →
      ∃ h m, Q = tape h m ∧ Lw h m ∧ NoVInitKd h m := fun {h m} go c t nv => by
    rw [c] at e
    have := ifz e
    rw [go.2.1] at this
    exact ⟨h, m, (Option.some.inj this).symm, t, nv⟩
  have kn : ∀ {k' : Kd} (st z : ℕ), ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) →
      ∀ y, g st = K y → ∃ y, k' = K y := by
    intro k' st z hk y f
    rcases hk with ⟨a, q, _⟩ | ⟨s, a, q, _⟩ <;> (rw [q] at f; cases f)
  have hkNeV : ∀ {k' : Kd} {st z : ℕ},
      ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) → k' ≠ .V := by
    intro k' st z hk; rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
  cases f : g (n + 1) with
  | B => have := (law_B f).mp L; omega
  | R =>
    have : Raw.case (tape g (n + 1)) = .successor := by
      rw [ck, tape_succ, row_R f, kind_concat two, if_neg (by simp), if_pos (by simp)]
    rw [this] at e; exact dropped (ifz e)
  | N a =>
    obtain ⟨a3, an, fr⟩ := (law_N f).mp L
    have : Raw.case (tape g (n + 1)) = .limit := (case_of_N n2 f).resolve_right cd
    rw [this] at e; dsimp only at e
    rw [tape_succ, row_N f, E_concat] at e
    obtain ⟨h, m, e2, T', hnoV'⟩ := rounds_noVInit _ (T.pre (by omega)) fr.wide (fun r x y => by
      rcases T.jl (n + 1) a (by omega) le_rfl (by rw [f]; rfl) r x (by omega) with w | w
      · exact .inl w
      · exact .inr (.inl w)) a3 an hNoV' e
    exact ⟨h, m, e2, T', fun i hi3 him => hnoV' i hi3 (by omega)⟩
  | F z =>
    obtain ⟨z3, zn, ⟨st, e1, nf⟩, o⟩ := (law_F f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have G' : Good g (n + 1) := G.mono (by omega)
    have pt1 : pt g z = st := pt_K e1
    obtain ⟨s3, sz, sf, os, _⟩ := (law_K e1).mp (G z (by omega) (by omega))
    have key : ∀ k', ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) →
        ∃ h m, Q = tape h m ∧ Lw h m ∧ NoVInitKd h m := fun k' hk => by
      have go : Goes g n (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (z - st)) := by
        refine step_FS_at n2 G' e1 nf o zn z3 zn z3 ⟨by simp [e1], fun b f x => ?_, by simp [e1],
          fun i a b => .inl (o i a b)⟩ (fun u T => T) (row_F f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_
        · rw [e1] at f; cases f; exact nf x
        all_goals first | rfl | simp [pt1]
      refine fin go cM (T.glue s3 sz (by omega) os go.2.2 (fun a e => ?_) (kn st z hk))
        (glue_noVInit hNoV' (hkNeV hk) s3 rfl (by omega))
      obtain rfl : z = a := by rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact Option.some.inj e
      exact ⟨by omega, by omega, fun r x y => .inl (o r x (by omega))⟩
    rcases nfs_cases sf with ⟨a, q⟩ | ⟨a, q⟩ | ⟨s, a, q⟩
    · exact key _ (.inl ⟨a, q, rfl⟩)
    · exact absurd q (nf a)
    · exact key _ (.inr ⟨s, a, q, rfl⟩)
  | S t z =>
    obtain ⟨t3, tz, zn, ⟨st, e1, nf⟩, o, Tp, fr⟩ := (law_S f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have G' : Good g (n + 1) := G.mono (by omega)
    have pt1 : pt g t = st := pt_K e1
    obtain ⟨s3, sz, sf, os, _⟩ := (law_K e1).mp (G t (by omega) (by omega))
    have key : ∀ k', ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) →
        ∃ h m, Q = tape h m ∧ Lw h m ∧ NoVInitKd h m := fun k' hk => by
      have go : Goes g n (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (t - st)) := by
        refine step_FS_at n2 G' e1 nf o (by omega) t3 zn (by omega) fr (fun u U => Tp.trans U)
          (row_S f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_ <;> first | rfl | simp [pt1]
      refine fin go cM (T.glue s3 sz (by omega) os go.2.2 (fun a e => ?_) (kn st z hk))
        (glue_noVInit hNoV' (hkNeV hk) s3 rfl (by omega))
      obtain rfl : z = a := by rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact Option.some.inj e
      exact ⟨by omega, by omega, fun r x y => T.jl (n + 1) z (by omega) le_rfl (by rw [f]; rfl) r x (by omega)⟩
    rcases nfs_cases sf with ⟨a, q⟩ | ⟨a, q⟩ | ⟨s, a, q⟩
    · exact key _ (.inl ⟨a, q, rfl⟩)
    · exact absurd q (nf a)
    · exact key _ (.inr ⟨s, a, q, rfl⟩)
  | K b =>
    obtain ⟨b3, bn, nf, o, ad, _⟩ := (law_K f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have key : ∀ k', (∀ a, g b ≠ F a) →
        ((∃ a, g b = N a ∧ k' = N b) ∨ ∃ s a, g b = S s a ∧ k' = S s b) →
        ∃ h m, Q = tape h m ∧ Lw h m ∧ NoVInitKd h m := fun k' nF hk => by
      have go := step_K_at n2 G f nF hk
      refine fin go cM (T.glue b3 bn le_rfl o go.2.2 (fun a e => ?_) (kn b b hk))
        (glue_noVInit hNoV' (hkNeV hk) b3 rfl le_rfl)
      obtain rfl : b = a := by rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact Option.some.inj e
      exact ⟨by omega, by omega, fun r x y => .inl (o r x (by omega))⟩
    rcases nfs_cases nf with ⟨a, q⟩ | ⟨a, q⟩ | ⟨s, a, q⟩
    · exact key _ (by simp [q]) (.inl ⟨a, q, rfl⟩)
    · obtain rfl : b = n := by have := ad a q; omega
      have go := step_KF_at n2 G f q
      refine fin go cM ⟨go.2.2, fun i a' i1 il e r x y => ?_⟩ ?_
      · rcases Nat.lt_or_ge i (b + 1) with c | c
        · exact JL.congr (h := fun i => if i < b + 1 then g i else if i = b + 1 then S a b else V)
            (T.jl.pre (Nat.le_succ b)) (G.mono (by omega)) (fun i l => if_pos (by omega)) i a' i1 (by omega) e r x y
        · rcases c.eq_or_lt with rfl | c
          · simp [thru] at e; omega
          · obtain rfl : i = b + 2 := by omega
            have h1 : ¬(b + 2 < b + 1) := by omega
            simp [h1, thru] at e
      · intro i hi3 him
        show (if i < b + 1 then g i else if i = b + 1 then S a b else V) ≠ .V
        split_ifs with h1 h2
        · exact hNoV' i hi3 (by omega)
        · simp
        · omega
    · exact key _ (by simp [q]) (.inr ⟨s, a, q, rfl⟩)
  | V =>
    obtain ⟨n5, t, es, ef⟩ := (law_V f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have ef : g (n - 1) = F t := by rw [← ef]; congr 1
    have go := step_V_at n2 G f ef
    obtain ⟨t3, tn, _, o⟩ := (law_F ef).mp (G (n - 1) (by omega) (by omega))
    exact fin go cM (T.glue t3 tn (by omega) o go.2.2 (fun a e => by cases e) fun _ _ => ⟨_, rfl⟩)
      (glue_noVInit hNoV' (by simp) t3 rfl (by omega))

/-- Every tape in `InCh` is `tape g n` with `Lw g n` and `NoVInitKd g n`. -/
theorem cone_lw_noVInit {i : ℕ} {Q : Pat} (w : Reaches (family epsStep i) Q) :
    ∃ g n, Q = tape g n ∧ Lw g n ∧ NoVInitKd g n := by
  have hInit : ∃ g n, family epsStep i = tape g n ∧ Lw g n ∧ NoVInitKd g n := by
    rw [← famF_eq]; exact ⟨_, _, famF_tape i, root_lw _, rootKd_noVInit _⟩
  refine Relation.ReflTransGen.head_induction_on w hInit fun {a c} e u ih => ?_
  obtain ⟨j, e⟩ := e
  obtain ⟨g, n, rfl, T, hNoV⟩ := ih
  have hLen := ((rootAt epsilon_jump i).1.reached u).valid.base_len
  rw [tape_length] at hLen
  exact Lw.step_noVInit T hLen hNoV e

/-- **Unconditional `NoVInit` on `InCh`**: no tape in `InCh` has a `V` row before its final row. -/
theorem inCh_noVInit {P : Pat} (hP : InCh P) : NoVInit P := by
  obtain ⟨i, w⟩ := hP
  obtain ⟨g, n, rfl, T, hNoV⟩ := cone_lw_noVInit w
  intro k hk hk3
  rw [tape_length] at hk
  rw [kdAt_tape T.good (by omega) (by omega)]
  exact hNoV k hk3 hk

/-- `Dl` where the first difference is specifically at the final row `P.length` (`P = X a`). -/
def DlAtEnd (Q P : Pat) : Prop :=
  3 ≤ P.length ∧
  (∀ i < P.length, kdAt Q i = kdAt P i) ∧
  (Q.length < P.length ∨
    P.length ≤ Q.length ∧
      (dep (kdAt Q) P.length < dep (kdAt P) P.length ∨
        dep (kdAt Q) P.length = dep (kdAt P) P.length ∧
          ¬ kle (kno (kdAt P) P.length) (kno (kdAt Q) P.length)))

theorem inCh_take {P : Pat} {k : ℕ} (hP : InCh P) (k2 : 2 ≤ k) (kP : k ≤ P.length) :
    InCh (P.take k) := by
  obtain ⟨i, w⟩ := hP
  exact ⟨i, w.trans (reach_pre ((rootAt epsilon_jump i).1.reached w) (List.take_prefix k P)
    (by rw [List.length_take]; omega))⟩

theorem kdAt_take {P : Pat} {k i : ℕ} (hi : i ≤ k) : kdAt (P.take k) i = kdAt P i := by
  unfold Shape.kdAt Shape.rd
  by_cases h2 : i ≤ 2
  · rw [if_pos h2, if_pos h2]
  · rw [if_neg h2, if_neg h2]
    have hlt : i - 1 < k := by omega
    have hget : (P.take k).getD (i - 1) ([], 0) = P.getD (i - 1) ([], 0) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
    rw [hget]

theorem tape_take {g : ℕ → Kd} {n k : ℕ} (kn : k ≤ n) : (Shape.tape g n).take k = Shape.tape g k := by
  unfold Shape.tape
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le kn
  rw [List.range_add, List.map_append, List.take_left' (by simp)]

theorem liftEmb_take {P Q : Pat} {k : ℕ} (hP : InCh P) (kP : k ≤ P.length)
    (M : LiftEmb P Q) : LiftEmb (P.take k) Q := by
  obtain ⟨f, hf⟩ := M
  obtain ⟨i, wi⟩ := hP
  obtain ⟨g, n, rfl, T⟩ := Shape.cone_lw wi
  rw [Shape.tape_length] at kP
  rw [tape_take kP]
  refine ⟨f, ?_⟩
  have hTakeLen : (Shape.tape g k).length = k := Shape.tape_length
  have hKdEq : ∀ j, 1 ≤ j → j ≤ k → kdAt (Shape.tape g k) j = kdAt (Shape.tape g n) j := fun j j1 jk => by
    rw [Shape.kdAt_tape (T.good.mono (by omega)) j1 jk, Shape.kdAt_tape T.good j1 (by omega)]
  have hKnoEq : ∀ j, 1 ≤ j → j ≤ k → kno (kdAt (Shape.tape g k)) j = kno (kdAt (Shape.tape g n)) j := fun j j1 jk => by
    rw [kno_kd (T.good.mono (by omega)) j1 jk, kno_kd T.good j1 (by omega)]
  have hPtEq : ∀ j, 1 ≤ j → j ≤ k → pt (kdAt (Shape.tape g k)) j = pt (kdAt (Shape.tape g n)) j := fun j j1 jk =>
    Shape.pt_congr (hKdEq j j1 jk)
  refine ⟨hf.two, ?_, ?_, ?_, ?_⟩
  · intro j hj j' hj' h2; rw [hTakeLen] at hj; exact hf.mono j (by rw [Shape.tape_length]; omega) j' hj' h2
  · intro j hj h2; rw [hTakeLen] at hj; exact hf.le j (by rw [Shape.tape_length]; omega) h2
  · intro j hj h3; rw [hTakeLen] at hj; rw [hKnoEq j (by omega) (by omega)]
    exact hf.kind j (by rw [Shape.tape_length]; omega) h3
  · intro j hj h3; rw [hTakeLen] at hj; rw [hPtEq j (by omega) (by omega), hKnoEq j (by omega) (by omega)]
    exact hf.ref j (by rw [Shape.tape_length]; omega) h3

/-- **Unconditional `P = X a` Prefix Reduction**: full `LiftOrd` reduces to `DlAtEnd Q P`. -/
theorem liftOrd_of_prefix
    (H : ∀ P Q : Pat, InCh P → InCh Q → LiftEmb P Q → DlAtEnd Q P → Shape.VStep P Q) :
    LiftOrd := by
  intro P Q hP hQ M D
  obtain ⟨k, k3, kP, hEq, hDiff⟩ := D
  rcases kP.eq_or_lt with rfl | klt
  · exact H P Q hP hQ M ⟨k3, hEq, hDiff⟩
  · have hPk : InCh (P.take k) := inCh_take hP (by omega) (by omega)
    have hMk : LiftEmb (P.take k) Q := liftEmb_take hP (by omega) M
    have hLen : (P.take k).length = k := by rw [List.length_take]; omega
    have hDepK : dep (kdAt (P.take k)) k = dep (kdAt P) k :=
      Shape.dep_old (fun i hi => kdAt_take hi) k le_rfl
    have hKnoK : kno (kdAt (P.take k)) k = kno (kdAt P) k := by
      obtain ⟨i, wi⟩ := hP
      obtain ⟨g, n, rfl, T⟩ := Shape.cone_lw wi
      rw [Shape.tape_length] at klt
      rw [tape_take (by omega : k ≤ n), kno_kd (T.good.mono (by omega)) (by omega) le_rfl,
        kno_kd T.good (by omega) (by omega)]
    have hDlEnd : DlAtEnd Q (P.take k) := by
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi; rw [hLen] at hi; rw [kdAt_take (by omega)]; exact hEq i hi
      · rw [hLen, hDepK, hKnoK]; exact hDiff
    have hVS := H (P.take k) Q hPk hQ hMk hDlEnd
    have hV : kdAt (P.take k) k = .V := by have := hVS.2.2.2.1; rwa [hLen] at this
    rw [kdAt_take le_rfl] at hV
    exact absurd hV (inCh_noVInit hP k klt k3)

/-! ## 2. `isDrop5` and `noDropChild_of_lw` -/

/-- Exact predicate for rows dropped by the `red5` reduction:
an `N u` row whose target `u` is a `K` row, immediately followed by either:
1. `F u`,
2. a row jumping over `i` inside `u`'s subtree (`u < pt g (i+1) < i`), or
3. a sibling `N u` that has a child at `i+2` (`pt g (i+2) = i+1`). -/
def isDrop5 (g : ℕ → Kd) (n i : ℕ) : Prop :=
  3 ≤ i ∧ i < n ∧
  ∃ u y, g i = .N u ∧ g u = .K y ∧
    (g (i + 1) = .F u ∨
     (u < pt g (i + 1) ∧ pt g (i + 1) < i) ∨
     (g (i + 1) = .N u ∧ i + 2 ≤ n ∧ pt g (i + 2) = i + 1))

theorem isDrop5_pt_next_lt (G : Good g (n + 1)) (hD : isDrop5 g n i) :
    pt g (i + 1) < i := by
  obtain ⟨hi3, hin, u, y, hgi, hgu, hcl⟩ := hD
  have hui : u < i := ((law_N hgi).mp (G i (by omega) (by omega))).2.1
  rcases hcl with h1 | ⟨_, h2⟩ | ⟨h3, _, _⟩
  · rw [pt_F h1]; exact hui
  · exact h2
  · rw [pt_N h3]; exact hui

theorem isDrop5_pt_next_ge (G : Good g (n + 1)) (hD : isDrop5 g n i) :
    3 ≤ pt g (i + 1) ∧ pt g i ≤ pt g (i + 1) := by
  obtain ⟨hi3, hin, u, y, hgi, hgu, hcl⟩ := hD
  have hu3 : 3 ≤ u := ((law_N hgi).mp (G i (by omega) (by omega))).1
  rw [pt_N hgi]
  rcases hcl with h1 | ⟨h2, _⟩ | ⟨h3, _, _⟩
  · rw [pt_F h1]; exact ⟨hu3, le_rfl⟩
  · exact ⟨by omega, by omega⟩
  · rw [pt_N h3]; exact ⟨hu3, le_rfl⟩

/-- **Under `Lw g n` alone, no row dropped by `isDrop5` has any child.** -/
theorem noDropChild_of_lw (T : Lw g n) (hD : isDrop5 g n i) :
    ∀ r, i < r → r ≤ n → pt g r ≠ i := by
  intro r hir hrn hpt
  have hi3 : 3 ≤ i := hD.1
  have hlt : pt g (i + 1) < i := isDrop5_pt_next_lt T.good hD
  have hne : r ≠ i + 1 := fun h => by rw [h] at hpt; omega
  have hlt_r : i + 1 < r := by omega
  obtain ⟨_, _, u, y, hgi, _, _⟩ := hD
  have L := T.good r (by omega) (by omega)
  cases hr : g r with
  | B => have := (law_B hr).mp L; omega
  | R => rw [pt_R hr] at hpt; omega
  | V => rw [pt_V hr] at hpt; omega
  | F z =>
    rw [pt_F hr] at hpt; subst z
    obtain ⟨_, _, ⟨st, hK, _⟩, _⟩ := (law_F hr).mp L
    rw [hgi] at hK; cases hK
  | K b =>
    rw [pt_K hr] at hpt; subst b
    obtain ⟨_, _, _, hOv, _, _⟩ := (law_K hr).mp L
    have := hOv (i + 1) (by omega) hlt_r
    omega
  | N a =>
    rw [pt_N hr] at hpt; subst a
    rcases T.jl r i (by omega) hrn (by simp [thru, hr]) (i + 1) (by omega) hlt_r with hle | hJp
    · omega
    · obtain ⟨_, _, _, _, hHh⟩ := hJp
      cases hHh with
      | F hF => rw [hgi] at hF; cases hF
      | S hS _ => rw [hgi] at hS; cases hS
  | S t z =>
    rw [pt_S hr] at hpt; subst z
    rcases T.jl r i (by omega) hrn (by simp [thru, hr]) (i + 1) (by omega) hlt_r with hle | hJp
    · omega
    · obtain ⟨_, _, _, _, hHh⟩ := hJp
      cases hHh with
      | F hF => rw [hgi] at hF; cases hF
      | S hS _ => rw [hgi] at hS; cases hS

/-! ## 3. Weakly-increasing row maps (`WUMap`) and `WUMap.not_lx` -/

/-- A weakly-increasing map of rows that may raise the number, with the gap condition and the
leaf-collision law `col` (bypassing the `ZFAIL` obstruction on `red5`). -/
structure WUMap (e l : ℕ → ℕ) (n : ℕ) (e' l' : ℕ → ℕ) (m : ℕ) (f : ℕ → ℕ) : Prop where
  two : f 2 = 2
  wmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ n → f i ≤ f j
  le : ∀ i, 2 ≤ i → i ≤ n → f i ≤ m
  num : ∀ i, 3 ≤ i → i ≤ n → l i ≤ l' (f i)
  anc : ∀ z i, 2 ≤ z → i ≤ n → Par e z i → Up e' (f z) (f i)
  gap : ∀ z i, 2 ≤ z → i ≤ n → Par e z i → ∀ r, f z < r → Up e' r (f i) → l i ≤ l' r
  col : ∀ a, 2 ≤ a → a < n → f a = f (a + 1) →
    3 ≤ a ∧ e (a + 1) ≤ e a ∧
      (l a < l' (f a) ∨
       (f a + 1 ≤ m ∧ e' (f a) < e' (f a + 1)) ∨
       (∀ w v, 2 ≤ w → 2 ≤ v → Par e w a → Par e' v (f a) → f w < v))

/-- Identical to `UMap.zero`, since `UMap.zero` never uses strict monotonicity `M.mono`. -/
theorem WUMap.zero {e l e' l' f : ℕ → ℕ} {n m x s : ℕ}
    (M : WUMap e l n e' l' m f) (G : Gr e n) (G' : Gr e' m) (H : SL e' l' m) (U : SU e' l' m)
    (T : Rt e l n) (T' : Rt e' l' m) (x3 : 3 ≤ x) (xn : x ≤ n) (l0 : l x = 0)
    (s3 : 3 ≤ s) (s0 : l' s = 0) (V : Up e' s (f x)) (ih : Ls e l n e' l' m (x + 1) (f (x + 1))) :
    Ls e l n e' l' m x s := by
  have fm := M.le x (by omega) xn
  have sm : s < m := by have := V.1; omega
  have es := (T'.zero s s3 sm.le).mp s0
  have ex := (T.zero x x3 xn).mp l0
  have e1 : e' (s + 1) = e' s + 1 := by
    have := G'.one s (by omega) (by omega); have := V.2 (s + 1) (by omega) V.1; omega
  have l1 : l' (s + 1) = 1 := by
    have a := T'.child s (s + 1) s3 (by omega) s0 ⟨by omega, e1, fun r u v => by
      have : r = s + 1 := by omega
      rw [this, e1]; omega⟩
    have b := (T'.zero (s + 1) (by omega) (by omega)).mp.mt (by omega); omega
  intro i i1 xi dp E
  have ex1 : e (x + 1) = e x + 1 := by
    have := G.one x (by omega) (by omega); have := dp 1 le_rfl i1; omega
  have P1 : Par e x (x + 1) := ⟨by omega, ex1, fun r u v => by
    have : r = x + 1 := by omega
    rw [this, ex1]; omega⟩
  have lx1 : l (x + 1) ≤ 1 := T.child x (x + 1) x3 (by omega) l0 P1
  rcases i1.eq_or_lt with rfl | i2
  · exact ⟨by omega, .inr ⟨by omega, by omega⟩⟩
  have A := M.anc x (x + 1) (by omega) (by omega) P1
  have ym := M.le (x + 1) (by omega) (by omega)
  set y := f (x + 1) with hy
  have xy := A.1; have sx := V.1
  have Sy : ∀ r, s < r → r ≤ y → e' s < e' r := fun r u v => by
    rcases Nat.lt_or_ge (f x) r with c | c
    · have := A.2 r c v; have := V.2 (f x) sx le_rfl; omega
    · exact V.2 r u c
  obtain ⟨c, c1, c2, c3, c4⟩ := last_low (e := e') (x := s) (d := e' s + 1) (y - s) (by omega) (by omega)
  rw [show s + (y - s) = y by omega] at c2 c4
  have ec : e' c = e' s + 1 := by have := Sy c c1 c2; omega
  have cy : c < y := by
    rcases c2.eq_or_lt with rfl | h
    · have := A.2 _ A.1 le_rfl; have := V.2 (f x) sx le_rfl; omega
    · exact h
  have lc : l' c = 1 := by
    have a := T'.child s c s3 (by omega) s0 ⟨c1, ec, fun r u v => Sy r u (by omega)⟩
    have b := (T'.zero c (by omega) (by omega)).mp.mt (by omega); omega
  have B1 : Le e' l' m c y := U c y (by omega) cy ym ⟨lc.ge, by
    have := (T'.zero y (by omega) ym).mp.mt (by have := c4 y cy le_rfl; omega); omega,
    fun r u v => by have := c4 r u v.le; omega,
    by have := c4 y cy le_rfl; omega,
    fun r u v _ => by have := (T'.zero r (by omega) (by omega)).mp.mt (by have := c4 r u v.le; omega); omega⟩
  have B2 : Le e' l' m (s + 1) c := by
    rcases (show s + 1 ≤ c by omega).eq_or_lt with h | h
    · rw [h]; exact Le.refl
    · exact H.le (by omega) h ⟨by omega, fun r u v => by have := Sy r (by omega) (by omega); omega,
        by omega, fun r u v w => by have := w c v le_rfl; have := Sy r (by omega) (by omega); omega⟩
  have I1 := ih.trans B1 cy.le
  have I2 := I1.trans B2 (by omega)
  have long : ∀ j, 2 ≤ j → j ≤ i → (∀ j', 2 ≤ j' → j' < j → e (x + 1) < e (x + j')) →
      s + j ≤ m ∧ e' s + 1 < e' (s + j) := fun j j2 ji dp' => by
    have E1 : ∀ j', 1 ≤ j' → j' < j - 1 →
        e (x + 1 + j') + e' (s + 1) = e' (s + 1 + j') + e (x + 1) ∧ l (x + 1 + j') = l' (s + 1 + j') :=
      fun j' a b => by
        have := E (j' + 1) (by omega) (by omega)
        rw [show x + 1 + j' = x + (j' + 1) by omega, show s + 1 + j' = s + (j' + 1) by omega]; omega
    have dp1 : ∀ j', 1 ≤ j' → j' < j - 1 → e (x + 1) < e (x + 1 + j') := fun j' a b => by
      have := dp' (j' + 1) (by omega) (by omega); rwa [show x + 1 + j' = x + (j' + 1) by omega]
    have Ec := I1.mid B2 (j - 1) (by omega) dp1 E1
    have Ey := ih.mid B1 (j - 1) (by omega) dp1 Ec
    have up : e' c < e' (c + (j - 1)) ∧ c + (j - 1) ≤ m := by
      have yj : y + (j - 2) ≤ m := by
        rcases j2.eq_or_lt with rfl | h
        · omega
        · exact (ih (j - 2) (by omega) (by omega) (fun j' a b => dp1 j' a (by omega))
            (fun j' a b => Ey j' a (by omega))).1
      refine ⟨?_, by omega⟩
      rcases Nat.lt_or_ge y (c + (j - 1)) with h | h
      · have a := Ey (c + (j - 1) - y) (by omega) (by omega)
        have b := dp1 (c + (j - 1) - y) (by omega) (by omega)
        have c' := c4 y cy le_rfl
        have q : y + (c + (j - 1) - y) = c + (j - 1) := by omega
        rw [q] at a; omega
      · have := c4 (c + (j - 1)) (by omega) h; omega
    have := B2 (j - 1) (by omega) up.2 (fun j' a b => by
      have := Ec j' a b; have := E1 j' a b; have := dp1 j' a b; omega) up.1
    unfold Rl at this
    rw [show s + 1 + (j - 1) = s + j by omega] at this
    exact ⟨by omega, by omega⟩
  by_cases dq : ∀ j', 2 ≤ j' → j' < i → e (x + 1) < e (x + j')
  swap
  · exfalso
    classical
    push Not at dq
    obtain ⟨a, b, h⟩ := Nat.find_spec dq
    have mn := fun j => Nat.find_min dq (m := j)
    set j0 := Nat.find dq
    have := long j0 a b.le fun j' u v => by
      by_contra c0; exact mn j' v ⟨u, by omega, by omega⟩
    have := E j0 (by omega) b; omega
  have L := long i i2 le_rfl dq
  rcases Nat.lt_or_ge (e (x + 1)) (e (x + i)) with h | h
  · have := I2 (i - 1) (by omega) (by omega) (fun j' a b => by
      rcases b.eq_or_lt with rfl | b
      · rwa [show x + 1 + (i - 1) = x + i by omega]
      · have := dq (j' + 1) (by omega) (by omega); rwa [show x + 1 + j' = x + (j' + 1) by omega])
      (fun j' a b => by
        have := E (j' + 1) (by omega) (by omega)
        rw [show x + 1 + j' = x + (j' + 1) by omega, show s + 1 + j' = s + (j' + 1) by omega]; omega)
    rw [show x + 1 + (i - 1) = x + i by omega, show s + 1 + (i - 1) = s + i by omega] at this
    exact ⟨L.1, by omega⟩
  · exact ⟨L.1, .inl (by omega)⟩

/-- Key collision-resolution lemma for `WUMap`: on a matching prefix `(z, z+i]`, either
`f z + j ≤ f (z + j)` holds for all `1 ≤ j ≤ i`, or the `Ls` goal at `i` is already satisfied. -/
theorem WUMap.add_or_done {e l e' l' f : ℕ → ℕ} {n m z i : ℕ}
    (M : WUMap e l n e' l' m f) (G : Gr e n) (z2 : 2 ≤ z) (i1 : 1 ≤ i) (zn : z + i ≤ n)
    (dp : ∀ j, 1 ≤ j → j ≤ i → e z < e (z + j))
    (eq : ∀ j, 1 ≤ j → j < i → e (z + j) + e' (f z) = e' (f z + j) + e z ∧ l (z + j) = l' (f z + j)) :
    (∀ j, 1 ≤ j → j ≤ i → f z + j ≤ f (z + j)) ∨
    (f z + i ≤ m ∧ (e (z + i) + e' (f z) < e' (f z + i) + e z ∨
      e (z + i) + e' (f z) = e' (f z + i) + e z ∧ l (z + i) ≤ l' (f z + i))) := by
  classical
  by_cases hAll : ∀ j, 1 ≤ j → j ≤ i → f z + j ≤ f (z + j)
  · exact .inl hAll
  right
  have hEx : ∃ j, 1 ≤ j ∧ j ≤ i ∧ f (z + j) < f z + j := by
    push Not at hAll; exact hAll
  set j := Nat.find hEx with hj_def
  obtain ⟨hj1, hji, hjlt⟩ := Nat.find_spec hEx
  rw [← hj_def] at hj1 hji hjlt
  have hMin : ∀ j', 1 ≤ j' → j' < j → f z + j' ≤ f (z + j') := fun j' h1 hlt => by
    by_contra h
    exact Nat.find_min hEx hlt ⟨h1, by omega, by omega⟩
  have hFz2 : 2 ≤ f z := by
    have := M.wmono 2 z le_rfl z2 (by omega); rw [M.two] at this; exact this
  -- `j` cannot be 1 because `z + 1` is a child of `z`
  have hj2 : 2 ≤ j := by
    by_contra h
    have hj_eq : j = 1 := by omega
    have ho1 := G.one z z2 (by omega)
    have hdp1 := dp 1 le_rfl i1
    have hP1 : Par e z (z + 1) := ⟨by omega, by omega, fun r u v => by
      have hr : r = z + 1 := by omega
      rw [hr]; exact hdp1⟩
    have hA := M.anc z (z + 1) z2 (by omega) hP1
    have := hA.1
    rw [hj_eq] at hjlt
    omega
  have hPrev : f z + (j - 1) ≤ f (z + (j - 1)) := hMin (j - 1) (by omega) (by omega)
  have hWm : f (z + (j - 1)) ≤ f (z + j) := M.wmono (z + (j - 1)) (z + j) (by omega) (by omega) (by omega)
  set a := z + (j - 1) with ha_def
  have ha1 : a + 1 = z + j := by omega
  have hColEq : f a = f (a + 1) := by rw [ha1]; omega
  have hFa : f a = f z + (j - 1) := by omega
  have hEqPrev := eq (j - 1) (by omega) (by omega)
  rw [← ha_def] at hEqPrev
  obtain ⟨ha3, hLeaf, hDisj⟩ := M.col a (by omega) (by omega) hColEq
  rcases hDisj with hC1 | ⟨hC2m, hC2e⟩ | hC3
  · -- Case 1: `l a < l' (f a)` contradicts `eq (j - 1)`
    rw [hFa] at hC1
    have : l a = l' (f z + (j - 1)) := hEqPrev.2
    omega
  · -- Case 2: `f a + 1 ≤ m ∧ e' (f a) < e' (f a + 1)`
    rw [hFa] at hC2m hC2e
    rcases hji.eq_or_lt with hji_eq | hjlt_i
    · -- `j = i`: directly satisfies the `Ls` goal!
      have heq1 : f z + (j - 1) + 1 = f z + i := by omega
      rw [heq1] at hC2m hC2e
      refine ⟨hC2m, .inl ?_⟩
      have ha1_i : a + 1 = z + i := by omega
      have : e (z + i) ≤ e a := by rwa [← ha1_i]
      omega
    · -- `j < i`: contradicts `eq j`
      have hEqJ := eq j hj1 hjlt_i
      have : e (z + j) ≤ e a := by rwa [← ha1]
      have heq1 : f z + (j - 1) + 1 = f z + j := by omega
      rw [heq1] at hC2e
      omega
  · -- Case 3: `∀ w v, 2 ≤ w → 2 ≤ v → Par e w a → Par e' v (f a) → f w < v`
    exfalso
    obtain ⟨w, hw2, hPw, _⟩ := G.par ha3 (by omega)
    have hzw : z ≤ w := by
      by_contra h
      have h1 := hPw.2.2 z (by omega) (by omega)
      have h2 := dp (j - 1) (by omega) (by omega)
      rw [← ha_def] at h2
      have h3 := hPw.2.1
      omega
    obtain ⟨d, rfl⟩ : ∃ d, w = z + d := ⟨w - z, by omega⟩
    have hd_lt : d < j - 1 := by have := hPw.1; omega
    have hEqW : e (z + d) + e' (f z) = e' (f z + d) + e z := by
      rcases Nat.eq_zero_or_pos d with rfl | hd1
      · simp [Nat.add_comm]
      · exact (eq d hd1 (by omega)).1
    have hPv : Par e' (f z + d) (f a) := by
      refine ⟨by omega, ?_, fun r' hr1 hr2 => ?_⟩
      · rw [hFa]
        have := hPw.2.1
        omega
      · obtain ⟨d', rfl⟩ : ∃ d', r' = f z + d' := ⟨r' - f z, by omega⟩
        have hd'1 : 1 ≤ d' := by omega
        have hd'lt : d' < i := by omega
        have hEqR := (eq d' hd'1 hd'lt).1
        have hPwR := hPw.2.2 (z + d') (by omega) (by omega)
        omega
    have hFwLt := hC3 (z + d) (f z + d) (by omega) (by omega) hPw hPv
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · simp at hFwLt
    · have := hMin d hd1 (by omega)
      omega

/-- **What stands above a row is not larger than what stands above its image (for `WUMap`).** -/
theorem WUMap.sub {e l e' l' f : ℕ → ℕ} {n m : ℕ}
    (M : WUMap e l n e' l' m f) (G : Gr e n) (G' : Gr e' m) (H : SL e' l' m) (U : SU e' l' m)
    (T : Rt e l n) (T' : Rt e' l' m) (h2 : e 2 = e' 2) :
    ∀ k z, n - z = k → 2 ≤ z → Ls e l n e' l' m z (f z) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro z hk z2 i i1 zn dp eq
  rcases M.add_or_done G z2 i1 zn dp eq with hAdd | hDone
  swap
  · exact hDone
  have o1 := G.one z z2 (by omega)
  obtain ⟨c, c1, c2, c3, c4⟩ := last_low (e := e) (x := z) (d := e z + 1) i (by omega) o1
  obtain ⟨t, rfl⟩ : ∃ t, c = z + t := ⟨c - z, by omega⟩
  have dc := dp t (by omega) (by omega)
  have ec : e (z + t) = e z + 1 := by omega
  have P : Par e z (z + t) := ⟨c1, ec, fun r u v => by
    have := dp (r - z) (by omega) (by omega); rwa [show z + (r - z) = r by omega] at this⟩
  have A := M.anc z _ z2 (by omega) P
  have gp := M.gap z _ z2 (by omega) P
  have ad := hAdd t (by omega) (by omega)
  have xm := M.le (z + t) (by omega) (by omega)
  have nx := M.num (z + t) (by omega) (by omega)
  have q2 : 2 ≤ f z := by
    have := M.wmono 2 z le_rfl z2 (by omega); rw [M.two] at this; exact this
  have dq := A.2 (f z + t) (by omega) (by omega)
  have oq := G'.one (f z) q2 (by omega)
  have key : e' (f z + t) = e' (f z) + 1 → l (z + t) ≤ l' (f z + t) := fun h => by
    obtain ⟨r, r1, r2, r3, r4⟩ := last_low (e := e') (x := f z) (d := e' (f z) + 1) (f (z + t) - f z) (by omega) oq
    rw [show f z + (f (z + t) - f z) = f (z + t) by omega] at r2 r4
    have r5 : f z + t ≤ r := by
      by_contra c0; have := r4 (f z + t) (by omega) ad; omega
    have lr : l (z + t) ≤ l' r := by
      rcases r2.eq_or_lt with rfl | r2
      · exact nx
      · exact gp r r1 ⟨r2, fun r' u v => by have := r4 r' u v; omega⟩
    rcases r5.eq_or_lt with r5 | r5
    · rwa [r5]
    · refine lr.trans (H.sib (f z + t) r (by omega) r5 (by omega) (fun r' u v => ?_) ?_)
      · have := A.2 r' (by omega) (by omega); omega
      · have := A.2 r (by omega) (by omega); omega
  rcases (show t ≤ i by omega).eq_or_lt with rfl | ti
  · refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge (e' (f z) + 1) (e' (f z + t)) with v | v
    · left; omega
    · have := key (by omega); right; omega
  obtain ⟨s, rfl⟩ : ∃ s, i = t + s := ⟨i - t, by omega⟩
  have et := eq t (by omega) ti
  have I := ih (n - (z + t)) (by omega) (z + t) rfl (by omega)
  have dpc : ∀ j, 1 ≤ j → j ≤ s → e (z + t) < e (z + t + j) := fun j a b => by
    have := c4 (z + t + j) (by omega) (by omega); omega
  have L : Ls e l n e' l' m (z + t) (f z + t) := by
    rcases ad.eq_or_lt with ad | ad
    · rw [← ad] at I; exact I
    rcases Nat.eq_zero_or_pos (l (z + t)) with v0 | v1
    swap
    · refine I.trans (U _ _ (by omega) ad xm ⟨by omega, by omega, fun r u v => ?_, ?_, fun r u v w => ?_⟩) ad.le
      · have := A.2 r (by omega) (by omega); omega
      · have := A.2 (f (z + t)) (by omega) le_rfl; omega
      · rw [← et.2]; exact gp r (by omega) ⟨v, w⟩
    have x1 := (T.zero (z + t) (by omega) (by omega)).mp v0
    obtain rfl : z = 2 := by
      by_contra h; have := G.root z (by omega) (by omega); omega
    rw [M.two] at A dq ad et ⊢
    have p0 : l' (2 + t) = 0 := by omega
    obtain ⟨s', s1, s2, s3, s4⟩ := last_low (e := e') (x := 2) (d := e' 2 + 1) (f (2 + t) - 2) (by omega)
      (by have := G'.one 2 le_rfl (by omega); exact this)
    rw [show 2 + (f (2 + t) - 2) = f (2 + t) by omega] at s2 s4
    have es : e' s' = e' 2 + 1 := by have := G'.root s' (by omega) (by omega); omega
    have ps : 2 + t ≤ s' := by
      by_contra c0; have := s4 (2 + t) (by omega) ad.le; omega
    have ls := (T'.zero s' (by omega) (by omega)).mpr es
    have B : Le e' l' m (2 + t) s' := by
      rcases ps.eq_or_lt with h | h
      · rw [h]; exact Le.refl
      · exact H.le (by omega) h ⟨by omega, fun r u v => by have := G'.root r (by omega) (by omega); omega,
          by omega, fun r u v w => by have := w s' v le_rfl; have := G'.root r (by omega) (by omega); omega⟩
    refine Ls.trans ?_ B ps
    rcases s2.eq_or_lt with h | h
    · rw [h]; exact I
    · exact M.zero G G' H U T T' (by omega) (by omega) v0 (by omega) ls
        ⟨h, fun r u v => by have := s4 r u v; omega⟩
        (ih (n - (2 + t + 1)) (by omega) (2 + t + 1) rfl (by omega))
  have := L s (by omega) (by omega) dpc (fun j a b => by
    have := eq (t + j) (by omega) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this; omega)
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact ⟨this.1, by omega⟩

/-- **`WUMap.not_lx`**: a weakly-increasing row map satisfying `col` cannot map into a
lexicographically smaller sequence. Completely bypasses the Round 1 `ZFAIL` obstruction. -/
theorem WUMap.not_lx {e l e' l' f : ℕ → ℕ} {n m : ℕ}
    (M : WUMap e l n e' l' m f) (G : Gr e n) (G' : Gr e' m) (H : SL e' l' m) (U : SU e' l' m)
    (T : Rt e l n) (T' : Rt e' l' m) (h2 : e 2 = e' 2) (m2 : 2 ≤ m) :
    ¬ Lx e' l' m e l n := by
  rintro ⟨k, k1, kn, E, h⟩
  have k3 : 3 ≤ k := by omega
  obtain ⟨s, rfl⟩ : ∃ s, k = 2 + s := ⟨k - 2, by omega⟩
  have := M.sub G G' H U T T' h2 (n - 2) 2 rfl le_rfl s (by omega) kn
    (fun j u v => G.root _ (by omega) (by omega)) (fun j u v => by
      rw [M.two]; have := E (2 + j) (by omega) (by omega); omega)
  rw [M.two] at this; omega

/-! ## 4. `red5` compression, `Rt`, `upMap_to_wumap`, and `liftOrd_of_red5_laws` -/

section Red5

open scoped Classical

/-- Count of indices in `[1, k]` satisfying `P`. -/
noncomputable def kIdx (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | k + 1 => kIdx P k + if P (k + 1) then 1 else 0

theorem kIdx_zero (P : ℕ → Prop) : kIdx P 0 = 0 := rfl

theorem kIdx_succ (P : ℕ → Prop) (k : ℕ) :
    kIdx P (k + 1) = kIdx P k + if P (k + 1) then 1 else 0 := rfl

theorem kIdx_mono (P : ℕ → Prop) {a b : ℕ} (h : a ≤ b) : kIdx P a ≤ kIdx P b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    rcases Nat.le_or_eq_of_le_succ h with hle | rfl
    · have h1 := ih hle; rw [kIdx_succ]; omega
    · exact le_rfl

theorem kIdx_lt_of_kept (P : ℕ → Prop) {a b : ℕ} (hab : a < b) (hPb : P b) :
    kIdx P a < kIdx P b := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : kIdx P a ≤ kIdx P b' := kIdx_mono P (by omega)
  rw [kIdx_succ, if_pos hPb]
  omega

theorem kIdx_eq_iff_none (P : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) :
    kIdx P a = kIdx P b ↔ ∀ r, a < r → r ≤ b → ¬ P r := by
  constructor
  · intro heq r har hrb hPr
    have h1 := kIdx_lt_of_kept P har hPr
    have h2 := kIdx_mono P hrb
    omega
  · intro hnone
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      rw [ha]
    | succ b ih =>
      rcases Nat.le_or_eq_of_le_succ hab with hle | rfl
      · rw [kIdx_succ, if_neg (hnone (b + 1) (by omega) le_rfl), Nat.add_zero]
        exact ih hle (fun r har hrb => hnone r har (by omega))
      · rfl

theorem kIdx_surj (P : ℕ → Prop) : ∀ n a, 1 ≤ a → a ≤ kIdx P n → ∃ x ≤ n, kIdx P x = a := by
  intro n
  induction n with
  | zero => intro a ha hle; rw [kIdx_zero] at hle; omega
  | succ n ih =>
    intro a ha hle
    rw [kIdx_succ] at hle
    by_cases hle' : a ≤ kIdx P n
    · obtain ⟨x, hxn, hx⟩ := ih a ha hle'
      exact ⟨x, by omega, hx⟩
    · have hP : P (n + 1) := by
        by_contra h
        rw [if_neg h] at hle; omega
      rw [if_pos hP] at hle
      have haeq : a = kIdx P (n + 1) := by rw [kIdx_succ, if_pos hP]; omega
      exact ⟨n + 1, le_rfl, haeq.symm⟩

/-- The `a`-th kept index under `P` (1-indexed), defined as the least `x` with `kIdx P x = a`. -/
noncomputable def kOrig (P : ℕ → Prop) (a : ℕ) : ℕ :=
  if h : ∃ x, kIdx P x = a then Nat.find h else 0

theorem kOrig_spec {P : ℕ → Prop} {n a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ kIdx P n) :
    kOrig P a ≤ n ∧ kIdx P (kOrig P a) = a ∧ P (kOrig P a) ∧ 1 ≤ kOrig P a := by
  have hex : ∃ x, kIdx P x = a := by
    obtain ⟨x, _, hx⟩ := kIdx_surj P n a ha1 han
    exact ⟨x, hx⟩
  have hdef : kOrig P a = Nat.find hex := dif_pos hex
  have hspec : kIdx P (kOrig P a) = a := by rw [hdef]; exact Nat.find_spec hex
  have hpos : 1 ≤ kOrig P a := by
    by_contra h
    have h0 : kOrig P a = 0 := by omega
    rw [h0] at hspec; simp [kIdx] at hspec; omega
  have hP : P (kOrig P a) := by
    by_contra hnP
    obtain ⟨y, hy⟩ : ∃ y, kOrig P a = y + 1 := ⟨kOrig P a - 1, by omega⟩
    have hidx : kIdx P y = a := by
      have := hspec; rw [hy] at this; unfold kIdx at this; rw [if_neg (by rwa [← hy])] at this; omega
    have hmin := Nat.find_min hex (m := y) (by omega)
    exact hmin hidx
  have hle : kOrig P a ≤ n := by
    obtain ⟨x, hxn, hx⟩ := kIdx_surj P n a ha1 han
    have := Nat.find_min' hex hx
    omega
  exact ⟨hle, hspec, hP, hpos⟩

theorem kOrig_kIdx {P : ℕ → Prop} {x : ℕ} (hx1 : 1 ≤ x) (hPx : P x) :
    kOrig P (kIdx P x) = x := by
  have ha1 : 1 ≤ kIdx P x := by
    have := kIdx_lt_of_kept P (a := 0) (b := x) (by omega) hPx
    simp [kIdx] at this; omega
  obtain ⟨_, hspec, hP, _⟩ := kOrig_spec (n := x) ha1 le_rfl
  rcases Nat.lt_trichotomy (kOrig P (kIdx P x)) x with hlt | heq | hgt
  · have := kIdx_lt_of_kept P hlt hPx; omega
  · exact heq
  · have := kIdx_lt_of_kept P hgt hP; omega

theorem kOrig_strictMono {P : ℕ → Prop} {n a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hbn : b ≤ kIdx P n) :
    kOrig P a < kOrig P b := by
  obtain ⟨_, hsa, hPa, _⟩ := kOrig_spec ha1 (by omega : a ≤ kIdx P n)
  obtain ⟨_, hsb, hPb, _⟩ := kOrig_spec (by omega : 1 ≤ b) hbn
  by_contra h
  have := kIdx_mono P (a := kOrig P b) (b := kOrig P a) (by omega)
  omega

theorem kOrig_one_two {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) :
    kIdx P 1 = 1 ∧ kIdx P 2 = 2 ∧ kOrig P 1 = 1 ∧ kOrig P 2 = 2 := by
  have hk1 : kIdx P 1 = 1 := by simp [kIdx, h1]
  have hk2 : kIdx P 2 = 2 := by simp [kIdx, h1, h2]
  have ho1 := kOrig_kIdx le_rfl h1; rw [hk1] at ho1
  have ho2 := kOrig_kIdx (by omega) h2; rw [hk2] at ho2
  exact ⟨hk1, hk2, ho1, ho2⟩

/-- Kept predicate for `red5`. -/
def kept5 (g : ℕ → Kd) (n i : ℕ) : Prop := ¬ isDrop5 g n i

theorem kept5_base (g : ℕ → Kd) (n : ℕ) : kept5 g n 1 ∧ kept5 g n 2 ∧ kept5 g n n :=
  ⟨fun h => by have := h.1; omega, fun h => by have := h.1; omega, fun h => by have := h.2.1; omega⟩

/-- Compressed length, original index, parent, depth, and `nc` label for `red5`. -/
noncomputable abbrev len5 (g : ℕ → Kd) (n : ℕ) : ℕ := kIdx (kept5 g n) n
noncomputable abbrev orig5 (g : ℕ → Kd) (n a : ℕ) : ℕ := kOrig (kept5 g n) a
noncomputable def pt5 (g : ℕ → Kd) (n a : ℕ) : ℕ := kIdx (kept5 g n) (pt g (orig5 g n a))
noncomputable def dep5 (g : ℕ → Kd) (n a : ℕ) : ℕ := dep g (orig5 g n a)
noncomputable def nc5 (W : ℕ) (g : ℕ → Kd) (n a : ℕ) : ℕ := nc W g (orig5 g n a)

theorem orig5_spec {g : ℕ → Kd} {n a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ len5 g n) :
    orig5 g n a ≤ n ∧ kIdx (kept5 g n) (orig5 g n a) = a ∧ kept5 g n (orig5 g n a) ∧ 1 ≤ orig5 g n a :=
  kOrig_spec ha1 han

theorem orig5_kIdx {g : ℕ → Kd} {n x : ℕ} (hx1 : 1 ≤ x) (hPx : kept5 g n x) :
    orig5 g n (kIdx (kept5 g n) x) = x :=
  kOrig_kIdx hx1 hPx

theorem orig5_strictMono {g : ℕ → Kd} {n a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hbn : b ≤ len5 g n) :
    orig5 g n a < orig5 g n b :=
  kOrig_strictMono ha1 hab hbn

theorem len5_ge_two (g : ℕ → Kd) {n : ℕ} (hn2 : 2 ≤ n) : 2 ≤ len5 g n := by
  have hb := kept5_base g n
  have h2 := (kOrig_one_two hb.1 hb.2.1).2.1
  have := kIdx_mono (kept5 g n) hn2
  unfold len5; omega

theorem orig5_two (g : ℕ → Kd) (n : ℕ) : orig5 g n 2 = 2 := by
  have hb := kept5_base g n
  exact (kOrig_one_two hb.1 hb.2.1).2.2.2

theorem orig5_ge_three {g : ℕ → Kd} {n a : ℕ} (ha3 : 3 ≤ a) (han : a ≤ len5 g n) :
    3 ≤ orig5 g n a := by
  have h2 := orig5_two g n
  have hlt := kOrig_strictMono (P := kept5 g n) (n := n) (a := 2) (b := a) (by omega) (by omega) han
  unfold orig5 at *; omega

theorem dep5_two {g : ℕ → Kd} {n : ℕ} (G : Good g (n + 1)) (hn2 : 2 ≤ n) : dep5 g n 2 = 2 := by
  unfold dep5; rw [orig5_two]; exact dep_two G hn2

/-- The `Dp` property on the `red5`-compressed tree `(pt5, dep5)`. -/
def Dp5 (g : ℕ → Kd) (n : ℕ) : Prop :=
  ∀ a, 3 ≤ a → a ≤ len5 g n →
    2 ≤ pt5 g n a ∧ pt5 g n a < a ∧
    ∀ r, pt5 g n a < r → r ≤ a → dep5 g n (pt5 g n a) < dep5 g n r

theorem Dp5.dep {g : ℕ → Kd} {n a : ℕ} (_ : Dp5 g n) (T : Lw g n) (ha3 : 3 ≤ a) (han : a ≤ len5 g n) :
    dep5 g n a = dep5 g n (pt5 g n a) + 1 := by
  obtain ⟨hle, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ a) han
  have hi3 := orig5_ge_three ha3 han
  have hlt := pt_lt (T.good (orig5 g n a) (by omega) (by omega)) (by omega)
  have hPpt : kept5 g n (pt g (orig5 g n a)) := fun hD =>
    noDropChild_of_lw T hD (orig5 g n a) hlt hle rfl
  have hpt1 : 1 ≤ pt g (orig5 g n a) := by
    have L := T.good (orig5 g n a) (by omega) (by omega)
    cases h : g (orig5 g n a) with
    | B => have := (law_B h).mp L; omega
    | R => rw [pt_R h]; omega
    | N u => rw [pt_N h]; have := (law_N h).mp L; omega
    | K u => rw [pt_K h]; have := (law_K h).mp L; omega
    | F u => rw [pt_F h]; have := (law_F h).mp L; omega
    | S t u => rw [pt_S h]; have := (law_S h).mp L; omega
    | V => rw [pt_V h]; omega
  unfold dep5 pt5
  rw [orig5_kIdx hpt1 hPpt]
  exact dep_succ hlt

theorem Dp5.gr {g : ℕ → Kd} {n : ℕ} (T : Lw g n) (D : Dp5 g n) : Gr (dep5 g n) (len5 g n) := by
  refine ⟨?_, fun i hi2 hi1 => ?_⟩
  · intro r hr2 hrn
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      have q := D r (by omega) hrn
      have hd := D.dep T (by omega) hrn
      rcases q.1.eq_or_lt with heq | hlt
      · rw [← heq] at hd; omega
      · have := ih (pt5 g n r) q.2.1 hlt (by omega); omega
  · have q := D (i + 1) (by omega) hi1
    rw [D.dep T (by omega) hi1]
    rcases (show pt5 g n (i + 1) ≤ i by omega).eq_or_lt with heq | hlt
    · rw [heq]
    · have := q.2.2 i hlt (by omega); omega

theorem Dp5.par {g : ℕ → Kd} {n a : ℕ} (T : Lw g n) (D : Dp5 g n) (ha3 : 3 ≤ a) (han : a ≤ len5 g n) :
    Par (dep5 g n) (pt5 g n a) a :=
  ⟨(D a ha3 han).2.1, D.dep T ha3 han, (D a ha3 han).2.2⟩

theorem Dp5.of_par {g : ℕ → Kd} {n z a : ℕ} (T : Lw g n) (D : Dp5 g n)
    (z2 : 2 ≤ z) (han : a ≤ len5 g n) (H : Par (dep5 g n) z a) :
    3 ≤ a ∧ pt5 g n a = z := by
  have a3 : 3 ≤ a := by have := H.1; omega
  have q := D.par T a3 han
  refine ⟨a3, ?_⟩
  rcases Nat.lt_trichotomy (pt5 g n a) z with v | v | v
  · have := q.2.2 z v H.1.le; have := q.2.1; have := H.2.1; omega
  · exact v
  · have := H.2.2 _ v q.1.le; have := q.2.1; have := H.2.1; omega

theorem Dp5.up_pt {g : ℕ → Kd} {n r a : ℕ} (T : Lw g n) (D : Dp5 g n)
    (ha3 : 3 ≤ a) (han : a ≤ len5 g n) (H : Up (dep5 g n) r a) :
    r = pt5 g n a ∨ Up (dep5 g n) r (pt5 g n a) := by
  have q := D.par T ha3 han
  rcases Nat.lt_trichotomy r (pt5 g n a) with v | v | v
  · exact .inr ⟨v, fun r' u w => H.2 r' u (by have := q.1; omega)⟩
  · exact .inl v
  · have := q.2.2 r v H.1.le; have := H.2 a H.1 le_rfl; have := q.2.1; omega

theorem Dp5.chn_up {g : ℕ → Kd} {n a : ℕ} (T : Lw g n) (D : Dp5 g n) :
    ∀ k x, 1 ≤ k → 3 ≤ x → x ≤ len5 g n → (pt5 g n)^[k] x = a →
      (∀ j < k, 1 ≤ j → 3 ≤ (pt5 g n)^[j] x) →
      Up (dep5 g n) a x ∧ ∀ r, a < r → Up (dep5 g n) r x → ∃ j < k, 1 ≤ j ∧ (pt5 g n)^[j] x = r := by
  intro k
  induction k with
  | zero => intro x h; omega
  | succ k ih =>
    intro x _ x3 xn e t
    have q := D.par T x3 xn
    rcases Nat.eq_zero_or_pos k with rfl | k1
    · obtain rfl : pt5 g n x = a := by simpa using e
      refine ⟨⟨q.1, q.2.2⟩, fun r u v => ?_⟩
      rcases D.up_pt T x3 xn v with w | w
      · omega
      · have := w.1; omega
    · rw [Function.iterate_succ_apply] at e
      have y3 : 3 ≤ pt5 g n x := by have := t 1 (by omega) le_rfl; simpa using this
      obtain ⟨I1, I2⟩ := ih (pt5 g n x) k1 y3 (by have := q.1; omega) e fun j u v => by
        have := t (j + 1) (by omega) (by omega); rwa [Function.iterate_succ_apply] at this
      refine ⟨Up.trans' I1 ⟨q.1, q.2.2⟩, fun r u v => ?_⟩
      rcases D.up_pt T x3 xn v with rfl | w
      · exact ⟨1, by omega, le_rfl, by simp⟩
      · obtain ⟨j, j1, j2, j3⟩ := I2 r u w
        exact ⟨j + 1, by omega, by omega, by rw [Function.iterate_succ_apply]; exact j3⟩

/-- **`Rt` holds on `red5` directly from `Lw` and `Dp5`.** -/
theorem rt_red5_of_good {W : ℕ} {g : ℕ → Kd} {n : ℕ} (T : Lw g n) (D : Dp5 g n) :
    Rt (dep5 g n) (nc5 W g n) (len5 g n) := by
  have G := T.good
  have hGr := D.gr T
  have hnc0 : ∀ i, 3 ≤ i → i ≤ n → (nc W g i = 0 ↔ g i = .R) := fun i hi3 hin => by
    have L := G i (by omega) (by omega)
    unfold nc num
    cases h : g i with
    | B => have := (law_B h).mp L; omega
    | R => simp
    | N _ => simp
    | K _ => simp
    | F _ => simp
    | S _ _ => simp
    | V => simp
  refine ⟨fun a ha3 han => ?_, fun p c hp3 hcn hncp hPar => ?_⟩
  · obtain ⟨hle, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ a) han
    have hi3 := orig5_ge_three ha3 han
    unfold nc5
    rw [hnc0 (orig5 g n a) hi3 hle]
    constructor
    · intro hR
      rw [D.dep T ha3 han]
      have hpt : pt g (orig5 g n a) = 2 := pt_R hR
      have hpt5 : pt5 g n a = 2 := by
        unfold pt5; rw [hpt]; exact (kOrig_one_two (kept5_base g n).1 (kept5_base g n).2.1).2.1
      rw [hpt5]
    · intro hdep
      rw [D.dep T ha3 han] at hdep
      have hpt2 : pt5 g n a = 2 := by
        have hq := D a ha3 han
        rcases hq.1.eq_or_lt with heq | hlt
        · exact heq.symm
        · have := hGr.root (pt5 g n a) hlt (by omega); omega
      have hptRaw : pt g (orig5 g n a) = 2 := by
        have hlt := pt_lt (G (orig5 g n a) (by omega) (by omega)) (by omega)
        have hPpt : kept5 g n (pt g (orig5 g n a)) := fun hD =>
          noDropChild_of_lw T hD (orig5 g n a) hlt hle rfl
        have hpt1 : 1 ≤ pt g (orig5 g n a) := by
          have L := G (orig5 g n a) (by omega) (by omega)
          cases h : g (orig5 g n a) with
          | B => have := (law_B h).mp L; omega
          | R => rw [pt_R h]; omega
          | N _ => rw [pt_N h]; have := (law_N h).mp L; omega
          | K _ => rw [pt_K h]; have := (law_K h).mp L; omega
          | F _ => rw [pt_F h]; have := (law_F h).mp L; omega
          | S _ _ => rw [pt_S h]; have := (law_S h).mp L; omega
          | V => rw [pt_V h]; omega
        have := congrArg (orig5 g n) hpt2
        unfold pt5 at this
        rw [orig5_kIdx hpt1 hPpt, orig5_two] at this
        exact this
      have L := G (orig5 g n a) (by omega) (by omega)
      cases h : g (orig5 g n a) with
      | B => have := (law_B h).mp L; omega
      | R => rfl
      | N u => rw [pt_N h] at hptRaw; have := (law_N h).mp L; omega
      | K u => rw [pt_K h] at hptRaw; have := (law_K h).mp L; omega
      | F u => rw [pt_F h] at hptRaw; have := (law_F h).mp L; omega
      | S t u => rw [pt_S h] at hptRaw; have := (law_S h).mp L; omega
      | V => rw [pt_V h] at hptRaw; have := (law_V h).mp L; omega
  · obtain ⟨hc3, hptc⟩ := D.of_par T (by omega) hcn hPar
    have hpn : p ≤ len5 g n := by have := hPar.1; omega
    obtain ⟨hple, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ p) hpn
    obtain ⟨hcle, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ c) hcn
    have hp_i3 := orig5_ge_three (g := g) (n := n) hp3 hpn
    have hc_i3 := orig5_ge_three (g := g) (n := n) hc3 hcn
    have hgpR : g (orig5 g n p) = .R := (hnc0 _ hp_i3 hple).mp hncp
    have hptRaw : pt g (orig5 g n c) = orig5 g n p := by
      have hlt := pt_lt (G (orig5 g n c) (by omega) (by omega)) (by omega)
      have hPpt : kept5 g n (pt g (orig5 g n c)) := fun hD =>
        noDropChild_of_lw T hD (orig5 g n c) hlt hcle rfl
      have hpt1 : 1 ≤ pt g (orig5 g n c) := by
        have L := G (orig5 g n c) (by omega) (by omega)
        cases h : g (orig5 g n c) with
        | B => have := (law_B h).mp L; omega
        | R => rw [pt_R h]; omega
        | N _ => rw [pt_N h]; have := (law_N h).mp L; omega
        | K _ => rw [pt_K h]; have := (law_K h).mp L; omega
        | F _ => rw [pt_F h]; have := (law_F h).mp L; omega
        | S _ _ => rw [pt_S h]; have := (law_S h).mp L; omega
        | V => rw [pt_V h]; omega
      have := congrArg (orig5 g n) hptc
      unfold pt5 at this
      rw [orig5_kIdx hpt1 hPpt] at this
      exact this
    have L := G (orig5 g n c) (by omega) (by omega)
    unfold nc5 nc num
    cases h : g (orig5 g n c) with
    | B => have := (law_B h).mp L; omega
    | R => simp
    | N _ => simp
    | K b =>
      rw [pt_K h] at hptRaw; subst hptRaw
      obtain ⟨_, _, hNfs, _, _, _⟩ := (law_K h).mp L
      rw [hgpR] at hNfs; simp [Shape.Nfs] at hNfs
    | F z =>
      rw [pt_F h] at hptRaw; subst hptRaw
      obtain ⟨_, _, ⟨_, hK, _⟩, _⟩ := (law_F h).mp L
      rw [hgpR] at hK; cases hK
    | S t z =>
      rw [pt_S h] at hptRaw; subst hptRaw
      obtain ⟨t3, tz, _, _, hOv, _, _⟩ := (law_S h).mp L
      have := hOv (orig5 g n p) tz (by have := hPar.1; exact kOrig_strictMono (by omega) hPar.1 hcn)
      rw [pt_R hgpR] at this; omega
    | V =>
      rw [pt_V h] at hptRaw
      obtain ⟨_, t, hS, _⟩ := (law_V h).mp L
      rw [hptRaw, hgpR] at hS; cases hS

/-! ### Helper lemmas for `upMap_to_wumap` -/

/-- If `isDrop5 h m x` holds and `h x = N u`, then every row in `(u, x)` has `u ≤ pt h r`,
so its `pt h`-chain reaches `u` through kept rows with `pt ≥ u ≥ 3`. -/
private theorem drop5_subtree_up {W : ℕ} {h : ℕ → Kd} {m x u y r : ℕ}
    (Th : Lw h m) (Dh : Dp5 h m) (hx3 : 3 ≤ x) (hxm : x ≤ m)
    (hN : h x = .N u) (hK : h u = .K y)
    (hr1 : u < r) (hr2 : r < x) (hPr : kept5 h m r) :
    Up (dep5 h m) (kIdx (kept5 h m) u) (kIdx (kept5 h m) r) ∧
    ∀ s, kIdx (kept5 h m) u < s → Up (dep5 h m) s (kIdx (kept5 h m) r) →
      1 ≤ nc W h (orig5 h m s) := by
  have hu3 : 3 ≤ u := ((law_N hN).mp (Th.good x (by omega) (by omega))).1
  have hOv : ∀ z, u < z → z < x → u ≤ pt h z := fun z hz1 hz2 => by
    rcases Th.jl x u (by omega) hxm (by simp [thru, hN]) z hz1 hz2 with hle | hJp
    · exact hle
    · obtain ⟨_, _, _, _, hHh⟩ := hJp
      cases hHh with
      | F hF => rw [hK] at hF; cases hF
      | S hS _ => rw [hK] at hS; cases hS
  have hPu : kept5 h m u := fun hD => by
    obtain ⟨_, _, _, _, hNu, _, _⟩ := hD; rw [hK] at hNu; cases hNu
  -- Strong induction on `r` in `(u, x)`
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have hlt := pt_lt (Th.good r (by omega) (by omega)) (by omega)
    have hge : u ≤ pt h r := hOv r hr1 hr2
    have hPpt : kept5 h m (pt h r) := fun hD => noDropChild_of_lw Th hD r hlt (by omega) rfl
    have hkr : kIdx (kept5 h m) r ≤ len5 h m := kIdx_mono (kept5 h m) (by omega)
    have hkr3 : 3 ≤ kIdx (kept5 h m) r := by
      have h2 := (kOrig_one_two (kept5_base h m).1 (kept5_base h m).2.1).2.1
      have := kIdx_lt_of_kept (kept5 h m) (a := 2) (b := r) (by omega) hPr
      omega
    have hpt5 : pt5 h m (kIdx (kept5 h m) r) = kIdx (kept5 h m) (pt h r) := by
      unfold pt5 orig5; rw [kOrig_kIdx (by omega) hPr]
    have hPar := Dh.par Th hkr3 hkr
    rw [hpt5] at hPar
    have hUpStep : Up (dep5 h m) (kIdx (kept5 h m) (pt h r)) (kIdx (kept5 h m) r) :=
      ⟨hPar.1, hPar.2.2⟩
    have hnc_ge1 : ∀ z, 3 ≤ z → z ≤ m → 3 ≤ pt h z → 1 ≤ nc W h z := fun z hz3 hzm hptz => by
      have L := Th.good z (by omega) (by omega)
      unfold nc num
      cases hz : h z with
      | B => have := (law_B hz).mp L; omega
      | R => rw [pt_R hz] at hptz; omega
      | N _ => simp
      | K _ => simp
      | F _ => simp
      | S _ _ => simp
      | V => simp
    rcases hge.eq_or_lt with hptEq | hptGt
    · rw [← hptEq] at hUpStep
      refine ⟨hUpStep, fun s hs1 hs2 => ?_⟩
      rcases Dh.up_pt Th hkr3 hkr hs2 with rfl | hUp'
      · rw [hpt5, ← hptEq] at hs1; omega
      · rw [hpt5, ← hptEq] at hUp'; have := hUp'.1; omega
    · obtain ⟨hUp1, hGap1⟩ := ih (pt h r) hlt hptGt (by omega) hPpt
      refine ⟨Up.trans' hUp1 hUpStep, fun s hs1 hs2 => ?_⟩
      rcases Dh.up_pt Th hkr3 hkr hs2 with rfl | hUp'
      · rw [hpt5]
        have horig : orig5 h m (kIdx (kept5 h m) (pt h r)) = pt h r :=
          kOrig_kIdx (by omega) hPpt
        rw [horig]
        exact hnc_ge1 (pt h r) (by omega) (by omega) (by have := hOv (pt h r) hptGt (by omega); omega)
      · rw [hpt5] at hUp'
        exact hGap1 s hs1 hUp'

/-- For a dropped row `x`, walking forward through consecutive drops to the next kept row `q`
keeps `pt h x` as an ancestor of `q` in `red5(h)`, with `pt h q ≥ pt h x ≥ 3` and all nodes
between `pt h x` and `q` having `nc ≥ 1`. -/
private theorem drop5_nextKept_up {W : ℕ} {h : ℕ → Kd} {m x q : ℕ}
    (Th : Lw h m) (Dh : Dp5 h m) (hx3 : 3 ≤ x) (hxq : x < q) (hqm : q ≤ m)
    (hDrops : ∀ r, x ≤ r → r < q → isDrop5 h m r) (hPq : kept5 h m q) :
    3 ≤ pt h q ∧ pt h x ≤ pt h q ∧
    Up (dep5 h m) (kIdx (kept5 h m) (pt h x)) (kIdx (kept5 h m) q) ∧
    (∀ s, kIdx (kept5 h m) (pt h x) < s → Up (dep5 h m) s (kIdx (kept5 h m) q) →
      1 ≤ nc W h (orig5 h m s)) := by
  have hStep : ∀ r, x ≤ r → r < q →
      3 ≤ pt h (r + 1) ∧ pt h r ≤ pt h (r + 1) ∧
      (pt h (r + 1) = pt h r ∨
        (Up (dep5 h m) (kIdx (kept5 h m) (pt h r)) (kIdx (kept5 h m) (pt h (r + 1))) ∧
         ∀ s, kIdx (kept5 h m) (pt h r) < s →
           Up (dep5 h m) s (kIdx (kept5 h m) (pt h (r + 1))) → 1 ≤ nc W h (orig5 h m s))) := by
    intro r hxr hrq
    have hDr := hDrops r hxr hrq
    have ⟨hge3, hgePt⟩ := isDrop5_pt_next_ge Th.good hDr
    refine ⟨hge3, hgePt, ?_⟩
    rcases hgePt.eq_or_lt with heq | hlt
    · exact .inl heq.symm
    · right
      have hlt_r := isDrop5_pt_next_lt Th.good hDr
      obtain ⟨hr3, hrm, u, y, hNr, hKu, _⟩ := hDr
      rw [pt_N hNr] at hlt ⊢
      have hPpt : kept5 h m (pt h (r + 1)) := fun hD =>
        noDropChild_of_lw Th hD (r + 1) (by omega) (by omega) rfl
      exact drop5_subtree_up Th Dh hr3 (by omega) hNr hKu hlt hlt_r hPpt
  -- Induction on `d = q - 1 - x`
  have hChain : ∀ r, x ≤ r → r < q →
      3 ≤ pt h (r + 1) ∧ pt h x ≤ pt h (r + 1) ∧
      (pt h (r + 1) = pt h x ∨
        (Up (dep5 h m) (kIdx (kept5 h m) (pt h x)) (kIdx (kept5 h m) (pt h (r + 1))) ∧
         ∀ s, kIdx (kept5 h m) (pt h x) < s →
           Up (dep5 h m) s (kIdx (kept5 h m) (pt h (r + 1))) → 1 ≤ nc W h (orig5 h m s))) := by
    intro r hxr hrq
    induction r with
    | zero => omega
    | succ r ih =>
      rcases (show x ≤ r + 1 by omega).eq_or_lt with heq | hgt
      · have hrx : r + 1 = x := heq.symm
        rw [hrx]; exact hStep x le_rfl (by omega)
      obtain ⟨_, hge1, hU1⟩ := ih (by omega) (by omega)
      obtain ⟨hge3, hge2, hU2⟩ := hStep (r + 1) (by omega) hrq
      refine ⟨hge3, hge1.trans hge2, ?_⟩
      rcases hU1 with heq1 | ⟨hUp1, hGap1⟩
      · rcases hU2 with heq2 | ⟨hUp2, hGap2⟩
        · exact .inl (heq2.trans heq1)
        · rw [heq1] at hUp2 hGap2; exact .inr ⟨hUp2, hGap2⟩
      · rcases hU2 with heq2 | ⟨hUp2, hGap2⟩
        · rw [heq2]; exact .inr ⟨hUp1, hGap1⟩
        · refine .inr ⟨Up.trans' hUp1 hUp2, fun s hs1 hs2 => ?_⟩
          rcases Nat.lt_trichotomy s (kIdx (kept5 h m) (pt h (r + 1))) with hlt | rfl | hgt'
          · exact hGap1 s hs1 ⟨hlt, fun r' u v => hs2.2 r' u (v.trans hUp2.1.le)⟩
          · have hDr1 := hDrops (r + 1) (by omega) hrq
            obtain ⟨_, _, u1, y1, hNr1, hKu1, _⟩ := hDr1
            have hPu1 : kept5 h m (pt h (r + 1)) := fun hD =>
              noDropChild_of_lw Th hD (r + 1) (pt_lt (Th.good (r + 1) (by omega) (by omega)) (by omega))
                (by omega) rfl
            have horig : orig5 h m (kIdx (kept5 h m) (pt h (r + 1))) = pt h (r + 1) :=
              kOrig_kIdx (by omega) hPu1
            rw [horig, pt_N hNr1]; unfold nc num; rw [hKu1]; simp
          · exact hGap2 s hgt' hs2
  obtain ⟨hge3, hgeX, hU⟩ := hChain (q - 1) (by omega) (by omega)
  have hqeq : q - 1 + 1 = q := by omega
  rw [hqeq] at hge3 hgeX hU
  have hkq : kIdx (kept5 h m) q ≤ len5 h m := kIdx_mono (kept5 h m) hqm
  have hkq3 : 3 ≤ kIdx (kept5 h m) q := by
    have h2 := (kOrig_one_two (kept5_base h m).1 (kept5_base h m).2.1).2.1
    have := kIdx_lt_of_kept (kept5 h m) (a := 2) (b := q) (by omega) hPq
    omega
  have hpt5q : pt5 h m (kIdx (kept5 h m) q) = kIdx (kept5 h m) (pt h q) := by
    unfold pt5 orig5; rw [kOrig_kIdx (by omega) hPq]
  have hParQ := Dh.par Th hkq3 hkq
  rw [hpt5q] at hParQ
  have hUpQ : Up (dep5 h m) (kIdx (kept5 h m) (pt h q)) (kIdx (kept5 h m) q) :=
    ⟨hParQ.1, hParQ.2.2⟩
  refine ⟨hge3, hgeX, ?_, ?_⟩
  · rcases hU with heq | ⟨hUp1, _⟩
    · rwa [← heq]
    · exact Up.trans' hUp1 hUpQ
  · intro s hs1 hs2
    rcases Dh.up_pt Th hkq3 hkq hs2 with rfl | hUp'
    · rw [hpt5q] at hs1 ⊢
      rcases hU with heq | ⟨hUp1, _⟩
      · rw [heq] at hs1; omega
      · have hptq_lt := pt_lt (Th.good q (by omega) (by omega)) (by omega)
        have hPpt : kept5 h m (pt h q) := fun hD =>
          noDropChild_of_lw Th hD q hptq_lt hqm rfl
        have horig : orig5 h m (kIdx (kept5 h m) (pt h q)) = pt h q := orig5_kIdx (by omega) hPpt
        rw [horig]
        have L := Th.good (pt h q) (by omega) (by omega)
        unfold nc num
        cases hq : h (pt h q) with
        | B => have := (law_B hq).mp L; omega
        | R =>
          -- `pt h q` cannot be `R` since `pt h x < pt h q` and `pt h q` is in `pt h x`'s subtree
          exfalso
          have hlt := hUp1.1
          have h2 := (kOrig_one_two (kept5_base h m).1 (kept5_base h m).2.1).2.1
          have hu3 : 3 ≤ pt h x := by
            obtain ⟨_, _, u, _, hNx, _, _⟩ := hDrops x le_rfl hxq
            rw [pt_N hNx]; exact ((law_N hNx).mp (Th.good x (by omega) (by omega))).1
          have hPtx : kept5 h m (pt h x) := fun hD =>
            noDropChild_of_lw Th hD x (pt_lt (Th.good x (by omega) (by omega)) (by omega)) (by omega) rfl
          have hktx3 : 2 < kIdx (kept5 h m) (pt h x) := by
            have := kIdx_lt_of_kept (kept5 h m) (a := 2) (b := pt h x) (by omega) hPtx
            omega
          have hRdep : dep5 h m (kIdx (kept5 h m) (pt h q)) = dep5 h m 2 + 1 := by
            rw [Dh.dep Th (by omega) (kIdx_mono _ (by omega))]
            have hptR : pt5 h m (kIdx (kept5 h m) (pt h q)) = 2 := by
              unfold pt5; rw [orig5_kIdx (by omega) hPpt, pt_R hq, h2]
            rw [hptR]
          have hdep2 := hUp1.2 (kIdx (kept5 h m) (pt h q)) hlt le_rfl
          have hGr := Dh.gr Th
          have := hGr.root (kIdx (kept5 h m) (pt h x)) hktx3 (kIdx_mono _ (by omega))
          omega
        | N _ => simp
        | K _ => simp
        | F _ => simp
        | S _ _ => simp
        | V => simp
    · rw [hpt5q] at hUp'
      rcases hU with heq | ⟨hUp1, hGap1⟩
      · rw [heq] at hUp'; have := hUp'.1; omega
      · exact hGap1 s hs1 hUp'

/-- **Every raw `UpMap` induces a `WUMap` on `red5`** (completely bypassing `ZFAIL`). -/
theorem upMap_to_wumap {W : ℕ} {g h : ℕ → Kd} {n m : ℕ} {f : ℕ → ℕ}
    (Tg : Lw g n) (Th : Lw h m) (Dg : Dp5 g n) (Dh : Dp5 h m)
    (Bg : Bd W g n) (Bh : Bd W h m) (_hn2 : 2 ≤ n) (hm2 : 2 ≤ m)
    (M : UpMap g n h m f) :
    WUMap (dep5 g n) (nc5 W g n) (len5 g n) (dep5 h m) (nc5 W h m) (len5 h m)
      (fun a => kIdx (kept5 h m) (f (orig5 g n a) - 1) + 1) := by
  let f' : ℕ → ℕ := fun a => kIdx (kept5 h m) (f (orig5 g n a) - 1) + 1
  have hf'pos : ∀ a, 1 ≤ f' a := fun a => Nat.succ_pos _
  have hbg := kept5_base g n
  have hbh := kept5_base h m
  have h12g := kOrig_one_two hbg.1 hbg.2.1
  have h12h := kOrig_one_two hbh.1 hbh.2.1
  have hf2_ge : ∀ i, 2 ≤ i → i ≤ n → 2 ≤ f i := fun i hi2 hin => by
    rcases hi2.eq_or_lt with rfl | hlt
    · rw [M.two]
    · have := M.mono i (by omega) 2 hlt le_rfl; rw [M.two] at this; omega
  have hf3_ge : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i hi3 hin => by
    have := M.mono i (by omega) 2 (by omega) le_rfl; rw [M.two] at this; omega
  have hf'_eq_of_kept : ∀ a, 2 ≤ a → a ≤ len5 g n → kept5 h m (f (orig5 g n a)) →
      f' a = kIdx (kept5 h m) (f (orig5 g n a)) := fun a ha2 han hK => by
    obtain ⟨hle, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ a) han
    have hfx2 := hf2_ge (orig5 g n a) (by
      rcases ha2.eq_or_lt with rfl | hlt
      · rw [orig5_two]
      · have := orig5_ge_three (g := g) (n := n) (by omega : 3 ≤ a) han; omega) hle
    show kIdx (kept5 h m) (f (orig5 g n a) - 1) + 1 = kIdx (kept5 h m) (f (orig5 g n a))
    have hsub : f (orig5 g n a) = (f (orig5 g n a) - 1) + 1 := by omega
    conv_rhs => rw [hsub]
    rw [kIdx_succ, if_pos (by rwa [← hsub])]
  have hf'_le : ∀ a, 2 ≤ a → a ≤ len5 g n → f' a ≤ len5 h m := fun a ha2 han => by
    obtain ⟨hle, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ a) han
    have hfa2 : 2 ≤ orig5 g n a := by
      rcases ha2.eq_or_lt with rfl | hlt
      · rw [orig5_two]
      · have := orig5_ge_three (g := g) (n := n) (by omega : 3 ≤ a) han; omega
    have hfm := M.le (orig5 g n a) (by omega) hfa2
    have hm1 : kIdx (kept5 h m) (f (orig5 g n a) - 1) ≤ kIdx (kept5 h m) (m - 1) :=
      kIdx_mono (kept5 h m) (by omega)
    have hlen : len5 h m = kIdx (kept5 h m) (m - 1) + 1 := by
      have hm_eq : m = (m - 1) + 1 := by omega
      change kIdx (kept5 h m) m = _
      conv_lhs => arg 2; rw [hm_eq]
      rw [kIdx_succ, if_pos (by rw [← hm_eq]; exact hbh.2.2)]
    show kIdx (kept5 h m) (f (orig5 g n a) - 1) + 1 ≤ len5 h m
    omega
  have hOrigF' : ∀ a, 2 ≤ a → a ≤ len5 g n →
      f (orig5 g n a) ≤ orig5 h m (f' a) ∧
      (∀ r, f (orig5 g n a) ≤ r → r < orig5 h m (f' a) → isDrop5 h m r) := fun a ha2 han => by
    obtain ⟨hle, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ a) han
    have hfa2 : 2 ≤ orig5 g n a := by
      rcases ha2.eq_or_lt with rfl | hlt
      · rw [orig5_two]
      · have := orig5_ge_three (g := g) (n := n) (by omega : 3 ≤ a) han; omega
    have hfx2 := hf2_ge (orig5 g n a) hfa2 hle
    have hf'm := hf'_le a ha2 han
    obtain ⟨hqle, hqidx, hPq, _⟩ := orig5_spec (g := h) (n := m) (hf'pos a) hf'm
    have hf'def : f' a = kIdx (kept5 h m) (f (orig5 g n a) - 1) + 1 := rfl
    have hle_q : f (orig5 g n a) ≤ orig5 h m (f' a) := by
      by_contra hlt
      have h1 : kIdx (kept5 h m) (orig5 h m (f' a)) ≤ kIdx (kept5 h m) (f (orig5 g n a) - 1) :=
        kIdx_mono (kept5 h m) (by omega)
      omega
    refine ⟨hle_q, fun r hr1 hr2 => ?_⟩
    by_contra hK
    have h1 := kIdx_lt_of_kept (kept5 h m) (a := f (orig5 g n a) - 1) (b := r) (by omega) hK
    have h2 := kIdx_lt_of_kept (kept5 h m) (a := r) (b := orig5 h m (f' a)) hr2 hPq
    omega
  have hnc_le_of_kle : ∀ i j, 3 ≤ i → i ≤ n → 3 ≤ j → j ≤ m →
      kle (kno g i) (kno h j) → nc W g i ≤ nc W h j := fun i j hi3 hin hj3 hjm hkle => by
    have hnum := (num_le_iff (Bg i hi3 hin) (Bh j hj3 hjm)).mpr hkle
    unfold nc; omega
  -- Helper: `anc` and `gap` together
  have hAncGap : ∀ z a, 2 ≤ z → a ≤ len5 g n → Par (dep5 g n) z a →
      Up (dep5 h m) (f' z) (f' a) ∧
      ∀ r, f' z < r → Up (dep5 h m) r (f' a) → nc5 W g n a ≤ nc5 W h m r := by
    intro z a hz2 han hPar
    obtain ⟨ha3, hpt5a⟩ := Dg.of_par Tg hz2 han hPar
    obtain ⟨hle_a, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ a) han
    obtain ⟨hle_z, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ z) (by have := hPar.1; omega)
    have hia3 := orig5_ge_three (g := g) (n := n) ha3 han
    have hpt_lt := pt_lt (Tg.good (orig5 g n a) (by omega) (by omega)) (by omega)
    have hPpt : kept5 g n (pt g (orig5 g n a)) := fun hD =>
      noDropChild_of_lw Tg hD (orig5 g n a) hpt_lt hle_a rfl
    have hpt1 : 1 ≤ pt g (orig5 g n a) := by
      have L := Tg.good (orig5 g n a) (by omega) (by omega)
      cases hg : g (orig5 g n a) with
      | B => have := (law_B hg).mp L; omega
      | R => rw [pt_R hg]; omega
      | N _ => rw [pt_N hg]; have := (law_N hg).mp L; omega
      | K _ => rw [pt_K hg]; have := (law_K hg).mp L; omega
      | F _ => rw [pt_F hg]; have := (law_F hg).mp L; omega
      | S _ _ => rw [pt_S hg]; have := (law_S hg).mp L; omega
      | V => rw [pt_V hg]; omega
    have hptEq : pt g (orig5 g n a) = orig5 g n z := by
      have := congrArg (orig5 g n) hpt5a
      unfold pt5 at this
      rwa [orig5_kIdx hpt1 hPpt] at this
    obtain ⟨hp2, hplt, k, hk1, hk2, hk3, hk4⟩ := M.ref (orig5 g n a) (by omega) hia3
    rw [hptEq] at hk3
    -- `f (orig5 g n z)` has a child in `h`, hence is kept!
    have hPfz : kept5 h m (f (orig5 g n z)) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply'] at hk3
      have hchild_le : (pt h)^[k'] (f (orig5 g n a)) ≤ m := by
        have hstep : ∀ j, j ≤ k' → (pt h)^[j] (f (orig5 g n a)) ≤ m := by
          intro j
          induction j with
          | zero => intro _; exact M.le (orig5 g n a) (by omega) (by omega)
          | succ j ih =>
            intro hle
            rw [Function.iterate_succ_apply']
            have hprev := ih (by omega)
            have h3 : 3 ≤ (pt h)^[j] (f (orig5 g n a)) := by
              rcases Nat.eq_zero_or_pos j with rfl | hj1
              · simp; exact hf3_ge (orig5 g n a) hia3 hle_a
              · exact (hk4 j (by omega) hj1).1
            have := pt_lt (Th.good ((pt h)^[j] (f (orig5 g n a))) (by omega) (by omega)) (by omega)
            omega
        exact hstep k' le_rfl
      have hchild_gt : f (orig5 g n z) < (pt h)^[k'] (f (orig5 g n a)) := by
        have h3 : 3 ≤ (pt h)^[k'] (f (orig5 g n a)) := by
          rcases Nat.eq_zero_or_pos k' with rfl | hk'1
          · simp; exact hf3_ge (orig5 g n a) hia3 hle_a
          · exact (hk4 k' (by omega) hk'1).1
        have := pt_lt (Th.good ((pt h)^[k'] (f (orig5 g n a))) (by omega) (by omega)) (by omega)
        omega
      intro hD
      exact noDropChild_of_lw Th hD _ hchild_gt hchild_le hk3
    have hf'z : f' z = kIdx (kept5 h m) (f (orig5 g n z)) :=
      hf'_eq_of_kept z hz2 (by have := hPar.1; omega) hPfz
    -- Every `j`-th iterate for `1 ≤ j ≤ k` is kept, so `(pt5 h m)^[j]` tracks `(pt h)^[j]`
    have hIterKept : ∀ j, 1 ≤ j → j ≤ k →
        kept5 h m ((pt h)^[j] (f (orig5 g n a))) ∧ (pt h)^[j] (f (orig5 g n a)) ≤ m ∧
        2 ≤ (pt h)^[j] (f (orig5 g n a)) := by
      have hle_all : ∀ j, j ≤ k → (pt h)^[j] (f (orig5 g n a)) ≤ m := by
        intro j
        induction j with
        | zero => intro _; exact M.le (orig5 g n a) (by omega) (by omega)
        | succ j ih =>
          intro hjk
          rw [Function.iterate_succ_apply']
          have hprev := ih (by omega)
          have h3 : 3 ≤ (pt h)^[j] (f (orig5 g n a)) := by
            rcases Nat.eq_zero_or_pos j with rfl | hj1
            · simp; exact hf3_ge (orig5 g n a) hia3 hle_a
            · exact (hk4 j (by omega) hj1).1
          have := pt_lt (Th.good ((pt h)^[j] (f (orig5 g n a))) (by omega) (by omega)) (by omega)
          omega
      intro j hj1 hjk
      refine ⟨?_, hle_all j hjk, ?_⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [Function.iterate_succ_apply']
        have h3 : 3 ≤ (pt h)^[j'] (f (orig5 g n a)) := by
          rcases Nat.eq_zero_or_pos j' with rfl | hj'1
          · simp; exact hf3_ge (orig5 g n a) hia3 hle_a
          · exact (hk4 j' (by omega) hj'1).1
        have hprev := hle_all j' (by omega)
        have hlt := pt_lt (Th.good ((pt h)^[j'] (f (orig5 g n a))) (by omega) (by omega)) (by omega)
        intro hD
        exact noDropChild_of_lw Th hD _ hlt hprev rfl
      · rcases hjk.eq_or_lt with rfl | hjlt
        · rw [hk3]
          have hfz2 : 2 ≤ orig5 g n z := by
            rcases hz2.eq_or_lt with rfl | hlt
            · rw [orig5_two]
            · have := orig5_ge_three (g := g) (n := n) (by omega : 3 ≤ z) (by have := hPar.1; omega); omega
          exact hf2_ge (orig5 g n z) hfz2 hle_z
        · have := (hk4 j hjlt hj1).1; omega
    have hPt5Iter : ∀ start, kept5 h m start → start ≤ m →
        ∀ j, (∀ t < j, kept5 h m ((pt h)^[t] start) ∧ (pt h)^[t] start ≤ m ∧ 1 ≤ (pt h)^[t] start) →
        (pt5 h m)^[j] (kIdx (kept5 h m) start) = kIdx (kept5 h m) ((pt h)^[j] start) := by
      intro start _ _ j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hall
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (fun t ht => hall t (by omega))]
        have ⟨hKj, _, hposj⟩ := hall j (by omega)
        unfold pt5 orig5
        rw [kOrig_kIdx hposj hKj]
    -- Split on whether `f (orig5 g n a)` is kept or dropped
    by_cases hPfa : kept5 h m (f (orig5 g n a))
    · have hf'a : f' a = kIdx (kept5 h m) (f (orig5 g n a)) := hf'_eq_of_kept a (by omega) han hPfa
      have hIterEq : ∀ j, j ≤ k →
          (pt5 h m)^[j] (f' a) = kIdx (kept5 h m) ((pt h)^[j] (f (orig5 g n a))) := fun j hjk => by
        rw [hf'a]
        exact hPt5Iter (f (orig5 g n a)) hPfa (M.le (orig5 g n a) (by omega) (by omega)) j fun t ht => by
          rcases Nat.eq_zero_or_pos t with rfl | ht1
          · simp only [Function.iterate_zero_apply]
            exact ⟨hPfa, M.le (orig5 g n a) (by omega) (by omega), by have := hf3_ge (orig5 g n a) hia3 hle_a; omega⟩
          · obtain ⟨h1, h2, h3⟩ := hIterKept t ht1 (by omega)
            exact ⟨h1, h2, by omega⟩
      have hChnEnd : (pt5 h m)^[k] (f' a) = f' z := by rw [hIterEq k le_rfl, hk3, hf'z]
      have hMid3 : ∀ j < k, 1 ≤ j → 3 ≤ (pt5 h m)^[j] (f' a) := fun j hjk hj1 => by
        rw [hIterEq j (by omega)]
        have h3 := (hk4 j hjk hj1).1
        have hK := (hIterKept j hj1 (by omega)).1
        have := kIdx_lt_of_kept (kept5 h m) (a := 2) (b := (pt h)^[j] (f (orig5 g n a))) (by omega) hK
        omega
      have hf'a3 : 3 ≤ f' a := by
        rw [hf'a]
        have := kIdx_lt_of_kept (kept5 h m) (a := 2) (b := f (orig5 g n a))
          (by have := hf3_ge (orig5 g n a) hia3 hle_a; omega) hPfa
        omega
      obtain ⟨hUp, hGap⟩ := Dh.chn_up Th k (f' a) hk2 hf'a3 (hf'_le a (by omega) han) hChnEnd hMid3
      refine ⟨hUp, fun r hr1 hr2 => ?_⟩
      obtain ⟨j, hjk, hj1, rfl⟩ := hGap r hr1 hr2
      rw [hIterEq j (by omega)]
      have ⟨hKj, hlej, _⟩ := hIterKept j hj1 (by omega)
      have h3j := (hk4 j hjk hj1).1
      unfold nc5
      have horig : orig5 h m (kIdx (kept5 h m) ((pt h)^[j] (f (orig5 g n a)))) = (pt h)^[j] (f (orig5 g n a)) :=
        kOrig_kIdx (by omega) hKj
      rw [horig]
      exact hnc_le_of_kle (orig5 g n a) _ hia3 hle_a h3j hlej (hk4 j hjk hj1).2
    · -- `f (orig5 g n a)` is dropped!
      have hDr : isDrop5 h m (f (orig5 g n a)) := Classical.not_not.mp hPfa
      obtain ⟨hqle, hqidx, hPq, _⟩ := orig5_spec (g := h) (n := m) (hf'pos a) (hf'_le a (by omega) han)
      have hfa_lt_q : f (orig5 g n a) < orig5 h m (f' a) := by
        have ⟨hle_q, _⟩ := hOrigF' a (by omega) han
        rcases hle_q.eq_or_lt with heq | hlt
        · exact absurd (heq ▸ hPq) hPfa
        · exact hlt
      have ⟨hge3, _, hUpQ, hGapQ⟩ := drop5_nextKept_up (W := W) Th Dh (hf3_ge (orig5 g n a) hia3 hle_a)
        hfa_lt_q hqle (hOrigF' a (by omega) han).2 hPq
      rw [hqidx] at hUpQ hGapQ
      have hnc_a_le1 : nc W g (orig5 g n a) ≤ 1 := by
        have hkl := M.kind (orig5 g n a) (by omega) hia3
        have h1 := hnc_le_of_kle (orig5 g n a) (f (orig5 g n a)) hia3 hle_a
          (hf3_ge (orig5 g n a) hia3 hle_a) (M.le (orig5 g n a) (by omega) (by omega)) hkl
        obtain ⟨_, _, u, _, hNx, _, _⟩ := hDr
        have hnc1 : nc W h (f (orig5 g n a)) = 1 := by unfold nc num; rw [hNx]; simp
        omega
      -- Now connect `f' z` to `kIdx (kept5 h m) (pt h (f (orig5 g n a)))`
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply] at hk3
      rcases Nat.eq_zero_or_pos k' with rfl | hk'1
      · -- `pt h (f (orig5 g n a)) = f (orig5 g n z)` directly!
        simp only [Function.iterate_zero_apply] at hk3
        rw [hk3, ← hf'z] at hUpQ hGapQ
        exact ⟨hUpQ, fun r hr1 hr2 => hnc_a_le1.trans (hGapQ r hr1 hr2)⟩
      · -- `pt h (f (orig5 g n a))` has a `pt h`-chain of length `k' ≥ 1` to `f (orig5 g n z)`
        have hPpt1 : kept5 h m (pt h (f (orig5 g n a))) := (hIterKept 1 le_rfl (by omega)).1
        have hpt1_le : pt h (f (orig5 g n a)) ≤ m := (hIterKept 1 le_rfl (by omega)).2.1
        have hpt1_3 : 3 ≤ pt h (f (orig5 g n a)) := by
          have := (hk4 1 (by omega) le_rfl).1; simpa using this
        have hIterEq : ∀ j, j ≤ k' →
            (pt5 h m)^[j] (kIdx (kept5 h m) (pt h (f (orig5 g n a)))) =
            kIdx (kept5 h m) ((pt h)^[j] (pt h (f (orig5 g n a)))) := fun j hjk' =>
          hPt5Iter (pt h (f (orig5 g n a))) hPpt1 hpt1_le j fun t ht => by
            have hstep : (pt h)^[t] (pt h (f (orig5 g n a))) = (pt h)^[t + 1] (f (orig5 g n a)) := by
              rw [Function.iterate_succ_apply]
            rw [hstep]
            obtain ⟨h1, h2, h3⟩ := hIterKept (t + 1) (by omega) (by omega)
            exact ⟨h1, h2, by omega⟩
        have hChnEnd : (pt5 h m)^[k'] (kIdx (kept5 h m) (pt h (f (orig5 g n a)))) = f' z := by
          rw [hIterEq k' le_rfl, hk3, hf'z]
        have hMid3 : ∀ j < k', 1 ≤ j → 3 ≤ (pt5 h m)^[j] (kIdx (kept5 h m) (pt h (f (orig5 g n a)))) := by
          intro j hjk' hj1
          rw [hIterEq j (by omega)]
          have hstep : (pt h)^[j] (pt h (f (orig5 g n a))) = (pt h)^[j + 1] (f (orig5 g n a)) := by
            rw [Function.iterate_succ_apply]
          rw [hstep]
          have h3 := (hk4 (j + 1) (by omega) (by omega)).1
          have hK := (hIterKept (j + 1) (by omega) (by omega)).1
          have := kIdx_lt_of_kept (kept5 h m) (a := 2) (b := (pt h)^[j + 1] (f (orig5 g n a))) (by omega) hK
          omega
        have hkpt3 : 3 ≤ kIdx (kept5 h m) (pt h (f (orig5 g n a))) := by
          have := kIdx_lt_of_kept (kept5 h m) (a := 2) (b := pt h (f (orig5 g n a))) (by omega) hPpt1
          omega
        obtain ⟨hUp1, hGap1⟩ := Dh.chn_up Th k' (kIdx (kept5 h m) (pt h (f (orig5 g n a)))) hk'1
          hkpt3 (kIdx_mono (kept5 h m) hpt1_le) hChnEnd hMid3
        refine ⟨Up.trans' hUp1 hUpQ, fun r hr1 hr2 => ?_⟩
        rcases Nat.lt_trichotomy r (kIdx (kept5 h m) (pt h (f (orig5 g n a)))) with hlt | rfl | hgt
        · obtain ⟨j, hjk', hj1, rfl⟩ := hGap1 r hr1 ⟨hlt, fun r' u v => hr2.2 r' u (v.trans hUpQ.1.le)⟩
          rw [hIterEq j (by omega)]
          have hstep : (pt h)^[j] (pt h (f (orig5 g n a))) = (pt h)^[j + 1] (f (orig5 g n a)) := by
            rw [Function.iterate_succ_apply]
          rw [hstep]
          have ⟨hKj, hlej, _⟩ := hIterKept (j + 1) (by omega) (by omega)
          have h3j := (hk4 (j + 1) (by omega) (by omega)).1
          unfold nc5
          have horig : orig5 h m (kIdx (kept5 h m) ((pt h)^[j + 1] (f (orig5 g n a)))) =
              (pt h)^[j + 1] (f (orig5 g n a)) := kOrig_kIdx (by omega) hKj
          rw [horig]
          exact hnc_le_of_kle (orig5 g n a) _ hia3 hle_a h3j hlej (hk4 (j + 1) (by omega) (by omega)).2
        · unfold nc5
          have horig : orig5 h m (kIdx (kept5 h m) (pt h (f (orig5 g n a)))) = pt h (f (orig5 g n a)) :=
            kOrig_kIdx (by omega) hPpt1
          rw [horig]
          have hkl1 := (hk4 1 (by omega) le_rfl).2
          simpa using hnc_le_of_kle (orig5 g n a) _ hia3 hle_a hpt1_3 hpt1_le hkl1
        · exact hnc_a_le1.trans (hGapQ r hgt hr2)
  -- Assemble all 7 fields of `WUMap`
  refine ⟨?_, ?_, hf'_le, ?_, fun z a hz2 han hPar => (hAncGap z a hz2 han hPar).1,
    fun z a hz2 han hPar => (hAncGap z a hz2 han hPar).2, ?_⟩
  · -- `two`
    show kIdx (kept5 h m) (f (orig5 g n 2) - 1) + 1 = 2
    rw [orig5_two, M.two]; simp [h12h.1]
  · -- `wmono`
    intro i j hi2 hij hjn
    show kIdx (kept5 h m) (f (orig5 g n i) - 1) + 1 ≤ kIdx (kept5 h m) (f (orig5 g n j) - 1) + 1
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hlt_o := orig5_strictMono (g := g) (n := n) (by omega : 1 ≤ i) hlt hjn
      obtain ⟨hlej, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ j) hjn
      have hi_o2 : 2 ≤ orig5 g n i := by
        rcases hi2.eq_or_lt with rfl | hlt2
        · rw [orig5_two]
        · have := orig5_ge_three (g := g) (n := n) (by omega : 3 ≤ i) (by omega); omega
      have hfm := M.mono (orig5 g n j) (by omega) (orig5 g n i) hlt_o hi_o2
      have := kIdx_mono (kept5 h m) (a := f (orig5 g n i) - 1) (b := f (orig5 g n j) - 1) (by omega)
      omega
  · -- `num`
    intro a ha3 han
    change nc5 W g n a ≤ nc5 W h m (f' a)
    obtain ⟨hle, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ a) han
    have hia3 := orig5_ge_three (g := g) (n := n) ha3 han
    by_cases hPfa : kept5 h m (f (orig5 g n a))
    · rw [hf'_eq_of_kept a (by omega) han hPfa]
      unfold nc5
      have horig : orig5 h m (kIdx (kept5 h m) (f (orig5 g n a))) = f (orig5 g n a) :=
        orig5_kIdx (by have := hf3_ge (orig5 g n a) hia3 hle; omega) hPfa
      rw [horig]
      exact hnc_le_of_kle (orig5 g n a) (f (orig5 g n a)) hia3 hle
        (hf3_ge (orig5 g n a) hia3 hle) (M.le (orig5 g n a) (by omega) (by omega))
        (M.kind (orig5 g n a) (by omega) hia3)
    · have hDr : isDrop5 h m (f (orig5 g n a)) := Classical.not_not.mp hPfa
      have hnc_a_le1 : nc W g (orig5 g n a) ≤ 1 := by
        have h1 := hnc_le_of_kle (orig5 g n a) (f (orig5 g n a)) hia3 hle
          (hf3_ge (orig5 g n a) hia3 hle) (M.le (orig5 g n a) (by omega) (by omega))
          (M.kind (orig5 g n a) (by omega) hia3)
        obtain ⟨_, _, u, _, hNx, _, _⟩ := hDr
        have hnc1 : nc W h (f (orig5 g n a)) = 1 := by unfold nc num; rw [hNx]; simp
        omega
      obtain ⟨hqle, _, hPq, _⟩ := orig5_spec (g := h) (n := m) (hf'pos a) (hf'_le a (by omega) han)
      have hlt_q : f (orig5 g n a) < orig5 h m (f' a) := by
        have ⟨hle_q, _⟩ := hOrigF' a (by omega) han
        rcases hle_q.eq_or_lt with heq | hlt
        · exact absurd (heq ▸ hPq) hPfa
        · exact hlt
      obtain ⟨hge3, _, _, _⟩ := drop5_nextKept_up (W := W) Th Dh (hf3_ge (orig5 g n a) hia3 hle)
        hlt_q hqle (hOrigF' a (by omega) han).2 hPq
      have hnc_q_ge1 : 1 ≤ nc W h (orig5 h m (f' a)) := by
        have hq3 : 3 ≤ orig5 h m (f' a) := by
          have := hf3_ge (orig5 g n a) hia3 hle; omega
        have L := Th.good (orig5 h m (f' a)) (by omega) (by omega)
        unfold nc num
        cases hq : h (orig5 h m (f' a)) with
        | B => have := (law_B hq).mp L; omega
        | R => rw [pt_R hq] at hge3; omega
        | N _ => simp
        | K _ => simp
        | F _ => simp
        | S _ _ => simp
        | V => simp
      exact hnc_a_le1.trans hnc_q_ge1
  · -- `col`
    intro a ha2 han hcol
    change f' a = f' (a + 1) at hcol
    obtain ⟨hle1, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ a) (by omega)
    obtain ⟨hle2, _, _, _⟩ := orig5_spec (g := g) (n := n) (by omega : 1 ≤ a + 1) (by omega)
    have hlt_o := orig5_strictMono (g := g) (n := n) (by omega : 1 ≤ a) (by omega : a < a + 1) (by omega)
    have ha_o2 : 2 ≤ orig5 g n a := by
      rcases ha2.eq_or_lt with rfl | hlt
      · rw [orig5_two]
      · have := orig5_ge_three (g := g) (n := n) (by omega : 3 ≤ a) (by omega); omega
    have hfx_lt : f (orig5 g n a) < f (orig5 g n (a + 1)) :=
      M.mono (orig5 g n (a + 1)) (by omega) (orig5 g n a) hlt_o ha_o2
    -- `f (orig5 g n a)` MUST be dropped (otherwise `f' a < f' (a + 1)`)
    have hDr : isDrop5 h m (f (orig5 g n a)) := by
      by_contra hK
      have h1 := kIdx_lt_of_kept (kept5 h m) (a := f (orig5 g n a) - 1) (b := f (orig5 g n a))
        (by have := hf2_ge (orig5 g n a) ha_o2 hle1; omega) hK
      have h2 := kIdx_mono (kept5 h m) (a := f (orig5 g n a)) (b := f (orig5 g n (a + 1)) - 1) (by omega)
      change kIdx (kept5 h m) (f (orig5 g n a) - 1) + 1 =
        kIdx (kept5 h m) (f (orig5 g n (a + 1)) - 1) + 1 at hcol
      omega
    have ha3 : 3 ≤ a := by
      by_contra h
      obtain rfl : a = 2 := by omega
      rw [orig5_two, M.two] at hDr
      exact hbh.2.1 hDr
    have hLeaf : dep5 g n (a + 1) ≤ dep5 g n a := by
      by_contra hlt
      have ho1 := (Dg.gr Tg).one a (by omega) (by omega)
      have hP1 : Par (dep5 g n) a (a + 1) := ⟨by omega, by omega, fun r u v => by
        have hr : r = a + 1 := by omega
        rw [hr]; omega⟩
      have hA := (hAncGap a (a + 1) (by omega) (by omega) hP1).1
      have := hA.1
      omega
    refine ⟨ha3, hLeaf, ?_⟩
    have hia3 := orig5_ge_three (g := g) (n := n) ha3 (by omega)
    have hnc_a_le1 : nc W g (orig5 g n a) ≤ 1 := by
      have h1 := hnc_le_of_kle (orig5 g n a) (f (orig5 g n a)) hia3 hle1
        (hf3_ge (orig5 g n a) hia3 hle1) (M.le (orig5 g n a) (by omega) (by omega))
        (M.kind (orig5 g n a) (by omega) hia3)
      obtain ⟨_, _, u, _, hNx, _, _⟩ := hDr
      have hnc1 : nc W h (f (orig5 g n a)) = 1 := by unfold nc num; rw [hNx]; simp
      omega
    obtain ⟨hqle, hqidx, hPq, _⟩ := orig5_spec (g := h) (n := m) (hf'pos a) (hf'_le a (by omega) (by omega))
    have hlt_q : f (orig5 g n a) < orig5 h m (f' a) := by
      have ⟨hle_q, _⟩ := hOrigF' a (by omega) (by omega)
      rcases hle_q.eq_or_lt with heq | hlt
      · exact absurd hDr (heq ▸ hPq)
      · exact hlt
    -- Helper for Disjunct 3 whenever `pt h (f (orig5 g n a)) < pt h (orig5 h m (f' a))`
    have hDisj3 : pt h (f (orig5 g n a)) < pt h (orig5 h m (f' a)) →
        ∀ w v, 2 ≤ w → 2 ≤ v → Par (dep5 g n) w a → Par (dep5 h m) v (f' a) → f' w < v := by
      intro hpt_lt_q w v hw2 hv2 hPw hPv
      obtain ⟨_, hpt5a⟩ := Dg.of_par Tg hw2 (by omega) hPw
      obtain ⟨_, hpt5q⟩ := Dh.of_par Th hv2 (hf'_le a (by omega) (by omega)) hPv
      have hptg_lt := pt_lt (Tg.good (orig5 g n a) (by omega) (by omega)) (by omega)
      have hPptg : kept5 g n (pt g (orig5 g n a)) := fun hD =>
        noDropChild_of_lw Tg hD (orig5 g n a) hptg_lt hle1 rfl
      have hptg1 : 1 ≤ pt g (orig5 g n a) := by
        have L := Tg.good (orig5 g n a) (by omega) (by omega)
        cases hg : g (orig5 g n a) with
        | B => have := (law_B hg).mp L; omega
        | R => rw [pt_R hg]; omega
        | N _ => rw [pt_N hg]; have := (law_N hg).mp L; omega
        | K _ => rw [pt_K hg]; have := (law_K hg).mp L; omega
        | F _ => rw [pt_F hg]; have := (law_F hg).mp L; omega
        | S _ _ => rw [pt_S hg]; have := (law_S hg).mp L; omega
        | V => rw [pt_V hg]; omega
      have hptgEq : pt g (orig5 g n a) = orig5 g n w := by
        have := congrArg (kOrig (kept5 g n)) hpt5a; unfold pt5 at this
        rwa [kOrig_kIdx hptg1 hPptg] at this
      have hpth_lt := pt_lt (Th.good (orig5 h m (f' a)) (by omega) (by omega)) (by omega)
      have hPpth : kept5 h m (pt h (orig5 h m (f' a))) := fun hD =>
        noDropChild_of_lw Th hD (orig5 h m (f' a)) hpth_lt hqle rfl
      -- `f (orig5 g n w) = (pt h)^[k] (f (orig5 g n a)) ≤ pt h (f (orig5 g n a))`
      obtain ⟨_, _, k, _, hk2, hk3, hk4⟩ := M.ref (orig5 g n a) (by omega) hia3
      rw [hptgEq] at hk3
      have hfw_le : f (orig5 g n w) ≤ pt h (f (orig5 g n a)) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Function.iterate_succ_apply] at hk3
        have hdecr : ∀ j, j ≤ k' → (pt h)^[j] (pt h (f (orig5 g n a))) ≤ pt h (f (orig5 g n a)) := by
          intro j
          induction j with
          | zero => intro _; exact le_rfl
          | succ j ih =>
            intro hjk'
            rw [Function.iterate_succ_apply']
            have hprev := ih (by omega)
            have hstep : (pt h)^[j] (pt h (f (orig5 g n a))) = (pt h)^[j + 1] (f (orig5 g n a)) := by
              rw [Function.iterate_succ_apply]
            have h3 : 3 ≤ (pt h)^[j] (pt h (f (orig5 g n a))) := by
              rw [hstep]; exact (hk4 (j + 1) (by omega) (by omega)).1
            have hle_m : (pt h)^[j] (pt h (f (orig5 g n a))) ≤ m := by
              have h3f := hf3_ge (orig5 g n a) hia3 hle1
              have h2 := M.le (orig5 g n a) (by omega) (by omega)
              have h1 := pt_lt (Th.good (f (orig5 g n a)) (by omega) (by omega)) (by omega)
              omega
            have := pt_lt (Th.good ((pt h)^[j] (pt h (f (orig5 g n a)))) (by omega) (by omega)) (by omega)
            omega
        rw [← hk3]; exact hdecr k' le_rfl
      have hPfw : kept5 h m (f (orig5 g n w)) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Function.iterate_succ_apply'] at hk3
        have h3 : 3 ≤ (pt h)^[k'] (f (orig5 g n a)) := by
          rcases Nat.eq_zero_or_pos k' with rfl | hk'1
          · simp; exact hf3_ge (orig5 g n a) hia3 hle1
          · exact (hk4 k' (by omega) hk'1).1
        have hle_c : (pt h)^[k'] (f (orig5 g n a)) ≤ m := by
          have hiter : ∀ j, j ≤ k' → (pt h)^[j] (f (orig5 g n a)) ≤ m := by
            intro j; induction j with
            | zero => intro _; exact M.le (orig5 g n a) (by omega) (by omega)
            | succ j ih =>
              intro hj; rw [Function.iterate_succ_apply']
              have hp := ih (by omega)
              have h3j : 3 ≤ (pt h)^[j] (f (orig5 g n a)) := by
                rcases Nat.eq_zero_or_pos j with rfl | hj1
                · simp; exact hf3_ge (orig5 g n a) hia3 hle1
                · exact (hk4 j (by omega) hj1).1
              have := pt_lt (Th.good ((pt h)^[j] (f (orig5 g n a))) (by omega) (by omega)) (by omega); omega
          exact hiter k' le_rfl
        have hlt_c := pt_lt (Th.good ((pt h)^[k'] (f (orig5 g n a))) (by omega) (by omega)) (by omega)
        intro hD; exact noDropChild_of_lw Th hD _ (by omega) hle_c hk3
      rw [hf'_eq_of_kept w hw2 (by have := hPw.1; omega) hPfw, ← hpt5q]
      unfold pt5
      exact kIdx_lt_of_kept (kept5 h m) (by omega) hPpth
    -- Split on `orig5 h m (f' a) = f (orig5 g n a) + 1` vs `>`
    rcases (show f (orig5 g n a) + 1 ≤ orig5 h m (f' a) by omega).eq_or_lt with hEq1 | hGt1
    · obtain ⟨_, _, u, y, hNx, hKu, hcl⟩ := hDr
      rcases hcl with hF | ⟨hC2a, _⟩ | ⟨hN2, hm2', hCh⟩
      · -- Clause 1: `h (q) = F u`, so `nc5 (f' a) = W + 2 > 1 ≥ nc5 a`
        left
        unfold nc5
        rw [← hEq1]
        have hncF : nc W h (f (orig5 g n a) + 1) = W + 2 := by unfold nc num; rw [hF]; simp
        omega
      · -- Clause 2: `pt h (f (orig5 g n a)) < pt h q`
        right; right
        apply hDisj3
        rw [pt_N hNx, ← hEq1]; exact hC2a
      · -- Clause 3: `h q = N u` and `pt h (q + 1) = q`, so `q + 1` is kept and deeper!
        right; left
        have hPq1 : kept5 h m (f (orig5 g n a) + 2) := fun hD2 => by
          obtain ⟨_, _, u', y', hN', hK', _⟩ := hD2
          have hu' : u' = f (orig5 g n a) + 1 := by rw [← pt_N hN', hCh]
          rw [hu', hN2] at hK'; cases hK'
        have hIdx1 : kIdx (kept5 h m) (f (orig5 g n a) + 2) = f' a + 1 := by
          have hsub : f (orig5 g n a) + 2 = (orig5 h m (f' a)) + 1 := by omega
          rw [hsub, kIdx_succ, if_pos (by rwa [← hsub]), hqidx]
        have hf'a1_le : f' a + 1 ≤ len5 h m := by
          rw [← hIdx1]; exact kIdx_mono (kept5 h m) hm2'
        refine ⟨hf'a1_le, ?_⟩
        have horig1 : orig5 h m (f' a + 1) = f (orig5 g n a) + 2 := by
          rw [← hIdx1]; exact orig5_kIdx (by omega) hPq1
        have hpt5_1 : pt5 h m (f' a + 1) = f' a := by
          unfold pt5; rw [horig1, hCh, hEq1, hqidx]
        have hf'a_ge2 : 2 ≤ f' a := by
          have h3f := hf3_ge (orig5 g n a) hia3 hle1
          have h2le : kIdx (kept5 h m) 2 ≤ kIdx (kept5 h m) (f (orig5 g n a) - 1) :=
            kIdx_mono (kept5 h m) (by omega)
          have h2eq := h12h.2.1
          dsimp only [f']; omega
        have hdep1 := Dh.dep Th (by omega : 3 ≤ f' a + 1) hf'a1_le
        rw [hpt5_1] at hdep1
        change dep5 h m (f' a) < dep5 h m (f' a + 1)
        omega
    · -- `orig5 h m (f' a) > f (orig5 g n a) + 1`: `f (orig5 g n a) + 1` is also dropped!
      right; right
      apply hDisj3
      have hDr1 : isDrop5 h m (f (orig5 g n a) + 1) :=
        (hOrigF' a (by omega) (by omega)).2 (f (orig5 g n a) + 1) (by omega) hGt1
      have hNoCh1 := noDropChild_of_lw Th hDr1
      obtain ⟨_, _, u, y, hNx, hKu, hcl⟩ := hDr
      obtain ⟨_, _, u1, y1, hNx1, _, _⟩ := hDr1
      have hu_lt_u1 : u < pt h (f (orig5 g n a) + 1) := by
        rcases hcl with hF | ⟨hC2a, _⟩ | ⟨_, hm2', hCh⟩
        · rw [hF] at hNx1; cases hNx1
        · exact hC2a
        · exact absurd hCh (hNoCh1 (f (orig5 g n a) + 2) (by omega) hm2')
      have ⟨_, hge_q, _, _⟩ := drop5_nextKept_up (W := W) Th Dh (by have := hf3_ge (orig5 g n a) hia3 hle1; omega)
        hGt1 hqle (fun r hr1 hr2 => (hOrigF' a (by omega) (by omega)).2 r (by omega) hr2) hPq
      rw [pt_N hNx]; omega

/-! ## 5. Conditional closure of `LiftOrd` from the remaining `red5` invariants -/

/-- The four remaining `red5` invariants on `InCh` tapes that suffice to close `LiftOrd`.
Note that `NoDropChild`, `Rt`, and the `ZFAIL`-bypassing `upMap_to_wumap` + `WUMap.not_lx`
are all already proved unconditionally in Sections 2–4 above. -/
structure Red5Laws : Prop where
  dp : ∀ g n, InCh (Shape.tape g n) → Dp5 g n
  sl : ∀ W g n, InCh (Shape.tape g n) → Shape.Bd W g n → SL (dep5 g n) (nc5 W g n) (len5 g n)
  su : ∀ W g n, InCh (Shape.tape g n) → Shape.Bd W g n → SU (dep5 g n) (nc5 W g n) (len5 g n)
  dl_lx : ∀ W g n h m,
    InCh (Shape.tape g n) → InCh (Shape.tape h m) →
    Shape.Bd W g n → Shape.Bd W h m →
    Dl (Shape.tape h m) (Shape.tape g n) →
    Lx (dep5 h m) (nc5 W h m) (len5 h m) (dep5 g n) (nc5 W g n) (len5 g n) ∨
      Shape.VStep (Shape.tape g n) (Shape.tape h m)

private theorem exists_bd (g : ℕ → Kd) (n : ℕ) : ∃ W, Shape.Bd W g n := by
  induction n with
  | zero => exact ⟨0, fun i hi3 hin _ => by omega⟩
  | succ n ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨max W (kno g (n + 1)).2, fun i hi3 hin h0 => ?_⟩
    rcases Nat.le_or_eq_of_le_succ hin with hle | rfl
    · exact (hW i hi3 hle h0).trans (by omega)
    · simp only [Nat.succ_eq_add_one]; omega

/-- **Conditional closure of `LiftOrd`**: `Red5Laws` implies full `LiftOrd` on all chain cones. -/
theorem liftOrd_of_red5_laws (L : Red5Laws) : LiftOrd := by
  intro P Q hP hQ M D
  obtain ⟨ip, wp⟩ := hP
  obtain ⟨iq, wq⟩ := hQ
  obtain ⟨g, n, rfl, Tg⟩ := Shape.cone_lw wp
  obtain ⟨h, m, rfl, Th⟩ := Shape.cone_lw wq
  have hn2 : 2 ≤ n := by
    have := ((rootAt epsilon_jump ip).1.reached wp).valid.base_len
    rwa [Shape.tape_length] at this
  have hm2 : 2 ≤ m := by
    have := ((rootAt epsilon_jump iq).1.reached wq).valid.base_len
    rwa [Shape.tape_length] at this
  obtain ⟨Wg, hBg⟩ := exists_bd g n
  obtain ⟨Wh, hBh⟩ := exists_bd h m
  let W := max Wg Wh
  have Bg : Shape.Bd W g n := fun i a b c => (hBg i a b c).trans (by omega)
  have Bh : Shape.Bd W h m := fun i a b c => (hBh i a b c).trans (by omega)
  rcases L.dl_lx W g n h m ⟨ip, wp⟩ ⟨iq, wq⟩ Bg Bh D with hLx | hVStep
  · exfalso
    obtain ⟨f, hf⟩ := M
    have hfRaw : UpMap g n h m f := by
      have hkd_g : ∀ i, 3 ≤ i → i ≤ n → kno (kdAt (Shape.tape g n)) i = kno g i ∧
          pt (kdAt (Shape.tape g n)) i = pt g i := fun i a b =>
        ⟨kno_kd Tg.good (by omega) b, pt_congr (kdAt_tape Tg.good (by omega) b)⟩
      have hkd_h : ∀ i, 3 ≤ i → i ≤ m → kno (kdAt (Shape.tape h m)) i = kno h i ∧
          pt (kdAt (Shape.tape h m)) i = pt h i := fun i a b =>
        ⟨kno_kd Th.good (by omega) b, pt_congr (kdAt_tape Th.good (by omega) b)⟩
      rw [Shape.tape_length, Shape.tape_length] at hf
      have hf3 : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i a b => by
        have := hf.mono i (by omega) 2 (by omega) le_rfl; rw [hf.two] at this; omega
      refine ⟨hf.two, hf.mono, hf.le, fun i a b => ?_, fun i a b => ?_⟩
      · have := hf.kind i a b
        rwa [(hkd_g i b (by omega)).1, (hkd_h (f i) (hf3 i b (by omega)) (hf.le i a (by omega))).1] at this
      · obtain ⟨p1, p2, k, k1, k2, k3, k4⟩ := hf.ref i a b
        rw [(hkd_g i b (by omega)).2] at p1 p2 k3
        rw [(hkd_g i b (by omega)).1] at k4
        have hit : ∀ j ≤ k, (pt h)^[j] (f i) = (pt (kdAt (Shape.tape h m)))^[j] (f i) ∧
            (pt (kdAt (Shape.tape h m)))^[j] (f i) ≤ m := by
          intro j
          induction j with
          | zero => intro _; exact ⟨rfl, hf.le i a (by omega)⟩
          | succ j ih =>
            intro hjk
            obtain ⟨heq, hle⟩ := ih (by omega)
            have h3j : 3 ≤ (pt (kdAt (Shape.tape h m)))^[j] (f i) := by
              rcases Nat.eq_zero_or_pos j with rfl | hj1
              · simp; exact hf3 i b (by omega)
              · exact (k4 j (by omega) hj1).1
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq,
              (hkd_h _ h3j hle).2]
            exact ⟨rfl, by have := pt_lt (Th.good ((pt (kdAt (Shape.tape h m)))^[j] (f i)) (by omega) (by omega)) (by omega); omega⟩
        refine ⟨p1, p2, k, k1, k2, (hit k le_rfl).1.trans k3, fun j u v => ?_⟩
        obtain ⟨heq, hle⟩ := hit j (by omega)
        have ⟨h3j, hklej⟩ := k4 j u v
        rw [heq]
        exact ⟨h3j, by rwa [(hkd_h _ h3j hle).1] at hklej⟩
    have Dg := L.dp g n ⟨ip, wp⟩
    have Dh := L.dp h m ⟨iq, wq⟩
    have hWM := upMap_to_wumap (W := W) Tg Th Dg Dh Bg Bh hn2 hm2 hfRaw
    exact hWM.not_lx (Dg.gr Tg) (Dh.gr Th) (L.sl W h m ⟨iq, wq⟩ Bh) (L.su W h m ⟨iq, wq⟩ Bh)
      (rt_red5_of_good Tg Dg) (rt_red5_of_good Th Dh)
      ((dep5_two Tg.good hn2).trans (dep5_two Th.good hm2).symm) (len5_ge_two h hm2) hLx
  · exact hVStep

end Red5

end LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2

#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.inCh_noVInit
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.liftOrd_of_prefix
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.noDropChild_of_lw
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.WUMap.not_lx
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.rt_red5_of_good
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.upMap_to_wumap
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2.liftOrd_of_red5_laws
