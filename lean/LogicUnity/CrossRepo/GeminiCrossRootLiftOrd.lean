import LogicUnity.CrossRepo.RoadCrossRootOpsHighOrd

/-!
# CROSS-ROOT (Item #19): Structural Reduction, `Lw` Insufficiency, and `red5` Analysis for `LiftOrd`

This module studies `LiftOrd` (`LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.LiftOrd`):
`∀ P Q : Pat, InCh P → InCh Q → LiftEmb P Q → Dl Q P → Shape.VStep P Q`.

Main Lean-checked results:
1. `inCh_take`: `InCh` is closed under prefixes of length `≥ 2`.
2. `liftOrd_of_prefix_noVInit`: For tapes `P` with no interior `V` row (`NoVInit P`),
   `LiftOrd` reduces to pairs `(P, Q)` whose first difference in `Dl Q P` occurs at the
   final row `P.length` (`P = X a`, `DlAtEnd Q P`).
3. `lw_not_sufficient_for_liftOrd`: Concrete pair `(pFake, qReal)` showing that `Shape.Lw`
   alone cannot prove `LiftOrd`: `Shape.Lw gFake 10`, `InCh qReal`, `LiftEmb pFake qReal`,
   `Dl qReal pFake`, `¬ Shape.VStep pFake qReal`, and `¬ InCh pFake`.
4. `upMap_id_prefix_chain`: When `f` is the identity on `[2, k-1]` for `DlAtEnd Q P`
   (with `Q ∈ InCh`), `f k > k`, `pt P k < k`, and `Chn (kno P k) Q (pt P k) (f k)` holds—
   showing why any `f = id`-prefix counterexample forces a sibling/preorder violation in `Q`.
5. `isDrop5`: Exact Lean predicate for the `red5` opening-`N^` reduction (extending `op.cpp`
   with the third drop clause `N u` followed by `N u` with a child), verified on `rootKd`
   (`n = 11, 13`).
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootLiftOrd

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

/-! ## 1. Prefix closure of `InCh` and the `P = X a` reduction -/

/-- Every prefix of length `≥ 2` of a tape in `InCh` is reached from it and lies in `InCh`. -/
theorem inCh_take {P : Pat} {k : ℕ} (hP : InCh P) (k2 : 2 ≤ k) (kP : k ≤ P.length) :
    Reaches P (P.take k) ∧ InCh (P.take k) := by
  obtain ⟨i, w⟩ := hP
  have hReach : Reaches P (P.take k) :=
    reach_pre ((rootAt epsilon_jump i).1.reached w) (List.take_prefix k P) (by rw [List.length_take]; omega)
  exact ⟨hReach, i, w.trans hReach⟩

/-- `kdAt` of a prefix `P.take k` agrees with `kdAt P` on all indices `i ≤ k`. -/
theorem kdAt_take {P : Pat} {k i : ℕ} (hi : i ≤ k) :
    kdAt (P.take k) i = kdAt P i := by
  unfold Shape.kdAt Shape.rd
  by_cases h2 : i ≤ 2
  · rw [if_pos h2, if_pos h2]
  · rw [if_neg h2, if_neg h2]
    have hlt : i - 1 < k := by omega
    have hget : (P.take k).getD (i - 1) ([], 0) = P.getD (i - 1) ([], 0) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
    rw [hget]

/-- `tape g n` truncated to `k ≤ n` is `tape g k`. -/
theorem tape_take {g : ℕ → Kd} {n k : ℕ} (kn : k ≤ n) :
    (Shape.tape g n).take k = Shape.tape g k := by
  unfold Shape.tape
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le kn
  rw [List.range_add, List.map_append, List.take_left' (by simp)]

/-- `Dl` where the first difference is specifically at the final row `P.length` (`P = X a`). -/
def DlAtEnd (Q P : Pat) : Prop :=
  3 ≤ P.length ∧
  (∀ i < P.length, kdAt Q i = kdAt P i) ∧
  (Q.length < P.length ∨
    P.length ≤ Q.length ∧
      (dep (kdAt Q) P.length < dep (kdAt P) P.length ∨
        dep (kdAt Q) P.length = dep (kdAt P) P.length ∧
          ¬ kle (kno (kdAt P) P.length) (kno (kdAt Q) P.length)))

theorem DlAtEnd.dl {Q P : Pat} (h : DlAtEnd Q P) : Dl Q P :=
  ⟨P.length, h.1, le_rfl, h.2.1, h.2.2⟩

/-- Restricting an `UpMap` to a prefix `P.take k` preserves `UpMap` (hence `LiftEmb`). -/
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
  · intro j hj j' hj' h2
    rw [hTakeLen] at hj
    exact hf.mono j (by rw [Shape.tape_length]; omega) j' hj' h2
  · intro j hj h2
    rw [hTakeLen] at hj
    exact hf.le j (by rw [Shape.tape_length]; omega) h2
  · intro j hj h3
    rw [hTakeLen] at hj
    rw [hKnoEq j (by omega) (by omega)]
    exact hf.kind j (by rw [Shape.tape_length]; omega) h3
  · intro j hj h3
    rw [hTakeLen] at hj
    rw [hPtEq j (by omega) (by omega), hKnoEq j (by omega) (by omega)]
    exact hf.ref j (by rw [Shape.tape_length]; omega) h3

/-- A tape has no interior `V` rows (any `V` row can only be the final row). -/
def NoVInit (P : Pat) : Prop := ∀ k < P.length, 3 ≤ k → kdAt P k ≠ .V

/-- **The `P = X a` Prefix Reduction**: For tapes without interior `V` rows, `LiftOrd`
reduces to its restriction to `DlAtEnd Q P`. -/
theorem liftOrd_of_prefix_noVInit
    (H : ∀ P Q : Pat, InCh P → InCh Q → LiftEmb P Q → DlAtEnd Q P → Shape.VStep P Q)
    {P Q : Pat} (hP : InCh P) (hQ : InCh Q) (hNoV : NoVInit P)
    (M : LiftEmb P Q) (D : Dl Q P) : Shape.VStep P Q := by
  obtain ⟨k, k3, kP, hEq, hDiff⟩ := D
  rcases kP.eq_or_lt with rfl | klt
  · exact H P Q hP hQ M ⟨k3, hEq, hDiff⟩
  · have hPk : InCh (P.take k) := (inCh_take hP (by omega) (by omega)).2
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
      · intro i hi
        rw [hLen] at hi
        rw [kdAt_take (by omega)]
        exact hEq i hi
      · rw [hLen, hDepK, hKnoK]
        exact hDiff
    have hVS := H (P.take k) Q hPk hQ hMk hDlEnd
    have hV : kdAt (P.take k) k = .V := by
      have := hVS.2.2.2.1
      rwa [hLen] at this
    rw [kdAt_take le_rfl] at hV
    exact absurd hV (hNoV k klt k3)

/-! ## 2. `Shape.Lw` alone does NOT imply `LiftOrd` -/

/-- Modified `rootKd` that replaces row 10 (`N 9`) with `F 9`. -/
def gFake (n : ℕ) : Kd := if n = 10 then .F 9 else Shape.rootKd n

/-- The 10-row fake tape `B B R N3 K4 F5 K6 N6 K4 F9`. -/
def pFake : Pat := Shape.tape gFake 10

/-- The 11-row real chain-base tape `B B R N3 K4 F5 K6 N6 K4 N9 F9`. -/
def qReal : Pat := Shape.tape Shape.rootKd 11

theorem qReal_inCh : InCh qReal := (base_high (n := 11) (by omega)).1

theorem gFake_good : Shape.Good gFake 11 := by
  intro i hi1 hi2
  have hcase : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Shape.law_B (g := gFake) (n := 1) (by decide)).mpr (by omega)
  · exact (Shape.law_B (g := gFake) (n := 2) (by decide)).mpr (by omega)
  · exact (Shape.law_R (g := gFake) (n := 3) (by decide)).mpr (by omega)
  · exact (Shape.law_N (g := gFake) (n := 4) (a := 3) (by decide)).mpr
      ⟨by omega, by omega, ⟨by decide, fun b hb => by simp [gFake, Shape.rootKd] at hb,
        fun t z htz => by simp [gFake, Shape.rootKd] at htz, fun r h1 h2 => by omega⟩⟩
  · exact (Shape.law_K (g := gFake) (n := 5) (b := 4) (by decide)).mpr
      ⟨by omega, by omega, by simp [gFake, Shape.rootKd, Shape.Nfs],
        fun r h1 h2 => by omega, fun z hz => by simp [gFake, Shape.rootKd] at hz, fun h => by omega⟩
  · exact (Shape.law_F (g := gFake) (n := 6) (z := 5) (by decide)).mpr
      ⟨by omega, by omega, ⟨4, by decide, fun x => by simp [gFake, Shape.rootKd]⟩, fun r h1 h2 => by omega⟩
  · exact (Shape.law_K (g := gFake) (n := 7) (b := 6) (by decide)).mpr
      ⟨by omega, by omega, by simp [gFake, Shape.rootKd, Shape.Nfs],
        fun r h1 h2 => by omega, fun _ _ => rfl, fun h => by omega⟩
  · exact (Shape.law_N (g := gFake) (n := 8) (a := 6) (by decide)).mpr
      ⟨by omega, by omega, ⟨by decide, fun b hb => by simp [gFake, Shape.rootKd] at hb,
        fun t z htz => by simp [gFake, Shape.rootKd] at htz, fun r h1 h2 => by
          have hr : r = 7 := by omega
          subst hr
          left; decide⟩⟩
  · exact (Shape.law_K (g := gFake) (n := 9) (b := 4) (by decide)).mpr
      ⟨by omega, by omega, by simp [gFake, Shape.rootKd, Shape.Nfs],
        fun r h1 h2 => by
          have hr : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
          rcases hr with rfl | rfl | rfl | rfl <;> decide,
        fun z hz => by simp [gFake, Shape.rootKd] at hz,
        fun _ => by decide⟩
  · exact (Shape.law_F (g := gFake) (n := 10) (z := 9) (by decide)).mpr
      ⟨by omega, by omega, ⟨4, by decide, fun x => by simp [gFake, Shape.rootKd]⟩, fun r h1 h2 => by omega⟩

theorem gFake_jl : Shape.JL gFake 10 := by
  intro i a hi1 hi10 hthru r h1 h2
  have hcase : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [gFake, Shape.rootKd, Shape.thru] at hthru
  · simp [gFake, Shape.rootKd, Shape.thru] at hthru
  · simp [gFake, Shape.rootKd, Shape.thru] at hthru
  · simp [gFake, Shape.rootKd, Shape.thru] at hthru; omega
  · simp [gFake, Shape.rootKd, Shape.thru] at hthru
  · simp [gFake, Shape.rootKd, Shape.thru] at hthru
  · simp [gFake, Shape.rootKd, Shape.thru] at hthru
  · simp [gFake, Shape.rootKd, Shape.thru] at hthru
    subst hthru
    have hr : r = 7 := by omega
    subst hr
    left; decide
  · simp [gFake, Shape.rootKd, Shape.thru] at hthru
  · simp [gFake, Shape.thru] at hthru

theorem gFake_lw : Shape.Lw gFake 10 := ⟨gFake_good, gFake_jl⟩

theorem liftEmb_pFake_qReal : LiftEmb pFake qReal := by
  refine ⟨fun i => if i ≤ 9 then i else 11, ?_⟩
  decide

/-- Any prefix `Shape.tape Shape.rootKd m` with `m ≥ 10` satisfies `Dl _ pFake`. -/
theorem dl_rootKd_pFake {m : ℕ} (hm : 10 ≤ m) : Dl (Shape.tape Shape.rootKd m) pFake := by
  have hG : Shape.Good Shape.rootKd (m + 1) := (Shape.root_lw m).good
  have hDn : Shape.Dn Shape.rootKd m gFake 10 := by
    refine ⟨10, by omega, le_rfl, ?_, .inr ⟨hm, .inr ⟨?_, ?_⟩⟩⟩
    · intro j hj
      unfold gFake
      rw [if_neg (by omega)]
    · have h1 : dep Shape.rootKd 10 = dep Shape.rootKd 9 + 1 := by
        have hpt : pt Shape.rootKd 10 = 9 := by decide
        rw [Shape.dep_succ (by rw [hpt]; omega), hpt]
      have h2 : dep gFake 10 = dep gFake 9 + 1 := by
        have hpt : pt gFake 10 = 9 := by decide
        rw [Shape.dep_succ (by rw [hpt]; omega), hpt]
      rw [h1, h2]
      congr 1
      exact Shape.dep_old (fun j hj => by unfold gFake; rw [if_neg (by omega)]) 9 le_rfl
    · decide
  exact hDn.dl gFake_good hG

theorem dl_qReal_pFake : Dl qReal pFake := dl_rootKd_pFake (by omega)

theorem not_vstep_pFake_qReal : ¬ Shape.VStep pFake qReal := by decide

/-- `pFake` is strictly above every chain base `family epsStep i`, hence `¬ InCh pFake`. -/
theorem not_inCh_pFake : ¬ InCh pFake := by
  intro hP
  obtain ⟨i, wi⟩ := hP
  have hBaseInCh : InCh (family epsStep i) := ⟨i, Reaches.refl _⟩
  have hFam : family epsStep i = Shape.tape Shape.rootKd (16 + 6 * i) := by
    rw [← famF_eq]
    exact Shape.famF_tape i
  have hDl : Dl (family epsStep i) pFake := by
    rw [hFam]
    exact dl_rootKd_pFake (by omega)
  have hNe : family epsStep i ≠ pFake := fun e => by
    rw [e] at hDl
    exact hDl.asymm ⟨i, wi⟩ ⟨i, wi⟩ hDl
  exact hDl.asymm hBaseInCh ⟨i, wi⟩ (reach_dl hBaseInCh wi hNe)

/-- **Summary theorem**: `Shape.Lw` alone is insufficient to prove `LiftOrd`. -/
theorem lw_not_sufficient_for_liftOrd :
    ∃ (g : ℕ → Kd) (n : ℕ) (Q : Pat),
      Shape.Lw g n ∧ InCh Q ∧ LiftEmb (Shape.tape g n) Q ∧
      Dl Q (Shape.tape g n) ∧ ¬ Shape.VStep (Shape.tape g n) Q ∧ ¬ InCh (Shape.tape g n) :=
  ⟨gFake, 10, qReal, gFake_lw, qReal_inCh, liftEmb_pFake_qReal, dl_qReal_pFake,
   not_vstep_pFake_qReal, not_inCh_pFake⟩

/-! ## 3. The `f = id` on `[2, k-1]` case of `DlAtEnd` -/

/-- Along any `pt`-chain of length `s` inside a tape with `pt h r < r` on `[1, m]`,
depth increases by `s`. -/
theorem dep_iter_pt {h : ℕ → Kd} {m : ℕ} (H : ∀ r, 1 ≤ r → r ≤ m → pt h r < r) :
    ∀ s x, x ≤ m → (∀ j < s, 1 ≤ (pt h)^[j] x) → dep h ((pt h)^[s] x) + s = dep h x := by
  intro s
  induction s with
  | zero => intro x _ _; simp
  | succ s ih =>
    intro x xm hpos
    have hx1 : 1 ≤ x := hpos 0 (by omega)
    have hlt : pt h x < x := H x hx1 xm
    have hstep : (pt h)^[s + 1] x = (pt h)^[s] (pt h x) := Function.iterate_succ_apply (pt h) s x
    rw [hstep, Shape.dep_succ hlt]
    have ih' := ih (pt h x) (by omega) (fun j hj => by
      have := hpos (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    omega

/-- If `f` is an `UpMap` for `DlAtEnd Q P` with `f i = i` on `[2, P.length - 1]` and `Q ∈ InCh`,
then `f P.length > P.length` and `Q` contains a `pt Q`-chain from `f P.length` to `pt P P.length`
with all labels `≥ kno P P.length`. -/
theorem upMap_id_prefix_chain {P Q : Pat} {f : ℕ → ℕ}
    (hQ : InCh Q) (D : DlAtEnd Q P) (M : UpMap (kdAt P) P.length (kdAt Q) Q.length f)
    (hId : ∀ i, 2 ≤ i → i < P.length → f i = i) :
    P.length < f P.length ∧
    pt (kdAt P) P.length < P.length ∧
    Chn (kno (kdAt P) P.length) (kdAt Q) Q.length (pt (kdAt P) P.length) (f P.length) := by
  have hk3 : 3 ≤ P.length := D.1
  have hfk_ge : P.length ≤ f P.length := by
    have h1 := M.mono P.length (by omega) (P.length - 1) (by omega) (by omega)
    rw [hId (P.length - 1) (by omega) (by omega)] at h1
    omega
  have hfk_le : f P.length ≤ Q.length := M.le P.length (by omega) (by omega)
  have hfk_gt : P.length < f P.length := by
    rcases hfk_ge.eq_or_lt with heq | hlt
    · exfalso
      rcases D.2.2 with hQlt | ⟨hPQ, hDep | ⟨_, hNkle⟩⟩
      · omega
      · obtain ⟨hp2, hplt, s, _, hs1, hsEq, hsMid⟩ := M.ref P.length (by omega) hk3
        rw [hId (pt (kdAt P) P.length) hp2 hplt, ← heq] at hsEq
        rw [← heq] at hsMid
        obtain ⟨qi, wq⟩ := hQ
        obtain ⟨h, m, hQeq, Tq⟩ := Shape.cone_lw wq
        have hPtLt : ∀ r, 1 ≤ r → r ≤ Q.length → pt (kdAt Q) r < r := by
          subst hQeq
          rw [Shape.tape_length]
          intro r hr1 hrm
          rw [Shape.pt_congr (Shape.kdAt_tape Tq.good hr1 hrm)]
          exact Shape.pt_lt (Tq.good r hr1 (by omega)) hr1
        have hDepEq := dep_iter_pt hPtLt s P.length hPQ (fun j hj => by
          rcases Nat.eq_zero_or_pos j with rfl | hj1
          · simp; omega
          · exact le_trans (by omega : 1 ≤ 3) (hsMid j hj hj1).1)
        rw [hsEq] at hDepEq
        have hDepPt : dep (kdAt Q) (pt (kdAt P) P.length) = dep (kdAt P) (pt (kdAt P) P.length) :=
          Shape.dep_old (fun j hj => D.2.1 j (by omega)) (pt (kdAt P) P.length) le_rfl
        have hDepP : dep (kdAt P) P.length = dep (kdAt P) (pt (kdAt P) P.length) + 1 :=
          Shape.dep_succ hplt
        omega
      · have hK := M.kind P.length (by omega) hk3
        rw [← heq] at hK
        exact hNkle hK
    · exact hlt
  obtain ⟨hp2, hplt, hChn⟩ := M.ref P.length (by omega) hk3
  rw [hId (pt (kdAt P) P.length) hp2 hplt] at hChn
  exact ⟨hfk_gt, hplt, hChn⟩

/-! ## 4. The `red5` opening-`N^` predicate -/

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

theorem rootKd_drop5_10 : isDrop5 Shape.rootKd 11 10 :=
  ⟨by omega, by omega, 9, 4, by decide, by decide, .inl (by decide)⟩

theorem rootKd_drop5_12 : isDrop5 Shape.rootKd 13 12 :=
  ⟨by omega, by omega, 9, 4, by decide, by decide, .inr (.inl ⟨by decide, by decide⟩)⟩

end LogicUnity.CrossRepo.GeminiCrossRootLiftOrd

#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.inCh_take
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.liftOrd_of_prefix_noVInit
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.lw_not_sufficient_for_liftOrd
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.upMap_id_prefix_chain
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.rootKd_drop5_10
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrd.rootKd_drop5_12
