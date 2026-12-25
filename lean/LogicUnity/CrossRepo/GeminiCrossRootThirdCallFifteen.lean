import LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact
import LogicUnity.CrossRepo.RoadCrossRootBasesZeta

/-!
# CROSS-ROOT: closing the `L = 15` one-call exception (`third_one_call_ge_14`)

We resolve the single remaining `L = 15` (`wN eC f.1 = 9`) exception left by
`GeminiCrossRootThirdCallExact.third_one_call_ge_14_ne_15`:

1. **`lawful_S_gt_powerLimit`**: Every `Shape.Lawful` tape containing a `Shape.Kd.S` row
   (equivalently, any 6-entry row with step `3` and head `≥ 3`) has rank strictly greater
   than `powerLimit = ε_(ω^ω)`. Proved by strong induction on the row index using the
   monotone shape-embedding engine (`emb_rank`) from three 7-row witnesses (`g_t8` at 7,
   `g_m7`, and `g_k7 = BOGainLimit.compact 1`), reducing `g_t8` at 7 and `g_m7` in two
   raw steps to `Compose.zetaRows` of rank `deriv (fun x => ε_ x) 0 > powerLimit`.
2. **`pathBlock_no_high_six`**, **`assembled_no_high_six`**, **`smallG_no_high_six`**:
   No `pathBlock`, `Assembled`, or `smallG` block contains a 6-entry row with step `3`
   and head `≥ 3`.
3. **`treeIn_low_no_high_six`**: Every `TreeIn Q` of low epsilon rank `ε_ f.repr`
   (`f : NONote`) has `Q.drop 3` free of 6-entry rows with step `3` and head `≥ 3`.
4. **`treeIn_low_call_six`** and **`third_one_call_ge_14`**: Unconditionally for every
   `TreeIn Q` of rank `ε_ f.repr` (`f : NONote`), `10 ≤ Q.length` implies
   `Q.length + 6 ≤ 2 * P.length`, and `Att (.low f)` with `8 ≤ wN eC f.1` (`L ≥ 14`,
   including `L = 15`) implies `6 + wN eC f.1 + 16 ≤ 3 * P.length`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean
open LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## Section 1: Monotone shape-embedding engine (private copy from `GeminiCrossRootThirdCallSevenLean`) -/

private theorem copy_step_exact {g : ℕ → Shape.Kd} {t : Row} {k : Shape.Kd}
    {n x st en d l : ℕ} (n2 : 2 ≤ n) (G : Shape.Good g (n + 1))
    (e : Shape.row g (n + 1) = (t, l)) (len : l + 2 ≤ t.length)
    (e1 : fromEnd t (l + 2) = st) (e2 : fromEnd t (l + 1) = en) (se : st < en)
    (C : Shape.Copy g (Shape.glue g st d (n + 1) k) st en (n + 1) d)
    (A : Shape.Moves g (Shape.glue g st d (n + 1) k) (apEntry t l) x st en (n + 1) d)
    (first : optMap (apEntry t l) (Shape.row g st).1 =
        some (Shape.row (Shape.glue g st d (n + 1) k) (n + 1)).1 ∧
      (Shape.row (Shape.glue g st d (n + 1) k) (n + 1)).2 = (Shape.row g st).2) :
    copied (Shape.tape g (n + 1)) = some (Shape.tape (Shape.glue g st d (n + 1) k) (n + (en - st))) ∧
    TrackA.Raw.M (Shape.tape g (n + 1)) = some (Shape.tape (Shape.glue g st d (n + 1) k) (n + (en - st))) ∧
    Shape.Good (Shape.glue g st d (n + 1) k) (n + (en - st) + 1) := by
  have p3 := C.three; have pn := C.en_le; have sh := C.shift
  have H := Shape.copy_good G C
  have c := Shape.copied_tape (h := Shape.glue g st d (n + 1) k) n2 e len e1 e2 (by omega) se.le pn sh
    (fun i a b => Shape.row_congr (G.mono (by omega)) (fun j l => C.old j (by omega))
      (G i a (by omega)) a) (fun i a b => by
        rcases a.eq_or_lt with rfl | a
        · rw [sh]; exact first
        · exact Shape.move_row G C A a b)
  have H' : Shape.Good (Shape.glue g st d (n + 1) k) (n + (en - st) + 1) := H.mono (by omega)
  exact ⟨c, Shape.M_eq H' c, H'⟩

private theorem step_FS_exact {g : ℕ → Shape.Kd} {t : Row} {n en z l : ℕ}
    (n2 : 2 ≤ n) (G : Shape.Good g (n + 1)) (Kn : Shape.Key g en) (o : Shape.Over g en (n + 1))
    (v : en < n + 1) (p : 3 ≤ en) (zn : z < n + 1) (z3 : 3 ≤ z) (fr : Shape.Free g z (n + 1))
    (tp : ∀ u, Shape.Top g en u → Shape.Top g z u)
    (e : Shape.row g (n + 1) = (t, l)) (len : l + 2 ≤ t.length)
    (hh : t.headD 0 = Shape.pt g (Shape.pt g en))
    (e1 : fromEnd t (l + 2) = Shape.pt g en) (e2 : fromEnd t (l + 1) = en) (e3 : fromEnd t 2 = n + 1)
    (at1 : Shape.pt g (Shape.pt g en) ∈ t) (at2 : t.getD (t.idxOf (Shape.pt g (Shape.pt g en)) + l) 0 = z) :
    ∃ st k', g en = .K st ∧ st < en ∧ (∀ x, g st ≠ .F x) ∧
      ((∃ a, g st = .N a ∧ k' = .N z) ∨ (∃ u a, g st = .S u a ∧ k' = .S u z)) ∧
      copied (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (en - st))) ∧
      TrackA.Raw.M (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (en - st))) ∧
      Shape.Good (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (en - st) + 1) := by
  obtain ⟨st, k, nf⟩ := Kn
  obtain ⟨s3, se, sn, _⟩ := (Shape.law_K k).mp (G en (by omega) v)
  rw [Shape.pt_K k] at hh e1 at1 at2
  have x3 := Shape.nfs_ge G sn (by omega) (by omega)
  have xs := Shape.pt_lt (G st (by omega) (by omega)) (by omega)
  obtain ⟨o', nv⟩ := Shape.key_block G s3 se v k nf o
  have sh : st + (n + 1 - st) = n + 1 := by omega
  have low : ∀ e < Shape.pt g st, apEntry t l e = some e := fun e c =>
    Shape.ap_low (by omega) (by omega)
  have one : apEntry t l (Shape.pt g st) = some z := by
    rw [Shape.ap_mid (by omega) (by omega) (by omega) at1, at2]
  have high : ∀ e, st ≤ e → e ≤ en → apEntry t l e = some (e + (n + 1 - st)) := fun e a b =>
    Shape.ap_high (by omega) e1 (by omega) a (by omega)
  have ns : (∃ a, g st = .N a) ∨ ∃ u a, g st = .S u a := by
    rcases Shape.nfs_cases sn with h | ⟨z', h⟩ | h
    · exact .inl h
    · exact (nf z' h).elim
    · exact .inr h
  obtain ⟨k', hk⟩ : ∃ k' : Shape.Kd,
      (∃ a, g st = .N a ∧ k' = .N z) ∨ ∃ u a, g st = .S u a ∧ k' = .S u z := by
    rcases ns with ⟨a, h⟩ | ⟨u, a, h⟩
    · exact ⟨.N z, .inl ⟨a, h, rfl⟩⟩
    · exact ⟨.S u z, .inr ⟨u, a, h, rfl⟩⟩
  have nk : ∀ y, g st ≠ .K y := by rcases ns with ⟨a, h⟩ | ⟨u, a, h⟩ <;> simp [h]
  have H := Shape.first_NS (en := en) (k := k') G s3 (by omega) sh hk zn fr z3
    (fun u T => tp u (.step (by rw [k]; rfl) T)) (fun u a b c i i1 i2 => by
      rcases Nat.lt_trichotomy i st with y | rfl | y
      · exact b i i1 y
      · exact c
      · have := o' i y i2; omega) low one
    (by rw [high st le_rfl se.le]; congr 1) (by rw [high (st + 1) (by omega) se]; congr 1; omega)
  have lk : Shape.pt (Shape.glue g st (n + 1 - st) (n + 1) k') (n + 1) = z := by
    refine Shape.pt_link ?_
    rw [Shape.glue_at]; rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have res := copy_step_exact n2 G e len e1 e2 se
    ⟨s3, by omega, v.le, sh, fun i c => Shape.glue_old c, fun i a _ => Shape.glue_new sh a,
      o', fun _ => nf, nv, H.1.law, fun _ => H.1⟩
    ⟨x3, low, high, by rw [one, lk], fun y e => (nk y e).elim, fun u _ T => by
      cases T with
      | here f => exact (nf _ f).elim
      | step f T =>
        rw [Shape.pt_link f]
        exact T.lt G (by have := Shape.pt_link f; omega) (by have := Shape.pt_link f; omega)⟩ H.2
  exact ⟨st, k', k, se, nf, hk, res⟩

private theorem step_F_exact {g : ℕ → Shape.Kd} {n z : ℕ}
    (n2 : 2 ≤ n) (G : Shape.Good g (n + 1 + 1)) (e : g (n + 1) = .F z) :
    ∃ st k', g z = .K st ∧ st < z ∧ (∀ x, g st ≠ .F x) ∧
      ((∃ a, g st = .N a ∧ k' = .N z) ∨ (∃ u a, g st = .S u a ∧ k' = .S u z)) ∧
      copied (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (z - st))) ∧
      TrackA.Raw.M (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (z - st))) ∧
      Shape.Good (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (z - st) + 1) := by
  obtain ⟨z3, zn, kz, o⟩ := (Shape.law_F e).mp (G (n + 1) (by omega) (by omega))
  have G' : Shape.Good g (n + 1) := G.mono (by omega)
  obtain ⟨y, k, nf⟩ := id kz
  refine step_FS_exact n2 G' kz o zn z3 zn z3
    ⟨by simp [k], fun b f x => by rw [k] at f; cases f; exact nf x, by simp [k],
      fun i a b => .inl (o i a b)⟩
    (fun u T => T) (Shape.row_F e) (by simp) rfl rfl rfl rfl (by simp) (by simp)

private theorem step_S_exact {g : ℕ → Shape.Kd} {n t z : ℕ}
    (n2 : 2 ≤ n) (G : Shape.Good g (n + 1 + 1)) (e : g (n + 1) = .S t z) :
    ∃ st k', g t = .K st ∧ st < t ∧ (∀ x, g st ≠ .F x) ∧
      ((∃ a, g st = .N a ∧ k' = .N z) ∨ (∃ u a, g st = .S u a ∧ k' = .S u z)) ∧
      copied (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (t - st))) ∧
      TrackA.Raw.M (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (t - st))) ∧
      Shape.Good (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (t - st) + 1) := by
  obtain ⟨t3, tz, zn, kt, o, T, fr⟩ := (Shape.law_S e).mp (G (n + 1) (by omega) (by omega))
  have G' : Shape.Good g (n + 1) := G.mono (by omega)
  exact step_FS_exact n2 G' kt o (by omega) t3 zn (by omega) fr (fun u U => T.trans U)
    (Shape.row_S e) (by simp) rfl rfl rfl rfl (by simp) (by simp)

private theorem step_V_exact {g : ℕ → Shape.Kd} {n : ℕ}
    (n2 : 2 ≤ n) (G : Shape.Good g (n + 1 + 1)) (e : g (n + 1) = .V) :
    ∃ t, g n = .S t (n - 1) ∧ g (n - 1) = .F t ∧ t < n - 1 ∧
      copied (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g t (n + 1 - t) (n + 1) (.K n)) (n + (n - 1 - t))) ∧
      TrackA.Raw.M (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g t (n + 1 - t) (n + 1) (.K n)) (n + (n - 1 - t))) ∧
      Shape.Good (Shape.glue g t (n + 1 - t) (n + 1) (.K n)) (n + (n - 1 - t) + 1) := by
  obtain ⟨n5, t, es, ef⟩ := (Shape.law_V e).mp (G (n + 1) (by omega) (by omega))
  rw [show n + 1 - 1 = n by omega] at es
  rw [show n + 1 - 2 = n - 1 by omega] at es ef
  have G' : Shape.Good g (n + 1) := G.mono (by omega)
  obtain ⟨t3, tz, ⟨y, k, nf⟩, o⟩ := (Shape.law_F ef).mp (G' (n - 1) (by omega) (by omega))
  obtain ⟨y3, yt, yn, _⟩ := (Shape.law_K k).mp (G' t (by omega) (by omega))
  have x3 := Shape.nfs_ge G' yn (by omega) (by omega)
  have xy := Shape.pt_lt (G' y (by omega) (by omega)) (by omega)
  have er := Shape.row_V e
  rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega, Shape.pt_F ef, Shape.pt_K k] at er
  obtain ⟨z, hz⟩ : ∃ z, n - 1 = z := ⟨n - 1, rfl⟩
  have hn : n = z + 1 := by omega
  subst hn
  simp only [Nat.add_sub_cancel] at es ef tz o er ⊢
  have sh : t + (z + 1 + 1 - t) = z + 1 + 1 := by omega
  have A : Shape.glue g t (z + 1 + 1 - t) (z + 1 + 1) (.K (z + 1)) (z + 1 + 1) = .K (z + 1) := Shape.glue_at
  have E : ∀ i < z + 1 + 1, Shape.glue g t (z + 1 + 1 - t) (z + 1 + 1) (.K (z + 1)) i = g i :=
    fun i c => Shape.glue_old c
  have pz : Shape.pt (Shape.glue g t (z + 1 + 1 - t) (z + 1 + 1) (.K (z + 1))) (z + 1) = z := by
    rw [Shape.pt_congr (E _ (by omega)), Shape.pt_S es]
  have o' : Shape.Over g t (z + 1 + 1) := fun i a b => by
    rcases Nat.lt_trichotomy i z with c | rfl | c
    · exact o i a c
    · rw [Shape.pt_F ef]
    · rw [show i = z + 1 by omega, Shape.pt_S es]; omega
  have low : ∀ e < Shape.pt g y, apEntry [Shape.pt g y, y, t, z, z + 1, z + 1 + 1, z + 1 + 1 + 1] 3 e = some e :=
    fun e c => Shape.ap_low c (by show e ≤ z; omega)
  have high : ∀ e, t ≤ e → e ≤ z →
      apEntry [Shape.pt g y, y, t, z, z + 1, z + 1 + 1, z + 1 + 1 + 1] 3 e = some (e + (z + 1 + 1 - t)) :=
    fun e a b => Shape.ap_high (st := t) (by show Shape.pt g y ≤ t; omega) rfl (by show z + 1 + 1 = _; omega) a b
  have one : apEntry [Shape.pt g y, y, t, z, z + 1, z + 1 + 1, z + 1 + 1 + 1] 3 y = some (z + 1) := by
    rw [Shape.ap_mid (by show Shape.pt g y ≤ y; omega) (by show y < t; omega) (by show y ≤ z; omega) (by simp)]
    simp [xy.ne]
  have two : apEntry [Shape.pt g y, y, t, z, z + 1, z + 1 + 1, z + 1 + 1 + 1] 3 (Shape.pt g y) = some z := by
    rw [Shape.ap_mid (by show Shape.pt g y ≤ Shape.pt g y; omega) (by show Shape.pt g y < t; omega)
      (by show Shape.pt g y ≤ z; omega) (by simp)]
    simp
  have L : Shape.Law (Shape.glue g t (z + 1 + 1 - t) (z + 1 + 1) (.K (z + 1))) (z + 1 + 1) := by
    refine (Shape.law_K A).mpr ⟨by omega, by omega, by rw [E _ (by omega), es]; trivial,
      fun i a b => by omega, fun z' f => ?_, fun c => by omega⟩
    rw [E _ (by omega), es] at f
  have H : Shape.Heads g (Shape.glue g t (z + 1 + 1 - t) (z + 1 + 1) (.K (z + 1))) t z (z + 1 + 1) := by
    refine ⟨L, fun f => by rw [k] at f; exact f.elim, fun _ => ⟨z + 1, A, fun x => ?_⟩, fun u c T => ?_,
      by simp [A], by simp [A], fun b _ => ⟨y, k⟩⟩
    · rw [E _ (by omega), es]; simp
    · refine .step (r := z + 1) (by rw [A]; rfl) (.step (r := z)
        (by rw [E _ (by omega), es]; rfl) (.step (r := t) (by rw [E _ (by omega), ef]; rfl) ?_))
      exact T.congr G' E (by omega) t3
  have hnv : t + 1 < z → g (t + 1) ≠ .V := fun _ f => by
    obtain ⟨_, t', f1, _⟩ := (Shape.law_V f).mp (G' (t + 1) (by omega) (by omega))
    rw [Nat.add_sub_cancel, k] at f1; cases f1
  have res := copy_step_exact (st := t) (en := z) (d := z + 1 + 1 - t) (x := Shape.pt g y) (k := .K (z + 1))
    n2 G' er (by simp) rfl rfl tz
    ⟨t3, by omega, by omega, sh, E, fun i a _ => Shape.glue_new sh a, o', fun _ x => by simp [k],
      hnv, L, fun _ => H⟩
    ⟨x3, low, high, by rw [Shape.pt_K k, one, Shape.pt_K A],
      fun _ _ => by rw [Shape.pt_K k, two, Shape.pt_K A, pz],
      fun u _ T => by
        cases T with
        | here f => rw [k] at f; cases f
        | step f T =>
          rw [k] at f; cases f
          cases T with
          | here f => exact (nf _ f).elim
          | step f T =>
            rw [Shape.pt_link f]
            exact T.lt G' (by have := Shape.pt_link f; omega) (by have := Shape.pt_link f; omega)⟩
    (by
      rw [Shape.row_K k, Shape.row_K A, pz]
      exact ⟨Shape.optMap_cons two (Shape.optMap_cons one (Shape.optMap_two (by rw [high t le_rfl tz.le, sh])
        (by rw [high (t + 1) (by omega) tz]; congr 1; omega))), rfl⟩)
  exact ⟨t, es, ef, tz, res⟩

private theorem step_KF_exact {g : ℕ → Shape.Kd} {n b a : ℕ}
    (n2 : 2 ≤ n) (G : Shape.Good g (n + 1 + 1)) (e : g (n + 1) = .K b) (f : g b = .F a) :
    b = n ∧
    let h : ℕ → Shape.Kd := fun i => if i < b + 1 then g i else if i = b + 1 then .S a b else .V
    TrackA.Raw.M (Shape.tape g (n + 1)) = some (Shape.tape h (b + 2)) ∧
    Shape.Good h (b + 2 + 1) := by
  obtain ⟨b3, bn, _, _, ad, _⟩ := (Shape.law_K e).mp (G (n + 1) (by omega) (by omega))
  have hb : b = n := by have := ad a f; omega
  refine ⟨hb, ?_⟩
  subst hb
  have G' : Shape.Good g (b + 1) := G.mono (by omega)
  obtain ⟨a3, ab, ⟨y, k, nf⟩, o⟩ := (Shape.law_F f).mp (G' b (by omega) bn)
  obtain ⟨y3, ya, yn, _⟩ := (Shape.law_K k).mp (G' a (by omega) (by omega))
  have er : Shape.row g (b + 1) = ([a, b, b + 1, b + 1 + 1], 1) := by rw [Shape.row_K e, Shape.pt_F f]
  have rb : Shape.row g b = ([Shape.pt g y, y, a, b, b + 1], 2) := by rw [Shape.row_F f, Shape.pt_K k]
  have c : copied (Shape.tape g (b + 1)) = some (Shape.tape g b ++ [([Shape.pt g y, y, b, b + 1, b + 2], 2)]) := by
    rw [Shape.tape_succ, er, copied_concat (by rw [Shape.tape_length]; omega)]
    unfold copiedWith
    rw [if_neg (by simp [fromEnd]; omega), show fromEnd [a, b, b + 1, b + 1 + 1] (1 + 2) = b from rfl,
      show fromEnd [a, b, b + 1, b + 1 + 1] (1 + 1) = b + 1 from rfl, ← er, ← Shape.tape_succ,
      Shape.block_eq (by omega) le_rfl, show b + 1 - b = 1 by omega, Shape.tape_dropLast]
    have E : ap (Shape.row g b).1 [a, b, b + 1, b + 1 + 1] 1 = some [Shape.pt g y, y, b, b + 1, b + 2] := by
      unfold ap
      rw [if_neg (by simp [fromEnd]; omega), rb]
      have lo : ∀ e < a, apEntry [a, b, b + 1, b + 1 + 1] 1 e = some e := fun e c =>
        Shape.ap_low c (by show e ≤ b + 1; omega)
      have hi : ∀ e, b ≤ e → e ≤ b + 1 → apEntry [a, b, b + 1, b + 1 + 1] 1 e = some (e + 1) := fun e u v =>
        Shape.ap_high (st := b) (by show a ≤ b; omega) rfl rfl u v
      have hpy : Shape.pt g y < y := Shape.pt_lt (G' y (by omega) (by omega)) (by omega)
      refine Shape.optMap_cons (lo _ (by omega)) (Shape.optMap_cons (lo _ ya) (Shape.optMap_cons ?_
        (Shape.optMap_two (hi b le_rfl (by omega)) (hi (b + 1) (by omega) le_rfl))))
      rw [Shape.ap_mid (by show a ≤ a; omega) (by show a < b; omega) (by show a ≤ b + 1; omega) (by simp)]
      simp
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, optMap]
    rw [E, rb]; rfl
  let h : ℕ → Shape.Kd := fun i => if i < b + 1 then g i else if i = b + 1 then .S a b else .V
  have E : ∀ i < b + 1, h i = g i := fun i c => if_pos c
  have h1 : h (b + 1) = .S a b := by simp [h]
  have h2 : h (b + 2) = .V := by simp [h]
  have Gh : Shape.Good h (b + 1) := G'.congr E
  have L1 : Shape.Law h (b + 1) := (Shape.law_S h1).mpr ⟨a3, ab, by omega,
    Shape.Key.congr (t := a) G' E ⟨y, k, nf⟩ (by omega) (by omega), fun i u v => by
      rw [Shape.pt_congr (E i v)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp v with w | rfl
      · exact o i u w
      · rw [Shape.pt_F f],
    .here (by rw [E b (by omega), f]), by rw [E b (by omega), f]; simp,
    by rw [E b (by omega), f]; simp, by rw [E b (by omega), f]; simp, fun i u v => by omega⟩
  have L2 : Shape.Law h (b + 2) := (Shape.law_V h2).mpr ⟨by omega, a, by simpa using h1, by
    rw [show b + 2 - 2 = b by omega, E b (by omega), f]⟩
  have H : Shape.Good h (b + 2 + 1) := (Gh.snoc L1).snoc L2
  refine ⟨?_, H⟩
  have old : Shape.tape h b = Shape.tape g b := Shape.tape_old G' fun i l => E i (by omega)
  have r1 : Shape.row h (b + 1) = ([Shape.pt g y, y, a, b, b + 1, b + 1 + 1], 3) := by
    rw [Shape.row_S h1, Shape.pt_congr (E a (by omega)), Shape.pt_K k, Shape.pt_congr (E y (by omega))]
  have r2 : Shape.row h (b + 2) = ([Shape.pt g y, y, a, b, b + 1, b + 2, b + 2 + 1], 3) := by
    rw [Shape.row_V h2, show b + 2 - 2 = b by omega, show b + 2 - 1 = b + 1 by omega,
      Shape.pt_congr (E b (by omega)), Shape.pt_F f, Shape.pt_congr (E a (by omega)), Shape.pt_K k,
      Shape.pt_congr (E y (by omega))]
  have fc : fullcomp (Shape.tape g b ++ [([Shape.pt g y, y, b, b + 1, b + 2], 2)]) (b + 1) = Shape.tape h (b + 2) := by
    have g1 : (Shape.tape g b ++ [([Shape.pt g y, y, b, b + 1, b + 2], 2)])[b + 1 - 1]? =
        some ([Shape.pt g y, y, b, b + 1, b + 2], 2) := by
      rw [List.getElem?_append_right (by simp)]; simp
    have gd : ∀ x, 1 ≤ x → x ≤ b →
        fromEnd ((Shape.tape g b ++ [([Shape.pt g y, y, b, b + 1, b + 2], 2)]).getD (x - 1) ([], 0)).1 3 = Shape.pt g x := by
      intro x u v
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), Shape.tape_get (by omega),
        show x - 1 + 1 = x by omega]
      exact Shape.row_end (G' x u (by omega)) u
    have ch : ((chainXs (Shape.tape g b ++ [([Shape.pt g y, y, b, b + 1, b + 2], 2)]) y b b).drop 1).dropLast = [a] := by
      obtain ⟨w, rfl⟩ : ∃ w, b = w + 3 := ⟨b - 3, by omega⟩
      have q1 := gd (w + 3) (by omega) le_rfl
      have q2 := gd a (by omega) (by omega)
      rw [Shape.pt_F f] at q1; rw [Shape.pt_K k] at q2
      rw [chainXs, if_pos (by omega), q1, chainXs, if_pos ya, q2, chainXs, if_neg (lt_irrefl _)]
      rfl
    unfold fullcomp
    rw [g1]
    show comp _ _ ((chainXs _ y b b).drop 1).dropLast = _
    rw [ch, Shape.comp_one _ _ _ g1 (by simp), show b + 2 = (b + 1) + 1 from rfl,
      Shape.tape_succ, Shape.tape_succ, old, r1, show b + 1 + 1 = b + 2 from rfl, r2]
    simp
  unfold TrackA.Raw.M
  rw [c, Option.map_some]
  congr 1
  rw [List.length_append, Shape.tape_length, List.length_singleton, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.filter_cons, if_pos ?_, List.foldl_cons, fc]
  · refine Shape.fold_id H _ fun j m => ?_
    rw [List.mem_filter, List.mem_reverse, List.mem_range] at m
    obtain ⟨m1, m2⟩ := m
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using m1), Shape.tape_get m1] at m2
    rw [Shape.row_congr (G'.mono (by omega)) (fun i l => E i (by omega)) (G' (j + 1) (by omega) (by omega))
      (by omega)]
    exact m2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp [suitable]

private theorem step_K_nonF_exact {g : ℕ → Shape.Kd} {n b : ℕ}
    (n2 : 2 ≤ n) (G : Shape.Good g (n + 1 + 1)) (e : g (n + 1) = .K b) (hF : ∀ a, g b ≠ .F a) :
    ∃ k', ((∃ a, g b = .N a ∧ k' = .N b) ∨ (∃ u a, g b = .S u a ∧ k' = .S u b)) ∧
      copied (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g b (n + 1 - b) (n + 1) k') (n + (n + 1 - b))) ∧
      TrackA.Raw.M (Shape.tape g (n + 1)) =
        some (Shape.tape (Shape.glue g b (n + 1 - b) (n + 1) k') (n + (n + 1 - b))) ∧
      Shape.Good (Shape.glue g b (n + 1 - b) (n + 1) k') (n + (n + 1 - b) + 1) := by
  obtain ⟨b3, bn, nf, o, _, nv⟩ := (Shape.law_K e).mp (G (n + 1) (by omega) (by omega))
  have G' : Shape.Good g (n + 1) := G.mono (by omega)
  have x3 := Shape.nfs_ge G' nf (by omega) bn
  have xs := Shape.pt_lt (G' b (by omega) bn) (by omega)
  have sh : b + (n + 1 - b) = n + 1 := by omega
  have ns : (∃ a, g b = .N a) ∨ ∃ u a, g b = .S u a := by
    rcases Shape.nfs_cases nf with h | ⟨z, h⟩ | h
    · exact .inl h
    · exact (hF z h).elim
    · exact .inr h
  obtain ⟨k', hk⟩ : ∃ k' : Shape.Kd,
      (∃ a, g b = .N a ∧ k' = .N b) ∨ ∃ u a, g b = .S u a ∧ k' = .S u b := by
    rcases ns with ⟨a, h⟩ | ⟨u, a, h⟩
    · exact ⟨.N b, .inl ⟨a, h, rfl⟩⟩
    · exact ⟨.S u b, .inr ⟨u, a, h, rfl⟩⟩
  have nk : ∀ y, g b ≠ .K y := by rcases ns with ⟨a, h⟩ | ⟨u, a, h⟩ <;> simp [h]
  have low : ∀ e < Shape.pt g b, apEntry [Shape.pt g b, b, n + 1, n + 1 + 1] 1 e = some e := fun e c =>
    Shape.ap_low c (by show e ≤ n + 1; omega)
  have one : apEntry [Shape.pt g b, b, n + 1, n + 1 + 1] 1 (Shape.pt g b) = some b := by
    rw [Shape.ap_mid (by show Shape.pt g b ≤ Shape.pt g b; omega) (by show Shape.pt g b < b; omega)
      (by show Shape.pt g b ≤ n + 1; omega) (by simp)]
    simp
  have high : ∀ e, b ≤ e → e ≤ n + 1 →
      apEntry [Shape.pt g b, b, n + 1, n + 1 + 1] 1 e = some (e + (n + 1 - b)) := fun e u v =>
    Shape.ap_high (st := b) (by show Shape.pt g b ≤ b; omega) rfl (by show n + 1 = _; omega) u v
  have H := Shape.first_NS (en := n + 1) (k := k') G' b3 bn sh hk bn
    ⟨by rcases ns with ⟨a, h⟩ | ⟨u, a, h⟩ <;> simp [h], fun y f => (nk y f).elim, fun _ _ _ => nv,
      fun i u v => .inl (o i u v)⟩ b3 (fun u T => T) (fun u a c d i i1 i2 => by
      rcases Nat.lt_trichotomy i b with y | rfl | y
      · exact c i i1 y
      · exact d
      · have := o i y i2; omega) low one
    (by rw [high b le_rfl bn.le]; congr 1) (by rw [high (b + 1) (by omega) bn]; congr 1; omega)
  have lk : Shape.pt (Shape.glue g b (n + 1 - b) (n + 1) k') (n + 1) = b := by
    refine Shape.pt_link ?_
    rw [Shape.glue_at]; rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have res := copy_step_exact (st := b) (en := n + 1) (d := n + 1 - b) (k := k') (x := Shape.pt g b) n2 G'
    (Shape.row_K e) (by simp) rfl rfl bn
    ⟨b3, bn, le_rfl, sh, fun i c => Shape.glue_old c, fun i a _ => Shape.glue_new sh a, o, fun _ => hF, nv,
      H.1.law, fun _ => H.1⟩
    ⟨x3, low, high, by rw [one, lk], fun y e => (nk y e).elim, fun u _ T => by
      cases T with
      | here f => exact (hF _ f).elim
      | step f T =>
        rw [Shape.pt_link f]
        exact T.lt G' (by have := Shape.pt_link f; omega) (by have := Shape.pt_link f; omega)⟩ H.2
  exact ⟨k', hk, res⟩

private theorem round_step_exact {g : ℕ → Shape.Kd} {a n : ℕ}
    (G : Shape.Good g (n + 1)) (W : Shape.Wide g a (n + 1)) (p : 3 ≤ a) (l : a < n + 1) :
    let h : ℕ → Shape.Kd := fun i => if i < n + 1 then g i else (g (i - (n + 1 - a))).up a (n + 1 - a)
    Estep a (Shape.tape g n) = some (Shape.tape h (n + (n + 1 - a))) ∧
    Shape.Good h (n + (n + 1 - a) + 1) ∧ Shape.Wide h a (n + (n + 1 - a) + 1) := by
  let h : ℕ → Shape.Kd := fun i => if i < n + 1 then g i else (g (i - (n + 1 - a))).up a (n + 1 - a)
  have C : Shape.Round g h a (n + 1) (n + 1 - a) := ⟨p, l, by omega, fun i c => if_pos c, fun i u v => by
    show (if _ then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel], W⟩
  refine ⟨?_, by simpa [h, Nat.add_right_comm] using Shape.open_good G C,
    by simpa [h, Nat.add_right_comm] using Shape.round_wide G C⟩
  have split : Shape.tape g n = Shape.tape g (a - 1) ++ (List.range (n + 1 - a)).map fun i => Shape.row g (a + i) := by
    conv_lhs => rw [show n = (a - 1) + (n + 1 - a) by omega]
    unfold Shape.tape
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]; rw [show a - 1 + i + 1 = a + i by omega]
  unfold Estep
  rw [Shape.tape_length]
  conv_lhs => rw [split]
  rw [copied_snoc (blk' := (List.range (n + 1 - a)).map fun i => Shape.row h (a + i + (n + 1 - a)))
    (by rw [Shape.tape_length]; omega) (by simp; omega) (by omega), ← split]
  · congr 1
    rw [← Shape.tape_old G (fun i l => C.old i (by omega))]
    unfold Shape.tape
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]; rw [show a + i + (n + 1 - a) = n + i + 1 by omega]
  · refine Shape.optMap_map _ _ _ _ fun i m => ?_
    have := List.mem_range.mp m
    show Option.map _ _ = _
    have e : n + 1 = a + (n + 1 - a) := by omega
    have := ap_shift (a := a) (d := n + 1 - a) (by omega) (s := (Shape.row g (a + i)).1) fun x m => by
      have := Shape.row_le G (by omega) (by omega) x m; omega
    rw [← e] at this
    rw [this, Option.map_some, ← Shape.open_row G C (by omega) (by omega)]
    rfl

private theorem g_one_eq_B {g : ℕ → Shape.Kd} {n : ℕ} (G : Shape.Good g (n + 1)) (h1 : 1 ≤ n) :
    g 1 = .B := by
  have L := G 1 le_rfl (by omega)
  cases e : g 1 with
  | B => rfl
  | R => have := (Shape.law_R e).mp L; omega
  | N _ => have := (Shape.law_N e).mp L; omega
  | K _ => have := (Shape.law_K e).mp L; omega
  | F _ => have := (Shape.law_F e).mp L; omega
  | S _ _ => have := (Shape.law_S e).mp L; omega
  | V => have := (Shape.law_V e).mp L; omega

private theorem copied_R_isSome {g : ℕ → Shape.Kd} {n : ℕ} (G : Shape.Good g (n + 1))
    (h3 : 3 ≤ n) (e : g n = .R) : (copied (Shape.tape g n)).isSome := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hB : g 1 = .B := g_one_eq_B G (by omega)
  have hr1 : Shape.row g 1 = ([0, 1, 2], 1) := by unfold Shape.row; rw [hB]; rfl
  rw [Shape.tape_succ, Shape.row_R e, copied_concat (by rw [Shape.tape_length]; omega)]
  unfold copiedWith
  have h1 : fromEnd [0, 1, 2, m + 1, m + 1 + 1] (2 + 2) = 1 := rfl
  have h2 : fromEnd [0, 1, 2, m + 1, m + 1 + 1] (2 + 1) = 2 := rfl
  rw [if_neg (by simp [h1]), h1, h2]
  have htake : ((Shape.tape g m ++ [([0, 1, 2, m + 1, m + 1 + 1], 2)]).drop 0).take 1 =
      [([0, 1, 2], 1)] := by
    rw [List.drop_zero, List.take_append_of_le_length (by rw [Shape.tape_length]; omega),
      Shape.tape_take (by omega)]
    simp [Shape.tape, hr1]
  rw [show 1 - 1 = 0 from rfl, show 2 - 1 = 1 from rfl, htake]
  have hap : ap [0, 1, 2] [0, 1, 2, m + 1, m + 1 + 1] 2 = some [2, m + 1, m + 1 + 1] := by
    unfold ap
    rw [if_neg (by simp [h1])]
    have a0 : apEntry [0, 1, 2, m + 1, m + 1 + 1] 2 0 = some 2 := by
      unfold apEntry; rw [if_neg (by simp [h2]), if_neg (by simp), if_pos (by simp [h1]), if_pos (by simp)]; rfl
    have a1 : apEntry [0, 1, 2, m + 1, m + 1 + 1] 2 1 = some (m + 1) := by
      unfold apEntry; rw [if_neg (by simp [h2]), if_neg (by simp), if_neg (by simp [h1])]
      have hfe2 : fromEnd [0, 1, 2, m + 1, m + 1 + 1] 2 = m + 1 := rfl
      rw [h1, hfe2]; simp
    have a2 : apEntry [0, 1, 2, m + 1, m + 1 + 1] 2 2 = some (m + 1 + 1) := by
      unfold apEntry; rw [if_neg (by simp [h2]), if_neg (by simp), if_neg (by simp [h1])]
      have hfe2 : fromEnd [0, 1, 2, m + 1, m + 1 + 1] 2 = m + 1 := rfl
      rw [h1, hfe2]; simp [Nat.add_assoc]
    simp [optMap, a0, a1, a2]
  simp [optMap, hap]

private theorem copied_N_isSome {g : ℕ → Shape.Kd} {n a : ℕ} (G : Shape.Good g (n + 1))
    (h3 : 3 ≤ n) (e : g n = .N a) : (copied (Shape.tape g n)).isSome := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hB : g 1 = .B := g_one_eq_B G (by omega)
  have hr1 : Shape.row g 1 = ([0, 1, 2], 1) := by unfold Shape.row; rw [hB]; rfl
  rw [Shape.tape_succ, Shape.row_N e, copied_concat (by rw [Shape.tape_length]; omega)]
  unfold copiedWith
  have h1 : fromEnd [0, 1, 2, a, m + 1, m + 1 + 1] (3 + 2) = 1 := rfl
  have h2 : fromEnd [0, 1, 2, a, m + 1, m + 1 + 1] (3 + 1) = 2 := rfl
  rw [if_neg (by simp [h1]), h1, h2]
  have htake : ((Shape.tape g m ++ [([0, 1, 2, a, m + 1, m + 1 + 1], 3)]).drop 0).take 1 =
      [([0, 1, 2], 1)] := by
    rw [List.drop_zero, List.take_append_of_le_length (by rw [Shape.tape_length]; omega),
      Shape.tape_take (by omega)]
    simp [Shape.tape, hr1]
  rw [show 1 - 1 = 0 from rfl, show 2 - 1 = 1 from rfl, htake]
  have hap : ap [0, 1, 2] [0, 1, 2, a, m + 1, m + 1 + 1] 3 = some [a, m + 1, m + 1 + 1] := by
    unfold ap
    rw [if_neg (by simp [h1])]
    have a0 : apEntry [0, 1, 2, a, m + 1, m + 1 + 1] 3 0 = some a := by
      unfold apEntry; rw [if_neg (by simp [h2]), if_neg (by simp), if_pos (by simp [h1]), if_pos (by simp)]; rfl
    have a1 : apEntry [0, 1, 2, a, m + 1, m + 1 + 1] 3 1 = some (m + 1) := by
      unfold apEntry; rw [if_neg (by simp [h2]), if_neg (by simp), if_neg (by simp [h1])]
      have hfe2 : fromEnd [0, 1, 2, a, m + 1, m + 1 + 1] 2 = m + 1 := rfl
      rw [h1, hfe2]; simp
    have a2 : apEntry [0, 1, 2, a, m + 1, m + 1 + 1] 3 2 = some (m + 1 + 1) := by
      unfold apEntry; rw [if_neg (by simp [h2]), if_neg (by simp), if_neg (by simp [h1])]
      have hfe2 : fromEnd [0, 1, 2, a, m + 1, m + 1 + 1] 2 = m + 1 := rfl
      rw [h1, hfe2]; simp [Nat.add_assoc]
    simp [optMap, a0, a1, a2]
  simp [optMap, hap]

private theorem case_tape_R {g : ℕ → Shape.Kd} {n : ℕ} (G : Shape.Good g (n + 1))
    (h3 : 3 ≤ n) (e : g n = .R) : Raw.case (Shape.tape g n) = .successor := by
  have hc : copied (Shape.tape g n) ≠ none := Option.isSome_iff_ne_none.mp (copied_R_isSome G h3 e)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold Raw.case
  rw [if_neg (by simp; omega), if_neg hc, Shape.tape_succ, Shape.row_R e,
    kind_concat (by simp; omega)]
  simp

private theorem case_tape_N {g : ℕ → Shape.Kd} {n a : ℕ} (G : Shape.Good g (n + 1))
    (h3 : 3 ≤ n) (e : g n = .N a) : Raw.case (Shape.tape g n) = .limit := by
  have hc : copied (Shape.tape g n) ≠ none := Option.isSome_iff_ne_none.mp (copied_N_isSome G h3 e)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold Raw.case
  rw [if_neg (by simp; omega), if_neg hc, Shape.tape_succ, Shape.row_N e,
    kind_concat (by simp; omega)]
  simp

private theorem case_tape_M_of_copied {g : ℕ → Shape.Kd} {n : ℕ}
    (h3 : 3 ≤ n) (hc : (copied (Shape.tape g n)).isSome)
    (hhd : 3 ≤ (Shape.row g n).1.headD 0) : Raw.case (Shape.tape g n) = .M := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold Raw.case
  rw [if_neg (by simp; omega), if_neg (Option.isSome_iff_ne_none.mp hc), Shape.tape_succ,
    kind_concat (by simp; omega)]
  have ne : (Shape.row g (m + 1)).1.take 3 ≠ [0, 1, 2] := fun h => by
    cases hs : (Shape.row g (m + 1)).1 with
    | nil => rw [hs] at h; cases h
    | cons x xs =>
      rw [hs, List.take_succ_cons] at h
      have hx := (List.cons.inj h).1
      rw [hs] at hhd; simp at hhd; omega
  rw [if_neg (fun h => ne h.1), if_neg (fun h => ne h.1)]

private theorem key_head_ge {g : ℕ → Shape.Kd} {n t : ℕ} (G : Shape.Good g (n + 1))
    (t3 : 3 ≤ t) (tn : t < n + 1) (kt : Shape.Key g t) : 3 ≤ Shape.pt g (Shape.pt g t) := by
  obtain ⟨y, k, _⟩ := kt
  obtain ⟨y1, y2, y3, _⟩ := (Shape.law_K k).mp (G t (by omega) tn)
  rw [Shape.pt_K k]
  exact Shape.nfs_ge G y3 (by omega) (by omega)

private theorem case_tape_K {g : ℕ → Shape.Kd} {n b : ℕ} (G : Shape.Good g (n + 1))
    (h3 : 3 ≤ n) (e : g n = .K b) : Raw.case (Shape.tape g n) = .M := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨⟨Q, hc⟩, _⟩ := Shape.step_K (by omega) G e
  obtain ⟨b3, bn, nf, _⟩ := (Shape.law_K e).mp (G (m + 1) (by omega) (by omega))
  refine case_tape_M_of_copied h3 (by simp [hc]) ?_
  rw [Shape.row_K e]; exact Shape.nfs_ge (G.mono (by omega)) nf (by omega) bn

private theorem case_tape_F {g : ℕ → Shape.Kd} {n z : ℕ} (G : Shape.Good g (n + 1))
    (h3 : 3 ≤ n) (e : g n = .F z) : Raw.case (Shape.tape g n) = .M := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, hc, _⟩ := Shape.step_F (by omega) G e
  obtain ⟨z3, zn, kz, _⟩ := (Shape.law_F e).mp (G (m + 1) (by omega) (by omega))
  refine case_tape_M_of_copied h3 (by simp [hc]) ?_
  rw [Shape.row_F e]; exact key_head_ge G z3 (by omega) kz

private theorem case_tape_S {g : ℕ → Shape.Kd} {n t z : ℕ} (G : Shape.Good g (n + 1))
    (h3 : 3 ≤ n) (e : g n = .S t z) : Raw.case (Shape.tape g n) = .M := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, hc, _⟩ := Shape.step_S (by omega) G e
  obtain ⟨t3, tz, zn, kt, _⟩ := (Shape.law_S e).mp (G (m + 1) (by omega) (by omega))
  refine case_tape_M_of_copied h3 (by simp [hc]) ?_
  rw [Shape.row_S e]; exact key_head_ge G t3 (by omega) kt

private theorem case_tape_V {g : ℕ → Shape.Kd} {n : ℕ} (G : Shape.Good g (n + 1))
    (h3 : 3 ≤ n) (e : g n = .V) : Raw.case (Shape.tape g n) = .M := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, hc, _⟩ := Shape.step_V (by omega) G e
  obtain ⟨v1, t, _, v3⟩ := (Shape.law_V e).mp (G (m + 1) (by omega) (by omega))
  obtain ⟨t3, tz, kt, _⟩ := (Shape.law_F v3).mp (G _ (by omega) (by omega))
  refine case_tape_M_of_copied h3 (by simp [hc]) ?_
  rw [Shape.row_V e, Shape.pt_F v3]; exact key_head_ge G t3 (by omega) kt

private theorem case_tape_ne_del {g : ℕ → Shape.Kd} {n : ℕ} (G : Shape.Good g (n + 1))
    (h3 : 3 ≤ n) : Raw.case (Shape.tape g n) ≠ .del := by
  cases e : g n with
  | B => have := (Shape.law_B e).mp (G n (by omega) (by omega)); omega
  | R => rw [case_tape_R G h3 e]; decide
  | N a => rw [case_tape_N G h3 e]; decide
  | K b => rw [case_tape_K G h3 e]; decide
  | F z => rw [case_tape_F G h3 e]; decide
  | S t z => rw [case_tape_S G h3 e]; decide
  | V => rw [case_tape_V G h3 e]; decide

private theorem M_tape_extends {g : ℕ → Shape.Kd} {n : ℕ} {Q : Pat}
    (G : Shape.Good g (n + 1)) (h3 : 3 ≤ n) (hc : Raw.case (Shape.tape g n) = .M)
    (hM : TrackA.Raw.M (Shape.tape g n) = some Q) :
    ∃ h n', Q = Shape.tape h n' ∧ Shape.Good h (n' + 1) ∧ n ≤ n' ∧ ∀ i < n, h i = g i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases e : g (m + 1) with
  | B => have := (Shape.law_B e).mp (G (m + 1) (by omega) (by omega)); omega
  | R => rw [case_tape_R G h3 e] at hc; cases hc
  | N a => rw [case_tape_N G h3 e] at hc; cases hc
  | K b =>
    by_cases hF : ∃ a, g b = .F a
    · obtain ⟨a, hf⟩ := hF
      obtain ⟨hb, hm, hG⟩ := step_KF_exact (by omega) G e hf
      subst hb
      obtain rfl := Option.some.inj (hM.symm.trans hm)
      exact ⟨_, b + 2, rfl, hG, by omega, fun i hi => if_pos hi⟩
    · have hF' : ∀ a, g b ≠ .F a := fun a h => hF ⟨a, h⟩
      obtain ⟨k', _, _, hm, hG⟩ := step_K_nonF_exact (by omega) G e hF'
      obtain ⟨_, bn, _⟩ := (Shape.law_K e).mp (G (m + 1) (by omega) (by omega))
      obtain rfl := Option.some.inj (hM.symm.trans hm)
      exact ⟨_, m + (m + 1 - b), rfl, hG, by omega, fun i hi => Shape.glue_old hi⟩
  | F z =>
    obtain ⟨st, k', _, hst, _, _, _, hm, hG⟩ := step_F_exact (by omega) G e
    obtain rfl := Option.some.inj (hM.symm.trans hm)
    exact ⟨_, m + (z - st), rfl, hG, by omega, fun i hi => Shape.glue_old hi⟩
  | S t z =>
    obtain ⟨st, k', _, hst, _, _, _, hm, hG⟩ := step_S_exact (by omega) G e
    obtain rfl := Option.some.inj (hM.symm.trans hm)
    exact ⟨_, m + (t - st), rfl, hG, by omega, fun i hi => Shape.glue_old hi⟩
  | V =>
    obtain ⟨t, _, _, ht, _, hm, hG⟩ := step_V_exact (by omega) G e
    obtain rfl := Option.some.inj (hM.symm.trans hm)
    exact ⟨_, m + (m - 1 - t), rfl, hG, by omega, fun i hi => Shape.glue_old hi⟩

private theorem tape_prefix_lt {g : ℕ → Shape.Kd} {n m : ℕ} {β : O}
    (G : Shape.Good g (n + 1)) (hr : HasRankRaw (Shape.tape g n) β)
    (h2 : 2 ≤ m) (hmn : m < n) :
    ∃ α, HasRankRaw (Shape.tape g m) α ∧ α < β := by
  generalize hp : Shape.tape g n = P at hr
  induction hr generalizing g n m with
  | zero hc =>
    subst hp
    have hlen : (Shape.tape g n).length = n := Shape.tape_length
    have : n = 2 := by
      unfold Raw.case at hc
      by_cases h1 : (Shape.tape g n).length = 2
      · omega
      · rw [if_neg h1] at hc
        by_cases h2 : copied (Shape.tape g n) = none
        · rw [if_pos h2] at hc; cases hc
        · rw [if_neg h2] at hc
          unfold Raw.kind at hc
          rw [if_neg h1] at hc
          split at hc <;> [cases hc; split at hc <;> [cases hc; split at hc <;> cases hc]]
    omega
  | del hc _ _ =>
    subst hp
    exact absurd hc (case_tape_ne_del G (by omega))
  | succ hc hsub ih =>
    subst hp
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Shape.tape_dropLast] at hsub
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmn) with hlt | rfl
    · obtain ⟨α, hα, hlt'⟩ := ih (G.mono (by omega)) h2 hlt Shape.tape_dropLast.symm
      exact ⟨α, hα, hlt'.trans (Order.lt_succ _)⟩
    · exact ⟨_, hsub, Order.lt_succ _⟩
  | trans hc hM hsub ih =>
    subst hp
    obtain ⟨h, n', rfl, hG, hnn', hEq⟩ := M_tape_extends G (by omega) hc hM
    obtain ⟨α, hα, hlt⟩ := ih hG h2 (by omega) rfl
    have heq : Shape.tape h m = Shape.tape g m :=
      Shape.tape_old (G.mono (by omega)) (fun i hi => hEq i (by omega))
    exact ⟨α, heq ▸ hα, hlt⟩
  | lim f q hc hq hsub ih =>
    subst hp
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    cases e : g (n' + 1) with
    | B => have := (Shape.law_B e).mp (G (n' + 1) (by omega) (by omega)); omega
    | R => rw [case_tape_R G (by omega) e] at hc; cases hc
    | K _ => rw [case_tape_K G (by omega) e] at hc; cases hc
    | F _ => rw [case_tape_F G (by omega) e] at hc; cases hc
    | S _ _ => rw [case_tape_S G (by omega) e] at hc; cases hc
    | V => rw [case_tape_V G (by omega) e] at hc; cases hc
    | N a =>
      obtain ⟨a3, an, fr⟩ := (Shape.law_N e).mp (G (n' + 1) (by omega) (by omega))
      have hE0 := hq 0
      rw [Shape.tape_succ, Shape.row_N e, E_concat] at hE0
      simp only [Eiter, Option.bind_eq_some_iff] at hE0
      obtain ⟨r, hr0, hrq⟩ := hE0
      obtain rfl := Option.some.inj hrq
      let h := fun i => if i < n' + 1 then g i else (g (i - (n' + 1 - a))).up a (n' + 1 - a)
      have ⟨hE, hG, _⟩ := round_step_exact (G.mono (by omega)) fr.wide a3 an
      have hq0 := Option.some.inj (hr0.symm.trans hE)
      obtain ⟨α, hα, hlt⟩ := ih 0 hG h2 (by omega) hq0.symm
      have heq : Shape.tape h m = Shape.tape g m :=
        Shape.tape_old (G.mono (by omega)) (fun i hi => if_pos (by omega))
      exact ⟨α, heq ▸ hα, hlt.trans_le (Ordinal.le_iSup f 0)⟩

private theorem tape_prefix_le {g : ℕ → Shape.Kd} {n m : ℕ} {β : O}
    (G : Shape.Good g (n + 1)) (hr : HasRankRaw (Shape.tape g n) β)
    (h2 : 2 ≤ m) (hmn : m ≤ n) :
    ∃ α, HasRankRaw (Shape.tape g m) α ∧ α ≤ β := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact ⟨β, hr, le_rfl⟩
  · obtain ⟨α, hα, h⟩ := tape_prefix_lt G hr h2 hlt
    exact ⟨α, hα, h.le⟩

private theorem S_to_N : ∀ t, ∀ {g : ℕ → Shape.Kd} {n z : ℕ} {β : O},
    Shape.Good g (n + 1) → 3 ≤ n → g n = .S t z → HasRankRaw (Shape.tape g n) β →
    ∃ h β', Shape.Good h (n + 1) ∧ (∀ i < n, h i = g i) ∧ h n = .N z ∧
      HasRankRaw (Shape.tape h n) β' ∧ β' ≤ β := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro g n z β G h3 e hr
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨st, k', hk, hst, hnf, hkind, _, hM, hG⟩ := step_S_exact (by omega) G e
    have hc : Raw.case (Shape.tape g (m + 1)) = .M := case_tape_S G h3 e
    have hrM : HasRankRaw (Shape.tape (Shape.glue g st (m + 1 - st) (m + 1) k') (m + (t - st))) β := by
      cases hr with
      | zero hc' => rw [hc] at hc'; cases hc'
      | del hc' _ => rw [hc] at hc'; cases hc'
      | succ hc' _ => rw [hc] at hc'; cases hc'
      | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
      | trans _ hM' hsub =>
        obtain rfl := Option.some.inj (hM.symm.trans hM')
        exact hsub
    obtain ⟨β1, hr1, hle1⟩ := tape_prefix_le (m := m + 1) hG hrM (by omega) (by omega)
    let h1 := Shape.glue g st (m + 1 - st) (m + 1) k'
    have hG1 : Shape.Good h1 (m + 1 + 1) := hG.mono (by omega)
    have hOld : ∀ i < m + 1, h1 i = g i := fun i hi => Shape.glue_old hi
    rcases hkind with ⟨a, _, rfl⟩ | ⟨u, a, hSu, rfl⟩
    · exact ⟨h1, β1, hG1, hOld, Shape.glue_at, hr1, hle1⟩
    · have hu : u < t := by
        obtain ⟨t3, tz, zn, _⟩ := (Shape.law_S e).mp (G (m + 1) (by omega) (by omega))
        obtain ⟨s3, _, _⟩ := (Shape.law_K hk).mp (G t (by omega) (by omega))
        obtain ⟨_, ua, as, _⟩ := (Shape.law_S hSu).mp (G st (by omega) (by omega))
        omega
      obtain ⟨h2, β2, hG2, hOld2, hN2, hr2, hle2⟩ := ih u hu hG1 h3 Shape.glue_at hr1
      exact ⟨h2, β2, hG2, fun i hi => (hOld2 i hi).trans (hOld i hi), hN2, hr2, hle2.trans hle1⟩


/-! ## 3. Monotone shape embedding `Emb` and rank monotonicity `emb_rank` -/

private def Match (φ : ℕ → ℕ) : Shape.Kd → Shape.Kd → Prop
  | .B, _ => True
  | .R, _ => True
  | .N a, k₂ => k₂ = .N (φ a) ∨ ∃ t, k₂ = .S t (φ a)
  | .K b, .K b' => b' = φ b
  | .F z, .F z' => z' = φ z
  | .S t z, .S t' z' => t' = φ t ∧ z' = φ z
  | .V, .V => True
  | _, _ => False

private theorem Match.congr {φ ψ : ℕ → ℕ} {g : ℕ → Shape.Kd} {i : ℕ} {k₂ : Shape.Kd}
    (L : Shape.Law g i) (hEq : ∀ x, 3 ≤ x → x < i → φ x = ψ x)
    (hm : Match φ (g i) k₂) : Match ψ (g i) k₂ := by
  cases e : g i with
  | B => trivial
  | R => trivial
  | N a =>
    rw [e] at hm
    obtain ⟨a3, ai, _⟩ := (Shape.law_N e).mp L
    simpa [Match, hEq a a3 ai] using hm
  | K b =>
    rw [e] at hm
    obtain ⟨b3, bi, _⟩ := (Shape.law_K e).mp L
    cases k₂ <;> simp_all [Match, hEq b b3 bi]
  | F z =>
    rw [e] at hm
    obtain ⟨z3, zi, _⟩ := (Shape.law_F e).mp L
    cases k₂ <;> simp_all [Match, hEq z z3 zi]
  | S t z =>
    rw [e] at hm
    obtain ⟨t3, tz, zi, _⟩ := (Shape.law_S e).mp L
    cases k₂ <;> simp_all [Match, hEq t t3 (by omega), hEq z (by omega) zi]
  | V =>
    rw [e] at hm
    cases k₂ <;> simp_all [Match]

private theorem Match.up {φ φ' : ℕ → ℕ} {g : ℕ → Shape.Kd} {i a₁ d₁ a₂ d₂ : ℕ} {k₂ : Shape.Kd}
    (L : Shape.Law g i)
    (hup : ∀ x, 3 ≤ x → x < i →
      φ' (if x < a₁ then x else x + d₁) = if φ x < a₂ then φ x else φ x + d₂)
    (hm : Match φ (g i) k₂) :
    Match φ' ((g i).up a₁ d₁) (k₂.up a₂ d₂) := by
  cases e : g i with
  | B => trivial
  | R => trivial
  | N x =>
    rw [e] at hm
    obtain ⟨x3, xi, _⟩ := (Shape.law_N e).mp L
    rcases hm with rfl | ⟨t, rfl⟩
    · left; simp [Shape.Kd.up, Shape.up, hup x x3 xi]
    · right; exact ⟨Shape.up a₂ d₂ t, by simp [Shape.Kd.up, Shape.up, hup x x3 xi]⟩
  | K b =>
    rw [e] at hm
    obtain ⟨b3, bi, _⟩ := (Shape.law_K e).mp L
    cases k₂ with
    | K b' =>
      simp only [Match] at hm; subst hm
      simp [Match, Shape.Kd.up, Shape.up, hup b b3 bi]
    | _ => exact hm.elim
  | F z =>
    rw [e] at hm
    obtain ⟨z3, zi, _⟩ := (Shape.law_F e).mp L
    cases k₂ with
    | F z' =>
      simp only [Match] at hm; subst hm
      simp [Match, Shape.Kd.up, Shape.up, hup z z3 zi]
    | _ => exact hm.elim
  | S t z =>
    rw [e] at hm
    obtain ⟨t3, tz, zi, _⟩ := (Shape.law_S e).mp L
    cases k₂ with
    | S t' z' =>
      simp only [Match] at hm; rcases hm with ⟨rfl, rfl⟩
      simp [Match, Shape.Kd.up, Shape.up, hup t t3 (by omega), hup z (by omega) zi]
    | _ => exact hm.elim
  | V =>
    rw [e] at hm
    cases k₂ <;> simp_all [Match, Shape.Kd.up]

private structure EmbData (g₁ : ℕ → Shape.Kd) (n₁ : ℕ) (g₂ : ℕ → Shape.Kd) (n₂ : ℕ) where
  G₁ : Shape.Good g₁ (n₁ + 1)
  G₂ : Shape.Good g₂ (n₂ + 1)
  h3 : 3 ≤ n₁
  φ : ℕ → ℕ
  strict : ∀ i j, 3 ≤ i → i < j → j ≤ n₁ → φ i < φ j
  ge3 : 3 ≤ φ 3
  top : φ n₁ = n₂
  match_at : ∀ i, 3 ≤ i → i ≤ n₁ → Match φ (g₁ i) (g₂ (φ i))
  adj_V : ∀ i, 3 ≤ i → i ≤ n₁ → g₁ i = .V → φ (i - 1) = φ i - 1 ∧ φ (i - 2) = φ i - 2

private def Emb (g₁ : ℕ → Shape.Kd) (n₁ : ℕ) (g₂ : ℕ → Shape.Kd) (n₂ : ℕ) : Prop :=
  Nonempty (EmbData g₁ n₁ g₂ n₂)

private theorem EmbData.mono {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ : ℕ}
    (E : EmbData g₁ n₁ g₂ n₂) {i j : ℕ} (hi : 3 ≤ i) (hij : i ≤ j) (hj : j ≤ n₁) :
    E.φ i ≤ E.φ j := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (E.strict i j hi hlt hj).le

private theorem EmbData.ge3_at {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ : ℕ}
    (E : EmbData g₁ n₁ g₂ n₂) {i : ℕ} (hi : 3 ≤ i) (hn : i ≤ n₁) : 3 ≤ E.φ i :=
  E.ge3.trans (E.mono le_rfl hi hn)

private theorem EmbData.le_top {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ : ℕ}
    (E : EmbData g₁ n₁ g₂ n₂) {i : ℕ} (hi : 3 ≤ i) (hn : i ≤ n₁) : E.φ i ≤ n₂ :=
  (E.mono hi hn le_rfl).trans_eq E.top

private theorem EmbData.lt_top {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ : ℕ}
    (E : EmbData g₁ n₁ g₂ n₂) {i : ℕ} (hi : 3 ≤ i) (hn : i < n₁) : E.φ i < n₂ :=
  (E.strict i n₁ hi hn le_rfl).trans_eq E.top

private def EmbData.prefix {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ m : ℕ}
    (E : EmbData g₁ n₁ g₂ n₂) (hm3 : 3 ≤ m) (hmn : m ≤ n₁) :
    EmbData g₁ m g₂ (E.φ m) where
  G₁ := E.G₁.mono (by omega)
  G₂ := E.G₂.mono (by have := E.le_top hm3 hmn; omega)
  h3 := hm3
  φ := E.φ
  strict := fun i j hi hij hj => E.strict i j hi hij (hj.trans hmn)
  ge3 := E.ge3
  top := rfl
  match_at := fun i hi hm => E.match_at i hi (hm.trans hmn)
  adj_V := fun i hi hm hv => E.adj_V i hi (hm.trans hmn) hv

private theorem EmbData.step_glue {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ st₁ en₁ : ℕ} {k₁' k₂' : Shape.Kd}
    (E : EmbData g₁ n₁ g₂ n₂)
    (hs3 : 3 ≤ st₁) (hse : st₁ < en₁) (hen : en₁ ≤ n₁)
    (hkV : k₁' ≠ .V) (hnv : st₁ + 1 < en₁ → g₁ (st₁ + 1) ≠ .V)
    (G₁' : Shape.Good (Shape.glue g₁ st₁ (n₁ - st₁) n₁ k₁') (n₁ - 1 + (en₁ - st₁) + 1))
    (G₂' : Shape.Good (Shape.glue g₂ (E.φ st₁) (n₂ - E.φ st₁) n₂ k₂')
      (n₂ - 1 + (E.φ en₁ - E.φ st₁) + 1))
    (hm' : Match (fun i => if i < n₁ then E.φ i else if i = n₁ then n₂ else
        E.φ (i - (n₁ - st₁)) + (n₂ - E.φ st₁)) k₁' k₂') :
    let st₂ := E.φ st₁
    let en₂ := E.φ en₁
    let d₁ := n₁ - st₁
    let d₂ := n₂ - st₂
    let φ' := fun i => if i < n₁ then E.φ i else if i = n₁ then n₂ else E.φ (i - d₁) + d₂
    let n₁' := n₁ - 1 + (en₁ - st₁)
    φ' n₁' ≤ n₂ - 1 + (en₂ - st₂) ∧
    Emb (Shape.glue g₁ st₁ d₁ n₁ k₁') n₁' (Shape.glue g₂ st₂ d₂ n₂ k₂') (φ' n₁') := by
  intro st₂ en₂ d₁ d₂ φ' n₁'
  have hst₂_lt_en₂ : st₂ < en₂ := E.strict st₁ en₁ hs3 hse hen
  have hen₂_le : en₂ ≤ n₂ := E.le_top (by omega) hen
  have hst₂_lt_n₂ : st₂ < n₂ := hst₂_lt_en₂.trans_le hen₂_le
  have hst₂_ge3 : 3 ≤ st₂ := E.ge3_at hs3 (by omega)
  have hφ'_le : φ' n₁' ≤ n₂ - 1 + (en₂ - st₂) := by
    by_cases h1 : n₁' = n₁
    · simp only [φ', h1, lt_irrefl, ↓reduceIte]; omega
    · have hgt : n₁ < n₁' := by omega
      simp only [φ', show ¬ n₁' < n₁ by omega, show ¬ n₁' = n₁ by omega, ↓reduceIte]
      have hsub : n₁' - d₁ = en₁ - 1 := by omega
      rw [hsub]
      have hlt : E.φ (en₁ - 1) < en₂ := E.strict (en₁ - 1) en₁ (by omega) (by omega) hen
      omega
  refine ⟨hφ'_le, ⟨{
    G₁ := G₁'
    G₂ := G₂'.mono (by omega)
    h3 := by omega
    φ := φ'
    strict := fun i j hi hij hj => by
      by_cases hjn : j < n₁
      · simp only [φ', show i < n₁ by omega, hjn, ↓reduceIte]
        exact E.strict i j hi hij (by omega)
      · by_cases hje : j = n₁
        · simp only [φ', hje, show i < n₁ by omega, lt_irrefl, ↓reduceIte]
          exact E.lt_top hi (by omega)
        · have hjgt : n₁ < j := by omega
          have hj_lo : st₁ < j - d₁ := by omega
          have hj_hi : j - d₁ < en₁ := by omega
          have hst_lt : st₂ < E.φ (j - d₁) := E.strict st₁ (j - d₁) hs3 hj_lo (by omega)
          by_cases hin : i < n₁
          · simp only [φ', hin, show ¬ j < n₁ by omega, hje, ↓reduceIte]
            have := E.lt_top hi hin; omega
          · by_cases hie : i = n₁
            · simp only [φ', hie, lt_irrefl, show ¬ j < n₁ by omega, hje, ↓reduceIte]
              omega
            · simp only [φ', hin, hie, show ¬ j < n₁ by omega, hje, ↓reduceIte]
              have := E.strict (i - d₁) (j - d₁) (by omega) (by omega) (by omega)
              omega
    ge3 := by
      by_cases h3n : 3 < n₁
      · simp only [φ', h3n, ↓reduceIte]; exact E.ge3
      · have hn3 : n₁ = 3 := by omega
        subst hn3
        simp only [φ', lt_irrefl, ↓reduceIte]; exact E.top ▸ E.ge3
    top := rfl
    match_at := fun i hi hin => by
      by_cases hil : i < n₁
      · simp only [φ', hil, ↓reduceIte]
        rw [Shape.glue_old hil, Shape.glue_old (E.lt_top hi hil)]
        exact (E.match_at i hi (by omega)).congr (E.G₁ i (by omega) (by omega))
          (fun x _ hxi => by simp [show x < n₁ by omega])
      · by_cases hie : i = n₁
        · subst hie
          simp only [φ', lt_irrefl, ↓reduceIte]
          rw [Shape.glue_at, Shape.glue_at]
          exact hm'
        · have higt : n₁ < i := by omega
          simp only [φ', hil, hie, ↓reduceIte]
          have hsh₁ : st₁ + d₁ = n₁ := by omega
          have hsh₂ : st₂ + d₂ = n₂ := by omega
          have hj_lo : st₁ < i - d₁ := by omega
          have hj_hi : i - d₁ < en₁ := by omega
          have hi_eq : i = (i - d₁) + d₁ := by omega
          have hφj_gt : st₂ < E.φ (i - d₁) := E.strict st₁ (i - d₁) hs3 hj_lo (by omega)
          conv_lhs => rw [hi_eq]
          rw [Shape.glue_new hsh₁ hj_lo, Shape.glue_new hsh₂ hφj_gt]
          exact (E.match_at (i - d₁) (by omega) (by omega)).up
            (E.G₁ (i - d₁) (by omega) (by omega)) fun x hx3 hxj => by
              by_cases hxs : x < st₁
              · have hxs₂ : E.φ x < st₂ := E.strict x st₁ hx3 hxs (by omega)
                rw [if_pos hxs, if_pos hxs₂]
                simp only [show x < n₁ by omega, ↓reduceIte]
              · have hxs₂ : ¬ E.φ x < st₂ := not_lt.mpr (E.mono hs3 (by omega) (by omega))
                rw [if_neg hxs, if_neg hxs₂]
                by_cases hxe : x = st₁
                · rw [hxe]
                  simp only [show st₁ + d₁ = n₁ by omega, lt_irrefl, ↓reduceIte]
                  omega
                · simp only [show ¬ x + d₁ < n₁ by omega, show ¬ x + d₁ = n₁ by omega, ↓reduceIte,
                    Nat.add_sub_cancel]
    adj_V := fun i hi hin hV => by
      by_cases hil : i < n₁
      · rw [Shape.glue_old hil] at hV
        obtain ⟨h1, h2⟩ := E.adj_V i hi (by omega) hV
        simp only [φ', hil, show i - 1 < n₁ by omega, show i - 2 < n₁ by omega, ↓reduceIte]
        exact ⟨h1, h2⟩
      · by_cases hie : i = n₁
        · subst hie; rw [Shape.glue_at] at hV; exact (hkV hV).elim
        · have higt : n₁ < i := by omega
          have hsh₁ : st₁ + d₁ = n₁ := by omega
          have hj_lo : st₁ < i - d₁ := by omega
          have hj_hi : i - d₁ < en₁ := by omega
          have hi_eq : i = (i - d₁) + d₁ := by omega
          rw [hi_eq, Shape.glue_new hsh₁ hj_lo] at hV
          have hj_lo : st₁ < i - d₁ := by omega
          have hj_hi : i - d₁ < en₁ := by omega
          have hjV : g₁ (i - d₁) = .V := by
            cases h : g₁ (i - d₁) <;> simp [h, Shape.Kd.up] at hV; rfl
          have hjne : i - d₁ ≠ st₁ + 1 := fun heq => hnv (by omega) (heq ▸ hjV)
          have hj2 : st₁ + 2 ≤ i - d₁ := by omega
          obtain ⟨h1, h2⟩ := E.adj_V (i - d₁) (by omega) (by omega) hjV
          have hφj_gt : st₂ < E.φ (i - d₁) := E.strict st₁ (i - d₁) hs3 hj_lo (by omega)
          simp only [φ', hil, hie, show ¬ i - 1 < n₁ by omega, show ¬ i - 1 = n₁ by omega, ↓reduceIte]
          have hsub1 : i - 1 - d₁ = i - d₁ - 1 := by omega
          have hsub2 : i - 2 - d₁ = i - d₁ - 2 := by omega
          constructor
          · rw [hsub1, h1]; omega
          · by_cases h2e : i - 2 = n₁
            · simp only [h2e, lt_irrefl, ↓reduceIte]
              have hjs : i - d₁ - 2 = st₁ := by omega
              rw [hjs] at h2
              have hst₂ : E.φ st₁ + d₂ = n₂ := by omega
              omega
            · simp only [show ¬ i - 2 < n₁ by omega, h2e, ↓reduceIte, hsub2, h2]
              omega
  }⟩⟩

private structure EmbLe (g₁ : ℕ → Shape.Kd) (n₁ : ℕ) (g₂ : ℕ → Shape.Kd) (n₂ : ℕ) where
  G₁ : Shape.Good g₁ (n₁ + 1)
  G₂ : Shape.Good g₂ (n₂ + 1)
  h3 : 3 ≤ n₁
  φ : ℕ → ℕ
  strict : ∀ i j, 3 ≤ i → i < j → j ≤ n₁ → φ i < φ j
  ge3 : 3 ≤ φ 3
  top_le : φ n₁ ≤ n₂
  match_at : ∀ i, 3 ≤ i → i ≤ n₁ → Match φ (g₁ i) (g₂ (φ i))
  adj_V : ∀ i, 3 ≤ i → i ≤ n₁ → g₁ i = .V → φ (i - 1) = φ i - 1 ∧ φ (i - 2) = φ i - 2

private theorem EmbLe.mono {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ : ℕ}
    (E : EmbLe g₁ n₁ g₂ n₂) {i j : ℕ} (hi : 3 ≤ i) (hij : i ≤ j) (hj : j ≤ n₁) :
    E.φ i ≤ E.φ j := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (E.strict i j hi hlt hj).le

private theorem EmbLe.ge3_at {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ : ℕ}
    (E : EmbLe g₁ n₁ g₂ n₂) {i : ℕ} (hi : 3 ≤ i) (hn : i ≤ n₁) : 3 ≤ E.φ i :=
  E.ge3.trans (E.mono le_rfl hi hn)

private theorem EmbLe.le_top {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ : ℕ}
    (E : EmbLe g₁ n₁ g₂ n₂) {i : ℕ} (hi : 3 ≤ i) (hn : i ≤ n₁) : E.φ i ≤ n₂ :=
  (E.mono hi hn le_rfl).trans E.top_le

private theorem EmbLe.toEmb {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ : ℕ}
    (E : EmbLe g₁ n₁ g₂ n₂) : Emb g₁ n₁ g₂ (E.φ n₁) :=
  ⟨{
    G₁ := E.G₁
    G₂ := E.G₂.mono (by have := E.top_le; omega)
    h3 := E.h3
    φ := E.φ
    strict := E.strict
    ge3 := E.ge3
    top := rfl
    match_at := E.match_at
    adj_V := E.adj_V
  }⟩

private theorem EmbLe.step_round {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ a₁ : ℕ}
    (E : EmbLe g₁ n₁ g₂ n₂) (ha3 : 3 ≤ a₁) (han : a₁ < n₁ + 1)
    (W₁ : Shape.Wide g₁ a₁ (n₁ + 1)) (W₂ : Shape.Wide g₂ (E.φ a₁) (n₂ + 1)) :
    let a₂ := E.φ a₁
    let d₁ := n₁ + 1 - a₁
    let d₂ := n₂ + 1 - a₂
    let h₁ := fun i => if i < n₁ + 1 then g₁ i else (g₁ (i - d₁)).up a₁ d₁
    let h₂ := fun i => if i < n₂ + 1 then g₂ i else (g₂ (i - d₂)).up a₂ d₂
    ∃ E' : EmbLe h₁ (n₁ + d₁) h₂ (n₂ + d₂), E'.φ a₁ = E.φ a₁ := by
  intro a₂ d₁ d₂ h₁ h₂
  let φ' := fun i => if i < n₁ + 1 then E.φ i else E.φ (i - d₁) + d₂
  have ha₂3 : 3 ≤ a₂ := E.ge3_at ha3 (by omega)
  have ha₂n : a₂ < n₂ + 1 := by have := E.le_top ha3 (by omega); omega
  have h1 := round_step_exact E.G₁ W₁ ha3 han
  have h2 := round_step_exact E.G₂ W₂ ha₂3 ha₂n
  refine ⟨{
    G₁ := h1.2.1
    G₂ := h2.2.1
    h3 := by omega
    φ := φ'
    strict := fun i j hi hij hj => by
      by_cases hjn : j < n₁ + 1
      · simp only [φ', show i < n₁ + 1 by omega, hjn, ↓reduceIte]
        exact E.strict i j hi hij (by omega)
      · by_cases hin : i < n₁ + 1
        · simp only [φ', hin, hjn, ↓reduceIte]
          have h1' := E.le_top hi (by omega)
          have h2' := E.mono ha3 (show a₁ ≤ j - d₁ by omega) (show j - d₁ ≤ n₁ by omega)
          omega
        · simp only [φ', hin, hjn, ↓reduceIte]
          have := E.strict (i - d₁) (j - d₁) (by omega) (by omega) (by omega)
          omega
    ge3 := by simp only [φ', show 3 < n₁ + 1 by omega, ↓reduceIte]; exact E.ge3
    top_le := by
      simp only [φ', show ¬ n₁ + d₁ < n₁ + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      have := E.top_le; omega
    match_at := fun i hi hin => by
      by_cases hil : i < n₁ + 1
      · simp only [φ', hil, ↓reduceIte]
        have hil₂ : E.φ i < n₂ + 1 := by have := E.le_top hi (by omega); omega
        simp only [h₁, h₂, hil, hil₂, ↓reduceIte]
        exact (E.match_at i hi (by omega)).congr (E.G₁ i (by omega) (by omega))
          (fun x _ hxi => by simp [show x < n₁ + 1 by omega])
      · simp only [φ', hil, ↓reduceIte]
        have hj_ge : a₁ ≤ i - d₁ := by omega
        have hj_le : i - d₁ ≤ n₁ := by omega
        have hφj_ge : a₂ ≤ E.φ (i - d₁) := E.mono ha3 hj_ge hj_le
        have hil₂ : ¬ E.φ (i - d₁) + d₂ < n₂ + 1 := by omega
        simp only [h₁, h₂, hil, hil₂, ↓reduceIte, Nat.add_sub_cancel]
        exact (E.match_at (i - d₁) (by omega) hj_le).up
          (E.G₁ (i - d₁) (by omega) (by omega)) fun x hx3 hxj => by
            by_cases hxa : x < a₁
            · have hxa₂ : E.φ x < a₂ := E.strict x a₁ hx3 hxa (by omega)
              rw [if_pos hxa, if_pos hxa₂]
              simp only [show x < n₁ + 1 by omega, ↓reduceIte]
            · have hxa₂ : ¬ E.φ x < a₂ := not_lt.mpr (E.mono ha3 (by omega) (by omega))
              rw [if_neg hxa, if_neg hxa₂]
              simp only [show ¬ x + d₁ < n₁ + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    adj_V := fun i hi hin hV => by
      by_cases hil : i < n₁ + 1
      · simp only [h₁, hil, ↓reduceIte] at hV
        obtain ⟨h1', h2'⟩ := E.adj_V i hi (by omega) hV
        simp only [φ', hil, show i - 1 < n₁ + 1 by omega, show i - 2 < n₁ + 1 by omega, ↓reduceIte]
        exact ⟨h1', h2'⟩
      · simp only [h₁, hil, ↓reduceIte] at hV
        have hjV : g₁ (i - d₁) = .V := by
          cases h : g₁ (i - d₁) <;> simp [h, Shape.Kd.up] at hV; rfl
        have hj_ge : a₁ ≤ i - d₁ := by omega
        have hj_le : i - d₁ ≤ n₁ := by omega
        have hj_ne0 : i - d₁ ≠ a₁ := fun heq => W₁.1 (heq ▸ hjV)
        have hj_ne1 : i - d₁ ≠ a₁ + 1 := fun heq => by
          obtain ⟨_, t, es, ef⟩ := (Shape.law_V hjV).mp (E.G₁ (i - d₁) (by omega) (by omega))
          rw [show i - d₁ - 1 = a₁ by omega] at es
          exact W₁.gap t (i - d₁ - 2) es (by omega) (heq ▸ hjV)
        have hj2 : a₁ + 2 ≤ i - d₁ := by omega
        obtain ⟨h1', h2'⟩ := E.adj_V (i - d₁) (by omega) hj_le hjV
        simp only [φ', hil, show ¬ i - 1 < n₁ + 1 by omega, show ¬ i - 2 < n₁ + 1 by omega, ↓reduceIte]
        have hs1 : i - 1 - d₁ = i - d₁ - 1 := by omega
        have hs2 : i - 2 - d₁ = i - d₁ - 2 := by omega
        have hφj_ge : a₂ ≤ E.φ (i - d₁) := E.mono ha3 hj_ge hj_le
        constructor
        · rw [hs1, h1']; omega
        · rw [hs2, h2']; omega
  }, by simp only [φ', han, ↓reduceIte]⟩

private theorem EmbLe.step_Eiter : ∀ (k : ℕ) {g₁ g₂ : ℕ → Shape.Kd} {n₁ n₂ a₁ : ℕ}
    (E : EmbLe g₁ n₁ g₂ n₂), 3 ≤ a₁ → a₁ < n₁ + 1 →
    Shape.Wide g₁ a₁ (n₁ + 1) → Shape.Wide g₂ (E.φ a₁) (n₂ + 1) →
    ∃ h₁ n₁' h₂ n₂',
      Eiter a₁ k (Shape.tape g₁ n₁) = some (Shape.tape h₁ n₁') ∧
      Eiter (E.φ a₁) k (Shape.tape g₂ n₂) = some (Shape.tape h₂ n₂') ∧
      Nonempty (EmbLe h₁ n₁' h₂ n₂') := by
  intro k
  induction k with
  | zero =>
    intro g₁ g₂ n₁ n₂ a₁ E _ _ _ _
    exact ⟨g₁, n₁, g₂, n₂, rfl, rfl, ⟨E⟩⟩
  | succ k ih =>
    intro g₁ g₂ n₁ n₂ a₁ E ha3 han W₁ W₂
    have ha₂3 : 3 ≤ E.φ a₁ := E.ge3_at ha3 (by omega)
    have ha₂n : E.φ a₁ < n₂ + 1 := by have := E.le_top ha3 (by omega); omega
    let h₂' := fun i => if i < n₂ + 1 then g₂ i else (g₂ (i - (n₂ + 1 - E.φ a₁))).up (E.φ a₁) (n₂ + 1 - E.φ a₁)
    have hr1 := round_step_exact E.G₁ W₁ ha3 han
    have hr2 := round_step_exact E.G₂ W₂ ha₂3 ha₂n
    obtain ⟨E', hφa⟩ := E.step_round ha3 han W₁ W₂
    have W₂' : Shape.Wide h₂' (E'.φ a₁) (n₂ + (n₂ + 1 - E.φ a₁) + 1) := by
      rw [hφa]; exact hr2.2.2
    obtain ⟨h₁, n₁', h₂, n₂', he1, he2, hEmb⟩ :=
      ih E' ha3 (by omega) hr1.2.2 W₂'
    refine ⟨h₁, n₁', h₂, n₂', ?_, ?_, hEmb⟩
    · simp only [Eiter, hr1.1, Option.bind_some]; exact he1
    · simp only [Eiter, hr2.1, Option.bind_some]
      rw [hφa] at he2
      exact he2

private theorem tape_two_rank {g : ℕ → Shape.Kd} :
    HasRankRaw (Shape.tape g 2) 0 := by
  apply HasRankRaw.zero
  unfold Raw.case
  rw [if_pos (by rw [Shape.tape_length])]

private theorem emb_rank {g₁ : ℕ → Shape.Kd} {n₁ : ℕ} {g₂ : ℕ → Shape.Kd} {n₂ : ℕ} {α β : O}
    (hE : Emb g₁ n₁ g₂ n₂)
    (hα : HasRankRaw (Shape.tape g₁ n₁) α) (hβ : HasRankRaw (Shape.tape g₂ n₂) β) :
    α ≤ β := by
  generalize hp : Shape.tape g₁ n₁ = P at hα
  induction hα generalizing g₁ n₁ g₂ n₂ β with
  | zero hc =>
    subst hp
    obtain ⟨E⟩ := hE
    have hlen : (Shape.tape g₁ n₁).length = n₁ := Shape.tape_length
    have : n₁ = 2 := by
      unfold Raw.case at hc
      by_cases h1 : (Shape.tape g₁ n₁).length = 2
      · omega
      · rw [if_neg h1] at hc
        by_cases h2 : copied (Shape.tape g₁ n₁) = none
        · rw [if_pos h2] at hc; cases hc
        · rw [if_neg h2] at hc
          unfold Raw.kind at hc
          rw [if_neg h1] at hc
          split at hc <;> [cases hc; split at hc <;> [cases hc; split at hc <;> cases hc]]
    have := E.h3; omega
  | del hc _ _ =>
    subst hp
    obtain ⟨E⟩ := hE
    exact absurd hc (case_tape_ne_del E.G₁ E.h3)
  | succ hc hsub ih =>
    subst hp
    obtain ⟨E⟩ := hE
    obtain ⟨m₁, rfl⟩ : ∃ m₁, n₁ = m₁ + 1 := ⟨n₁ - 1, by have := E.h3; omega⟩
    have hm₁2 : 2 ≤ m₁ := by have := E.h3; omega
    have h3₂ : 3 ≤ n₂ := E.top ▸ E.ge3_at E.h3 le_rfl
    by_cases hm3 : m₁ = 2
    · subst hm3
      have hr0 : HasRankRaw (Shape.tape g₁ 2) 0 := tape_two_rank
      rw [Shape.tape_dropLast] at hsub
      have ha0 : _ = (0 : O) := hasRankRaw_unique hsub hr0
      rw [ha0]
      obtain ⟨γ, hγ, hlt⟩ := tape_prefix_lt E.G₂ hβ (m := 2) le_rfl (by omega)
      have hγ0 : γ = 0 := hasRankRaw_unique hγ tape_two_rank
      rw [hγ0] at hlt
      exact Order.succ_le_of_lt hlt
    · have hm3' : 3 ≤ m₁ := by omega
      have hφm_lt : E.φ m₁ < n₂ := E.lt_top hm3' (by omega)
      have hφm_ge : 3 ≤ E.φ m₁ := E.ge3_at hm3' (by omega)
      obtain ⟨β', hβ', hlt⟩ := tape_prefix_lt E.G₂ hβ (m := E.φ m₁) (by omega) hφm_lt
      have hle := ih ⟨E.prefix hm3' (by omega)⟩ hβ' Shape.tape_dropLast.symm
      exact Order.succ_le_of_lt (hle.trans_lt hlt)
  | lim f q hc hq hsub ih =>
    subst hp
    obtain ⟨E⟩ := hE
    obtain ⟨m₁, rfl⟩ : ∃ m₁, n₁ = m₁ + 1 := ⟨n₁ - 1, by have := E.h3; omega⟩
    have hm₁2 : 2 ≤ m₁ := by have := E.h3; omega
    cases e₁ : g₁ (m₁ + 1) with
    | B => have := (Shape.law_B e₁).mp (E.G₁ (m₁ + 1) (by omega) (by omega)); omega
    | R => rw [case_tape_R E.G₁ E.h3 e₁] at hc; cases hc
    | K _ => rw [case_tape_K E.G₁ E.h3 e₁] at hc; cases hc
    | F _ => rw [case_tape_F E.G₁ E.h3 e₁] at hc; cases hc
    | S _ _ => rw [case_tape_S E.G₁ E.h3 e₁] at hc; cases hc
    | V => rw [case_tape_V E.G₁ E.h3 e₁] at hc; cases hc
    | N a₁ =>
      obtain ⟨a₁3, a₁n, fr₁⟩ := (Shape.law_N e₁).mp (E.G₁ (m₁ + 1) (by omega) (by omega))
      have hm_top := E.match_at (m₁ + 1) E.h3 le_rfl
      rw [e₁, E.top] at hm_top
      have h3₂ : 3 ≤ n₂ := E.top ▸ E.ge3_at E.h3 le_rfl
      have hstepN : ∀ (g₂' : ℕ → Shape.Kd) (β' : O),
          Shape.Good g₂' (n₂ + 1) → (∀ i < n₂, g₂' i = g₂ i) → g₂' n₂ = .N (E.φ a₁) →
          HasRankRaw (Shape.tape g₂' n₂) β' → β' ≤ β → ⨆ k, f k ≤ β := by
        intro g₂' β' G₂' hOld e₂ hβ' hleβ
        obtain ⟨m₂, rfl⟩ : ∃ m₂, n₂ = m₂ + 1 := ⟨n₂ - 1, by omega⟩
        have hc₂ : Raw.case (Shape.tape g₂' (m₂ + 1)) = .limit := case_tape_N G₂' h3₂ e₂
        obtain ⟨a₂3, a₂n, fr₂⟩ := (Shape.law_N e₂).mp (G₂' (m₂ + 1) (by omega) (by omega))
        cases hβ' with
        | zero hc' => rw [hc₂] at hc'; cases hc'
        | del hc' _ => rw [hc₂] at hc'; cases hc'
        | succ hc' _ => rw [hc₂] at hc'; cases hc'
        | trans hc' _ _ => rw [hc₂] at hc'; cases hc'
        | lim f₂ q₂ _ hq₂ hsub₂ =>
          refine Ordinal.iSup_le fun k => ?_
          have hE₁ : Eiter a₁ (k + 1) (Shape.tape g₁ m₁) = some (q k) := by
            have := hq k
            rw [Shape.tape_succ, Shape.row_N e₁, E_concat] at this
            exact this
          have hE₂ : Eiter (E.φ a₁) (k + 1) (Shape.tape g₂' m₂) = some (q₂ k) := by
            have := hq₂ k
            rw [Shape.tape_succ, Shape.row_N e₂, E_concat] at this
            exact this
          by_cases hm₁2 : m₁ = 2
          · -- a₁ = 3 contradicts a₁ < 3
            omega
          · have hm₁3 : 3 ≤ m₁ := by omega
            have hφm_lt : E.φ m₁ < m₂ + 1 := E.lt_top hm₁3 (by omega)
            let hE_le : EmbLe g₁ m₁ g₂' m₂ := {
              G₁ := E.G₁.mono (by omega)
              G₂ := G₂'.mono (by omega)
              h3 := hm₁3
              φ := E.φ
              strict := fun i j hi hij hj => E.strict i j hi hij (by omega)
              ge3 := E.ge3
              top_le := by omega
              match_at := fun i hi hm => by
                rw [hOld (E.φ i) (E.lt_top hi (by omega))]
                exact E.match_at i hi (by omega)
              adj_V := fun i hi hm hv => E.adj_V i hi (by omega) hv
            }
            obtain ⟨h₁, n₁', h₂, n₂', he1, he2, ⟨E'⟩⟩ :=
              hE_le.step_Eiter (k + 1) a₁3 a₁n fr₁.wide fr₂.wide
            have hq1_eq := Option.some.inj (hE₁.symm.trans he1)
            have hq2_eq := Option.some.inj (hE₂.symm.trans he2)
            have hsub2k := hsub₂ k
            rw [hq2_eq] at hsub2k
            obtain ⟨γ, hγ, hleγ⟩ := tape_prefix_le E'.G₂ hsub2k
              (m := E'.φ n₁') (by have := E'.ge3_at E'.h3 le_rfl; omega) E'.top_le
            exact ((ih k E'.toEmb hγ hq1_eq.symm).trans hleγ).trans
              ((Ordinal.le_iSup f₂ k).trans hleβ)
      rcases hm_top with e₂ | ⟨t₂, e₂⟩
      · exact hstepN g₂ β E.G₂ (fun _ _ => rfl) e₂ hβ le_rfl
      · obtain ⟨g₂', β', G₂', hOld, e₂', hβ', hleβ⟩ := S_to_N t₂ E.G₂ h3₂ e₂ hβ
        exact hstepN g₂' β' G₂' hOld e₂' hβ' hleβ
  | trans hc hM hsub ih =>
    subst hp
    obtain ⟨E⟩ := hE
    obtain ⟨m₁, rfl⟩ : ∃ m₁, n₁ = m₁ + 1 := ⟨n₁ - 1, by have := E.h3; omega⟩
    have hm₁2 : 2 ≤ m₁ := by have := E.h3; omega
    obtain ⟨m₂, rfl⟩ : ∃ m₂, n₂ = m₂ + 1 := ⟨n₂ - 1, by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega⟩
    cases e₁ : g₁ (m₁ + 1) with
    | B => have := (Shape.law_B e₁).mp (E.G₁ (m₁ + 1) (by omega) (by omega)); omega
    | R => rw [case_tape_R E.G₁ E.h3 e₁] at hc; cases hc
    | N _ => rw [case_tape_N E.G₁ E.h3 e₁] at hc; cases hc
    | K b₁ =>
      have hm_top := E.match_at (m₁ + 1) E.h3 le_rfl
      rw [e₁, E.top] at hm_top
      cases e₂ : g₂ (m₂ + 1) with
      | K b₂ =>
        rw [e₂] at hm_top; simp only [Match] at hm_top; subst hm_top
        have hc₂ : Raw.case (Shape.tape g₂ (m₂ + 1)) = .M := case_tape_K E.G₂ (by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega) e₂
        obtain ⟨b₁3, b₁n, _, _, _, _⟩ := (Shape.law_K e₁).mp (E.G₁ (m₁ + 1) (by omega) (by omega))
        by_cases hF : ∃ a₁, g₁ b₁ = .F a₁
        · obtain ⟨a₁, hf₁⟩ := hF
          have hm_b := E.match_at b₁ b₁3 (by omega)
          rw [hf₁] at hm_b
          cases hf₂ : g₂ (E.φ b₁) with
          | F a₂ =>
            rw [hf₂] at hm_b; simp only [Match] at hm_b; subst hm_b
            obtain ⟨hb₁, hM₁, hG₁'⟩ := step_KF_exact (by omega) E.G₁ e₁ hf₁
            obtain ⟨hb₂, hM₂, hG₂'⟩ := step_KF_exact (by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega) E.G₂ e₂ hf₂
            subst b₁
            have hM₁_eq := Option.some.inj (hM.symm.trans hM₁)
            have hβM : HasRankRaw (Shape.tape (fun i => if i < E.φ m₁ + 1 then g₂ i else if i = E.φ m₁ + 1 then .S (E.φ a₁) (E.φ m₁) else .V) (E.φ m₁ + 2)) β := by
              cases hβ with
              | zero hc' => rw [hc₂] at hc'; cases hc'
              | del hc' _ => rw [hc₂] at hc'; cases hc'
              | succ hc' _ => rw [hc₂] at hc'; cases hc'
              | lim _ _ hc' _ _ => rw [hc₂] at hc'; cases hc'
              | trans _ hM₂' hsub₂ =>
                have hq := Option.some.inj (hM₂.symm.trans hM₂')
                rw [hq]; exact hsub₂
            have hE' : Emb
                (fun i => if i < m₁ + 1 then g₁ i else if i = m₁ + 1 then .S a₁ m₁ else .V) (m₁ + 2)
                (fun i => if i < E.φ m₁ + 1 then g₂ i else if i = E.φ m₁ + 1 then .S (E.φ a₁) (E.φ m₁) else .V) (E.φ m₁ + 2) := by
              refine ⟨{
                G₁ := hG₁'
                G₂ := hG₂'
                h3 := by omega
                φ := fun i => if i < m₁ + 1 then E.φ i else if i = m₁ + 1 then E.φ m₁ + 1 else E.φ m₁ + 2
                strict := fun i j hi hij hj => by
                  by_cases hjm : j < m₁ + 1
                  · simp only [show i < m₁ + 1 by omega, hjm, ↓reduceIte]
                    exact E.strict i j hi hij (by omega)
                  · by_cases hje : j = m₁ + 1
                    · subst hje
                      simp only [show i < m₁ + 1 by omega, lt_irrefl, ↓reduceIte]
                      have := E.mono hi (show i ≤ m₁ by omega) (by omega); omega
                    · by_cases him : i < m₁ + 1
                      · simp only [him, show ¬ j < m₁ + 1 by omega, hje, ↓reduceIte]
                        have := E.mono hi (show i ≤ m₁ by omega) (by omega); omega
                      · simp only [show i = m₁ + 1 by omega, show ¬ j < m₁ + 1 by omega, hje, lt_irrefl, ↓reduceIte]
                        omega
                ge3 := by simp only [show 3 < m₁ + 1 by omega, ↓reduceIte]; exact E.ge3
                top := by simp only [show ¬ m₁ + 2 < m₁ + 1 by omega, show ¬ m₁ + 2 = m₁ + 1 by omega, ↓reduceIte]
                match_at := fun i hi hin => by
                  by_cases him : i < m₁ + 1
                  · simp only [him, ↓reduceIte]
                    have hlt2 : E.φ i < E.φ m₁ + 1 := by
                      have := E.mono hi (show i ≤ m₁ by omega) (by omega); omega
                    simp only [hlt2, ↓reduceIte]
                    exact (E.match_at i hi (by omega)).congr (E.G₁ i (by omega) (by omega))
                      (fun x _ hxi => by simp [show x < m₁ + 1 by omega])
                  · by_cases hie : i = m₁ + 1
                    · subst hie
                      simp only [lt_irrefl, ↓reduceIte]
                      obtain ⟨a₁3, a₁m, _, _⟩ := (Shape.law_F hf₁).mp (E.G₁ m₁ (by omega) (by omega))
                      simp [Match, show a₁ < m₁ + 1 by omega, show m₁ < m₁ + 1 by omega]
                    · have hi2 : i = m₁ + 2 := by omega
                      subst hi2
                      simp [Match]
                adj_V := fun i hi hin hV => by
                  by_cases him : i < m₁ + 1
                  · simp only [him, ↓reduceIte] at hV
                    obtain ⟨h1, h2⟩ := E.adj_V i hi (by omega) hV
                    simp only [him, show i - 1 < m₁ + 1 by omega, show i - 2 < m₁ + 1 by omega, ↓reduceIte]
                    exact ⟨h1, h2⟩
                  · by_cases hie : i = m₁ + 1
                    · subst hie; simp at hV
                    · have hi2 : i = m₁ + 2 := by omega
                      subst hi2
                      simp only [show ¬ m₁ + 2 < m₁ + 1 by omega, show ¬ m₁ + 2 = m₁ + 1 by omega,
                        show m₁ + 2 - 1 = m₁ + 1 by omega, show ¬ m₁ + 1 < m₁ + 1 by omega,
                        show m₁ + 2 - 2 = m₁ by omega, show m₁ < m₁ + 1 by omega, ↓reduceIte]
                      omega
              }⟩
            exact ih hE' hβM hM₁_eq.symm
          | _ => rw [hf₂] at hm_b; exact hm_b.elim
        · push Not at hF
          have hF₂ : ∀ a₂, g₂ (E.φ b₁) ≠ .F a₂ := by
            intro a₂ hf₂
            have hm_b := E.match_at b₁ b₁3 (by omega)
            rw [hf₂] at hm_b
            obtain ⟨_, _, nf₁, _, _, _⟩ := (Shape.law_K e₁).mp (E.G₁ (m₁ + 1) (by omega) (by omega))
            rcases Shape.nfs_cases nf₁ with ⟨a, ha⟩ | ⟨z, hz⟩ | ⟨u, a, hua⟩
            · rw [ha] at hm_b; simp [Match] at hm_b
            · exact hF z hz
            · rw [hua] at hm_b; exact hm_b.elim
          obtain ⟨k₁', hk₁', _, hM₁, hG₁'⟩ := step_K_nonF_exact (by omega) E.G₁ e₁ hF
          obtain ⟨k₂', hk₂', _, hM₂, hG₂'⟩ := step_K_nonF_exact (by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega) E.G₂ e₂ hF₂
          have hM₁_eq := Option.some.inj (hM.symm.trans hM₁)
          have hβM : HasRankRaw (Shape.tape (Shape.glue g₂ (E.φ b₁) (m₂ + 1 - E.φ b₁) (m₂ + 1) k₂') (m₂ + (m₂ + 1 - E.φ b₁))) β := by
            cases hβ with
            | zero hc' => rw [hc₂] at hc'; cases hc'
            | del hc' _ => rw [hc₂] at hc'; cases hc'
            | succ hc' _ => rw [hc₂] at hc'; cases hc'
            | lim _ _ hc' _ _ => rw [hc₂] at hc'; cases hc'
            | trans _ hM₂' hsub₂ =>
              have hq := Option.some.inj (hM₂.symm.trans hM₂')
              rwa [hq]
          have hkm : Match (fun i => if i < m₁ + 1 then E.φ i else if i = m₁ + 1 then m₂ + 1 else
              E.φ (i - (m₁ + 1 - b₁)) + (m₂ + 1 - E.φ b₁)) k₁' k₂' := by
            have hm_b := E.match_at b₁ b₁3 (by omega)
            rcases hk₁' with ⟨a₁, hN₁, rfl⟩ | ⟨u₁, a₁, hS₁, rfl⟩
            · rw [hN₁] at hm_b
              rcases hk₂' with ⟨a₂, hN₂, rfl⟩ | ⟨u₂, a₂, hS₂, rfl⟩
              · left; simp [show b₁ < m₁ + 1 by omega]
              · right; exact ⟨u₂, by simp [show b₁ < m₁ + 1 by omega]⟩
            · rw [hS₁] at hm_b
              rcases hk₂' with ⟨a₂, hN₂, rfl⟩ | ⟨u₂, a₂, hS₂, rfl⟩
              · rw [hN₂] at hm_b; exact hm_b.elim
              · rw [hS₂] at hm_b; simp only [Match] at hm_b
                obtain ⟨u₁3, u₁a, a₁b, _⟩ := (Shape.law_S hS₁).mp (E.G₁ b₁ (by omega) (by omega))
                simp [Match, show u₁ < m₁ + 1 by omega, show b₁ < m₁ + 1 by omega, hm_b.1]
          have hkV : k₁' ≠ .V := by rcases hk₁' with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
          obtain ⟨_, _, _, _, _, hnv₁⟩ := (Shape.law_K e₁).mp (E.G₁ (m₁ + 1) (by omega) (by omega))
          have hstep := E.step_glue b₁3 b₁n le_rfl hkV hnv₁
            (by simpa [Nat.add_sub_cancel] using hG₁')
            (by simpa [Nat.add_sub_cancel, E.top] using hG₂') hkm
          obtain ⟨hle_len, hEmb'⟩ := hstep
          have hle_len' : _ ≤ m₂ + (m₂ + 1 - E.φ b₁) := hle_len.trans (by rw [E.top]; omega)
          obtain ⟨β', hβ', hleβ⟩ := tape_prefix_le hG₂' hβM (by
            obtain ⟨E'⟩ := hEmb'; have := E'.top ▸ E'.ge3_at E'.h3 le_rfl; omega) hle_len'
          exact (ih (by simpa [Nat.add_sub_cancel] using hEmb') hβ' hM₁_eq.symm).trans hleβ
      | _ => rw [e₂] at hm_top; exact hm_top.elim
    | F z₁ =>
      have hm_top := E.match_at (m₁ + 1) E.h3 le_rfl
      rw [e₁, E.top] at hm_top
      cases e₂ : g₂ (m₂ + 1) with
      | F z₂ =>
        rw [e₂] at hm_top; simp only [Match] at hm_top; subst hm_top
        have hc₂ : Raw.case (Shape.tape g₂ (m₂ + 1)) = .M := case_tape_F E.G₂ (by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega) e₂
        obtain ⟨z₁3, z₁n, _, _⟩ := (Shape.law_F e₁).mp (E.G₁ (m₁ + 1) (by omega) (by omega))
        obtain ⟨st₁, k₁', hk₁, hst₁, _, hkind₁, _, hM₁, hG₁'⟩ := step_F_exact (by omega) E.G₁ e₁
        obtain ⟨st₂, k₂', hk₂, hst₂, _, hkind₂, _, hM₂, hG₂'⟩ := step_F_exact (by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega) E.G₂ e₂
        have hst_eq : st₂ = E.φ st₁ := by
          have hm_z := E.match_at z₁ z₁3 (by omega)
          rw [hk₁, hk₂] at hm_z; exact hm_z
        subst hst_eq
        obtain ⟨s₁3, _, _, _, _, hnv₁⟩ := (Shape.law_K hk₁).mp (E.G₁ z₁ (by omega) (by omega))
        have hM₁_eq := Option.some.inj (hM.symm.trans hM₁)
        have hβM : HasRankRaw (Shape.tape (Shape.glue g₂ (E.φ st₁) (m₂ + 1 - E.φ st₁) (m₂ + 1) k₂') (m₂ + (E.φ z₁ - E.φ st₁))) β := by
          cases hβ with
          | zero hc' => rw [hc₂] at hc'; cases hc'
          | del hc' _ => rw [hc₂] at hc'; cases hc'
          | succ hc' _ => rw [hc₂] at hc'; cases hc'
          | lim _ _ hc' _ _ => rw [hc₂] at hc'; cases hc'
          | trans _ hM₂' hsub₂ =>
            have hq := Option.some.inj (hM₂.symm.trans hM₂')
            rwa [hq]
        have hkm : Match (fun i => if i < m₁ + 1 then E.φ i else if i = m₁ + 1 then m₂ + 1 else
            E.φ (i - (m₁ + 1 - st₁)) + (m₂ + 1 - E.φ st₁)) k₁' k₂' := by
          have hm_s := E.match_at st₁ s₁3 (by omega)
          rcases hkind₁ with ⟨a₁, hN₁, rfl⟩ | ⟨u₁, a₁, hS₁, rfl⟩
          · rw [hN₁] at hm_s
            rcases hkind₂ with ⟨a₂, hN₂, rfl⟩ | ⟨u₂, a₂, hS₂, rfl⟩
            · left; simp [show z₁ < m₁ + 1 by omega]
            · right; exact ⟨u₂, by simp [show z₁ < m₁ + 1 by omega]⟩
          · rw [hS₁] at hm_s
            rcases hkind₂ with ⟨a₂, hN₂, rfl⟩ | ⟨u₂, a₂, hS₂, rfl⟩
            · rw [hN₂] at hm_s; exact hm_s.elim
            · rw [hS₂] at hm_s; simp only [Match] at hm_s
              obtain ⟨u₁3, u₁a, a₁s, _⟩ := (Shape.law_S hS₁).mp (E.G₁ st₁ (by omega) (by omega))
              simp [Match, show u₁ < m₁ + 1 by omega, show z₁ < m₁ + 1 by omega, hm_s.1]
        have hkV : k₁' ≠ .V := by rcases hkind₁ with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
        have hstep := E.step_glue s₁3 hst₁ (by omega) hkV hnv₁
          (by simpa [Nat.add_sub_cancel] using hG₁')
          (by simpa [Nat.add_sub_cancel] using hG₂') hkm
        obtain ⟨hle_len, hEmb'⟩ := hstep
        have hle_len' : _ ≤ m₂ + (E.φ z₁ - E.φ st₁) := hle_len.trans (by omega)
        obtain ⟨β', hβ', hleβ⟩ := tape_prefix_le hG₂' hβM (by
          obtain ⟨E'⟩ := hEmb'; have := E'.top ▸ E'.ge3_at E'.h3 le_rfl; omega) hle_len'
        exact (ih (by simpa [Nat.add_sub_cancel] using hEmb') hβ' hM₁_eq.symm).trans hleβ
      | _ => rw [e₂] at hm_top; exact hm_top.elim
    | S t₁ z₁ =>
      have hm_top := E.match_at (m₁ + 1) E.h3 le_rfl
      rw [e₁, E.top] at hm_top
      cases e₂ : g₂ (m₂ + 1) with
      | S t₂ z₂ =>
        rw [e₂] at hm_top; simp only [Match] at hm_top; rcases hm_top with ⟨rfl, rfl⟩
        have hc₂ : Raw.case (Shape.tape g₂ (m₂ + 1)) = .M := case_tape_S E.G₂ (by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega) e₂
        obtain ⟨t₁3, t₁z, z₁n, _, _, _, _⟩ := (Shape.law_S e₁).mp (E.G₁ (m₁ + 1) (by omega) (by omega))
        obtain ⟨st₁, k₁', hk₁, hst₁, _, hkind₁, _, hM₁, hG₁'⟩ := step_S_exact (by omega) E.G₁ e₁
        obtain ⟨st₂, k₂', hk₂, hst₂, _, hkind₂, _, hM₂, hG₂'⟩ := step_S_exact (by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega) E.G₂ e₂
        have hst_eq : st₂ = E.φ st₁ := by
          have hm_t := E.match_at t₁ t₁3 (by omega)
          rw [hk₁, hk₂] at hm_t; exact hm_t
        subst hst_eq
        obtain ⟨s₁3, _, _, _, _, hnv₁⟩ := (Shape.law_K hk₁).mp (E.G₁ t₁ (by omega) (by omega))
        have hM₁_eq := Option.some.inj (hM.symm.trans hM₁)
        have hβM : HasRankRaw (Shape.tape (Shape.glue g₂ (E.φ st₁) (m₂ + 1 - E.φ st₁) (m₂ + 1) k₂') (m₂ + (E.φ t₁ - E.φ st₁))) β := by
          cases hβ with
          | zero hc' => rw [hc₂] at hc'; cases hc'
          | del hc' _ => rw [hc₂] at hc'; cases hc'
          | succ hc' _ => rw [hc₂] at hc'; cases hc'
          | lim _ _ hc' _ _ => rw [hc₂] at hc'; cases hc'
          | trans _ hM₂' hsub₂ =>
            have hq := Option.some.inj (hM₂.symm.trans hM₂')
            rwa [hq]
        have hkm : Match (fun i => if i < m₁ + 1 then E.φ i else if i = m₁ + 1 then m₂ + 1 else
            E.φ (i - (m₁ + 1 - st₁)) + (m₂ + 1 - E.φ st₁)) k₁' k₂' := by
          have hm_s := E.match_at st₁ s₁3 (by omega)
          rcases hkind₁ with ⟨a₁, hN₁, rfl⟩ | ⟨u₁, a₁, hS₁, rfl⟩
          · rw [hN₁] at hm_s
            rcases hkind₂ with ⟨a₂, hN₂, rfl⟩ | ⟨u₂, a₂, hS₂, rfl⟩
            · left; simp [show z₁ < m₁ + 1 by omega]
            · right; exact ⟨u₂, by simp [show z₁ < m₁ + 1 by omega]⟩
          · rw [hS₁] at hm_s
            rcases hkind₂ with ⟨a₂, hN₂, rfl⟩ | ⟨u₂, a₂, hS₂, rfl⟩
            · rw [hN₂] at hm_s; exact hm_s.elim
            · rw [hS₂] at hm_s; simp only [Match] at hm_s
              obtain ⟨u₁3, u₁a, a₁s, _⟩ := (Shape.law_S hS₁).mp (E.G₁ st₁ (by omega) (by omega))
              simp [Match, show u₁ < m₁ + 1 by omega, show z₁ < m₁ + 1 by omega, hm_s.1]
        have hkV : k₁' ≠ .V := by rcases hkind₁ with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
        have hstep := E.step_glue s₁3 hst₁ (by omega) hkV hnv₁
          (by simpa [Nat.add_sub_cancel] using hG₁')
          (by simpa [Nat.add_sub_cancel] using hG₂') hkm
        obtain ⟨hle_len, hEmb'⟩ := hstep
        have hle_len' : _ ≤ m₂ + (E.φ t₁ - E.φ st₁) := hle_len.trans (by omega)
        obtain ⟨β', hβ', hleβ⟩ := tape_prefix_le hG₂' hβM (by
          obtain ⟨E'⟩ := hEmb'; have := E'.top ▸ E'.ge3_at E'.h3 le_rfl; omega) hle_len'
        exact (ih (by simpa [Nat.add_sub_cancel] using hEmb') hβ' hM₁_eq.symm).trans hleβ
      | _ => rw [e₂] at hm_top; exact hm_top.elim
    | V =>
      have hm_top := E.match_at (m₁ + 1) E.h3 le_rfl
      rw [e₁, E.top] at hm_top
      cases e₂ : g₂ (m₂ + 1) with
      | V =>
        have hc₂ : Raw.case (Shape.tape g₂ (m₂ + 1)) = .M := case_tape_V E.G₂ (by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega) e₂
        obtain ⟨t₁, es₁, ef₁, ht₁, _, hM₁, hG₁'⟩ := step_V_exact (by omega) E.G₁ e₁
        obtain ⟨t₂, es₂, ef₂, ht₂, _, hM₂, hG₂'⟩ := step_V_exact (by have := E.top ▸ E.ge3_at E.h3 le_rfl; omega) E.G₂ e₂
        obtain ⟨hadj1, hadj2⟩ := E.adj_V (m₁ + 1) E.h3 le_rfl e₁
        rw [E.top, Nat.add_sub_cancel] at hadj1
        rw [E.top, show m₁ + 1 - 2 = m₁ - 1 by omega, show m₂ + 1 - 2 = m₂ - 1 by omega] at hadj2
        obtain ⟨n5, _, _, _⟩ := (Shape.law_V e₁).mp (E.G₁ (m₁ + 1) (by omega) (by omega))
        have ht_eq : t₂ = E.φ t₁ := by
          have hm_f := E.match_at (m₁ - 1) (by omega) (by omega)
          rw [ef₁, hadj2, ef₂] at hm_f; exact hm_f
        subst ht_eq
        obtain ⟨t₁3, _, ⟨y₁, hk₁, _⟩, _⟩ := (Shape.law_F ef₁).mp (E.G₁ (m₁ - 1) (by omega) (by omega))
        have hnv₁ : t₁ + 1 < m₁ - 1 → g₁ (t₁ + 1) ≠ .V := fun _ fv => by
          obtain ⟨_, t', f1, _⟩ := (Shape.law_V fv).mp (E.G₁ (t₁ + 1) (by omega) (by omega))
          rw [Nat.add_sub_cancel, hk₁] at f1; cases f1
        have hM₁_eq := Option.some.inj (hM.symm.trans hM₁)
        have hβM : HasRankRaw (Shape.tape (Shape.glue g₂ (E.φ t₁) (m₂ + 1 - E.φ t₁) (m₂ + 1) (.K m₂)) (m₂ + (m₂ - 1 - E.φ t₁))) β := by
          cases hβ with
          | zero hc' => rw [hc₂] at hc'; cases hc'
          | del hc' _ => rw [hc₂] at hc'; cases hc'
          | succ hc' _ => rw [hc₂] at hc'; cases hc'
          | lim _ _ hc' _ _ => rw [hc₂] at hc'; cases hc'
          | trans _ hM₂' hsub₂ =>
            have hq := Option.some.inj (hM₂.symm.trans hM₂')
            rwa [hq]
        have hkm : Match (fun i => if i < m₁ + 1 then E.φ i else if i = m₁ + 1 then m₂ + 1 else
            E.φ (i - (m₁ + 1 - t₁)) + (m₂ + 1 - E.φ t₁)) (.K m₁) (.K m₂) := by
          simp [Match, show m₁ < m₁ + 1 by omega, hadj1]
        have hstep := E.step_glue t₁3 ht₁ (by omega) (by simp) hnv₁
          (by simpa [Nat.add_sub_cancel] using hG₁')
          (by simpa [Nat.add_sub_cancel, hadj2] using hG₂') hkm
        obtain ⟨hle_len, hEmb'⟩ := hstep
        have hle_len' : _ ≤ m₂ + (m₂ - 1 - E.φ t₁) := hle_len.trans (by rw [hadj2]; omega)
        obtain ⟨β', hβ', hleβ⟩ := tape_prefix_le hG₂' hβM (by
          obtain ⟨E'⟩ := hEmb'; have := E'.top ▸ E'.ge3_at E'.h3 le_rfl; omega) hle_len'
        exact (ih (by simpa [Nat.add_sub_cancel] using hEmb') hβ' hM₁_eq.symm).trans hleβ
      | _ => rw [e₂] at hm_top; exact hm_top.elim


/-! ## 4. Witness `g_t8` and lower bound `lawful_V_ge_smallVeblenOrdinal` -/

private def g_t8 : ℕ → Shape.Kd
  | 1 => .B
  | 2 => .B
  | 3 => .R
  | 4 => .N 3
  | 5 => .K 4
  | 6 => .F 5
  | 7 => .S 5 6
  | 8 => .V
  | _ => .B

private theorem g_t8_good : Shape.Good g_t8 9 := by
  intro i hi1 hi9
  interval_cases i
  · exact (Shape.law_B (by rfl)).mpr (by omega)
  · exact (Shape.law_B (by rfl)).mpr (by omega)
  · exact (Shape.law_R (by rfl)).mpr (by omega)
  · refine (Shape.law_N (by rfl)).mpr ⟨by omega, by omega, ?_⟩
    refine ⟨by simp [g_t8], fun _ f => by simp [g_t8] at f, fun _ _ _ => by simp [g_t8], fun j hj1 hj2 => by omega⟩
  · refine (Shape.law_K (by rfl)).mpr ⟨by omega, by omega, by simp [g_t8, Shape.Nfs],
      fun j hj1 hj2 => by omega, fun z f => by simp [g_t8] at f, fun h => by omega⟩
  · refine (Shape.law_F (by rfl)).mpr ⟨by omega, by omega, ⟨4, rfl, fun x => by simp [g_t8]⟩,
      fun j hj1 hj2 => by omega⟩
  · refine (Shape.law_S (by rfl)).mpr ⟨by omega, by omega, by omega, ⟨4, rfl, fun x => by simp [g_t8]⟩,
      fun j hj1 hj2 => by
        have h6 : j = 6 := by omega
        subst h6; simp [Shape.pt, g_t8], .here rfl, ?_⟩
    refine ⟨by simp [g_t8], fun b f => by simp [g_t8] at f, fun _ _ _ => by simp [g_t8],
      fun j hj1 hj2 => by omega⟩
  · exact (Shape.law_V (by rfl)).mpr ⟨by omega, 5, rfl, rfl⟩

private theorem t8_rank : HasRankRaw (Shape.tape g_t8 8) (BOCutSeries.gain 1) := by
  have hc : Raw.case (BOGainLimit.compact 1) = .M := by decide
  have hM : Raw.M (BOGainLimit.compact 1) = some (Shape.tape g_t8 8) := by decide
  have hr : HasRankRaw (BOGainLimit.compact 1) (BOCutSeries.gain 1) := BOGainLimit.compact_rank 0
  generalize hγ : BOCutSeries.gain 1 = γ at hr
  cases hr with
  | zero hc' => rw [hc] at hc'; cases hc'
  | del hc' _ => rw [hc] at hc'; cases hc'
  | succ hc' _ => rw [hc] at hc'; cases hc'
  | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
  | trans _ hM' hsub =>
    obtain rfl := Option.some.inj (hM.symm.trans hM')
    exact hγ ▸ hsub


/-! ## Section 2: Every `Shape.Lawful` tape with a `Shape.Kd.S` row has rank `> powerLimit` -/

private def g_m7 : ℕ → Shape.Kd
  | 1 => .B
  | 2 => .B
  | 3 => .R
  | 4 => .N 3
  | 5 => .K 4
  | 6 => .F 5
  | 7 => .N 6
  | _ => .B

private def g_k7 : ℕ → Shape.Kd
  | 1 => .B
  | 2 => .B
  | 3 => .R
  | 4 => .N 3
  | 5 => .K 4
  | 6 => .F 5
  | 7 => .K 6
  | _ => .B

private theorem g_m7_good : Shape.Good g_m7 8 := by
  intro i hi1 hi8
  interval_cases i
  · exact (Shape.law_B (by rfl)).mpr (by omega)
  · exact (Shape.law_B (by rfl)).mpr (by omega)
  · exact (Shape.law_R (by rfl)).mpr (by omega)
  · refine (Shape.law_N (by rfl)).mpr ⟨by omega, by omega, ?_⟩
    refine ⟨by simp [g_m7], fun _ f => by simp [g_m7] at f, fun _ _ _ => by simp [g_m7],
      fun j hj1 hj2 => by omega⟩
  · refine (Shape.law_K (by rfl)).mpr ⟨by omega, by omega, by simp [g_m7, Shape.Nfs],
      fun j hj1 hj2 => by omega, fun z f => by simp [g_m7] at f, fun h => by omega⟩
  · refine (Shape.law_F (by rfl)).mpr ⟨by omega, by omega, ⟨4, rfl, fun x => by simp [g_m7]⟩,
      fun j hj1 hj2 => by omega⟩
  · refine (Shape.law_N (by rfl)).mpr ⟨by omega, by omega, ?_⟩
    refine ⟨by simp [g_m7], fun _ f => by simp [g_m7] at f, fun _ _ _ => by simp [g_m7],
      fun j hj1 hj2 => by omega⟩

private theorem g_k7_good : Shape.Good g_k7 8 := by
  intro i hi1 hi8
  interval_cases i
  · exact (Shape.law_B (by rfl)).mpr (by omega)
  · exact (Shape.law_B (by rfl)).mpr (by omega)
  · exact (Shape.law_R (by rfl)).mpr (by omega)
  · refine (Shape.law_N (by rfl)).mpr ⟨by omega, by omega, ?_⟩
    refine ⟨by simp [g_k7], fun _ f => by simp [g_k7] at f, fun _ _ _ => by simp [g_k7],
      fun j hj1 hj2 => by omega⟩
  · refine (Shape.law_K (by rfl)).mpr ⟨by omega, by omega, by simp [g_k7, Shape.Nfs],
      fun j hj1 hj2 => by omega, fun z f => by simp [g_k7] at f, fun h => by omega⟩
  · refine (Shape.law_F (by rfl)).mpr ⟨by omega, by omega, ⟨4, rfl, fun x => by simp [g_k7]⟩,
      fun j hj1 hj2 => by omega⟩
  · refine (Shape.law_K (by rfl)).mpr ⟨by omega, by omega, by simp [g_k7, Shape.Nfs],
      fun j hj1 hj2 => by omega, fun _ _ => by omega, fun h => by omega⟩

private theorem k7_rank : HasRankRaw (Shape.tape g_k7 7) (BOCutSeries.gain 1) := by
  have heq : Shape.tape g_k7 7 = BOGainLimit.compact 1 := by decide
  rw [heq]
  exact BOGainLimit.compact_rank 0

private def k2_tape : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
   ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([3, 4, 5, 7, 8], 2)]

private theorem t7_m7_rank :
    ∃ α, HasRankRaw (Shape.tape g_t8 7) α ∧ HasRankRaw (Shape.tape g_m7 7) α ∧ powerLimit < α := by
  obtain ⟨α, hα, _⟩ := tape_prefix_le g_t8_good t8_rank (m := 7) (by omega) (by omega)
  have hc7 : Raw.case (Shape.tape g_t8 7) = .M := by decide
  have hM7 : Raw.M (Shape.tape g_t8 7) = some (Shape.tape g_m7 7) := by decide
  have hm7 : HasRankRaw (Shape.tape g_m7 7) α := by
    cases hα with
    | zero hc' => rw [hc7] at hc'; cases hc'
    | del hc' _ => rw [hc7] at hc'; cases hc'
    | succ hc' _ => rw [hc7] at hc'; cases hc'
    | lim _ _ hc' _ _ => rw [hc7] at hc'; cases hc'
    | trans _ hM' hsub =>
      obtain rfl := Option.some.inj (hM7.symm.trans hM')
      exact hsub
  have hcm : Raw.case (Shape.tape g_m7 7) = .limit := by decide
  have hE1 : Raw.E (Shape.tape g_m7 7) 1 = some k2_tape := by decide
  have hle : deriv (fun x : O => ε_ x) 0 ≤ α := by
    cases hm7 with
    | zero hc' => rw [hcm] at hc'; cases hc'
    | del hc' _ => rw [hcm] at hc'; cases hc'
    | succ hc' _ => rw [hcm] at hc'; cases hc'
    | trans hc' _ _ => rw [hcm] at hc'; cases hc'
    | lim f q _ hq hsub =>
      have hq0 : q 0 = k2_tape := Option.some.inj ((hq 0).symm.trans hE1)
      have hck2 : Raw.case k2_tape = .M := by decide
      have hMk2 : Raw.M k2_tape = some (stem ++ Compose.zetaRows) := by decide
      have hrz_aux : ∀ (Q' : Pat) (β1 : O), Q' = k2_tape → HasRankRaw Q' β1 →
          HasRankRaw (stem ++ Compose.zetaRows) β1 := by
        intro Q' β1 hQ' hr_k2
        cases hr_k2 with
        | zero hc' => rw [hQ', hck2] at hc'; cases hc'
        | del hc' _ => rw [hQ', hck2] at hc'; cases hc'
        | succ hc' _ => rw [hQ', hck2] at hc'; cases hc'
        | lim _ _ hc' _ _ => rw [hQ', hck2] at hc'; cases hc'
        | trans _ hM' hsub' =>
          rw [hQ'] at hM'
          obtain rfl := Option.some.inj (hMk2.symm.trans hM')
          exact hsub'
      have hrz : HasRankRaw (stem ++ Compose.zetaRows) (f 0) := hrz_aux (q 0) (f 0) hq0 (hsub 0)
      have heqf0 : f 0 = deriv (fun x : O => ε_ x) 0 :=
        hasRankRaw_unique hrz Compose.zeta_rank.rank
      rw [← heqf0]
      exact Ordinal.le_iSup f 0
  exact ⟨α, hα, hm7, (Compose.deriv_beyond epsilon_jump 0).trans_le hle⟩

private theorem link_lt {g : ℕ → Shape.Kd} {q r : ℕ} (L : Shape.Law g q)
    (h : Shape.link (g q) = some r) : r < q := by
  cases e : g q with
  | B => rw [e] at h; simp [Shape.link] at h
  | R => rw [e] at h; simp [Shape.link] at h
  | V => rw [e] at h; simp [Shape.link] at h
  | N a =>
    rw [e] at h; simp [Shape.link] at h; subst h
    exact ((Shape.law_N e).mp L).2.1
  | K b =>
    rw [e] at h; simp [Shape.link] at h; subst h
    exact ((Shape.law_K e).mp L).2.1
  | F z =>
    rw [e] at h; simp [Shape.link] at h; subst h
    exact ((Shape.law_F e).mp L).2.1
  | S t z =>
    rw [e] at h; simp [Shape.link] at h; subst h
    exact ((Shape.law_S e).mp L).2.2.1

private theorem top_chain {g : ℕ → Shape.Kd} {n q t : ℕ} (G : Shape.Good g (n + 1))
    (hq1 : 1 ≤ q) (hqn : q ≤ n) (htop : Shape.Top g q t) :
    g q = .F t ∨ ∃ c w, 1 ≤ c ∧ 1 ≤ w ∧ c ≤ q ∧ g w = .F t ∧ Shape.link (g c) = some w := by
  induction htop with
  | here e => exact .inl e
  | @step q r _ hlink htop ih =>
    have hrlt : r < q := link_lt (G q hq1 (by omega)) hlink
    have hr1 : 1 ≤ r := by
      cases e : g q with
      | B => rw [e] at hlink; simp [Shape.link] at hlink
      | R => rw [e] at hlink; simp [Shape.link] at hlink
      | V => rw [e] at hlink; simp [Shape.link] at hlink
      | N a =>
        rw [e] at hlink; simp [Shape.link] at hlink; subst hlink
        have := ((Shape.law_N e).mp (G q hq1 (by omega))).1; omega
      | K b =>
        rw [e] at hlink; simp [Shape.link] at hlink; subst hlink
        have := ((Shape.law_K e).mp (G q hq1 (by omega))).1; omega
      | F z =>
        rw [e] at hlink; simp [Shape.link] at hlink; subst hlink
        have := ((Shape.law_F e).mp (G q hq1 (by omega))).1; omega
      | S t' z =>
        rw [e] at hlink; simp [Shape.link] at hlink; subst hlink
        have := (Shape.law_S e).mp (G q hq1 (by omega)); omega
    rcases ih hr1 (by omega) with hrF | ⟨c, w, hc1, hw1, hcr, hwF, hlc⟩
    · exact .inr ⟨q, r, hq1, hr1, le_rfl, hrF, hlink⟩
    · exact .inr ⟨c, w, hc1, hw1, hcr.trans hrlt.le, hwF, hlc⟩

private theorem emb_7_of_prefix {g₁ g₂ : ℕ → Shape.Kd} {a y t w m : ℕ}
    (G₁ : Shape.Good g₁ 8) (G₂ : Shape.Good g₂ (m + 1))
    (ha3 : 3 ≤ a) (hay : a < y) (hyt : y < t) (htw : t < w) (hwm : w < m)
    (h1 : g₁ 3 = .R ∧ g₁ 4 = .N 3 ∧ g₁ 5 = .K 4 ∧ g₁ 6 = .F 5)
    (hgy : g₂ y = .N a ∨ ∃ u, g₂ y = .S u a)
    (hgt : g₂ t = .K y) (hgw : g₂ w = .F t)
    (h7 : Match (fun i => match i with | 3 => a | 4 => y | 5 => t | 6 => w | 7 => m | _ => 0)
      (g₁ 7) (g₂ m))
    (hnoV : ∀ i, 3 ≤ i → i ≤ 7 → g₁ i ≠ .V) :
    Emb g₁ 7 g₂ m := by
  let φ : ℕ → ℕ
    | 3 => a
    | 4 => y
    | 5 => t
    | 6 => w
    | 7 => m
    | _ => 0
  refine ⟨{
    G₁ := G₁
    G₂ := G₂
    h3 := by omega
    φ := φ
    strict := fun i j hi hij hj => by
      have : i ≤ 7 := by omega
      interval_cases i <;> interval_cases j <;> simp [φ] <;> omega
    ge3 := ha3
    top := rfl
    match_at := fun i hi hin => by
      interval_cases i
      · rw [h1.1]; trivial
      · rw [h1.2.1]; simpa [φ, Match] using hgy
      · rw [h1.2.2.1]; simp [φ, Match, hgt]
      · rw [h1.2.2.2]; simp [φ, Match, hgw]
      · exact h7
    adj_V := fun i hi hin hv => (hnoV i hi hin hv).elim
  }⟩

private theorem lawful_S_gt_powerLimit_aux : ∀ m, ∀ {g : ℕ → Shape.Kd} {t z : ℕ} {β : O},
    1 ≤ m → Shape.Good g (m + 1) → g m = .S t z → HasRankRaw (Shape.tape g m) β → powerLimit < β := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro g t z β hm1 G hS hr
    obtain ⟨t3, tz, zm, ⟨y, hk, hnf⟩, _, htop, _⟩ := (Shape.law_S hS).mp (G m hm1 (by omega))
    obtain ⟨y3, yt, ynfs, _, _, _⟩ := (Shape.law_K hk).mp (G t (by omega) (by omega))
    have hns : (∃ a, g y = .N a) ∨ (∃ u a, g y = .S u a) := by
      rcases Shape.nfs_cases ynfs with h | ⟨x, h⟩ | h
      · exact .inl h
      · exact (hnf x h).elim
      · exact .inr h
    obtain ⟨a, ha3, hay, hgy⟩ : ∃ a, 3 ≤ a ∧ a < y ∧ (g y = .N a ∨ ∃ u, g y = .S u a) := by
      rcases hns with ⟨a, hN⟩ | ⟨u, a, hS'⟩
      · obtain ⟨a3, ay, _⟩ := (Shape.law_N hN).mp (G y (by omega) (by omega))
        exact ⟨a, a3, ay, .inl hN⟩
      · obtain ⟨u3, ua, ay, _⟩ := (Shape.law_S hS').mp (G y (by omega) (by omega))
        exact ⟨a, by omega, ay, .inr ⟨u, hS'⟩⟩
    obtain ⟨α, hαt7, hαm7, hαgt⟩ := t7_m7_rank
    rcases top_chain G (by omega) (by omega) htop with hzF | ⟨c, w, hc1, hw1, hcz, hwF, hlc⟩
    · have hEmb : Emb g_t8 7 g m := emb_7_of_prefix (g_t8_good.mono (by omega)) G
        ha3 hay yt tz zm ⟨rfl, rfl, rfl, rfl⟩ hgy hk hzF
        (by simp [g_t8, Match, hS])
        (fun i hi1 hi7 => by interval_cases i <;> simp [g_t8])
      exact hαgt.trans_le (emb_rank hEmb hαt7 hr)
    · have hwc : w < c := link_lt (G c hc1 (by omega)) hlc
      obtain ⟨_, tw, _, _⟩ := (Shape.law_F hwF).mp (G w hw1 (by omega))
      obtain ⟨γ, hγ, hleγ⟩ := tape_prefix_le G hr (m := c) (by omega) (by omega)
      cases ec : g c with
      | B => rw [ec] at hlc; simp [Shape.link] at hlc
      | R => rw [ec] at hlc; simp [Shape.link] at hlc
      | V => rw [ec] at hlc; simp [Shape.link] at hlc
      | F w' =>
        rw [ec] at hlc; simp [Shape.link] at hlc; subst hlc
        obtain ⟨_, _, ⟨y', hky', _⟩, _⟩ := (Shape.law_F ec).mp (G c hc1 (by omega))
        rw [hwF] at hky'; cases hky'
      | N w' =>
        rw [ec] at hlc; simp [Shape.link] at hlc; subst hlc
        have hEmb : Emb g_m7 7 g c := emb_7_of_prefix g_m7_good (G.mono (by omega))
          ha3 hay yt tw hwc ⟨rfl, rfl, rfl, rfl⟩ hgy hk hwF
          (by simp [g_m7, Match, ec])
          (fun i hi1 hi7 => by interval_cases i <;> simp [g_m7])
        exact hαgt.trans_le ((emb_rank hEmb hαm7 hγ).trans hleγ)
      | K w' =>
        rw [ec] at hlc; simp [Shape.link] at hlc; subst hlc
        have hEmb : Emb g_k7 7 g c := emb_7_of_prefix g_k7_good (G.mono (by omega))
          ha3 hay yt tw hwc ⟨rfl, rfl, rfl, rfl⟩ hgy hk hwF
          (by simp [g_k7, Match, ec])
          (fun i hi1 hi7 => by interval_cases i <;> simp [g_k7])
        exact powerLimit_lt_gain1.trans_le ((emb_rank hEmb k7_rank hγ).trans hleγ)
      | S t' w' =>
        exact (ih c (by omega) hc1 (G.mono (by omega)) ec hγ).trans_le hleγ

private theorem row_high_six_eq_S {g : ℕ → Shape.Kd} {i : ℕ}
    (hlen : (Shape.row g i).1.length = 6) (hhead : 3 ≤ (Shape.row g i).1.headD 0) :
    ∃ t z, g i = .S t z := by
  unfold Shape.row at hlen hhead
  cases e : g i with
  | B => rw [e] at hlen; dsimp only at hlen; split at hlen <;> simp at hlen
  | R => rw [e] at hlen; simp at hlen
  | N a => rw [e] at hhead; simp at hhead
  | K b => rw [e] at hlen; simp at hlen
  | F z => rw [e] at hlen; simp at hlen
  | S t z => exact ⟨t, z, rfl⟩
  | V => rw [e] at hlen; simp at hlen

/-- Every `Shape.Lawful` tape containing a 6-entry row with head `≥ 3` (a `Shape.Kd.S` row)
has rank strictly greater than `powerLimit = ε_(ω^ω)`. -/
theorem lawful_S_gt_powerLimit {P : Pat} {β : O}
    (hL : Shape.Lawful P) (hr : HasRankRaw P β)
    (hS : ∃ r ∈ P, r.1.length = 6 ∧ 3 ≤ r.1.headD 0) :
    powerLimit < β := by
  obtain ⟨g, n, rfl, G⟩ := hL
  obtain ⟨r, hrP, hlen, hhead⟩ := hS
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrP
  rw [Shape.tape_length] at hi
  have hget : (Shape.tape g n)[i] = Shape.row g (i + 1) := by
    have := Shape.tape_get (g := g) (n := n) (m := i) hi
    rw [List.getElem?_eq_getElem (by rw [Shape.tape_length]; exact hi)] at this
    exact Option.some.inj this
  rw [hget] at hlen hhead
  obtain ⟨t, z, hgi⟩ := row_high_six_eq_S hlen hhead
  obtain ⟨t3, tz, zm, _⟩ := (Shape.law_S hgi).mp (G (i + 1) (by omega) (by omega))
  obtain ⟨γ, hγ, hleγ⟩ := tape_prefix_le G hr (m := i + 1) (by omega) (by omega)
  exact (lawful_S_gt_powerLimit_aux (i + 1) (by omega) (G.mono (by omega)) hgi hγ).trans_le hleγ

/-! ## Section 3: `NoHighSix` for `pathBlock`, `Assembled`, and `smallG` -/

/-- `U` has no 6-entry row with step 3 and head ≥ 3. -/
def NoHighSix (U : Pat) : Prop :=
  ∀ r ∈ U, r.1.length = 6 → r.2 = 3 → r.1.headD 0 < 3

private theorem NoHighSix.nil : NoHighSix [] := fun _ h => by cases h

private theorem NoHighSix.app {U V : Pat} (h : NoHighSix U) (k : NoHighSix V) :
    NoHighSix (U ++ V) := fun r m => by
  rcases List.mem_append.mp m with m | m
  · exact h r m
  · exact k r m

private theorem NoHighSix.map_low {U : Pat} (h : NoHighSix U) {f : ℕ → ℕ}
    (hf : ∀ x < 3, f x < 3) : NoHighSix (U.map (mapRow f)) := by
  intro r mr hlen hstep
  obtain ⟨s, ms, rfl⟩ := List.mem_map.mp mr
  simp only [mapRow, List.length_map] at hlen hstep ⊢
  have hs := h s ms hlen hstep
  cases h1 : s.1 with
  | nil => simp [h1] at hlen
  | cons a as =>
    rw [h1] at hs
    simpa [List.headD_cons] using hf a hs

private theorem NoHighSix.relabel {U : Pat} (h : NoHighSix U) (p d : ℕ) :
    NoHighSix (Product.relabel p d U) :=
  h.map_low fun x hx => by rw [Product.id_low p d hx]; exact hx

private theorem NoHighSix.liftAt {U : Pat} (h : NoHighSix U) (d : ℕ) :
    NoHighSix (liftAt 4 d U) :=
  h.map_low fun x hx => by simp [sh]; split <;> omega

private theorem NoHighSix.node (p i : ℕ) : NoHighSix [nodeRow p i] := by
  intro r mr _ _
  simp only [List.mem_singleton] at mr
  subst mr
  unfold nodeRow
  split <;> simp

private theorem NoHighSix.stub (j : ℕ) : NoHighSix [BOGainMultiplication.stub j] := by
  intro r mr hlen _
  simp only [List.mem_singleton] at mr
  subst mr
  simp [BOGainMultiplication.stub] at hlen

private theorem NoHighSix.eps (j : ℕ) : NoHighSix (epsStep j) :=
  (NoHighSix.stub j).app (NoHighSix.node j (j + 1))

private theorem NoHighSix.placed {T : ℕ → Pat} {V : Pat}
    (h : ∀ j, NoHighSix (T j)) (k : NoHighSix V) (j : ℕ) :
    NoHighSix (Product.placed T V j) :=
  (h j).app (k.relabel _ _)

private theorem NoHighSix.close {U V : Pat} (h : NoHighSix U) (k : NoHighSix V) :
    NoHighSix (closeAt U V) :=
  (h.app k).app (NoHighSix.node _ _)

private theorem NoHighSix.cap {T : ℕ → Pat} (h : ∀ j, NoHighSix (T j)) (j : ℕ) :
    NoHighSix (capStep T j) :=
  (h j).app (NoHighSix.node _ _)

private theorem NoHighSix.pure {U : Pat} (v : Valid (stem ++ U))
    (p : RawNodeProjection.Pure (stem ++ U)) : NoHighSix U := by
  intro r m hlen hstep
  have e : RawNodeProjection.skeletal r = r := by
    obtain ⟨i, hi, q⟩ := List.mem_iff_getElem.mp (show r ∈ stem ++ U by simp [m])
    have : ((stem ++ U).map RawNodeProjection.skeletal)[i]? = (stem ++ U)[i]? :=
      congrArg (fun L : Pat => L[i]?) p
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, q] at this
    exact Option.some.inj this
  unfold RawNodeProjection.skeletal at e
  dsimp only at e
  split at e
  next h =>
    rcases h with h | ⟨_, h⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp m
      have w := v.rows (stem.length + i) (by simp; omega)
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at w
      have := w.own
      have : 3 ≤ stem.length := by decide
      omega
    · rw [h]; unfold nodeRow; split <;> simp
  next =>
    rw [← e]; unfold nodeRow; split <;> simp

/-- Every `pathBlock` tape satisfies `NoHighSix` (it contains no `Shape.Kd.S` row). -/
theorem pathBlock_no_high_six {U V : Pat} {j} (p : Trial.Hits (pathBlock U) (V, j)) :
    NoHighSix V := by
  have hok := pathBlock_ok U p
  unfold pathBlock at p
  obtain ⟨k, hp, ht⟩ := p.split
  split at ht
  next =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj ((Trial.ret_hits _).unique ht)
    obtain ⟨n, q⟩ := (endpoint_iff epsilon_jump).mp ⟨k, hp⟩
    have hL : Shape.Lawful (stem ++ U) := Shape.cone_lawful q
    obtain ⟨x, ⟨_, _, hr⟩, _, hxlt⟩ := hok
    intro r mr hlen _
    by_contra hge
    have hgt := lawful_S_gt_powerLimit hL hr ⟨r, List.mem_append_right stem mr, hlen, by omega⟩
    exact not_lt_of_gt hgt hxlt
  next => exact ht.impossible.elim

/-- Every `Assembled` block satisfies `NoHighSix`. -/
theorem assembled_no_high_six {U : Pat} {x : O} (h : Assembled U x) : NoHighSix U := by
  obtain ⟨ij, b, _⟩ := h
  have : ∀ {l : Label}, blocks.Builds l → NoHighSix l.1 := by
    intro l b
    induction b with
    | @leaf i v p =>
      obtain ⟨U, j⟩ := v
      change Trial.Hits (blockStart i) (U, j) at p
      rw [blockStart] at p
      split at p
      · unfold pureBlock at p
        split at p
        next c =>
          obtain ⟨v, q⟩ := pureOK_iff.mp (Bool.and_eq_true_iff.mp c).2
          obtain ⟨rfl, _⟩ := Prod.mk.inj ((Trial.ret_hits _).unique p)
          exact .pure v q
        next => exact p.impossible.elim
      · exact pathBlock_no_high_six p
    | @join i u v w hu hv p a b =>
      obtain ⟨U, ij⟩ := u
      obtain ⟨V, kl⟩ := v
      change Trial.Hits (joinBlocks i (U, ij) (V, kl)) w at p
      unfold joinBlocks at p
      have pow : ∀ {d : Bool} {X Y : Pat} {m k}, NoHighSix X → NoHighSix Y →
          Trial.Hits (emitPow d (X, m) (Y, k)) w → NoHighSix w.1 := by
        intro d X Y m k hX hY p
        unfold emitPow at p
        obtain ⟨_, _, p⟩ := p.split
        obtain ⟨_, _, p⟩ := p.split
        obtain ⟨_, _, p⟩ := p.split
        rw [← (Trial.ret_hits _).unique p]
        change NoHighSix (powerBody d X Y)
        unfold powerBody
        split
        · exact hX.app (.stub _)
        · exact hX.app (hY.relabel _ _)
      split at p
      · unfold emitMul at p
        obtain ⟨_, _, p⟩ := p.split
        rw [← (Trial.ret_hits _).unique p]
        exact a.app (b.liftAt _)
      · split at p
        · exact pow a b p
        · exact p.impossible.elim
      · split at p
        · exact pow a a p
        · exact p.impossible.elim
      · split at p
        · unfold emitNext at p
          obtain ⟨_, _, p⟩ := p.split
          rw [← (Trial.ret_hits _).unique p]
          exact a.close (.stub _)
        · exact p.impossible.elim
      · unfold emitIndex at p
        split at p
        · obtain ⟨_, _, p⟩ := p.split
          obtain ⟨_, _, p⟩ := p.split
          obtain ⟨_, _, p⟩ := p.split
          rw [← (Trial.ret_hits _).unique p]
          exact a.app (NoHighSix.placed NoHighSix.eps b _)
        · exact p.impossible.elim
  exact this b

private theorem NoHighSix.expo {n k : ℕ} {U : Pat} {A : RoadCrossRoot.Compose.Tm}
    (h : RoadCrossRoot.Compose.Tm.expo (RoadCrossRoot.Compose.Tm.pathLeaf epsStep n) k U = some A) :
    NoHighSix U := by
  obtain ⟨_, a⟩ := expo_assembled (fun h => RoadCrossRoot.Compose.Tm.pathLeaf_sound epsilon_jump n h)
    (fun h => path_assembled h) k h
  exact assembled_no_high_six a

theorem smallG_no_high_six {n : ℕ} {U : Pat} {f : NONote} (h : smallG n U = some f) :
    NoHighSix U := by
  obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.mp h
  exact .expo h

/-! ## Section 4: `NoHighSix` for every low-epsilon `TreeIn Q` -/

private def HeadNone : Cnf → Prop
  | [] => True
  | (o, _) :: _ => o = none

private theorem headNone_of_cnfAdd {xs ys : Cnf} (h : HeadNone (cnfAdd xs ys)) :
    HeadNone xs ∧ HeadNone ys := by
  cases ys with
  | nil => exact ⟨h, trivial⟩
  | cons p₂ t₂ =>
    rcases p₂ with ⟨o₂, e₂⟩
    cases xs with
    | nil => exact ⟨trivial, h⟩
    | cons p₁ t₁ =>
      rcases p₁ with ⟨o₁, e₁⟩
      simp only [cnfAdd, cnfAddOnto] at h
      cases o₂ with
      | some w₂ =>
        cases o₁ with
        | none =>
          have hlt : cmpOptExp none e₁ (some w₂) e₂ = .lt := rfl
          rw [hlt] at h
          simp [HeadNone] at h
        | some w₁ =>
          split at h <;> simp [HeadNone] at h
      | none =>
        cases o₁ with
        | none => exact ⟨rfl, rfl⟩
        | some w₁ =>
          have hgt : cmpOptExp (some w₁) e₁ none e₂ = .gt := rfl
          rw [hgt] at h
          simp [HeadNone] at h

private theorem headNone_of_cnfMulPow {xs : Cnf} {f : NONote}
    (h : HeadNone (cnfMulPow xs f)) : HeadNone xs := by
  cases xs with
  | nil => trivial
  | cons p t =>
    rcases p with ⟨o, e⟩
    simp only [cnfMulPow] at h
    split at h <;> exact h

private theorem headNone_of_opAmt {o : Op} {c d : Cnf} (ho : opAmt o c = some d)
    (hd : HeadNone d) : HeadNone c := by
  cases o with
  | opn =>
    simp only [opAmt] at ho
    split at ho
    · obtain rfl := Option.some.inj ho; exact hd
    · cases ho
  | cls =>
    simp only [opAmt] at ho
    obtain rfl := Option.some.inj ho
    exact headNone_of_cnfMulPow hd
  | inn =>
    simp only [opAmt] at ho
    obtain rfl := Option.some.inj ho
    exact headNone_of_cnfMulPow hd

private theorem desc_add_low {D : Gen.Desc} {d : Cnf} {f : NONote} (h : D.add d = .low f) :
    (∃ g, D = .low g) ∧ HeadNone d := by
  cases D with
  | idx _ => simp [Gen.Desc.add] at h
  | low g =>
    cases d with
    | nil => exact ⟨⟨g, rfl⟩, trivial⟩
    | cons p t =>
      rcases p with ⟨o, e⟩
      cases o with
      | none => exact ⟨⟨g, rfl⟩, rfl⟩
      | some _ => simp [Gen.Desc.add] at h

private theorem finish_ne_low {o : Op} {i : ℕ} {u v : Expr} {D : Gen.Desc} {c : Cnf} {f : NONote}
    (h : finish o i u v D c = some (.low f)) : False := by
  unfold finish at h
  obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · have := Option.some.inj h; simp [pureD] at this
  · cases h

private theorem absorbS_none {D : Gen.Desc} {k' : SKey} {c d : Cnf}
    (h : absorbS D none k' c = some d) : k' = none ∧ d = c := by
  cases k' with
  | none => exact ⟨rfl, (Option.some.inj h).symm⟩
  | some _ => simp [absorbS] at h

private theorem sp_key_none {s : Sp} (h : s.key = some none) : s = .eps := by
  cases s with
  | eps => rfl
  | ins i p q =>
    rw [Sp.key.eq_def] at h
    obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h

private theorem NoHighSix.op {U V : Pat} (o : Op) (h : NoHighSix U) (k : NoHighSix V) :
    NoHighSix (opRows o U V) := by
  cases o with
  | opn => exact h.app k
  | cls => exact h.close k
  | inn => exact (h.app k).close (.node _ _)

private theorem NoHighSix.rowsTo (a : ℕ) : ∀ n p, NoHighSix (rowsTo a p n)
  | 0, _ => .nil
  | n + 1, p => (NoHighSix.node a p).app (NoHighSix.rowsTo a n (p + 1))

private theorem NoHighSix.zr : ∀ (rs : List ℕ) (j : ℕ), NoHighSix (Gen.zr rs j)
  | [], _ => .nil
  | r :: rs, j => (NoHighSix.node r j).app (NoHighSix.zr rs (j + 1))

private theorem NoHighSix.high {w : ℕ → ℕ → Pat} {b : ℕ → Pat}
    (h : ∀ i j, NoHighSix (w i j)) (k : ∀ j, NoHighSix (b j)) (N j : ℕ) :
    NoHighSix (highS w b N j) := by
  have dn : ∀ (n : ℕ) (A : Pc), (∀ rs i, NoHighSix (A rs i)) → ∀ rs i, NoHighSix (dnP w n A rs i) := by
    intro n
    induction n with
    | zero => exact fun _ a => a
    | succ n ih => exact fun A a => ih _ fun rs i => (h n _).app (a _ _)
  exact dn _ _ (fun rs i => ((h (N + 1) i).app ((k _).app (.zr _ _))).app (.node _ _)) _ _

private theorem NoHighSix.word_none : ∀ (e : Gen.Wd) {D : Gen.Desc} {c : Cnf},
    e.inc D none = some c → HeadNone c →
    (∀ j, NoHighSix (e.den j)) ∧ (∀ i j, NoHighSix (e.parts i j)) ∧ ∀ m j, NoHighSix (e.tl m j)
  | .one s, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨k', hk, habs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, _⟩ := absorbS_none habs
    obtain rfl := sp_key_none hk
    exact ⟨NoHighSix.eps, fun _ _ => .nil, fun _ _ => .nil⟩
  | .put s X, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨k', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, _, habs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, rfl⟩ := absorbS_none habs
    simp [HeadNone] at hc
  | .sm s X n, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨k', hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f, hf, habs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, _⟩ := absorbS_none habs
    obtain rfl := sp_key_none hk
    exact ⟨NoHighSix.placed NoHighSix.eps (smallG_no_high_six hf), fun _ _ => .nil, fun _ _ => .nil⟩
  | .cat a b, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hcx, hcy⟩ := headNone_of_cnfAdd hc
    have p := NoHighSix.word_none a hx hcx
    have q := NoHighSix.word_none b hy hcy
    refine ⟨fun j => (p.1 j).app (q.1 _), ?_, ?_⟩
    · rintro (_ | i) j
      · exact p.1 j
      · exact q.2.1 i j
    · rintro (_ | i) j
      · exact q.1 j
      · exact q.2.2 i j
  | .cap s a, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨k', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := absorbS_none h
      exact ⟨NoHighSix.cap (NoHighSix.word_none a hx (headNone_of_cnfMulPow hc)).1,
        fun _ _ => .nil, fun _ _ => .nil⟩
  | .inn s a, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨k', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := absorbS_none h
      exact ⟨fun j => (NoHighSix.cap (NoHighSix.word_none a hx (headNone_of_cnfMulPow hc)).1 j).app (.node _ _),
        fun _ _ => .nil, fun _ _ => .nil⟩
  | .ptr s a b, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨k', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := absorbS_none h
      obtain ⟨hcx, hcy⟩ := headNone_of_cnfAdd (headNone_of_cnfMulPow hc)
      exact ⟨fun j => (NoHighSix.cap (fun j => ((NoHighSix.word_none a hx hcx).1 j).app
          ((NoHighSix.word_none b hy hcy).1 _)) j).app (.node _ _),
        fun _ _ => .nil, fun _ _ => .nil⟩
  | .ovr s a X n, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨k', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := absorbS_none h
      exact ⟨NoHighSix.placed (NoHighSix.word_none a hx (headNone_of_cnfMulPow hc)).1 (smallG_no_high_six hf),
        fun _ _ => .nil, fun _ _ => .nil⟩
  | .nst s a b d, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨k', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := absorbS_none h
      obtain ⟨hxy, hcz⟩ := headNone_of_cnfAdd (headNone_of_cnfMulPow hc)
      obtain ⟨hcx, hcy⟩ := headNone_of_cnfAdd hxy
      exact ⟨fun j => ((((NoHighSix.word_none a hx hcx).1 _).app ((NoHighSix.word_none b hy hcy).1 _)).app
          ((((NoHighSix.word_none d hz hcz).1 _).app (.node _ _)).app (.node _ _))).app (.node _ _),
        fun _ _ => .nil, fun _ _ => .nil⟩
  | .hi s w N, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨k', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := absorbS_none h
      have p := NoHighSix.word_none w hx (headNone_of_cnfMulPow hc)
      refine ⟨fun j => ?_, fun _ _ => .nil, fun _ _ => .nil⟩
      rw [Gen.Wd.den.eq_def]; dsimp only
      split
      · exact NoHighSix.high p.2.1 (p.2.2 _) N j
      · exact p.1 j
  | .mk s w p v, D, c, h, hc => by
    rw [Gen.Wd.inc.eq_def] at h
    obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · obtain ⟨rfl, rfl⟩ := absorbS_none h
      have q := NoHighSix.word_none w hx (headNone_of_cnfMulPow hc)
      refine ⟨fun j => ?_, fun _ _ => .nil, fun _ _ => .nil⟩
      rw [Gen.Wd.den.eq_def]; dsimp only
      split
      · exact (q.1 j).app (.rowsTo _ _ _)
      · exact q.1 j

private theorem NoHighSix.leaf_low {n : ℕ} {U : Pat} {f : NONote} (h : leafG n U = some (.low f)) :
    NoHighSix U := by
  unfold leafG at h
  rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h | h
  · obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h
    simp [pureD] at heq
  · obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.mp h
    exact .expo h

private theorem NoHighSix.tree_low : ∀ (s : Tr) {f : NONote}, s.desc = some (.low f) → NoHighSix s.rows
  | .leaf U n, f, h => by rw [Tr.desc.eq_def] at h; exact .leaf_low h
  | .src p, f, h => by
    simp only [Tr.desc] at h
    split at h
    · have := Option.some.inj h; simp [pureD] at this
    · cases h
  | .stub U, f, h => by
    rw [Tr.desc.eq_def] at h
    obtain ⟨E, hE, hadd⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨g, rfl⟩, _⟩ := desc_add_low hadd
    exact ((NoHighSix.tree_low U hE).app (.stub _)).close (.node _ _)
  | .row o U s w, f, h => by
    rw [Tr.desc.eq_def] at h
    obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · unfold finS at h
      split at h
      · cases h
      · cases k with
        | some k' => exact (finish_ne_low h).elim
        | none =>
          obtain ⟨d, hd, hadd⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨⟨g, rfl⟩, hdn⟩ := desc_add_low hadd
          exact .op o (NoHighSix.tree_low U hE)
            ((NoHighSix.word_none w hc (headNone_of_opAmt hd hdn)).1 _)
  | .big o U X s w, f, h => by
    rw [Tr.desc.eq_def] at h
    obtain ⟨E, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · unfold finS at h
      split at h
      · cases h
      · cases k with
        | some k' => exact (finish_ne_low h).elim
        | none =>
          obtain ⟨d, _, hadd⟩ := Option.map_eq_some_iff.mp h
          simp [pureD, Gen.Desc.add] at hadd
    · cases h

private theorem desc_eq_low_of_rank {D : Gen.Desc} (ok : D.Ok) {f : NONote}
    (hr : D.rank = ε_ f.repr) : ∃ g : NONote, D = .low g := by
  cases D with
  | low g => exact ⟨g, rfl⟩
  | idx c =>
    exfalso
    obtain ⟨_, _, hlead⟩ := ok
    have hge : Alexander313.Carlson.coreBound ≤ cnfVal (fun a : O => ε_ a) c := hlead.ge
    have hlt : f.repr < Alexander313.Carlson.coreBound := nonote_repr_lt_coreBound f
    have hlt' : ε_ f.repr < ε_ (cnfVal (fun a : O => ε_ a) c) :=
      (isNormal_veblen (1 : O)).strictMono (hlt.trans_le hge)
    exact hlt'.ne hr.symm

/-- Every tape in `TreeIn Q` of low epsilon rank `ε_ f.repr` (`f : NONote`) has `Q.drop 3`
free of 6-entry rows with step `3` and head `≥ 3`. -/
theorem treeIn_low_no_high_six {f : NONote} {Q : Pat} (t : TreeIn Q)
    (rQ : HasRankRaw Q (ε_ f.repr)) :
    ∀ q ∈ Q.drop 3, q.1.length = 6 → q.2 = 3 → q.1.headD 0 < 3 := by
  obtain ⟨U, rfl, s, rfl, g⟩ := t
  obtain ⟨D, g⟩ := Option.isSome_iff_exists.mp g
  have hreads := s.reads g
  have hDrank : D.rank = ε_ f.repr := hasRankRaw_unique hreads.block.rank rQ
  obtain ⟨g', rfl⟩ := desc_eq_low_of_rank hreads.ok hDrank
  have hno := NoHighSix.tree_low s g
  have hdrop : (stem ++ s.rows).drop 3 = s.rows := rfl
  rw [hdrop]
  exact hno

/-! ## Section 5: Unconditional `Q.length + 6 ≤ 2 * P.length` and `third_one_call_ge_14` -/

/-- **Unconditional sharp one-call bound (`FlatTape`-strength `+ 6`) for every low-epsilon
`TreeIn Q` of length ≥ 10**: `Q.length + 6 ≤ 2 * P.length`. -/
theorem treeIn_low_call_six {f : NONote} {P Q : Pat} (t : TreeIn Q) (l10 : 10 ≤ Q.length)
    (v : Valid P) (u : Calc.Unary P Q) (r : HasRankRaw P (ε_ f.repr)) :
    Q.length + 6 ≤ 2 * P.length := by
  have hrankQ : HasRankRaw Q (ε_ f.repr) := calls_rank (eps_not_succ _) (.single u) r
  have hnoS := treeIn_low_no_high_six t hrankQ
  have h6 := treeIn_le_six t
  obtain ⟨U, rfl, s, rfl, g⟩ := t
  obtain ⟨D, g⟩ := Option.isSome_iff_exists.mp g
  have bQ0 := (s.reads g).block
  have hDrank : D.rank = ε_ f.repr := hasRankRaw_unique bQ0.rank hrankQ
  have bQ : Block s.rows (ε_ f.repr) := hDrank ▸ bQ0
  rcases block_call_six_or_high_six bQ l10 v u h6 with hle | ⟨_, q, hq, hq6, hq3, hqs⟩
  · exact hle
  · exfalso
    have hq' : q ∈ (stem ++ s.rows).drop 3 := by simpa [show stem.length = 3 by decide] using hq
    exact absurd (hnoS q hq' hq6 hqs) (by omega)

/-- **Unconditional exact `ThirdOn` one-call lower bound for EVERY `L = 6 + wN eC f.1 ≥ 14`**
(including `L = 15`, closing the sole exception of `GeminiCrossRootThirdCallExact.third_one_call_ge_14_ne_15`). -/
theorem third_one_call_ge_14 {f : NONote} (h : Att (.low f)) (big : 8 ≤ wN eC f.1)
    {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr)) :
    6 + wN eC f.1 + 16 ≤ 3 * P.length :=
  third_one_call_of_no_high_six h big t v u r
    (treeIn_low_no_high_six t (calls_rank (eps_not_succ _) (.single u) r))

end LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen

#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.lawful_S_gt_powerLimit
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.pathBlock_no_high_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.assembled_no_high_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.smallG_no_high_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.treeIn_low_no_high_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.treeIn_low_call_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallFifteen.third_one_call_ge_14
