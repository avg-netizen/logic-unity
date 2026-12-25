import LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2

/-!
# CROSS-ROOT (Item #19, Round 3): Closing `Red5Laws` and `LiftOrd`

Building on `LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2` (which proved `inCh_noVInit`,
`noDropChild_of_lw`, `WUMap.not_lx`, `rt_red5_of_good`, `upMap_to_wumap`, and
`liftOrd_of_red5_laws`), this module proves the remaining `Red5Laws` invariants on `InCh` tapes.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4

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
open LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2
open Kd

/-! ## 1. Unconditional `Dp5` on `InCh` (`Red5Laws.dp`) via `JL5` -/

/-- A jumped row `r` that is also dropped by `isDrop5 g n`. -/
def Jp5 (g : ℕ → Kd) (n a r : ℕ) : Prop := Jp g a r ∧ isDrop5 g n r

/-- Strengthened jumped-row law: every jumped row is dropped by `isDrop5`. -/
def JL5 (g : ℕ → Kd) (n : ℕ) : Prop :=
  ∀ i a, 1 ≤ i → i ≤ n → thru (g i) = some a → ∀ r, a < r → r < i → a ≤ pt g r ∨ Jp5 g n a r

/-- Strengthened `JW` for rule-4 rounds: jumped rows strictly before `n` are dropped by `isDrop5`. -/
def JW5 (g : ℕ → Kd) (a n : ℕ) : Prop :=
  ∀ r, a < r → r ≤ n → a ≤ pt g r ∨ (Jp g a r ∧ (r < n → isDrop5 g n r)) ∨ g r = g a

/-- Strengthened cone laws: `Good` and `JL5`. -/
structure Lw5 (g : ℕ → Kd) (n : ℕ) : Prop where
  good : Good g (n + 1)
  jl5 : JL5 g n

theorem Lw5.jl (T : Lw5 g n) : JL g n :=
  fun i a i1 in_ e r ar ri => (T.jl5 i a i1 in_ e r ar ri).imp_right And.left

theorem Lw5.lw (T : Lw5 g n) : Lw g n := ⟨T.good, T.jl⟩

private theorem up_strictMono {a d x y : ℕ} (h : x < y) : Shape.up a d x < Shape.up a d y := by
  unfold Shape.up; split <;> split <;> omega

private theorem isDrop5_congr_upto {g h : ℕ → Kd} {n m k r : ℕ}
    (G : Good g (n + 1)) (E : ∀ j ≤ k, h j = g j) (hD : isDrop5 g n r)
    (hrk : r + 1 ≤ k) (hkm : k ≤ m)
    (hc3 : ∀ u, g r = .N u → g (r + 1) = .N u → r + 2 ≤ n → pt g (r + 2) = r + 1 → r + 2 ≤ k) :
    isDrop5 h m r := by
  obtain ⟨hr3, hrn, u, y, hNr, hKu, hcl⟩ := hD
  have hur : u < r := by
    have := pt_lt (G r (by omega) (by omega)) (by omega)
    rwa [pt_N hNr] at this
  refine ⟨hr3, by omega, u, y, (E r (by omega)).trans hNr, (E u (by omega)).trans hKu, ?_⟩
  rcases hcl with hF | ⟨hC2a, hC2b⟩ | ⟨hN1, hr2n, hpt2⟩
  · exact .inl ((E (r + 1) hrk).trans hF)
  · exact .inr (.inl ⟨by rwa [pt_congr (E (r + 1) hrk)], by rwa [pt_congr (E (r + 1) hrk)]⟩)
  · have hr2k := hc3 u hNr hN1 hr2n hpt2
    exact .inr (.inr ⟨(E (r + 1) hrk).trans hN1, by omega, by rwa [pt_congr (E (r + 2) hr2k)]⟩)

private theorem jp5_congr_of_thru {g h : ℕ → Kd} {n m k i a r : ℕ}
    (G : Good g (n + 1)) (E : ∀ j ≤ k, h j = g j)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hik : i ≤ k) (hkm : k ≤ m)
    (he : thru (g i) = some a) (har : a < r) (hri : r < i) (hJ : Jp5 g n a r) :
    Jp5 h m a r := by
  have ha := thru_lt G hi1 hin he
  refine ⟨hJ.1.congr (n := i) (G.mono (by omega)) (fun j hj => E j (by omega)) (by omega) (by omega) (by omega), ?_⟩
  refine isDrop5_congr_upto G E hJ.2 (by omega) hkm fun u hNr hN1 _ _ => ?_
  by_contra hlt
  have hri1 : r + 1 = i := by omega
  rw [hri1] at hN1
  rw [hN1] at he
  simp [thru] at he
  obtain ⟨u', _, hNr', _, hHh⟩ := hJ.1
  rw [hNr'] at hNr; cases hNr
  have := hHh.lt G (by omega) (by omega)
  omega

theorem JL5.pre {g : ℕ → Kd} {n m : ℕ} (G : Good g (n + 1)) (J : JL5 g n) (hmn : m ≤ n) : JL5 g m := by
  intro i a i1 im e r ar ri
  rcases J i a i1 (by omega) e r ar ri with w | w
  · exact .inl w
  · exact .inr (jp5_congr_of_thru G (fun _ _ => rfl) i1 (by omega) im le_rfl e ar ri w)

theorem JL5.congr {g h : ℕ → Kd} {n : ℕ} (G : Good g (n + 1)) (J : JL5 g n)
    (E : ∀ i ≤ n, h i = g i) : JL5 h n := by
  intro i a i1 in_ e r ar ri
  rw [E i in_] at e
  rcases J i a i1 in_ e r ar ri with w | w
  · exact .inl (by rwa [pt_congr (E r (by omega))])
  · exact .inr (jp5_congr_of_thru G E i1 in_ in_ le_rfl e ar ri w)

theorem Lw5.pre (T : Lw5 g n) (l : m ≤ n) : Lw5 g m :=
  ⟨T.good.mono (by omega), T.jl5.pre T.good l⟩

/-- `isDrop5` is preserved under `Cop` shifting for `st < r < i < en` with `Jp g a r`. -/
private theorem isDrop5_cop_shift {g h : ℕ → Kd} {st en n d i a r : ℕ}
    (G : Good g (n + 1)) (X : Cop g h st en n d)
    (hk : ∀ y, g st = K y → ∃ y', h (n + 1) = K y')
    (hi : i < en) (he : thru (g i) = some a)
    (hsa : st ≤ a) (har : a < r) (hri : r < i)
    (hJ : Jp5 g n a r) :
    isDrop5 h (n + (en - st)) (r + d) := by
  have three := X.three; have lt := X.lt; have sh := X.sh; have le := X.le
  obtain ⟨hr3, _, u, y, hNr, hKu, hcl⟩ := hJ.2
  have hur : u < r := by
    have := pt_lt (G r (by omega) (by omega)) (by omega)
    rwa [pt_N hNr] at this
  have hor := X.ov r (by omega) (by omega)
  rw [pt_N hNr] at hor
  have hk1 : ∃ y', h (u + d) = K y' := by
    rcases hor.eq_or_lt with hEq | hLt
    · obtain ⟨y', hy'⟩ := hk y (by rw [hEq]; exact hKu)
      exact ⟨y', by rw [← hEq, sh]; exact hy'⟩
    · exact ⟨_, by rw [X.new u hLt (by omega), hKu]; rfl⟩
  obtain ⟨y', hKu'⟩ := hk1
  have hNr' : h (r + d) = N (u + d) := by
    rw [X.new r (by omega) (by omega), hNr, Kd.up, up_ge hor]
  refine ⟨by omega, by omega, u + d, y', hNr', hKu', ?_⟩
  have hr1_lt : r + 1 < en := by omega
  have hr1_ov := X.ov (r + 1) (by omega) hr1_lt
  have hE1 := X.new (r + 1) (by omega) hr1_lt
  rcases hcl with hF | ⟨hC2a, hC2b⟩ | ⟨hN1, hr2n, hpt2⟩
  · left
    rw [show r + d + 1 = r + 1 + d by omega, hE1, hF, Kd.up, up_ge hor]
  · right; left
    rw [show r + d + 1 = r + 1 + d by omega, pt_sh hE1 three (by omega) hr1_ov]
    omega
  · right; right
    have hr1_lt_i : r + 1 < i := by
      by_contra hge
      have hri1 : r + 1 = i := by omega
      rw [hri1] at hN1; rw [hN1] at he; simp [thru] at he
      obtain ⟨u', _, hNr', _, hHh⟩ := hJ.1
      rw [hNr'] at hNr; cases hNr
      have := hHh.lt G (by omega) (by omega)
      omega
    have hr2_lt : r + 2 < en := by omega
    have hr2_ov := X.ov (r + 2) (by omega) hr2_lt
    have hE2 := X.new (r + 2) (by omega) hr2_lt
    refine ⟨?_, by omega, ?_⟩
    · rw [show r + d + 1 = r + 1 + d by omega, hE1, hN1, Kd.up, up_ge hor]
    · rw [show r + d + 2 = r + 2 + d by omega, pt_sh hE2 three (by omega) hr2_ov, hpt2]
      omega

theorem JL5.cop {g h : ℕ → Kd} {st en n d : ℕ}
    (J : JL5 g n) (G : Good g (n + 1)) (X : Cop g h st en n d)
    (hf : ∀ a, thru (h (n + 1)) = some a →
      1 ≤ a ∧ a ≤ n ∧ ∀ r, a < r → r ≤ n → a ≤ pt g r ∨ (Jp g a r ∧ isDrop5 h (n + (en - st)) r))
    (hk : ∀ y, g st = K y → ∃ y', h (n + 1) = K y') :
    JL5 h (n + (en - st)) := by
  have three := X.three; have lt := X.lt; have sh := X.sh; have le := X.le
  have hhup : ∀ {u a}, Hh g u a → st ≤ u → 1 ≤ a → a < en → Hh h (u + d) (a + d) := by
    intro u a H su
    induction H with
    | @F a e =>
      intro a1 ae
      have := ((law_F e).mp (G a a1 (by omega))).2.1
      exact .F (by rw [X.new a (by omega) ae, e, Kd.up, up_ge su])
    | @S a z e _ ih =>
      intro a1 ae
      have := (law_S e).mp (G a a1 (by omega))
      exact .S (z := z + d) (by rw [X.new a (by omega) ae, e, Kd.up, up_ge su, up_ge (by omega)])
        (ih (by omega) (by omega))
  intro i a i1 il e r ar ri
  rcases Nat.lt_trichotomy i (n + 1) with c | rfl | c
  · have hi_old : thru (g i) = some a := by rwa [X.old i (by omega)] at e
    rcases J i a i1 (by omega) hi_old r ar ri with w | w
    · exact .inl (by rwa [pt_congr (X.old r (by omega))])
    · exact .inr (jp5_congr_of_thru G X.old i1 (by omega) (by omega) (by omega) hi_old ar ri w)
  · obtain ⟨a1, an, H⟩ := hf a e
    rcases H r ar (by omega) with w | ⟨wJ, wD⟩
    · exact .inl (by rwa [pt_congr (X.old r (by omega))])
    · exact .inr ⟨wJ.congr G X.old a1 an (by omega), wD⟩
  · obtain ⟨i, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
    have E := X.new i (by omega) (by omega)
    rw [E] at e
    obtain ⟨a, e', rfl⟩ := thru_inv e
    clear e; rename' e' => e
    have o := X.ov i (by omega) (by omega)
    rw [pt_link (thru_link e)] at o
    rw [up_ge o] at ar ⊢
    obtain ⟨r, rfl⟩ : ∃ r0, r = r0 + d := ⟨r - d, by omega⟩
    have Er := X.new r (by omega) (by omega)
    have or := X.ov r (by omega) (by omega)
    rcases J i a (by omega) (by omega) e r (by omega) (by omega) with w | w
    · exact .inl (by rw [pt_sh Er three (by omega) or]; omega)
    · obtain ⟨⟨u, y, f1, f2, f3⟩, hDr⟩ := w
      rw [pt_N f1] at or
      have ul := f3.lt G (by omega) (by omega)
      have k1 : ∃ y', h (u + d) = K y' := by
        rcases or.eq_or_lt with c' | c'
        · obtain ⟨y', hy⟩ := hk y (by rw [c']; exact f2)
          exact ⟨y', by rw [← c', sh]; exact hy⟩
        · exact ⟨_, by rw [X.new u c' (by omega), f2]; rfl⟩
      obtain ⟨y', k1⟩ := k1
      refine .inr ⟨⟨u + d, y', by rw [Er, f1, Kd.up, up_ge or], k1,
        hhup f3 or (by omega) (by omega)⟩,
        isDrop5_cop_shift G X hk (by omega) e o (by omega) (by omega) ⟨⟨u, y, f1, f2, f3⟩, hDr⟩⟩

/-- `isDrop5` is preserved under `Round` shifting for `a ≤ r < n`. -/
private theorem isDrop5_round_shift {g h : ℕ → Kd} {a n d r : ℕ}
    (G : Good g (n + 1)) (C : Round g h a (n + 1) d)
    (har : a ≤ r) (hrn : r < n) (hD : isDrop5 g n r) :
    isDrop5 h (n + d) (r + d) := by
  have old : ∀ i ≤ n, h i = g i := fun i l => C.old i (by omega)
  have ptu : ∀ x, a ≤ x → x ≤ n → pt h (x + d) = Shape.up a d (pt g x) :=
    fun x u v => round_pt G C u (by omega)
  obtain ⟨hr3, _, u, y, hNr, hKu, hcl⟩ := hD
  have hur : u < r := by
    have := pt_lt (G r (by omega) (by omega)) (by omega)
    rwa [pt_N hNr] at this
  have hu3 : 3 ≤ u := ((law_N hNr).mp (G r (by omega) (by omega))).1
  have hKu' : h (Shape.up a d u) = K (Shape.up a d y) := by
    by_cases w : a ≤ u
    · rw [up_ge w, C.new u w (by omega), hKu]; rfl
    · have hyu : y < u := by
        have := ((law_K hKu).mp (G u (by omega) (by omega))).2.1
        exact this
      rw [up_lt (by omega), up_lt (by omega), old u (by omega), hKu]
  have hNr' : h (r + d) = N (up a d u) := by
    rw [C.new r har (by omega), hNr]; rfl
  refine ⟨by omega, by omega, up a d u, up a d y, hNr', hKu', ?_⟩
  rcases hcl with hF | ⟨hC2a, hC2b⟩ | ⟨hN1, hr2n, hpt2⟩
  · left
    rw [show r + d + 1 = r + 1 + d by omega, C.new (r + 1) (by omega) (by omega), hF]; rfl
  · right; left
    rw [show r + d + 1 = r + 1 + d by omega, ptu (r + 1) (by omega) (by omega)]
    exact ⟨up_strictMono hC2a, by have := up_strictMono (a := a) (d := d) hC2b; rwa [up_ge har] at this⟩
  · right; right
    refine ⟨?_, by omega, ?_⟩
    · rw [show r + d + 1 = r + 1 + d by omega, C.new (r + 1) (by omega) (by omega), hN1]; rfl
    · rw [show r + d + 2 = r + 2 + d by omega, ptu (r + 2) (by omega) hr2n, hpt2, up_ge (by omega)]
      omega

/-- At the seam `r = n` of a rule-4 round, if `Jp g a n` then `h (n+1) = g a` drops `n`. -/
private theorem isDrop5_round_seam {g h : ℕ → Kd} {a n d : ℕ}
    (G : Good g (n + 1)) (C : Round g h a (n + 1) d)
    (ha3 : 3 ≤ a) (han : a < n) (hJ : Jp g a n) :
    isDrop5 h (n + d) n := by
  have hsh := C.shift; have hlt := C.lt
  have old : ∀ i ≤ n, h i = g i := fun i l => C.old i (by omega)
  have hga : h (n + 1) = g a := by
    have := round_same G C (m := a) rfl le_rfl C.lt
    rwa [show a + d = n + 1 by omega] at this
  obtain ⟨u, y, hNn, hKu, hHh⟩ := hJ
  have hu_lt_a : u < a := hHh.lt G (by omega) (by omega)
  refine ⟨by omega, by omega, u, y, (old n le_rfl).trans hNn, (old u (by omega)).trans hKu, ?_⟩
  cases hHh with
  | F hFa =>
    exact .inl (hga.trans hFa)
  | S hSa hHz =>
    have hz := (law_S hSa).mp (G a (by omega) (by omega))
    have hu_lt_z : u < _ := hHz.lt G (by omega) (by omega)
    right; left
    rw [pt_S (hga.trans hSa)]
    omega

theorem JL5.round {g h : ℕ → Kd} {a n d : ℕ}
    (J : JL5 g n) (G : Good g (n + 1)) (C : Round g h a (n + 1) d) (W : JW5 g a n) :
    JL5 h (n + d) ∧ JW5 h a (n + d) := by
  have three := C.three; have lt := C.lt; have sh := C.shift
  have old : ∀ i ≤ n, h i = g i := fun i l => C.old i (by omega)
  have ptu : ∀ r, a ≤ r → r ≤ n → pt h (r + d) = up a d (pt g r) :=
    fun r x y => round_pt G C x (by omega)
  have ule : ∀ x, x ≤ Shape.up a d x := fun x => by unfold Shape.up; split <;> omega
  have hhup : ∀ {u b}, Hh g u b → 1 ≤ b → b ≤ n → Hh h (up a d u) (up a d b) := by
    intro u b H
    induction H with
    | @F b e =>
      intro b1 bn
      have := ((law_F e).mp (G b b1 (by omega))).2.1
      by_cases w : a ≤ b
      · rw [up_ge w]; exact .F (by rw [C.new b w (by omega), e]; rfl)
      · rw [up_lt (by omega), up_lt (by omega)]; exact .F ((old b bn).trans e)
    | @S b z e _ ih =>
      intro b1 bn
      have := (law_S e).mp (G b b1 (by omega))
      have I := ih (by omega) (by omega)
      by_cases w : a ≤ b
      · rw [up_ge w]; exact .S (by rw [C.new b w (by omega), e]; rfl) I
      · rw [up_lt (r := b) (by omega)]; rw [up_lt (r := u) (by omega), up_lt (r := z) (by omega)] at I
        rw [up_lt (by omega)]; exact .S ((old b bn).trans e) I
  have jpup : ∀ {b r}, Jp g b r → 1 ≤ b → b ≤ n → a ≤ r → r ≤ n → Jp h (up a d b) (r + d) := by
    rintro b r ⟨u, y, f1, f2, f3⟩ b1 bn ar rn
    have := f3.lt G b1 bn
    refine ⟨up a d u, up a d y, by rw [C.new r ar (by omega), f1]; rfl, ?_, hhup f3 b1 bn⟩
    by_cases w : a ≤ u
    · rw [up_ge w, C.new u w (by omega), f2]; rfl
    · have := ((law_K f2).mp (G u (by have := f3.ge G b1 bn; omega) (by omega))).2.1
      rw [up_lt (by omega), up_lt (by omega), old u (by omega), f2]
  have isDrop5_old_lt : ∀ r, r < n → isDrop5 g n r → isDrop5 h (n + d) r := by
    intro r hrn hD
    refine isDrop5_congr_upto G old hD (by omega) (by omega) fun _ _ _ hr2n _ => hr2n
  -- rows after the reference `b` of row `a`
  have U : ∀ b, thru (g a) = some b → ∀ r, b < r → r ≤ n →
      b ≤ pt g r ∨ (Jp g b r ∧ (r < n → isDrop5 g n r)) := fun b e r x y => by
    have hb := thru_lt G (by omega) (by omega) e
    rcases Nat.lt_trichotomy r a with c | rfl | c
    · rcases J a b (by omega) (by omega) e r x c with w | w
      · exact .inl w
      · exact .inr ⟨w.1, fun _ => w.2⟩
    · exact .inl (pt_link (thru_link e)).ge
    · rcases W r c y with w | ⟨⟨u, y', f1, f2, f3⟩, hDr⟩ | w
      · exact .inl (by omega)
      · cases f3 with
        | F f => rw [f] at e; cases e
        | S f f3 => rw [f] at e; cases e; exact .inr ⟨⟨u, y', f1, f2, f3⟩, hDr⟩
      · exact .inl (by rw [pt_congr (h := g) (g := fun _ => g a) (n := r) w]; exact (pt_link (g := fun _ => g a) (thru_link e)).ge)
  -- a row with the reference `b` of row `a` in `h`
  have V : ∀ b, thru (g a) = some b → ∀ r, b < r → r < n + d → b ≤ pt h r ∨ Jp5 h (n + d) b r := by
    intro b e r x y
    have hb := thru_lt G (by omega) (by omega) e
    rcases Nat.lt_or_ge n r with c | c
    · obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + d := ⟨r - d, by omega⟩
      rcases U b e r0 (by omega) (by omega) with w | ⟨wJ, wD⟩
      · exact .inl (by rw [ptu r0 (by omega) (by omega)]; exact w.trans (ule _))
      · have hJp := jpup wJ (by omega) (by omega) (by omega) (by omega)
        rw [up_lt hb.2] at hJp
        exact .inr ⟨hJp, isDrop5_round_shift G C (by omega) (by omega) (wD (by omega))⟩
    · rcases U b e r x c with w | ⟨wJ, wD⟩
      · exact .inl (by rwa [pt_congr (old r c)])
      · rcases c.eq_or_lt with hrn | hrn
        · -- seam case `r = n`
          subst hrn
          have hJp : Jp h b r := wJ.congr G old (by omega) (by omega) le_rfl
          have hga : h (r + 1) = g a := by
            have := round_same G C (m := a) rfl le_rfl lt
            rwa [show a + d = r + 1 by omega] at this
          obtain ⟨u, y', f1, f2, f3⟩ := wJ
          have hu_lt_b : u < b := f3.lt G (by omega) (by omega)
          have hDn : isDrop5 h (r + d) r := by
            refine ⟨by omega, by omega, u, y', (old r le_rfl).trans f1, (old u (by omega)).trans f2, ?_⟩
            right; left
            rw [pt_congr (g := fun _ => g a) hga, pt_link (g := fun _ => g a) (thru_link e)]
            omega
          exact .inr ⟨hJp, hDn⟩
        · exact .inr ⟨wJ.congr G old (by omega) (by omega) (by omega), isDrop5_old_lt r hrn (wD hrn)⟩
  constructor
  · intro i b i1 il e r br ri
    rcases Nat.lt_or_ge n i with c | c
    swap
    · have hi_old : thru (g i) = some b := by rwa [old i c] at e
      rcases J i b i1 c hi_old r br ri with w | w
      · exact .inl (by rwa [pt_congr (old r (by omega))])
      · exact .inr (jp5_congr_of_thru G old i1 c c (by omega) hi_old br ri w)
    obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
    rw [C.new i0 (by omega) (by omega)] at e
    obtain ⟨b, e', rfl⟩ := thru_inv e
    clear e; rename' e' => e
    have hb := thru_lt G (by omega) (by omega) e
    by_cases ab : a ≤ b
    · rw [up_ge ab] at br ⊢
      obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + d := ⟨r - d, by omega⟩
      rcases J i0 b (by omega) (by omega) e r0 (by omega) (by omega) with w | w
      · exact .inl (by rw [ptu r0 (by omega) (by omega), up_ge (by omega)]; omega)
      · have hJp := jpup w.1 (by omega) (by omega) (by omega) (by omega)
        rw [up_ge ab] at hJp
        exact .inr ⟨hJp, isDrop5_round_shift G C (by omega) (by omega) w.2⟩
    rw [up_lt (by omega)] at br ⊢
    rcases (show a ≤ i0 by omega).eq_or_lt with rfl | ai
    · exact V b e r br (by omega)
    rcases W i0 ai (by omega) with w | ⟨⟨u, y, f1, f2, f3⟩, _⟩ | w
    · rw [pt_link (thru_link e)] at w; omega
    · rw [f1] at e; cases e
      have o := f3.over G (by omega) (by omega)
      have all : ∀ r, b < r → r ≤ n → b ≤ pt g r := fun r x y => by
        rcases Nat.lt_or_ge a r with c | c
        · rcases W r c y with w | ⟨⟨u', _, f1', _, f3'⟩, _⟩ | w
          · omega
          · rw [pt_N f1', f3.uniq f3']
          · have q := o a (by omega) (by omega)
            cases f3 with
            | F f => rw [pt_F (w.trans f)]
            | S f f3 => rw [pt_S (w.trans f)]; rwa [pt_S f] at q
        · exact o r x (by omega)
      left
      rcases Nat.lt_or_ge n r with c | c
      · obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + d := ⟨r - d, by omega⟩
        rw [ptu r0 (by omega) (by omega)]; exact (all r0 (by omega) (by omega)).trans (ule _)
      · rw [pt_congr (old r c)]; exact all r br c
    · rw [w] at e; exact V b e r br (by omega)
  · intro r ar rl
    rcases Nat.lt_or_ge n r with c | c
    · obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + d := ⟨r - d, by omega⟩
      rw [old a (by omega)]
      rcases (show a ≤ r0 by omega).eq_or_lt with rfl | ar'
      · exact .inr (.inr (round_same G C rfl le_rfl lt))
      rcases W r0 ar' (by omega) with w | ⟨wJ, wD⟩ | w
      · exact .inl (by rw [ptu r0 (by omega) (by omega), up_ge w]; omega)
      · right; left
        obtain ⟨u, y, f1, f2, f3⟩ := wJ
        have ul := f3.lt G (by omega) (by omega)
        have := ((law_K f2).mp (G u (by have := f3.ge G (by omega) (by omega); omega) (by omega))).2.1
        refine ⟨⟨u, y, by rw [C.new r0 (by omega) (by omega), f1, Kd.up, up_lt ul],
          (old u (by omega)).trans f2, f3.congr G old (by omega) (by omega)⟩, fun hrlt => ?_⟩
        exact isDrop5_round_shift G C (by omega) (by omega) (wD (by omega))
      · exact .inr (.inr (round_same G C w (by omega) (by omega)))
    · rw [old a (by omega)]
      rcases W r ar c with w | ⟨wJ, wD⟩ | w
      · exact .inl (by rwa [pt_congr (old r c)])
      · right; left
        refine ⟨wJ.congr G old (by omega) (by omega) c, fun _ => ?_⟩
        rcases c.eq_or_lt with rfl | hrn
        · exact isDrop5_round_seam G C three (by omega) wJ
        · exact isDrop5_old_lt r hrn (wD hrn)
      · exact .inr (.inr ((old r c).trans w))

theorem round_lw5 {g : ℕ → Kd} {n a : ℕ} (T : Lw5 g n) (W : Wide g a (n + 1)) (Wj : JW5 g a n)
    (p : 3 ≤ a) (l : a < n + 1) :
    ∃ h m, Estep a (tape g n) = some (tape h m) ∧ Lw5 h m ∧ Wide h a (m + 1) ∧ JW5 h a m ∧
      a < m + 1 ∧ (∀ i ≤ n, h i = g i) ∧ n < m ∧ h (n + 1) = g a := by
  have G := T.good
  let h : ℕ → Kd := fun i => if i < n + 1 then g i else (g (i - (n + 1 - a))).up a (n + 1 - a)
  have C : Round g h a (n + 1) (n + 1 - a) := ⟨p, l, by omega, fun i c => if_pos c, fun i u v => by
    show (if _ then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel], W⟩
  have JJ := T.jl5.round G C Wj
  have hW : JW g a n := fun r x y => (Wj r x y).imp_right fun z => z.imp_left And.left
  obtain ⟨h', m', he', _, _, _, _, ho', _, _⟩ := round_lw T.lw W hW p l
  -- `h` is the exact same function used in `round_lw`!
  refine ⟨h, n + (n + 1 - a), ?_, ⟨by simpa [Nat.add_right_comm] using open_good G C, JJ.1⟩,
    by simpa [Nat.add_right_comm] using round_wide G C, JJ.2, by omega,
    fun i l => C.old i (by omega), by omega, by
      have := round_same G C (m := a) rfl le_rfl l
      rwa [show a + (n + 1 - a) = n + 1 by omega] at this⟩
  have split : tape g n = tape g (a - 1) ++ (List.range (n + 1 - a)).map fun i => row g (a + i) := by
    conv_lhs => rw [show n = (a - 1) + (n + 1 - a) by omega]
    unfold tape
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]; rw [show a - 1 + i + 1 = a + i by omega]
  unfold Estep
  rw [tape_length]
  conv_lhs => rw [split]
  rw [copied_snoc (blk' := (List.range (n + 1 - a)).map fun i => row h (a + i + (n + 1 - a)))
    (by rw [tape_length]; omega) (by simp; omega) (by omega), ← split]
  · congr 1
    rw [← tape_old G (fun i l => C.old i (by omega))]
    unfold tape
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]; rw [show a + i + (n + 1 - a) = n + i + 1 by omega]
  · refine optMap_map _ _ _ _ fun i m => ?_
    have := List.mem_range.mp m
    show Option.map _ _ = _
    have e : n + 1 = a + (n + 1 - a) := by omega
    have := ap_shift (a := a) (d := n + 1 - a) (by omega) (s := (row g (a + i)).1) fun x m => by
      have := row_le G (by omega) (by omega) x m; omega
    rw [← e] at this
    rw [this, Option.map_some, ← open_row G C (by omega) (by omega)]
    rfl

theorem rounds_lw5 : ∀ (k : ℕ) {g : ℕ → Kd} {n : ℕ}, Lw5 g n → Wide g a (n + 1) → JW5 g a n →
    3 ≤ a → a < n + 1 → ∀ {Q}, Eiter a k (tape g n) = some Q →
    ∃ h m, Q = tape h m ∧ Lw5 h m ∧ (∀ i ≤ n, h i = g i) ∧ (m = n ∨ n < m ∧ h (n + 1) = g a)
  | 0, _, _, G, _, _, _, _, _, e => by
      obtain rfl := Option.some.inj e; exact ⟨_, _, rfl, G, fun _ _ => rfl, .inl rfl⟩
  | k + 1, _, _, G, W, Wj, p, l, _, e => by
      obtain ⟨h, m, e1, G', W', Wj', l', o, nm, w⟩ := round_lw5 G W Wj p l
      rw [Eiter, e1, Option.bind_some] at e
      obtain ⟨h', m', e2, G2, o2, H⟩ := rounds_lw5 k G' W' Wj' p l' e
      refine ⟨h', m', e2, G2, fun i l => (o2 i (by omega)).trans (o i l),
        .inr ⟨by omega, (o2 _ (by omega)).trans w⟩⟩

theorem Lw5.glue {g : ℕ → Kd} {st en n : ℕ} {k' : Kd} (T : Lw5 g (n + 1))
    (s3 : 3 ≤ st) (se : st < en) (el : en ≤ n + 1) (o : ∀ i, st < i → i < en → st ≤ pt g i)
    (H : Good (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (en - st) + 1))
    (hf : ∀ a, thru k' = some a → 1 ≤ a ∧ a ≤ n ∧
      ∀ r, a < r → r ≤ n → a ≤ pt g r ∨ (Jp g a r ∧ isDrop5 (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (en - st)) r))
    (hk : ∀ y, g st = K y → ∃ y', k' = K y') :
    Lw5 (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (en - st)) :=
  ⟨H, (T.jl5.pre T.good (by omega)).cop (T.good.mono (by omega))
    ⟨s3, se, by omega, by omega, fun i l => glue_old (by omega), fun i a _ => glue_new (by omega) a, o⟩
    (fun a e => hf a (by rwa [glue_at] at e)) fun y e => by rw [glue_at]; exact hk y e⟩

/-- Every `rawStep` preserves `Lw5`. -/
theorem Lw5.step {g : ℕ → Kd} {n j : ℕ} {Q : Pat} (T : Lw5 g n) (two' : 2 ≤ n)
    (e : rawStep (tape g n) j = some Q) : ∃ h m, Q = tape h m ∧ Lw5 h m := by
  have G := T.good
  rcases Nat.lt_or_ge n 3 with small | big
  · obtain rfl : n = 2 := by omega
    unfold rawStep at e
    rw [show Raw.case (tape g 2) = .zero by unfold Raw.case; rw [if_pos (by simp)]] at e
    cases e
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have n2 : 2 ≤ n := by omega
  have L := G (n + 1) (by omega) (by omega)
  have dropped : ∀ {Q}, some (tape g (n + 1)).dropLast = some Q → ∃ h m, Q = tape h m ∧ Lw5 h m := fun q => by
    obtain rfl := Option.some.inj q
    exact ⟨g, n, tape_dropLast, T.pre (by omega)⟩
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
  have fin : ∀ {h m}, Goes g n h m → Raw.case (tape g (n + 1)) = .M → Lw5 h m →
      ∃ h m, Q = tape h m ∧ Lw5 h m := fun {h m} go c t => by
    rw [c] at e
    have := ifz e
    rw [go.2.1] at this
    exact ⟨h, m, (Option.some.inj this).symm, t⟩
  have kn : ∀ {k' : Kd} (st z : ℕ), ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) →
      ∀ y, g st = K y → ∃ y', k' = K y' := by
    intro k' st z hk y f
    rcases hk with ⟨a, q, _⟩ | ⟨s, a, q, _⟩
    · rw [q] at f; cases f
    · rw [q] at f; cases f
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
    have hJW5 : JW5 g a n := fun r x y => by
      rcases T.jl5 (n + 1) a (by omega) le_rfl (by rw [f]; rfl) r x (by omega) with w | w
      · exact .inl w
      · refine .inr (.inl ⟨w.1, fun hrn => ?_⟩)
        refine isDrop5_congr_upto G (fun _ _ => rfl) w.2 (by omega) le_rfl fun _ _ _ _ hpt2 => ?_
        by_contra hlt
        have hr2 : r + 2 = n + 1 := by omega
        rw [hr2, pt_N f] at hpt2
        omega
    obtain ⟨h, m, e2, T', _, _⟩ := rounds_lw5 _ (T.pre (by omega)) fr.wide hJW5 a3 an e
    exact ⟨h, m, e2, T'⟩
  | F z =>
    obtain ⟨z3, zn, ⟨st, e1, nf⟩, o⟩ := (law_F f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have G' : Good g (n + 1) := G.mono (by omega)
    have pt1 : pt g z = st := pt_K e1
    obtain ⟨s3, sz, sf, os, _⟩ := (law_K e1).mp (G z (by omega) (by omega))
    have key : ∀ k', ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) →
        ∃ h m, Q = tape h m ∧ Lw5 h m := fun k' hk => by
      have go : Goes g n (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (z - st)) := by
        refine step_FS_at n2 G' e1 nf o zn z3 zn z3 ⟨by simp [e1], fun b f x => ?_, by simp [e1],
          fun i a b => .inl (o i a b)⟩ (fun u T => T) (row_F f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_
        · rw [e1] at f; cases f; exact nf x
        all_goals first | rfl | simp [pt1]
      refine fin go cM (T.glue s3 sz (by omega) os go.2.2 (fun a e => ?_) (kn st z hk))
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
        ∃ h m, Q = tape h m ∧ Lw5 h m := fun k' hk => by
      have go : Goes g n (Shape.glue g st (n + 1 - st) (n + 1) k') (n + (t - st)) := by
        refine step_FS_at n2 G' e1 nf o (by omega) t3 zn (by omega) fr (fun u U => Tp.trans U)
          (row_S f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_ <;> first | rfl | simp [pt1]
      refine fin go cM (T.glue s3 sz (by omega) os go.2.2 (fun a e => ?_) (kn st z hk))
      obtain rfl : z = a := by rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact Option.some.inj e
      refine ⟨by omega, by omega, fun r x y => ?_⟩
      rcases T.jl5 (n + 1) z (by omega) le_rfl (by rw [f]; rfl) r x (by omega) with w | w
      · exact .inl w
      · refine .inr ⟨w.1, ?_⟩
        -- Show `isDrop5 (glue ...) (n + (t - st)) r`
        have hOld : ∀ j ≤ n, Shape.glue g st (n + 1 - st) (n + 1) k' j = g j := fun j hj => glue_old (by omega)
        have hPtN1 : pt (Shape.glue g st (n + 1 - st) (n + 1) k') (n + 1) = z := by
          rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · exact pt_N glue_at
          · exact pt_S glue_at
        rcases y.eq_or_lt with hrn | hrn
        · -- `r = n`: `h (n + 1)` has `pt = z`, and `u < z < n`, so Clause 2 holds!
          subst hrn
          obtain ⟨u, y', hNn, hKu, hHh⟩ := w.1
          have hu_lt_z := hHh.lt G (by omega) (by omega)
          refine ⟨by omega, by omega, u, y', (hOld r le_rfl).trans hNn, (hOld u (by omega)).trans hKu, ?_⟩
          right; left; rw [hPtN1]; omega
        · -- `r < n`: `h` agrees with `g` up to `n`, and Clause 3 cannot have `r + 2 = n + 1` with `pt = r + 1` (since `pt g (n+1) = z < r`).
          refine isDrop5_congr_upto G hOld w.2 (by omega) (by omega) fun _ _ _ _ hpt2 => ?_
          by_contra hlt
          have hr2 : r + 2 = n + 1 := by omega
          rw [hr2, pt_S f] at hpt2
          omega
    rcases nfs_cases sf with ⟨a, q⟩ | ⟨a, q⟩ | ⟨s, a, q⟩
    · exact key _ (.inl ⟨a, q, rfl⟩)
    · exact absurd q (nf a)
    · exact key _ (.inr ⟨s, a, q, rfl⟩)
  | K b =>
    obtain ⟨b3, bn, nf, o, ad, _⟩ := (law_K f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have key : ∀ k', (∀ a, g b ≠ F a) → ((∃ a, g b = N a ∧ k' = N b) ∨ ∃ s a, g b = S s a ∧ k' = S s b) →
        ∃ h m, Q = tape h m ∧ Lw5 h m := fun k' nF hk => by
      have go := step_K_at n2 G f nF hk
      refine fin go cM (T.glue b3 bn le_rfl o go.2.2 (fun a e => ?_) (kn b b hk))
      obtain rfl : b = a := by rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact Option.some.inj e
      exact ⟨by omega, by omega, fun r x y => .inl (o r x (by omega))⟩
    rcases nfs_cases nf with ⟨a, q⟩ | ⟨a, q⟩ | ⟨s, a, q⟩
    · exact key _ (by simp [q]) (.inl ⟨a, q, rfl⟩)
    · obtain rfl : b = n := by have := ad a q; omega
      have go := step_KF_at n2 G f q
      refine fin go cM ⟨go.2.2, fun i a' i1 il e r x y => ?_⟩
      rcases Nat.lt_or_ge i (b + 1) with c | c
      · have hi_old : thru (g i) = some a' := by
          have : (if i < b + 1 then g i else if i = b + 1 then S a b else V) = g i := if_pos c
          rwa [this] at e
        rcases T.jl5 i a' i1 (by omega) hi_old r x y with w | w
        · exact .inl (by rwa [pt_congr (if_pos (by omega))])
        · exact .inr (jp5_congr_of_thru G (k := b) (fun j hj => if_pos (by omega))
            i1 (by omega) (by omega) (by omega) hi_old x y w)
      · rcases c.eq_or_lt with rfl | c
        · simp [thru] at e; omega
        · obtain rfl : i = b + 2 := by omega
          simp [thru] at e
    · exact key _ (by simp [q]) (.inr ⟨s, a, q, rfl⟩)
  | V =>
    obtain ⟨n5, t, es, ef⟩ := (law_V f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have ef : g (n - 1) = F t := by rw [← ef]; congr 1
    have go := step_V_at n2 G f ef
    obtain ⟨t3, tn, _, o⟩ := (law_F ef).mp (G (n - 1) (by omega) (by omega))
    exact fin go cM (T.glue t3 tn (by omega) o go.2.2 (fun a e => by cases e) fun _ _ => ⟨_, rfl⟩)

theorem root_lw5 (n : ℕ) : Lw5 rootKd n := by
  refine ⟨fun _ a _ => root_law a, fun i a i1 il e r x y => ?_⟩
  have hh : ∀ k a, a ≤ k → 11 ≤ a → a % 2 = 1 → Hh rootKd 9 a := by
    intro k
    induction k with
    | zero => intro a b c; omega
    | succ k ih =>
      intro a b c d
      by_cases w : a % 6 = 5
      · exact .F (rk_F (by omega) w)
      · exact .S (rk_S (by omega) d w) (ih (a - 2) (by omega) (by omega) (by omega))
  rcases Nat.lt_or_ge i 10 with c | c
  · have : ∀ i < 10, ∀ r < i, ∀ a < r, thru (rootKd i) = some a → a ≤ pt rootKd r := by decide
    exact .inl (this i c r y a x e)
  by_cases w : i % 2 = 0
  · rw [rk_even c w] at e; cases e
    exact .inl (rk_pt (by omega))
  by_cases w' : i % 6 = 5
  · rw [rk_F c w'] at e; cases e
  · rw [rk_S c (by omega) w'] at e; cases e
    obtain rfl : r = i - 1 := by omega
    refine .inr ⟨⟨9, 4, rk_even (by omega) (by omega), rfl, hh _ _ le_rfl (by omega) (by omega)⟩, ?_⟩
    refine ⟨by omega, by omega, 9, 4, rk_even (by omega) (by omega), rfl, ?_⟩
    right; left
    rw [show i - 1 + 1 = i by omega, pt_S (rk_S c (by omega) w')]
    omega

theorem cone_lw5 {i : ℕ} {Q : Pat} (w : Reaches (family epsStep i) Q) :
    ∃ g n, Q = tape g n ∧ Lw5 g n := by
  have r := (rootAt epsilon_jump i).1
  have base : ∃ g n, family epsStep i = tape g n ∧ Lw5 g n := by
    rw [← famF_eq]; exact ⟨_, _, famF_tape i, root_lw5 _⟩
  refine Relation.ReflTransGen.head_induction_on w base fun {a c} e u ih => ?_
  obtain ⟨j, e⟩ := e
  obtain ⟨g, n, rfl, T⟩ := ih
  have := (r.reached u).valid.base_len
  rw [tape_length] at this
  exact T.step this e

/-- `Lw5 g n` implies `Dp5 g n` directly: every kept row between `pt g x` and `x` has `pt ≥ pt g x`. -/
theorem dp5_of_lw5 {g : ℕ → Kd} {n : ℕ} (T : Lw5 g n) : Dp5 g n := by
  have G := T.good
  have hLw := T.lw
  intro a ha3 han
  set x := orig5 g n a
  have hx_spec := orig5_spec (g := g) (n := n) (a := a) (by omega) han
  have hx3 : 3 ≤ x := orig5_ge_three (g := g) (n := n) ha3 han
  have hxn : x ≤ n := hx_spec.1
  have hx_idx : kIdx (kept5 g n) x = a := hx_spec.2.1
  have hx_kept : kept5 g n x := hx_spec.2.2.1
  set z := pt g x
  have hz_lt : z < x := pt_lt (G x (by omega) (by omega)) (by omega)
  have hz_ge2 : 2 ≤ z := by
    have Lx := G x (by omega) (by omega)
    cases hgx : g x with
    | B => have := (law_B hgx).mp Lx; omega
    | R => rw [show z = 2 from pt_R hgx]
    | N a' => have := ((law_N hgx).mp Lx).1; rw [show z = a' from pt_N hgx]; omega
    | K b' => have := ((law_K hgx).mp Lx).1; rw [show z = b' from pt_K hgx]; omega
    | F b' => have := ((law_F hgx).mp Lx).1; rw [show z = b' from pt_F hgx]; omega
    | S t' a' => have := (law_S hgx).mp Lx; rw [show z = a' from pt_S hgx]; omega
    | V => rw [show z = x - 1 from pt_V hgx]; omega
  have hz_kept : kept5 g n z := fun hDz => noDropChild_of_lw hLw hDz x hz_lt hxn rfl
  have hz_idx : pt5 g n a = kIdx (kept5 g n) z := rfl
  have hpt5_ge2 : 2 ≤ pt5 g n a := by
    rw [hz_idx]
    have h2 : kIdx (kept5 g n) 2 = 2 := by
      have h12 := kept5_base g n
      rw [kIdx_succ, kIdx_succ, kIdx_zero, if_pos h12.1, if_pos h12.2.1]
    rw [← h2]; exact kIdx_mono (kept5 g n) hz_ge2
  have hpt5_lt : pt5 g n a < a := by
    rw [hz_idx, ← hx_idx]
    exact kIdx_lt_of_kept (kept5 g n) hz_lt hx_kept
  refine ⟨hpt5_ge2, hpt5_lt, fun r hrl hru => ?_⟩
  have hr_spec := orig5_spec (g := g) (n := n) (a := r) (by omega) (by omega)
  set y := orig5 g n r
  have hz_orig : orig5 g n (pt5 g n a) = z := by
    rw [hz_idx]; exact orig5_kIdx (by omega) hz_kept
  change dep g (orig5 g n (pt5 g n a)) < dep g y
  rw [hz_orig]
  have hy_gt : z < y := by
    rw [← hz_orig]; exact orig5_strictMono (by omega) hrl (by omega)
  have hy_le : y ≤ x := by
    rcases hru.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (orig5_strictMono (by omega) hlt han).le
  -- Strong induction on `y` for `z < y ≤ x` with `kept5 g n y`
  have key : ∀ y, z < y → y ≤ x → kept5 g n y → dep g z < dep g y := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hzy hyx hyk
      have hpt_lt_y : pt g y < y := pt_lt (G y (by omega) (by omega)) (by omega)
      have hge : z ≤ pt g y := by
        rcases hyx.eq_or_lt with rfl | hyx'
        · exact le_rfl
        · cases hgx : g x with
          | B => have := (law_B hgx).mp (G x (by omega) (by omega)); omega
          | R =>
            have hzr : z = 2 := pt_R hgx
            rw [hzr]
            have Ly := G y (by omega) (by omega)
            cases hgy : g y with
            | B => have := (law_B hgy).mp Ly; omega
            | R => rw [pt_R hgy]
            | N a' => have := ((law_N hgy).mp Ly).1; rw [pt_N hgy]; omega
            | K b' => have := ((law_K hgy).mp Ly).1; rw [pt_K hgy]; omega
            | F b' => have := ((law_F hgy).mp Ly).1; rw [pt_F hgy]; omega
            | S t' a' => have := (law_S hgy).mp Ly; rw [pt_S hgy]; omega
            | V => rw [pt_V hgy]; omega
          | V =>
            have hzv : z = x - 1 := pt_V hgx
            rw [hzv] at hzy; omega
          | K b =>
            have hzb : z = b := pt_K hgx
            have hov := ((law_K hgx).mp (G x (by omega) (by omega))).2.2.2.1
            rw [hzb]; exact hov y (by omega) hyx'
          | F b =>
            have hzb : z = b := pt_F hgx
            have hov := ((law_F hgx).mp (G x (by omega) (by omega))).2.2.2
            rw [hzb]; exact hov y (by omega) hyx'
          | N a' =>
            have hza : z = a' := pt_N hgx
            rcases T.jl5 x a' (by omega) hxn (by rw [hgx]; rfl) y (by omega) hyx' with w | w
            · rw [hza]; exact w
            · exact absurd w.2 hyk
          | S t' a' =>
            have hza : z = a' := pt_S hgx
            rcases T.jl5 x a' (by omega) hxn (by rw [hgx]; rfl) y (by omega) hyx' with w | w
            · rw [hza]; exact w
            · exact absurd w.2 hyk
      rw [dep_succ hpt_lt_y]
      rcases hge.eq_or_lt with hEq | hLt
      · rw [← hEq]; omega
      · have hpk : kept5 g n (pt g y) := fun hDp => noDropChild_of_lw hLw hDp y hpt_lt_y (by omega) rfl
        have := ih (pt g y) hpt_lt_y hLt (by omega) hpk
        omega
  exact key y hy_gt hy_le hr_spec.2.2.1

/-- **Unconditional `Dp5` on `InCh`**: every `Good` tape representation in `InCh` satisfies `Dp5`. -/
theorem inCh_dp5_good {g : ℕ → Kd} {n : ℕ} (hIn : InCh (Shape.tape g n)) (G : Good g (n + 1)) :
    Dp5 g n := by
  obtain ⟨i, wi⟩ := hIn
  obtain ⟨g', n', heq, T'⟩ := cone_lw5 wi
  have hlen : n = n' := by
    have := congrArg List.length heq
    rwa [Shape.tape_length, Shape.tape_length] at this
  subst hlen
  have hEqKd : ∀ k, 1 ≤ k → k ≤ n → g k = g' k := fun k hk1 hkn => by
    have h1 := kdAt_tape G hk1 hkn
    have h2 := kdAt_tape T'.good hk1 hkn
    rw [← h1, heq, h2]
  have hD' : Dp5 g' n := dp5_of_lw5 T'
  have hDropEq : ∀ i, isDrop5 g n i ↔ isDrop5 g' n i := by
    intro i
    unfold isDrop5
    constructor <;> rintro ⟨h1, h2, u, y, hNu, hKu, hcl⟩
    · have hu1 : 3 ≤ u := ((law_N hNu).mp (G i (by omega) (by omega))).1
      have hur : u < i := by
        have := pt_lt (G i (by omega) (by omega)) (by omega); rwa [pt_N hNu] at this
      refine ⟨h1, h2, u, y, (hEqKd i (by omega) (by omega)).symm.trans hNu,
        (hEqKd u (by omega) (by omega)).symm.trans hKu, ?_⟩
      rcases hcl with hF | ⟨c1, c2⟩ | ⟨hN1, h3, h4⟩
      · exact .inl ((hEqKd (i + 1) (by omega) (by omega)).symm.trans hF)
      · exact .inr (.inl ⟨by rwa [pt_congr (hEqKd (i + 1) (by omega) (by omega)).symm],
          by rwa [pt_congr (hEqKd (i + 1) (by omega) (by omega)).symm]⟩)
      · exact .inr (.inr ⟨(hEqKd (i + 1) (by omega) (by omega)).symm.trans hN1, h3,
          by rwa [pt_congr (hEqKd (i + 2) (by omega) h3).symm]⟩)
    · have hu1 : 3 ≤ u := ((law_N hNu).mp (T'.good i (by omega) (by omega))).1
      have hur : u < i := by
        have := pt_lt (T'.good i (by omega) (by omega)) (by omega); rwa [pt_N hNu] at this
      refine ⟨h1, h2, u, y, (hEqKd i (by omega) (by omega)).trans hNu,
        (hEqKd u (by omega) (by omega)).trans hKu, ?_⟩
      rcases hcl with hF | ⟨c1, c2⟩ | ⟨hN1, h3, h4⟩
      · exact .inl ((hEqKd (i + 1) (by omega) (by omega)).trans hF)
      · exact .inr (.inl ⟨by rwa [pt_congr (hEqKd (i + 1) (by omega) (by omega))],
          by rwa [pt_congr (hEqKd (i + 1) (by omega) (by omega))]⟩)
      · exact .inr (.inr ⟨(hEqKd (i + 1) (by omega) (by omega)).trans hN1, h3,
          by rwa [pt_congr (hEqKd (i + 2) (by omega) h3)]⟩)
  have hKeptEq : kept5 g n = kept5 g' n := funext fun i => propext (not_congr (hDropEq i))
  have hDepEq : ∀ k ≤ n, dep g k = dep g' k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkn
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · unfold dep; simp
      · have hpt_eq : pt g k = pt g' k := pt_congr (hEqKd k hk1 hkn)
        unfold dep; rw [hpt_eq]
        split
        · rename_i hlt; rw [ih _ hlt (by omega)]
        · rfl
  intro a ha3 han
  have hlenEq : len5 g n = len5 g' n := by unfold len5; rw [hKeptEq]
  have horigEq : ∀ b, orig5 g n b = orig5 g' n b := fun b => by unfold orig5; rw [hKeptEq]
  have hpt5Eq : pt5 g n a = pt5 g' n a := by
    unfold pt5; rw [hKeptEq, horigEq a]
    have h1 := orig5_ge_three (g := g') (n := n) ha3 (by omega)
    have h2 := (orig5_spec (g := g') (n := n) (a := a) (by omega) (by omega)).1
    rw [pt_congr (hEqKd _ (by omega) h2)]
  obtain ⟨h1, h2, h3⟩ := hD' a ha3 (by omega)
  refine ⟨by rwa [hpt5Eq], by rwa [hpt5Eq], fun r hr1 hr2 => ?_⟩
  rw [hpt5Eq] at hr1 ⊢
  have hdep := h3 r hr1 hr2
  have hle1 := (orig5_spec (g := g') (n := n) (a := pt5 g' n a) (by omega) (by omega)).1
  have hle2 := (orig5_spec (g := g') (n := n) (a := r) (by omega) (by omega)).1
  unfold dep5 at hdep ⊢
  rw [horigEq, horigEq, hDepEq _ hle1, hDepEq _ hle2]
  exact hdep

/-! ## 2. Unconditional `Lx` on `red5` under `rawStep` and `Reaches` (`Red5Laws.dl_lx`) -/

/-- The raw (unclamped) number `num W` at `red5`-compressed index `a`. -/
noncomputable def num5 (W : ℕ) (g : ℕ → Kd) (n a : ℕ) : ℕ := num W g (orig5 g n a)

private theorem dep_gt_of_N_K {g : ℕ → Kd} {n u y x : ℕ} (T : Lw g n)
    (hx1 : u < x) (hxn : x < n) (hNn : g n = .N u) (hKu : g u = .K y) :
    dep g u < dep g x := by
  have G := T.good
  have hlt : ∀ r, u < r → r < n → u ≤ pt g r := fun r hur hrn => by
    rcases T.jl n u (by omega) le_rfl (by rw [hNn]; rfl) r hur hrn with w | ⟨u', y', _, _, hHh⟩
    · exact w
    · cases hHh with
      | F hF => rw [hF] at hKu; cases hKu
      | S hS _ => rw [hS] at hKu; cases hKu
  exact dep_ov (g := g) (st := u) (m := x) (fun i hi1 hi2 =>
    ⟨hlt i hi1 (by omega), pt_lt (G i (by omega) (by omega)) (by omega)⟩) x hx1 le_rfl

/-- If `h` agrees with `g` up to `n` and `kept5` agrees up to `c ≤ min n m`,
then `kIdx`, `orig5`, `dep5`, and `num5` agree up to `kIdx (kept5 g n1) c`. -/
private theorem red5_agree_upto {W : ℕ} {g h : ℕ → Kd} {n1 m n c : ℕ}
    (Gg : Good g (n1 + 1)) (hOld : ∀ i ≤ n, h i = g i)
    (hcn1 : c ≤ n1) (hcn : c ≤ n) (_ : c ≤ m)
    (hK : ∀ i ≤ c, kept5 h m i ↔ kept5 g n1 i) :
    kIdx (kept5 h m) c = kIdx (kept5 g n1) c ∧
    (∀ a, 1 ≤ a → a ≤ kIdx (kept5 g n1) c → orig5 h m a = orig5 g n1 a ∧ orig5 g n1 a ≤ c) ∧
    (∀ a, 3 ≤ a → a ≤ kIdx (kept5 g n1) c → dep5 h m a = dep5 g n1 a ∧ num5 W h m a = num5 W g n1 a) := by
  have hkIdx_eq : ∀ k ≤ c, kIdx (kept5 h m) k = kIdx (kept5 g n1) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [kIdx_succ, kIdx_succ, ih (by omega)]
      by_cases hp : kept5 g n1 (k + 1)
      · rw [if_pos ((hK (k + 1) hk).mpr hp), if_pos hp]
      · rw [if_neg (fun h' => hp ((hK (k + 1) hk).mp h')), if_neg hp]
  have hOrig : ∀ a, 1 ≤ a → a ≤ kIdx (kept5 g n1) c →
      orig5 h m a = orig5 g n1 a ∧ orig5 g n1 a ≤ c := by
    intro a ha1 hac
    have hx_spec := orig5_spec (g := g) (n := n1) (a := a) ha1 (hac.trans (kIdx_mono (kept5 g n1) hcn1))
    set x := orig5 g n1 a
    have hxc : x ≤ c := by
      by_contra hgt
      have hcx : c < x := by omega
      have hlt := kIdx_lt_of_kept (kept5 g n1) hcx hx_spec.2.2.1
      rw [hx_spec.2.1] at hlt; omega
    have hxh : kept5 h m x := (hK x hxc).mpr hx_spec.2.2.1
    have hidx_h : kIdx (kept5 h m) x = a := (hkIdx_eq x hxc).trans hx_spec.2.1
    have horig_h : orig5 h m a = x := by
      rw [← hidx_h]; exact orig5_kIdx hx_spec.2.2.2 hxh
    exact ⟨horig_h, hxc⟩
  refine ⟨hkIdx_eq c le_rfl, hOrig, fun a ha3 hac => ?_⟩
  obtain ⟨hEq, hle⟩ := hOrig a (by omega) hac
  have hge3 := orig5_ge_three (g := g) (n := n1) ha3 (hac.trans (kIdx_mono (kept5 g n1) hcn1))
  unfold dep5 num5
  rw [hEq]
  exact ⟨dep_old hOld _ (by omega),
    num_old (W := W) (n := c) (Gg.mono (show c + 1 ≤ n1 + 1 by omega)) (fun i hi => hOld i (by omega)) (by omega) hle⟩

/-- Next kept index immediately after `c`: if `x > c` is kept and nothing in `(c, x)` is kept,
then `kIdx P x = kIdx P c + 1` and `orig5 (kIdx P c + 1) = x`. -/
private theorem kIdx_next_kept {g : ℕ → Kd} {n c x : ℕ}
    (hcx : c < x) (hxn : x ≤ n) (hxk : kept5 g n x)
    (hnone : ∀ r, c < r → r < x → ¬ kept5 g n r) :
    kIdx (kept5 g n) x = kIdx (kept5 g n) c + 1 ∧
    orig5 g n (kIdx (kept5 g n) c + 1) = x ∧
    kIdx (kept5 g n) c + 1 ≤ len5 g n := by
  have hpre : kIdx (kept5 g n) (x - 1) = kIdx (kept5 g n) c :=
    ((kIdx_eq_iff_none (kept5 g n) (show c ≤ x - 1 by omega)).mpr fun r hr1 hr2 => hnone r hr1 (by omega)).symm
  have hkx : kIdx (kept5 g n) x = kIdx (kept5 g n) c + 1 := by
    rw [show x = (x - 1) + 1 by omega, kIdx_succ, if_pos (by rwa [show x - 1 + 1 = x by omega]), hpre]
  have horig : orig5 g n (kIdx (kept5 g n) c + 1) = x := by
    rw [← hkx]; exact orig5_kIdx (by omega) hxk
  have hle : kIdx (kept5 g n) c + 1 ≤ len5 g n := by
    rw [← hkx]; exact kIdx_mono (kept5 g n) hxn
  exact ⟨hkx, horig, hle⟩

/-- `kept5` always agrees up to `n - 2` whenever `h` agrees with `g` up to `n` and `n ≤ m`. -/
private theorem kept5_agree_sub2 {g h : ℕ → Kd} {n m : ℕ}
    (Gg : Good g (n + 2)) (Gh : Good h (m + 1)) (hn2 : 2 ≤ n)
    (hOld : ∀ i ≤ n, h i = g i) (hnm : n ≤ m) :
    ∀ i ≤ n - 2, kept5 h m i ↔ kept5 g (n + 1) i := by
  intro i hi
  apply not_congr
  constructor
  · intro hD
    exact isDrop5_congr_upto (k := n) Gh (fun j hj => (hOld j hj).symm) hD (by omega) (by omega)
      (fun _ _ _ _ _ => by omega)
  · intro hD
    exact isDrop5_congr_upto (k := n) Gg hOld hD (by omega) hnm
      (fun _ _ _ _ _ => by omega)

/-- `Lx` on `red5` (with `num5`) for `dropLast` (`n + 1 → n`). -/
theorem lx5_dropLast {W : ℕ} {g : ℕ → Kd} {n : ℕ}
    (T : Lw5 g (n + 1)) (hn2 : 2 ≤ n) :
    Lx (dep5 g n) (num5 W g n) (len5 g n) (dep5 g (n + 1)) (num5 W g (n + 1)) (len5 g (n + 1)) := by
  have G := T.good
  have h2_kept : kIdx (kept5 g (n + 1)) 2 = 2 := by
    have h12 := kept5_base g (n + 1)
    rw [kIdx_succ, kIdx_succ, kIdx_zero, if_pos h12.1, if_pos h12.2.1]
  have hkn_n : kept5 g n n := (kept5_base g n).2.2
  have hkn1 : kept5 g (n + 1) (n + 1) := (kept5_base g (n + 1)).2.2
  have hAg2 := kept5_agree_sub2 (h := g) (m := n) G (G.mono (by omega)) hn2 (fun _ _ => rfl) le_rfl
  by_cases hDn : isDrop5 g (n + 1) n
  · -- `n` is dropped in `n + 1`, kept in `n`; `n - 1` has identical `kept5` status!
    have hn3 : 3 ≤ n := hDn.1
    have hpt_lt : pt g (n + 1) < n := isDrop5_pt_next_lt G hDn
    have hAg1 : ∀ i ≤ n - 1, kept5 g n i ↔ kept5 g (n + 1) i := by
      intro i hi
      rcases (show i ≤ n - 2 ∨ i = n - 1 by omega) with h2 | rfl
      · exact hAg2 i h2
      · apply not_congr
        constructor
        · intro hD
          exact isDrop5_congr_upto (k := n) (G.mono (by omega)) (fun _ _ => rfl) hD (by omega) (by omega)
            (fun _ _ _ hr2 _ => hr2)
        · intro hD
          refine isDrop5_congr_upto (k := n) G (fun _ _ => rfl) hD (by omega) le_rfl fun _ _ _ _ hpt2 => ?_
          by_contra hgt
          have heq : n - 1 + 2 = n + 1 := by omega
          rw [heq] at hpt2; omega
    have hAg := red5_agree_upto (W := W) (n1 := n + 1) (m := n) (n := n) (c := n - 1) G (fun _ _ => rfl) (by omega) (by omega) (by omega) hAg1
    set k0 := kIdx (kept5 g (n + 1)) (n - 1)
    have hNext_n := kIdx_next_kept (g := g) (n := n) (c := n - 1) (x := n) (by omega) le_rfl hkn_n (fun r hr1 hr2 => by omega)
    have hNext_n1 := kIdx_next_kept (g := g) (n := n + 1) (c := n - 1) (x := n + 1) (by omega) le_rfl hkn1
      (fun r hr1 hr2 => by
        have hrn : r = n := by omega
        rw [hrn]; exact fun h => h hDn)
    have hk0_ge2 : 2 ≤ k0 := by
      rw [← h2_kept]; exact kIdx_mono (kept5 g (n + 1)) (by omega)
    have hOrig_n : orig5 g n (k0 + 1) = n := by rw [← hAg.1]; exact hNext_n.2.1
    have hOrig_n1 : orig5 g (n + 1) (k0 + 1) = n + 1 := hNext_n1.2.1
    refine ⟨k0 + 1, by omega, hNext_n1.2.2, fun i hi3 hik => hAg.2.2 i hi3 (by omega),
      .inr ⟨by omega, by rw [← hAg.1]; exact hNext_n.2.2, ?_⟩⟩
    unfold dep5 num5
    rw [hOrig_n, hOrig_n1]
    obtain ⟨hn3, _, u, y, hNn, hKu, hcl⟩ := hDn
    have hu_lt_n : u < n := by
      have := pt_lt (G n (by omega) (by omega)) (by omega); rwa [pt_N hNn] at this
    rcases hcl with hF | ⟨hC2a, hC2b⟩ | ⟨_, hC3, _⟩
    · right
      refine ⟨?_, ?_⟩
      · have hd1 : dep g n = dep g u + 1 := by
          have := dep_succ (g := g) (n := n) (by rw [pt_N hNn]; omega); rwa [pt_N hNn] at this
        have hd2 : dep g (n + 1) = dep g u + 1 := by
          have := dep_succ (g := g) (n := n + 1) (by rw [pt_F hF]; omega); rwa [pt_F hF] at this
        omega
      · rw [num_N hNn, num_F hF]; omega
    · left
      have hdep_gt := dep_gt_of_N_K (T.pre (by omega)).lw hC2a hC2b hNn hKu
      have hd1 : dep g n = dep g u + 1 := by
        have := dep_succ (g := g) (n := n) (by rw [pt_N hNn]; omega); rwa [pt_N hNn] at this
      have hd2 : dep g (n + 1) = dep g (pt g (n + 1)) + 1 := dep_succ (g := g) (n := n + 1) (by omega)
      omega
    · omega
  · -- `n` is kept in both `n` and `n + 1`
    by_cases hD1 : isDrop5 g (n + 1) (n - 1) ∧ ¬ isDrop5 g n (n - 1)
    · -- Clause 3 at `n - 1` dropped `n - 1` in `n + 1` but not in `n`!
      obtain ⟨hD1_n1, hK1_n⟩ := hD1
      obtain ⟨h3, _, u, y, hN1, hKu, hcl⟩ := hD1_n1
      have hn1 : n - 1 + 1 = n := by omega
      have hn2' : n - 1 + 2 = n + 1 := by omega
      have hC3 : g n = .N u ∧ pt g (n + 1) = n := by
        rcases hcl with hF | ⟨hC2a, hC2b⟩ | ⟨hNn, _, hpt2⟩
        · exfalso; apply hK1_n
          exact ⟨h3, by omega, u, y, hN1, hKu, .inl hF⟩
        · exfalso; apply hK1_n
          exact ⟨h3, by omega, u, y, hN1, hKu, .inr (.inl ⟨hC2a, hC2b⟩)⟩
        · exact ⟨by rwa [hn1] at hNn, by rwa [hn1, hn2'] at hpt2⟩
      have hAg := red5_agree_upto (W := W) (n1 := n + 1) (m := n) (n := n) (c := n - 2) G (fun _ _ => rfl) (by omega) (by omega) (by omega) hAg2
      set k0 := kIdx (kept5 g (n + 1)) (n - 2)
      have hk0_ge2 : 2 ≤ k0 := by
        rw [← h2_kept]; exact kIdx_mono (kept5 g (n + 1)) (by omega)
      have hNext_n_1 := kIdx_next_kept (g := g) (n := n) (c := n - 2) (x := n - 1) (by omega) (by omega) hK1_n (fun r hr1 hr2 => by omega)
      have hNext_n_2 := kIdx_next_kept (g := g) (n := n) (c := n - 1) (x := n) (by omega) le_rfl hkn_n (fun r hr1 hr2 => by omega)
      have hNext_n1_1 := kIdx_next_kept (g := g) (n := n + 1) (c := n - 2) (x := n) (by omega) (by omega) hDn
        (fun r hr1 hr2 => by
          have hrn : r = n - 1 := by omega
          rw [hrn]; exact fun h => h ⟨h3, by omega, u, y, hN1, hKu, hcl⟩)
      have hNext_n1_2 := kIdx_next_kept (g := g) (n := n + 1) (c := n) (x := n + 1) (by omega) le_rfl hkn1 (fun r hr1 hr2 => by omega)
      have hOrig_n_1 : orig5 g n (k0 + 1) = n - 1 := by rw [← hAg.1]; exact hNext_n_1.2.1
      have hOrig_n_2 : orig5 g n (k0 + 2) = n := by
        rw [show k0 + 2 = kIdx (kept5 g n) (n - 1) + 1 by rw [hNext_n_1.1, hAg.1]]
        exact hNext_n_2.2.1
      have hOrig_n1_1 : orig5 g (n + 1) (k0 + 1) = n := hNext_n1_1.2.1
      have hOrig_n1_2 : orig5 g (n + 1) (k0 + 2) = n + 1 := by
        rw [show k0 + 2 = kIdx (kept5 g (n + 1)) n + 1 by rw [hNext_n1_1.1]]
        exact hNext_n1_2.2.1
      have hu_lt1 : u < n - 1 := by
        have := pt_lt (G (n - 1) (by omega) (by omega)) (by omega); rwa [pt_N hN1] at this
      refine ⟨k0 + 2, by omega, by rw [show k0 + 2 = kIdx (kept5 g (n + 1)) n + 1 by rw [hNext_n1_1.1]]; exact hNext_n1_2.2.2,
        fun i hi3 hik => ?_,
        .inr ⟨by omega, by rw [show k0 + 2 = kIdx (kept5 g n) (n - 1) + 1 by rw [hNext_n_1.1, hAg.1]]; exact hNext_n_2.2.2, .inl ?_⟩⟩
      · rcases (show i ≤ k0 ∨ i = k0 + 1 by omega) with hle | rfl
        · exact hAg.2.2 i hi3 hle
        · unfold dep5 num5
          rw [hOrig_n_1, hOrig_n1_1]
          refine ⟨?_, ?_⟩
          · have hd1 : dep g (n - 1) = dep g u + 1 := by
              have := dep_succ (g := g) (n := n - 1) (by rw [pt_N hN1]; omega); rwa [pt_N hN1] at this
            have hd2 : dep g n = dep g u + 1 := by
              have := dep_succ (g := g) (n := n) (by rw [pt_N hC3.1]; omega); rwa [pt_N hC3.1] at this
            omega
          · rw [num_N hN1, num_N hC3.1]
      · unfold dep5
        rw [hOrig_n_2, hOrig_n1_2]
        have hd2 : dep g (n + 1) = dep g n + 1 := by
          have := dep_succ (g := g) (n := n + 1) (by rw [hC3.2]; omega); rwa [hC3.2] at this
        omega
    · -- `kept5` agrees up to `n`, so `len5 g n < len5 g (n + 1)`
      have hAgN : ∀ i ≤ n, kept5 g n i ↔ kept5 g (n + 1) i := by
        intro i hi
        rcases (show i ≤ n - 2 ∨ i = n - 1 ∨ i = n by omega) with h2 | rfl | rfl
        · exact hAg2 i h2
        · constructor
          · intro hKn hDn1; exact hD1 ⟨hDn1, hKn⟩
          · intro hKn1 hDn0
            exact hKn1 (isDrop5_congr_upto (k := n) (G.mono (by omega)) (fun _ _ => rfl) hDn0 (by omega) (by omega)
              (fun _ _ _ hr2 _ => hr2))
        · exact ⟨fun _ => hDn, fun _ => hkn_n⟩
      have hAg := red5_agree_upto (W := W) (n1 := n + 1) (c := n) G (fun _ _ => rfl) (by omega) le_rfl le_rfl hAgN
      have hNext := kIdx_next_kept (g := g) (n := n + 1) (c := n) (x := n + 1) (by omega) le_rfl hkn1 (fun r hr1 hr2 => by omega)
      refine ⟨len5 g n + 1, by omega, by unfold len5; rw [hAg.1]; exact hNext.2.2,
        fun i hi3 hik => hAg.2.2 i hi3 (by unfold len5 at hik; omega), .inl (by omega)⟩

/-- `Lx` on `red5` (with `num5`) when `h` agrees with `g` up to `n`, `m ≥ n + 1`,
`pt h (n + 1) = pt g (n + 1)`, `num W h (n + 1) < num W g (n + 1)`, and `kept5 h m (n + 1)`. -/
theorem lx5_samePt_lower {W : ℕ} {g h : ℕ → Kd} {n m : ℕ}
    (T : Lw5 g (n + 1)) (Gh : Good h (m + 1)) (hn2 : 2 ≤ n) (hm : n + 1 ≤ m)
    (hOld : ∀ i ≤ n, h i = g i)
    (hPt : pt h (n + 1) = pt g (n + 1))
    (hNum : num W h (n + 1) < num W g (n + 1))
    (hK1 : kept5 h m (n + 1))
    (hNoDropN : kept5 g (n + 1) n → kept5 h m n) :
    Lx (dep5 h m) (num5 W h m) (len5 h m) (dep5 g (n + 1)) (num5 W g (n + 1)) (len5 g (n + 1)) := by
  have G := T.good
  have h2_kept : kIdx (kept5 g (n + 1)) 2 = 2 := by
    have h12 := kept5_base g (n + 1)
    rw [kIdx_succ, kIdx_succ, kIdx_zero, if_pos h12.1, if_pos h12.2.1]
  have hkn1 : kept5 g (n + 1) (n + 1) := (kept5_base g (n + 1)).2.2
  have hAg2 := kept5_agree_sub2 G Gh hn2 hOld (by omega)
  have hn1 : n - 1 + 1 = n := by omega
  have hn2' : n - 1 + 2 = n + 1 := by omega
  have hAg1 : ∀ i ≤ n - 1, kept5 h m i ↔ kept5 g (n + 1) i := by
    intro i hi
    rcases (show i ≤ n - 2 ∨ i = n - 1 by omega) with h2 | rfl
    · exact hAg2 i h2
    · apply not_congr
      constructor
      · intro ⟨h3, _, u, y, hN, hKu, hcl⟩
        have hu_lt : u < n - 1 := by
          have := pt_lt (Gh (n - 1) (by omega) (by omega)) (by omega); rwa [pt_N hN] at this
        refine ⟨h3, by omega, u, y, (hOld (n - 1) (by omega)).symm.trans hN,
          (hOld u (by omega)).symm.trans hKu, ?_⟩
        rcases hcl with hF | ⟨c1, c2⟩ | ⟨hNn, _, hpt2⟩
        · rw [hn1] at hF ⊢; exact .inl ((hOld n le_rfl).symm.trans hF)
        · rw [hn1] at c1 c2 ⊢
          exact .inr (.inl ⟨by rwa [pt_congr (hOld n le_rfl)] at c1, by rwa [pt_congr (hOld n le_rfl)] at c2⟩)
        · rw [hn1] at hNn ⊢; rw [hn2', hn1, hPt] at hpt2
          exact .inr (.inr ⟨(hOld n le_rfl).symm.trans hNn, by omega, by rw [hn2']; exact hpt2⟩)
      · intro ⟨h3, _, u, y, hN, hKu, hcl⟩
        have hu_lt : u < n - 1 := by
          have := pt_lt (G (n - 1) (by omega) (by omega)) (by omega); rwa [pt_N hN] at this
        refine ⟨h3, by omega, u, y, (hOld (n - 1) (by omega)).trans hN,
          (hOld u (by omega)).trans hKu, ?_⟩
        rcases hcl with hF | ⟨c1, c2⟩ | ⟨hNn, _, hpt2⟩
        · rw [hn1] at hF ⊢; exact .inl ((hOld n le_rfl).trans hF)
        · rw [hn1] at c1 c2 ⊢
          exact .inr (.inl ⟨by rwa [pt_congr (hOld n le_rfl)], by rwa [pt_congr (hOld n le_rfl)]⟩)
        · rw [hn1] at hNn ⊢; rw [hn2', hn1, ← hPt] at hpt2
          exact .inr (.inr ⟨(hOld n le_rfl).trans hNn, by omega, by rw [hn2']; exact hpt2⟩)
  by_cases hDgn : isDrop5 g (n + 1) n
  · by_cases hDhn : isDrop5 h m n
    · -- Both drop `n`: `kept5` agrees up to `n`, compare at `n + 1`!
      have hAgN : ∀ i ≤ n, kept5 h m i ↔ kept5 g (n + 1) i := fun i hi => by
        rcases hi.eq_or_lt with rfl | hilt
        · exact ⟨fun h => absurd hDhn h, fun h => absurd hDgn h⟩
        · exact hAg1 i (by omega)
      have hAg := red5_agree_upto (W := W) (n1 := n + 1) (c := n) G hOld (by omega) le_rfl (by omega) hAgN
      set k0 := kIdx (kept5 g (n + 1)) n
      have hk0_ge2 : 2 ≤ k0 := by rw [← h2_kept]; exact kIdx_mono (kept5 g (n + 1)) (by omega)
      have hNext_h := kIdx_next_kept (g := h) (n := m) (c := n) (x := n + 1) (by omega) hm hK1 (fun r hr1 hr2 => by omega)
      have hNext_g := kIdx_next_kept (g := g) (n := n + 1) (c := n) (x := n + 1) (by omega) le_rfl hkn1 (fun r hr1 hr2 => by omega)
      refine ⟨k0 + 1, by omega, hNext_g.2.2, fun i hi3 hik => hAg.2.2 i hi3 (by omega),
        .inr ⟨by omega, by rw [← hAg.1]; exact hNext_h.2.2, .inr ⟨?_, ?_⟩⟩⟩
      · unfold dep5; rw [show orig5 h m (k0 + 1) = n + 1 by rw [← hAg.1]; exact hNext_h.2.1, hNext_g.2.1]
        have hlt := pt_lt (G (n + 1) (by omega) (by omega)) (by omega)
        have hd1 : dep h (n + 1) = dep h (pt h (n + 1)) + 1 := dep_succ (g := h) (n := n + 1) (by omega)
        have hd2 : dep g (n + 1) = dep g (pt g (n + 1)) + 1 := dep_succ (g := g) (n := n + 1) hlt
        rw [hd1, hd2, hPt, dep_old hOld _ (by omega)]
      · unfold num5; rw [show orig5 h m (k0 + 1) = n + 1 by rw [← hAg.1]; exact hNext_h.2.1, hNext_g.2.1]
        exact hNum
    · -- `n` is dropped in `g`, kept in `h`: `g (n + 1)` must be `F u` (Clause 1)!
      obtain ⟨hn3, _, u, y, hNn, hKu, hcl⟩ := hDgn
      have hu_lt : u < n := by
        have := pt_lt (G n (by omega) (by omega)) (by omega); rwa [pt_N hNn] at this
      have hFu : g (n + 1) = .F u := by
        rcases hcl with hF | ⟨c1, c2⟩ | ⟨_, hC3, _⟩
        · exact hF
        · exfalso; apply hDhn
          exact ⟨hn3, by omega, u, y, (hOld n le_rfl).trans hNn, (hOld u (by omega)).trans hKu,
            .inr (.inl ⟨by rwa [hPt], by rwa [hPt]⟩)⟩
        · omega
      have hAg := red5_agree_upto (W := W) (n1 := n + 1) (c := n - 1) G hOld (by omega) (by omega) (by omega) hAg1
      set k0 := kIdx (kept5 g (n + 1)) (n - 1)
      have hk0_ge2 : 2 ≤ k0 := by rw [← h2_kept]; exact kIdx_mono (kept5 g (n + 1)) (by omega)
      have hNext_h := kIdx_next_kept (g := h) (n := m) (c := n - 1) (x := n) (by omega) (by omega) hDhn (fun r hr1 hr2 => by omega)
      have hNext_g := kIdx_next_kept (g := g) (n := n + 1) (c := n - 1) (x := n + 1) (by omega) le_rfl hkn1
        (fun r hr1 hr2 => by
          have hrn : r = n := by omega
          rw [hrn]; exact fun h => h ⟨hn3, by omega, u, y, hNn, hKu, .inl hFu⟩)
      refine ⟨k0 + 1, by omega, hNext_g.2.2, fun i hi3 hik => hAg.2.2 i hi3 (by omega),
        .inr ⟨by omega, by rw [← hAg.1]; exact hNext_h.2.2, .inr ⟨?_, ?_⟩⟩⟩
      · unfold dep5; rw [show orig5 h m (k0 + 1) = n by rw [← hAg.1]; exact hNext_h.2.1, hNext_g.2.1]
        rw [dep_old hOld n le_rfl]
        have hd1 : dep g n = dep g u + 1 := by
          have := dep_succ (g := g) (n := n) (by rw [pt_N hNn]; omega); rwa [pt_N hNn] at this
        have hd2 : dep g (n + 1) = dep g u + 1 := by
          have := dep_succ (g := g) (n := n + 1) (by rw [pt_F hFu]; omega); rwa [pt_F hFu] at this
        omega
      · unfold num5; rw [show orig5 h m (k0 + 1) = n by rw [← hAg.1]; exact hNext_h.2.1, hNext_g.2.1]
        rw [num_old (W := W) (G.mono (by omega)) hOld (by omega) le_rfl, num_N hNn, num_F hFu]; omega
  · -- `n` is kept in `g`, hence kept in `h` by `hNoDropN`!
    have hKhn : kept5 h m n := hNoDropN hDgn
    have hAgN : ∀ i ≤ n, kept5 h m i ↔ kept5 g (n + 1) i := fun i hi => by
      rcases hi.eq_or_lt with rfl | hilt
      · exact ⟨fun _ => hDgn, fun _ => hKhn⟩
      · exact hAg1 i (by omega)
    have hAg := red5_agree_upto (W := W) (n1 := n + 1) (c := n) G hOld (by omega) le_rfl (by omega) hAgN
    set k0 := kIdx (kept5 g (n + 1)) n
    have hk0_ge2 : 2 ≤ k0 := by rw [← h2_kept]; exact kIdx_mono (kept5 g (n + 1)) (by omega)
    have hNext_h := kIdx_next_kept (g := h) (n := m) (c := n) (x := n + 1) (by omega) hm hK1 (fun r hr1 hr2 => by omega)
    have hNext_g := kIdx_next_kept (g := g) (n := n + 1) (c := n) (x := n + 1) (by omega) le_rfl hkn1 (fun r hr1 hr2 => by omega)
    refine ⟨k0 + 1, by omega, hNext_g.2.2, fun i hi3 hik => hAg.2.2 i hi3 (by omega),
      .inr ⟨by omega, by rw [← hAg.1]; exact hNext_h.2.2, .inr ⟨?_, ?_⟩⟩⟩
    · unfold dep5; rw [show orig5 h m (k0 + 1) = n + 1 by rw [← hAg.1]; exact hNext_h.2.1, hNext_g.2.1]
      have hlt := pt_lt (G (n + 1) (by omega) (by omega)) (by omega)
      have hd1 : dep h (n + 1) = dep h (pt h (n + 1)) + 1 := dep_succ (g := h) (n := n + 1) (by omega)
      have hd2 : dep g (n + 1) = dep g (pt g (n + 1)) + 1 := dep_succ (g := g) (n := n + 1) hlt
      rw [hd1, hd2, hPt, dep_old hOld _ (by omega)]
    · unfold num5; rw [show orig5 h m (k0 + 1) = n + 1 by rw [← hAg.1]; exact hNext_h.2.1, hNext_g.2.1]
      exact hNum

/-- `Lx` on `red5` (with `num5`) for rule-4 rounds (`g (n + 1) = N a`, `m > n`, `h (n + 1) = g a`). -/
theorem lx5_N_rounds {W : ℕ} {g h : ℕ → Kd} {n m a : ℕ}
    (T : Lw5 g (n + 1)) (Th : Lw5 h m) (hn2 : 2 ≤ n) (hm : n < m)
    (hOld : ∀ i ≤ n, h i = g i) (hNa : g (n + 1) = .N a) (hga : h (n + 1) = g a)
    (hK1 : kept5 h m (n + 1))
    (hNoDropN : kept5 g (n + 1) n → kept5 h m n) :
    Lx (dep5 h m) (num5 W h m) (len5 h m) (dep5 g (n + 1)) (num5 W g (n + 1)) (len5 g (n + 1)) := by
  have G := T.good
  have Gh := Th.good
  have ha := (law_N hNa).mp (G (n + 1) (by omega) (by omega))
  have ha3 : 3 ≤ a := ha.1
  have han : a ≤ n := by omega
  have hpt_a : pt g a < a := pt_lt (G a (by omega) (by omega)) (by omega)
  have hpt_h1 : pt h (n + 1) = pt g a := by
    cases hga' : g a with
    | B => have := (law_B hga').mp (G a (by omega) (by omega)); omega
    | V => exact absurd hga' ha.2.2.notV
    | R => rw [pt_R hga', pt_R (hga.trans hga')]
    | N _ => rw [pt_N hga', pt_N (hga.trans hga')]
    | K _ => rw [pt_K hga', pt_K (hga.trans hga')]
    | F _ => rw [pt_F hga', pt_F (hga.trans hga')]
    | S _ _ => rw [pt_S hga', pt_S (hga.trans hga')]
  have hdep_lt : dep h (n + 1) < dep g (n + 1) := by
    have hd1 : dep g (n + 1) = dep g a + 1 := by
      have := dep_succ (g := g) (n := n + 1) (by rw [pt_N hNa]; omega); rwa [pt_N hNa] at this
    have hd2 : dep g a = dep g (pt g a) + 1 := dep_succ (g := g) (n := a) hpt_a
    have hd3 : dep h (n + 1) = dep h (pt g a) + 1 := by
      have := dep_succ (g := h) (n := n + 1) (by rw [hpt_h1]; omega); rwa [hpt_h1] at this
    rw [dep_old hOld (pt g a) (by omega)] at hd3
    omega
  have h2_kept : kIdx (kept5 g (n + 1)) 2 = 2 := by
    have h12 := kept5_base g (n + 1)
    rw [kIdx_succ, kIdx_succ, kIdx_zero, if_pos h12.1, if_pos h12.2.1]
  have hkn1 : kept5 g (n + 1) (n + 1) := (kept5_base g (n + 1)).2.2
  have hAg2 := kept5_agree_sub2 G Gh hn2 hOld (by omega)
  by_cases hDgn : isDrop5 g (n + 1) n
  · -- `n` is dropped in `g` (must be Clause 2: `u < a < n`); `n - 1` has identical `kept5` status!
    obtain ⟨hn3, _, u, y, hNn, hKu, hcl⟩ := hDgn
    have hu_lt_a : u < a := by
      rcases hcl with hF | ⟨c1, _⟩ | ⟨_, hC3, _⟩
      · rw [hF] at hNa; cases hNa
      · rwa [pt_N hNa] at c1
      · omega
    have ha_lt_n : a < n := by
      rcases hcl with hF | ⟨_, c2⟩ | ⟨_, hC3, _⟩
      · rw [hF] at hNa; cases hNa
      · rwa [pt_N hNa] at c2
      · omega
    have hAg1 : ∀ i ≤ n - 1, kept5 h m i ↔ kept5 g (n + 1) i := by
      intro i hi
      rcases (show i ≤ n - 2 ∨ i = n - 1 by omega) with h2 | rfl
      · exact hAg2 i h2
      · apply not_congr
        constructor
        · intro hD
          refine isDrop5_congr_upto (k := n) Gh (fun j hj => (hOld j hj).symm) hD (by omega) (by omega) fun _ _ _ _ hpt2 => ?_
          by_contra hgt
          have heq : n - 1 + 2 = n + 1 := by omega
          rw [heq, hpt_h1] at hpt2; omega
        · intro hD
          refine isDrop5_congr_upto (k := n) G hOld hD (by omega) (by omega) fun _ _ _ _ hpt2 => ?_
          by_contra hgt
          have heq : n - 1 + 2 = n + 1 := by omega
          rw [heq, pt_N hNa] at hpt2; omega
    have hAg := red5_agree_upto (W := W) (n1 := n + 1) (c := n - 1) G hOld (by omega) (by omega) (by omega) hAg1
    set k0 := kIdx (kept5 g (n + 1)) (n - 1)
    have hk0_ge2 : 2 ≤ k0 := by rw [← h2_kept]; exact kIdx_mono (kept5 g (n + 1)) (by omega)
    have hNext_g := kIdx_next_kept (g := g) (n := n + 1) (c := n - 1) (x := n + 1) (by omega) le_rfl hkn1
      (fun r hr1 hr2 => by
        have hrn : r = n := by omega
        rw [hrn]; exact fun h => h ⟨hn3, by omega, u, y, hNn, hKu, hcl⟩)
    by_cases hDhn : isDrop5 h m n
    · -- Both drop `n`: compare at `n + 1`!
      have hNext_h := kIdx_next_kept (g := h) (n := m) (c := n - 1) (x := n + 1) (by omega) hm hK1
        (fun r hr1 hr2 => by
          have hrn : r = n := by omega
          rw [hrn]; exact fun h => h hDhn)
      refine ⟨k0 + 1, by omega, hNext_g.2.2, fun i hi3 hik => hAg.2.2 i hi3 (by omega),
        .inr ⟨by omega, by rw [← hAg.1]; exact hNext_h.2.2, .inl ?_⟩⟩
      unfold dep5; rw [show orig5 h m (k0 + 1) = n + 1 by rw [← hAg.1]; exact hNext_h.2.1, hNext_g.2.1]
      exact hdep_lt
    · -- `n` is kept in `h`, dropped in `g`: `dep h n = dep u + 1 < dep g a + 1 = dep g (n + 1)`!
      have hNext_h := kIdx_next_kept (g := h) (n := m) (c := n - 1) (x := n) (by omega) (by omega) hDhn (fun r hr1 hr2 => by omega)
      refine ⟨k0 + 1, by omega, hNext_g.2.2, fun i hi3 hik => hAg.2.2 i hi3 (by omega),
        .inr ⟨by omega, by rw [← hAg.1]; exact hNext_h.2.2, .inl ?_⟩⟩
      unfold dep5; rw [show orig5 h m (k0 + 1) = n by rw [← hAg.1]; exact hNext_h.2.1, hNext_g.2.1]
      have hdep_gt := dep_gt_of_N_K (T.pre (by omega)).lw hu_lt_a ha_lt_n hNn hKu
      rw [dep_old hOld n le_rfl]
      have hd1 : dep g n = dep g u + 1 := by
        have := dep_succ (g := g) (n := n) (by rw [pt_N hNn]; omega); rwa [pt_N hNn] at this
      have hd2 : dep g (n + 1) = dep g a + 1 := by
        have := dep_succ (g := g) (n := n + 1) (by rw [pt_N hNa]; omega); rwa [pt_N hNa] at this
      omega
  · -- `n` is kept in `g`, hence kept in `h` by `hNoDropN`!
    have hKhn : kept5 h m n := hNoDropN hDgn
    by_cases hD1 : isDrop5 g (n + 1) (n - 1) ∧ ¬ isDrop5 h m (n - 1)
    · -- Clause 3 at `n - 1` dropped `n - 1` in `g` (`a = n`), not in `h`
      obtain ⟨⟨h3, _, u, y, hN1, hKu, hcl⟩, hK1_h⟩ := hD1
      have hn1 : n - 1 + 1 = n := by omega
      have hn2' : n - 1 + 2 = n + 1 := by omega
      have hC3 : g n = .N u ∧ pt g (n + 1) = n := by
        rcases hcl with hF | ⟨c1, c2⟩ | ⟨hNn, _, hpt2⟩
        · exfalso; apply hK1_h
          have hu_lt : u < n - 1 := by
            have := pt_lt (G (n - 1) (by omega) (by omega)) (by omega); rwa [pt_N hN1] at this
          rw [hn1] at hF
          exact ⟨h3, by omega, u, y, (hOld (n - 1) (by omega)).trans hN1,
            (hOld u (by omega)).trans hKu, .inl (by rw [hn1]; exact (hOld n le_rfl).trans hF)⟩
        · exfalso; apply hK1_h
          have hu_lt : u < n - 1 := by
            have := pt_lt (G (n - 1) (by omega) (by omega)) (by omega); rwa [pt_N hN1] at this
          rw [hn1] at c1 c2
          refine ⟨h3, by omega, u, y, (hOld (n - 1) (by omega)).trans hN1,
            (hOld u (by omega)).trans hKu, .inr (.inl ⟨?_, ?_⟩)⟩
          · rw [hn1, pt_congr (hOld n le_rfl)]; exact c1
          · rw [hn1, pt_congr (hOld n le_rfl)]; exact c2
        · exact ⟨by rwa [hn1] at hNn, by rwa [hn1, hn2'] at hpt2⟩
      have hAg := red5_agree_upto (W := W) (n1 := n + 1) (c := n - 2) G hOld (by omega) (by omega) (by omega) hAg2
      set k0 := kIdx (kept5 g (n + 1)) (n - 2)
      have hk0_ge2 : 2 ≤ k0 := by rw [← h2_kept]; exact kIdx_mono (kept5 g (n + 1)) (by omega)
      have hNext_h1 := kIdx_next_kept (g := h) (n := m) (c := n - 2) (x := n - 1) (by omega) (by omega) hK1_h (fun r hr1 hr2 => by omega)
      have hNext_h2 := kIdx_next_kept (g := h) (n := m) (c := n - 1) (x := n) (by omega) (by omega) hKhn (fun r hr1 hr2 => by omega)
      have hNext_g1 := kIdx_next_kept (g := g) (n := n + 1) (c := n - 2) (x := n) (by omega) (by omega) hDgn
        (fun r hr1 hr2 => by
          have hrn : r = n - 1 := by omega
          rw [hrn]; exact fun h => h ⟨h3, by omega, u, y, hN1, hKu, hcl⟩)
      have hNext_g2 := kIdx_next_kept (g := g) (n := n + 1) (c := n) (x := n + 1) (by omega) le_rfl hkn1 (fun r hr1 hr2 => by omega)
      have hOrig_h1 : orig5 h m (k0 + 1) = n - 1 := by rw [← hAg.1]; exact hNext_h1.2.1
      have hOrig_h2 : orig5 h m (k0 + 2) = n := by
        rw [show k0 + 2 = kIdx (kept5 h m) (n - 1) + 1 by rw [hNext_h1.1, hAg.1]]; exact hNext_h2.2.1
      have hOrig_g1 : orig5 g (n + 1) (k0 + 1) = n := hNext_g1.2.1
      have hOrig_g2 : orig5 g (n + 1) (k0 + 2) = n + 1 := by
        rw [show k0 + 2 = kIdx (kept5 g (n + 1)) n + 1 by rw [hNext_g1.1]]; exact hNext_g2.2.1
      have hu_lt1 : u < n - 1 := by
        have := pt_lt (G (n - 1) (by omega) (by omega)) (by omega); rwa [pt_N hN1] at this
      refine ⟨k0 + 2, by omega, by rw [show k0 + 2 = kIdx (kept5 g (n + 1)) n + 1 by rw [hNext_g1.1]]; exact hNext_g2.2.2,
        fun i hi3 hik => ?_,
        .inr ⟨by omega, by rw [show k0 + 2 = kIdx (kept5 h m) (n - 1) + 1 by rw [hNext_h1.1, hAg.1]]; exact hNext_h2.2.2, .inl ?_⟩⟩
      · rcases (show i ≤ k0 ∨ i = k0 + 1 by omega) with hle | rfl
        · exact hAg.2.2 i hi3 hle
        · unfold dep5 num5; rw [hOrig_h1, hOrig_g1, dep_old hOld (n - 1) (by omega),
            num_old (W := W) (G.mono (by omega)) hOld (by omega) (by omega)]
          refine ⟨?_, ?_⟩
          · have hd1 : dep g (n - 1) = dep g u + 1 := by
              have := dep_succ (g := g) (n := n - 1) (by rw [pt_N hN1]; omega); rwa [pt_N hN1] at this
            have hd2 : dep g n = dep g u + 1 := by
              have := dep_succ (g := g) (n := n) (by rw [pt_N hC3.1]; omega); rwa [pt_N hC3.1] at this
            omega
          · rw [num_N hN1, num_N hC3.1]
      · unfold dep5; rw [hOrig_h2, hOrig_g2, dep_old hOld n le_rfl]
        have hd2 : dep g (n + 1) = dep g n + 1 := by
          have := dep_succ (g := g) (n := n + 1) (by rw [hC3.2]; omega); rwa [hC3.2] at this
        omega
    · -- `kept5` agrees up to `n`, compare at `n + 1`!
      have hAgN : ∀ i ≤ n, kept5 h m i ↔ kept5 g (n + 1) i := by
        intro i hi
        rcases (show i ≤ n - 2 ∨ i = n - 1 ∨ i = n by omega) with h2 | rfl | rfl
        · exact hAg2 i h2
        · constructor
          · intro hKh hDg; exact hD1 ⟨hDg, hKh⟩
          · intro hKg hDh
            exact hKg (isDrop5_congr_upto (k := n) Gh (fun j hj => (hOld j hj).symm) hDh (by omega) (by omega)
              fun _ _ _ _ hpt2 => by
                by_contra hgt
                have heq : n - 1 + 2 = n + 1 := by omega
                rw [heq, hpt_h1] at hpt2; omega)
        · exact ⟨fun _ => hDgn, fun _ => hKhn⟩
      have hAg := red5_agree_upto (W := W) (n1 := n + 1) (c := n) G hOld (by omega) le_rfl (by omega) hAgN
      set k0 := kIdx (kept5 g (n + 1)) n
      have hk0_ge2 : 2 ≤ k0 := by rw [← h2_kept]; exact kIdx_mono (kept5 g (n + 1)) (by omega)
      have hNext_h := kIdx_next_kept (g := h) (n := m) (c := n) (x := n + 1) (by omega) hm hK1 (fun r hr1 hr2 => by omega)
      have hNext_g := kIdx_next_kept (g := g) (n := n + 1) (c := n) (x := n + 1) (by omega) le_rfl hkn1 (fun r hr1 hr2 => by omega)
      refine ⟨k0 + 1, by omega, hNext_g.2.2, fun i hi3 hik => hAg.2.2 i hi3 (by omega),
        .inr ⟨by omega, by rw [← hAg.1]; exact hNext_h.2.2, .inl ?_⟩⟩
      unfold dep5; rw [show orig5 h m (k0 + 1) = n + 1 by rw [← hAg.1]; exact hNext_h.2.1, hNext_g.2.1]
      exact hdep_lt

/-! ### 2b. `Ex5`: `Lw5` plus `jpOne`, `nfOne`, `noNSK` on `InCh` -/

/-- Strengthened `Lw5` carrying the three local invariants needed for `Lx` under `step_S` / `step_F` / `Round`:
- `jpOne`: every `JL` jump `r` (where `¬ a ≤ pt g r`) has its `K`-parent `u` at level 1 (`g y = N c`).
- `nfOne`: every adjacent `N u, F u` over `g u = K y` has `g y = N c`.
- `noNSK`: `N u` over `g u = K y` is never immediately followed by `S t u`. -/
structure Ex5 (g : ℕ → Kd) (n : ℕ) : Prop where
  lw5 : Lw5 g n
  noVInit : ∀ i, 1 ≤ i → i < n → g i ≠ .V
  keyK : ∀ m b, 1 ≤ m → m ≤ n → g m = .K b → ∀ i, b < i → i < m → pt g i = b → g i = .K b
  jpOne : ∀ i a, 1 ≤ i → i ≤ n → thru (g i) = some a →
    ∀ r, a < r → r < i → ¬ a ≤ pt g r → ∀ u y, g r = .N u → g u = .K y → ∃ c, g y = .N c
  nfOne : ∀ i u y, 1 ≤ i → i < n → g i = .N u → g u = .K y → g (i + 1) = .F u → ∃ c, g y = .N c
  noNSK : ∀ i u y t, 1 ≤ i → i < n → g i = .N u → g u = .K y → g (i + 1) ≠ .S t u
  kfRun : ∀ b st, 1 ≤ b → b < n → g b = .F st →
    (g (b + 1) = .K b ∨ (b + 2 ≤ n ∧ g (b + 2) = .V)) →
    ∃ p, b = st + 1 + 2 * p ∧ RunL g st p
  kfNoS : ∀ b st i t, 1 ≤ b → b + 1 < i → i ≤ n → g b = .F st → g (b + 1) = .K b → g i ≠ .S t b
  kfNoFarN : ∀ b st i, 1 ≤ b → b + 2 < i → i ≤ n → g b = .F st → g (b + 1) = .K b → g i ≠ .N b
  noNN : ∀ i a b, 1 ≤ i → i ≤ n → g i = .N a → g a ≠ .N b

private theorem Ex5.kfNoN {g : ℕ → Kd} {n b st j : ℕ} (T : Ex5 g n)
    (b1 : 1 ≤ b) (bn : b < n) (hF : g b = .F st)
    (hKV : g (b + 1) = .K b ∨ (b + 2 ≤ n ∧ g (b + 2) = .V))
    (hj1 : st < j) (hj2 : j < b) : g j ≠ .N st := by
  obtain ⟨p, hp, hR⟩ := T.kfRun b st b1 bn hF hKV
  intro hN
  rcases run_top hR hj1 (by omega) with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rw [hx] at hN <;> cases hN

private theorem Ex5.pre {g : ℕ → Kd} {n m : ℕ} (T : Ex5 g n) (hmn : m ≤ n) : Ex5 g m :=
  ⟨T.lw5.pre hmn,
   fun i i1 im => T.noVInit i i1 (by omega),
   fun m' b m1 mm => T.keyK m' b m1 (mm.trans hmn),
   fun i a i1 im e r x y hlt u y' hN hK => T.jpOne i a i1 (im.trans hmn) e r x y hlt u y' hN hK,
   fun i u y i1 im hN hK hF => T.nfOne i u y i1 (by omega) hN hK hF,
   fun i u y t i1 im hN hK => T.noNSK i u y t i1 (by omega) hN hK,
   fun b st b1 bm hF hKV =>
     T.kfRun b st b1 (by omega) hF (hKV.imp id fun ⟨h2, hV⟩ => ⟨by omega, hV⟩),
   fun b st i t b1 hbi him hF hK => T.kfNoS b st i t b1 hbi (him.trans hmn) hF hK,
   fun b st i b1 hbi him hF hK => T.kfNoFarN b st i b1 hbi (him.trans hmn) hF hK,
   fun i a b i1 im => T.noNN i a b i1 (im.trans hmn)⟩

private theorem Ex5.congr {g h : ℕ → Kd} {n : ℕ} (T : Ex5 g n)
    (heq : ∀ i ≤ n, h i = g i) : Ex5 h n := by
  have G := T.lw5.good
  refine ⟨⟨Good.congr G (fun i hi => heq i (by omega)), JL5.congr G T.lw5.jl5 heq⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i1 in_ hV; exact T.noVInit i i1 in_ ((heq i (by omega)).symm.trans hV)
  · intro m' b m1 mn hK i hi1 hi2 hpt
    rw [heq i (by omega)]
    exact T.keyK m' b m1 mn ((heq m' mn).symm.trans hK) i hi1 hi2 (by rwa [pt_congr (heq i (by omega))] at hpt)
  · intro i a i1 in_ e r x y hlt u y' hN hK
    have hu3 : 3 ≤ u := ((law_N ((heq r (by omega)).symm.trans hN)).mp (G r (by omega) (by omega))).1
    have hu_lt : u < r := ((law_N ((heq r (by omega)).symm.trans hN)).mp (G r (by omega) (by omega))).2.1
    have hy_lt : y' < u := ((law_K ((heq u (by omega)).symm.trans hK)).mp (G u (by omega) (by omega))).2.1
    obtain ⟨c, hc⟩ := T.jpOne i a i1 in_ (by rwa [heq i in_] at e) r x y
      (by rwa [pt_congr (heq r (by omega))] at hlt) u y'
      ((heq r (by omega)).symm.trans hN) ((heq u (by omega)).symm.trans hK)
    exact ⟨c, (heq y' (by omega)).trans hc⟩
  · intro i u y i1 in_ hN hK hF
    have hu3 : 3 ≤ u := ((law_N ((heq i (by omega)).symm.trans hN)).mp (G i i1 (by omega))).1
    have hu_lt : u < i := ((law_N ((heq i (by omega)).symm.trans hN)).mp (G i i1 (by omega))).2.1
    have hy_lt : y < u := ((law_K ((heq u (by omega)).symm.trans hK)).mp (G u (by omega) (by omega))).2.1
    obtain ⟨c, hc⟩ := T.nfOne i u y i1 in_ ((heq i (by omega)).symm.trans hN)
      ((heq u (by omega)).symm.trans hK) ((heq (i + 1) (by omega)).symm.trans hF)
    exact ⟨c, (heq y (by omega)).trans hc⟩
  · intro i u y t i1 in_ hN hK hS
    have hu_lt : u < i := ((law_N ((heq i (by omega)).symm.trans hN)).mp (G i i1 (by omega))).2.1
    exact T.noNSK i u y t i1 in_ ((heq i (by omega)).symm.trans hN)
      ((heq u (by omega)).symm.trans hK) ((heq (i + 1) (by omega)).symm.trans hS)
  · intro b st b1 bn hF hKV
    obtain ⟨p, hp, hR⟩ := T.kfRun b st b1 bn ((heq b (by omega)).symm.trans hF)
      (hKV.imp (fun hK => (heq (b + 1) (by omega)).symm.trans hK)
        (fun ⟨h2, hV⟩ => ⟨h2, (heq (b + 2) h2).symm.trans hV⟩))
    refine ⟨p, hp, fun j hj => ?_⟩
    exact ⟨(heq _ (by omega)).trans (hR j hj).1, (heq _ (by omega)).trans (hR j hj).2⟩
  · intro b st i t b1 hbi hin hF hK hS
    exact T.kfNoS b st i t b1 hbi hin ((heq b (by omega)).symm.trans hF)
      ((heq (b + 1) (by omega)).symm.trans hK) ((heq i hin).symm.trans hS)
  · intro b st i b1 hbi hin hF hK hNi
    exact T.kfNoFarN b st i b1 hbi hin ((heq b (by omega)).symm.trans hF)
      ((heq (b + 1) (by omega)).symm.trans hK) ((heq i hin).symm.trans hNi)
  · intro i a b i1 hin hNa hNb
    have ha_lt : a < i := ((law_N ((heq i hin).symm.trans hNa)).mp (G i i1 (by omega))).2.1
    exact T.noNN i a b i1 hin ((heq i hin).symm.trans hNa) ((heq a (by omega)).symm.trans hNb)

private theorem up_eq_N_iff {st d u : ℕ} {k : Kd} :
    k.up st d = .N u ↔ ∃ u0, k = .N u0 ∧ Shape.up st d u0 = u := by
  cases k <;> simp [Kd.up]

private theorem up_eq_K_iff {st d y : ℕ} {k : Kd} :
    k.up st d = .K y ↔ ∃ y0, k = .K y0 ∧ Shape.up st d y0 = y := by
  cases k <;> simp [Kd.up]

private theorem up_eq_F_iff {st d u : ℕ} {k : Kd} :
    k.up st d = .F u ↔ ∃ u0, k = .F u0 ∧ Shape.up st d u0 = u := by
  cases k <;> simp [Kd.up]

private theorem up_eq_S_iff {st d t u : ℕ} {k : Kd} :
    k.up st d = .S t u ↔ ∃ t0 u0, k = .S t0 u0 ∧ Shape.up st d t0 = t ∧ Shape.up st d u0 = u := by
  cases k <;> simp [Kd.up]

theorem Ex5.cop {g h : ℕ → Kd} {st en n d : ℕ}
    (T : Ex5 g n) (X : Cop g h st en n d) (hLW5 : Lw5 h (n + (en - st)))
    (hJpOne_n1 : ∀ a, thru (h (n + 1)) = some a →
      ∀ r, a < r → r < n + 1 → ¬ a ≤ pt g r → ∀ u y, g r = .N u → g u = .K y → ∃ c, g y = .N c)
    (hSeamNF : ∀ u y, g n = .N u → g u = .K y → h (n + 1) ≠ .F u)
    (hSeamNS : ∀ u y t, g n = .N u → g u = .K y → h (n + 1) ≠ .S t u)
    (hStN : ∀ c0, g st = .N c0 → ∃ c, h (n + 1) = .N c)
    (hStNoN : ∀ y, h (n + 1) = .K y → ∀ j, st < j → j < en → g j ≠ .N st)
    (hNoKF_n : ∀ st', g n = .F st' → h (n + 1) ≠ .K n)
    (hNoF_n1 : ∀ st', h (n + 1) ≠ .F st')
    (hSeamKFS : ∀ b st' t, 1 ≤ b → b + 1 < n + 1 → g b = .F st' → g (b + 1) = .K b → h (n + 1) ≠ .S t b)
    (hSeamKFN : ∀ b st', 1 ≤ b → b + 2 < n + 1 → g b = .F st' → g (b + 1) = .K b → h (n + 1) ≠ .N b)
    (hNoV : ∀ i, n + 1 ≤ i → i ≤ n + (en - st) → h i ≠ .V)
    (hNoV_n : g n ≠ .V)
    (hKeyK_n1 : ∀ b, h (n + 1) = .K b → ∀ i, b < i → i < n + 1 → pt g i = b → g i = .K b)
    (hNoNN_n1 : ∀ a b, h (n + 1) = .N a → g a ≠ .N b)
    (hNoN_st_if_N : ∀ b, h (n + 1) = .N b → ∀ i0, st < i0 → i0 < en → g i0 ≠ .N st) :
    Ex5 h (n + (en - st)) := by
  have G := T.lw5.good
  have Gh := hLW5.good
  have three := X.three; have lt := X.lt; have sh := X.sh; have le := X.le
  set m := n + (en - st)
  have hCop_pt : ∀ j, n + 1 < j → j ≤ m → n + 1 ≤ pt h j := by
    intro j hj1 hjm
    obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + d := ⟨j - d, by omega⟩
    have hj0_ov := X.ov j0 (by omega) (by omega)
    rw [pt_sh (X.new j0 (by omega) (by omega)) three (by omega) hj0_ov]
    omega
  refine ⟨hLW5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `noVInit`
    intro i i1 im hV
    rcases (show i < n ∨ i = n ∨ n + 1 ≤ i by omega) with h1 | rfl | h3
    · exact T.noVInit i i1 h1 ((X.old i (by omega)).symm.trans hV)
    · exact hNoV_n ((X.old i le_rfl).symm.trans hV)
    · exact hNoV i h3 (by omega) hV
  · -- `keyK`
    intro m' b m1 hm' hK i hi1 hi2 hpt
    rcases Nat.lt_trichotomy m' (n + 1) with hm1 | rfl | hm2
    · rw [X.old i (by omega)]
      exact T.keyK m' b m1 (by omega) ((X.old m' (by omega)).symm.trans hK) i hi1 hi2
        (by rwa [pt_congr (X.old i (by omega))] at hpt)
    · rw [X.old i (by omega)]
      exact hKeyK_n1 b hK i hi1 hi2 (by rwa [pt_congr (X.old i (by omega))] at hpt)
    · obtain ⟨m0, rfl⟩ : ∃ m0, m' = m0 + d := ⟨m' - d, by omega⟩
      have hm_eq := X.new m0 (by omega) (by omega)
      have hm0_ov := X.ov m0 (by omega) (by omega)
      rw [hm_eq] at hK; obtain ⟨b0, hb0, hsb0⟩ := up_eq_K_iff.mp hK
      rw [pt_K hb0] at hm0_ov; rw [up_ge hm0_ov] at hsb0
      have hi_gt : n + 1 < i := by omega
      obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      have hi_eq := X.new i0 (by omega) (by omega)
      have hi0_ov := X.ov i0 (by omega) (by omega)
      rw [pt_sh hi_eq three (by omega) hi0_ov] at hpt
      have hpt0 : pt g i0 = b0 := by omega
      have hgi0 : g i0 = .K b0 := T.keyK m0 b0 (by omega) (by omega) hb0 i0 (by omega) (by omega) hpt0
      rw [hi_eq, hgi0, Kd.up, up_ge hm0_ov, hsb0]
  · -- `jpOne`
    intro i a i1 im e r x y hlt u y' hN hK
    rcases Nat.lt_trichotomy i (n + 1) with hi | hi_eq | hi
    · have hu3 : 3 ≤ u := ((law_N hN).mp (Gh r (by omega) (by omega))).1
      have hu_lt : u < r := ((law_N hN).mp (Gh r (by omega) (by omega))).2.1
      have hy_lt : y' < u := ((law_K hK).mp (Gh u (by omega) (by omega))).2.1
      obtain ⟨c, hc⟩ := T.jpOne i a i1 (by omega) (by rwa [X.old i (by omega)] at e) r x y
        (by rwa [pt_congr (X.old r (by omega))] at hlt) u y'
        ((X.old r (by omega)).symm.trans hN) ((X.old u (by omega)).symm.trans hK)
      exact ⟨c, (X.old y' (by omega)).trans hc⟩
    · subst hi_eq
      have hu3 : 3 ≤ u := ((law_N hN).mp (Gh r (by omega) (by omega))).1
      have hu_lt : u < r := ((law_N hN).mp (Gh r (by omega) (by omega))).2.1
      have hy_lt : y' < u := ((law_K hK).mp (Gh u (by omega) (by omega))).2.1
      obtain ⟨c, hc⟩ := hJpOne_n1 a e r x y (by rwa [pt_congr (X.old r (by omega))] at hlt) u y'
        ((X.old r (by omega)).symm.trans hN) ((X.old u (by omega)).symm.trans hK)
      exact ⟨c, (X.old y' (by omega)).trans hc⟩
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      have hi_eq := X.new i0 (by omega) (by omega)
      have hi0_ov := X.ov i0 (by omega) (by omega)
      have ha_info : ∃ a0, thru (g i0) = some a0 ∧ st ≤ a0 ∧ a = a0 + d := by
        cases hgi : g i0 with
        | B | R | K _ | F _ | V => rw [hgi] at hi_eq; rw [hi_eq] at e; simp [Kd.up, thru] at e
        | N z0 =>
          rw [pt_N hgi] at hi0_ov; rw [hgi, Kd.up, up_ge hi0_ov] at hi_eq
          rw [hi_eq] at e; simp [thru] at e; exact ⟨z0, by simp [thru], hi0_ov, e.symm⟩
        | S t0 z0 =>
          rw [pt_S hgi] at hi0_ov; rw [hgi, Kd.up, up_ge hi0_ov] at hi_eq
          rw [hi_eq] at e; simp [thru] at e; exact ⟨z0, by simp [thru], hi0_ov, e.symm⟩
      obtain ⟨a0, ha0_thru, ha0_st, ha_eq⟩ := ha_info
      have hr_gt : n + 1 < r := by omega
      obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + d := ⟨r - d, by omega⟩
      have hr_eq := X.new r0 (by omega) (by omega)
      have hr0_ov := X.ov r0 (by omega) (by omega)
      rw [hr_eq] at hN; obtain ⟨u0, hu0, hsu⟩ := up_eq_N_iff.mp hN
      have hu0_lt : u0 < r0 := ((law_N hu0).mp (G r0 (by omega) (by omega))).2.1
      rw [pt_N hu0] at hr0_ov
      rw [up_ge hr0_ov] at hsu
      rcases hr0_ov.eq_or_lt with hst_eq | hu0_gt
      · exfalso; rw [← hst_eq] at hu0; rw [← hsu, ← hst_eq, sh] at hK
        exact hStNoN y' hK r0 (by omega) (by omega) hu0
      · have hu_eq := X.new u0 hu0_gt (by omega)
        have hu0_ov := X.ov u0 hu0_gt (by omega)
        rw [← hsu, hu_eq] at hK; obtain ⟨y0, hy0, hsy⟩ := up_eq_K_iff.mp hK
        have hy0_lt : y0 < u0 := ((law_K hy0).mp (G u0 (by omega) (by omega))).2.1
        rw [pt_K hy0] at hu0_ov; rw [up_ge hu0_ov] at hsy
        have hpt_lt0 : ¬ a0 ≤ pt g r0 := by
          rw [pt_N hu0]
          rw [pt_N (by rw [hr_eq, hu0, Kd.up, up_ge hr0_ov])] at hlt
          omega
        obtain ⟨c0, hc0⟩ := T.jpOne i0 a0 (by omega) (by omega) ha0_thru r0 (by omega) (by omega) hpt_lt0 u0 y0 hu0 hy0
        rcases hu0_ov.eq_or_lt with hst_y | hy0_gt
        · rw [← hsy, ← hst_y, sh]; exact hStN c0 (by rwa [hst_y])
        · exact ⟨Shape.up st d c0, by rw [← hsy, X.new y0 hy0_gt (by omega), hc0]; rfl⟩
  · -- `nfOne`
    intro i u y i1 im hN hK hF
    rcases Nat.lt_trichotomy i n with hi | hi_eq | hi
    · have hu3 : 3 ≤ u := ((law_N hN).mp (Gh i i1 (by omega))).1
      have hu_lt : u < i := ((law_N hN).mp (Gh i i1 (by omega))).2.1
      have hy_lt : y < u := ((law_K hK).mp (Gh u (by omega) (by omega))).2.1
      obtain ⟨c, hc⟩ := T.nfOne i u y i1 (by omega) ((X.old i (by omega)).symm.trans hN)
        ((X.old u (by omega)).symm.trans hK) ((X.old (i + 1) (by omega)).symm.trans hF)
      exact ⟨c, (X.old y (by omega)).trans hc⟩
    · subst hi_eq
      have hu_lt : u < i := ((law_N hN).mp (Gh i i1 (by omega))).2.1
      exact absurd hF (hSeamNF u y ((X.old i le_rfl).symm.trans hN) ((X.old u (by omega)).symm.trans hK))
    · rcases (show i = n + 1 ∨ n + 1 < i by omega) with hi_n1 | hi2
      · subst hi_n1
        have hpt := hCop_pt (n + 2) (by omega) im
        rw [pt_F hF] at hpt
        have hu_lt : u < n + 1 := ((law_N hN).mp (Gh (n + 1) (by omega) (by omega))).2.1
        omega
      · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
        have hi_eq := X.new i0 (by omega) (by omega)
        have hi1_eq := X.new (i0 + 1) (by omega) (by omega)
        have hi0_ov := X.ov i0 (by omega) (by omega)
        rw [hi_eq] at hN; obtain ⟨u0, hu0, hsu⟩ := up_eq_N_iff.mp hN
        have hu0_lt : u0 < i0 := ((law_N hu0).mp (G i0 (by omega) (by omega))).2.1
        rw [pt_N hu0] at hi0_ov; rw [up_ge hi0_ov] at hsu
        rw [show i0 + d + 1 = i0 + 1 + d by omega, hi1_eq] at hF
        obtain ⟨u1, hu1, hsu1⟩ := up_eq_F_iff.mp hF
        have hi1_ov := X.ov (i0 + 1) (by omega) (by omega)
        rw [pt_F hu1] at hi1_ov; rw [up_ge hi1_ov] at hsu1
        have hu_eq0 : u1 = u0 := by omega
        rw [hu_eq0] at hu1
        rcases hi0_ov.eq_or_lt with hst_eq | hu0_gt
        · exfalso; rw [← hst_eq] at hu0; rw [← hsu, ← hst_eq, sh] at hK
          exact hStNoN y hK i0 (by omega) (by omega) hu0
        · have hu_eq := X.new u0 hu0_gt (by omega)
          have hu0_ov := X.ov u0 hu0_gt (by omega)
          rw [← hsu, hu_eq] at hK; obtain ⟨y0, hy0, hsy⟩ := up_eq_K_iff.mp hK
          have hy0_lt : y0 < u0 := ((law_K hy0).mp (G u0 (by omega) (by omega))).2.1
          rw [pt_K hy0] at hu0_ov; rw [up_ge hu0_ov] at hsy
          obtain ⟨c0, hc0⟩ := T.nfOne i0 u0 y0 (by omega) (by omega) hu0 hy0 hu1
          rcases hu0_ov.eq_or_lt with hst_y | hy0_gt
          · rw [← hsy, ← hst_y, sh]; exact hStN c0 (by rwa [hst_y])
          · exact ⟨Shape.up st d c0, by rw [← hsy, X.new y0 hy0_gt (by omega), hc0]; rfl⟩
  · -- `noNSK`
    intro i u y t i1 im hN hK hS
    rcases Nat.lt_trichotomy i n with hi | hi_eq | hi
    · have hu_lt : u < i := ((law_N hN).mp (Gh i i1 (by omega))).2.1
      exact T.noNSK i u y t i1 (by omega) ((X.old i (by omega)).symm.trans hN)
        ((X.old u (by omega)).symm.trans hK) ((X.old (i + 1) (by omega)).symm.trans hS)
    · subst hi_eq
      have hu_lt : u < i := ((law_N hN).mp (Gh i i1 (by omega))).2.1
      exact hSeamNS u y t ((X.old i le_rfl).symm.trans hN) ((X.old u (by omega)).symm.trans hK) hS
    · rcases (show i = n + 1 ∨ n + 1 < i by omega) with hi_n1 | hi2
      · subst hi_n1
        have hpt := hCop_pt (n + 2) (by omega) im
        rw [pt_S hS] at hpt
        have hu_lt : u < n + 1 := ((law_N hN).mp (Gh (n + 1) (by omega) (by omega))).2.1
        omega
      · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
        have hi_eq := X.new i0 (by omega) (by omega)
        have hi1_eq := X.new (i0 + 1) (by omega) (by omega)
        have hi0_ov := X.ov i0 (by omega) (by omega)
        rw [hi_eq] at hN; obtain ⟨u0, hu0, hsu⟩ := up_eq_N_iff.mp hN
        have hu0_lt : u0 < i0 := ((law_N hu0).mp (G i0 (by omega) (by omega))).2.1
        rw [pt_N hu0] at hi0_ov; rw [up_ge hi0_ov] at hsu
        rw [show i0 + d + 1 = i0 + 1 + d by omega, hi1_eq] at hS
        obtain ⟨t0, u1, hsu0, _, hsu1⟩ := up_eq_S_iff.mp hS
        have hi1_ov := X.ov (i0 + 1) (by omega) (by omega)
        rw [pt_S hsu0] at hi1_ov; rw [up_ge hi1_ov] at hsu1
        have hu_eq0 : u1 = u0 := by omega
        rw [hu_eq0] at hsu0
        rcases hi0_ov.eq_or_lt with hst_eq | hu0_gt
        · rw [← hst_eq] at hu0; rw [← hsu, ← hst_eq, sh] at hK
          exact hStNoN y hK i0 (by omega) (by omega) hu0
        · have hu_eq := X.new u0 hu0_gt (by omega)
          rw [← hsu, hu_eq] at hK; obtain ⟨y0, hy0, _⟩ := up_eq_K_iff.mp hK
          exact T.noNSK i0 u0 y0 t0 (by omega) (by omega) hu0 hy0 hsu0
  · -- `kfRun`
    intro b st' b1 bm hF hKV
    rcases Nat.lt_trichotomy b n with hb | hb_eq | hb
    · rcases hKV with hK | ⟨h2, hV⟩
      · obtain ⟨p, hp, hR⟩ := T.kfRun b st' b1 (by omega) ((X.old b (by omega)).symm.trans hF)
          (.inl ((X.old (b + 1) (by omega)).symm.trans hK))
        exact ⟨p, hp, fun j hj => ⟨(X.old _ (by omega)).trans (hR j hj).1, (X.old _ (by omega)).trans (hR j hj).2⟩⟩
      · rcases (show b + 2 ≤ n ∨ n + 1 ≤ b + 2 by omega) with h2n | h2n1
        · obtain ⟨p, hp, hR⟩ := T.kfRun b st' b1 (by omega) ((X.old b (by omega)).symm.trans hF)
            (.inr ⟨by omega, (X.old (b + 2) h2n).symm.trans hV⟩)
          exact ⟨p, hp, fun j hj => ⟨(X.old _ (by omega)).trans (hR j hj).1, (X.old _ (by omega)).trans (hR j hj).2⟩⟩
        · exact absurd hV (hNoV (b + 2) h2n1 h2)
    · subst hb_eq
      rcases hKV with hK | ⟨h2, hV⟩
      · exact absurd hK (hNoKF_n st' ((X.old b le_rfl).symm.trans hF))
      · exact absurd hV (hNoV (b + 2) (by omega) h2)
    · rcases (show b = n + 1 ∨ n + 1 < b by omega) with hb_n1 | hb2
      · subst hb_n1; exact absurd hF (hNoF_n1 st')
      · rcases hKV with hK | ⟨h2, hV⟩
        · obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + d := ⟨b - d, by omega⟩
          have hb_eq := X.new b0 (by omega) (by omega)
          have hb1_eq := X.new (b0 + 1) (by omega) (by omega)
          have hb0_ov := X.ov b0 (by omega) (by omega)
          rw [hb_eq] at hF; obtain ⟨st0, hst0, hsst⟩ := up_eq_F_iff.mp hF
          rw [pt_F hst0] at hb0_ov; rw [up_ge hb0_ov] at hsst
          rw [show b0 + d + 1 = b0 + 1 + d by omega, hb1_eq] at hK
          obtain ⟨b1', hb1', hsb1⟩ := up_eq_K_iff.mp hK
          have hb1_ov := X.ov (b0 + 1) (by omega) (by omega)
          rw [pt_K hb1'] at hb1_ov; rw [up_ge hb1_ov] at hsb1
          have hb1_eq0 : b1' = b0 := by omega
          rw [hb1_eq0] at hb1'
          obtain ⟨p, hp, hR⟩ := T.kfRun b0 st0 (by omega) (by omega) hst0 (.inl hb1')
          refine ⟨p, by omega, fun j hj => ?_⟩
          have h1 := X.new (st0 + 1 + 2 * j) (by omega) (by omega)
          have h2 := X.new (st0 + 2 + 2 * j) (by omega) (by omega)
          rw [show st' + 1 + 2 * j = (st0 + 1 + 2 * j) + d by omega,
            show st' + 2 + 2 * j = (st0 + 2 + 2 * j) + d by omega, h1, h2, (hR j hj).1, (hR j hj).2]
          simp [Kd.up, up_ge hb0_ov, up_ge (show st ≤ st0 + 1 + 2 * j by omega)]
          omega
        · exact absurd hV (hNoV (b + 2) (by omega) h2)
  · -- `kfNoS`
    intro b st' i t b1 hbi him hF hK hS
    rcases Nat.lt_trichotomy i (n + 1) with hi | hi_eq | hi
    · exact T.kfNoS b st' i t b1 hbi (by omega) ((X.old b (by omega)).symm.trans hF)
        ((X.old (b + 1) (by omega)).symm.trans hK) ((X.old i (by omega)).symm.trans hS)
    · subst hi_eq
      exact hSeamKFS b st' t b1 hbi ((X.old b (by omega)).symm.trans hF)
        ((X.old (b + 1) (by omega)).symm.trans hK) hS
    · have hb_ge : n + 1 ≤ b := by have := hCop_pt i hi him; rw [pt_S hS] at this; omega
      rcases hb_ge.eq_or_lt with hb_n1 | hb2
      · subst hb_n1; exact hNoF_n1 st' hF
      · obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + d := ⟨b - d, by omega⟩
        obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
        rw [X.new b0 (by omega) (by omega)] at hF; obtain ⟨st0, hst0, _⟩ := up_eq_F_iff.mp hF
        rw [show b0 + d + 1 = b0 + 1 + d by omega, X.new (b0 + 1) (by omega) (by omega)] at hK
        obtain ⟨b1', hb1', hsb1⟩ := up_eq_K_iff.mp hK
        have hb1_ov := X.ov (b0 + 1) (by omega) (by omega)
        rw [pt_K hb1'] at hb1_ov; rw [up_ge hb1_ov] at hsb1
        have hb1_eq0 : b1' = b0 := by omega
        rw [hb1_eq0] at hb1'
        rw [X.new i0 (by omega) (by omega)] at hS
        obtain ⟨t0, b2', hS0, _, hsb2⟩ := up_eq_S_iff.mp hS
        have hi0_ov := X.ov i0 (by omega) (by omega)
        rw [pt_S hS0] at hi0_ov; rw [up_ge hi0_ov] at hsb2
        have hb2_eq0 : b2' = b0 := by omega
        rw [hb2_eq0] at hS0
        exact T.kfNoS b0 st0 i0 t0 (by omega) (by omega) (by omega) hst0 hb1' hS0
  · -- `kfNoFarN`
    intro b st' i b1 hbi him hF hK hNi
    rcases Nat.lt_trichotomy i (n + 1) with hi | hi_eq | hi
    · exact T.kfNoFarN b st' i b1 hbi (by omega) ((X.old b (by omega)).symm.trans hF)
        ((X.old (b + 1) (by omega)).symm.trans hK) ((X.old i (by omega)).symm.trans hNi)
    · subst hi_eq
      exact hSeamKFN b st' b1 hbi ((X.old b (by omega)).symm.trans hF)
        ((X.old (b + 1) (by omega)).symm.trans hK) hNi
    · have hb_ge : n + 1 ≤ b := by have := hCop_pt i hi him; rw [pt_N hNi] at this; omega
      rcases hb_ge.eq_or_lt with hb_n1 | hb2
      · subst hb_n1; exact hNoF_n1 st' hF
      · obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + d := ⟨b - d, by omega⟩
        obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
        rw [X.new b0 (by omega) (by omega)] at hF; obtain ⟨st0, hst0, _⟩ := up_eq_F_iff.mp hF
        rw [show b0 + d + 1 = b0 + 1 + d by omega, X.new (b0 + 1) (by omega) (by omega)] at hK
        obtain ⟨b1', hb1', hsb1⟩ := up_eq_K_iff.mp hK
        have hb1_ov := X.ov (b0 + 1) (by omega) (by omega); rw [pt_K hb1'] at hb1_ov; rw [up_ge hb1_ov] at hsb1
        have hb1_eq0 : b1' = b0 := by omega
        rw [hb1_eq0] at hb1'
        rw [X.new i0 (by omega) (by omega)] at hNi; obtain ⟨b2', hb2', hsb2⟩ := up_eq_N_iff.mp hNi
        have hi0_ov := X.ov i0 (by omega) (by omega); rw [pt_N hb2'] at hi0_ov; rw [up_ge hi0_ov] at hsb2
        have hb2_eq0 : b2' = b0 := by omega
        rw [hb2_eq0] at hb2'
        exact T.kfNoFarN b0 st0 i0 (by omega) (by omega) (by omega) hst0 hb1' hb2'
  · -- `noNN`
    intro i a b i1 him hNa hNb
    have ha_lt : a < i := ((law_N hNa).mp (Gh i i1 (by omega))).2.1
    rcases Nat.lt_trichotomy i (n + 1) with hi | hi_eq | hi
    · exact T.noNN i a b i1 (by omega) ((X.old i (by omega)).symm.trans hNa) ((X.old a (by omega)).symm.trans hNb)
    · subst hi_eq
      exact hNoNN_n1 a b hNa ((X.old a (by omega)).symm.trans hNb)
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      have hi_eq := X.new i0 (by omega) (by omega)
      have hi0_ov := X.ov i0 (by omega) (by omega)
      rw [hi_eq] at hNa; obtain ⟨a0, ha0, hsa0⟩ := up_eq_N_iff.mp hNa
      rw [pt_N ha0] at hi0_ov; rw [up_ge hi0_ov] at hsa0
      rcases hi0_ov.eq_or_lt with hst | ha0_gt
      · subst hst; rw [← hsa0, show st + d = n + 1 by omega] at hNb
        exact hNoN_st_if_N b hNb i0 (by omega) (by omega) ha0
      · rw [← hsa0, X.new a0 ha0_gt (by omega)] at hNb
        obtain ⟨b0, hb0, _⟩ := up_eq_N_iff.mp hNb
        exact T.noNN i0 a0 b0 (by omega) (by omega) ha0 hb0

/-- A single `E`-round preserves `Ex5` (along with the two round-level invariants). -/
theorem Ex5.round {g h : ℕ → Kd} {a n d : ℕ}
    (T : Ex5 g n) (hNoV_n : g n ≠ .V) (hNoN_a : ∀ u, g a ≠ .N u) (C : Round g h a (n + 1) d)
    (Wj : JW5 g a n) (hLW5 : Lw5 h (n + d))
    (hJpOne_a : ∀ r, a < r → r ≤ n → ¬ a ≤ pt g r → ∀ u y, g r = .N u → g u = .K y → ∃ c, g y = .N c)
    (hRun_a : ∀ st0, g a = .F st0 → a + 1 ≤ n → g (a + 1) = .K a →
      ∃ p, n = st0 + 2 * (p + 1) ∧ RunL g st0 (p + 1)) :
    Ex5 h (n + d) ∧ h (n + d) ≠ .V ∧
    (∀ r, a < r → r ≤ n + d → ¬ a ≤ pt h r → ∀ u y, h r = .N u → h u = .K y → ∃ c, h y = .N c) ∧
    (∀ st0, h a = .F st0 → a + 1 ≤ n + d → h (a + 1) = .K a →
      ∃ p, n + d = st0 + 2 * (p + 1) ∧ RunL h st0 (p + 1)) := by
  have G := T.lw5.good
  have Gh := hLW5.good
  have three := C.three; have lt := C.lt; have sh := C.shift
  have old : ∀ i ≤ n, h i = g i := fun i hi => C.old i (by omega)
  have hAt : h (n + 1) = g a := by
    have := round_same G C (m := a) rfl le_rfl lt
    rwa [show a + d = n + 1 by omega] at this
  have hNoV_g : ∀ i, 1 ≤ i → i ≤ n → g i ≠ .V := fun i i1 in_ => by
    rcases in_.eq_or_lt with rfl | hi
    · exact hNoV_n
    · exact T.noVInit i i1 hi
  have hNoV_h : ∀ i, 1 ≤ i → i ≤ n + d → h i ≠ .V := fun i i1 im => by
    rcases le_or_gt i n with hin | hin
    · rw [old i hin]; exact hNoV_g i i1 hin
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      rw [C.new i0 (by omega) (by omega)]
      intro hV; cases hgi : g i0 <;> rw [hgi] at hV <;> simp [Kd.up] at hV
      exact hNoV_g i0 (by omega) (by omega) hgi
  have hpt_new : ∀ i0, a ≤ i0 → i0 ≤ n → pt h (i0 + d) = Shape.up a d (pt g i0) :=
    fun i0 ha hn => round_pt G C ha (by omega)
  have hJpOne_h : ∀ r, a < r → r ≤ n + d → ¬ a ≤ pt h r → ∀ u y, h r = .N u → h u = .K y → ∃ c, h y = .N c := by
    intro r hr1 hr2 hlt u y hN hK
    have hu3 : 3 ≤ u := ((law_N hN).mp (Gh r (by omega) (by omega))).1
    have hu_lt : u < r := ((law_N hN).mp (Gh r (by omega) (by omega))).2.1
    have hy_lt : y < u := ((law_K hK).mp (Gh u (by omega) (by omega))).2.1
    rw [pt_N hN] at hlt
    rcases le_or_gt r n with hrn | hrn
    · obtain ⟨c, hc⟩ := hJpOne_a r hr1 hrn (by rw [pt_N ((old r hrn).symm.trans hN)]; exact hlt) u y
        ((old r hrn).symm.trans hN) ((old u (by omega)).symm.trans hK)
      exact ⟨c, (old y (by omega)).trans hc⟩
    · obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + d := ⟨r - d, by omega⟩
      rw [C.new r0 (by omega) (by omega)] at hN
      obtain ⟨u0, hu0, hsu⟩ := up_eq_N_iff.mp hN
      have hu0_lt_a : u0 < a := by
        by_contra hge; push Not at hge; rw [up_ge hge] at hsu; omega
      rw [up_lt hu0_lt_a] at hsu; subst hsu
      rcases (show a = r0 ∨ a < r0 by omega) with rfl | hr0_gt
      · exact absurd hu0 (hNoN_a u0)
      · obtain ⟨c, hc⟩ := hJpOne_a r0 hr0_gt (by omega) (by rw [pt_N hu0]; omega) u0 y hu0
          ((old u0 (by omega)).symm.trans hK)
        exact ⟨c, (old y (by omega)).trans hc⟩
  have hRun_h : ∀ st0, h a = .F st0 → a + 1 ≤ n + d → h (a + 1) = .K a →
      ∃ p, n + d = st0 + 2 * (p + 1) ∧ RunL h st0 (p + 1) := by
    intro st0 hFa ha1 hKa
    have hFa' : g a = .F st0 := (old a (by omega)).symm.trans hFa
    have hst_lt : st0 < a := ((law_F hFa').mp (G a (by omega) (by omega))).2.1
    have ha1_n : a + 1 ≤ n := by
      by_contra hlt; push Not at hlt
      have han : a = n := by omega
      rw [show a + 1 = n + 1 by omega, hAt, hFa'] at hKa; cases hKa
    have hKa' : g (a + 1) = .K a := (old (a + 1) ha1_n).symm.trans hKa
    obtain ⟨p0, hp0, hR0⟩ := T.kfRun a st0 (by omega) (by omega) hFa' (.inl hKa')
    obtain ⟨p, hp, hR⟩ := hRun_a st0 hFa' ha1_n hKa'
    have h_even : d = 2 * (p + 1 - p0) := by omega
    refine ⟨p + (p + 1 - p0), by omega, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (p + 1) with hj1 | hj2
    · exact ⟨(old _ (by omega)).trans (hR j hj1).1, (old _ (by omega)).trans (hR j hj1).2⟩
    · set j0 := j - (p + 1 - p0)
      have hj0 : j0 < p + 1 := by omega
      have h1 := C.new (st0 + 1 + 2 * j0) (by omega) (by omega)
      have h2 := C.new (st0 + 2 + 2 * j0) (by omega) (by omega)
      rw [show st0 + 1 + 2 * j = (st0 + 1 + 2 * j0) + d by omega,
        show st0 + 2 + 2 * j = (st0 + 2 + 2 * j0) + d by omega, h1, h2, (hR j0 hj0).1, (hR j0 hj0).2]
      simp [Kd.up, up_lt hst_lt, up_ge (show a ≤ st0 + 1 + 2 * j0 by omega)]
  refine ⟨⟨hLW5, fun i i1 _ => hNoV_h i i1 (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hNoV_h (n + d) (by omega) le_rfl, hJpOne_h, hRun_h⟩
  · -- `keyK`
    intro m' b m1 hm' hK i hi1 hi2 hpt
    rcases le_or_gt m' n with hmn | hmn
    · rw [old i (by omega)]
      exact T.keyK m' b m1 hmn ((old m' hmn).symm.trans hK) i hi1 hi2
        (by rwa [pt_congr (old i (by omega))] at hpt)
    · obtain ⟨m0, rfl⟩ : ∃ m0, m' = m0 + d := ⟨m' - d, by omega⟩
      rw [C.new m0 (by omega) (by omega)] at hK
      obtain ⟨b0, hb0, hsb0⟩ := up_eq_K_iff.mp hK
      by_cases hba : a ≤ b0
      · rw [up_ge hba] at hsb0
        have hi_gt : n < i := by omega
        obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
        rw [hpt_new i0 (by omega) (by omega)] at hpt
        have hpt0 : pt g i0 = b0 := by
          by_cases hpa : a ≤ pt g i0
          · rw [up_ge hpa] at hpt; omega
          · rw [up_lt (by omega)] at hpt; omega
        have hgi0 := T.keyK m0 b0 (by omega) (by omega) hb0 i0 (by omega) (by omega) hpt0
        rw [C.new i0 (by omega) (by omega), hgi0, Kd.up, up_ge hba, hsb0]
      · push Not at hba
        rw [up_lt hba] at hsb0; subst hsb0
        have hga_K : g a = .K b0 := by
          rcases (show a = m0 ∨ a < m0 by omega) with rfl | hm0_gt
          · exact hb0
          · rcases Wj m0 hm0_gt (by omega) with w | ⟨⟨u, y, hN, _, _⟩, _⟩ | w
            · rw [pt_K hb0] at w; omega
            · rw [hb0] at hN; cases hN
            · exact w.symm.trans hb0
        rcases le_or_gt i n with hin | hin
        · rw [old i hin]; rw [pt_congr (old i hin)] at hpt
          rcases Nat.lt_trichotomy i a with hia | rfl | hia
          · exact T.keyK a b0 (by omega) (by omega) hga_K i hi1 hia hpt
          · exact hga_K
          · rcases Wj i hia hin with w | ⟨⟨u, y, hN, _, hHh⟩, _⟩ | w
            · omega
            · cases hHh with
              | F hF => rw [hga_K] at hF; cases hF
              | S hS _ => rw [hga_K] at hS; cases hS
            · exact w.trans hga_K
        · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
          rw [hpt_new i0 (by omega) (by omega)] at hpt
          have hpt0 : pt g i0 = b0 := by
            by_cases hpa : a ≤ pt g i0
            · rw [up_ge hpa] at hpt; omega
            · rw [up_lt (by omega)] at hpt; exact hpt
          have hgi0 : g i0 = .K b0 := by
            rcases (show a = i0 ∨ a < i0 by omega) with rfl | hi0_gt
            · exact hga_K
            · rcases Wj i0 hi0_gt (by omega) with w | ⟨⟨u, y, hN, _, hHh⟩, _⟩ | w
              · omega
              · cases hHh with
                | F hF => rw [hga_K] at hF; cases hF
                | S hS _ => rw [hga_K] at hS; cases hS
              · exact w.trans hga_K
          rw [C.new i0 (by omega) (by omega), hgi0, Kd.up, up_lt hba]
  · -- `jpOne`
    intro i z i1 im e r x y hlt u y' hN hK
    have hu3 : 3 ≤ u := ((law_N hN).mp (Gh r (by omega) (by omega))).1
    have hu_lt : u < r := ((law_N hN).mp (Gh r (by omega) (by omega))).2.1
    have hy_lt : y' < u := ((law_K hK).mp (Gh u (by omega) (by omega))).2.1
    rcases le_or_gt i n with hin | hin
    · obtain ⟨c, hc⟩ := T.jpOne i z i1 hin (by rwa [old i hin] at e) r x y
        (by rwa [pt_congr (old r (by omega))] at hlt) u y'
        ((old r (by omega)).symm.trans hN) ((old u (by omega)).symm.trans hK)
      exact ⟨c, (old y' (by omega)).trans hc⟩
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      have hi_eq := C.new i0 (by omega) (by omega)
      have hz_info : ∃ z0, thru (g i0) = some z0 ∧ Shape.up a d z0 = z := by
        cases hgi : g i0 with
        | B | R | K _ | F _ | V => rw [hgi] at hi_eq; rw [hi_eq] at e; simp [Kd.up, thru] at e
        | N z0 => rw [hgi, Kd.up] at hi_eq; rw [hi_eq] at e; simp [thru] at e; exact ⟨z0, by simp [thru], e⟩
        | S t0 z0 => rw [hgi, Kd.up] at hi_eq; rw [hi_eq] at e; simp [thru] at e; exact ⟨z0, by simp [thru], e⟩
      obtain ⟨z0, hz0_thru, hsz0⟩ := hz_info
      by_cases hza : a ≤ z0
      · rw [up_ge hza] at hsz0
        have hr_gt : n < r := by omega
        obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + d := ⟨r - d, by omega⟩
        rw [C.new r0 (by omega) (by omega)] at hN
        obtain ⟨u0, hu0, hsu⟩ := up_eq_N_iff.mp hN
        by_cases hua : a ≤ u0
        · rw [up_ge hua] at hsu
          have hu0_lt : u0 < r0 := ((law_N hu0).mp (G r0 (by omega) (by omega))).2.1
          rw [← hsu, C.new u0 hua (by omega)] at hK
          obtain ⟨y0, hy0, hsy⟩ := up_eq_K_iff.mp hK
          have hy0_lt : y0 < u0 := ((law_K hy0).mp (G u0 (by omega) (by omega))).2.1
          have hpt0 : ¬ z0 ≤ pt g r0 := by
            rw [pt_N hu0]; rw [pt_N (by rw [C.new r0 (by omega) (by omega), hu0, Kd.up, up_ge hua])] at hlt; omega
          obtain ⟨c0, hc0⟩ := T.jpOne i0 z0 (by omega) (by omega) hz0_thru r0 (by omega) (by omega) hpt0 u0 y0 hu0 hy0
          by_cases hya : a ≤ y0
          · rw [up_ge hya] at hsy
            exact ⟨Shape.up a d c0, by rw [← hsy, C.new y0 hya (by omega), hc0]; rfl⟩
          · rw [up_lt (by omega)] at hsy
            exact ⟨c0, by rw [← hsy, old y0 (by omega)]; exact hc0⟩
        · push Not at hua
          rw [up_lt hua] at hsu; subst hsu
          exact hJpOne_h (r0 + d) (by omega) (by omega) (by rw [pt_N (by rw [C.new r0 (by omega) (by omega), hu0, Kd.up, up_lt hua])]; omega)
            u0 y' (by rw [C.new r0 (by omega) (by omega), hu0, Kd.up, up_lt hua]) hK
      · push Not at hza
        rw [up_lt hza] at hsz0; subst hsz0
        by_cases hra : a < r
        · by_cases hpa : a ≤ pt h r
          · omega
          · exact hJpOne_h r hra (by omega) hpa u y' hN hK
        · -- `r ≤ a`, so `r < a` (or `r = a`)
          rcases (show r < a ∨ r = a by omega) with hra' | rfl
          · have hz_lt : z0 < i0 := by
              have := pt_lt (G i0 (by omega) (by omega)) (by omega)
              rwa [pt_link (thru_link hz0_thru)] at this
            have hi0_eq_a : g i0 = g a := by
              rcases (show a = i0 ∨ a < i0 by omega) with rfl | hi0_gt
              · rfl
              · rcases Wj i0 hi0_gt (by omega) with w | ⟨⟨u1, y1, hN1, hK1, hHh1⟩, _⟩ | w
                · rw [pt_link (thru_link hz0_thru)] at w; omega
                · -- `g i0 = N u1`, `z0 = u1`, `Hh g u1 a` so `u1 ≤ pt g r` for `u1 < r < a`!
                  exfalso
                  rw [hN1] at hz0_thru; simp [thru] at hz0_thru; subst hz0_thru
                  have hov := hHh1.over G (by omega) (by omega) r x (by omega)
                  rw [pt_congr (old r (by omega))] at hlt; exact hlt hov
                · exact w
            obtain ⟨c, hc⟩ := T.jpOne a z0 (by omega) (by omega) (by rwa [← hi0_eq_a]) r x hra'
              (by rwa [pt_congr (old r (by omega))] at hlt) u y'
              ((old r (by omega)).symm.trans hN) ((old u (by omega)).symm.trans hK)
            exact ⟨c, (old y' (by omega)).trans hc⟩
          · -- `r = a`, `h a = N u`: impossible since `hNoN_a` says `g a ≠ N u`!
            exact absurd ((old r (by omega)).symm.trans hN) (hNoN_a u)
  · -- `nfOne`
    intro i u y i1 im hN hK hF
    have hu3 : 3 ≤ u := ((law_N hN).mp (Gh i i1 (by omega))).1
    have hu_lt : u < i := ((law_N hN).mp (Gh i i1 (by omega))).2.1
    have hy_lt : y < u := ((law_K hK).mp (Gh u (by omega) (by omega))).2.1
    rcases Nat.lt_trichotomy i n with hi | h_in | hi
    · obtain ⟨c, hc⟩ := T.nfOne i u y i1 (by omega) ((old i (by omega)).symm.trans hN)
        ((old u (by omega)).symm.trans hK) ((old (i + 1) (by omega)).symm.trans hF)
      exact ⟨c, (old y (by omega)).trans hc⟩
    · -- `i = n`, `h (n + 1) = g a = F u`
      subst i
      rw [hAt] at hF
      have hu_lt_a : u < a := ((law_F hF).mp (G a (by omega) (by omega))).2.1
      have hNn : g n = .N u := (old n le_rfl).symm.trans hN
      have hKu : g u = .K y := (old u (by omega)).symm.trans hK
      rcases (show a = n ∨ a < n by omega) with rfl | han
      · rw [hF] at hNn; cases hNn
      · obtain ⟨c, hc⟩ := hJpOne_a n han le_rfl (by rw [pt_N hNn]; omega) u y hNn hKu
        exact ⟨c, (old y (by omega)).trans hc⟩
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      rw [C.new i0 (by omega) (by omega)] at hN
      obtain ⟨u0, hu0, hsu⟩ := up_eq_N_iff.mp hN
      rw [show i0 + d + 1 = i0 + 1 + d by omega, C.new (i0 + 1) (by omega) (by omega)] at hF
      obtain ⟨u1, hu1, hsu1⟩ := up_eq_F_iff.mp hF
      have hu_eq : u1 = u0 := by
        by_cases h0 : a ≤ u0 <;> by_cases h1 : a ≤ u1
        · rw [up_ge h0] at hsu; rw [up_ge h1] at hsu1; omega
        · rw [up_ge h0] at hsu; rw [up_lt (by omega)] at hsu1; omega
        · rw [up_lt (by omega)] at hsu; rw [up_ge h1] at hsu1; omega
        · rw [up_lt (by omega)] at hsu; rw [up_lt (by omega)] at hsu1; omega
      subst hu_eq
      by_cases hua : a ≤ u1
      · rw [up_ge hua] at hsu
        have hu1_lt : u1 < i0 := ((law_N hu0).mp (G i0 (by omega) (by omega))).2.1
        rw [← hsu, C.new u1 hua (by omega)] at hK
        obtain ⟨y0, hy0, hsy⟩ := up_eq_K_iff.mp hK
        have hy0_lt : y0 < u1 := ((law_K hy0).mp (G u1 (by omega) (by omega))).2.1
        obtain ⟨c0, hc0⟩ := T.nfOne i0 u1 y0 (by omega) (by omega) hu0 hy0 hu1
        by_cases hya : a ≤ y0
        · rw [up_ge hya] at hsy
          exact ⟨Shape.up a d c0, by rw [← hsy, C.new y0 hya (by omega), hc0]; rfl⟩
        · rw [up_lt (by omega)] at hsy
          exact ⟨c0, by rw [← hsy, old y0 (by omega)]; exact hc0⟩
      · push Not at hua
        rw [up_lt hua] at hsu; subst hsu
        have hKu1 : g u1 = .K y := (old u1 (by omega)).symm.trans hK
        obtain ⟨c, hc⟩ := T.nfOne i0 u1 y (by omega) (by omega) hu0 hKu1 hu1
        exact ⟨c, (old y (by omega)).trans hc⟩
  · -- `noNSK`
    intro i u y t i1 im hN hK hS
    have hu_lt : u < i := ((law_N hN).mp (Gh i i1 (by omega))).2.1
    rcases Nat.lt_trichotomy i n with hi | h_in | hi
    · exact T.noNSK i u y t i1 (by omega) ((old i (by omega)).symm.trans hN)
        ((old u (by omega)).symm.trans hK) ((old (i + 1) (by omega)).symm.trans hS)
    · -- `i = n`, `h (n + 1) = g a = S t u`
      subst i
      rw [hAt] at hS
      have hNn : g n = .N u := (old n le_rfl).symm.trans hN
      have ht_lt : t < u := ((law_S hS).mp (G a (by omega) (by omega))).2.1
      have hu_lt_a : u < a := ((law_S hS).mp (G a (by omega) (by omega))).2.2.1
      rcases (show a = n ∨ a < n by omega) with rfl | han
      · rw [hS] at hNn; cases hNn
      · rcases Wj n han le_rfl with w | ⟨⟨u', _, hN', _, hHh⟩, _⟩ | w
        · rw [pt_N hNn] at w; omega
        · rw [hNn] at hN'; cases hN'
          cases hHh with
          | F hF => rw [hS] at hF; cases hF
          | S hS' _ => rw [hS] at hS'; cases hS'; omega
        · rw [hS] at w; rw [hNn] at w; cases w
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      rw [C.new i0 (by omega) (by omega)] at hN
      obtain ⟨u0, hu0, hsu⟩ := up_eq_N_iff.mp hN
      rw [show i0 + d + 1 = i0 + 1 + d by omega, C.new (i0 + 1) (by omega) (by omega)] at hS
      obtain ⟨t0, u1, hS0, _, hsu1⟩ := up_eq_S_iff.mp hS
      have hu_eq : u1 = u0 := by
        by_cases h0 : a ≤ u0 <;> by_cases h1 : a ≤ u1
        · rw [up_ge h0] at hsu; rw [up_ge h1] at hsu1; omega
        · rw [up_ge h0] at hsu; rw [up_lt (by omega)] at hsu1; omega
        · rw [up_lt (by omega)] at hsu; rw [up_ge h1] at hsu1; omega
        · rw [up_lt (by omega)] at hsu; rw [up_lt (by omega)] at hsu1; omega
      subst hu_eq
      by_cases hua : a ≤ u1
      · rw [up_ge hua] at hsu
        have hu1_lt : u1 < i0 := ((law_N hu0).mp (G i0 (by omega) (by omega))).2.1
        rw [← hsu, C.new u1 hua (by omega)] at hK
        obtain ⟨y0, hy0, _⟩ := up_eq_K_iff.mp hK
        exact T.noNSK i0 u1 y0 t0 (by omega) (by omega) hu0 hy0 hS0
      · push Not at hua
        rw [up_lt hua] at hsu; subst hsu
        exact T.noNSK i0 u1 y t0 (by omega) (by omega) hu0 ((old u1 (by omega)).symm.trans hK) hS0
  · -- `kfRun`
    intro b st' b1 bm hF hKV
    rcases hKV with hK | ⟨h2, hV⟩
    swap; · exact absurd hV (hNoV_h (b + 2) (by omega) h2)
    rcases Nat.lt_trichotomy b n with hb | rfl | hb
    · obtain ⟨p, hp, hR⟩ := T.kfRun b st' b1 (by omega) ((old b (by omega)).symm.trans hF)
        (.inl ((old (b + 1) (by omega)).symm.trans hK))
      exact ⟨p, hp, fun j hj => ⟨(old _ (by omega)).trans (hR j hj).1, (old _ (by omega)).trans (hR j hj).2⟩⟩
    · rw [hAt] at hK
      have := ((law_K hK).mp (G a (by omega) (by omega))).2.1; omega
    · rcases (show b = n + 1 ∨ n + 1 < b by omega) with rfl | hb2
      · rw [hAt] at hF
        have ha1_le : a + 1 ≤ n := by omega
        rw [show n + 1 + 1 = a + 1 + d by omega, C.new (a + 1) (by omega) (by omega)] at hK
        obtain ⟨b1', hb1', hsb1⟩ := up_eq_K_iff.mp hK
        have hb1_eq : b1' = a := by
          by_cases h0 : a ≤ b1'
          · rw [up_ge h0] at hsb1; omega
          · rw [up_lt (by omega)] at hsb1; omega
        subst b1'
        obtain ⟨p_g, hp_g, _⟩ := hRun_a st' hF ha1_le hb1'
        obtain ⟨p, hp, hR⟩ := hRun_h st' ((old a (by omega)).trans hF) (by omega) ((old (a + 1) ha1_le).trans hb1')
        exact ⟨p_g + 1, by omega, fun j hj => hR j (by omega)⟩
      · obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + d := ⟨b - d, by omega⟩
        rw [C.new b0 (by omega) (by omega)] at hF
        obtain ⟨st0, hst0, hsst⟩ := up_eq_F_iff.mp hF
        rw [show b0 + d + 1 = b0 + 1 + d by omega, C.new (b0 + 1) (by omega) (by omega)] at hK
        obtain ⟨b1', hb1', hsb1⟩ := up_eq_K_iff.mp hK
        have hb1_eq : b1' = b0 := by
          by_cases h0 : a ≤ b1'
          · rw [up_ge h0] at hsb1; omega
          · rw [up_lt (by omega)] at hsb1; omega
        subst b1'
        obtain ⟨p0, hp0, hR0⟩ := T.kfRun b0 st0 (by omega) (by omega) hst0 (.inl hb1')
        by_cases hsta : a ≤ st0
        · rw [up_ge hsta] at hsst
          refine ⟨p0, by omega, fun j hj => ?_⟩
          have h1 := C.new (st0 + 1 + 2 * j) (by omega) (by omega)
          have h2 := C.new (st0 + 2 + 2 * j) (by omega) (by omega)
          rw [show st' + 1 + 2 * j = (st0 + 1 + 2 * j) + d by omega,
            show st' + 2 + 2 * j = (st0 + 2 + 2 * j) + d by omega, h1, h2, (hR0 j hj).1, (hR0 j hj).2]
          simp [Kd.up, up_ge hsta, up_ge (show a ≤ st0 + 1 + 2 * j by omega), hsst]
        · push Not at hsta
          rw [up_lt hsta] at hsst; subst hsst
          have hga_F : g a = .F st0 := by
            rcases Wj b0 (by omega) (by omega) with w | ⟨⟨_, _, hN', _, _⟩, _⟩ | w
            · rw [pt_F hst0] at w; omega
            · rw [hst0] at hN'; cases hN'
            · exact w.symm.trans hst0
          -- Since `st0 < a < b0` and `g a = F st0` inside `RunL g st0 p0`, `a = st0 + 1 + 2 * j` so `g (a + 1) = K a`!
          have hKa : g (a + 1) = .K a := by
            rcases Nat.even_or_odd (a - st0) with ⟨u, hu⟩ | ⟨u, hu⟩
            · obtain ⟨j, rfl⟩ : ∃ j, u = j + 1 := ⟨u - 1, by omega⟩
              have := (hR0 j (by omega)).2
              rw [show st0 + 2 + 2 * j = a by omega, hga_F] at this; cases this
            · have := (hR0 u (by omega)).2
              rwa [show st0 + 2 + 2 * u = a + 1 by omega, show st0 + 1 + 2 * u = a by omega] at this
          obtain ⟨p_a, hp_a, _⟩ := T.kfRun a st0 (by omega) (by omega) hga_F (.inl hKa)
          obtain ⟨p_g, hp_g, _⟩ := hRun_a st0 hga_F (by omega) hKa
          obtain ⟨p, hp, hR⟩ := hRun_h st0 ((old a (by omega)).trans hga_F) (by omega) ((old (a + 1) (by omega)).trans hKa)
          exact ⟨p0 + (p_g + 1 - p_a), by omega, fun j hj => hR j (by omega)⟩
  · -- `kfNoS`
    intro b st' i t b1 hbi him hF hK hS
    rcases le_or_gt i n with hin | hin
    · exact T.kfNoS b st' i t b1 hbi hin ((old b (by omega)).symm.trans hF)
        ((old (b + 1) (by omega)).symm.trans hK) ((old i hin).symm.trans hS)
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      rw [C.new i0 (by omega) (by omega)] at hS
      obtain ⟨t0, b0, hS0, _, hsb0⟩ := up_eq_S_iff.mp hS
      by_cases hba : a ≤ b0
      · rw [up_ge hba] at hsb0; subst hsb0
        rw [C.new b0 hba (by omega)] at hF; obtain ⟨st0, hst0, _⟩ := up_eq_F_iff.mp hF
        rw [show b0 + d + 1 = b0 + 1 + d by omega, C.new (b0 + 1) (by omega) (by omega)] at hK
        obtain ⟨b1', hb1', hsb1⟩ := up_eq_K_iff.mp hK
        have hb1_eq : b1' = b0 := by
          by_cases h0 : a ≤ b1'
          · rw [up_ge h0] at hsb1; omega
          · rw [up_lt (by omega)] at hsb1; omega
        subst b1'
        exact T.kfNoS b0 st0 i0 t0 (by omega) (by omega) (by omega) hst0 hb1' hS0
      · push Not at hba
        rw [up_lt hba] at hsb0; subst hsb0
        have hKb0 : g (b0 + 1) = .K b0 := (old (b0 + 1) (by omega)).symm.trans hK
        have hi0_ne : i0 ≠ b0 + 1 := fun heq => by rw [heq, hKb0] at hS0; cases hS0
        exact T.kfNoS b0 st' i0 t0 b1 (by omega) (by omega) ((old b0 (by omega)).symm.trans hF)
          hKb0 hS0
  · -- `kfNoFarN`
    intro b st' i b1 hbi him hF hK hNi
    rcases le_or_gt i n with hin | hin
    · exact T.kfNoFarN b st' i b1 hbi hin ((old b (by omega)).symm.trans hF)
        ((old (b + 1) (by omega)).symm.trans hK) ((old i hin).symm.trans hNi)
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      rw [C.new i0 (by omega) (by omega)] at hNi
      obtain ⟨b0, hb0, hsb0⟩ := up_eq_N_iff.mp hNi
      by_cases hba : a ≤ b0
      · rw [up_ge hba] at hsb0; subst hsb0
        rw [C.new b0 hba (by omega)] at hF; obtain ⟨st0, hst0, _⟩ := up_eq_F_iff.mp hF
        rw [show b0 + d + 1 = b0 + 1 + d by omega, C.new (b0 + 1) (by omega) (by omega)] at hK
        obtain ⟨b1', hb1', hsb1⟩ := up_eq_K_iff.mp hK
        have hb1_eq : b1' = b0 := by
          by_cases h0 : a ≤ b1'
          · rw [up_ge h0] at hsb1; omega
          · rw [up_lt (by omega)] at hsb1; omega
        subst b1'
        exact T.kfNoFarN b0 st0 i0 (by omega) (by omega) (by omega) hst0 hb1' hb0
      · push Not at hba
        rw [up_lt hba] at hsb0; subst hsb0
        have hFb0 : g b0 = .F st' := (old b0 (by omega)).symm.trans hF
        rcases (show i0 = a ∨ a < i0 by omega) with rfl | hi0_gt
        · exact absurd hb0 (hNoN_a b0)
        · rcases Wj i0 hi0_gt (by omega) with w | ⟨⟨_, _, hN', hKb, _⟩, _⟩ | w
          · rw [pt_N hb0] at w; omega
          · rw [hb0] at hN'; cases hN'; rw [hFb0] at hKb; cases hKb
          · exact absurd (w.symm.trans hb0) (hNoN_a b0)
  · -- `noNN`
    intro i u v i1 him hNu hNv
    have hu_lt : u < i := ((law_N hNu).mp (Gh i i1 (by omega))).2.1
    rcases le_or_gt i n with hin | hin
    · exact T.noNN i u v i1 hin ((old i hin).symm.trans hNu) ((old u (by omega)).symm.trans hNv)
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + d := ⟨i - d, by omega⟩
      rw [C.new i0 (by omega) (by omega)] at hNu
      obtain ⟨u0, hu0, hsu0⟩ := up_eq_N_iff.mp hNu
      by_cases hua : a ≤ u0
      · rw [up_ge hua] at hsu0; subst hsu0
        rw [C.new u0 hua (by omega)] at hNv
        obtain ⟨v0, hv0, _⟩ := up_eq_N_iff.mp hNv
        exact T.noNN i0 u0 v0 (by omega) (by omega) hu0 hv0
      · push Not at hua
        rw [up_lt hua] at hsu0; subst hsu0
        exact T.noNN i0 u0 v (by omega) (by omega) hu0 ((old u0 (by omega)).symm.trans hNv)

theorem round_ex5 {g : ℕ → Kd} {n a : ℕ}
    (T : Ex5 g n) (hNoV_n : g n ≠ .V) (hNoN_a : ∀ u, g a ≠ .N u)
    (W : Wide g a (n + 1)) (Wj : JW5 g a n) (p : 3 ≤ a) (l : a < n + 1)
    (hJpOne_a : ∀ r, a < r → r ≤ n → ¬ a ≤ pt g r → ∀ u y, g r = .N u → g u = .K y → ∃ c, g y = .N c)
    (hRun_a : ∀ st0, g a = .F st0 → a + 1 ≤ n → g (a + 1) = .K a →
      ∃ p, n = st0 + 2 * (p + 1) ∧ RunL g st0 (p + 1)) :
    ∃ h m, Estep a (tape g n) = some (tape h m) ∧ Ex5 h m ∧ h m ≠ .V ∧ Wide h a (m + 1) ∧ JW5 h a m ∧
      a < m + 1 ∧ (∀ i ≤ n, h i = g i) ∧ n < m ∧ h (n + 1) = g a ∧
      (∀ r, a < r → r ≤ m → ¬ a ≤ pt h r → ∀ u y, h r = .N u → h u = .K y → ∃ c, h y = .N c) ∧
      (∀ st0, h a = .F st0 → a + 1 ≤ m → h (a + 1) = .K a →
        ∃ p, m = st0 + 2 * (p + 1) ∧ RunL h st0 (p + 1)) := by
  have G := T.lw5.good
  let h : ℕ → Kd := fun i => if i < n + 1 then g i else (g (i - (n + 1 - a))).up a (n + 1 - a)
  have C : Round g h a (n + 1) (n + 1 - a) := ⟨p, l, by omega, fun i c => if_pos c, fun i u v => by
    show (if _ then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel], W⟩
  have hLW5 : Lw5 h (n + (n + 1 - a)) :=
    ⟨by simpa [Nat.add_right_comm] using open_good G C, (T.lw5.jl5.round G C Wj).1⟩
  have hEx := T.round hNoV_n hNoN_a C Wj hLW5 hJpOne_a hRun_a
  obtain ⟨h', m', e', _, _, _, _, ho', _, _⟩ := round_lw5 T.lw5 W Wj p l
  have hEst : Estep a (tape g n) = some (tape h (n + (n + 1 - a))) := by
    have split : tape g n = tape g (a - 1) ++ (List.range (n + 1 - a)).map fun i => row g (a + i) := by
      conv_lhs => rw [show n = (a - 1) + (n + 1 - a) by omega]
      unfold tape
      rw [List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp]; rw [show a - 1 + i + 1 = a + i by omega]
    unfold Estep
    rw [tape_length]
    conv_lhs => rw [split]
    rw [copied_snoc (blk' := (List.range (n + 1 - a)).map fun i => row h (a + i + (n + 1 - a)))
      (by rw [tape_length]; omega) (by simp; omega) (by omega), ← split]
    · congr 1
      rw [← tape_old G (fun i l => C.old i (by omega))]
      unfold tape
      rw [List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp]; rw [show a + i + (n + 1 - a) = n + i + 1 by omega]
    · refine optMap_map _ _ _ _ fun i m => ?_
      have := List.mem_range.mp m
      show Option.map _ _ = _
      have e : n + 1 = a + (n + 1 - a) := by omega
      have := ap_shift (a := a) (d := n + 1 - a) (by omega) (s := (row g (a + i)).1) fun x m => by
        have := row_le G (by omega) (by omega) x m; omega
      rw [← e] at this
      rw [this, Option.map_some, ← open_row G C (by omega) (by omega)]
      rfl
  exact ⟨h, n + (n + 1 - a), hEst, hEx.1, hEx.2.1,
    by simpa [Nat.add_right_comm] using round_wide G C, (T.lw5.jl5.round G C Wj).2,
    by omega, fun i hi => C.old i (by omega), by omega, by
      have := round_same G C (m := a) rfl le_rfl l
      rwa [show a + (n + 1 - a) = n + 1 by omega] at this,
    hEx.2.2.1, hEx.2.2.2⟩

theorem rounds_ex5 : ∀ (k : ℕ) {g : ℕ → Kd} {n : ℕ},
    Ex5 g n → g n ≠ .V → (∀ u, g a ≠ .N u) → Wide g a (n + 1) → JW5 g a n →
    3 ≤ a → a < n + 1 →
    (∀ r, a < r → r ≤ n → ¬ a ≤ pt g r → ∀ u y, g r = .N u → g u = .K y → ∃ c, g y = .N c) →
    (∀ st0, g a = .F st0 → a + 1 ≤ n → g (a + 1) = .K a →
      ∃ p, n = st0 + 2 * (p + 1) ∧ RunL g st0 (p + 1)) →
    ∀ {Q}, Eiter a k (tape g n) = some Q →
    ∃ h m, Q = tape h m ∧ Ex5 h m ∧ (∀ i ≤ n, h i = g i) ∧ (m = n ∨ n < m ∧ h (n + 1) = g a)
  | 0, _, _, T, _, _, _, _, _, _, _, _, _, e => by
      obtain rfl := Option.some.inj e; exact ⟨_, _, rfl, T, fun _ _ => rfl, .inl rfl⟩
  | k + 1, _, _, T, hNoV, hNoN, W, Wj, p, l, hJp, hRun, _, e => by
      obtain ⟨h, m, e1, T', hNoV', W', Wj', l', o, nm, w, hJp', hRun'⟩ :=
        round_ex5 T hNoV hNoN W Wj p l hJp hRun
      rw [Eiter, e1, Option.bind_some] at e
      obtain ⟨h', m', e2, T2, o2, H⟩ :=
        rounds_ex5 k T' hNoV' (fun u hu => hNoN u ((o a (by omega)).symm.trans hu)) W' Wj' p l' hJp' hRun' e
      refine ⟨h', m', e2, T2, fun i hi => (o2 i (by omega)).trans (o i hi),
        .inr ⟨by omega, (o2 _ (by omega)).trans w⟩⟩

theorem Top.not_N_K {g : ℕ → Kd} {n r t u y : ℕ} (G : Good g (n + 1))
    (hr1 : 1 ≤ r) (hrn : r ≤ n) (hT : Top g r t) (hN : g r = .N u) (hK : g u = .K y) : False := by
  cases hT with
  | here hF => rw [hN] at hF; cases hF
  | step hlink hT' =>
    rw [hN] at hlink; simp [link] at hlink; subst hlink
    cases hT' with
    | here hF => rw [hK] at hF; cases hF
    | step hlink' _ => rw [hK] at hlink'; simp [link] at hlink'

#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4.cone_lw5
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4.inCh_dp5_good
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4.lx5_dropLast
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4.lx5_samePt_lower
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4.lx5_N_rounds
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4.Ex5.cop
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4.Ex5.round
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4.round_ex5
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4.rounds_ex5

end LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV4
