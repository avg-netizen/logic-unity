import LogicUnity.CrossRepo.RoadIblpRungs

/-! The covering of a tape by a diagram, and Lemma 7 of `iblp-trial/HAND.md` as a whole: if the bare
copies are covered, with ladders, then so are the completed ones (`cover_scan`).
Condition (Q) of the hand proof is not needed: the last point but one of a row lies in a pair, so by (W)
its image is on the way.  With it Lemma 1 there (copies keep ways) is not needed either. -/
namespace LogicUnity.CrossRepo.RoadIblpCover

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs

def Med (r : DRow) : Prop := 2 ≤ r.step ∧ r.pts.card = 2 * r.step

/-- step 1, or at least two sources -/
def Plump (r : DRow) : Prop := r.step = 1 ∨ r.step + 2 ≤ r.pts.card

/-- the images of the pairs of row v of T with target below v -/
def Low (φ : ℕ → ℕ) (T : Diagram) (v x y : ℕ) : Prop :=
  ∃ x' y', Pair (row T v) x' y' ∧ y' < v ∧ x = φ x' ∧ y = φ y'

structure RowOK (φ : ℕ → ℕ) (T X : Diagram) (v : ℕ) : Prop where
  first : ∀ m, First (row T v) m → First (row X (φ v)) (φ m)
  pair : ∀ x y, Pair (row T v) x y → Pair (row X (φ v)) (φ x) (φ y)
  lad : Med (row T v) → ∀ m, First (row T v) m → ∃ S, Ladder X (Low φ T v) (φ m) (φ (Row.pivot (row T v)))
    (φ (Row.lim (row T v))) (φ v) (φ (v + 1)) S

/-- T is covered by X, with ladders -/
structure Cov (φ : ℕ → ℕ) (T X : Diagram) : Prop where
  mono : StrictMono φ
  zero : φ 0 = 0
  one : φ 1 = 1
  last : φ (T.length + 1) ≤ X.length + 1
  rows : ∀ v, 0 < v → v ≤ T.length → RowOK φ T X v

theorem Ladder.congr {X X' : Diagram} {Q Q' : ℕ → ℕ → Prop} {m e a lo hi : ℕ} {S : Finset ℕ}
    (L : Ladder X Q m e a lo hi S) (h : ∀ v, lo ≤ v → v < hi → row X' v = row X v)
    (q : ∀ x y, Q' x y → Q x y) : Ladder X' Q' m e a lo hi S := by
  have r : ∀ R ∈ S, row X' R = row X R := fun R hR => h R (L.bd R hR).1 (L.bd R hR).2
  refine ⟨L.lo_mem, L.bd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR; rw [r R hR]; exact L.first R hR
  · intro R hR x y k; rw [r R hR]; exact L.old R hR x y (q x y k)
  · intro G hG R hR l; rw [r R hR, r G hG]; exact L.own G hG R hR l
  · intro G hG R hR l; rw [r R hR]; exact L.star G hG R hR l
  · rw [r lo L.lo_mem]; exact L.start
  · intro R hR; rw [r R hR]; exact L.two R hR
  · intro R hR
    rw [r R hR]
    rcases L.next R hR with h | ⟨h1, R', hR', h2, h3, h4⟩
    · exact .inl h
    · exact .inr ⟨h1, R', hR', h2, h3, by rw [r R' hR']; exact h4⟩

/-- `RowOK` only looks at places up to v+1, and at the rows of the block -/
theorem RowOK.congr {φ φ' : ℕ → ℕ} {T T' X X' : Diagram} {v : ℕ} (h : RowOK φ T X v)
    (sh : Form (row T v) v) (e : ∀ x ≤ v + 1, φ' x = φ x) (t : row T' v = row T v) (m : φ v < φ (v + 1))
    (x : ∀ w, φ v ≤ w → w < φ (v + 1) → row X' w = row X w) : RowOK φ' T' X' v := by
  have le : ∀ y ∈ (row T v).pts, φ' y = φ y := fun y hy => e y (by have := sh.top.2 y hy; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro m' hm; rw [t] at hm
    rw [e v (by omega), le _ hm.1, x _ le_rfl m]; exact h.first m' hm
  · intro a b p; rw [t] at p
    rw [e v (by omega), le _ p.1, le _ p.2.1, x _ le_rfl m]; exact h.pair a b p
  · intro md m' hm; rw [t] at hm md
    obtain ⟨S, L⟩ := h.lad md m' hm
    refine ⟨S, ?_⟩
    rw [t, le _ hm.1, le _ sh.pivot.1, le _ sh.lim.1, e v (by omega), e (v + 1) le_rfl]
    refine Ladder.congr L x ?_
    rintro a b ⟨x', y', p, l, rfl, rfl⟩
    rw [t] at p
    exact ⟨x', y', p, l, le _ p.1, le _ p.2.1⟩

/-- continue a map by L on N, …, N+K and by E from N+K+1 on -/
theorem extend {φ : ℕ → ℕ} (m : StrictMono φ) {N K E : ℕ} {L : ℕ → ℕ} (l0 : L 0 = φ N)
    (lm : ∀ i j, i < j → j ≤ K → L i < L j) (le : L K < E) :
    ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ (∀ x ≤ N, φ' x = φ x) ∧ (∀ j ≤ K, φ' (N + j) = L j) ∧ φ' (N + K + 1) = E := by
  let φ' : ℕ → ℕ := fun x => if x ≤ N then φ x else if x ≤ N + K then L (x - N) else E + (x - (N + K + 1))
  have a1 : ∀ x ≤ N, φ' x = φ x := fun x h => if_pos h
  have a2 : ∀ j ≤ K, φ' (N + j) = L j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with e | p
    · subst e; rw [l0]; exact a1 N le_rfl
    · simp only [φ']; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  have a3 : ∀ x, N + K < x → φ' x = E + (x - (N + K + 1)) := by
    intro x h; simp only [φ']; rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨φ', strictMono_nat_of_lt_succ fun x => ?_, a1, a2, by rw [a3 _ (by omega)]; omega⟩
  rcases lt_trichotomy x N with h | h | h
  · rw [a1 x h.le, a1 (x + 1) h]; exact m (Nat.lt_succ_self x)
  · subst h
    rcases Nat.eq_zero_or_pos K with e | p
    · subst e; rw [a1 _ le_rfl, a3 _ (by omega), ← l0]; omega
    · rw [a1 _ le_rfl, a2 1 p, ← l0]; exact lm 0 1 (by omega) p
  · by_cases k : x + 1 ≤ N + K
    · have := a2 (x - N) (by omega); rw [show N + (x - N) = x by omega] at this
      have h2 := a2 (x + 1 - N) (by omega); rw [show N + (x + 1 - N) = x + 1 by omega] at h2
      rw [this, h2]; exact lm _ _ (by omega) (by omega)
    · by_cases k' : x ≤ N + K
      · have := a2 (x - N) (by omega); rw [show N + (x - N) = x by omega] at this
        rw [this, a3 _ (by omega), show x - N = K by omega]; omega
      · rw [a3 _ (by omega), a3 _ (by omega)]; omega

section
variable {n : ℕ} {B Z : Diagram} {ψ : ℕ → ℕ} {U : ℕ → Finset ℕ} {rec : ℕ → ℕ → Finset ℕ}

/-- the first row of the family keeps pairs and the first point, for every row of the scan -/
theorem _root_.LogicUnity.CrossRepo.RoadIblpRungs.Comp.keep (C : Comp native n B Z ψ U rec) (tz : Tops Z) {v : ℕ} (a : n ≤ v) (b : v ≤ B.length)
    (sh : Shape (row B v) v) :
    (∀ x y, Pair (row B v) x y → Pair (row Z (ψ v)) (ψ x) (ψ y)) ∧
    (∀ m, First (row B v) m → First (row Z (ψ v)) (ψ m)) := by
  have r0 := C.rows' v a b 0 (Nat.zero_le _)
  rw [Nat.add_zero] at r0
  rw [r0]
  by_cases two : 2 ≤ (row B v).step
  · have s := (C.site tz a b sh.toForm two (sh.notLong two) (C.nat v a b)).1
    have f := C.fits' a b sh.toForm two (sh.notLong two)
    exact ⟨fun x y p => s.old_pair (Nat.zero_le _) (markC_pair f (mapR_pair C.mono p)),
      fun m h => s.member_first (markC_first f (mapR_first C.mono h)) 0⟩
  · have one : (row B v).step = 1 := by have := sh.pos; omega
    have mk : (mapR ψ (row B v)).marks = ∅ := by
      rcases C.fits v a b with e | f
      · exact e
      · rw [eq_empty_iff_forall_notMem]; intro b hb
        obtain ⟨c0, d, p, _⟩ := f.mark b hb
        have h1 := cnt_lt_card p.1; have h2 := p.2.2; have h3 := f.notLong
        have h4 : (mapR ψ (row B v)).step = 1 := one
        omega
    have eb : C.base v = mapR ψ (row B v) := markC_none mk _
    have eu : U v = ∅ := by
      rw [C.nat v a b]; exact if_pos (.inl (by change (C.base v).step = 1; rw [eb]; exact one))
    rw [eu, member_empty, eb]
    exact ⟨fun x y p => mapR_pair C.mono p, fun m h => mapR_first C.mono h⟩
end

theorem father_pair {r : DRow} {v : ℕ} (sh : Form r v) (pl : Plump r) :
    ∃ x y, Pair r x y ∧ (Row.father r = x ∨ Row.father r = y) := by
  obtain ⟨q, hq, cq⟩ := exists_cnt (A := r.pts) (k := 1) (by have := sh.len; have := sh.pos; omega)
  have e : Row.father r = q := nth_eq hq cq
  rcases pl with one | two
  · exact ⟨q, v, ⟨hq, sh.top.1, by rw [cq, cnt_top sh.top.2, one]⟩, .inl e⟩
  · obtain ⟨w, hw, cw⟩ := exists_cnt (A := r.pts) (k := 1 + r.step) (by omega)
    exact ⟨w, q, ⟨hw, hq, by omega⟩, .inr e⟩

theorem place_lt_inv {T : Finset ℕ} {x y : ℕ} (h : (T.filter (· < x)).card < (T.filter (· < y)).card) : x < y := by
  by_contra b
  have : (T.filter (· < y)).card ≤ (T.filter (· < x)).card :=
    card_le_card fun w hw => by rw [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩
  omega

section
variable {nA nB : ℕ} {A A' B Z : Diagram} {ψA ψB : ℕ → ℕ} {UA UB : ℕ → Finset ℕ} {recA recB : ℕ → ℕ → Finset ℕ}
  {φ : ℕ → ℕ}

/-- **Lemma 7.** -/
theorem cover_scan (CA : Comp nativeT nA A A' ψA UA recA) (CB : Comp native nB B Z ψB UB recB)
    (cov : Cov φ A B) (hn : φ nA = nB) (mkA : ∀ v, (row A v).marks = ∅)
    (shA : ∀ v, 0 < v → v ≤ A.length → Form (row A v) v) (shB : ∀ v, 0 < v → v ≤ B.length → Shape (row B v) v)
    (shA' : ∀ v, 0 < v → v ≤ A'.length → Form (row A' v) v) (shZ : ∀ v, 0 < v → v ≤ Z.length → Shape (row Z v) v)
    (plA' : ∀ v, 0 < v → v ≤ A'.length → Plump (row A' v)) (wz : Ways Z) :
    ∃ φ', Cov φ' A' Z ∧ (∀ u ≤ A.length + 1, φ' (ψA u) = ψB (φ u)) := by
  have tA : Tops A' := fun v a b => (shA' v a b).top
  have tz : Tops Z := fun v a b => (shZ v a b).top
  have low : ∀ u, nA ≤ u → u ≤ A.length + 1 → ∃ φ', StrictMono φ' ∧ (∀ x ≤ u, φ' (ψA x) = ψB (φ x)) ∧
      ∀ w, 0 < w → w < ψA u → RowOK φ' A' Z w := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      intro _
      refine ⟨φ, cov.mono, fun x h => ?_, fun w w0 wl => ?_⟩
      · rw [CA.fix x h, CB.fix _ (by rw [← hn]; exact cov.mono.monotone h)]
      · rw [CA.fix _ le_rfl] at wl
        have wA : w ≤ A.length := by have := CA.room; omega
        refine (cov.rows w w0 wA).congr (shA w w0 wA) (fun _ _ => rfl) (CA.old w wl) (cov.mono (Nat.lt_succ_self w)) ?_
        intro y _ h
        exact CB.old y (by have := cov.mono.monotone (show w + 1 ≤ nA from wl); omega)
    | succ v nv ih =>
      intro hv
      have vA : v ≤ A.length := by omega
      obtain ⟨φ', m', anc, ok⟩ := ih (by omega)
      have v0 : 0 < v := by have := CA.pos; omega
      have shr := shA v v0 vA
      have Rv := cov.rows v v0 vA
      have nR : nB ≤ φ v := by rw [← hn]; exact cov.mono.monotone nv
      have Rn : φ (v + 1) ≤ B.length + 1 := (cov.mono.monotone (show v + 1 ≤ A.length + 1 by omega)).trans cov.last
      have Rl : φ v ≤ B.length := by have := cov.mono (Nat.lt_succ_self v); simp only [Nat.succ_eq_add_one] at this; omega
      have R0 : 0 < φ v := by have := CB.pos; omega
      have ancN : φ' (ψA v) = ψB (φ v) := anc v le_rfl
      have Alt : ψA (v + 1) = ψA v + (UA v).card + 1 := CA.succ v nv vA
      have ptr : ∀ x ∈ (row A v).pts, φ' (ψA x) = ψB (φ x) := fun x hx => anc x (shr.top.2 x hx)
      have eb : CA.base v = mapR ψA (row A v) := markC_none (by change (row A v).marks.image _ = _; rw [mkA]; rfl) _
      have inA : ∀ j ≤ (UA v).card, 0 < ψA v + j ∧ ψA v + j ≤ A'.length := fun j hj => CA.inZ nv vA hj
      -- enough: the new rows, for a suitable choice of partners
      suffices H : ∃ L : ℕ → ℕ, L 0 = ψB (φ v) ∧ (∀ i j, i < j → j ≤ (UA v).card → L i < L j) ∧
          L (UA v).card < ψB (φ (v + 1)) ∧
          ∀ ψ : ℕ → ℕ, (∀ x ≤ ψA v, ψ x = φ' x) → (∀ j ≤ (UA v).card, ψ (ψA v + j) = L j) →
            ψ (ψA v + (UA v).card + 1) = ψB (φ (v + 1)) → ∀ j ≤ (UA v).card, RowOK ψ A' Z (ψA v + j) by
        obtain ⟨L, l0, lm, le, H⟩ := H
        obtain ⟨ψ, mψ, h1, h2, h3⟩ := extend m' (N := ψA v) (l0.trans ancN.symm) lm le
        refine ⟨ψ, mψ, fun x hx => ?_, fun w w0 wl => ?_⟩
        · rcases Nat.eq_or_lt_of_le hx with e | l
          · subst e; rw [Alt, h3]
          · rw [h1 _ (CA.mono.monotone (show x ≤ v by omega))]; exact anc x (by omega)
        · by_cases k : w < ψA v
          · have wA : w ≤ A'.length := by have := (inA 0 (Nat.zero_le _)).2; omega
            exact (ok w w0 k).congr (shA' w w0 wA) (fun x hx => h1 x (by omega)) rfl (m' (Nat.lt_succ_self w)) (fun _ _ _ => rfl)
          · have := H ψ h1 h2 h3 (w - ψA v) (by omega)
            rwa [show ψA v + (w - ψA v) = w by omega] at this
      by_cases md : Med (row A v)
      swap
      · -- T does nothing at this row
        have eu : UA v = ∅ := by
          rw [CA.nat v nv vA]
          change nativeT A' (CA.base v) = ∅
          rw [eb]; unfold nativeT; split
          · next h =>
            rw [mapR_card CA.mono] at h
            have h' : (row A v).pts.card = 2 * (row A v).step := h
            refine if_pos (.inl ?_)
            change (row A v).step = 1
            by_contra k; exact md ⟨by have := shr.pos; omega, h'⟩
          · rfl
        have kp := CB.keep tz nR Rl (shB _ R0 Rl)
        rw [eu]
        refine ⟨fun _ => ψB (φ v), rfl, by intro i j h k; simp at k; omega, CB.mono (cov.mono (Nat.lt_succ_self v)), ?_⟩
        intro ψ h1 h2 h3 j hj
        have j0 : j = 0 := by simpa using hj
        subst j0
        have ra : row A' (ψA v + 0) = mapR ψA (row A v) := by
          rw [CA.rows' v nv vA 0 (Nat.zero_le _), eu, member_empty, eb]
        have pt : ∀ x ∈ (row A v).pts, ψ (ψA x) = ψB (φ x) := fun x hx => by
          rw [h1 _ (CA.mono.monotone (shr.top.2 x hx)), ptr x hx]
        refine ⟨fun m hm => ?_, fun x y p => ?_, fun mm => ?_⟩
        · rw [ra] at hm
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hm.1
          rw [h2 0 (Nat.zero_le _), pt x hx]
          refine kp.2 _ (Rv.first x ⟨hx, fun z hz => ?_⟩)
          exact CA.mono.le_iff_le.mp (hm.2 _ (mem_image_of_mem _ hz))
        · rw [ra] at p
          obtain ⟨x', y', rfl, rfl, p'⟩ := mapR_pair_inv CA.mono p
          rw [h2 0 (Nat.zero_le _), pt _ p'.1, pt _ p'.2.1]
          exact kp.1 _ _ (Rv.pair _ _ p')
        · rw [ra] at mm
          exact absurd ⟨mm.1, by have := mm.2; rwa [mapR_card CA.mono] at this⟩ md
      -- a medium row
      obtain ⟨m0, hm0⟩ := exists_first shr.top.1
      obtain ⟨S, L0⟩ := Rv.lad md m0 hm0
      have LZ := L0.final CB tz shB nR Rn
      have full := L0.final_full CB tz shB nR Rn
      have hiZ : ψB (φ (v + 1)) ≤ Z.length + 1 := by rw [CB.len]; exact CB.mono.monotone Rn
      have loZ : 0 < ψB (φ v) := by have := (CB.inZ nR Rl (Nat.zero_le _)).1; simpa using this
      have ctch := LZ.catch tz shZ wz loZ hiZ full
      set S' := spread ψB UB S with hS'
      have nT : UA v = native A' (CA.base v) := by
        rw [CA.nat v nv vA]; change nativeT A' (CA.base v) = _
        unfold nativeT; rw [if_pos]
        rw [eb, mapR_card CA.mono]; exact md.2
      obtain ⟨sA, mA⟩ := CA.site tA nv vA shr md.1 md.2.le nT
      set p := Row.pivot (row A v) with hp
      set a := Row.lim (row A v) with ha
      have av : a < v := shr.lim_lt md.1
      have pa : p < a := shr.pivot_lim
      -- ways of T go to ways of X
      have tr : ∀ y x, OnWay A' y x → y < ψA v → OnWay Z (φ' y) (φ' x) := by
        intro y x h
        induction h with
        | here y => exact fun _ => .here _
        | @step y x y0 yl _ ih =>
          intro ly
          have sy := shA' y y0 yl
          obtain ⟨c, d, pr, hf⟩ := father_pair sy (plA' y y0 yl)
          have pz := (ok y y0 ly).pair c d pr
          have mem : φ' (Row.father (row A' y)) ∈ (row Z (φ' y)).pts := by
            rcases hf with e | e
            · rw [e]; exact pz.1
            · rw [e]; exact pz.2.1
          have y1 : 0 < φ' y := lt_of_le_of_lt (Nat.zero_le _) (m' y0)
          have y2 : φ' y ≤ Z.length := by
            have := m' ly; rw [ancN] at this
            have := (CB.inZ nR Rl (Nat.zero_le _)).2; omega
          exact (wz _ y1 y2 _ mem).trans (ih (by have := father_lt tA y0 yl; omega))
      -- partners
      have ex : ∀ j, ∃ R t, j ≤ (UA v).card → R ∈ S' ∧ Row.pivot (row Z R) = φ' t ∧ (j = 0 → R = ψB (φ v)) ∧
          ((j = 0 ∧ t = ψA p) ∨ ∃ i, j = i + 1 ∧ t ∈ UA v ∧ ((UA v).filter (· < t)).card = i) := by
        intro j
        rcases j with _ | i
        · exact ⟨ψB (φ v), ψA p, fun _ => ⟨LZ.lo_mem, by rw [LZ.start, anc p (by omega)], fun _ => rfl, .inl ⟨rfl, rfl⟩⟩⟩
        · by_cases h : i + 1 ≤ (UA v).card
          · obtain ⟨t, ht, pl⟩ := exists_place (UA v) (k := i) (by omega)
            have ht' := (mA t).mp ht
            have w := tr _ _ ht'.2.2 (CA.mono av)
            rw [anc a av.le] at w
            obtain ⟨R, hR, e⟩ := ctch (φ' t) w (by rw [← anc a av.le]; exact m' ht'.2.1)
              (by rw [← anc p (by omega)]; exact (m' ht'.1).le)
            exact ⟨R, t, fun _ => ⟨hR, e, fun h => by omega, .inr ⟨i, rfl, ht, pl⟩⟩⟩
          · exact ⟨0, 0, fun k => absurd k h⟩
      choose L t HL using ex
      have LS : ∀ j ≤ (UA v).card, L j ∈ S' := fun j h => (HL j h).1
      have Lm : ∀ i j, i < j → j ≤ (UA v).card → L i < L j := by
        intro i j l hj
        obtain ⟨h1, e1, _, t1⟩ := HL i (by omega)
        obtain ⟨h2, e2, _, t2⟩ := HL j hj
        rw [LZ.pivot_lt h1 h2, e1, e2]
        apply m'
        rcases t2 with ⟨h, _⟩ | ⟨j', rfl, m2, p2⟩
        · omega
        rcases t1 with ⟨_, e⟩ | ⟨i', rfl, m1, p1⟩
        · rw [e]; exact ((mA _).mp m2).1
        · exact place_lt_inv (by rw [p1, p2]; omega)
      have L0' : L 0 = ψB (φ v) := (HL 0 (Nat.zero_le _)).2.2.1 rfl
      refine ⟨L, L0', Lm, (LZ.bd _ (LS _ le_rfl)).2, ?_⟩
      intro ψ h1 h2 h3 j hj
      have pt : ∀ x ∈ (row A v).pts, ψ (ψA x) = ψB (φ x) := fun x hx => by
        rw [h1 _ (CA.mono.monotone (shr.top.2 x hx)), ptr x hx]
      have uN : ∀ x ∈ UA v, x < ψA v := fun x hx => ((mA x).mp hx).2.1.trans (CA.mono av)
      have ra := CA.rows' v nv vA j hj
      have Lle : ∀ i j, i ≤ j → j ≤ (UA v).card → L i ≤ L j := by
        intro i j l hj
        rcases Nat.eq_or_lt_of_le l with e | l
        · rw [e]
        · exact (Lm i j l hj).le
      -- the pairs of every member, in all rows of the ladder from its partner on
      have PR : ∀ i ≤ (UA v).card, ∀ R ∈ S', L i ≤ R → ∀ x y, Pair (member (ψA v) (CA.base v) (UA v) i) x y →
          Pair (row Z R) (ψ x) (ψ y) := by
        intro i hi R hR lR x y q
        rcases sA.targets (by rw [eb, mapR_card CA.mono]; exact md.2) hi q with q | ⟨k, ki, hx, pl, rfl⟩
        · rw [eb] at q
          obtain ⟨x', y', rfl, rfl, q'⟩ := mapR_pair_inv CA.mono q
          rcases Nat.eq_or_lt_of_le (shr.top.2 y' q'.2.1) with e | l
          · subst e
            have : x' = p := cnt_inj q'.1 shr.pivot.1 (by
              rw [q'.2.2, cnt_top shr.top.2, shr.pivot.2]; omega)
            subst this
            have := h2 0 (Nat.zero_le _)
            rw [Nat.add_zero, L0'] at this
            rw [this, pt _ q'.1, ← LZ.start]
            exact LZ.own _ LZ.lo_mem R hR (LZ.bd R hR).1
          · rw [pt _ q'.1, pt _ q'.2.1]
            exact LZ.old R hR _ _ ⟨_, _, ⟨x', y', q', l, rfl, rfl⟩, rfl, rfl⟩
        · obtain ⟨hL, eL, _, tL⟩ := HL (k + 1) (by omega)
          have : t (k + 1) = x := by
            rcases tL with ⟨h, _⟩ | ⟨k', e, m1, p1⟩
            · omega
            · rcases lt_trichotomy (t (k + 1)) x with c | c | c
              · have := place_lt m1 c; omega
              · exact c
              · have := place_lt hx c; omega
          rw [this] at eL
          rw [h2 (k + 1) (by omega), h1 x (uN x hx).le, ← eL]
          exact LZ.own _ hL R hR ((Lle _ _ (by omega) hi).trans lR)
      have fm : First (member (ψA v) (CA.base v) (UA v) j) (ψA m0) :=
        sA.member_first (by rw [eb]; exact mapR_first CA.mono hm0) j
      refine ⟨fun m hm => ?_, fun x y q => ?_, fun mm m hm => ?_⟩
      · rw [ra] at hm
        rw [hm.uniq fm, h2 j hj, pt _ hm0.1]
        exact LZ.first _ (LS j hj)
      · rw [ra] at q; rw [h2 j hj]
        exact PR j hj _ (LS j hj) le_rfl x y q
      · rw [ra] at mm hm
        have jK : j = (UA v).card := by
          by_contra k
          have cm := sA.card_member hj
          have h4 : (CA.base v).pts.card = 2 * (CA.base v).step := by
            rw [eb, mapR_card CA.mono]; exact md.2
          rw [if_pos ⟨h4, k⟩] at cm; have := mm.2; omega
        obtain ⟨hL, eL, _, tL⟩ := HL j hj
        have ep := sA.pivotEq hj tL
        have nx := sA.member_next hj tL (.inl ⟨jK, rfl⟩)
        have el : Row.lim (member (ψA v) (CA.base v) (UA v) j) = ψA a := nth_eq nx.1 nx.2
        have tN : t j ≤ ψA v := by
          rcases tL with ⟨_, e⟩ | ⟨_, _, m1, _⟩
          · rw [e]; exact CA.mono.monotone (by omega)
          · exact (uN _ m1).le
        refine ⟨S'.filter (L j ≤ ·), ?_⟩
        rw [ra, ep, el, hm.uniq fm, h2 j hj, pt _ hm0.1, pt _ shr.lim.1, h1 _ tN,
          show ψA v + j + 1 = ψA v + (UA v).card + 1 by omega, h3]
        refine ⟨mem_filter.mpr ⟨hL, le_rfl⟩, ?_, ?_, ?_, ?_, ?_, eL, ?_, ?_⟩
        · intro R hR; obtain ⟨hR, l⟩ := mem_filter.mp hR; exact ⟨l, (LZ.bd R hR).2⟩
        · intro R hR; exact LZ.first R (mem_filter.mp hR).1
        · rintro R hR x y ⟨x', y', q, _, rfl, rfl⟩
          rw [ra] at q
          exact PR j hj R (mem_filter.mp hR).1 (mem_filter.mp hR).2 _ _ q
        · intro G hG R hR; exact LZ.own G (mem_filter.mp hG).1 R (mem_filter.mp hR).1
        · intro G hG R hR; exact LZ.star G (mem_filter.mp hG).1 R (mem_filter.mp hR).1
        · intro R hR; exact LZ.two R (mem_filter.mp hR).1
        · intro R hR
          obtain ⟨hR, l⟩ := mem_filter.mp hR
          rcases LZ.next R hR with ⟨c1, c2, c3⟩ | ⟨c1, R', hR', c2, c3, c4⟩
          · exact .inl ⟨c1, c2, fun R' h => c3 R' (mem_filter.mp h).1⟩
          · exact .inr ⟨c1, R', mem_filter.mpr ⟨hR', by omega⟩, c2, fun G h => c3 G (mem_filter.mp h).1, c4⟩
  obtain ⟨φ', m', anc, ok⟩ := low (A.length + 1) CA.room le_rfl
  have p1 : 1 ≤ nA := CA.pos
  have q1 : 1 ≤ nB := CB.pos
  refine ⟨φ', ⟨m', ?_, ?_, ?_, fun w w0 wl => ok w w0 (by rw [← CA.len]; omega)⟩, anc⟩
  · have := anc 0 (by omega); rwa [CA.fix 0 (by omega), cov.zero, CB.fix 0 (by omega)] at this
  · have := anc 1 (by omega); rwa [CA.fix 1 p1, cov.one, CB.fix 1 q1] at this
  · rw [CA.len, CB.len, anc _ le_rfl]; exact CB.mono.monotone cov.last
end
end LogicUnity.CrossRepo.RoadIblpCover
