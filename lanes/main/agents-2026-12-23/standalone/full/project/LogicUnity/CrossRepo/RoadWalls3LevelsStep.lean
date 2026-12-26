-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWalls3LevelsStep; 326 of 369 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiInduction
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSectionTarget
import LogicUnity.CrossRepo.RoadWalls3LevelsReal

/-! # RoadWalls3LevelsStep

19 of the 19 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadWalls3Levels:
`wid_lt`, `Geo.out`, `Geo.capReach`, `Geo.pair_iff`, `Geo.coord`, `Geo.coord_lt`, `Full`, `Full.after`,
`Geo.next`, `Geo.limit`, `Cnt`, `Cnt.mono`, `Cnt.mul`, `Cnt.first`.
-/

namespace LogicUnity.CrossRepo.RoadWalls3Levels

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw Walls3LocalizedIsoReflection

open Walls3IsoCoreDownwardCofinal DotWalls3EpsilonRoof

open RnCarlsonRecurrence (NoRow2Across exists_add_opow_last)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open scoped Ordinal

variable {R : Rows} {n : ℕ} {L H J : O} {w : O → O} {A Q ζ ξ : O} {Gd : O → Prop}

theorem wid_lt (K : Ctx R n L H w J) (e : lastE ζ < J) : wid L w ζ < L * (ζ + 1) := by
  rw [wid, mul_add_one]; exact (add_lt_add_iff_left _).2 (K.wL _ e)

theorem wid_L (K : Ctx R n L H w J) (e : lastE ζ < J) : wid L w ζ + L = L * (ζ + 1) := by
  rw [wid, mul_add_one, add_assoc]
  congr 1
  refine le_antisymm ?_ le_add_self
  by_contra c
  obtain ⟨y, hy, l⟩ : ∃ y < L, L < w (lastE ζ) + y := by
    by_contra! no
    refine c ?_
    have lim : Order.IsSuccLimit L := by
      refine Ordinal.isSuccLimit_iff.2 ⟨K.base.pos.ne', fun b cov => ?_⟩
      obtain ⟨y, by', yL⟩ := K.base.exists_gt cov.1
      exact cov.2 by' yL
    exact (Ordinal.add_le_iff_of_isSuccLimit lim).2 fun y hy => no y hy
  exact l.not_gt (K.prin _ (K.wL _ e) y hy)

namespace Geo

/-- What the closed part of a level reaches. -/
theorem out (K : Ctx R n L H w J) (G : Geo R n L H w A ξ L) (p : 0 < ξ) (e : lastE ξ < J) :
    ∀ x, A < x → x ≤ A + wid L w ξ → ∀ y, A + wid L w ξ < y → ¬ R 1 x y := by
  intro x Ax xc y cy r
  have eW : A + wid L w ξ = A + L * ξ + w (lastE ξ) := by rw [wid, ← add_assoc]
  rw [eW] at xc cy
  have w1 : w (lastE ξ) + 1 < L := by
    obtain ⟨y, l, l'⟩ := K.base.exists_gt (K.wL _ e)
    exact (Order.add_one_le_of_lt l).trans_lt l'
  have p1 : 0 < w (lastE ξ) + 1 := zero_le.trans_lt (lt_add_one _)
  rcases lt_or_ge x (A + L * ξ) with l | l
  · exact G.cut ξ le_rfl x Ax l y (le_self_add.trans cy.le) r
  obtain ⟨a, rfl⟩ := exists_add_of_le l
  have aw : a ≤ w (lastE ξ) := (add_le_add_iff_left _).1 xc
  have r' := K.laws.between r (c := y) (b := A + L * ξ + (w (lastE ξ) + 1)) ((add_le_add_iff_left _).2 (aw.trans le_self_add))
    (by rw [← add_assoc]; exact Order.add_one_le_of_lt cy)
  rcases eq_zero_or_pos a with rfl | a0
  · rw [add_zero] at r'
    exact ((G.dead1 ξ _ p (Or.inr ⟨rfl, w1⟩) p1).1 r').not_gt (lt_add_one _)
  · exact K.wall e a aw _ (lt_add_one _) ((G.shift ξ a _ (Or.inr ⟨rfl, w1⟩) a0 (aw.trans le_self_add) 1 le_rfl K.n1).1 r')

theorem capReach (K : Ctx R n L H w J) (G : Geo R n L H w A ξ L) (p : 0 < ξ) (e : lastE ξ < J) :
    R 1 A (A + wid L w ξ) := by
  have eW : A + wid L w ξ = A + L * ξ + w (lastE ξ) := by rw [wid, ← add_assoc]
  rw [eW]
  refine rowsN_trans K.hR le_rfl K.n1 (K.base.two_one (G.tgt ξ p le_rfl)) ?_
  rcases eq_zero_or_pos (w (lastE ξ)) with h | h
  · rw [h, add_zero]; exact rowsN_refl K.hR K.n1 _
  · exact (G.dead1 ξ _ p (Or.inr ⟨rfl, K.wL _ e⟩) h).2 le_rfl

theorem section_ (K : Ctx R n L H w J) (G : Geo R n L H w A ξ L) (p : 0 < ξ) (e : lastE ξ < J) :
    Section R n A (wid L w ξ) H :=
  ⟨G.pos, (mul_pos K.base.pos p).trans_le le_self_add, G.prof, G.reach, G.capReach K p e,
    fun _ b0 _ j3 jn => G.no3 K b0 j3 jn, G.out K p e⟩

/-- The relations in a geometry depend only on the coordinates. -/
theorem pair_iff {L' H' J' A' B B' : O} (K : Ctx R n L H w J) (K' : Ctx R n L' H' w J') (G : Geo R n L H w A ζ B)
    (G' : Geo R n L' H' w A' ζ B') {ξ a η b : O} (c1 : Co L ζ B ξ a) (c2 : Co L ζ B η b) (c1' : Co L' ζ B' ξ a)
    (c2' : Co L' ζ B' η b) (lt : ξ < η ∨ (ξ = η ∧ a < b)) (hH : A + L * η + b ≤ H) (hH' : A' + L' * η + b ≤ H') {j : ℕ}
    (j1 : 1 ≤ j) (jn : j ≤ n) : R j (A + L * ξ + a) (A + L * η + b) ↔ R j (A' + L' * ξ + a) (A' + L' * η + b) := by
  have ηζ : η ≤ ζ := by
    rcases c2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.le
    · exact h.le
  by_cases z : ξ = 0 ∧ a = 0
  · obtain ⟨rfl, rfl⟩ := z
    simp only [mul_zero, add_zero]
    rcases j1.eq_or_lt with rfl | j2
    · exact iff_of_true (K.laws.between G.reach (le_self_add.trans le_self_add) hH)
        (K.laws.between G'.reach (le_self_add.trans le_self_add) hH')
    have ηb : 0 < b ∨ (b = 0 ∧ 0 < η) := by
      rcases lt with h | ⟨h, h'⟩
      · rcases eq_zero_or_pos b with hb | hb
        · exact Or.inr ⟨hb, h⟩
        · exact Or.inl hb
      · exact Or.inl h'
    rcases (show 2 ≤ j by omega).eq_or_lt with rfl | j3
    · rcases ηb with hb | ⟨rfl, hη⟩
      · exact iff_of_false (G.notgt η b c2 hb) (G'.notgt η b c2' hb)
      · rw [add_zero, add_zero]; exact iff_of_true (G.tgt η hη ηζ) (G'.tgt η hη ηζ)
    · have pos : ∀ {L : O}, 0 < L → 0 < L * η + b := fun hL => by
        rcases ηb with hb | ⟨rfl, hη⟩
        · exact hb.trans_le le_add_self
        · rw [add_zero]; exact mul_pos hL hη
      rw [add_assoc, add_assoc]
      exact iff_of_false (G.no3 K (pos K.base.pos) j3 jn) (G'.no3 K' (pos K'.base.pos) j3 jn)
  have pos : ∀ {L : O}, 0 < L → 0 < L * ξ + a := fun hL => by
    rcases eq_zero_or_pos a with ha | ha
    · rw [ha, add_zero]
      refine mul_pos hL (pos_iff_ne_zero.2 fun h => z ⟨h, ha⟩)
    · exact ha.trans_le le_add_self
  rcases lt with l | ⟨rfl, l⟩
  · have aL : ∀ {L B : O}, Co L ζ B ξ a → a < L := fun c => by
      rcases c with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact ((h ▸ l).not_ge ηζ).elim
    have ex : ∀ {A L : O}, a < L → A + L * ξ + a < A + L * η := fun h => by
      rw [add_assoc, add_lt_add_iff_left]
      exact ((add_lt_add_iff_left _).2 h).trans_le (mul_lt_mul_L l)
    refine iff_of_false (fun r => G.cut η ηζ _ ?_ (ex (aL c1)) _ le_self_add (K.down1 j1 jn r))
      (fun r => G'.cut η ηζ _ ?_ (ex (aL c1')) _ le_self_add (K'.down1 j1 jn r))
    · rw [add_assoc]; exact lt_add_of_pos_right _ (pos K.base.pos)
    · rw [add_assoc]; exact lt_add_of_pos_right _ (pos K'.base.pos)
  · rcases eq_zero_or_pos a with rfl | a0
    · have ξ0 : 0 < ξ := pos_iff_ne_zero.2 fun h => z ⟨h, rfl⟩
      rw [add_zero, add_zero]
      rcases j1.eq_or_lt with rfl | j2
      · rw [G.dead1 ξ b ξ0 c2 l, G'.dead1 ξ b ξ0 c2' l]
      · exact iff_of_false (fun r => G.dead2 ξ b ξ0 c2 l (K.down j2 jn r)) (fun r => G'.dead2 ξ b ξ0 c2' l (K'.down j2 jn r))
    · rw [G.shift ξ a b c2 a0 l.le j j1 jn, G'.shift ξ a b c2' a0 l.le j j1 jn]

/-- Coordinates of a point below `L (ζ + 1)`. -/
theorem coord (K : Ctx R n L H w J) {a : O} (h : a < L * (ζ + 1)) :
    Co L ζ L (a / L) (a % L) ∧ L * (a / L) + a % L = a := by
  refine ⟨?_, Ordinal.div_add_mod a L⟩
  have l := (Ordinal.lt_mul_iff_div_lt K.base.pos.ne').1 h
  have m := Ordinal.mod_lt a K.base.pos.ne'
  rcases (Order.lt_add_one_iff.1 l).lt_or_eq with l | l
  · exact Or.inl ⟨l, m⟩
  · exact Or.inr ⟨l, m⟩

theorem coord_lt (K : Ctx R n L H w J) {a b : O} (h : a < b) : a / L < b / L ∨ (a / L = b / L ∧ a % L < b % L) := by
  have da := Ordinal.div_add_mod a L
  have db := Ordinal.div_add_mod b L
  have ma := Ordinal.mod_lt a K.base.pos.ne'
  have mb := Ordinal.mod_lt b K.base.pos.ne'
  rcases lt_trichotomy (a / L) (b / L) with l | l | l
  · exact Or.inl l
  · refine Or.inr ⟨l, ?_⟩
    rw [← da, ← db, l] at h
    exact (add_lt_add_iff_left _).1 h
  · refine (h.not_ge ?_).elim
    rw [← da, ← db]
    exact ((add_le_add_iff_left _).2 mb.le).trans ((mul_lt_mul_L l).trans le_self_add)

theorem eq_on (K : Ctx R n L H w J) {A' : O} (G : Geo R n L H w A ζ L) (G' : Geo R n L H w A' ζ L) {W : O} (h : A + W ≤ H)
    (h' : A' + W ≤ H) (hW : W < L * (ζ + 1)) : SectionEq R n A A' W := by
  intro a b ab bW j j1 jn
  rcases ab.lt_or_eq with l | rfl
  swap
  · exact iff_of_true (rowsN_refl K.hR jn _) (rowsN_refl K.hR jn _)
  have bl := bW.trans_lt hW
  obtain ⟨ca, ea⟩ := coord K (l.trans bl)
  obtain ⟨cb, eb⟩ := coord K bl
  have := pair_iff K K G G' ca cb ca cb (coord_lt K l)
    (by rw [add_assoc, eb]; exact ((add_le_add_iff_left _).2 bW).trans h)
    (by rw [add_assoc, eb]; exact ((add_le_add_iff_left _).2 bW).trans h') j1 jn
  simpa only [add_assoc, ea, eb] using this

end Geo

/-- A complete geometry: nothing more happens after the last target. -/
def Full (R : Rows) (n : ℕ) (L H : O) (w : O → O) (A ζ : O) : Prop := ∀ B, Geo R n L H w A ζ B

theorem Full.after (K : Ctx R n L H w J) (G : Full R n L H w A ξ) (p : 0 < ξ) (e : lastE ξ < J) :
    FullSection R n A (wid L w ξ) H := by
  refine ⟨(G L).section_ K p e, ?_, ?_⟩
  · intro b bw r
    obtain ⟨c, rfl⟩ := exists_add_of_le ((le_self_add (b := w (lastE ξ))).trans bw.le)
    have c0 : 0 < c := by
      by_contra h
      rw [le_antisymm (not_lt.1 h) zero_le, add_zero] at bw
      exact bw.not_ge le_self_add
    rw [← add_assoc] at r
    exact (G (c + 1)).notgt ξ c (Or.inr ⟨rfl, lt_add_one _⟩) c0 r
  · intro a b ab j j1 jn
    rw [show A + wid L w ξ + a = A + L * ξ + (w (lastE ξ) + a) by simp only [wid, add_assoc],
      show A + wid L w ξ + b = A + L * ξ + (w (lastE ξ) + b) by simp only [wid, add_assoc]]
    have C : Co L ξ (w (lastE ξ) + b + 1) ξ (w (lastE ξ) + b) := Or.inr ⟨rfl, lt_add_one _⟩
    rcases eq_zero_or_pos (w (lastE ξ) + a) with h | h
    · have hw : w (lastE ξ) = 0 := le_antisymm (h ▸ le_self_add) zero_le
      have ha : a = 0 := le_antisymm (h ▸ le_add_self) zero_le
      subst ha
      rcases eq_zero_or_pos b with rfl | b0
      · exact iff_of_true (rowsN_refl K.hR jn _) (rowsN_refl K.hR jn _)
      · rw [hw] at C ⊢
        rw [zero_add, zero_add, add_zero]
        rw [zero_add] at C
        refine iff_of_false (fun r => ?_) (fun r => (strict_row_source_isLimit K.hR (by omega) jn b0 r).bot_lt.false)
        have := ((G _).dead1 ξ b p C b0).1 (K.down1 j1 jn r)
        rw [hw] at this; exact b0.not_ge this
    · rw [(G _).shift ξ _ _ C h ((add_le_add_iff_left _).2 ab) j j1 jn]
      exact hardWall_shiftN K.hR K.hn (K.wall e) ab j1 jn

/-- One more target. -/
theorem Geo.next (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (G : Geo R n L H w Q ξ L) (e : lastE ξ < J) {A : O}
    (T : Full R n L H w A ξ) (AQ : A + L * (ξ + 1) < Q) : Geo R n L H w Q (ξ + 1) 0 := by
  have L2 : L * (ξ + 1) < Q := le_add_self.trans_lt AQ
  have room : ∀ b < Q, ∃ A', b < A' ∧ Full R n L H w A' ξ ∧ A' + L * (ξ + 1) < Q := fun b hb => by
    obtain ⟨P, bP, PQ, X, _⟩ := F.per b hb
    exact ⟨P + A, bP.trans_le le_self_add, fun B => (T B).shiftP K X, by rw [add_assoc]; exact F.prin _ PQ _ AQ⟩
  have QH := F.QH K
  have two : R 2 Q (Q + L * (ξ + 1)) := by
    rcases eq_zero_or_pos ξ with rfl | p
    · have MB : MultiBuilder R n L H Q 0 := by
        refine ⟨K.base, K.one, K.greatest, F.LQ.le, QH, F.prof K, (F.prof K).two, ?_⟩
        intro m hm b hb
        have m0 : m = 0 := by omega
        subst m0
        obtain ⟨A', bA, T', fit⟩ := room b hb
        have AQ' : A' < Q := le_self_add.trans_lt fit
        refine ⟨A', bA, (T' 0).prof, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro b hb
          exact K.laws.between (T' 0).reach le_self_add ((F.prin _ AQ' _ (by simpa using hb)).le.trans QH)
        · intro k kp km; omega
        · intro b b0 _ r
          exact ((T' (b + 1)).notgt 0 b (Or.inr ⟨rfl, lt_add_one _⟩) b0 (by simpa using r)).elim
        · intro b b0 j j3 jn; exact (T' 0).no3 K b0 j3 jn
        · intro k kp km; omega
        · intro k km; omega
        · intro a b ab _ guard j j1 jn
          simpa using (T' (b + 1)).shift 0 a b (Or.inr ⟨rfl, lt_add_one _⟩) (guard.resolve_left (by simp)) ab j j1 jn
        · intro a ha; exact F.prin _ AQ' _ (by simpa using ha)
      simpa using (MB.frame_all 1 (by omega)).targets 1 (by omega) le_rfl
    · have wl := wid_lt K e
      have SB : SectionBuilder R n L H Q (wid L w ξ) := by
        refine ⟨K.base, K.one, K.greatest, F.LQ.le, QH, G.section_ K p e, ?_⟩
        intro b hb
        obtain ⟨A', bA, T', fit⟩ := room b hb
        have FF := T'.after K p e
        refine ⟨A', bA, FF, ?_, fun a ha => ?_⟩
        · have QL : Q + wid L w ξ ≤ H := K.greatest _ (rowsN_trans K.hR le_rfl K.n1 (K.laws.between K.one F.LQ.le QH)
            (G.capReach K p e))
          exact G.eq_on K (T' L) QL (((add_le_add_iff_left _).2 wl.le).trans (fit.le.trans QH)) wl
        · rcases lt_or_ge a (wid L w ξ) with l | l
          · exact ((add_lt_add_iff_left _).2 (l.trans wl)).trans fit
          · obtain ⟨c, rfl⟩ := exists_add_of_le l
            rw [← add_assoc]
            exact F.prin _ (((add_lt_add_iff_left _).2 wl).trans fit) _ ((add_lt_add_iff_left _).1 ha)
      have := SB.next_target
      rwa [add_assoc, wid_L K e] at this
  have sp : ∀ {η b : O}, Co L (ξ + 1) 0 η b → Co L ξ L η b := fun c => by
    rcases c with ⟨h, h'⟩ | ⟨_, h⟩
    · rcases (Order.lt_add_one_iff.1 h).lt_or_eq with l | l
      · exact Or.inl ⟨l, h'⟩
      · exact Or.inr ⟨l, h'⟩
    · exact (not_lt_zero h).elim
  have le : ∀ {η : O}, η ≤ ξ + 1 → η ≤ ξ ∨ η = ξ + 1 := fun h => by
    rcases h.lt_or_eq with l | l
    · exact Or.inl (Order.lt_add_one_iff.1 l)
    · exact Or.inr l
  refine ⟨G.pos, G.prof, G.reach, fun η a b c => G.shift η a b (sp c), ?_, ?_, fun η b c => G.notgt η b (sp c),
    fun η b p c => G.dead2 η b p (sp c), fun η b p c => G.dead1 η b p (sp c)⟩
  · intro η hη x Qx xT y Ty r
    rcases le hη with h | rfl
    · exact G.cut η h x Qx xT y Ty r
    have eT : Q + L * (ξ + 1) = Q + L * ξ + L := by rw [mul_add_one, add_assoc]
    rw [eT] at xT Ty
    rcases lt_or_ge x (Q + L * ξ) with l | l
    · exact G.cut ξ le_rfl x Qx l y (le_self_add.trans Ty) r
    obtain ⟨a, rfl⟩ := exists_add_of_le l
    have aL := (add_lt_add_iff_left _).1 xT
    obtain ⟨v, hv, av, vL⟩ := K.above (max_lt aL (K.wL _ e))
    have v1 : v + 1 < L := by
      obtain ⟨y, l, l'⟩ := K.base.exists_gt vL
      exact (Order.add_one_le_of_lt l).trans_lt l'
    have av' : a < v := (le_max_left _ _).trans_lt av
    have r' : R 1 (Q + L * ξ + a) (Q + L * ξ + (v + 1)) :=
      K.laws.between r ((add_le_add_iff_left _).2 (av'.le.trans le_self_add)) (((add_le_add_iff_left _).2 v1.le).trans Ty)
    rcases eq_zero_or_pos a with rfl | a0
    · have ξ0 : 0 < ξ := by
        by_contra c
        rw [le_antisymm (not_lt.1 c) zero_le] at Qx; simp at Qx
      rw [add_zero] at r'
      have := (G.dead1 ξ _ ξ0 (Or.inr ⟨rfl, v1⟩) (zero_le.trans_lt (lt_add_one v))).1 r'
      exact (this.trans ((le_max_right _ _).trans av.le)).not_gt (lt_add_one v)
    · exact hv a av'.le _ (lt_add_one v)
        ((G.shift ξ a _ (Or.inr ⟨rfl, v1⟩) a0 (av'.le.trans le_self_add) 1 le_rfl K.n1).1 r')
  · intro η p hη
    rcases le hη with h | rfl
    · exact G.tgt η p h
    · exact two

/-- The target at a limit. -/
theorem Geo.limit (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (p : Order.IsSuccLimit ζ)
    (G : ∀ ξ < ζ, Geo R n L H w Q ξ L) : Geo R n L H w Q ζ 0 := by
  have sp : ∀ {η b : O}, Co L ζ 0 η b → η < ζ ∧ b < L := fun c => by
    rcases c with h | ⟨_, h⟩
    · exact h
    · exact (not_lt_zero h).elim
  have G0 := G 0 p.bot_lt
  have C : ∀ {η b : O}, b < L → Co L η L η b := fun h => Or.inr ⟨rfl, h⟩
  refine ⟨G0.pos, G0.prof, G0.reach, fun η a b c => (G η (sp c).1).shift η a b (C (sp c).2), ?_, ?_,
    fun η b c => (G η (sp c).1).notgt η b (C (sp c).2), fun η b q c => (G η (sp c).1).dead2 η b q (C (sp c).2),
    fun η b q c => (G η (sp c).1).dead1 η b q (C (sp c).2)⟩
  · intro η hη x Qx xT y Ty
    rcases hη.lt_or_eq with l | rfl
    · exact (G η l).cut η le_rfl x Qx xT y Ty
    · obtain ⟨c, hc, hx⟩ := below_row p {x} (by intro z hz; rw [Finset.mem_singleton.1 hz]; exact xT)
      exact (G c hc).cut c le_rfl x Qx (hx x (Finset.mem_singleton_self _)) y
        (((add_le_add_iff_left _).2 (mul_le_mul_right hc.le L)).trans Ty)
  · intro η q hη
    rcases hη.lt_or_eq with l | rfl
    · exact (G η l).tgt η q le_rfl
    · have Lp := K.base.pos
      refine R3FirstLaws.rowTwo_closed K.hR K.n1 K.hn (lt_add_of_pos_right _ (mul_pos Lp q)) ?_ fun y hy => ?_
      · exact isSuccLimit_add _ (isSuccLimit_mul_right Lp p)
      · obtain ⟨c, hc, hx⟩ := below_row p {y} (by intro z hz; rw [Finset.mem_singleton.1 hz]; exact hy)
        have c1 := p.add_one_lt hc
        have cc : c < c + 1 := lt_add_one c
        exact ⟨Q + L * (c + 1), (hx y (Finset.mem_singleton_self _)).trans ((add_lt_add_iff_left _).2
          ((mul_lt_mul_iff_right₀ Lp).2 cc)), (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ Lp).2 c1),
          (G _ c1).tgt _ (zero_le.trans_lt cc) le_rfl⟩

/-- A point `x ≤ P` that reaches beyond `P` does not have `ζ` targets. -/
def Cnt (R : Rows) (n : ℕ) (w : O → O) (J ζ P : O) : Prop :=
  ∀ x ≤ P, ∀ y, P < y → R 1 x y → ∀ η, ζ ≤ η → η < J → ∀ S, ¬ Real R n w η x S

theorem Cnt.mono {ζ' P : O} (C : Cnt R n w J ζ P) (h : ζ ≤ ζ') : Cnt R n w J ζ' P :=
  fun x xP y Py r η hη => C x xP y Py r η (h.trans hη)

theorem Real.down (K : Ctx R n L H w J) {P η a : O} {S : Finset O} (X : Per R n L H P) (a0 : 0 < a)
    (h : Real R n w η (P + a) S) : Real R n w η a (S.image fun x => x - P) := by
  have ge : ∀ s ∈ S, P + (s - P) = s ∧ 0 < s - P := fun s hs => by
    have l := h.ge s hs
    have e := Ordinal.add_sub_cancel_of_le ((le_self_add (a := P) (b := a)).trans l)
    refine ⟨e, a0.trans_le ((add_le_add_iff_left P).1 (by rwa [e]))⟩
  have mono : ∀ s ∈ S, ∀ u ∈ S, s < u → s - P < u - P := fun s hs u hu l =>
    (add_lt_add_iff_left P).1 (by rw [(ge s hs).1, (ge u hu).1]; exact l)
  have := h.map K.hR (f := fun x => x - P) mono (fun s hs u hu l j j1 jn r => by
    rw [← (ge s hs).1, ← (ge u hu).1] at r
    exact (X.shift _ _ (ge s hs).2 (mono s hs u hu l).le j j1 jn).1 r) K.hn
  simpa [Ordinal.add_sub_cancel] using this

theorem Cnt.add (K : Ctx R n L H w J) {P P' : O} (X : Per R n L H P) (C : Cnt R n w J ζ P) (C' : Cnt R n w J ζ P') :
    Cnt R n w J ζ (P + P') := by
  intro x xP y yP r η hη ηJ S hS
  rcases le_or_gt x P with l | l
  · exact C x l y (le_self_add.trans_lt yP) r η hη ηJ S hS
  · obtain ⟨a, rfl⟩ := exists_add_of_le l.le
    obtain ⟨b, rfl⟩ := exists_add_of_le (le_self_add.trans yP.le)
    have a0 : 0 < a := by simpa using l
    rw [add_le_add_iff_left] at xP
    rw [add_lt_add_iff_left] at yP
    exact C' a xP b yP ((X.shift a b a0 (xP.trans yP.le) 1 le_rfl K.n1).1 r) η hη ηJ _ (hS.down K X a0)

theorem Cnt.mul (K : Ctx R n L H w J) {P : O} (X : Per R n L H P) (C : Cnt R n w J ζ P) (m : ℕ) :
    Cnt R n w J ζ (P * ((m + 1 : ℕ) : O)) := by
  induction m with
  | zero => simpa using C
  | succ m ih => rw [mul_succ_right P (m + 1)]; exact ih.add K (X.mul K m) C

theorem Cnt.first (K : Ctx R n L H w J) : Cnt R n w J 1 L := by
  intro x xL y Ly r η hη _ S hS
  rcases xL.lt_or_eq with l | rfl
  · exact K.base.m x l (K.laws.between r l.le Ly.le)
  · obtain ⟨t, l, two⟩ := hS.target (zero_lt_one.trans_le hη)
    exact Walls3LaneMin1Source.not_min1_of_rowTwo K.hR K.hn l two K.base.m

end LogicUnity.CrossRepo.RoadWalls3Levels
