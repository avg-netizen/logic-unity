import LogicUnity.CrossRepo.RoadWalls3LevelsGeo

/-! Hard walls by Veblen levels, part 3: finite patterns that count second-row targets up to an ordinal.
`Real R n w ζ x S`: the finite set `S` shows, by relations that hold, that `x` has `ζ` second-row targets. For `ζ = ζ₀ + ω ^ e` it is a set
for `ζ₀` followed by one more target `t`, which reaches a copy of the least pattern of `w e`.
* `Real.map`: such a set is kept by every map that keeps order and relations.
* `Real.low`: in a geometry of level `ζ'` there is such a set only for `ζ ≤ ζ'`, and it goes up to `A + L ζ + w (lastE ζ)`.
* `exists_real`: and there is one that does not go further. -/
namespace LogicUnity.CrossRepo.RoadWalls3Levels
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open Walls3IsoCoreDownwardCofinal DotWalls3EpsilonRoof
open RnCarlsonRecurrence (NoRow2Across exists_add_opow_last)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open scoped Ordinal
open Classical
variable {R : Rows} {n : ℕ} {L H J : O} {w : O → O}

/-- The pattern `D` is satisfied by points from `t` on, and `t` itself is not used as a source. -/
structure Placed (R : Rows) (n q : ℕ) (D : PosDemand n q) (t : O) (z : Fin (q + 1) → O) : Prop where
  sat : SatPos R n q D z
  ge : ∀ i, t ≤ z i
  src : ∀ i j r, D i j r = true → i < j → t < z i

theorem Placed.back {q : ℕ} {D : PosDemand n q} {t : O} {z : Fin (q + 1) → O} (hR : presents (· ≤ n) false R)
    (P : Placed R n q D t z) {W : O} (h : IsPosMinOf R n q D W)
    (sh : ∀ a b, 0 < a → a ≤ b → t + b ≤ z (Fin.last q) → ∀ j, 1 ≤ j → j ≤ n → R j (t + a) (t + b) → R j a b) :
    t + W ≤ z (Fin.last q) := by
  have ez : ∀ i, t + (z i - t) = z i := fun i => Ordinal.add_sub_cancel_of_le (P.ge i)
  have : W ≤ z (Fin.last q) - t := by
    refine h.2 (fun i => z i - t) ⟨fun i j ij => (add_lt_add_iff_left t).1 (by simp only [ez]; exact P.sat.1 ij), fun i j r d => ?_⟩
    have rel := P.sat.2 i j r d
    rcases lt_trichotomy i j with l | rfl | l
    · refine sh _ _ ?_ ?_ ?_ _ (by omega) (by omega) (by rwa [ez, ez])
      · refine (add_lt_add_iff_left t).1 ?_
        rw [ez, add_zero]; exact P.src i j r d l
      · refine (add_le_add_iff_left t).1 ?_
        rw [ez, ez]; exact (P.sat.1 l).le
      · rw [ez]; exact P.sat.1.monotone (Fin.le_last _)
    · exact rowsN_refl hR (by omega) _
    · exact ((P.sat.1 l).not_ge (rowsN_le hR (by omega) rel)).elim
  rw [← ez]; exact (add_le_add_iff_left _).2 this

theorem Placed.map {q : ℕ} {D : PosDemand n q} {t : O} {z : Fin (q + 1) → O} (hR : presents (· ≤ n) false R)
    (P : Placed R n q D t z) {f : O → O} {S : Finset O} (tS : t ∈ S) (zS : ∀ i, z i ∈ S)
    (mono : ∀ s ∈ S, ∀ u ∈ S, s < u → f s < f u)
    (rel : ∀ s ∈ S, ∀ u ∈ S, s < u → ∀ j, 1 ≤ j → j ≤ n → R j s u → R j (f s) (f u)) :
    Placed R n q D (f t) (fun i => f (z i)) := by
  refine ⟨⟨fun i j ij => mono _ (zS i) _ (zS j) (P.sat.1 ij), fun i j r d => ?_⟩, fun i => ?_, fun i j r d ij =>
    mono _ tS _ (zS i) (P.src i j r d ij)⟩
  · have h := P.sat.2 i j r d
    rcases lt_trichotomy i j with l | rfl | l
    · exact rel _ (zS i) _ (zS j) (P.sat.1 l) _ (by omega) (by omega) h
    · exact rowsN_refl hR (by omega) _
    · exact ((P.sat.1 l).not_ge (rowsN_le hR (by omega) h)).elim
  · rcases (P.ge i).lt_or_eq with l | l
    · exact (mono _ tS _ (zS i) l).le
    · rw [l]

inductive Real (R : Rows) (n : ℕ) (w : O → O) : O → O → Finset O → Prop
  | zero (x : O) : Real R n w 0 x {x}
  | step {ζ x : O} {S : Finset O} (e t : O) (q : ℕ) (D : PosDemand n q) (z : Fin (q + 1) → O) :
      Real R n w ζ x S → (∀ s ∈ S, s < t) → R 2 x t → IsPosMinOf R n q D (w e) → Placed R n q D t z →
      (∀ i, R 1 t (z i)) → Real R n w (ζ + ω ^ e) x (S ∪ insert t (Finset.univ.image z))

namespace Real
variable {ζ x : O} {S : Finset O}
theorem mem (h : Real R n w ζ x S) : x ∈ S := by
  induction h with
  | zero x => exact Finset.mem_singleton_self _
  | step _ _ _ _ _ _ _ _ _ _ _ ih => exact Finset.mem_union_left _ ih

theorem ge (h : Real R n w ζ x S) : ∀ s ∈ S, x ≤ s := by
  induction h with
  | zero x => intro s hs; rw [Finset.mem_singleton.1 hs]
  | step e t q D z h0 st _ _ P _ ih =>
    intro s hs
    have xt := st _ h0.mem
    rcases Finset.mem_union.1 hs with hs | hs
    · exact ih s hs
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact xt.le
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs; exact xt.le.trans (P.ge i)

/-- A positive count needs a second-row target. -/
theorem target (h : Real R n w ζ x S) (p : 0 < ζ) : ∃ t, x < t ∧ R 2 x t := by
  cases h with
  | zero => exact (lt_irrefl _ p).elim
  | step e t q D z h0 st two _ _ _ => exact ⟨t, st _ h0.mem, two⟩

theorem map (hR : presents (· ≤ n) false R) {f : O → O} (h : Real R n w ζ x S)
    (mono : ∀ s ∈ S, ∀ u ∈ S, s < u → f s < f u)
    (rel : ∀ s ∈ S, ∀ u ∈ S, s < u → ∀ j, 1 ≤ j → j ≤ n → R j s u → R j (f s) (f u)) (hn : 2 ≤ n) :
    Real R n w ζ (f x) (S.image f) := by
  induction h with
  | zero x => simpa using Real.zero (f x)
  | @step ζ x S e t q D z h0 st two hD P one ih =>
    have SU : ∀ s ∈ S, s ∈ S ∪ insert t (Finset.univ.image z) := fun s hs => Finset.mem_union_left _ hs
    have tU : t ∈ S ∪ insert t (Finset.univ.image z) := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have zU : ∀ i, z i ∈ S ∪ insert t (Finset.univ.image z) := fun i => Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have := ih (fun s hs u hu => mono s (SU s hs) u (SU u hu)) (fun s hs u hu => rel s (SU s hs) u (SU u hu))
    have r := Real.step e (f t) q D (fun i => f (z i)) this
      (fun s hs => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs; exact mono _ (SU u hu) _ tU (st u hu))
      (rel _ (SU _ h0.mem) _ tU (st _ h0.mem) 2 (by decide) hn two) hD (P.map hR tU zU mono rel) (fun i => by
        rcases (P.ge i).lt_or_eq with l | l
        · exact rel _ tU _ (zU i) l 1 le_rfl (by omega) (one i)
        · rw [← l]; exact rowsN_refl hR (by omega) _)
    rwa [show (S ∪ insert t (Finset.univ.image z)).image f =
      S.image f ∪ insert (f t) (Finset.univ.image fun i => f (z i)) by
        rw [Finset.image_union, Finset.image_insert, Finset.image_image]; rfl]
end Real

variable {A ζ : O}

/-- A set for `η` with root `A` in a complete geometry of level `ζ`. -/
theorem Real.low (K : Ctx R n L H w J) (G : ∀ B, Geo R n L H w A ζ B) (ζJ : ζ < J) {η : O} {S : Finset O}
    (h : Real R n w η A S) (ηJ : η < J) : η ≤ ζ ∧ ∃ s ∈ S, A + wid L w η ≤ s := by
  generalize ex : A = x at h
  induction h with
  | zero x =>
    subst ex
    exact ⟨zero_le, A, Finset.mem_singleton_self _, by simp [wid, lastE_zero, K.w0]⟩
  | @step η x S e t q D z h0 st two hD P one ih =>
    subst ex
    obtain ⟨_, s, sS, As⟩ := ih (le_self_add.trans_lt ηJ) rfl
    have At : A < t := st _ h0.mem
    -- the new target
    obtain ⟨ξ, ξ0, ξζ, et⟩ : ∃ ξ, 0 < ξ ∧ ξ ≤ ζ ∧ t = A + L * ξ := by
      obtain ⟨y, rfl⟩ := exists_add_of_le At.le
      have y0 : 0 < y := by simpa using At
      have dm := Ordinal.div_add_mod y L
      have ml := Ordinal.mod_lt y K.base.pos.ne'
      rcases lt_or_ge (y / L) ζ with l | l
      · have m0 : y % L = 0 := by
          by_contra c
          refine (G 0).notgt (y / L) (y % L) (Or.inl ⟨l, ml⟩) (pos_iff_ne_zero.2 c) ?_
          rw [add_assoc, dm]; exact two
        rw [m0, add_zero] at dm
        refine ⟨y / L, ?_, l.le, by rw [dm]⟩
        by_contra c
        rw [le_antisymm (not_lt.1 c) zero_le, mul_zero] at dm; exact y0.ne dm
      · have ly : L * ζ ≤ y := by
          rw [← dm]; exact (mul_le_mul_right l L).trans le_self_add
        obtain ⟨b, rfl⟩ := exists_add_of_le ly
        have b0 : b = 0 := by
          by_contra c
          refine (G (b + 1)).notgt ζ b (Or.inr ⟨rfl, lt_add_one _⟩) (pos_iff_ne_zero.2 c) ?_
          rw [add_assoc]; exact two
        rw [b0, add_zero] at y0 ⊢
        refine ⟨ζ, ?_, le_rfl, rfl⟩
        by_contra c
        rw [le_antisymm (not_lt.1 c) zero_le, mul_zero] at y0; exact lt_irrefl _ y0
    have ηξ : η < ξ := by
      have h1 : A + L * η < A + L * ξ := by
        rw [← et]; exact (((add_le_add_iff_left A).2 le_self_add).trans As).trans_lt (st s sS)
      exact (mul_lt_mul_iff_right₀ K.base.pos).1 ((add_lt_add_iff_left _).1 h1)
    -- all that `t` reaches lies in its row
    have reach : ∀ b, 0 < b → R 1 t (t + b) → b ≤ w (lastE ξ) ∧ ∀ j, 1 ≤ j → j ≤ n → ∀ a, 0 < a → a ≤ b →
        (R j (t + a) (t + b) ↔ R j a b) := by
      intro b b0 r
      have C : Co L ζ (b + 1) ξ b := by
        rcases ξζ.lt_or_eq with l | rfl
        · refine Or.inl ⟨l, ?_⟩
          by_contra c
          refine (G 0).cut (ξ + 1) (Order.add_one_le_of_lt l) t ?_ ?_ (t + b) ?_ r
          · exact At
          · rw [et, add_lt_add_iff_left, mul_add_one]; exact lt_add_of_pos_right _ K.base.pos
          · rw [et, mul_add_one, ← add_assoc]; exact (add_le_add_iff_left _).2 (not_lt.1 c)
        · exact Or.inr ⟨rfl, lt_add_one _⟩
      rw [et] at r ⊢
      exact ⟨((G (b + 1)).dead1 ξ b ξ0 C b0).1 r, fun j j1 jn a a0 ab => (G (b + 1)).shift ξ a b C a0 ab j j1 jn⟩
    have eJ : e < J := ((right_le_opow e one_lt_omega0).trans le_add_self).trans_lt ηJ
    have rl : ∀ b, 0 < b → t + b ≤ z (Fin.last q) → R 1 t (t + b) := fun b _ h =>
      K.laws.between (one (Fin.last q)) le_self_add h
    have top : t + w e ≤ z (Fin.last q) := P.back K.hR hD fun a b a0 ab h j j1 jn r =>
      ((reach b (a0.trans_le ab) (rl b (a0.trans_le ab) h)).2 j j1 jn a a0 ab).1 r
    have we : w e ≤ w (lastE ξ) := by
      rcases eq_zero_or_pos (w e) with h | h
      · rw [h]; exact zero_le
      · exact (reach _ h (rl _ h top)).1
    have le : e ≤ lastE ξ := by
      by_contra c
      exact (K.mono _ _ (not_le.1 c) eJ).not_ge we
    have ηe : η + ω ^ e ≤ ξ := le_of_lastE ηξ le
    refine ⟨ηe.trans ξζ, z (Fin.last q), Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
    refine le_trans ?_ top
    rw [wid, lastE_add, et, ← add_assoc]
    exact add_le_add_left ((add_le_add_iff_left _).2 (mul_le_mul_right ηe L)) _

/-- A geometry of level `ζ` contains a set for `ζ` that goes up to `A + L ζ + w (lastE ζ)` and not further. -/
theorem exists_real (K : Ctx R n L H w J) (G : Geo R n L H w A ζ L) (ζJ : ζ < J) :
    ∃ S, Real R n w ζ A S ∧ ∀ s ∈ S, s ≤ A + wid L w ζ := by
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    rcases eq_zero_or_pos ζ with rfl | p
    · exact ⟨{A}, Real.zero A, fun s hs => by rw [Finset.mem_singleton.1 hs]; exact le_self_add⟩
    obtain ⟨γ, γl, eq⟩ := lastE_spec p
    have eJ : lastE ζ < J := (lastE_le ζ).trans_lt ζJ
    obtain ⟨S, hS, low⟩ := ih γ γl (G.lower γl) (γl.trans ζJ)
    obtain ⟨q, D, ⟨v, sat, vl⟩, least⟩ := K.val _ eJ
    let t := A + L * ζ
    have vle : ∀ i, v i ≤ w (lastE ζ) := fun i => (sat.1.monotone (Fin.le_last i)).trans_eq vl
    have vL : ∀ i, v i < L := fun i => (vle i).trans_lt (K.wL _ eJ)
    have src : ∀ i j r, D i j r = true → i < j → 0 < v i := fun i j r d ij =>
      (strict_row_source_isLimit K.hR (j := r.val + 1) (by omega) (by omega) (sat.1 ij) (sat.2 i j r d)).bot_lt
    have P : Placed R n q D t fun i => t + v i := by
      refine ⟨⟨fun i j ij => (add_lt_add_iff_left _).2 (sat.1 ij), fun i j r d => ?_⟩, fun i => le_self_add,
        fun i j r d ij => lt_add_of_pos_right _ (src i j r d ij)⟩
      rcases lt_trichotomy i j with l | rfl | l
      · exact (G.shift ζ _ _ (Or.inr ⟨rfl, vL j⟩) (src i j r d l) (sat.1 l).le _ (by omega) (by omega)).2 (sat.2 i j r d)
      · exact rowsN_refl K.hR (by omega) _
      · exact ((sat.1 l).not_ge (rowsN_le K.hR (by omega) (sat.2 i j r d))).elim
    have h := Real.step (lastE ζ) t q D (fun i => t + v i) hS (fun s hs => (low s hs).trans_lt (by
        show A + wid L w γ < A + L * ζ
        rw [add_lt_add_iff_left, wid]
        exact ((add_lt_add_iff_left _).2 (K.wL _ ((lastE_le γ).trans_lt (γl.trans ζJ)))).trans_le (mul_lt_mul_L γl)))
      (G.tgt ζ p le_rfl) ⟨⟨v, sat, vl⟩, least⟩ P (fun i => by
        rcases eq_zero_or_pos (v i) with h | h
        · rw [h, add_zero]; exact rowsN_refl K.hR K.n1 _
        · exact (G.dead1 ζ _ p (Or.inr ⟨rfl, vL i⟩) h).2 (vle i))
    rw [← eq] at h
    refine ⟨_, h, fun s hs => ?_⟩
    have tt : A + wid L w ζ = t + w (lastE ζ) := by rw [wid, ← add_assoc]
    rw [tt]
    rcases Finset.mem_union.1 hs with hs | hs
    · refine (low s hs).trans (le_trans ?_ le_self_add)
      show A + wid L w γ ≤ A + L * ζ
      rw [add_le_add_iff_left, wid]
      exact ((add_le_add_iff_left _).2 (K.wL _ ((lastE_le γ).trans_lt (γl.trans ζJ))).le).trans (mul_lt_mul_L γl)
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact le_self_add
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs
        exact (add_le_add_iff_left _).2 (vle i)

#print axioms Real.map
#print axioms Real.low
#print axioms exists_real
end LogicUnity.CrossRepo.RoadWalls3Levels
