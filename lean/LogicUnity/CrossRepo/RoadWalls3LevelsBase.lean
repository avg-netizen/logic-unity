import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostMissing

/-! Hard walls by Veblen levels, part 1: exponents, periods, points that are limits of periods.
* `lastE ζ` is the last exponent in the Cantor normal form of `ζ` (`0` for `ζ = 0`).
* `Ctx R n L H w J`: `L` is `≤₁`-minimal with last `≤₁`-target `H`; `w e` for `e < J` are the values below `L`.
* `Per`: a point `P` after which the structure begins again; `Cofp Q`: periods are cofinal below `Q`. -/
namespace LogicUnity.CrossRepo.RoadWalls3Levels
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open Walls3IsoCoreDownwardCofinal DotWalls3EpsilonRoof
open RnCarlsonRecurrence (NoRow2Across exists_add_opow_last)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open scoped Ordinal
abbrev O := Ordinal.{0}

open Classical in
/-- Last exponent of the Cantor normal form. -/
noncomputable def lastE (ζ : O) : O := if h : ∃ γ α, ζ = γ + ω ^ α then h.choose_spec.choose else 0

theorem opos (α : O) : (0 : O) < ω ^ α := opow_pos _ omega0_pos

theorem last_unique {γ α γ' α' : O} (h : γ + ω ^ α = γ' + ω ^ α') : α = α' := by
  wlog l : α < α' generalizing γ α γ' α'
  · rcases (not_lt.1 l).lt_or_eq with g | g
    · exact (this h.symm g).symm
    · exact g.symm
  exfalso
  have ll : (ω : O) ^ α < ω ^ α' := (opow_lt_opow_iff_right one_lt_omega0).2 l
  rcases le_total γ' γ with g | g
  · obtain ⟨δ, rfl⟩ := exists_add_of_le g
    rw [add_assoc] at h
    have h' := add_left_cancel h
    have dl : δ < ω ^ α' := by rw [← h']; exact lt_add_of_pos_right _ (opos _)
    exact (isPrincipal_add_omega0_opow α' dl ll).ne h'
  · obtain ⟨δ, rfl⟩ := exists_add_of_le g
    rw [add_assoc] at h
    have h' := add_left_cancel h
    exact ll.not_ge (by rw [h']; exact le_add_self)

theorem lastE_add (γ α : O) : lastE (γ + ω ^ α) = α := by
  have h : ∃ γ' α' : O, γ + ω ^ α = γ' + ω ^ α' := ⟨γ, α, rfl⟩
  rw [lastE, dif_pos h]
  exact (last_unique h.choose_spec.choose_spec).symm

theorem lastE_zero : lastE 0 = 0 := by
  rw [lastE, dif_neg]
  rintro ⟨γ, α, h⟩
  exact (opos α).ne' (by have := le_add_self (a := ω ^ α) (b := γ); rw [← h] at this; exact le_antisymm this zero_le)

theorem lastE_succ (ξ : O) : lastE (ξ + 1) = 0 := by simpa using lastE_add ξ 0

theorem lastE_spec {ζ : O} (h : 0 < ζ) : ∃ γ < ζ, ζ = γ + ω ^ lastE ζ := by
  obtain ⟨γ, α, e, _⟩ := exists_add_opow_last ζ h
  refine ⟨γ, ?_, ?_⟩
  · conv_rhs => rw [e]
    exact lt_add_of_pos_right _ (opos _)
  · conv_rhs => rw [e, lastE_add]
    exact e

theorem lastE_le (ζ : O) : lastE ζ ≤ ζ := by
  rcases eq_zero_or_pos ζ with rfl | h
  · rw [lastE_zero]
  · obtain ⟨γ, _, e⟩ := lastE_spec h
    conv_rhs => rw [e]
    exact (right_le_opow _ one_lt_omega0).trans le_add_self

theorem lastE_between {γ α η : O} (l : γ < η) (h : η < γ + ω ^ α) : lastE η < α := by
  obtain ⟨ρ, rfl⟩ := exists_add_of_le l.le
  have ρ0 : 0 < ρ := by simpa using l
  have ρl : ρ < ω ^ α := (add_lt_add_iff_left _).1 h
  obtain ⟨δ, _, e⟩ := lastE_spec ρ0
  have e' : lastE (γ + ρ) = lastE ρ := by conv_lhs => rw [e, ← add_assoc, lastE_add]
  rw [e']
  refine (opow_lt_opow_iff_right one_lt_omega0).1 (lt_of_le_of_lt ?_ ρl)
  conv_rhs => rw [e]
  exact le_add_self

theorem le_of_lastE {γ α η : O} (l : γ < η) (h : α ≤ lastE η) : γ + ω ^ α ≤ η := by
  by_contra c
  exact (lastE_between l (not_le.1 c)).not_ge h

theorem add_opow_lt {ξ η e : O} (h : η < ξ) (he : e < lastE ξ) : η + ω ^ e < ξ := by
  obtain ⟨γ, γl, eq⟩ := lastE_spec (zero_le.trans_lt h)
  have ll : (ω : O) ^ e < ω ^ lastE ξ := (opow_lt_opow_iff_right one_lt_omega0).2 he
  rcases lt_or_ge η γ with l | l
  · refine (add_le_add_left l.le _).trans_lt ?_
    conv_rhs => rw [eq]
    exact (add_lt_add_iff_left _).2 ll
  · obtain ⟨δ, rfl⟩ := exists_add_of_le l
    have dl : δ < ω ^ lastE ξ := (add_lt_add_iff_left γ).1 (eq ▸ h)
    conv_rhs => rw [eq]
    rw [add_assoc]
    exact (add_lt_add_iff_left _).2 (isPrincipal_add_omega0_opow _ dl ll)

theorem limit_of_lastE {ξ : O} (h : 0 < lastE ξ) : Order.IsSuccLimit ξ := by
  have p : 0 < ξ := h.trans_le (lastE_le ξ)
  obtain ⟨γ, _, eq⟩ := lastE_spec p
  rw [eq]
  exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 h.ne')

variable {R : Rows} {n : ℕ} {L H J : O} {w : O → O}

structure Ctx (R : Rows) (n : ℕ) (L H : O) (w : O → O) (J : O) : Prop where
  base : Base R n L
  one : R 1 L H
  greatest : ∀ z, R 1 L z → z ≤ H
  prin : ∀ a < L, ∀ b < L, a + b < L
  w0 : w 0 = 0
  mono : ∀ a b, a < b → b < J → w a < w b
  wL : ∀ e < J, w e < L
  val : ∀ e < J, w e ∈ PosMinSet R n
  copy : ∀ e < J, 0 < e → ∀ Z : Finset O, (∀ z ∈ Z, z < w e) →
    ∃ e' < e, ∃ g : O → O, IsIsoOnN R n (insert 0 Z) g ∧ g 0 = 0 ∧ ∀ z ∈ insert 0 Z, g z ≤ w e'

namespace Ctx
variable (K : Ctx R n L H w J)
include K
theorem n1 : 1 ≤ n := K.base.n1
theorem hR : presents (· ≤ n) false R := K.base.hR
theorem hn : 2 ≤ n := K.base.hn
theorem laws : RnKappaIndex.Laws (R 1) := rowsN_laws1 K.hR K.n1
theorem wall {e : O} (h : e < J) : HardWall R (w e) :=
  signedMinSet_subset_hardWall K.hR K.n1 (posMinSet_subset_signedMinSet R n (K.val e h))
theorem LH : L ≤ H := K.laws.le K.one
theorem down {j : ℕ} (j2 : 2 ≤ j) (jn : j ≤ n) {x y : O} (h : R j x y) : R 2 x y := rowsN_mono K.hR (by decide) j2 jn h
theorem down1 {j : ℕ} (j1 : 1 ≤ j) (jn : j ≤ n) {x y : O} (h : R j x y) : R 1 x y := rowsN_mono K.hR le_rfl j1 jn h
theorem lt_of_lt {a b : O} (ab : w a < w b) (ha : a < J) : a < b := by
  rcases lt_trichotomy a b with h | h | h
  · exact h
  · exact absurd ab (by rw [h]; exact lt_irrefl _)
  · exact absurd ab (K.mono b a h ha).not_gt
theorem mono_le {a b : O} (ab : a ≤ b) (hb : b < J) : w a ≤ w b := by
  rcases ab.lt_or_eq with h | rfl
  · exact (K.mono a b h hb).le
  · exact le_rfl
/-- A wall below `L` above a given point. -/
theorem above {a : O} (h : a < L) : ∃ v, HardWall R v ∧ a < v ∧ v < L := by
  obtain ⟨V, hV, l, l'⟩ := K.base.lim a h
  exact ⟨V, signedMinSet_subset_hardWall K.hR K.n1 (posMinSet_subset_signedMinSet R n hV), l, l'⟩
end Ctx

/-- The structure begins again after `P`; only `P` itself may reach further. -/
structure Per (R : Rows) (n : ℕ) (L H P : O) : Prop where
  LP : L ≤ P
  absorb : P + H = H
  shift : ∀ a b, 0 < a → a ≤ b → ∀ j, 1 ≤ j → j ≤ n → (R j (P + a) (P + b) ↔ R j a b)
  cut : ∀ x ≤ P, ∀ y, P < y → ¬ R 2 x y
  reaches : ∀ x ≤ P, ∀ y, P < y → R 1 x y → R 1 x H

namespace Per
theorem add (K : Ctx R n L H w J) {P P' : O} (A : Per R n L H P) (B : Per R n L H P') : Per R n L H (P + P') := by
  have p' : 0 < P' := K.base.pos.trans_le B.LP
  refine ⟨A.LP.trans le_self_add, by rw [add_assoc, B.absorb, A.absorb], ?_, ?_, ?_⟩
  · intro a b a0 ab j j1 jn
    rw [add_assoc, add_assoc, A.shift _ _ (a0.trans_le le_add_self) ((add_le_add_iff_left _).2 ab) j j1 jn,
      B.shift a b a0 ab j j1 jn]
  · intro x xP y yP r
    rcases le_or_gt x P with l | l
    · exact A.cut x l y (le_self_add.trans_lt yP) r
    · obtain ⟨a, rfl⟩ := exists_add_of_le l.le
      obtain ⟨b, rfl⟩ := exists_add_of_le (le_self_add.trans yP.le)
      have a0 : 0 < a := by simpa using l
      rw [add_le_add_iff_left] at xP
      rw [add_lt_add_iff_left] at yP
      exact B.cut a xP b yP ((A.shift a b a0 (xP.trans yP.le) 2 (by decide) K.hn).1 r)
  · intro x xP y yP r
    rcases le_or_gt x P with l | l
    · exact A.reaches x l y (le_self_add.trans_lt yP) r
    · obtain ⟨a, rfl⟩ := exists_add_of_le l.le
      obtain ⟨b, rfl⟩ := exists_add_of_le (le_self_add.trans yP.le)
      have a0 : 0 < a := by simpa using l
      rw [add_le_add_iff_left] at xP
      rw [add_lt_add_iff_left] at yP
      have h := B.reaches a xP b yP ((A.shift a b a0 (xP.trans yP.le) 1 le_rfl K.n1).1 r)
      have := (A.shift a H a0 (K.laws.le h) 1 le_rfl K.n1).2 h
      rwa [A.absorb] at this

theorem mul (K : Ctx R n L H w J) {P : O} (A : Per R n L H P) (m : ℕ) : Per R n L H (P * ((m + 1 : ℕ) : O)) := by
  induction m with
  | zero => simpa using A
  | succ m ih => rw [mul_succ_right P (m + 1)]; exact ih.add K A

theorem le (K : Ctx R n L H w J) {P : O} (A : Per R n L H P) : P + L ≤ H := by
  conv_rhs => rw [← A.absorb]
  exact (add_le_add_iff_left _).2 K.LH

/-- `L` itself. -/
theorem first (K : Ctx R n L H w J) (hH : HardWall R H) : Per R n L H L := by
  have sh : ∀ a b, 0 < a → a ≤ b → ∀ j, 1 ≤ j → j ≤ n → (R j (L + a) (L + b) ↔ R j a b) :=
    fun a b a0 ab j j1 jn => min1_shiftN_iff K.hR K.hn K.base.m a0 ab j1 jn
  refine ⟨le_rfl, ?_, sh, ?_, ?_⟩
  · have LL : L + L ≤ H := K.greatest _ (K.base.close le_rfl K.base.reach)
    refine le_antisymm ?_ le_add_self
    by_contra c
    exact hH _ LL _ (not_le.1 c) ((sh L H K.base.pos K.LH 1 le_rfl K.n1).2 K.one)
  · intro x xL y yL r
    rcases xL.lt_or_eq with l | rfl
    · exact K.base.m x l (K.laws.between (K.base.two_one r) l.le yL.le)
    · exact Walls3LaneMin1Source.not_min1_of_rowTwo K.hR K.hn yL r K.base.m
  · intro x xL y yL r
    rcases xL.lt_or_eq with l | rfl
    · exact (K.base.m x l (K.laws.between r l.le yL.le)).elim
    · exact K.one
end Per

/-- Periods are cofinal below `Q`. -/
structure Cofp (R : Rows) (n : ℕ) (L H Q : O) (G : O → Prop) : Prop where
  LQ : L < Q
  prin : ∀ a < Q, ∀ b < Q, a + b < Q
  per : ∀ b < Q, ∃ P, b < P ∧ P < Q ∧ Per R n L H P ∧ G P

namespace Cofp
variable {Q : O} {G : O → Prop}
theorem QH (K : Ctx R n L H w J) (F : Cofp R n L H Q G) : Q ≤ H := by
  by_contra c
  obtain ⟨P, l, _, A, _⟩ := F.per H (not_le.1 c)
  exact (le_self_add.trans (A.le K)).not_gt l
theorem prof (K : Ctx R n L H w J) (F : Cofp R n L H Q G) : CrossProfile R n Q H := by
  refine ⟨fun x xQ y Qy yH => ⟨fun r => ?_, fun r => K.laws.between r (xQ.le.trans Qy) yH⟩, fun x xQ y Qy r => ?_⟩
  · obtain ⟨P, l, l', A, _⟩ := F.per x xQ
    exact A.reaches x l.le y (l'.trans_le Qy) r
  · obtain ⟨P, l, l', A, _⟩ := F.per x xQ
    exact A.cut x l.le y (l'.trans_le Qy) r

theorem bound (F : Cofp R n L H Q G) (X : Finset O) (h : ∀ x ∈ X, x < Q) :
    ∃ P, (∀ x ∈ X, x < P) ∧ P < Q ∧ Per R n L H P := by
  induction X using Finset.induction_on with
  | empty =>
    obtain ⟨P, _, l, A, _⟩ := F.per L F.LQ
    exact ⟨P, by simp, l, A⟩
  | insert a X _ ih =>
    obtain ⟨P, hP, PQ, _⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨P', l, l', A, _⟩ := F.per (max a P) (max_lt (h a (Finset.mem_insert_self _ _)) PQ)
    refine ⟨P', fun x hx => ?_, l', A⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (le_max_left _ _).trans_lt l
    · exact (hP x hx).trans ((le_max_right _ _).trans_lt l)

theorem reach (K : Ctx R n L H w J) (F : Cofp R n L H Q G) : R 1 Q H := by
  apply (rows1_iff_isoReflects K.hR K.n1 (F.QH K)).mpr
  intro X Y xQ yQ
  obtain ⟨P, XP, PQ, A⟩ := F.bound X xQ
  obtain ⟨g, gi, _, gL⟩ := (rows1_iff_isoReflects K.hR K.n1 K.LH).mp K.one ∅ Y (by simp)
    (fun y h => ⟨F.LQ.le.trans (yQ y h).1, (yQ y h).2⟩)
  simp only [Finset.empty_union] at gi
  let f (x : O) := if x < Q then x else P + (1 + g x)
  have fX : ∀ x ∈ X, f x = x := fun x h => if_pos (xQ x h)
  have fY : ∀ y ∈ Y, f y = P + (1 + g y) := fun y h => if_neg (yQ y h).1.not_gt
  have fQ : ∀ y ∈ Y, f y < Q := fun y h => by
    rw [fY y h]; exact F.prin _ PQ _ ((K.base.one_add_lt (gL y h)).trans F.LQ)
  have Pf : ∀ y ∈ Y, P < f y := fun y h => by
    rw [fY y h]; exact lt_add_of_pos_right _ (zero_lt_one.trans_le le_self_add)
  refine ⟨f, iso_of_pairs K.hR ?_, fX, fQ⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hy with hy | hy
    · rw [fX x hx, fX y hy]; exact ⟨xy, fun _ _ _ => Iff.rfl⟩
    · rw [fX x hx]
      refine ⟨(XP x hx).trans (Pf y hy), fun j j1 jn => ?_⟩
      rcases j1.eq_or_lt with rfl | j2
      · exact ⟨fun r => K.laws.between (A.reaches x (XP x hx).le _ (Pf y hy) r) xy.le (yQ y hy).2.le,
          fun r => K.laws.between (A.reaches x (XP x hx).le y (PQ.trans_le (yQ y hy).1) r) ((XP x hx).trans (Pf y hy)).le
            ((fQ y hy).le.trans (F.QH K))⟩
      · exact iff_of_false (fun r => A.cut x (XP x hx).le _ (Pf y hy) (K.down j2 jn r))
          (fun r => A.cut x (XP x hx).le y (PQ.trans_le (yQ y hy).1) (K.down j2 jn r))
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact ((((yQ x hx).1.trans_lt xy).not_gt (xQ y hy))).elim
    · rw [fY x hx, fY y hy]
      have l := gi.1 hx hy xy
      refine ⟨(add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 l), fun j j1 jn => ?_⟩
      rw [A.shift _ _ (zero_lt_one.trans_le le_self_add) ((add_le_add_iff_left _).2 l.le) j j1 jn,
        hardWall_shiftN K.hR K.hn K.base.wall_one l.le j1 jn]
      exact gi.2 x hx y hy j j1 jn
end Cofp

/-- No second-row relation to a point shortly after `T`, if the source `u ≤ T` is a limit of points followed by a copy of `[0, L)`. -/
theorem no_two (K : Ctx R n L H w J) {u T d : O}
    (room : ∀ x < u, ∃ c, x ≤ c ∧ (∀ a < L, c + a < u) ∧
      ∀ a b, 0 < a → a ≤ b → b < L → ∀ j, 1 ≤ j → j ≤ n → (R j (c + a) (c + b) ↔ R j a b))
    (d0 : 0 < d) (dL : d < L) (N : NoRow2Across R T d) : ¬ R 2 u (T + d) := by
  intro h
  obtain ⟨W, ⟨q, D, ⟨v, sat, vW⟩, least⟩, dW, WL⟩ := K.base.lim d dL
  let P : (ℕ → O) → Prop := fun v => v (q + 1) < v 0 ∧ SatPos R n q D (fun i => v i.val)
  obtain ⟨χ, χs, χP⟩ := RnGeneralWallShiftKappa.definableN (rows := R) (level := n) (N := q + 1 + 1) (by omega) Set.univ P (by
    intro u _ v _ s
    have lt : ∀ i < q + 1 + 1, ∀ j < q + 1 + 1, (u i < u j ↔ v i < v j) := fun i hi j hj => by
      rw [← not_le, ← not_le, (s j hj i hi).1]
    refine and_congr (lt _ (by omega) _ (by omega)) (and_congr ?_ ?_)
    · exact forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => lt _ (by omega) _ (by omega)
    · exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun r => imp_congr_right fun _ =>
        (s i (by omega) j (by omega)).2 _ (by omega) (by omega))
  have key := ((K.hR.2 2 (by decide) K.hn _ _).1 h).2 [1, q + 1] le_rfl 0 (.neg χ)
    (by simpa [OriginalProblems.Patterns.Matrix.inScope, Nat.add_comm, Nat.add_left_comm] using χs)
    (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
  rw [sigma_two, sigma_two] at key
  have ev : ∀ (y : Fin (q + 1) → O) (x : Fin 1 → O),
      (OriginalProblems.Patterns.Matrix.neg χ).eval R (· ≤ n) false (push (q + 1) y (push 1 x fun _ => 0)) ↔
        ¬ (x 0 < y 0 ∧ SatPos R n q D y) := by
    intro y x
    refine not_congr ((χP _ trivial).trans ?_)
    have e1 : push (q + 1) y (push 1 x fun _ => 0) (q + 1) = x 0 := by
      rw [RnGeneralWallShiftKappa.push_ge_N _ _ le_rfl, Nat.sub_self, RnGeneralWallShiftKappa.push_lt_N _ _ Nat.one_pos]; rfl
    have e2 : (fun i : Fin (q + 1) => push (q + 1) y (push 1 x fun _ => 0) i.val) = y := by
      funext i; rw [RnGeneralWallShiftKappa.push_lt_N _ _ i.2]
    have e3 : push (q + 1) y (push 1 x fun _ => 0) 0 = y 0 := by
      rw [RnGeneralWallShiftKappa.push_lt_N _ _ (Nat.succ_pos q)]; rfl
    show _ ∧ _ ↔ _
    rw [e1, e2, e3]
  obtain ⟨x, xu, hx⟩ := key.2 ⟨fun _ => T, fun _ => lt_add_of_pos_right _ d0, fun y yM => by
    rw [ev]
    rintro ⟨y0, ysat⟩
    have gt : ∀ i, T < y i := fun i => y0.trans_le (ysat.1.monotone (Fin.zero_le i))
    have ye : ∀ i, T + (y i - T) = y i := fun i => Ordinal.add_sub_cancel_of_le (gt i).le
    have small : ∀ i, y i - T < d := fun i => (add_lt_add_iff_left T).1 (by rw [ye]; exact yM i)
    have mono : StrictMono fun i => y i - T := fun i j ij =>
      (add_lt_add_iff_left T).1 (by simp only [ye]; exact ysat.1 ij)
    refine (least (fun i => y i - T) ⟨mono, fun i j r dd => ?_⟩).not_gt ((small _).trans dW)
    have rel := ysat.2 i j r dd
    have le := rowsN_le K.hR (by omega) rel
    rw [← ye i, ← ye j] at rel
    exact (mainStructuralLemmaN K.hR K.hn d N _ _ ((add_lt_add_iff_left T).1 (by simpa [ye] using gt i))
      ((add_le_add_iff_left T).1 (by rwa [ye, ye])) (small j).le _ (by omega) (by omega)).1 rel⟩
  obtain ⟨c, xc, fit, sh⟩ := room _ (xu 0)
  have vL : ∀ i, 1 + v i < L := fun i =>
    K.base.one_add_lt (((sat.1.monotone (Fin.le_last i)).trans_eq vW).trans_lt WL)
  have p1 : ∀ i, 0 < 1 + v i := fun i => zero_lt_one.trans_le le_self_add
  refine (ev _ x).1 (hx (fun i => c + (1 + v i)) fun i => fit _ (vL i)) ⟨?_, ?_, ?_⟩
  · exact xc.trans_lt (lt_add_of_pos_right _ (p1 _))
  · exact fun i j ij => (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (sat.1 ij))
  · intro i j r dd
    have rel := sat.2 i j r dd
    have le := rowsN_le K.hR (by omega) rel
    exact (sh _ _ (p1 i) ((add_le_add_iff_left _).2 le) (vL j) _ (by omega) (by omega)).2
      ((hardWall_shiftN K.hR K.hn K.base.wall_one le (by omega) (by omega)).2 rel)

#print axioms no_two
#print axioms Cofp.reach
end LogicUnity.CrossRepo.RoadWalls3Levels
