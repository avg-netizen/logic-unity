import LogicUnity.CrossRepo.RoadWalls3LevelsStep

/-! Hard walls by Veblen levels, part 5: the complete geometry of level `ζ`, and the next period.
* `level_rows`: complete geometries of all levels below `ζ` below `Q` give the targets `Q + L ξ` for all `ξ ≤ ζ`.
* `no_extra`: there is no later target. A later one would give, below `Q`, a point with `ζ` targets that reaches up to `Q`.
* `full_level`, `next_period`. -/
namespace LogicUnity.CrossRepo.RoadWalls3Levels
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open Walls3IsoCoreDownwardCofinal DotWalls3EpsilonRoof
open RnCarlsonRecurrence (NoRow2Across exists_add_opow_last)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open scoped Ordinal
open Classical
variable {R : Rows} {n : ℕ} {L H J : O} {w : O → O} {A Q ζ ξ : O} {Gd : O → Prop}

theorem level_rows (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (ζJ : ζ < J)
    (T : ∀ ξ < ζ, ∃ A, Full R n L H w A ξ ∧ A + L * (ξ + 1) < Q) : ∀ ξ ≤ ζ, Geo R n L H w Q ξ L := by
  intro ξ
  have e : ∀ {ξ}, ξ ≤ ζ → lastE ξ < J := fun h => ((lastE_le _).trans h).trans_lt ζJ
  induction ξ using Ordinal.limitRecOn with
  | zero => exact fun h => row K F (Geo.start K F) (e h)
  | add_one ξ ih =>
    intro h
    have l : ξ < ζ := (lt_add_one ξ).trans_le h
    obtain ⟨A, hA, AQ⟩ := T ξ l
    exact row K F ((ih l.le).next K F (e l.le) hA AQ) (e h)
  | limit ξ p ih => exact fun h => row K F (Geo.limit K F p fun η hη => ih η hη (hη.le.trans h)) (e h)

theorem real_congr (hR : presents (· ≤ n) false R) (hn : 2 ≤ n) {N : ℕ} {u v : ℕ → O}
    (s : RnGeneralWallShiftKappa.SameTypeN R n (N + 2) u v)
    (h : Real R n w ζ (u 1) (Finset.univ.image fun i : Fin (N + 1) => u (i.val + 1))) :
    Real R n w ζ (v 1) (Finset.univ.image fun i : Fin (N + 1) => v (i.val + 1)) := by
  let f : O → O := fun x => if h : ∃ i : Fin (N + 1), u (i.val + 1) = x then v (h.choose.val + 1) else 0
  have lt : ∀ i < N + 2, ∀ j < N + 2, (u i < u j ↔ v i < v j) := fun i hi j hj => by
    rw [← not_le, ← not_le, (s j hj i hi).1]
  have fu : ∀ i : Fin (N + 1), f (u (i.val + 1)) = v (i.val + 1) := fun i => by
    have h : ∃ j : Fin (N + 1), u (j.val + 1) = u (i.val + 1) := ⟨i, rfl⟩
    show (if h : ∃ j : Fin (N + 1), u (j.val + 1) = u (i.val + 1) then v (h.choose.val + 1) else 0) = _
    rw [dif_pos h]
    have a := s (h.choose.val + 1) (by omega) (i.val + 1) (by omega)
    have b := s (i.val + 1) (by omega) (h.choose.val + 1) (by omega)
    exact le_antisymm (a.1.1 h.choose_spec.le) (b.1.1 h.choose_spec.ge)
  have := h.map hR (f := f) (fun a ha b hb l => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
      rw [fu, fu]; exact (lt _ (by omega) _ (by omega)).1 l)
    (fun a ha b hb _ j j1 jn r => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hb
      rw [fu, fu]; exact ((s _ (by omega) _ (by omega)).2 j j1 jn).1 r) hn
  rw [Finset.image_image] at this
  have e : (f ∘ fun i : Fin (N + 1) => u (i.val + 1)) = fun i : Fin (N + 1) => v (i.val + 1) := funext fu
  rw [e] at this
  rwa [show f (u 1) = v 1 from fu ⟨0, by omega⟩] at this

/-- After `Q + L ζ + w (lastE ζ)` there is no target of `Q`. -/
theorem no_extra (K : Ctx R n L H w J) (F : Cofp R n L H Q (Cnt R n w J ζ)) (ζJ : ζ < J) (G : Geo R n L H w Q ζ L) :
    ∀ t, Q + wid L w ζ < t → ¬ R 2 Q t := by
  intro t ht rel
  obtain ⟨S, hS, low⟩ := exists_real K G ζJ
  let N := S.card
  let e : Fin N ≃ S := S.equivFin.symm
  let u : Fin (N + 1) → O := Fin.cons Q fun i => (e i : O)
  have uS : Finset.univ.image u = S := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hS.mem
      · exact (e i).2
    · intro ha
      exact ⟨Fin.succ (e.symm ⟨a, ha⟩), by simp [u]⟩
  let P : (ℕ → O) → Prop := fun v => Real R n w ζ (v 1) (Finset.univ.image fun i : Fin (N + 1) => v (i.val + 1)) ∧
    (v 1 ≤ v 0 → R 1 (v 1) (v 0))
  obtain ⟨χ, χs, χP⟩ := RnGeneralWallShiftKappa.definableN (rows := R) (level := n) (N := N + 2) (by omega) Set.univ P (by
    intro u _ v _ s
    have s' : RnGeneralWallShiftKappa.SameTypeN R n (N + 2) v u := fun i hi j hj =>
      ⟨(s i hi j hj).1.symm, fun k k1 kn => ((s i hi j hj).2 k k1 kn).symm⟩
    refine and_congr ⟨real_congr K.hR K.hn s, real_congr K.hR K.hn s'⟩ (imp_congr (s 1 (by omega) 0 (by omega)).1
      ((s 1 (by omega) 0 (by omega)).2 1 le_rfl K.n1)))
  have key := ((K.hR.2 2 (by decide) K.hn _ _).1 rel).2 [N + 1, 1] le_rfl 0 χ
    (by simpa [OriginalProblems.Patterns.Matrix.inScope, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using χs)
    (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
  rw [sigma_two, sigma_two] at key
  have ev : ∀ (x : Fin (N + 1) → O) (z : Fin 1 → O),
      χ.eval R (· ≤ n) false (push 1 z (push (N + 1) x fun _ => 0)) ↔
        Real R n w ζ (x 0) (Finset.univ.image x) ∧ (x 0 ≤ z 0 → R 1 (x 0) (z 0)) := by
    intro x z
    have ei : ∀ i : Fin (N + 1), push 1 z (push (N + 1) x fun _ => 0) (i.val + 1) = x i := fun i => by
      rw [RnGeneralWallShiftKappa.push_ge_N _ _ (by omega), show i.val + 1 - 1 = i.val by omega,
        RnGeneralWallShiftKappa.push_lt_N _ _ i.2]
    have e1 : push 1 z (push (N + 1) x fun _ => 0) 1 = x 0 := ei 0
    have e0 : push 1 z (push (N + 1) x fun _ => 0) 0 = z 0 := by
      rw [RnGeneralWallShiftKappa.push_lt_N _ _ Nat.one_pos]; rfl
    refine (χP _ trivial).trans ?_
    show Real R n w ζ _ (Finset.univ.image fun i : Fin (N + 1) => push 1 z (push (N + 1) x fun _ => 0) (i.val + 1)) ∧ _ ↔ _
    rw [show (fun i : Fin (N + 1) => push 1 z (push (N + 1) x fun _ => 0) (i.val + 1)) = x from funext ei, e1, e0]
  obtain ⟨x, xQ, hx⟩ := key.2 ⟨u, fun i => (low _ (by rw [← uS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans_lt ht,
    fun z zt => (ev _ _).2 ⟨by rw [uS]; exact hS, fun h => K.laws.between (K.base.two_one rel) h (zt 0).le⟩⟩
  obtain ⟨P, xP, PQ, X, C⟩ := F.per _ (xQ 0)
  have P1 : P + 1 < Q := F.prin _ PQ _ (by
    obtain ⟨y, l, l'⟩ := K.base.exists_gt K.base.pos
    exact ((Order.one_le_iff_pos.2 l).trans_lt l').trans F.LQ)
  have h := (ev x fun _ => P + 1).1 (hx _ fun _ => P1)
  exact C _ xP.le _ (lt_add_one P) (h.2 (xP.le.trans le_self_add)) ζ le_rfl ζJ _ h.1

/-- The complete geometry of level `ζ`. -/
theorem full_level (K : Ctx R n L H w J) (F : Cofp R n L H Q (Cnt R n w J ζ)) (p : 0 < ζ) (ζJ : ζ < J)
    (T : ∀ ξ < ζ, ∃ A, Full R n L H w A ξ ∧ A + L * (ξ + 1) < Q) : Full R n L H w Q ζ := by
  have G := level_rows K F ζJ T ζ le_rfl
  have eJ : lastE ζ < J := (lastE_le ζ).trans_lt ζJ
  have out := G.out K p eJ
  have wl := wid_lt K eJ
  have extra := no_extra K F ζJ G
  have Lw : L * ζ ≤ wid L w ζ := le_self_add
  have two : ∀ b, 0 < b → ∀ u ≤ Q + L * ζ, ¬ R 2 u (Q + L * ζ + b) := by
    intro b b0 u uT r
    rcases lt_or_ge b L with l | l
    · rcases lt_trichotomy u Q with h | rfl | h
      · exact G.prof.two u h _ (le_self_add.trans le_self_add) r
      · exact G.notgt ζ b (Or.inr ⟨rfl, l⟩) b0 r
      · rcases uT.lt_or_eq with h' | rfl
        · exact G.cut ζ le_rfl u h h' _ le_self_add (K.base.two_one r)
        · exact G.dead2 ζ b p (Or.inr ⟨rfl, l⟩) b0 r
    · have big : Q + wid L w ζ < Q + L * ζ + b := by
        rw [add_assoc, add_lt_add_iff_left]
        exact wl.trans_le (by rw [mul_add_one]; exact (add_le_add_iff_left _).2 l)
      rcases lt_trichotomy u Q with h | rfl | h
      · exact G.prof.two u h _ (le_self_add.trans le_self_add) r
      · exact extra _ big r
      · exact out u h (uT.trans ((add_le_add_iff_left _).2 Lw)) _ big (K.base.two_one r)
  intro B
  have sp : ∀ {η b : O}, Co L ζ B η b → Co L ζ L η b ∨ η = ζ := fun c => by
    rcases c with h | ⟨h, _⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  refine ⟨G.pos, G.prof, G.reach, ?_, G.cut, G.tgt, ?_, ?_, ?_⟩
  · intro η a b c a0 ab j j1 jn
    rcases sp c with c | rfl
    · exact G.shift η a b c a0 ab j j1 jn
    · refine mainStructuralLemmaN K.hR K.hn b ?_ a b a0 ab le_rfl j j1 jn
      intro u hu y uy _
      obtain ⟨d, rfl⟩ := exists_add_of_le uy.le
      exact two d (by simpa using uy) u hu
  · intro η b c b0
    rcases sp c with c | rfl
    · exact G.notgt η b c b0
    · exact two b b0 _ le_self_add
  · intro η b q c b0
    rcases sp c with c | rfl
    · exact G.dead2 η b q c b0
    · exact two b b0 _ le_rfl
  · intro η b q c b0
    rcases sp c with c | rfl
    · exact G.dead1 η b q c b0
    rcases lt_or_ge b L with l | l
    · exact G.dead1 η b q (Or.inr ⟨rfl, l⟩) b0
    · have wb := (K.wL _ eJ).trans_le l
      refine iff_of_false (fun r => ?_) wb.not_ge
      exact out (Q + L * η) (lt_add_of_pos_right _ (mul_pos K.base.pos q)) ((add_le_add_iff_left _).2 Lw) _
        (by rw [wid, ← add_assoc]; exact (add_lt_add_iff_left _).2 wb) r

theorem cap_le (K : Ctx R n L H w J) (F : Cofp R n L H Q Gd) (G : Geo R n L H w Q ζ L) (p : 0 < ζ) (ζJ : ζ < J) :
    Q + wid L w ζ ≤ H :=
  K.greatest _ (rowsN_trans K.hR le_rfl K.n1 (K.laws.between K.one F.LQ.le (F.QH K))
    (G.capReach K p ((lastE_le ζ).trans_lt ζJ)))

/-- After the complete geometry the structure begins again. -/
theorem next_period (K : Ctx R n L H w J) (F : Cofp R n L H Q (Cnt R n w J ζ)) (p : 0 < ζ) (ζJ : ζ < J)
    (G : Full R n L H w Q ζ) (abs : Q + wid L w ζ + H = H) :
    Per R n L H (Q + wid L w ζ) ∧ Cnt R n w J (ζ + 1) (Q + wid L w ζ) := by
  have eJ : lastE ζ < J := (lastE_le ζ).trans_lt ζJ
  have FS := G.after K p eJ
  have out := (G L).out K p eJ
  refine ⟨⟨F.LQ.le.trans le_self_add, abs, fun a b _ ab j j1 jn => FS.shift a b ab j j1 jn, ?_, ?_⟩, ?_⟩
  · intro x xc y cy r
    rcases lt_trichotomy x Q with l | rfl | l
    · exact (G L).prof.two x l y (le_self_add.trans cy.le) r
    · obtain ⟨b, rfl⟩ := exists_add_of_le (le_self_add.trans cy.le)
      exact FS.noafter b ((add_lt_add_iff_left _).1 cy) r
    · exact out x l xc y cy (K.base.two_one r)
  · intro x xc y cy r
    rcases lt_trichotomy x Q with l | rfl | l
    · obtain ⟨P, xP, PQ, X, _⟩ := F.per x l
      exact X.reaches x xP.le y (PQ.trans_le (le_self_add.trans cy.le)) r
    · exact (G L).reach
    · exact (out x l xc y cy r).elim
  · intro x xc y cy r η hη ηJ S hS
    rcases lt_trichotomy x Q with l | rfl | l
    · obtain ⟨P, xP, PQ, _, C⟩ := F.per x l
      exact C x xP.le y (PQ.trans_le (le_self_add.trans cy.le)) r η (le_self_add.trans hη) ηJ S hS
    · exact ((lt_add_one ζ).trans_le hη).not_ge (hS.low K G ζJ ηJ).1
    · exact out x l xc y cy r

#print axioms full_level
#print axioms next_period
end LogicUnity.CrossRepo.RoadWalls3Levels
