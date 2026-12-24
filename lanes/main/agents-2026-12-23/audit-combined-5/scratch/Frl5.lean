import LogicUnity.CrossRepo.RoadCrossRootMainBenchFrlRaw

/-! Scratch checks for `free-letters`. -/

namespace LogicUnity.CrossRepo.MainMeasFrl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt norm norm_dec norm_of_dec val val_norm)
open LogicUnity.CrossRepo.MainMeasSum (Tm val_append nrm)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPcl hiding Iso Is

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Sets of letters -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I]

/-- Letters without seeds, with the exponents 0, 2, 4. -/
def tb (a : ℕ) : Nm I := fn (2 * (a - 2))

variable {I}

/-- `no_least` without a seed. -/
theorem no_least0 : ∃ x : Fin 5 → (times r h).Iter I, StrictMono x ∧ Cf r h (range x) ∧
    ¬ ∃ z : Fin 5 → (times r h).Iter I, Same6 r h r h x z ∧ ∀ y : Fin 5 → (times r h).Iter I, Same6 r h r h x y → z ≤ y := by
  have U : Up (tb I) 5 := up_fn (I := I) (f := fun a => 2 * (a - 2)) (n := 5) fun a b ha hb l => by unfold S5 at ha hb; omega
  have P : NoP (tb I) 5 := fun a b c _ _ _ => by unfold tb; rw [pwn_fn]; omega
  refine ⟨tw r h 5 (tb I), tw_mono r h U, tw_cf r h U (by norm_num) rfl, ?_⟩
  rintro ⟨z, hz, le⟩
  -- the two copies
  have c1 := le _ (tw_same r h r h (U.alike (up_fn (I := I) (f := fun a => 2 * (a - 2)) (n := 5) fun a b ha hb l => by unfold S5 at ha hb; omega) P
    fun a b c _ _ _ => by rw [pwn_fn]; omega))
  have c2 := le _ (tw_same r h r h (U.alike (up_fn (I := I) (f := fun a => a - 1) (n := 5) fun a b ha hb l => by unfold S5 at ha hb; omega) P
    fun a b c _ hb _ => by rw [pwn_fn]; unfold S5 at hb; omega))
  -- the letters of z
  have ex (a : Fin 5) (la : 2 ≤ a.1) : ∃ t, nf t = t ∧ z a = ptx r h [[t]] := by
    have e := tw_let r h (t := tb I) la
    refine (letter_iff r h _).mp ⟨(hz 3 (by norm_num) (by norm_num) a a a).mp ?_, (hz 4 (by norm_num) (by norm_num) a a a).mp ?_⟩
    · change IndA r h _; rw [e]; exact indA_one r h _
    · change IndM r h _; rw [e]; exact indM_let r h _
  have lt {a b : Fin 5} (k : a < b) : z a < z b := (hz 0 (by norm_num) (by norm_num) a b b).mp (tw_mono r h U k)
  obtain ⟨x2, n2, e2⟩ := ex 2 le_rfl
  obtain ⟨x3, n3, e3⟩ := ex 3 (by decide)
  obtain ⟨x4, n4, e4⟩ := ex 4 (by decide)
  have below {a : Fin 5} {t : Nm I} (nt : nf t = t) (e : z a = ptx r h [[t]]) {m : ℕ} (k : z a ≤ ptx r h [[fn m]]) : ∃ s < m + 1, t = fn s := by
    refine below_fn nt ((let_lt r h _ _).mp ?_)
    rw [← e]; exact k.trans_lt ((let_lt r h _ _).mpr (fn_nlt (Nat.lt_succ_self m)))
  have fl {a b : Fin 5} (k : a < b) {s s' : ℕ} (e : z a = ptx r h [[fn s]]) (e' : z b = ptx r h [[fn s']]) : s < s' := by
    have := lt k
    rw [e, e', let_lt, nlt_lex] at this
    rcases this with c | ⟨-, c⟩
    · exact absurd c (lt_irrefl _)
    · rw [fn_val, fn_val] at c; exact_mod_cast c
  obtain ⟨s2, l2, rfl⟩ := below n2 e2 (m := 0) (by have := c1 2; rwa [tw_let r h le_rfl] at this)
  obtain ⟨s3, l3, rfl⟩ := below n3 e3 (m := 2) (by have := c1 3; rwa [tw_let r h (by decide)] at this)
  obtain ⟨s4, l4, rfl⟩ := below n4 e4 (m := 3) (by have := c2 4; rwa [tw_let r h (by decide)] at this)
  obtain rfl : s2 = 0 := by omega
  have k1 := fl (a := 2) (b := 3) (by decide) e2 e3
  have k2 := fl (a := 3) (b := 4) (by decide) e3 e4
  -- no powers
  have np (a b : Fin 5) (la : 2 ≤ a.1) (lb : 2 ≤ b.1) : ¬ PwT r h (z a) (z 2) (z b) := fun q => by
    have q := (hz 6 (by norm_num) (by norm_num) a 2 b).mpr q
    change PwT r h _ _ _ at q
    rw [tw_let r h la, tw_let r h (a := 2) le_rfl, tw_let r h lb] at q
    have q := (let_pw r h (U.nf _ ⟨la, a.2⟩) (U.nf 2 ⟨le_rfl, by norm_num⟩) (U.nf _ ⟨lb, b.2⟩)).mp q
    refine P a 2 b ⟨la, a.2⟩ ⟨le_rfl, by norm_num⟩ ⟨lb, b.2⟩ ?_
    rw [Pwn, U.nf _ ⟨la, a.2⟩, U.nf 2 ⟨le_rfl, by norm_num⟩, U.nf _ ⟨lb, b.2⟩]; exact q
  have pw (s : ℕ) : PwT r h (ptx r h [[fn (I := I) s]]) (ptx r h [[fn 0]]) (ptx r h [[fn (s+1)]]) := ⟨fn s, 0, rfl, rfl, by rw [mj_zero]⟩
  by_cases c : s3 = 1
  · subst c
    refine np 2 3 le_rfl (by decide) ?_
    rw [e2, e3]; exact pw 0
  · obtain rfl : s3 = 2 := by omega
    obtain rfl : s4 = 3 := by omega
    refine np 3 4 (by decide) (by decide) ?_
    rw [e2, e3, e4]; exact pw 2


end
end LogicUnity.CrossRepo.MainMeasFrl

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasFin (times)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasPcl (Cl)
open LogicUnity.CrossRepo.MainMeasFrl

universe u v

/-- **Without a sign for ω least copies fail in every world**, also without seeds. -/
theorem fro_not_least_any (w : Iterate.{u, v}) : ¬ fro.Least w := fun H => by
  obtain ⟨x, mx, C, no⟩ := no_least0 w.reg w.unc (I := w.I)
  obtain ⟨⟨p, S⟩, e, K⟩ := raw_all w mx (.inr C)
  obtain ⟨n, F⟩ := p
  have e : n = 5 := e
  subst e
  obtain ⟨z, hz, le⟩ := H ⟨(5, F), S⟩ ⟨x, (K w x).mpr fun _ _ _ _ _ _ => Iff.rfl⟩
  have s6 (y : Fin 5 → (times w.reg w.unc).Iter w.I) : Same6 w.reg w.unc w.reg w.unc x y ↔ fro.Copy ⟨(5, F), S⟩ w y := by
    refine Iff.trans ?_ (K w y).symm
    refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun k5 => forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
    rw [rel_relf _ _ k5, rel_relf _ _ k5]
  exact no ⟨z, (s6 z).mpr hz, fun y hy => le y ((s6 y).mp hy)⟩

/-- In a world without seeds the renamings do recover: `frl_shift_fails` needs its seed. -/
theorem shift_ok_empty (w : Iterate.{u, v}) [IsEmpty w.I] : ∀ g, frl.Carries w w g ↔ prd.Emb w w g := fun g => by
  refine (frl_recover w w g).trans ⟨?_, fun ⟨σ, hσ, e⟩ => shift_move w.reg w.unc w.reg w.unc hσ e⟩
  rintro ⟨e, u, he, H⟩
  refine ⟨e, he, fun N => (H N).trans (congrArg _ ?_)⟩
  refine List.map_congr_left fun L _ => List.map_congr_left fun t _ => ?_
  obtain ⟨_ | i, l⟩ := t
  exacts [rfl, isEmptyElim i]

#print axioms fro_not_least_any
#print axioms shift_ok_empty
#print axioms frl_passes
#print axioms frl_rep
#print axioms frl_seedless
#print axioms fro_not_least
#print axioms MainMeasFrl.move_iff
#print axioms MainMeasFrl.cl_moves_iff
end LogicUnity.CrossRepo.MainBench
