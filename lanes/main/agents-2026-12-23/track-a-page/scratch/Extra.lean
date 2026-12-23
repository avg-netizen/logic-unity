import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwoMove
import LogicUnity.CrossRepo.RoadCrossRootMainTrackExtOrd

/-! For `lanes/main/track-a/EXPOSITION.md`: the numbers in the examples, and three small theorems copied from `audit-19/scratch/VacTrack.lean`
(`back_iff`, `marks_in`, `common_single`). -/
namespace LogicUnity.CrossRepo.MainTrack.Page
set_option autoImplicit false
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
universe u v

/-! ### Numbers -/
section
variable (H : Leveled)

theorem index_is {c : Code} {k : ℕ} (p : residue k c = 2^k) (q : residue (k+1) c ≠ 2^(k+1)) : index H c = k :=
  le_antisymm (by by_contra h; exact q ((zero_iff H _ c).mpr (by omega))) ((zero_iff H k c).mp p)

/-- An entry of the table with N elements. -/
theorem entry {N a b v : ℕ} (ha : 0 < a) (haN : a ≤ N) (hb : 0 < b) (hbN : b ≤ N)
    (hr : Proofs.III25.readTable N (Proofs.III25.candidateRows N) a b = some v) : Proofs.III25.value N a b = v :=
  Option.some.inj ((Proofs.III25.candidateRows_lookup ha haN hb hbN).symm.trans hr)

theorem num {k n : ℕ} (h : n ≤ k) : residue k (numeral n) = 2^n := by
  rw [numeral,residue_pure,dyadic_eval]
  exact Proofs.III25.positiveResidue_identity (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) h)

theorem first_entry (k : ℕ) (h : 1 < 2^k) : Proofs.III25.value (2^k) 1 1 = 2 :=
  (Proofs.III25.value_source _).first Nat.one_pos h

/-- The omission of i on the critical point n, from two entries: a and b are the residues of uᵢ in the tables with K = 2^k and L = 2^(k+1)
elements. -/
theorem slot_is {i n : ℕ} (k K L N a b v : ℕ) (hK : 2^k = K) (hL : 2^(k+1) = L) (hN : 2^n = N) (hn : n ≤ k)
    (ha : residue k (orbitWord i) = a) (hb : residue (k+1) (orbitWord i) = b)
    (p : Proofs.III25.value K a N = K) (q : Proofs.III25.value L b N = v) (ne : v ≠ L) :
    slot H i n = k := by
  subst hK hL hN
  rw [slot_index]
  refine index_is H ?_ ?_
  · change Proofs.III25.value (2^k) (residue k (orbitWord i)) (residue k (numeral n)) = _
    rw [num hn,ha]; exact p
  · change Proofs.III25.value (2^(k+1)) (residue (k+1) (orbitWord i)) (residue (k+1) (numeral n)) ≠ _
    rw [num (hn.trans (Nat.le_succ _)),hb,q]; exact ne

theorem r0 (k : ℕ) : residue k (orbitWord 0) = 1 := rfl
theorem r1 (k : ℕ) (h : 1 < 2^k) : residue k (orbitWord 1) = 2 := first_entry k h
theorem r2 {k K v : ℕ} (hK : 2^k = K) (h : 1 < K) (e : Proofs.III25.value K 1 2 = v) : residue k (orbitWord 2) = v := by
  subst hK
  change Proofs.III25.value (2^k) 1 (Proofs.III25.value (2^k) 1 1) = v
  rw [first_entry k h,e]

set_option maxRecDepth 30000
macro "ent" : tactic => `(tactic| exact entry (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

/-- The generator u₀ sends the critical points 0, 1, 2 to 1, 2, 4. -/
theorem omit_zero : slot H 0 0 = 1 ∧ slot H 0 1 = 2 ∧ slot H 0 2 = 4 :=
  ⟨slot_is H 1 2 4 1 1 1 2 rfl rfl rfl (by decide) (r0 _) (r0 _) (by ent) (by ent) (by decide),
    slot_is H 2 4 8 2 1 1 4 rfl rfl rfl (by decide) (r0 _) (r0 _) (by ent) (by ent) (by decide),
    slot_is H 4 16 32 4 1 1 16 rfl rfl rfl (by decide) (r0 _) (r0 _) (by ent) (by ent) (by decide)⟩

/-- u₁ sends 0, 1 to 0, 2. -/
theorem omit_one : slot H 1 0 = 0 ∧ slot H 1 1 = 2 := by
  constructor
  · rw [slot_eq_point,point_fixed]
    have : index H (orbitWord 1) = 1 := index_is H (by rw [r1 1 (by decide)]; rfl) (by rw [r1 2 (by decide)]; decide)
    omega
  · exact slot_is H 2 4 8 2 2 2 4 rfl rfl rfl (by decide) (r1 2 (by decide)) (r1 3 (by decide)) (by ent) (by ent) (by decide)

theorem word_kappa (i : ℕ) : index H (orbitWord i) = kappa (initial H) (root H) i := by
  rw [← crit_build,build,eval_orbit,crit_uWord]

/-- The omission of 1 sends the critical point 3 to 6, that of 2 sends it to 5, that of i ≥ 3 fixes it. -/
theorem omit_three : slot H 1 3 = 6 ∧ slot H 2 3 = 5 ∧ ∀ i, 3 ≤ i → slot H i 3 = 3 := by
  refine ⟨slot_is H 6 64 128 8 2 2 64 rfl rfl rfl (by decide) (r1 6 (by decide)) (r1 7 (by decide)) (by ent) (by ent) (by decide),
    slot_is H 5 32 64 8 12 12 32 rfl rfl rfl (by decide) (r2 rfl (by decide) (by ent)) (r2 rfl (by decide) (by ent)) (by ent) (by ent) (by decide),?_⟩
  intro i hi
  have two : index H (orbitWord 2) = 2 := index_is H ((r2 (K:=4) rfl (by decide) (by ent)).trans rfl)
    (by rw [r2 (K:=8) (v:=4) rfl (by decide) (by ent)]; decide)
  have three : index H (orbitWord 3) = 4 := by
    change index H (.app .gen (orbitWord 2)) = 4
    rw [index_app,two]
    have := (omit_zero H).2.2
    rwa [slot_eq_point] at this
  rw [word_kappa] at three
  have := (kappa_strictMono (initial H) (root H)).monotone hi
  rw [slot_eq_point,point_fixed,word_kappa]
  omega

/-- The mark 3 depends on the positions 0, 1, 2 and on no others; the mark 0 on the position 0 only. -/
theorem supp_three : (points H).supp (show ℕ from 3) = {0,1,2} ∧ (points H).supp (show ℕ from 0) = {0} := by
  obtain ⟨a,b,c⟩ := omit_three H
  have d := third_support H
  constructor
  · ext i
    change slot H i 3 ≠ slot H (i+1) 3 ↔ i = 0 ∨ i = 1 ∨ i = 2
    match i with
    | 0 => simpa using d.1
    | 1 => simpa using d.2
    | 2 => rw [b,c 3 le_rfl]; simp
    | i+3 => rw [c _ (by omega),c _ (by omega)]; simp
  · ext i
    change slot H i 0 ≠ slot H (i+1) 0 ↔ i = 0
    have z (i : ℕ) : slot H (i+1) 0 = 0 := by
      rw [slot_eq_point,point_fixed,word_kappa]
      exact (Nat.zero_le _).trans_lt (kappa_strictMono (initial H) (root H) (Nat.succ_pos i))
    match i with
    | 0 => rw [z,(omit_zero H).1]; simp
    | i+1 => rw [z,z]; simp

/-- The examples to the laws of faces and of reuse: both sides are the mark 2. -/
theorem two_ways : slot H 0 (slot H 0 0) = 2 ∧ slot H 1 (slot H 0 0) = 2 ∧ slot H 0 (point H .gen 0) = 2 ∧
    point H (.app (orbitWord 0) .gen) (slot H 0 0) = 2 := by
  have g : point H .gen 0 = 1 := (slot_eq_point H 0 0).symm.trans (omit_zero H).1
  have h : point H (.app (orbitWord 0) .gen) 1 = 2 := (slot_eq_point H 1 1).symm.trans (omit_one H).2
  refine ⟨?_,?_,?_,?_⟩
  · rw [(omit_zero H).1,(omit_zero H).2.1]
  · rw [(omit_zero H).1,(omit_one H).2]
  · rw [g,(omit_zero H).2.1]
  · rw [(omit_zero H).1,h]
end

/-- The idempotent number 1 in the tables with 2, 4, 8, 16 elements. -/
theorem edge_one : (RealizeLaverLimit.edge 1).val 1 = 2 ∧ (RealizeLaverLimit.edge 1).val 2 = 2 ∧
    (RealizeLaverLimit.edge 1).val 3 = 6 ∧ (RealizeLaverLimit.edge 1).val 4 = 14 := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [RealizeLaverLimit.edge]

/-! ### Three small theorems of audit 19 -/
section
variable {H : Leveled}

/-- `Common` holds iff it holds for each family alone. -/
theorem common_single {ι : Type v} (F : ι → Family.{u}) :
    Common H F ↔ ∀ i, Common H (fun _ : Unit => F i) := by
  simp only [common_iff]; exact ⟨fun h i _ => h i, fun h i => h i ()⟩

/-- Every family with the laws contains the marks. -/
theorem marks_in {F : Family.{u}} (T : Laws H F) : IsMap (points H) F F.mark :=
  IsMap.cancel (critical_laws H) (points_map H) T.into_map fun n => T.into_map.mark n

/-- A map from the critical names to one of the other three families exists iff the open question has the answer yes. -/
theorem back_iff (k : {k : Kind // k ≠ .dilators}) :
    (∃ f, IsMap (critical H) (three H k) f) ↔ Limit.Exact (D := initial H) (root H) := by
  have marked (x : (three H k).Name) : ∃ n, (three H k).same x ((three H k).mark n) := by
    obtain ⟨k, h⟩ := k
    cases k with
    | patterns => exact pins_marks H x
    | tables => exact tables_marks H x
    | idempotents => exact idempotents_marks H x
    | dilators => exact (h rfl).elim
  have T := four_laws H k.val
  have K := critical_laws H
  constructor
  · rintro ⟨f, m⟩
    apply (Limit.onto_iff (D := initial H) (root H)).mp
    intro y
    obtain ⟨n, e⟩ := marked (f y)
    exact ⟨n, Eq.symm ((m.same _ _).mp (T.equiv.trans e (T.equiv.symm (m.mark n))))⟩
  · intro h
    have on := (Limit.onto_iff (D := initial H) (root H)).mpr h
    choose g hg using on
    have self : IsMap (critical H) (critical H) id := ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => Iff.rfl⟩
    exact ⟨fun y => (three H k).mark (g y), IsMap.cancel K self T.into_map fun y => (T.into_map.mark (g y)).trans (hg y)⟩
end

end LogicUnity.CrossRepo.MainTrack.Page
