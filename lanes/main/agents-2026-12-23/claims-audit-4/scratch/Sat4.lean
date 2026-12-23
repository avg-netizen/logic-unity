import LogicUnity.CrossRepo.RoadCrossRootUniqHalf
import LogicUnity.CrossRepo.RoadCrossRootOpsEx
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open RawBLPWellFormed RawAffineTransient RawOrderedCopy
open LogicUnity.Lanes.AstraA8.Five (stable_M short_case)
namespace AuditSat4

/-- `canonZ` does not depend on the proof. -/
theorem canon_proof (P : Pat) (p p' : OrdZ P) : canonZ P p = canonZ P p' := rfl

/-- A tape of rank `ε_f`, `f < ω^ω`, with fewer rows than the tape of the class is not in the recursive class. -/
theorem short_not_class {f : NONote} (l : f.repr < (ω:Ordinal.{0})^(ω:Ordinal.{0})) {P : Pat} (r : HasRankRaw P (ε_ f.repr))
    (s : P.length < (stem++tapeS (.low f)).length) : ¬ TreeIn P := by
  intro h
  have ok : (Desc.low f).Ok := by simp [Desc.Ok]
  have d := tS_desc ok (.inl l)
  have c : canonS (stem ++ tapeS (.low f)) = some (stem ++ tapeS (.low f)) := canonS_some.mpr ⟨tS (.low f),.low f,rfl,d,rfl⟩
  have q : HasRankRaw (stem ++ tapeS (.low f)) (ε_ f.repr) := ((tS (.low f)).reads d).block.rank
  exact absurd (canonS_shortest c h q r) (not_le.mpr s)

/-- So the tapes of `half_nat` are outside the class. -/
theorem half_not_class {m : ℕ} (hm : 0 < m) : ∃ P : Pat, Valid P ∧ Stable P ∧ HasRankRaw P (ε_ ((2*m : ℕ):Ordinal.{0})) ∧ P.length = 2*m+7 ∧ ¬ TreeIn P := by
  obtain ⟨⟨P,v,s,r,_,e⟩,q⟩ := half_nat hm
  have rp : (NONote.ofNat (2*m)).repr = ((2*m : ℕ):Ordinal.{0}) := nat_repr _
  refine ⟨P,v,s,r,e,short_not_class (f:=NONote.ofNat (2*m)) ?_ (by rw [rp]; exact r) (by omega)⟩
  rw [rp]
  exact (natCast_lt_omega0 _).trans_le (left_le_opow _ omega0_pos)

theorem seed_not_class : ¬ TreeIn RankWidth.seed := by
  obtain ⟨_,_,r,_,a,b⟩ := seed_shorter
  exact short_not_class (f:=0) (opow_pos _ omega0_pos) r (by rw [a,b]; decide)
/-- The minimum of `family_least` is reached: the in-place block itself lies in the cone. -/
theorem least_reached {T : ℕ → Pat} {F : Ordinal.{0} → Ordinal.{0}} (g : Jumps T F) (n : ℕ) {t : Compose.Tm}
    (h : Compose.Tm.Nf t) (l : Compose.Tm.val t < powerLimit) : Reaches (family T n) (stem++Compose.Tm.pTape t) := by
  have q := (rootAt g n).1
  have w : Reaches (family T n) (stem++factorRows) :=
    reach_pre q ((List.prefix_append_right_inj _).mpr (List.prefix_append ..)) (by simp; omega)
  obtain ⟨Q,r,c,e,_⟩ := initial_nav factor_block (Compose.Tm.pTape_block h l) (Compose.Tm.pTape_place h l)
  refine (w.trans r).trans (.single ⟨0,?_⟩)
  simp only [rawStep,c]
  rw [← e]
  simp

/-- `ordZ_ranks` separates: some ranks of valid tapes are in the set, some are not. -/
theorem ranks_both : (∃ x, RankIn x) ∧ ∃ (P : Pat) (x : Ordinal.{0}), Valid P ∧ HasRankRaw P x ∧ ¬ RankIn x := by
  obtain ⟨P,p,x,r,v,q,_,n⟩ := square_leaves
  exact ⟨⟨x,P,p,r⟩,_,_,v,q,n⟩
end AuditSat4
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.AuditSat4.canon_proof
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.AuditSat4.short_not_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.AuditSat4.half_not_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.AuditSat4.seed_not_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.AuditSat4.least_reached
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.AuditSat4.ranks_both
