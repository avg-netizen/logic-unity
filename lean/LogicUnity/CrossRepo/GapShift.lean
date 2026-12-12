import LogicUnity.CrossRepo.TowerShift
import LogicUnity.CrossRepo.ZetaBand

/-! Extend a prescribed initial assignment through the gap before the next
fixed point of the epsilon enumeration. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

private noncomputable def gapIndex (i : EpsilonAtom) : O :=
  (epsilon_in_range i.property).choose

private theorem gapIndex_spec (i : EpsilonAtom) : ε_ (gapIndex i) = i.val :=
  (epsilon_in_range i.property).choose_spec

/-- Preserve the given map through r. Above r, place each lifted index
after the image of r. -/
noncomputable def gapShift (H : O → O) (r : O) : ℕ → EpsilonAtom → O
  | 0, i => H i.val
  | n+1, i => if i.val ≤ r then H i.val
      else ε_ (H r + liftEps (gapShift H r n) (gapIndex i))

theorem gapShift_succ (H : O → O) (r : O) (n : ℕ) (i : O) (ri : r < ε_ i) :
    gapShift H r (n+1) ⟨ε_ i,omega0_opow_epsilon i⟩ =
      ε_ (H r + liftEps (gapShift H r n) i) := by
  have eq : gapIndex ⟨ε_ i,omega0_opow_epsilon i⟩ = i :=
    (isNormal_veblen 1).strictMono.injective (gapIndex_spec _)
  rw [gapShift,if_neg ri.not_ge,eq]

theorem gapShift_spec {H : O → O} {r : O} (hm : StrictMono (fun i : EpsilonAtom => H i.val))
    (he : ∀ i : EpsilonAtom,(ω:O)^H i.val=H i.val) (re : (ω:O)^r=r) (n : ℕ) :
    StrictMono (gapShift H r n) ∧ (∀ i,(ω:O)^(gapShift H r n i)=gapShift H r n i) ∧
    (∀ i,i.val ≤ r → gapShift H r n i=H i.val) := by
  have em : StrictMono (fun k : O => ε_ k) := (isNormal_veblen 1).strictMono
  have im : StrictMono gapIndex := by
    intro i j ij
    apply em.lt_iff_lt.mp
    rw [gapIndex_spec,gapIndex_spec]
    exact ij
  induction n with
  | zero => exact ⟨hm,he,fun _ _ => rfl⟩
  | succ n ih =>
    have lm := liftEps_mono ih.1 ih.2.1
    refine ⟨?_,?_,fun _ h => by rw [gapShift,if_pos h]⟩
    · intro i j ij
      rw [gapShift,gapShift]
      rcases le_or_gt j.val r with jr|rj
      · rw [if_pos ((show i.val < j.val from ij).le.trans jr),if_pos jr]
        exact hm ij
      rw [if_neg rj.not_ge]
      split_ifs with ir
      · have bound : H i.val ≤ H r := hm.monotone (show i ≤ ⟨r,re⟩ from ir)
        have pos := zero_le.trans_lt (lm (zero_le.trans_lt (im (show (⟨r,re⟩ : EpsilonAtom) < j from rj))))
        exact (bound.trans_lt (lt_add_of_pos_right _ pos)).trans_le (right_le_veblen 1 _)
      exact em (add_lt_add_right (lm (im ij)) _)
    · intro i
      rw [gapShift]
      split_ifs
      · exact he i
      · exact omega0_opow_epsilon _

theorem gapShift_stable (H : O → O) (r : O) (n : ℕ) (i : EpsilonAtom)
    (h : i.val ≤ epsStage r n) : gapShift H r (n+1) i=gapShift H r n i := by
  induction n generalizing i with
  | zero =>
    change i.val ≤ r at h
    simp only [gapShift,if_pos h]
  | succ n ih =>
    simp only [gapShift]
    split_ifs with ir
    · rfl
    rw [epsStage] at h
    have le : gapIndex i ≤ epsStage r n + 1 :=
      (isNormal_veblen 1).strictMono.le_iff_le.mp ((gapIndex_spec i).trans_le h)
    apply congrArg (fun k : O => ε_ (H r + k))
    apply EpsTerm.val_congr_support
    intro j hj
    have ji := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
    rw [EpsTerm.val_code] at ji
    apply ih j
    by_contra! lt
    have bad := (epsilon_is_limit j.property).isSuccPrelimit.succ_lt lt
    rw [succ_eq_add_one] at bad
    exact bad.not_ge (ji.trans le)

theorem gapShift_stable_le (H : O → O) (r : O) {n m : ℕ} (nm : n≤m)
    (i : EpsilonAtom) (h : i.val ≤ epsStage r n) :
    gapShift H r m i=gapShift H r n i := by
  induction nm with
  | refl => rfl
  | @step m le ih =>
    have mono : Monotone (epsStage r) := (strictMono_nat_of_lt_succ (epsStage_lt r)).monotone
    exact (gapShift_stable H r m i (h.trans (mono le))).trans ih

end LogicUnity.CrossRepo
