import LogicUnity.CrossRepo.RoadWeakBaseNtOrdSys
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndVal

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: the values and Γ

For `nt-order/PROOF.md`, section 4: what `RoadWeakBaseCovUpEndVal` does for ℓ and M_ℓ, here for Γ and M_Γ. In every model of RCA₀.
* `gam_low`: Γ is below each expression of a stage above 0. `qm_gam`, `qp_gam`: G([l]) and G([l, seed]) are below Γ if l is.
* `mgs_I`: one more atom in a sum. `mg_V0`, `mg_V1`, `mg_V2`: the values of the kinds 0, 1, 2 are in M_Γ. `mg_qm`, `mg_qp`: so are G([l]) and G([l, seed]).
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d l n p q r s u x : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob hiding V A V_def V_ne fn_V
open Cup (F I bd_I F_pos)
open Cue (V0 V1 V2 qm qp less mem_lt)
open Ntg

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Γ is below each expression of a stage above 0**, so below the values of the kinds 1 and 2. -/
theorem gam_low (h : 0 < hd u) : cE (gam : 𝔐.N) u = .lt := by
  have u0 : u ≠ 0 := by rintro rfl; rw [show hd (0 : 𝔐.N) = 0 from le_antisymm (hd_le _) _root_.zero_le] at h; exact lt_irrefl _ h
  exact less u0 h (less u0 h (cE_seed u0) (cE_seed u0) (bd_nil _)) (cE_seed u0) (bd_nil _)
theorem vf_gam : Cue.Vf (gam : 𝔐.N) := ⟨gam_ne, .inr ⟨hd_gam, by rw [t1_gam]; exact mv_ne _ _ _ _⟩⟩
theorem qm_gam (h : cE l gam = .lt) : cE (qm l) gam = .lt := (mem_lt vf_gam).mpr (bd_I.mpr ⟨h, bd_nil _⟩)
theorem qp_gam (h : cE l gam = .lt) : cE (qp l) gam = .lt := (mem_lt vf_gam).mpr (bd_I.mpr ⟨h, bd_I.mpr ⟨cE_seed gam_ne, bd_nil _⟩⟩)

/-! ### The values are in M_Γ -/

theorem mgs_co : Mgs (cons (at' d) s) ↔ (s = 0 ∨ cT (hd s) (at' d) ≠ .gt) ∧ Mg d ∧ Mgs s := by
  rw [mgs_iff, ST_cT, tl_cons, hd_cons]
  have o : op (cons (at' d) s) = d + 1 := by simp [op, at']
  have e : cons (at' d) s = tm (d + 1) 0 s := rfl
  rw [ato, o, pd_succ]
  simp [e, one_ne]
theorem mgs_I {d s : 𝔐.N} (h : Mg d) (k : Mgs s) : Mgs (I d s) := by
  unfold I
  refine strong1 (R := fun s => Mgs s → Mgs (Wob.ins (at' d) s)) (by rdd [sig_mgs.ap1, Wob.fn_ins.app2]) (fun s ih k => ?_) s k
  by_cases s0 : s = 0
  · rw [s0, Wob.ins_nil]; exact mgs_co.mpr ⟨.inl rfl, h, mgs_nil⟩
  by_cases c : cT (at' d) (hd s) = .gt
  · rw [Wob.ins_gt s0 c]; exact mgs_co.mpr ⟨.inr (by rw [cT_swap, c]; simp), h, k⟩
  · obtain ⟨o, e, b, a1, a2⟩ := (mgs_iff.mp k).resolve_left s0
    have eh : hd s = at' (ato s) := by
      have : hd s = cons (op s) 0 := by conv_lhs => rw [e]
                                        simp [tm]
      rw [this, at', ato, pd_add o]
    rw [Wob.ins_le s0 c, eh, mgs_co]
    refine ⟨.inr ?_, a1, ih _ (tl_lt s0) a2⟩
    rw [← eh]
    rcases hd_ins (at' d) (tl s) with q | ⟨n, q⟩ <;> rw [q]
    · exact c
    · rw [← ST_cT]; exact b.resolve_left n
theorem mg_gE (h : Mgs s) : Mg (gE s) := mg_mv.mpr ⟨.inl rfl, mg_seed, mg_seed, h⟩
theorem mg_V0 (h : Mgs a) (k : Mgs b) (m : Mgs r) : Mg (V0 a b r) := mg_mv.mpr ⟨.inl rfl, mg_gE h, mg_gE k, m⟩
theorem mg_V1 (k : Mgs b) (m : Mgs r) : Mg (V1 b r) := mg_mv.mpr ⟨.inr (.inl ⟨rfl, rfl⟩), mg_seed, mg_gE k, m⟩
theorem mg_V2 (h : Mg q) (k : cE q gam ≠ .gt) (m : Mgs r) : Mg (V2 q r) := mg_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, k⟩), mg_seed, h, m⟩
theorem mg_qm (h : Mg l) : Mg (qm l) := mg_gE (mgs_I h mgs_nil)
theorem mg_qp (h : Mg l) : Mg (qp l) := mg_gE (mgs_I h (mgs_I mg_seed mgs_nil))

end LogicUnity.CrossRepo.WeakBase.Gup
