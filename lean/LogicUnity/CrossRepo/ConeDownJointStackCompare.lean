import LogicUnity.CrossRepo.ConeDownJointStackTerms

/-!
# Strict comparison of the original Buchholz terms

As in ConeBuchholzNCardinal, compare both kinds of term by combined
weight. At equal indices simultaneous visibility gives strictness in
the whole nested sequence. No comparison of the numerical values of
the two systems of collapsing functions is used.
-/

namespace LogicUnity.CrossRepo.ConeDownJointStack
open Ordinal
open O6Gain2 (E ep plus pow big)
open ConeBuchholzNCardinal
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal
private abbrev O := Ordinal.{0}
variable {N i j k : ℕ} {a b u v x y : O}
open DotBuchholzReferenceSource
open DotBuchholzReference
variable {t : Term} {p : PTerm}
theorem compare_aux (N : ℕ) : ∀ M,
    (∀ a b : PTerm, a.wt + b.wt ≤ M →
      IsOTPBelow (.fin N) a → IsOTPBelow (.fin N) b →
      PLT a b → entry N a < entry N b) ∧
    (∀ a b : Term, Term.wt a + Term.wt b ≤ M →
      IsOTBelow (.fin N) a → IsOTBelow (.fin N) b →
      TLT a b → reading N a < reading N b) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun a _ h => by cases a; simp [PTerm.wt] at h, fun a b h _ _ hlt => ?_⟩
    cases b with
    | nil => exact False.elim (not_TLT_nil a hlt)
    | cons _ _ => simp [Term.wt] at h
  | succ M ih =>
    have hP : ∀ a b : PTerm, a.wt + b.wt ≤ M + 1 →
        IsOTPBelow (.fin N) a → IsOTPBelow (.fin N) b →
        PLT a b → entry N a < entry N b := by
      intro a b hwt ha hb hlt
      cases a with | D u as =>
      cases b with | D v bs =>
      cases u with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ ha.2.1)
      | fin ku =>
        cases v with
        | omega => exact False.elim (OrdIdx.not_omega_lt _ hb.2.1)
        | fin kv =>
          have hku := (OrdIdx.fin_lt_fin ku N).mp ha.2.1
          have hkv := (OrdIdx.fin_lt_fin kv N).mp hb.2.1
          rw [PLT_iff] at hlt
          rcases hlt with huv | ⟨heq,hab⟩
          · exact separate ((OrdIdx.fin_lt_fin ku kv).mp huv) hkv _ _
          injection heq with e
          subst kv
          simp only [PTerm.wt] at hwt
          have u : reading N as < reading N bs :=
            ih.2 as bs (by omega) ⟨ha.1.1,ha.2.2⟩ ⟨hb.1.1,hb.2.2⟩ hab
          have v : Visible N ku (reading N bs) (reading N as) := by
            apply (visible hku (reading N bs) (Term.wt as)).2 as le_rfl ⟨ha.1.1,ha.2.2⟩
            intro c hc s g
            exact ih.2 c bs (by omega) g ⟨hb.1.1,hb.2.2⟩ (TLT_trans (ha.1.2 c hc) hab)
          exact v.strict u
    refine ⟨hP, fun a b hwt ha hb hlt => ?_⟩
    cases a with
    | nil =>
      cases b with
      | nil => exact False.elim (not_TLT_nil [] hlt)
      | cons y ys =>
        exact (entry_spec hb.2.1).1.trans_le le_self_add
    | cons x xs =>
      cases b with
      | nil => exact False.elim (not_TLT_nil _ hlt)
      | cons y ys =>
        simp only [Term.wt] at hwt
        rw [TLT_cons_cons] at hlt
        rcases hlt with hxy | ⟨rfl, hxs⟩
        · have hxy_val : entry N x < entry N y :=
            hP x y (by omega) ⟨ha.1.1, ha.2.1⟩ ⟨hb.1.1, hb.2.1⟩ hxy
          have hxs_lt : reading N xs < entry N y := by
            apply reading_lt (entry_spec hb.2.1).2.1
            intro z hz
            have hz_sub : z.SubscriptsLt (.fin N) := Term.subscriptsLt_mem ha.2.2 hz
            have hz_ot : IsOTP z := isOT_mem ha.1.2.1 hz
            have hz_le : PLE z x := ha.1.2.2 z hz
            have hz_lt : PLT z y := by
              rcases hz_le with hzx | rfl
              · exact PLT_trans hzx hxy
              · exact hxy
            have hz_wt : z.wt ≤ Term.wt xs := by
              clear hz_sub hz_ot hz_le hz_lt hxy hxy_val ha hb hwt
              induction xs with
              | nil => simp at hz
              | cons w ws ihw =>
                rcases List.mem_cons.mp hz with rfl | hz'
                · simp [Term.wt]; omega
                · have := ihw hz'; simp [Term.wt]; omega
            exact hP z y (by omega) ⟨hz_ot, hz_sub⟩ ⟨hb.1.1, hb.2.1⟩ hz_lt
          exact (E_isPrincipal_add (entry_spec hb.2.1).2.1 hxy_val hxs_lt).trans_le le_self_add
        · exact (add_lt_add_iff_left (entry N x)).mpr
            (ih.2 xs ys (by omega) ⟨ha.1.2.1, ha.2.2⟩ ⟨hb.1.2.1, hb.2.2⟩ hxs)

theorem compare_terms (N : ℕ) {a b : Term}
    (ha : IsOTBelow (.fin N) a) (hb : IsOTBelow (.fin N) b)
    (hlt : TLT a b) : reading N a < reading N b :=
  (compare_aux N (Term.wt a + Term.wt b)).2 a b le_rfl ha hb hlt



end LogicUnity.CrossRepo.ConeDownJointStack

#print axioms LogicUnity.CrossRepo.ConeDownJointStack.compare_aux
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.compare_terms

