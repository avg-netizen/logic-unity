import LogicUnity.CrossRepo.RoadWeakBasePatLaw
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetMain
import LogicUnity.CrossRepo.RoadWeakBaseWoBackIff
import LogicUnity.CrossRepo.RoadWeakBaseFosList

/-!
# Patterns of resemblance of order 2 and Kruskal's theorem, part 6: the sentences, and what ACA₀ does not derive

* **`patSent`**: each sequence of patterns of resemblance of order 2 in which the ≤₂-height is at most 1 and each point has at most two <₂-successors (coded by the words of `Lw`) has a member that is covered by a later one.
* `foPat`, `gfPat`: the same for the patterns of the terms over c, g, h, f, and over c, g, f.
* RCA₀ derives patSent ⟹ foPat ⟹ gfPat, foPat ⟹ `foSent` and gfPat ⟹ `gfSent` (Kruskal's theorem for these terms).
* **`pat_not`**: ACA₀ with induction for all formulas (`SOx`), hence also ACA₀, derives none of the three sentences. Used: "no sequence of canonical codes descends" is not derivable there (`sox_nd`).
-/

namespace LogicUnity.CrossRepo.WeakBase.PatM
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 Ktc Kcn Uni

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### Formulas -/

def dAn : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => An (v 0 : 𝔐.N) (v 1) := by unfold An; dfr [dnth.app2]
def dBn : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => Bn (v 0 : 𝔐.N) (v 1) := by unfold Bn; dfr [dnth.app2]
def dCn : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => Cn (v 0 : 𝔐.N) (v 1) := by unfold Cn; dfr [dnth.app2]
def dR1 : Df (n := 3) (k := 0) fun 𝔐 _ v _ => R1 (v 0 : 𝔐.N) (v 1) (v 2) := by unfold R1; dfr [dAn.app2]
def dR2 : Df (n := 3) (k := 0) fun 𝔐 _ v _ => R2 (v 0 : 𝔐.N) (v 1) (v 2) := by unfold R2; dfr [dBn.app2, dCn.app2]
def dCv : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Cv (v 0 : 𝔐.N) (v 1) (v 2) := by unfold Cv; dfr [dnth.app2, dleng.app1, dR1.ap3, dR2.ap3]
def dCovM : Df (n := 2) (k := 0) fun 𝔐 _ v _ => CovM (v 0 : 𝔐.N) (v 1) := by unfold CovM; dfr [dCv.ap3]
def dPt : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Pt (v 0 : 𝔐.N) (v 1) (v 2) := by unfold Pt; dfr [dAn.app2, dBn.app2, dCn.app2]
def dLw : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Lw (v 0 : 𝔐.N) := by unfold Lw; dfr [dPt.ap3, dleng.app1]
open Classical in
def dW : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => W (v 0 : 𝔐.N) :=
  .rec1 (fun _ _ F t => if t = node 0 (t1 t) (t2 t) (t3 t) then wH (F (t1 t)) (F (t2 t)) else
    if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then wF (F (t1 t)) (F (t2 t)) (F (t3 t)) else if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then wG (F (t3 t)) else wC)
    (by unfold wH wF wG wC tr; dfr [dapp.app2, dleng.app1]) (fun _ _ t => t) (fun _ _ => .var 0) (fun _ _ => fn_W) (fun _ _ t => W_ex.choose_spec.2 t) fun _ _ G G' t h => by
      split_ifs with a b c
      · have h0 : t ≠ 0 := by rw [a]; exact node_ne _ _ _ _
        rw [h _ (t1_lt h0), h _ (t2_lt h0)]
      · have h0 : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
        rw [h _ (t1_lt h0), h _ (t2_lt h0), h _ (t3_lt h0)]
      · have h0 : t ≠ 0 := by rw [c]; exact node_ne _ _ _ _
        rw [h _ (t3_lt h0)]
      · rfl

/-! ### The sentences -/

def dWc : Df (n := 2) (k := 0) fun 𝔐 _ v _ => CovM (W (v 0 : 𝔐.N)) (W (v 1)) := .ap2 (P := fun _ _ x y => CovM x y) dCovM (dW.app1 (.var 0)) (dW.app1 (.var 1))
def dPat : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {w : 𝔐.N | Lw w} CovM := .good (P := fun _ _ w => Lw w) dLw dCovM
def dFoP : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {t : 𝔐.N | Fou t} fun s t => CovM (W s) (W t) := .good (P := fun _ _ t => Fou t) (E := fun _ _ s t => CovM (W s) (W t)) dFou dWc
def dGfP : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {t : 𝔐.N | Tgf t} fun s t => CovM (W s) (W t) := .good (P := fun _ _ t => Tgf t) (E := fun _ _ s t => CovM (W s) (W t)) dTgf dWc
/-- **The patterns of resemblance of order 2 with ≤₂-height at most 1 and at most two <₂-successors for each point are well-quasi-ordered by covering**: each sequence has a covered pair. -/
def patSent : Sentence := dPat.φ
/-- The same for the patterns of the terms over c, g, h, f: each sequence of terms has i < j with the pattern of t_i covered by that of t_j. -/
def foPat : Sentence := dFoP.φ
/-- The same for the terms over c, g, f. -/
def gfPat : Sentence := dGfP.φ
theorem tru_patSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 patSent ↔ GoodPairs {w : 𝔐.N | Lw w} CovM := dPat.tru_iff 𝔐
theorem tru_foPat (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 foPat ↔ GoodPairs {t : 𝔐.N | Fou t} fun s t => CovM (W s) (W t) := dFoP.tru_iff 𝔐
theorem tru_gfPat (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 gfPat ↔ GoodPairs {t : 𝔐.N | Tgf t} fun s t => CovM (W s) (W t) := dGfP.tru_iff 𝔐

/-! ### Derivations in RCA₀ -/

theorem pat_foPat_prv : Prv RCA (patSent ⟹ foPat) := prv_imp dPat dFoP fun 𝔐 _ w F f d => by
  obtain ⟨G, g, e⟩ := comp_fun f fn_W
  obtain ⟨i, j, l, k⟩ := w G g fun n => by rw [e]; exact W_law (d n)
  exact ⟨i, j, l, by rw [e, e] at k; exact k⟩
theorem foPat_gfPat_prv : Prv RCA (foPat ⟹ gfPat) := prv_imp dFoP dGfP fun 𝔐 _ w => good_sub w fun _ => gf_fo
/-- **RCA₀ derives: if the patterns of the terms over c, g, h, f are well-quasi-ordered by covering, then Kruskal's theorem holds for these terms.** -/
theorem foPat_fo_prv : Prv RCA (foPat ⟹ foSent) := prv_imp dFoP dGfo fun 𝔐 _ w F f d => by
  obtain ⟨i, j, l, k⟩ := w F f d
  exact ⟨i, j, l, emb_of_cov (d i) (d j) k⟩
/-- The same for the terms over c, g, f. -/
theorem gfPat_gf_prv : Prv RCA (gfPat ⟹ gfSent) := prv_imp dGfP dGgf fun 𝔐 _ w F f d => by
  obtain ⟨i, j, l, k⟩ := w F f d
  exact ⟨i, j, l, emb_of_cov (gf_fo (d i)) (gf_fo (d j)) k⟩
/-- **RCA₀ derives: `patSent` implies Kruskal's theorem for the terms over c, g, h, f.** -/
theorem pat_fo_prv : Prv RCA (patSent ⟹ foSent) := prv_imp dPat dGfo fun 𝔐 _ w F f d => by
  obtain ⟨G, g, e⟩ := comp_fun f fn_W
  obtain ⟨i, j, l, k⟩ := w G g fun n => by rw [e]; exact W_law (d n)
  exact ⟨i, j, l, emb_of_cov (d i) (d j) (by rw [e, e] at k; exact k)⟩

/-! ### What is not derivable -/

/-- **ACA₀ with induction for all formulas derives none of the three sentences.** -/
theorem pat_not : ¬ Prv Unprov.SOx patSent ∧ ¬ Prv Unprov.SOx foPat ∧ ¬ Prv Unprov.SOx gfPat := by
  have a : ¬ Prv Unprov.SOx gfPat := fun p => Gts.Unp.sox_nd.1 (Gts.Unp.sox_mp Uni.gf_nd_prv (Gts.Unp.sox_mp gfPat_gf_prv p))
  have b : ¬ Prv Unprov.SOx foPat := fun p => a (Gts.Unp.sox_mp foPat_gfPat_prv p)
  exact ⟨fun p => b (Gts.Unp.sox_mp pat_foPat_prv p), b, a⟩
/-- **ACA₀ derives none of them.** -/
theorem pat_not_aca : ¬ Prv ACA patSent ∧ ¬ Prv ACA foPat ∧ ¬ Prv ACA gfPat :=
  ⟨fun p => pat_not.1 (Unprov.Prv.mono Set.subset_union_left p), fun p => pat_not.2.1 (Unprov.Prv.mono Set.subset_union_left p), fun p => pat_not.2.2 (Unprov.Prv.mono Set.subset_union_left p)⟩
end
end LogicUnity.CrossRepo.WeakBase.PatM
