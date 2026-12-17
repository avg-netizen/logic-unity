import LogicUnity.CrossRepo.Wilken2021W50CriticalKappa

namespace LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa

noncomputable section

def IsLimitUpsilonRoot (a : O) : Prop := ∃ i, IsSuccLimit i ∧ a=upsilon i

/-- Def. 3.15 makes μ undefined at a limit υ-root, while λ has a rule. -/
def guardedMu (a : O) : Option O :=
  if IsEps a ∧ ¬ IsLimitUpsilonRoot a then some (segmentMu a) else none

/-- Successor roots retain the previously checked special case.
The added branch is the explicit limit υ-root rule of Def. 3.15. -/
def globalLambda (a : O) : O :=
  if h : IsLimitUpsilonRoot a then upsilon (h.choose+1)
  else segmentLambda a

theorem globalLambda_limit {l : O} (hl : IsSuccLimit l) :
    globalLambda (upsilon l)=upsilon (l+1) := by
  have ex : IsLimitUpsilonRoot (upsilon l) := ⟨l,hl,rfl⟩
  have eq : ex.choose=l := upsilon_strictMono.injective ex.choose_spec.2.symm
  rw [globalLambda,dif_pos ex,eq]

theorem guardedMu_limit {l : O} (hl : IsSuccLimit l) : guardedMu (upsilon l)=none := by
  have ex : IsLimitUpsilonRoot (upsilon l) := ⟨l,hl,rfl⟩
  simp [guardedMu,ex]

private theorem not_limit_of_succ (l : O) : ¬ IsLimitUpsilonRoot (upsilon (l+1)) := by
  rintro ⟨i,h,e⟩
  have eq : l+1=i := upsilon_strictMono.injective e
  rw [← eq] at h
  exact not_isSuccLimit_add_one l h

theorem globalLambda_successor (l : O) :
    globalLambda (upsilon (l+1))=upsilon (l+1+1) := by
  rw [globalLambda,dif_neg (not_limit_of_succ l),segmentLambda_endpoint,upsilon_add_one (l+1)]
  rw [max_eq_left (one_lt_of_eps (upsilon_succ_eps l)).le]

theorem guardedMu_successor (l : O) :
    guardedMu (upsilon (l+1))=some (segmentMu (upsilon (l+1))) := by
  exact if_pos ⟨upsilon_succ_eps l,not_limit_of_succ l⟩

theorem globalLambda_nonroot {a : O} (h : ¬ ∃ i, a=upsilon i) :
    globalLambda a=segmentLambda a := by
  exact dif_neg (fun ⟨i,_,e⟩ => h ⟨i,e⟩)

theorem globalLambda_core {a : O} (h : a< infOp 1) :
    globalLambda a=segmentLambda a := by
  apply dif_neg
  rintro ⟨i,hi,ea⟩
  have one_i : (1:O)≤ i := Order.one_le_iff_pos.2 hi.bot_lt
  have hlt : a< upsilon 1 := h.trans_eq upsilon_one.symm
  exact hlt.not_ge (ea.symm ▸ upsilon_strictMono.monotone one_i)

private theorem lambdaOp_self_base {a : O} (e : IsE1 a) :
    lambdaOp (baseΩ a) (baseΩ a) a=0 := by
  let L := baseLadder e
  have pos : (0:O) < thetaLimSup (baseΩ a) 1 :=
    (L.pos 1).trans (Omega_lt_thetaLimSup L 0)
  have e0 : thetaLim (baseΩ a) 0 0=a := (thetaLim_zero L 0).trans (baseΩ_zero a)
  have A : arg0 (baseΩ a) a=0 := by have h := arg0_thetaLim L pos; rw [e0] at h; exact h
  have d : argD (baseΩ a) a=0 := by simp [argD,A,lvl]
  have f : argE (baseΩ a) a=0 := by simp [argE,A]
  unfold lambdaOp
  rw [if_neg (not_ne_iff.2 d)]
  exact zetaDeg_eq_zero_iff.2 (Or.inr (Or.inl f))

theorem old_lambda_drops_limit {l : O} (hl : IsSuccLimit l) :
    segmentLambda (upsilon l)=0 := by
  have no : ¬ ∃ i, upsilon l=upsilon (i+1) := by
    rintro ⟨i,h⟩
    have e := upsilon_strictMono.injective h
    rw [e] at hl
    exact not_isSuccLimit_add_one i hl
  have seg : upsilonSeg (upsilon l)=(l,0) := by
    apply upsilonSeg_unique (Or.inr hl)
    · simp
    · simp only [Nat.cast_zero,add_zero]
      exact upsilon_strictMono (lt_add_one l)
  have eps : IsEps (upsilon l) := upsilon_eps l hl.bot_lt.ne'
  have fl : floorBase (upsilon l)=upsilon l := by
    simp [floorBase,seg,max_eq_left (one_lt_of_eps eps).le]
  rw [segmentLambda,if_neg no,fl]
  exact lambdaOp_self_base (.inr eps)

theorem corrected_limit_changes_value {l : O} (hl : IsSuccLimit l) :
    globalLambda (upsilon l) ≠ segmentLambda (upsilon l) := by
  rw [globalLambda_limit hl,old_lambda_drops_limit hl]
  exact ((zero_lt_one.trans (one_lt_of_eps (upsilon_succ_eps l)))).ne'

end
end LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints

open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
#print axioms globalLambda_limit
#print axioms guardedMu_limit
#print axioms globalLambda_successor
#print axioms guardedMu_successor
#print axioms globalLambda_nonroot
#print axioms globalLambda_core
#print axioms old_lambda_drops_limit
#print axioms corrected_limit_changes_value
