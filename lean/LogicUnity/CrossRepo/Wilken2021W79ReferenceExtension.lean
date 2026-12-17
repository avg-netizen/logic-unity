import LogicUnity.CrossRepo.Wilken2021W78AllUnitGlobalCaps
import LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents

namespace LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
  (epsilon_delta_ne_zero epsilon_in_lambda_is_mu_reference)
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (nu_domain)
noncomputable section

/-- A reference list with its actual active base, also recording the
implicit base when the list is empty. -/
inductive Anchored (l : O) : List O → O → Prop where
  | root (m : ℕ) : Anchored l (segPrefix l m) (max (upsilon (l+(m:O))) 1)
  | inner (m : ℕ) {s : List O} {a : O} :
      RefEnd (max (upsilon (l+(m:O))) 1) s a → Anchored l (segPrefix l m++s) a

def ceiling (a : O) : O := if a=1 then infOp 1 else globalLambda a

theorem anchored_rs {l a : O} {r : List O} (L : l=0 ∨ IsSuccLimit l)
    (H : Anchored l r a) : IsLamRS l r := by
  cases H with
  | root m => exact ⟨L,m,[],by simp,.inl rfl⟩
  | inner m h => exact ⟨L,m,_,rfl,.inr ⟨_,h⟩⟩

theorem anchored_last {l a : O} {r : List O} (H : Anchored l r a) (nonempty : r≠[]) :
    r.getLast?=some a := by
  cases H with
  | root m =>
    cases m with
    | zero => exact (nonempty rfl).elim
    | succ n =>
      rw [segPrefix,List.getLast?_concat,max_eq_left]
      · simp [Nat.cast_succ,add_assoc]
      · simpa [Nat.cast_succ,add_assoc] using (one_lt_of_eps (upsilon_succ_eps (l+(n:O)))).le
  | inner m h =>
    rw [List.getLast?_append,h.facts.1]
    rfl

theorem root_ceiling {l : O} (L : l=0 ∨ IsSuccLimit l) (m : ℕ) :
    ceiling (max (upsilon (l+(m:O))) 1) = upsilon (l+(m:O)+1) := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    rcases L with rfl|lim
    · simp [ceiling,upsilon_zero,upsilon_one]
    · have E := one_lt_of_eps (upsilon_eps _ lim.bot_lt.ne')
      rw [max_eq_left E.le,ceiling,if_neg E.ne',globalLambda_limit lim]
  | succ n =>
    simp only [Nat.cast_succ,← add_assoc]
    have E := one_lt_of_eps (upsilon_succ_eps (l+(n:O)))
    rw [max_eq_left E.le,ceiling,if_neg E.ne',globalLambda_successor]

private theorem interior_ceiling {l a : O} {m : ℕ}
    (L : l=0 ∨ IsSuccLimit l)
    (lo : max (upsilon (l+(m:O))) 1 < a)
    (hi : a < infOp (max (upsilon (l+(m:O))) 1)) :
    ceiling a=lambdaOp (baseΩ (max (upsilon (l+(m:O))) 1)) (baseΩ a) a := by
  have ulo := (le_max_left _ _).trans_lt lo
  have uhi := hi.trans_eq (upsilon_add_one (l+(m:O))).symm
  have ne : ¬∃ i, a=upsilon i := by
    rintro ⟨i,eq⟩
    rw [eq] at ulo uhi
    exact (upsilon_strictMono.lt_iff_lt.1 ulo).not_ge
      (Order.lt_add_one_iff.1 (upsilon_strictMono.lt_iff_lt.1 uhi))
  have seg := upsilonSeg_unique L ulo.le uhi
  have H : 1 < a := (le_max_right _ _).trans_lt lo
  rw [ceiling,if_neg H.ne',globalLambda_nonroot ne,LogicUnity.CrossRepo.Wilken2021W50CriticalKappa.segmentLambda,
    if_neg (fun ⟨i,h⟩ => ne ⟨i+1,h⟩)]
  simp [LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.floorBase,seg]

theorem anchored_extend {l a b : O} {r : List O} (L : l=0 ∨ IsSuccLimit l)
    (H : Anchored l r a) (ab : a < b) (be : IsEps b) (bd : b ≤ ceiling a) :
    Anchored l (r++[b]) b := by
  cases H with
  | root m =>
    rw [root_ceiling L m] at bd
    rcases bd.eq_or_lt with e | u
    · have E := one_lt_of_eps (upsilon_succ_eps (l+(m:O)))
      have bb : max (upsilon (l+((m+1:ℕ):O))) 1=b := by
        rw [Nat.cast_succ,← add_assoc,max_eq_left E.le,e]
      have r' : segPrefix l (m+1)=segPrefix l m++[b] := by rw [segPrefix,e]
      exact r' ▸ bb ▸ Anchored.root m.succ
    · have i : b < infOp (max (upsilon (l+(m:O))) 1) := u.trans_eq (upsilon_add_one _)
      exact .inner m (.first ab be i)
  | @inner m s a h =>
    let T := max (upsilon (l+(m:O))) 1
    have ⟨_,tlo,ae,ti,_⟩ := h.facts
    have eT : IsE1 T := isE1_max (upsilon_zero_or_eps _)
    have ca := interior_ceiling L tlo ti
    have bm := epsilon_in_lambda_is_mu_reference eT ae be tlo ti ab (bd.trans_eq ca)
    have th := evalTheta eT (epsP₁₉ ae) tlo.le ti
    have d := epsilon_delta_ne_zero eT ae tlo th
    have ub := (lemma_3_7_bounds (baseLadder eT) (baseLadder (.inr ae)) (baseΩ_zero a) th d).2
    have eq := infOp_eq_of_mem_Ico eT (.inr ae) tlo.le ti
    have hi : b < infOp T := (bm.trans_lt ub).trans_eq eq
    rw [List.append_assoc]
    exact .inner m (.step h ab be hi bm)

theorem anchored_extend_mu {l a b : O} {r : List O} (L : l=0 ∨ IsSuccLimit l)
    (H : Anchored l r a) (ae : IsEps a) (be : IsEps b) (ab : a < b)
    (bd : b ≤ segmentMu a) (md : ¬IsLimitUpsilonRoot a) :
    Anchored l (r++[b]) b := by
  have a1 := one_lt_of_eps ae
  apply anchored_extend L H ab be
  rw [ceiling,if_neg a1.ne']
  exact epsilon_below_globalLambda ae be ab bd md

theorem anchored_nu_domain {l a b : O} {r : List O} (L : l=0 ∨ IsSuccLimit l)
    (H : Anchored l r a) (nr : r≠[]) (bp : IsAddPrincipal b) (b1 : 1 < b) (bd : b ≤ segmentMu a) :
    IsLamTS l (r++[b]) := by
  have last := anchored_last H nr
  obtain ⟨s,eq⟩ := List.getLast?_eq_some_iff.1 last
  rw [eq]
  exact (nu_domain (eq ▸ anchored_rs L H) b).2 ⟨bp,b1,bd⟩

end
end LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
#print axioms anchored_rs
#print axioms anchored_extend
#print axioms anchored_extend_mu
#print axioms anchored_nu_domain
