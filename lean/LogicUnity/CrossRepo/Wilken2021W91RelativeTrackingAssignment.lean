import LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment

namespace LogicUnity.CrossRepo.Wilken2021W91RelativeTrackingAssignment
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (O floorBase floorBase_IsE1 floorBase_le floorBase_cover)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored anchored_last)
open LogicUnity.CrossRepo.Wilken2021W89PrincipalGridRecognition (reference_anchor take_refs)
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators (Scope)
noncomputable section

private abbrev ev := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO

def eligible (r : List O) (b : O) (j : ℕ) : Prop := j=0 ∨ ev (r.take j) ≤ b
def cut (r : List O) (b : O) : ℕ := Nat.findGreatest (eligible r b) r.length
def trunc (r : List O) (b : O) : List O := r.take (cut r b)
def anchor (r : List O) (b : O) : O := (trunc r b).getLastD 1

def relative (r : List O) (b : O) : List O :=
  if cut r b=0 then tsBase (floorBase b) b
  else tsBase (anchor r b) (anchor r b * (b / ev (trunc r b)))

theorem cut_exact (r : List O) (b : O) :
    cut r b ≤ r.length ∧ eligible r b (cut r b) ∧
      ∀ j ≤ r.length, eligible r b j → j ≤ cut r b := by
  exact ⟨Nat.findGreatest_le _,Nat.findGreatest_spec (Nat.zero_le _) (.inl rfl),
    fun _ h e => Nat.le_findGreatest h e⟩

theorem cut_monotone (r : List O) {b c : O} (h : b ≤ c) : cut r b ≤ cut r c := by
  obtain ⟨l,k,_⟩ := cut_exact r b
  exact (cut_exact r c).2.2 _ l (k.imp_right (·.trans h))

theorem actual_anchor {l : O} {r : List O} (h : IsLamRS l r) {b : O}
    (p : cut r b≠0) : Anchored l (trunc r b) (anchor r b) ∧ IsE1 (anchor r b) := by
  obtain ⟨a,A⟩ := reference_anchor (take_refs h (cut r b))
  have ne : trunc r b≠[] := List.ne_nil_of_length_pos (by
    simp only [trunc,List.length_take]
    rw [min_eq_left (cut_exact r b).1]
    exact Nat.pos_of_ne_zero p)
  have L := anchored_last A ne
  have e : anchor r b=a := by
    unfold anchor trunc
    rw [List.getLastD_eq_getLast?,L]
    rfl
  have ae {v : List O} {o : O} (E : Anchored l v o) : IsE1 o := by
    cases E with
    | root m => exact isE1_max (upsilon_zero_or_eps _)
    | inner m h => exact .inr h.facts.2.2.1
  rw [e]
  exact ⟨A,ae A⟩

private theorem quotient_principal {u b : O} (uP : IsAddPrincipal u) (bP : IsAddPrincipal b)
    (h : u ≤ b) : IsAddPrincipal (b/u) ∧ 1 ≤ b/u ∧ u*(b/u)=b := by
  rcases h.eq_or_lt with rfl|lt
  · rw [Ordinal.div_self uP.2,mul_one]
    exact ⟨⟨isPrincipal_add_one,one_ne_zero⟩,le_rfl,rfl⟩
  · have ⟨e,p,lt,_⟩ := principal_quotient uP bP lt
    exact ⟨p,lt.le,e⟩

private theorem scaled {t u b : O} (tE : IsE1 t) (uP : IsAddPrincipal u)
    (bP : IsAddPrincipal b) (h : u ≤ b) : IsAddPrincipal (t*(b/u)) ∧ t ≤ t*(b/u) := by
  have ⟨p,l,_⟩ := quotient_principal uP bP h
  have tP : IsAddPrincipal t := by
    rcases tE with rfl|e
    · exact ⟨isPrincipal_add_one,one_ne_zero⟩
    · exact epsP₁₉ e
  exact ⟨eval_mul_principal tP p,by simpa using mul_le_mul_of_nonneg_left l tP.2.bot_lt.le⟩

theorem scaled_strict {t u b c : O} (tE : IsE1 t) (uP : IsAddPrincipal u)
    (bP : IsAddPrincipal b) (cP : IsAddPrincipal c) (h : u ≤ b) (lt : b < c) :
    t*(b/u ) < t*(c/u) := by
  have ep := (quotient_principal uP bP h).2.2
  have ec := (quotient_principal uP cP (h.trans lt.le)).2.2
  have q : b/u < c/u := (mul_lt_mul_iff_of_pos_left uP.2.bot_lt).1 (ep.trans_lt (lt.trans_eq ec.symm))
  have tp : 0<t := by
    rcases tE with rfl|e
    · exact zero_lt_one
    · exact (epsP₁₉ e).2.bot_lt
  exact (mul_lt_mul_iff_of_pos_left tp).2 q

theorem same_positive_cut_strict {l : O} {r : List O} (R : IsLamRS l r)
    {b c : O} (bP : IsAddPrincipal b) (cP : IsAddPrincipal c) (lt : b < c)
    (pos : cut r b≠0) (same : cut r b=cut r c)
    (upper : anchor r c*(c/ev (trunc r c)) < infOp (anchor r c)) :
    SeqLexLT (relative r b) (relative r c) := by
  have teq : trunc r b=trunc r c := congrArg (r.take ·) same
  have ae : anchor r b=anchor r c := congrArg (·.getLastD 1) teq
  have hc : cut r c≠0 := same ▸ pos
  have ta := (actual_anchor R pos).2
  have U : ev (trunc r b) ≤ b := ((cut_exact r b).2.1).resolve_left pos
  have V : ev (trunc r b) ≤ c := U.trans lt.le
  have uP := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO_isAddPrincipal (trunc r b)
  have ⟨pb,lb⟩ := scaled ta uP bP U
  have ⟨pc,_⟩ := scaled ta uP cP V
  have S := scaled_strict ta uP bP cP U lt
  rw [relative,relative,if_neg pos,if_neg hc,← ae,← teq]
  exact lemma_3_22_full ta pb pc lb S (by simpa only [ae,teq] using upper)

private theorem base_normalize (x : O) : tsBase (floorBase x) x=tsBase (upsilon ((upsilonSeg x).1+(upsilonSeg x).2)) x := by
  simp [tsBase,floorBase]

theorem cut_zero_paper {r : List O} {b : O} (z : cut r b=0) :
    relative r b=tsBase (upsilon ((upsilonSeg b).1+(upsilonSeg b).2)) b := by
  rw [relative,if_pos z,base_normalize]

private theorem earlier_floor {b c : O} (_bl : 0<b) (lt : b < c) (ne : upsilonSeg b≠upsilonSeg c) :
    b < floorBase c := by
  have rel := (upsilonSeg_mono lt.le).lt_of_ne
    (fun e => ne (toLex.injective e))
  obtain e|⟨e,n⟩ := Prod.Lex.toLex_lt_toLex.1 rel
  · change (upsilonSeg b).1 < (upsilonSeg c).1 at e
    have lim := (upsilonSeg_spec c).1.resolve_left (fun h => not_lt_zero (h ▸ e))
    have aux : ∀ i : ℕ, (upsilonSeg b).1+(i:O) < (upsilonSeg c).1 := by
      intro i
      induction i with
      | zero => simpa using e
      | succ i ih => rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]; exact lim.succ_lt ih
    have g := (aux ((upsilonSeg b).2+1)).le.trans
      (show (upsilonSeg c).1  ≤  (upsilonSeg c).1+(upsilonSeg c).2 from le_self_add)
    exact ((upsilonSeg_spec b).2.2.trans_le (upsilon_strictMono.monotone
      (by simpa [Nat.cast_succ,add_assoc] using g))).trans_le (le_max_left _ _)
  · change (upsilonSeg b).1=(upsilonSeg c).1 at e
    change (upsilonSeg b).2 < (upsilonSeg c).2 at n
    have d : (upsilonSeg b).1+((upsilonSeg b).2:O)+1  ≤  (upsilonSeg c).1+(upsilonSeg c).2 := by
      rw [e,add_assoc,← Nat.cast_succ]
      exact add_le_add_right (Nat.cast_le.2 (by omega)) _
    exact (upsilonSeg_spec b).2.2.trans_le ((upsilon_strictMono.monotone d).trans (le_max_left _ _))

theorem zero_cut_strict {r : List O} {b c : O} (p : IsAddPrincipal b) (q : IsAddPrincipal c)
    (lt : b < c) (z : cut r b=0) (w : cut r c=0) : SeqLexLT (relative r b) (relative r c) := by
  rw [relative,relative,if_pos z,if_pos w]
  by_cases h : upsilonSeg b=upsilonSeg c
  · have e : floorBase b=floorBase c := by simp [floorBase,h]
    rw [← e]
    exact lemma_3_22_full (floorBase_IsE1 b) p q (floorBase_le p.2.bot_lt) lt (e.symm ▸ floorBase_cover c)
  · obtain ⟨g,s,eq,ge⟩ := tsBase_head_ge (floorBase_IsE1 c) q (floorBase_le q.2.bot_lt) (floorBase_cover c)
    rw [eq]
    exact tsBase_lex_below (floorBase_IsE1 b) p (floorBase_le p.2.bot_lt) (floorBase_cover b)
      ((earlier_floor p.2.bot_lt lt h).trans_le ge) _

theorem empty_cut_strict {b c : O} (p : IsAddPrincipal b) (q : IsAddPrincipal c)
    (lt : b < c) : SeqLexLT (relative [] b) (relative [] c) :=
  zero_cut_strict p q lt (Nat.le_zero.1 (cut_exact [] b).1) (Nat.le_zero.1 (cut_exact [] c).1)

end
end LogicUnity.CrossRepo.Wilken2021W91RelativeTrackingAssignment
open LogicUnity.CrossRepo.Wilken2021W91RelativeTrackingAssignment
#print axioms cut_exact
#print axioms actual_anchor
#print axioms same_positive_cut_strict
#print axioms cut_zero_paper
#print axioms empty_cut_strict
