import LogicUnity.CrossRepo.Wilken2021EvalCov
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
open scoped Classical
variable {t a b : TSOrd}

def hatSet (t a : TSOrd) : Set TSOrd :=
  {x | IsMultPrincipal x ∧ a < x ∧ tsBase a x = [x] ∧ muBase t a < x}

def hatOp (t a : TSOrd) := sInf (hatSet t a)

def evalRoot (a : TSOrd) := upsilon ((upsilonSeg a).1 + (upsilonSeg a).2)
def evalBase (a : TSOrd) := max (evalRoot a) 1

def hatOpExt (a : TSOrd) := if a = evalRoot a then infOp a else hatOp (evalBase a) a

theorem evalTheta (ht : IsE1 t) (hp : IsAddPrincipal a) (lo : t ≤ a) (hi : a < infOp t) :
    IsTheta0 (baseΩ t) a := by
  have h : a < baseΩ t 1 := hi.trans (infOp_lt_baseΩ_one ht)
  exact ⟨(TLim_zero_iff_lt_oneInf (baseLadder ht) h).2 (by
    rw [← infOp_eq_oneInf (baseLadder ht) ht]; exact hi), hp.1, lo, h⟩

private theorem epsAdd (ha : IsEps a) : IsAddPrincipal a := by
  unfold IsEps at ha
  exact ⟨ha ▸ isPrincipal_add_omega0_opow a, (one_lt_of_eps ha).ne_bot⟩

theorem evalMuBounds (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t) :
    muBase t a < alphaPlus (baseΩ t) a ∧ muBase t a < infOp a := by
  have L := baseLadder ht
  have he : IsE1 a := .inr ha
  have M := baseLadder he
  have h := evalTheta ht (epsAdd ha) lo.le hi
  obtain ⟨hs,_,eq⟩ := h.spec L
  have d : argD (baseΩ t) a ≠ 0 := by
    have bound := (thetaLim_epsilon_iff L (m := 0) hs).mp (by rw [eq]; exact ⟨ha, lo⟩)
    intro hd
    have e := lvl_add_mod0 (Ω := baseΩ t) (arg0 (baseΩ t) a)
    unfold argD at hd
    rw [hd, zero_add] at e
    exact bound.not_gt (e ▸ mod_lt _ (L.pos 1).ne')
  have u := lemma_3_7_bounds L M (baseΩ_zero a) h d
  rw [← infOp_eq_oneInf M he, baseΩ_zero] at u
  exact u

theorem hatSet_nonempty (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t) :
    infOp a ∈ hatSet t a := by
  have he : IsE1 a := .inr ha
  have e := opow_infOp he
  have p := isPrincipal_mul_omega0_opow_opow (infOp a)
  rw [e,e] at p
  refine ⟨⟨p,one_lt_of_eps e⟩, lt_infOp he, ?_, (evalMuBounds ht ha lo hi).2⟩
  rw [tsBase, max_eq_left (one_lt_of_eps ha).le, tsAt.eq_def, if_pos rfl]

theorem hatOp_spec (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t) :
    hatOp t a ∈ hatSet t a ∧ hatOp t a ≤ infOp a := by
  have h := hatSet_nonempty ht ha lo hi
  exact ⟨csInf_mem ⟨_,h⟩,csInf_le' h⟩

theorem hatOp_boundary (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t)
    (hb : IsMultPrincipal b) (ab : a < b) (ts : tsBase a b = [b]) (bh : b < hatOp t a) :
    b ≤ muBase t a ∧ mts t a b = [a,b] := by
  have hm : b ≤ muBase t a := le_of_not_gt fun h => bh.not_ge
    (csInf_le' (s := hatSet t a) ⟨hb,ab,ts,h⟩)
  have he : IsE1 a := .inr ha
  have hp : IsAddPrincipal b := by
    refine ⟨?_, (hb.2).ne_bot⟩
    exact isPrincipal_add_of_isPrincipal_mul hb.1 (by
      exact ne_of_gt (by simpa [one_add_one_eq_two] using (Order.succ_le_of_lt (one_lt_of_eps ha)).trans_lt ab))
  exact ⟨hm,mts_direct he (evalTheta he hp ab.le (bh.trans_le (hatOp_spec ht ha lo hi).2)) ab hm⟩

/-- The decrease needed for skimming. Neither height nor a bound on sequence length is needed. -/
theorem evalArgDrop (ht : IsE1 t) (ha : IsEps a) (lo : t < a) (hi : a < infOp t)
    (hb : IsEps b) (ab : a < b) (bm : b ≤ muBase t a) :
    arg0 (baseΩ t) b < arg0 (baseΩ t) a := by
  have L := baseLadder ht
  have haT := evalTheta ht (epsAdd ha) lo.le hi
  obtain ⟨hp,hinf⟩ := evalMuBounds ht ha lo hi
  rw [infOp_eq_of_mem_Ico ht (.inr ha) lo.le hi] at hinf
  have hbT := evalTheta ht (epsAdd hb) (lo.trans ab).le (bm.trans_lt hinf)
  obtain ⟨ha1,ha2,ha3⟩ := haT.spec L
  obtain ⟨hb1,_,hb3⟩ := hbT.spec L
  have h := bm.trans_lt hp
  unfold alphaPlus at h
  rw [← hb3] at h
  rcases (thetaLim_lt_thetaLim_iff L (m := 0) hb1 (lt_alphaPlus L haT).2).mp h with h | h
  · rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at h
    exact h.1.lt_of_ne fun eq => ab.ne (by rw [← ha3, ← hb3, eq])
  · rw [hb3] at h
    have hs := starLim_lt_thetaLim L (m := 0) ha1
    rw [ha3] at hs
    exact (ab.not_ge (h.trans ((starLim_add_low L (TLim_mono L ha2 1 (by decide))
      (L.one_lt 0)).trans (max_le hs.le (one_lt_of_eps ha).le)))).elim

private theorem trunc_le (t a b : TSOrd) : truncMNF (muBase t a) b ≤ muBase t a := by
  let x := muBase t a
  have hp : IsAddPrincipal x := ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  let l := (mnfFactors x).takeWhile fun y => decide (b ≤ y)
  obtain ⟨r,hr⟩ : l <+: mnfFactors x := List.takeWhile_prefix _
  have hn := mnf_normal x
  have he := mnf_prod hp
  rw [← hr, List.prod_append] at he
  rw [← hr] at hn
  have sub := List.sublist_append_right l r
  have h : InMNF r := ⟨hn.1.sublist sub, fun y hy => hn.2 y (sub.subset hy)⟩
  change l.prod ≤ x
  have hr1 := Order.one_le_iff_ne_zero.mpr (mnf_prod_principal h).2
  exact le_trans (by simpa using mul_le_mul_of_nonneg_left hr1 (show 0 ≤ l.prod from zero_le)) he.le

def skimNext (t b a : TSOrd) := truncMNF (muBase t a) b

def skAt (t b a : TSOrd) : List TSOrd :=
  if _h : IsE1 t ∧ IsEps a ∧ t < a ∧ a < infOp t ∧ b ≤ muBase t a then
    let x := skimNext t b a
    if _h' : IsEps x ∧ a < x then a :: skAt t b x else [a,x]
  else [a]
termination_by arg0 (baseΩ t) a
decreasing_by
  exact evalArgDrop _h.1 _h.2.1 _h.2.2.1 _h.2.2.2.1 _h'.1 _h'.2 (trunc_le _ _ _)

def sk (b a : TSOrd) := skAt (evalBase a) b a

def hOp (b : TSOrd) (s : List TSOrd) (g : TSOrd) : List TSOrd :=
  if g < b then
    let p := (mts (evalBase g) g b).dropLast
    s ++ p.dropLast ++ sk b (p.getLast?.getD g)
  else if b ≤ muBase (evalBase g) g then s ++ sk b g else s ++ [g]

#print axioms evalTheta
#print axioms evalMuBounds
#print axioms hatSet_nonempty
#print axioms hatOp_spec
#print axioms hatOp_boundary
#print axioms evalArgDrop
#print axioms skAt
end
end LogicUnity.CrossRepo.Wilken2021
