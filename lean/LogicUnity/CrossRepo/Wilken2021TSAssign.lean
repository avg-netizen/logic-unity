import LogicUnity.CrossRepo.Wilken2021TS

noncomputable section
open Ordinal Classical
namespace LogicUnity.CrossRepo.Wilken2021
local notation "O" => TSOrd
local notation "S" => List TSOrd

def locList (t a : O) : S :=
  (List.range (locLen (baseΩ t) a + 1)).map (loc (baseΩ t) a)

def tsIndex (t a : O) : ℕ :=
  Nat.findGreatest (fun i => i = 0 ∨ (i < locLen (baseΩ t) a ∧
    a ≤ muBase t (loc (baseΩ t) a i))) (locLen (baseΩ t) a)

def tsMult (t a : O) : S :=
  let x := loc (baseΩ t) a (tsIndex t a)
  if _h : tsIndex t a ≠ 0 ∧ x < a then tsMult t x ++ [a] else [a]
termination_by a
decreasing_by exact _h.2

/-- Def. 3.20.2.2: scan from the right, retaining the longest feasible prefix.
The recursive call on the last factor is already in the multiplicative domain. -/
def tsCandidate (x b : O) : S := if x < b then tsMult x b else [x * b]

def tsInsertRev (t b : O) : S → S
  | [] => []
  | [x] => tsCandidate x b
  | x :: y :: r =>
    let v := tsCandidate x b
    if v.headD 0 ≤ muBase t y then (y :: r).reverse ++ v
    else tsInsertRev t b (y :: r)

def tsJoin (t b : O) (s : S) : S :=
  match s.reverse with
  | [] => []
  | x :: r => if IsEps x ∧ r.headD t < x ∧ b ≤ muBase t x then s ++ [b]
              else tsInsertRev t b (x :: r)

def tsAt (t a : O) : S :=
  if a = infOp t then [a]
  else if IsMultPrincipal a ∧ t < a then tsMult t a
  else if a ≤ t ^ ω then [a]
  else
    let p := bar (baseΩ t) a
    if _h : p < a then tsJoin t (a / p) (tsAt t p) else [a]
termination_by a

def tsBase (t a : O) := tsAt (max t 1) a

def tsExt (a : O) : S :=
  let (l, m) := upsilonSeg a
  let g := upsilon (l + m)
  let r := segPrefix l m
  if m = 0 then tsBase (upsilon l) a
  else if a = g then r
  else if a < g ^ ω then r ++ [a / g]
  else r ++ tsBase g a

private theorem base_le {t : O} (ht : IsE1 t) : 1 ≤ t := by
  rcases ht with rfl | h
  · exact le_rfl
  · exact (one_lt_of_eps h).le

theorem tsBase_inf (t : O) (ht : IsE1 t) : tsBase t (infOp t) = [infOp t] := by
  rw [tsBase, max_eq_left (base_le ht), tsAt, if_pos rfl]

theorem tsBase_mult {t a : O} (ht : IsE1 t) (m : IsMultPrincipal a)
    (h : t < a) (u : a < infOp t) : tsBase t a = tsMult t a := by
  rw [tsBase, max_eq_left (base_le ht), tsAt, if_neg u.ne, if_pos ⟨m, h⟩]

theorem tsBase_small {t a : O} (ht : IsE1 t) (h : a ≤ t ^ ω)
    (e : ¬ (IsMultPrincipal a ∧ t < a)) : tsBase t a = [a] := by
  rw [tsBase, max_eq_left (base_le ht), tsAt]
  simp only [if_neg e, if_pos h, ite_self]

private theorem locList_end {t a : O} (ht : IsE1 t) (ha : IsTheta0 (baseΩ t) a) :
    locList t a = (List.range (locLen (baseΩ t) a)).map (loc (baseΩ t) a) ++ [a] := by
  simp only [locList, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    loc_locLen (baseLadder ht) ha]

theorem locList_step {t a : O} (ht : IsE1 t) (ha : IsTheta0 (baseΩ t) a)
    {i : ℕ} (hi : i < locLen (baseΩ t) a) :
    (locList t (loc (baseΩ t) a i) ++ [a]).Sublist (locList t a) := by
  obtain ⟨h, e⟩ := loc_loc (baseLadder ht) ha hi.le
  rw [locList_end ht ha, locList, h]
  apply List.Sublist.append _ (List.Sublist.refl _)
  rw [List.map_congr_left (fun j hj => e j (Nat.le_of_lt_succ (List.mem_range.mp hj)))]
  exact (List.range_sublist.mpr hi).map _

/-- The snoc construction records both the correct prefix assignment and its
localization witness at every node, including the final node. -/
inductive MultPath (t : O) : S → O → Prop where
  | first {a} : t < a → tsBase t a = [a] → [a].Sublist (locList t a) → MultPath t [a] a
  | step {s x a} : MultPath t s x → IsEps x → x < a → a ≤ muBase t x →
      tsBase t a = s ++ [a] → (s ++ [a]).Sublist (locList t a) → MultPath t (s ++ [a]) a

private theorem eps_mult {a : O} (e : IsEps a) : IsMultPrincipal a := by
  have p := isPrincipal_mul_omega0_opow_opow a
  unfold IsEps at e
  rw [e, e] at p
  exact ⟨p, one_lt_of_eps e⟩

theorem MultPath.subseq {t a : O} {s : S} (p : MultPath t s a) : s.Sublist (locList t a) := by
  cases p with
  | first _ _ h => exact h
  | step _ _ _ _ _ h => exact h

theorem lemma_3_21_mult {t a : O} (ht : IsE1 t) (p : IsAddPrincipal a)
    (m : IsMultPrincipal a) (h : t < a) (u : a < infOp t) : MultPath t (tsBase t a) a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    have L := baseLadder ht
    have A := isTheta0_of_lt_oneInf L p.1 (by rw [baseΩ_zero]; exact h.le) u
    have E := tsBase_mult ht m h u
    rw [tsMult] at E
    by_cases z : tsIndex t a = 0
    · simp only [z, ne_eq, not_true_eq_false, false_and, ↓reduceDIte] at E
      rw [E]
      exact .first h E (by rw [locList_end ht A]; exact List.sublist_append_right _ _)
    have spec : tsIndex t a = 0 ∨ (tsIndex t a < locLen (baseΩ t) a ∧
        a ≤ muBase t (loc (baseΩ t) a (tsIndex t a))) :=
      Nat.findGreatest_spec (P := fun j => j = 0 ∨ (j < locLen (baseΩ t) a ∧
        a ≤ muBase t (loc (baseΩ t) a j))) (Nat.zero_le _) (.inl rfl)
    obtain ⟨i, c⟩ := spec.resolve_left z
    have lt := loc_lt_of_lt_locLen L A i
    have pos := Nat.one_le_iff_ne_zero.mpr z
    have d := lvl_loc_lt L A pos i
    obtain ⟨e, gt⟩ := eps_of_argD_ne_zero L (loc_isTheta0 L A pos)
      (ne_of_gt (zero_le.trans_lt d))
    rw [baseΩ_zero] at gt
    have M := eps_mult e
    have B := tsBase_mult ht M gt (lt.trans u)
    have R := ih _ lt ⟨principal_of_eps e, (zero_lt_one.trans M.2).ne'⟩ M gt (lt.trans u)
    rw [dif_pos ⟨z, lt⟩, ← B] at E
    rw [E]
    exact .step R e lt c E ((R.subseq.append (List.Sublist.refl _)).trans (locList_step ht A i))

#print axioms locList_step
#print axioms tsBase_inf
#print axioms tsBase_mult
#print axioms tsBase_small
#print axioms MultPath.subseq
#print axioms lemma_3_21_mult
end LogicUnity.CrossRepo.Wilken2021
