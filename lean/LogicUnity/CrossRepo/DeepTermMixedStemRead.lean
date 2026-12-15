import LogicUnity.CrossRepo.DeepTermMixedStem

/-! # Complete readout for an accepted mixed chain-marker forest

At a limit final count or stem the retained operator is a next-range map.  At a
successor-stem leaf, the prefix base is read by the successor-unit law.  The latter
adds a smaller position and therefore remains a valid finite Klammersymbol.
-/
namespace LogicUnity.CrossRepo.DeepTermMixedStem

open Ordinal Order
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (iter_one)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepCalibration (lit)
open LogicUnity.CrossRepo.DeepTermCompare6 (TC)
open LogicUnity.CrossRepo.DeepTermCompare7 (AK KOK AK_append nfV nfV_spec val_ne_zero
  nextK nextK_spec power_ne_zero)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (power power_spec eval_zero)
open LogicUnity.CrossRepo.DeepTermSuccessorStem (unit_succ)

local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

/-- Read the actual final marker after retaining its prefix's calibrated base. -/
def readMixed (l : Forest) (x : TC) : Option TC :=
  match l with
  | .mark l' b =>
    match mst l, (nfV b).ch with
    | some (K0,γ,α), some (g0,n,v) =>
      if v ≠ .zero then some (nextK (K0 ++ [(γ,α)]) x)
      else match n with
        | 0 => some (nextK (K0 ++ [(γ,α)]) x)
        | m+1 =>
          match forestPrefix l' with
          | some K =>
            let q := stemC g0 m
            if below K q then some (nextK (K ++ [(q,power (power x))]) x) else none
          | none => none
    | _,_ => none
  | _ => none

/-- Every successful read equals the original forest operator at the supplied owner. -/
theorem readMixed_spec (l : Forest) {x c : TC} (hx : x.Good)
    (hr : readMixed l x = some c) : c.Good ∧ tev c = l.eval.op (tev x) := by
  cases l with
  | mark l b =>
    simp only [readMixed] at hr
    split at hr
    next K0 γ α g0 n v hm hc =>
      have H := mst_spec (Term.mark l b) hm
      obtain ⟨g0g,vg,glim,bv,bs⟩ := (nfV_spec b).2.1 _ _ _ hc
      split_ifs at hr with hv
      · cases hr
        obtain ⟨ng,nl⟩ := nextK_spec H.2.2.2.2.1 hx
        exact ⟨ng,nl.unique (H.next_of_limit_count (mst_mark_limit_count hc hv hm) _)⟩
      · have v0 : v = .zero := by simpa using hv
        subst v
        cases n with
        | zero =>
          simp only at hr
          cases hr
          have eq : tev γ = tev g0 := by
            rw [mst_mark_stem hc hm,(stemC_spec g0g 0).2,Nat.cast_zero,add_zero]
          have nz := val_ne_zero H.1 H.2.2.2.1
          rw [eq] at nz
          have lim : IsSuccLimit (tev γ) := by rw [eq]; exact glim.resolve_left nz
          obtain ⟨ng,nl⟩ := nextK_spec H.2.2.2.2.1 hx
          exact ⟨ng,nl.unique (H.next_of_limit_stem lim _)⟩
        | succ m =>
          simp only at hr
          split at hr
          next K hp =>
            split_ifs at hr with hb
            cases hr
            obtain ⟨qg,qv⟩ := stemC_spec g0g m
            have pp := (power_spec (power_spec hx).1).1
            have hK := kok_extend (prefix_spec hp).1 qg pp (power_ne_zero _)
              ((below_spec qg (prefix_positions_good hp)).1 hb)
            obtain ⟨ng,nl⟩ := nextK_spec hK hx
            refine ⟨ng,nl.unique ?_⟩
            rw [AK_append,(power_spec (power_spec hx).1).2,(power_spec hx).2]
            have op : (Term.mark l b).eval.op =
                lit (tev (stemC g0 m)+1) l.eval.op := by
              change it b.eval.stem (ω ^ b.eval.val) l.eval.op = _
              rw [bv,eval_zero,opow_zero,iter_one,bs _ (prefix_spec hp).2.exp,qv,
                Nat.cast_add,Nat.cast_one,add_assoc]
            rw [op]
            exact unit_succ (epsilonBase_AK _) (prefix_spec hp).2 _ _
          next => simp at hr
    next => simp at hr
  | _ => simp [readMixed] at hr

/-- The final-block reader is complete on every accepted mixed forest, for every owner code. -/
theorem readMixed_complete {l : Forest} {K0 : List (TC × TC)} {γ α : TC}
    (hm : mst l = some (K0,γ,α)) (x : TC) : ∃ c, readMixed l x = some c := by
  cases l with
  | mark l b =>
    cases hc : (nfV b).ch with
    | none => simp [mst,hc] at hm
    | some e =>
      obtain ⟨g0,n,v⟩ := e
      simp only [readMixed,hm,hc]
      by_cases hv : v ≠ .zero
      · simp [hv]
      · simp only [hv,if_false]
        cases n with
        | zero => exact ⟨_,rfl⟩
        | succ m =>
          obtain ⟨K,hp,le⟩ := mst_mark_prefix hc hm
          obtain ⟨qg,qv⟩ := stemC_spec ((nfV_spec b).2.1 _ _ _ hc).1 m
          have hq : tev (stemC g0 m) < tev (stemC g0 (m+1)) := by
            rw [qv,(stemC_spec ((nfV_spec b).2.1 _ _ _ hc).1 (m+1)).2,
              Nat.cast_add,Nat.cast_one,← add_assoc]
            exact lt_add_one _
          have hb : below K (stemC g0 m) = true :=
            (below_spec qg (prefix_positions_good hp)).2 fun e he => hq.trans_le (le e he)
          simp [hp,hb]
  | _ => simp [mst] at hm

/-- The original forest operator has a Good ordinal-code value at every Good owner. -/
theorem mixed_value_coded {l : Forest} {K0 : List (TC × TC)} {γ α : TC}
    (hm : mst l = some (K0,γ,α)) {x : TC} (hx : x.Good) :
    ∃ c : TC, c.Good ∧ tev c = l.eval.op (tev x) := by
  obtain ⟨c,hc⟩ := readMixed_complete hm x
  exact ⟨c,readMixed_spec l hx hc⟩

end LogicUnity.CrossRepo.DeepTermMixedStem
