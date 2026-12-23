import LogicUnity.CrossRepo.PointerCoverEliminate

namespace LogicUnity.CrossRepo.DotRankWidthUpperScriptBounds
open Ordinal
open scoped Ordinal
open PointerCover.Stack Script
noncomputable section

def has (i : ℕ) : Script → Prop
  | .nil => False
  | .say p => p=i
  | .seq s t => has i s ∨ has i t
  | .loop s _ => has i s

theorem has_live {i : ℕ} {s : Script} (H : has i s) : s.live=true := by
  induction s with
  | nil => contradiction
  | say => rfl
  | seq s t IH JH =>
    rw [live,Bool.or_eq_true]
    exact Or.imp IH JH H
  | loop s a IH JH => exact IH H

theorem selected_live (i : ℕ) (s : Script) :
    (select i true s).live=true ↔ has i s := by
  induction s with
  | nil => simp [select,live,has]
  | say p => by_cases E : p=i <;> simp [select,live,has,E]
  | seq s t IH JH => simp [select,live,has,IH,JH,Bool.or_eq_true]
  | loop s a IH JH => exact IH

theorem selected_positive {i : ℕ} {s : Script} (H : has i s) :
    0<(select i true s).size := pos ((selected_live i s).mpr H)

theorem selection_le (i : ℕ) (b : Bool) (s : Script) :
    (select i b s).size≤s.size := by
  induction s with
  | nil => simp [select,size]
  | say p => simp only [select];split <;> simp [size]
  | seq s t IH JH => exact add_le_add IH JH
  | loop s a IH JH => exact mul_le_mul_left IH _

theorem erase_no_has {i j : ℕ} {s : Script} (H : ¬has j s) :
    ¬has j (select i false s) := by
  induction s with
  | nil => exact H
  | say p => by_cases E : p=i <;> simp [select,has,E] at H ⊢ <;> exact H
  | seq s t IH JH =>
    simp only [has,not_or] at H
    exact fun G=>G.elim (IH H.1) (JH H.2)
  | loop s a IH JH => exact IH H

theorem erase_size_eq {i : ℕ} {s : Script} (H : ¬has i s) :
    (select i false s).size=s.size := by
  induction s with
  | nil => rfl
  | say p => simp [has] at H; simp [select,H]
  | seq s t IH JH =>
    simp only [has,not_or] at H
    simp only [select,size,IH H.1,JH H.2]
  | loop s a IH JH => simp only [select,size,IH H]

theorem loop_active {i p : ℕ} {s a : Script} (H : has i s) (N : 0<a.size) :
    process i (.say p) (.loop s a)=
      .loop (.seq (.say p) (select i false s)) (.loop (select i true s) a) := by
  have A : a.live=true := by
    cases K : a.live
    · exact ((dead a).mp K ▸ N).false.elim
    · rfl
  simp [process,A,(selected_live i s).mpr H]

private theorem loop_inactive {i p : ℕ} {s a : Script} (H : ¬has i s) (N : 0<a.size) :
    process i (.say p) (.loop s a)=.seq (.say p) (.loop (select i false s) a) := by
  have A : a.live=true := by
    cases K : a.live
    · exact False.elim (N.ne' ((dead a).mp K))
    · rfl
  have B : (select i true s).live=false := by
    cases K : (select i true s).live
    · rfl
    · exact False.elim (H ((selected_live i s).mp K))
  simp [process,A,B]

private theorem below_base (x : K) (H : x<ω^(2:K)) : 1+x<ω^(2:K) :=
  isPrincipal_add_omega0_opow _ ((one_lt_omega0).trans_le
    (by simpa using opow_le_opow_right omega0_pos (show (1:K)≤2 by simp))) H

/-- The crucial estimate: a base bounded below omega squared cannot
catch an additively principal exponent threshold in one loop. -/
theorem narrow_loop_lt {s e θ : K} (H : s<ω^(2:K)) (E : e<θ)
    (G : ω≤θ) (P : IsPrincipal (·+·) θ) : s*ω^e<ω^θ := by
  calc
    s*ω^e ≤ (ω^(2:K))*ω^e := mul_le_mul_left H.le _
    _ = ω^((2:K)+e) := (opow_add ..).symm
    _ < ω^θ := (isNormal_opow one_lt_omega0).strictMono
      (P ((natCast_lt_omega0 2).trans_le G) E)

structure PairState (θ : K) (i : ℕ) (old new : Script) : Prop where
  threshold : ω≤θ
  principal : IsPrincipal (·+·) θ
  shape : ∃ s e t f, old=.loop s e ∧ new=.loop t f ∧
    has i s ∧ has i t ∧ ¬has 3 s ∧ ¬has 3 t ∧
    θ≤e.size ∧ 0<f.size ∧ f.size<θ ∧ t.size<ω^(2:K)

/-- One rail elimination advances the lower exponent by a whole
omega-power level, while the smaller loop's size remains below it. -/
theorem PairState.step {θ : K} {i p : ℕ} {old new : Script}
    (H : PairState θ i old new) (P : p≠3) :
    PairState (ω^θ) p (process i (.say p) old) (process i (.say p) new) := by
  obtain ⟨s,e,t,f,rfl,rfl,A,B,C,D,E,F,G,W⟩ := H.shape
  have T : 0<θ := omega0_pos.trans_le H.threshold
  have L : 0<e.size := T.trans_le E
  rw [loop_active A L,loop_active B F]
  refine ⟨?_,isPrincipal_add_omega0_opow _,?_⟩
  · simpa using opow_le_opow_right omega0_pos ((one_lt_omega0.le).trans H.threshold)
  refine ⟨_,_,_,_,rfl,rfl,Or.inl rfl,Or.inl rfl,
    ?_,?_,?_,?_,?_,?_⟩
  · exact fun U=>U.elim P (erase_no_has C)
  · exact fun U=>U.elim P (erase_no_has D)
  · change ω^θ≤(select i true s).size*ω^e.size
    have X : (1:K)≤(select i true s).size := by
      simpa using Order.add_one_le_of_lt (selected_positive A)
    exact (opow_le_opow_right omega0_pos E).trans (by simpa using mul_le_mul_left X (ω^e.size))
  · exact mul_pos (selected_positive B) (opow_pos _ omega0_pos)
  · exact narrow_loop_lt ((selection_le i true t).trans_lt W) G H.threshold H.principal
  · exact below_base _ ((selection_le i false t).trans_lt W)

/-- The final root at address 3, absent from both bodies, cannot erase
the strict ordinal separation of the two loop values. -/
theorem PairState.finish {θ : K} {i : ℕ} {old new : Script}
    (H : PairState θ i old new) :
    (process 3 (.say 0) new).size < (process 3 (.say 0) old).size := by
  obtain ⟨s,e,t,f,rfl,rfl,A,B,C,D,E,F,G,W⟩ := H.shape
  have L : 0<e.size := omega0_pos.trans_le (H.threshold.trans E)
  rw [loop_inactive C L,loop_inactive D F]
  simp only [size,erase_size_eq C,erase_size_eq D]
  have U : t.size*ω^f.size<ω^θ := narrow_loop_lt W G H.threshold H.principal
  have V : (1:K)<ω^θ := by
    simpa using (isNormal_opow one_lt_omega0).strictMono (omega0_pos.trans_le H.threshold)
  have Small := isPrincipal_add_omega0_opow θ V U
  have X : (1:K)≤s.size := by simpa using Order.add_one_le_of_lt (pos (has_live A))
  have Big : ω^θ≤s.size*ω^e.size :=
    (opow_le_opow_right omega0_pos E).trans (by simpa using mul_le_mul_left X (ω^e.size))
  exact Small.trans_le (Big.trans le_add_self)

#print axioms PairState.step
#print axioms PairState.finish

end
end LogicUnity.CrossRepo.DotRankWidthUpperScriptBounds
