import LogicUnity.CrossRepo.WideHeadHistory

/-! A translated warm hook needs only the first row of each
retained pair. The atom may still name a much older head. -/
namespace LogicUnity.CrossRepo.WideFirstHistory

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmExit WideWarmRibbon WideHeadHistory
open LogicUnity.CrossRepo.WideNormalizationTrace WideCompletionWord
open LogicUnity.CrossRepo.WideArchive (Slice)

inductive FirstHistory (P : Pat) : ℕ → ℕ → ℕ → Prop
  | native {u v : ℕ} (lo : 3<u) (uv : u<v)
      (read : (⟨v,[([0,1,2,u,v,v+1],3)]⟩ : Slice).Present P) : FirstHistory P u v 0
  | shifted {u v a c d : ℕ} (prev : FirstHistory P u v d)
      (lo : v+2<a) (hi : a<c)
      (read : (⟨c,[firstRow u v a c]⟩ : Slice).Present P) : FirstHistory P a c (d+1)

theorem ofHistory {P : Pat} {u v d : ℕ} (h : History P u v d) : FirstHistory P u v d := by
  induction h with
  | native lo uv first _ => exact .native lo uv first
  | shifted _ lo hi pair ih => exact .shifted ih lo hi (split_pair pair).1

theorem FirstHistory.addresses {P : Pat} {u v d : ℕ} (h : FirstHistory P u v d) : 3<u ∧ u<v := by
  induction h with
  | native lo uv _ => exact ⟨lo,uv⟩
  | shifted _ lo hi _ ih => exact ⟨by omega,hi⟩

theorem FirstHistory.extend {P Q : Pat} {u v d : ℕ} (h : FirstHistory P u v d) (pq : P<+:Q) :
    FirstHistory Q u v d := by
  induction h with
  | native lo uv first => exact .native lo uv (first.extend pq)
  | shifted _ lo hi first ih => exact .shifted ih lo hi (first.extend pq)

theorem FirstHistory.first_return {P : Pat} {u v d : ℕ} (h : FirstHistory P u v d)
    (a c : ℕ) (ap : 0<a) (qs : P.length≠1) (st : Stable P) :
    Replay (d+1) (P++[firstRow u v a c]) (P++[nodeRow a c]) := by
  induction h with
  | @native u v lo uv first =>
    have cp := one_copy (i:=v) rfl rfl (by decide : 5≤6) qs first
      (first_native_copy (a:=a) (c:=c) lo uv ap) (by simp [nodeRow,ap.ne'])
    exact step_from_copy qs st cp (by simp [nodeRow,ap.ne',suitable])
      (by simp [firstRow,X_head,show u≠0 by omega]) (by simp [firstRow,X_head])
  | @shifted s t u v n prev lo uv read ih =>
    have cp := one_copy (i:=v) rfl rfl (by decide : 5≤6) qs read
      (first_peel (a:=a) (c:=c) prev.addresses.2 lo uv) rfl
    have one := step_from_copy qs st cp (by simp [firstRow,X_head,suitable])
      (by simp [firstRow,X_head,show u≠0 by omega]) (by simp [firstRow,X_head])
    simpa only [Nat.add_comm] using one.append ih

end LogicUnity.CrossRepo.WideFirstHistory

#print axioms LogicUnity.CrossRepo.WideFirstHistory.FirstHistory.first_return
