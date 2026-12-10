import LogicUnity.Lanes.AstraA5.MixedRows
import LogicUnity.Lanes.AstraA3.Scale

/-! A second gadget corresponds to one marker carrying two copies, followed by the
closing unit leaf. Its rank is the first positive joint closure of all levels
indexed below the point itself. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3

def Joint (z : O) : Prop := 0 < z ∧ ∀ j < z, level j z = z

noncomputable def doubleAction : Op := B 2 (action 0)
noncomputable def jointAbove (s : O) := Hier doubleAction 1 s

theorem double_next (s : O) :
    IsLeast {z : O | s < z ∧ ∀ j < ω^ω^s, level j z = z} (doubleAction s) :=
  stage_limit_least (isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne') s

theorem double_below {s z : O} (hz : Joint z) (hs : s < z) : doubleAction s < z := by
  have eps : ω^z = z := by
    have h := hz.2 0 hz.1
    rwa [level_zero] at h
  have pw {y : O} (h : y < z) : ω^y < z := ((isNormal_opow one_lt_omega0).strictMono h).trans_eq eps
  let v := ω^ω^s
  have hv : IsSuccLimit v :=
    isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'
  have fix := hz.2 v (pw (pw hs))
  have h1 : 1 < z := by simpa using pw hz.1
  have princ : IsPrincipal (· + ·) z := by rw [← eps]; exact isPrincipal_add_omega0_opow _
  have hn := (level_properties v).1
  have above : s < level v (s+1) := (lt_add_one s).trans_le hn.strictMono.le_apply
  have range := (range_level_limit hv).1 (show level v (s+1) ∈ Set.range (level v) from ⟨_,rfl⟩)
  exact ((double_next s).2 ⟨above,range⟩).trans_lt ((hn.strictMono (princ hs h1)).trans_eq fix)

theorem jointAbove_least (s : O) : IsLeast {z : O | s < z ∧ Joint z} (jointAbove s) := by
  let u := fun n : ℕ => doubleAction^[n] s
  have step (n : ℕ) : u (n+1) = doubleAction (u n) := Function.iterate_succ_apply' .. 
  have exp : Exp doubleAction := fun x => (double_next x).1.1
  have mono : StrictMono u := strictMono_nat_of_lt_succ fun n => by rw [step]; exact exp _
  have sup : jointAbove s = ⨆ n, u n := Hier_one _ _
  have inc : s < jointAbove s := lt_Hier exp _ _
  refine ⟨⟨inc,zero_le.trans_lt inc,?_⟩,?_⟩
  · intro j hj
    rw [sup] at hj
    obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.1 hj
    have hn := (level_properties j).1
    apply le_antisymm _ hn.strictMono.le_apply
    rw [sup,hn.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    let m := max n k
    have bound : j < ω^ω^(u m) :=
      ((hk.trans_le (mono.monotone (le_max_right n k))).trans_le (right_le_opow _ one_lt_omega0)).trans_le
        (right_le_opow _ one_lt_omega0)
    have fixed := (double_next (u m)).1.2 j bound
    rw [← step m] at fixed
    exact (hn.monotone (mono.monotone ((le_max_left n k).trans (Nat.le_succ m)))).trans
      (fixed.le.trans (Ordinal.le_iSup u (m+1)))
  · rintro z ⟨hs,hz⟩
    rw [sup]
    apply Ordinal.iSup_le
    intro n
    have bound : u n < z := by
      induction n with
      | zero => exact hs
      | succ n ih => rw [step]; exact double_below hz ih
    exact bound.le

noncomputable def secondOrdinal : O := jointAbove 0
def secondRows : Pat := (atUnit .nil .nil (.node (.mark .nil (bare 2)) .nil)).rows

theorem second_least : IsLeast {z : O | Joint z} secondOrdinal :=
  ⟨(jointAbove_least 0).1.2,fun _ hz => (jointAbove_least 0).2 ⟨hz.1,hz⟩⟩

theorem raw_second : HasRankRaw secondRows secondOrdinal := by
  have h := (atUnit .nil .nil (.node (.mark .nil (bare 2)) .nil)).rank
  rw [atUnit_val] at h
  change HasRankRaw secondRows ((0 : O)+ω^ω^(Hier ((bare 2).eval.act (action 0)) (ω^(0 : O)) 0)) at h
  rw [zero_add,bare_act,opow_zero] at h
  change HasRankRaw secondRows (ω^ω^secondOrdinal) at h
  have eps : ω^secondOrdinal = secondOrdinal := by
    have e := second_least.1.2 0 second_least.1.1
    rwa [level_zero] at e
  rwa [eps,eps] at h

/-- Placing an ordinary leaf under K gives the earlier Q′, strictly above the
second-gadget candidate. The first inequality already holds at three flat K. -/
theorem second_lt_child : secondOrdinal < candidate := by
  have hg : Exp doubleAction := fun s => (double_next s).1.1
  have h0 : B 0 doubleAction 0 = secondOrdinal := by
    change Hier doubleAction (ω^(0 : O)) 0 = _; rw [opow_zero]; rfl
  have h2 := strict_B hg (0 : O) (by decide : 0 < 2)
  change B 0 doubleAction 0 < B 2 doubleAction 0 at h2
  rw [h0] at h2
  have h3 : secondOrdinal < B 3 (action 0) 0 := h2.trans double_action_lt_three
  exact (((h3.trans_le (right_le_opow _ one_lt_omega0)).trans_le
    (right_le_opow _ one_lt_omega0)).trans_le (Ordinal.le_iSup predicted 3))

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.jointAbove_least
#print axioms LogicUnity.Lanes.AstraA5.second_least
#print axioms LogicUnity.Lanes.AstraA5.raw_second
#print axioms LogicUnity.Lanes.AstraA5.second_lt_child
