import LogicUnity.Lanes.AstraA3.Incoming
import LogicUnity.Lanes.AstraA3.ChildBlock

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators Domination

private def Powers (g : Op) := ∀ s, ω^s ≤ g s

private theorem hier_powers {g : Op} (he : Exp g) (hp : Powers g) (a : O) : Powers (Hier g a) := by
  intro s
  have h := Hier_idx_mono he s (zero_le : 0 ≤ a)
  rw [Hier_zero] at h
  exact (hp s).trans h

private theorem twice_le (g : Op) (s : O) : g (g s) ≤ Hier g 1 s := by
  rw [Hier_one]; exact Ordinal.le_iSup (fun n : ℕ => g^[n] s) 2

private theorem hier_epsilon {g : Op} (he : Exp g) (hp : Powers g) {a : O} (ha : 0 < a) (s : O) :
    ω^(Hier g a s) = Hier g a s := by
  apply le_antisymm _ (right_le_opow _ one_lt_omega0)
  rcases zero_or_succ_or_isSuccLimit a with hz | ⟨j,rfl⟩ | hl
  · exact (ha.ne' hz).elim
  · rw [Order.succ_eq_add_one,Hier_add_one,(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    have h := Ordinal.le_iSup (fun k : ℕ => (Hier g j)^[k] s) (n+1)
    rw [Function.iterate_succ_apply'] at h
    exact (hier_powers he hp j _).trans h
  · letI : Nonempty (Set.Iio a) := ⟨⟨0,ha⟩⟩
    rw [Hier_limit _ hl,(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro j
    have hh := hl.succ_lt j.2
    rw [Order.succ_eq_add_one] at hh
    have h := Ordinal.le_iSup (fun k : Set.Iio a => Hier g k.1 s) ⟨j.1+1,hh⟩
    have hi := twice_le (Hier g j.1) s
    rw [show (1 : O) = 0+1 by simp,Hier_add_one,Hier_zero] at hi
    exact (hier_powers he hp j.1 _).trans (hi.trans (by simpa only [Hier_add_one] using h))

private theorem powers_step {g : Op} (he : Exp g) (hp : Powers g) (d : ℕ) (s : O) :
    ω^(g s) ≤ B d g s := by
  have base : g (g s) ≤ B 0 g s := (twice_le g s).trans
    (Hier_idx_mono he s (Order.one_le_iff_pos.2 (opow_pos s omega0_pos)))
  exact (hp _).trans (base.trans ((strict_B he s).monotone (Nat.zero_le d)))

/-- Every positive iteration limit used in B yields an epsilon number when its
base is expansive and dominates ordinal exponentiation. -/
theorem B_epsilon {g : Op} (he : Exp g) (hp : ∀ s, ω^s ≤ g s) (d : ℕ) (s : O) :
    ω^(B d g s) = B d g s := by
  cases d with
  | zero => exact hier_epsilon he hp (opow_pos s omega0_pos) s
  | succ d =>
    let a : O := ω^ω^s
    have hl : IsSuccLimit a := isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos s omega0_pos).ne'
    letI : Nonempty (Set.Iio a) := ⟨⟨0,opow_pos _ omega0_pos⟩⟩
    change ω^(it (B d) a g s) = _
    apply le_antisymm _ (right_le_opow _ one_lt_omega0)
    change ω^(it (B d) a g s) ≤ it (B d) a g s
    rw [iter_limit _ _ hl,(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro j
    have jp : Powers (it (B d) j.1 g) := by
      intro t
      have lo := (it_strict (raises_B d) he t).monotone (zero_le : 0 ≤ j.1)
      rw [iter_zero] at lo; exact (hp _).trans lo
    have hh := hl.succ_lt j.2
    rw [Order.succ_eq_add_one] at hh
    have h := Ordinal.le_iSup (fun k : Set.Iio a => it (B d) k.1 g s) ⟨j.1+1,hh⟩
    exact (powers_step (it_exp (raises_B d) he j.1) jp d s).trans (by simpa only [iter_succ] using h)

theorem predicted_eq_B (d : ℕ) : predicted d = B d (action 0) 0 := by
  have e := B_epsilon (calibrates 0).expansive (fun _ => le_add_self) d 0
  rw [predicted,e,e]

theorem raw_F3_reduced : HasRankRaw (CopyChild.flat 3) (B 3 (action 0) 0) :=
  predicted_eq_B 3 ▸ raw_flat 3

/-- The dyadic children of the transient of F(3) are cofinal even after the
outer omega powers in the C12 formula have been removed. -/
theorem flat_three_dyadic :
    predicted 3 = ⨆ m : ℕ, ((B 2)^[2^(m+1)] (action 0)) 0 := by
  have finite (n : ℕ) : it (B 2) n (action 0) = (B 2)^[n] (action 0) := by
    induction n with
    | zero => exact iter_zero ..
    | succ n ih => rw [Nat.cast_succ,iter_succ,ih,Function.iterate_succ_apply']
  have dyadic : (⨆ m : ℕ, ((2^(m+1) : ℕ) : O)) = ω := by
    simpa only [zero_add,one_mul] using LogicUnity.Lanes.AstraA2.Layout.dyadic_mul 0 1
  rw [predicted_eq_B]
  change it (B 2) (ω^ω^(0 : O)) _ 0 = _
  rw [opow_zero,opow_one,← dyadic]
  exact ((iter_normal (raises_B 2) (calibrates 0).expansive 0).map_iSup
    Ordinal.bddAbove_of_small).trans (by simp_rw [finite])

noncomputable def twoValue (s : O) := B 2 (B 2 (action 0)) s

/-- The first double marker already leaves the class of U5 operators.
Its second application distinguishes it from every U5 operator at zero. -/
theorem first_double_outside_U5 (l : U5) : B 2 (action 0) ≠ op5 l := by
  intro h
  have eq := congrFun (B_two_U5 l) 0
  rw [← h,two_zero] at eq
  exact ((limitAction_next siblingOrdinal).1.1.trans next_lt_double_action).ne' eq

theorem B_succ_strict_arg {g : Op} (he : Exp g) (hg : Monotone g) (d : ℕ) :
    StrictMono (B (d+1) g) := by
  intro x y hxy
  have r : Rel 0 g g := fun _ _ e _ => hg e
  have lo := rel_it (B_over d) (raises_B d) zero_le r he (ω^ω^x) hxy.le zero_le
  have lt := it_strict (raises_B d) he y ((isNormal_opow one_lt_omega0).strictMono
    ((isNormal_opow one_lt_omega0).strictMono hxy))
  exact lo.trans_lt lt

theorem twoValue_strict : StrictMono twoValue := B_succ_strict_arg (G_exp 2) (G_mono 2) 1

/-- The upper endpoint of the exact two-marker U5 range, approached by varying
only the owner. Although the base operator can jump, one more transformer
stage at zero dominates evaluating the previous stage anywhere up to Λ. -/
theorem twoValue_sup : (⨆ s : Set.Iio siblingOrdinal, twoValue s.1) = twoValue siblingOrdinal := by
  let h (i : O) := it (B 1) i (G 2)
  have hi (t : O) : StrictMono (fun i => h i t) := it_strict (raises_B 1) (G_exp 2) t
  have hm (i : O) : Monotone (h i) := fun _ _ e =>
    rel_it (B_over 1) (raises_B 1) zero_le (fun _ _ xy _ => G_mono 2 xy)
      (G_exp 2) i e zero_le
  have he : ω^siblingOrdinal = siblingOrdinal := sibling_least.1 0
  have hl : IsSuccLimit siblingOrdinal := he ▸ isSuccLimit_opow_left isSuccLimit_omega0
    (zero_le.trans_lt gamma_one_lt_sibling).ne'
  apply le_antisymm (Ordinal.iSup_le fun j => twoValue_strict.monotone j.2.le)
  change h (ω^ω^siblingOrdinal) siblingOrdinal ≤ _
  rw [he,he]
  change it (B 1) siblingOrdinal (G 2) siblingOrdinal ≤ _
  rw [iter_limit _ _ hl]
  apply Ordinal.iSup_le
  intro j
  let s := j.1+1
  have hs : s < siblingOrdinal := by simpa [s,Order.succ_eq_add_one] using hl.succ_lt j.2
  have above : siblingOrdinal ≤ h j.1 0 := by
    have step := (hi 0).monotone (zero_le : 0 ≤ j.1)
    simpa only [h,iter_zero,G,two_zero] using step
  have hg := it_exp (raises_B 1) (G_exp 2) j.1
  have two : h j.1 (h j.1 0) ≤ B 0 (h j.1) 0 := by
    simpa only [B,Delta,opow_zero] using twice_le (h j.1) 0
  have next : h j.1 siblingOrdinal ≤ h s 0 := by
    change _ ≤ it (B 1) (j.1+1) (G 2) 0
    rw [iter_succ]
    exact (hm j.1 above).trans (two.trans ((strict_B hg 0).monotone (by decide : 0 ≤ 1)))
  have idx := (right_le_opow s one_lt_omega0).trans (right_le_opow (ω^s) one_lt_omega0)
  have le : h s 0 ≤ twoValue s := ((hi 0).monotone idx).trans (hm _ (zero_le : 0 ≤ s))
  exact (next.trans le).trans (Ordinal.le_iSup (fun t : Set.Iio siblingOrdinal => twoValue t.1) ⟨s,hs⟩)

theorem twoValue_sup_lt_flat_three : twoValue siblingOrdinal < predicted 3 := by
  let H := twoValue
  have h0 : siblingOrdinal < H 0 := (limitAction_next _).1.1.trans next_lt_double_action
  have hg : Exp H := fun s => ((G_exp 2) s).trans (raises_B 2 _ (G_exp 2) s)
  have two : H (H 0) ≤ B 0 H 0 := by simpa only [B,Delta,opow_zero] using twice_le H 0
  have h3 : H siblingOrdinal < B 2 H 0 := (twoValue_strict h0).trans_le
    (two.trans ((strict_B hg 0).monotone (by decide : 0 ≤ 2)))
  have lt := it_strict (raises_B 2) (calibrates 0).expansive 0 (natCast_lt_omega0 3)
  change it (B 2) (3 : O) _ 0 < _ at lt
  rw [show (3 : O) = ((0+1)+1)+1 by norm_num,iter_succ,iter_succ,iter_succ,iter_zero] at lt
  rw [predicted_eq_B]
  change _ < it (B 2) (ω^ω^(0 : O)) _ _
  rw [opow_zero,opow_one]
  exact h3.trans lt

theorem twoValue_eps (s : O) : ω^(twoValue s) = twoValue s := by
  apply B_epsilon (G_exp 2)
  intro t
  exact (le_add_self : ω^t ≤ t+ω^t).trans (raises_B 2 _ (calibrates 0).expansive t).le

def oldTwo (r i l : U5) := (atUnit (from5 r .roots) (from5 i .items) (markerSeq 2 2 (from5 l .forest))).rows

/-- The old incoming operator and earlier roots are absorbed. The owner items have
a strictly increasing effect, despite both markers reading that same owner. -/
theorem raw_two_reduced {r i l : U5} (hr : Top5 r) (hi : Wf5 i) (hl : WfF5 l) :
    HasRankRaw (oldTwo r i l) (twoValue (t5 i)) := by
  have H := raw_two_U5 hr hi hl
  rw [B_two_U5] at H
  change HasRankRaw (oldTwo r i l) (t5 r+ω^ω^(twoValue (t5 i))) at H
  rw [twoValue_eps,twoValue_eps] at H
  have hlt : t5 r < twoValue (t5 i) := (u5_bound r).1.trans
    (((limitAction_next siblingOrdinal).1.1.trans next_lt_double_action).trans_le (twoValue_strict.monotone zero_le))
  have add : t5 r+twoValue (t5 i) = twoValue (t5 i) := by
    exact add_of_omega0_opow_le (hlt.trans_eq (twoValue_eps _).symm) (twoValue_eps _).le
  rwa [add] at H

theorem two_marker_raw_range (α : O) :
    (∃ r i l : U5, Top5 r ∧ Wf5 i ∧ WfF5 l ∧ HasRankRaw (oldTwo r i l) α) ↔
    ∃ s < siblingOrdinal, α = twoValue s := by
  constructor
  · rintro ⟨r,i,l,hr,hi,hl,h⟩
    exact ⟨t5 i,(u5_bound i).1,hasRankRaw_unique h (raw_two_reduced hr hi hl)⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨i,hi,e⟩ := LogicUnity.Lanes.AstraA.Range.wf_surjective _ hs
    exact ⟨.nil,i,.nil,.nil,hi,.nil,e ▸ raw_two_reduced (r := .nil) (l := .nil) .nil hi .nil⟩

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.B_epsilon
#print axioms LogicUnity.Lanes.AstraA3.raw_F3_reduced
#print axioms LogicUnity.Lanes.AstraA3.flat_three_dyadic
#print axioms LogicUnity.Lanes.AstraA3.first_double_outside_U5
#print axioms LogicUnity.Lanes.AstraA3.twoValue_strict
#print axioms LogicUnity.Lanes.AstraA3.twoValue_sup
#print axioms LogicUnity.Lanes.AstraA3.twoValue_sup_lt_flat_three
#print axioms LogicUnity.Lanes.AstraA3.two_marker_raw_range
