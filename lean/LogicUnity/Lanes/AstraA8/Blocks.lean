import LogicUnity.Lanes.AstraA8.Color
namespace LogicUnity.Lanes.AstraA8
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {H K V Z : Pat} {r : R} {D : Pat→Prop}

theorem no_base_exit {b p : ℕ} (l : p≤2) : ¬ Bad D p b := by
  rintro ⟨Z,r,vz,v,c,_,a,fail,rfl,rfl⟩
  have t := rowAt_last v
  have nic := c r (by simp) (by rw [t.own]; have := vz.base_len; omega)
  rcases nic with ⟨i,j,rfl⟩|⟨p,i,j,pa,rfl⟩|⟨h,_⟩
  · obtain ⟨nm,nl⟩ := root_case (i:=i) (j:=j) vz.starts
    apply fail
    refine Acc.intro _ ?_
    rintro Y ⟨k,hk⟩
    have aux : Y=Z := by
      cases e : Raw.case (Z++[([0,1,2,i,j],2)]) with
      | M => exact (nm e).elim
      | limit => exact (nl e).elim
      | zero => exact (step_zero e hk).elim
      | del => simpa using step_del e hk
      | successor => simpa using step_succ e hk
    rwa [aux]
  · change p≤2 at l; omega
  · have := hd_src t; omega

/-- The tail can use external names as parameters. Only its sources
must be internal, apart from the fixed base. -/
theorem closed_attach {S : ℕ→Prop} {f : ℕ→ℕ} (F : Ren H.length K.length S f)
    (bh : base<+:H) (bk : base<+:K) (ak : Ranked K)
    (vx : Valid (H++V)) (cx : Clean (H++V)) (ax : Ranked (H++V)) (s : OnRows S V)
    (inside : ∀ t∈V, src t≤H.length → src t≤2)
    (vy : Valid (K++V.map (mapRow f))) (cy : Clean (K++V.map (mapRow f))) :
    Ranked (K++V.map (mapRow f)) := by
  have vk := vy.prefix bk (List.prefix_append ..)
  apply (ranked_iff_acc vy).mpr
  apply attach (D:=fun _=>True) (E:=fun p _=>p≤2)
    ⟨fun _ _ _=>trivial,fun _ _=>trivial⟩ F bh bk ((ranked_iff_acc vk).mp ak)
    _ vx cx ((ranked_iff_acc vx).mp ax) ⟨s,inside⟩ vy cy trivial
  intro p b l
  rw [F.fix _ l]
  exact no_base_exit l

/-- Unrestricted sums of two ranked clean patterns over the base.
There is no restriction on their internal movements. -/
theorem base_concat (vk : Valid K) (ck : Clean K) (ak : Ranked K)
    (v : Valid (base++V)) (c : Clean (base++V)) (a : Ranked (base++V)) :
    Valid (K++V.map (mapRow (sh 3 (K.length-2)))) ∧
    Clean (K++V.map (mapRow (sh 3 (K.length-2)))) ∧
    Ranked (K++V.map (mapRow (sh 3 (K.length-2)))) := by
  obtain ⟨U,rfl⟩ := vk.starts
  have h : (base++U).length-2=U.length := by simp [base]
  rw [h]
  have good := valid_concat vk v
  have fr : Ren base.length (base++U).length (fun _=>True) (sh 3 U.length) := by
    rw [List.length_append]; exact shift_ren (by decide : 3≤3) _
  have cl : Clean (base++U++V.map (mapRow (sh 3 U.length))) := by
    apply clean_app ck
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact fr.nice (clean_tail v c (by decide) q hq) (fun _ _=>trivial)
  exact ⟨good,cl,closed_attach fr (List.prefix_refl _) vk.starts ak v c a
    (fun _ _ _ _=>trivial) (fun _ _ l=>l) good cl⟩

theorem limit_three {i j : ℕ} (v : Valid (Z++[([0,1,2,3,i,j],3)]))
    (vz : Valid Z) (c : Clean Z) (a : Ranked Z) : Ranked (Z++[([0,1,2,3,i,j],3)]) :=
  (ranked_iff_acc v).mpr (limit_acc (D:=fun _=>True)
    ⟨fun _ _ _=>trivial,fun _ _=>trivial⟩ le_rfl v vz c trivial
    ((ranked_iff_acc vz).mp a) (fun _ l _=>no_base_exit (by omega)))

theorem internal_copy (v : Valid (Z++[r])) (vz : Valid Z) (c : Clean Z) (a : Ranked Z)
    (h : 3≤hd r) (fit : Fits r (spanRows Z r))
    (inside : ∀ t∈spanRows Z r, src t<cutLo r → src t≤2) : Ranked (Z++[r]) := by
  apply (ranked_iff_acc v).mpr
  apply m_acc (D:=fun _=>True) ⟨fun _ _ _=>trivial,fun _ _=>trivial⟩ v vz c trivial
    ((ranked_iff_acc vz).mp a) h fit
  intro t ht l
  have sm := inside _ ht l
  intro follow
  have bad := follow.bad
  rw [(act_ren (rowAt_last v) h).fix _ sm] at bad
  exact no_base_exit sm bad

#print axioms closed_attach
#print axioms base_concat
#print axioms limit_three
#print axioms internal_copy
end LogicUnity.Lanes.AstraA8

namespace LogicUnity.Lanes.AstraA8
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient

theorem clean_step {P Q : Pat} (v : Valid P) (c : Clean P) (go : StepR rawStep Q P) :
    Clean Q := by
  obtain ⟨k,hk⟩ := go
  have size : 2<P.length := by
    have := v.base_len
    by_contra! no
    exact step_zero (by simp [Raw.case,show P.length=2 by omega]) hk
  have vz := v.dropLast size
  have pre := clean_pre c (List.dropLast_prefix P)
  cases e : Raw.case P with
  | zero => exact (step_zero e hk).elim
  | del => rwa [step_del e hk]
  | successor => rwa [step_succ e hk]
  | limit =>
    obtain ⟨Y,a,rfl,pa,le⟩ := limit_node v e
    rw [List.dropLast_concat] at vz pre
    rw [node_step v pa le] at hk
    cases hk
    have len : (Y.take (a-1)).length+1=a := by rw [List.length_take]; omega
    have split := List.take_append_drop (a-1) Y
    exact clean_blocks (split.symm ▸ pre) (split.symm ▸ vz) pa len _
  | M =>
    rcases nil_or_last P with rfl|⟨Z,r,rfl⟩
    · simp at size
    rw [List.dropLast_concat] at vz pre
    have t := rowAt_last v
    have a : 3≤hd r := by
      rcases c r (by simp) (by rw [t.own]; have := vz.base_len; omega) with
        ⟨i,j,rfl⟩|⟨q,i,j,pa,rfl⟩|h
      · exact ((root_case vz.starts).1 e).elim
      · unfold Raw.case at e
        rw [kind_concat (by have := vz.base_len; omega)] at e
        simp at e
        split_ifs at e
      · exact h.1
    have co : copied (Z++[r])≠none := by
      intro no
      unfold Raw.case at e
      rw [if_neg size.ne',if_pos no] at e
      contradiction
    have fit := fits_of_copy v a co
    rw [step_M e (m_run v pre a fit) hk]
    exact clean_copied v pre a fit

theorem failure_below {P : Pat} (v : Valid P) (c : Clean P) (fail : ¬ Ranked P) :
    ∃ Z r, Below P (Z++[r]) ∧ Valid (Z++[r]) ∧ Clean (Z++[r]) ∧ 3≤hd r ∧
      Raw.case (Z++[r])=.M ∧ Ranked Z ∧ ¬Ranked (Z++[r]) ∧ Jump (Below P) Z r := by
  have cl : Closed (Below P) := ⟨Below.pre,Below.step⟩
  by_contra no
  apply fail
  apply (clean_iff_lateClosure cl).mpr _ P v c .self
  intro Z r _ w g d h m j a
  by_contra b
  exact no ⟨Z,r,d,w,g,h,m,a,b,j⟩

#print axioms clean_step
#print axioms failure_below
end LogicUnity.Lanes.AstraA8
