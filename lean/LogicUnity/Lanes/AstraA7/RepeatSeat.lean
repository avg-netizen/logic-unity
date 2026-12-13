import LogicUnity.Lanes.AstraA7.RepeatFrontier
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

def home (P : Pat) (h : ℕ) := placed P (P++[rt h]) h (h+1)

theorem home_step (_hh : 3<h) (ad : P.length+1=h) (w : Valid (top P h)) (s : Stable (top P h)) :
    StepR rawStep (home P h) (top P h) ∧ (Ranked (top P h) ↔ Ranked (home P h)) := by
  have sz : (seat P h).length+1=h+2 := by simp [seat];omega
  have pre : P <+: seat P h := (List.prefix_append ..).trans (List.prefix_append ..)
  have shape : largeCap h (h+1)=largeCap h (h+1) ∧ h=h ∧ h+2=h+1+1 := ⟨rfl,rfl,rfl⟩
  obtain ⟨ca,ma⟩ := big_copy ad pre sz w s (Or.inl shape)
  exact ⟨⟨0,by erw [rawStep,ca];exact ma⟩,transRank ca ma⟩

theorem fresh_rank (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (x : ActsOn U) (w : Valid (placed U (P++[rt h]) h (h+1)))
    (s : Stable (placed U (P++[rt h]) h (h+1))) :
    Ranked (placed U (P++[rt h]) h (h+1)) :=
  acting_rank x hh ad (strong_root hh) rfl (pointer _ _) rfl w s r

theorem home_iff (v : Valid P) (s : Stable P) (r : Ranked P) (l : LongTail P)
    (hh : 3<h) (ad : P.length+1=h) (w : Valid (top P h)) (sw : Stable (top P h)) :
    Probe P h ↔ Roots P (P++[rt h]) h (h+1) ∧ Replays P (P++[rt h]) h (h+1) := by
  obtain ⟨e,k⟩ := home_step hh ad w sw
  have vh := raw_call_valid w e.choose_spec
  have sh := raw_stable w sw e
  have pre := placed_pre v (P++[rt h]) h (h+1)
  have vb := vh.prefix (List.prefix_of_prefix_length_le vh.starts pre
    (by change 2≤_;rw [placed,image_base];simp)) pre
  rw [←seat_iff hh ad r w sw,k]
  exact repeat_iff v s r l hh (by omega) (by simp;omega) vh sh
    (fresh_rank hh ad r base_acts vb (stable_prefix vh sh pre))

theorem floor_home (n : ℕ) : Under Floor.F (home (Floor.bare (n+1)) (5+2*n)) := by
  obtain ⟨u,_⟩ := floor_cap n
  obtain ⟨v,s⟩ := post (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) u
  exact .step u (home_step (by omega) (bare_call n).1 v s).1

theorem floor_repeat :
    Ranked Named.bo ↔ ∀ n,
    let P := Floor.bare (n+1)
    let h := 5+2*n
    Ranked P → Roots P (P++[rt h]) h (h+1) ∧
      Replays P (P++[rt h]) h (h+1) := by
  rw [floor_test]
  apply forall_congr'
  intro n
  obtain ⟨_,v,s⟩ := bare_under (n+1)
  obtain ⟨w,l⟩ := post (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (floor_cap n).1
  exact forall_congr' fun r=>home_iff v s r (long_bare _) (by omega) (bare_call n).1 w l

#print axioms home_step
#print axioms fresh_rank
#print axioms home_iff
#print axioms floor_home
#print axioms floor_repeat
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
