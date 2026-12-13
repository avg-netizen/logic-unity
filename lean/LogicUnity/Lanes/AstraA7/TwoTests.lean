import LogicUnity.Lanes.AstraA7.TwoList
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem probe_requests (v : Valid P) (s : Stable P) (r : Ranked P) (l : LongTail P)
    (hh : 3<h) (ad : P.length+1=h) (w : Valid (top P h)) (sw : Stable (top P h)) :
    Probe P h ↔ Requests P (P++[rt h]) h (h+1) := by
  have sz : (seat P h).length+1=h+2 := by simp [seat];omega
  have p : P <+: seat P h := (List.prefix_append ..).trans (List.prefix_append ..)
  have shape : largeCap h (h+1)=largeCap h (h+1) ∧ h=h ∧ h+2=h+1+1 := ⟨rfl,rfl,rfl⟩
  obtain ⟨ca,ma⟩ := big_copy ad p sz w sw (Or.inl shape)
  have pre : P++[rt h] <+: top P h := (List.prefix_append ..).trans (List.prefix_append ..)
  have rv := (strong_root hh).apply ad
    (w.prefix (v.starts.trans (List.prefix_append ..)) pre) (stable_prefix w sw pre) r
  rw [←seat_iff hh ad r w sw,top,transRank ca ma]
  exact requests_iff v s r l hh (by omega) (by simp;omega) rv (M_valid w ma)
    (raw_stable w sw ⟨0,by erw [rawStep,ca];exact ma⟩)

theorem post {X Y : Pat} (v : Valid X) (s : Stable X) (a : Under X Y) : Valid Y ∧ Stable Y := by
  induction a with
  | self => exact ⟨v,s⟩
  | pre _ p b ih => exact ⟨ih.1.prefix b p,stable_prefix ih.1 ih.2 p⟩
  | step _ e ih => exact ⟨raw_call_valid ih.1 e.choose_spec,raw_stable ih.1 ih.2 e⟩

def Ask (P : Pat) (h : ℕ) := Requests P (P++[rt h]) h (h+1)

theorem bo_requests : Ranked Named.bo ↔ ∀ n,Ranked (paired n) → Ask (paired n) (5+2*n) := by
  rw [bo_test]
  apply forall_congr'
  intro n
  obtain ⟨w,sw⟩ := post (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (bo_cap n).1
  exact forall_congr' fun r=>probe_requests (Floor.pair_info n).1 (paired_stable n) r
    (long_paired n) (by omega) (by rw [paired_history];exact (PairMoves.history_info n).1) w sw

theorem floor_requests : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Ask (Floor.bare (n+1)) (5+2*n) := by
  rw [floor_test]
  apply forall_congr'
  intro n
  obtain ⟨w,sw⟩ := post (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (floor_cap n).1
  obtain ⟨_,v,s⟩ := bare_under (n+1)
  exact forall_congr' fun r=>probe_requests v s r (long_bare _) (by omega) (bare_call n).1 w sw

theorem finite_floor (r : Ranked (Floor.bare (n+1))) :
    let P := Floor.bare (n+1)
    let h := 5+2*n
    ∃ L,Listed P (P++[rt h]) h (h+1) L := by
  obtain ⟨_,v,s⟩ := bare_under (n+1)
  exact finite_need v s r _ _ _

theorem cap_requests (ad : P.length+1=h) (pre : P <+: V) (sz : V.length+1=b)
    (hh : 3<h) (hb : h<b) (l : LongTail P)
    (v : Valid (V++[pt h b]++[largeCap h b])) (s : Stable (V++[pt h b]++[largeCap h b]))
    (r : Ranked (V++[pt h b])) :
    Ranked (V++[pt h b]++[largeCap h b]) ↔ Requests P V h b := by
  have shape : largeCap h b=largeCap h b ∧ h=h ∧ b+1=b+1 := ⟨rfl,rfl,rfl⟩
  obtain ⟨ca,ma⟩ := big_copy ad (pre.trans (List.prefix_append ..)) (by simp;omega) v s (Or.inl shape)
  have sub := List.prefix_append V [pt h b]
  have pre' := pre.trans sub
  have b0 := List.prefix_of_prefix_length_le v.starts (pre'.trans (List.prefix_append ..))
    (by change 2≤_;omega)
  have w := v.prefix (b0.trans pre') (List.prefix_append ..)
  have sw := stable_prefix v s (List.prefix_append ..)
  obtain ⟨vp,sp,rp⟩ := under_rank w sw r (.pre .self pre' b0)
  have rv := (under_rank w sw r (.pre .self sub (b0.trans pre))).2.2
  rw [transRank ca ma]
  exact requests_iff vp sp rp l hh hb sz rv (M_valid v ma)
    (raw_stable v s ⟨0,by erw [rawStep,ca];exact ma⟩)

theorem restart_requests (x : Stock (N+1) V n) (l : LongTail (front V n)) :
    let U := front V n
    let a := U.length+1
    let W := U++[rt a,Stages.pair 2 a (a+1)]
    Ranked (W++[pt a (a+2)]) → (Ranked (U++restart a) ↔ Requests U W a (a+2)) := by
  intro U a W r
  have z : 3<a := by
    have k := (head_pre x).length_le
    change 6≤U.length at k
    unfold a;omega
  have e : U++restart a=W++[pt a (a+2)]++[largeCap a (a+2)] := by simp [restart,W]
  obtain ⟨_,v,s,_⟩ := restart_call x 0
  change Valid (U++restart a) at v
  change Stable (U++restart a) at s
  rw [e] at v s ⊢
  exact cap_requests rfl (List.prefix_append ..) (by simp [W,a]) z (by omega) l v s r

#print axioms probe_requests
#print axioms post
#print axioms bo_requests
#print axioms floor_requests
#print axioms finite_floor
#print axioms cap_requests
#print axioms restart_requests
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
