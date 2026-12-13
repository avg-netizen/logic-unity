import LogicUnity.Lanes.AstraA7.TwoNeed
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open RawStablePrefixAccess

theorem take_long (l : LongTail P) (n : ℕ) : LongTail (P.take n) := by
  intro r a
  rw [List.drop_take] at a
  exact l _ (List.mem_of_mem_take a)

theorem requests_iff (v : Valid P) (s : Stable P) (r : Ranked P) (l : LongTail P)
    (hh : 3<h) (hb : h<b) (ad : V.length+1=b) (rv : Ranked V)
    (w : Valid (placed P V h b)) (sw : Stable (placed P V h b)) :
    Ranked (placed P V h b) ↔ Requests P V h b := by
  refine ⟨fun g _ _ _ a _=>(under_rank w sw g a).2.2,?_⟩
  have ac := acc_transGen_iff.mpr ((ranked_iff_acc v).mp r)
  induction ac generalizing V h b with
  | intro P ax ih =>
    intro k
    have a := assignment hb (show b<b+1 by omega)
    refine (a.action (by simp;omega : (V++[pt h b]).length=b+1-2+1)
      (show 0<h by omega) v s r w sw).mpr ⟨leading_need v hh hb ad w sw k rv,?_⟩
    intro U t vu route vt st rt' low under wt lt _ rz
    have alt : ∃ x y,ReadAt (U.length+1) t x y := by
      rcases low_row (route_long l v s r route) vu vt st low with e|⟨x,y,z⟩
      · exact ⟨2,2,.inl ⟨e,rfl,rfl⟩⟩
      exact ⟨x,y,.inr z⟩
    obtain ⟨x,y,z⟩ := alt
    let f := rename h b (b+1)
    let Z := placed U V h b
    let j := f (U.length+1)
    have ulen := vu.base_len
    have size : Z.length+1=j := by
      unfold Z placed j f
      rw [image_len (by omega) (d:=b+1-2) (by simp;omega),a.up _ (by omega)];omega
    have bds : 2≤x ∧ x≤y ∧ y<U.length+1 := by unfold ReadAt at z;omega
    have pos : 3<f y := by unfold f rename;split_ifs <;> omega
    have inc : f y<j := a.mono bds.2.2
    have br : Branch (Z++[mapRow f t]) (fun _=>Z++answer U x (f y) j) :=
      read_call hh hb ad vu z wt lt
    apply br.iff_rank.mpr
    intro m
    have step := sub under (under_call (br.call m))
    obtain ⟨w',s'⟩ := br.post wt lt m
    rw [read_prefix] at step w' s' ⊢
    have next : Requests (U.take (x-1)) Z (f y) j := fun T p n u=>
      k _ _ (route.need (.read vu z n)) (sub step u)
    by_cases e : x=2
    · have z0 : (U.take (x-1)).drop 1=[] := by
        rw [List.drop_eq_nil_of_le (by simp [e])]
      unfold placed image at step ⊢
      rw [z0,show tr _ []=[] from rfl,List.append_nil] at step ⊢
      exact k _ _ (route.need (.read vu z .start)) (by rw [size];exact step) rz |>.elim
        (fun α g=>by rw [size] at g;exact ⟨α,g⟩)
    have z1 : 2≤x-1 := by omega
    have pre : U.take (x-1) <+: U++[t] := (List.take_prefix ..).trans (List.prefix_append ..)
    have b0 := List.prefix_of_prefix_length_le vt.starts pre
      (by change 2≤_;rw [List.length_take];omega)
    obtain ⟨v0,s0,r0⟩ := under_rank vt st rt' (.pre .self pre b0)
    have d := complete_proper_prefix_strict vt st rt' z1 (by simp;omega)
    rw [List.take_append_of_le_length (by omega)] at d
    exact ih _ (route.descend v s r d) v0 s0 r0
      (take_long ((route_long l v s r route).snoc vu).1 _) pos inc size rz w' s' next

#print axioms take_long
#print axioms requests_iff
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

