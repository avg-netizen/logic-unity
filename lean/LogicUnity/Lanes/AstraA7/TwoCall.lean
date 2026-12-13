import LogicUnity.Lanes.AstraA7.TwoSweep
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- Express each scheduled packet by the chain on the entire ordinary copy. -/
theorem work (v : Valid (U++[t])) (s : Stable U) (run : copied (U++[t])=some (U++B))
    (e : B[k]?=some r) (su : suitable r.1=true) :
    Packets.plan U t (U.length+k) r=inserted (U++B) (gapLo r) (gapHi r) := by
  obtain ⟨C,eq,_,w⟩ := Band.copy_schedule v s run
  obtain rfl := List.append_cancel_left eq
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp e
  have y := (w k lt).2
  have z := (w k lt).1
  unfold remap at z
  obtain ⟨L,cp,g⟩ := Option.map_eq_some_iff.mp z
  have u := ap_length cp
  simp only [Packets.plan,Nat.add_sub_cancel_left]
  apply Eq.symm
  apply y
  rw [←g] at su
  simpa only [suitable,←u] using su

theorem can_move (u : RowAt i t) (lo : 2≤cutLo t) (v : Valid U)
    (cp : copied (U++[t])≠none) : Raw.case (U++[t])=.M := by
  have z := v.base_len
  obtain ⟨L,k⟩ := t
  rw [Raw.case,if_neg (by simp;omega),if_neg cp,kind_concat (by omega)]
  have st := u.step
  simp only [cutLo,fromEnd] at lo
  simp only [StepAllowed] at st
  have bad (e : L.take 3=[0,1,2]) (a : L.length-(k+2)=1) : False := by
    rw [a] at lo
    cases L with
    | nil => contradiction
    | cons x L =>
      cases L with
      | nil => contradiction
      | cons y L =>
        simp at e
        simp [e.2.1] at lo
  split_ifs with e f
  · exact (bad e.1 (by omega)).elim
  · exact (bad f.1 (by omega)).elim
  rfl

/-- Any successful translated call whose original lower cut is internal
has a literal matching call, including all completions. -/
theorem Assignment.call (A : Assignment d f) (ad : V.length=d+1)
    (v : Valid (U++[t])) (vu : Valid U) (s : Stable U) (lo : 2≤cutLo t)
    (w : Valid (image V f U++[mapRow f t])) (wv : Valid (image V f U))
    (sw : Stable (image V f U)) (ok : copied (image V f U++[mapRow f t])≠none) :
    ∃ Q, Raw.case (U++[t])=.M ∧ M (U++[t])=some Q ∧
      M (image V f U++[mapRow f t])=some (image V f Q) := by
  obtain ⟨B,cp,cq⟩ := A.copy v vu lo ad w wv ok
  change copied (image V f U++[mapRow f t])=some (image V f U++tr f B) at cq
  have vp := copied_valid v cp
  have wp := copied_valid w cq
  have l := vu.base_len
  have eq := image_add (U:=U) (by omega) V f B
  have len := image_len (U:=U) (by omega) ad f
  rw [←eq] at wp
  refine ⟨_,can_move (rowAt_last v) lo vu (by rw [cp];simp),Packets.M_attach v s cp,?_⟩
  rw [Packets.M_attach w sw cq,image_add (by omega),len]
  congr 2
  symm
  apply A.attach (by omega)
  intro k r e su
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp e
  have atB : (tr f B)[k]?=some (mapRow f B[k]) := by simp [tr,lt]
  have atP := vp.rows (U.length+k) (by simp [lt])
  rw [List.getElem_append_right (by omega)] at atP
  simp only [Nat.add_sub_cancel_left] at atP
  rw [work v s cp (List.getElem?_eq_getElem lt) su,←len,
    work w sw cq atB (by simpa only [mapRow,suitable,List.length_map] using su),←eq]
  exact A.gap vp ad wp atP su (by rw [List.length_append];omega)

#print axioms work
#print axioms can_move
#print axioms Assignment.call
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
