import LogicUnity.Lanes.AstraA8.HistoryFreshRelayReturn
import LogicUnity.Lanes.AstraA8.HistoryBufferedSelfRead

/-! A hypothetical receiving archive can open interior
slots. The original M is still taken on the real tape,
and rank is reflected without claiming virtual receipts. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {W K D : Pat} {q : R} {g f : ℕ→ℕ}

theorem retarget_affine_ren
    (h : RoleShadow g W K) (v : Valid W) :
    Ren W.length K.length (fun _=>True) (retargetOwner g W.length (K.length+1)) := by
  have b := v.base_len
  have top := (h.atRow (W.length-1) (by omega)).1
  rw [Nat.sub_add_cancel (by omega : 1≤W.length)] at top
  have n : W.length≤K.length := ((h.mono.id_le W.length) : W.length≤g W.length).trans top
  refine ⟨b,n,fun _ _=>trivial,?_,fun _ _=>trivial,?_,fun _ _ e=>retarget_strict h.mono (by omega) e⟩
  · intro x small
    rw [retarget_old (small.trans b),h.fix _ small]
  · intro x y
    unfold retargetOwner
    rw [if_neg (by omega)]
    omega

/-- A root-padded shadow extends over any aligned
literal write. The archive spacing may be arbitrary;
only the newly written suffix translates affinely. -/
theorem extend_padded_archive
    (h : RoleShadow g W K) (old : Valid W) (roots : RootPadding g W K)
    (write : Valid (W++D)) :
    let f := retargetOwner g W.length (K.length+1)
    RoleShadow f (W++D) (K++D.map (mapRow f)) ∧
      RootPadding f (W++D) (K++D.map (mapRow f)) := by
  intro f
  have move := retarget_affine_ren h old
  have n := move.le
  have base := old.base_len
  refine ⟨⟨fun _ _ lt=>move.lt trivial trivial lt,move.fix,?_⟩,?_⟩
  · intro j hj
    by_cases early : j<W.length
    · have eq : f (j+1)=g (j+1) := retarget_old (by omega)
      have a := h.atRow j early
      have ge := h.mono (show 0<j+1 by omega)
      rw [h.fix 0 (by decide)] at ge
      have lt : g (j+1)-1<K.length := by have := a.1;omega
      change f (j+1)≤_ ∧ _ =_
      rw [eq,List.getD_append _ _ _ _ lt,List.getElem_append_left early]
      exact ⟨a.1.trans (by simp),a.2.trans (role_eq_of_core (old.rows j early) (fun x le=>(retarget_old (by omega)).symm))⟩
    let jD := j-W.length
    have jd : jD<D.length := by rw [List.length_append] at hj;unfold jD;omega
    have first : W.length<j+1 := by omega
    have e : f (j+1)=K.length+1+jD := by
      have e := move.shift _ first
      change f (j+1)=_ at e
      unfold jD
      omega
    have next : f (j+1+1)=f (j+1)+1 := by
      have a := move.shift (j+1+1) (by omega)
      have b := move.shift (j+1) first
      change f (j+1+1)=_ at a
      change f (j+1)=_ at b
      rw [a,b]
      omega
    rw [e]
    refine ⟨by rw [List.length_append,List.length_map];omega,?_⟩
    rw [List.getD_append_right _ _ _ _ (by omega),show K.length+1+jD-1-K.length=jD by omega,
      List.getD_eq_getElem _ _ (by rw [List.length_map];exact jd),List.getElem_map,
      role_eq_map (write.rows j hj) next,List.getElem_append_right (by omega)]
  · intro j hj no
    have oldJ : j<K.length := by
      by_contra! later
      let a := W.length+1+(j-K.length)
      have bound : a≤(W++D).length := by
        rw [List.length_append,List.length_map] at hj
        rw [List.length_append]
        unfold a
        omega
      have p := move.shift a (by unfold a;omega)
      apply no a (by unfold a;omega) bound
      change f a=_ at p
      rw [p]
      unfold a
      omega
    rw [List.getElem_append_left oldJ]
    exact roots j oldJ (fun a a0 ale eq=>no a a0 (by rw [List.length_append];omega) ((retarget_old ale).trans eq))

/-- The same literal donor can be tested in a genuinely
interior-padded archive. This returns rank of the real
caller only, so hypothetical saved slots may occur
between old saves rather than at the newest end. -/
theorem Real.clean_interior_buffered_rank
    (donor : Real Unbounded.Tape (cutLo q::Γ) W)
    (recv : Real Unbounded.Tape (Γ.map f) K)
    (tape : Unbounded.Tape (W++[q])) (archive : Unbounded.Tape K)
    (shadow : RoleShadow g W K) (root : RootPadding g W K)
    (high : 3≤hd q) (fit : Fits q (spanRows W q))
    (place : Ren (cutLo q-1) K.length (SelfReadNames Γ W q) f)
    (reads : ∀ t∈spanRows W q,∀ x∈t.1,
      f x=retargetOwner g W.length (K.length+1) (act q x)) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y := by
  intro Y
  let B := (spanRows W q).map (mapRow (act q))
  let a := retargetOwner g W.length (K.length+1)
  have hlen := (Real.base donor).1
  have old : Valid W := tape.1.prefix
    (List.prefix_of_prefix_length_le tape.1.starts (List.prefix_append ..) hlen) (List.prefix_append ..)
  obtain ⟨_,lo,_,_,whole⟩ := pushed.mp donor
  have names : OnRows (SelfReadNames Γ W q) (spanRows W q) :=
    fun t m x mx=>.inr (.inr (.inr ⟨t,m,mx⟩))
  have mapped := (whole.pre (List.take_prefix ..)).map_ren place lo (fun x m=>.inr (.inl m)) names
  have eq : (spanRows W q).map (mapRow f)=B.map (mapRow a) := by
    unfold B
    rw [List.map_map]
    apply List.map_congr_left
    intro t m
    unfold mapRow
    simp only [List.map_map,Function.comp_apply]
    rw [List.map_congr_left (reads t m)]
    rfl
  have pin : f (cutLo q)=K.length+1 := by
    rw [place.shift _ (by omega)]
    have := place.le
    omega
  change Block Unbounded.Tape (Γ.map f) (f (cutLo q)) ((spanRows W q).map (mapRow f)) at mapped
  rw [eq,pin] at mapped
  have c := clean_pre tape.2 (List.prefix_append W [q])
  have run := m_run tape.1 c high fit
  have tY : Unbounded.Tape Y := ⟨M_valid tape.1 run,clean_copied tape.1 c high fit⟩
  have tk := ren_tape (retarget_affine_ren shadow old) tY archive (fun _ _ _ _=>trivial)
  have paid := recv.extend Unbounded.policy mapped tk
  obtain ⟨sh,pad⟩ := extend_padded_archive shadow old root tY.1
  have rank := root_padded_reverse_rank ⟨Y,_,a,sh,tY,tk⟩ pad paid.base.2
  exact ⟨(ranked_iff_acc tape.1).mpr
    (.intro _ (by rintro Z ⟨i,go⟩;rw [step_M (high_case tape.1 high fit) run go];exact rank)),run⟩

#print axioms Real.clean_interior_buffered_rank
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
