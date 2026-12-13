import LogicUnity.Lanes.AstraA8.HistoryRootPaddedWorlds
import LogicUnity.Lanes.AstraA8.HistoryRootPaddedReverse
import LogicUnity.Lanes.AstraA8.Six

/-! Level-uniform saved worlds for a restricted
receiving class. The native certificate is queried
only after admissibility is reflected across the
actual root-padding shadow. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient RawStableSweep
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K D E P Q : Pat} {g f : ℕ→ℕ} {Γ : List ℕ} {Accept : Pat→Prop}

structure RootPolicy (Accept : Pat→Prop) : Prop where
  tape : ∀ {P}, Accept P → Unbounded.Tape P
  reflect : ∀ {P Q} {g : ℕ→ℕ}, RoleShadow g P Q → RootPadding g P Q →
    Unbounded.Tape P → Accept Q → Accept P

theorem role_shadow_width {cap : ℕ} (h : RoleShadow g P Q)
    (v : Valid P) (width : ∀ r∈Q,r.1.length≤cap) :
    ∀ r∈P,r.1.length≤cap := by
  intro r mr
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem mr
  obtain ⟨bound,alignment⟩ := h.atRow j hj
  have pos : 0<g (j+1) := (by omega : 0<j+1).trans_le (h.mono.id_le _)
  have k : g (j+1)-1<Q.length := by omega
  rw [List.getD_eq_getElem _ _ k,e] at alignment
  have len := (v.rows j hj).nontrivial
  rw [e] at len
  have found := width _ (List.getElem_mem k)
  rw [alignment,role_length (by omega)] at found
  exact found

theorem padded_width {cap : ℕ} (h : RoleShadow g P Q)
    (roots : RootPadding g P Q) (v : Valid P) (five : 5≤cap)
    (width : ∀ r∈P,r.1.length≤cap) :
    ∀ r∈Q,r.1.length≤cap := by
  intro r mr
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mr
  by_cases owned : ∃ i,0 < i ∧ i ≤ P.length ∧ g i=j+1
  · obtain ⟨i,pos,bound,own⟩ := owned
    have ik : i-1<P.length := by omega
    have a := (h.atRow (i-1) ik).2
    rw [show i-1+1=i by omega,own,Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj,eq] at a
    rw [a,role_length (by have := (v.rows _ ik).nontrivial;omega)]
    exact width _ (List.getElem_mem ik)
  have gap : Unowned g P.length (j+1) := fun i lo hi e=>owned ⟨i,lo,hi,e⟩
  obtain ⟨a,b,re⟩ := roots j hj gap
  rw [←eq,re]
  exact five

theorem six_root_policy : RootPolicy Six :=
  ⟨fun s=>⟨s.1,s.2.1⟩,fun h _ v w=>⟨v.1,v.2,role_shadow_width h v.1 w.2.2⟩⟩

theorem root_padded_block_for (cls : RootPolicy Accept)
    (h : RoleShadow g (H++D) (H++E)) (same : ∀ x≤H.length,g x=x)
    (v : Unbounded.Tape (H++D)) (w : Unbounded.Tape (H++E))
    (roots : RootPadding g (H++D) (H++E))
    (cert : Worlds.Block Accept Γ (H.length+1) D) :
    Worlds.Block Accept Γ (H.length+1) E := by
  refine ⟨shadow_clear h same v.1 w.1 roots cert.1,?_⟩
  intro T pre f move K len u receiving
  obtain ⟨B,sub,shadow,pads⟩ := shadow_crop_prefix h same roots pre
  have pref : H++B<+:H++D := (List.prefix_append_right_inj ..).2 sub
  have hl : 2≤H.length := by have := move.positive;omega
  have vb := Unbounded.closed.pre v pref
    (List.prefix_of_prefix_length_le v.1.starts pref (by change 2≤(H++B).length;rw [List.length_append];omega))
  have kl := (Worlds.Real.base u).1
  have rt := cls.tape receiving
  have vk := Unbounded.closed.pre rt (List.prefix_append ..)
    (List.prefix_of_prefix_length_le rt.1.starts (List.prefix_append ..) kl)
  have step := shadow_sparse_move shadow same vb.1 move
  have F := step.ren
  rw [Nat.add_sub_cancel,←len,Nat.add_sub_cancel] at F
  have refs : OnRows (Names Γ (H.length+1) B) B :=
    fun r mem x mx=>.inr (.inr (.inr ⟨r,mem,mx⟩))
  obtain ⟨align,tape⟩ := shadow_rebase shadow same vb vk F refs
  have pa := rebase_root_padding shadow vk.1 same F pads
  have rank := cert.2 B sub f step K len u (cls.reflect align pa tape receiving)
  exact root_padded_rank ⟨_,_,_,align,tape,rt⟩ pa rank

theorem root_shadow_block_for (cls : RootPolicy Accept)
    (h : RoleShadow g (H++D) (K++E)) (cut : g (H.length+1)=K.length+1)
    (v : Unbounded.Tape (H++D)) (w : Unbounded.Tape (K++E))
    (hlen : 2≤H.length) (roots : RootPadding g (H++D) (K++E))
    (save : ∀ a∈Γ,a≤H.length)
    (cert : Worlds.Block Accept Γ (H.length+1) D) :
    Worlds.Block Accept (Γ.map g) (K.length+1) E := by
  let f := archiveAction g H.length K.length
  have kl := (show H.length+1≤g (H.length+1) from h.mono.id_le _)
  have le : H.length≤K.length := by omega
  have wK := Unbounded.closed.pre w (List.prefix_append ..)
    (List.prefix_of_prefix_length_le w.1.starts (List.prefix_append ..) (hlen.trans le))
  obtain ⟨mirror,vB,pads⟩ := detach_root_shadow h cut v wK hlen roots
  have seek : f (H.length+1)=K.length+1 := by
    change archiveAction g H.length K.length (H.length+1)=K.length+1
    unfold archiveAction
    rw [if_neg (by omega)]
    omega
  have move : SparseMove Γ (H.length+1) D f := by
    refine ⟨by omega,by rw [seek];omega,?_,?_,fun _ _ e=>archive_relocate_strict h.mono le cut e⟩
    · intro x small
      change archiveAction g H.length K.length x=x
      unfold archiveAction
      rw [if_pos (small.trans hlen),h.fix _ small]
    · intro d
      rw [seek]
      unfold f archiveAction
      rw [if_neg (by omega)]
      omega
  have e : Γ.map f=Γ.map g :=
    List.map_congr_left (fun a aa=>if_pos (save a aa))
  have u := cert.map move
  rw [e,seek] at u
  exact root_padded_block_for cls mirror (fun _ z=>archive_fixed z) vB w pads u

theorem saved_bound_for (real : Worlds.Real Accept Γ P) : ∀ a∈Γ,a≤P.length := by
  induction Γ with
  | nil => simp
  | cons i Γ ih =>
    obtain ⟨old,_,hi,_,_⟩ := Worlds.pushed.mp real
    intro a aMem
    rcases List.mem_cons.mp aMem with rfl|m
    · exact hi
    exact ih old _ m

/-- Arbitrarily many saved levels are transported, not
merely the rank at the current full receiving tape.
Their universal block tests are preserved after cuts in
and beyond multiple independent root gaps. -/
theorem root_padded_worlds_for (cls : RootPolicy Accept)
    (h : RoleShadow g P Q) (roots : RootPadding g P Q)
    (v : Unbounded.Tape P) (w : Unbounded.Tape Q)
    (cert : Worlds.Real Accept Γ P) : Worlds.Real Accept (Γ.map g) Q := by
  induction Γ generalizing P Q with
  | nil => exact ⟨w.1.base_len,root_padded_rank ⟨P,Q,g,h,v,w⟩ roots (Worlds.Real.base cert).2⟩
  | cons i Γ ih =>
    obtain ⟨native,lo,hi,archive,block⟩ := Worlds.pushed.mp cert
    have l : i≤g i := h.mono.id_le i
    have top : g i≤Q.length := by
      have e := (h.atRow (i-1) (by omega)).1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at e
    obtain ⟨preSh,prePad,preN,preQ⟩ := prefixes_at_owner h roots (by omega : 0 < i) hi
    let H := P.take (i-1)
    let K := Q.take (g i-1)
    let D := P.drop (i-1)
    let E := Q.drop (g i-1)
    have nEq : H++D=P := List.take_append_drop ..
    have qEq : K++E=Q := List.take_append_drop ..
    have nLen : 2≤H.length := by change 2≤(P.take (i-1)).length;omega
    have qLen : 2≤K.length := by change 2≤(Q.take (g i-1)).length;omega
    have vH := Unbounded.closed.pre v (List.take_prefix ..)
      (List.prefix_of_prefix_length_le v.1.starts (List.take_prefix ..) nLen)
    have wK := Unbounded.closed.pre w (List.take_prefix ..)
      (List.prefix_of_prefix_length_le w.1.starts (List.take_prefix ..) qLen)
    have cut : g (H.length+1)=K.length+1 := by
      unfold H K
      rw [preN,preQ,Nat.sub_add_cancel (by omega : 1 ≤ i),Nat.sub_add_cancel (by omega : 1≤g i)]
    rw [List.map_cons]
    refine Worlds.pushed.mpr ⟨ih h roots v w native,by omega,top,ih preSh prePad vH wK archive,?_⟩
    have c : Worlds.Block Accept Γ (H.length+1) D := by
      have e : H.length+1=i := by unfold H;omega
      rwa [e]
    have s : ∀ a∈Γ,a≤H.length := saved_bound_for archive
    have result := root_shadow_block_for cls
      ((nEq.symm ▸ qEq.symm ▸ h) : RoleShadow g (H++D) (K++E)) cut
      (nEq.symm ▸ v) (qEq.symm ▸ w) nLen (nEq.symm ▸ qEq.symm ▸ roots) s c
    have e : K.length+1=g i := by unfold K;omega
    rwa [e] at result

#print axioms root_padded_block_for
#print axioms root_padded_worlds_for
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
