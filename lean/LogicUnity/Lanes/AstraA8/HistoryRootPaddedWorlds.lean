import LogicUnity.Lanes.AstraA8.HistoryUniformRootBlocks

/-! Transfer the whole saved-world tower through root-only
padding. At each saved owner the preceding receiving
archive may already have gaps of its own. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {g : ℕ→ℕ} {n m : ℕ} {H K D E P Q : Pat} {Γ : List ℕ}

def archiveAction (g : ℕ→ℕ) (n m x : ℕ) : ℕ :=
  if x≤n then g x else x+(m-n)

def archiveOwners (g : ℕ→ℕ) (n m x : ℕ) : ℕ :=
  if x≤m then x else g (x-(m-n))

theorem archive_stays (h : StrictMono g) (cut : g (n+1)=m+1) : g n≤m := by
  have e := h (show n<n+1 by omega)
  omega

theorem archive_relocate_strict (h : StrictMono g) (le : n≤m)
    (cut : g (n+1)=m+1) : StrictMono (archiveAction g n m) := by
  have last := archive_stays h cut
  intro x y xy
  unfold archiveAction
  split_ifs with lx ly ly
  · exact h xy
  · have z := h.monotone lx
    omega
  · omega
  · omega

theorem archive_owners_strict (h : StrictMono g) (le : n≤m)
    (cut : g (n+1)=m+1) : StrictMono (archiveOwners g n m) := by
  intro x y xy
  unfold archiveOwners
  split_ifs with lx ly ly
  · exact xy
  · have q := h.monotone (show n+1≤y-(m-n) by omega)
    omega
  · omega
  · exact h (by omega)

theorem archive_fixed {x : ℕ} (lo : x≤m) : archiveOwners g n m x=x := if_pos lo

theorem archive_tail {x : ℕ} (le : n≤m) (hi : n<x) :
    archiveOwners g n m (x+(m-n))=g x := by
  unfold archiveOwners
  rw [if_neg (by omega),Nat.add_sub_cancel]

private theorem archive_comp (h : StrictMono g) (le : n≤m)
    (cut : g (n+1)=m+1) (x : ℕ) :
    archiveOwners g n m (archiveAction g n m x)=g x := by
  unfold archiveAction
  split_ifs with lo
  · exact archive_fixed ((h.monotone lo).trans (archive_stays h cut))
  exact archive_tail le (by omega)

private theorem archive_role {i : ℕ} {r : R} (h : StrictMono g) (le : n≤m)
    (cut : g (n+1)=m+1) (row : RowAt i r) :
    roleRow (archiveOwners g n m) (mapRow (archiveAction g n m) r)=roleRow g r := by
  have own : fromEnd (mapRow (archiveAction g n m) r).1 2=archiveAction g n m i := by
    change fromEnd (r.1.map _ ) 2=_
    rw [Loose.last _ (by decide : 0<2) (by have := row.nontrivial;omega),row.own]
  apply Prod.ext
  · change (r.1.map (archiveAction g n m)).dropLast.map (archiveOwners g n m) ++
      [archiveOwners g n m (fromEnd (mapRow (archiveAction g n m) r).1 2)+1] =
      r.1.dropLast.map g++[g (fromEnd r.1 2)+1]
    rw [own,archive_comp h le cut,row.own,←List.map_dropLast,List.map_map]
    exact congrArg (fun xs : Row=>xs++[g i+1])
      (List.map_congr_left (fun x _=>archive_comp h le cut x))
  rfl

/-- Reattach the native block to the actual receiving
archive, using the current owner map below the split and
the exact translation above it. This produces a common
archive to which the uniform block theorem applies. -/
theorem detach_root_shadow
    (h : RoleShadow g (H++D) (K++E)) (cut : g (H.length+1)=K.length+1)
    (v : Unbounded.Tape (H++D)) (w : Unbounded.Tape K)
    (hlen : 2≤H.length) (roots : RootPadding g (H++D) (K++E)) :
    let B := D.map (mapRow (archiveAction g H.length K.length))
    let q := archiveOwners g H.length K.length
    RoleShadow q (K++B) (K++E) ∧ Unbounded.Tape (K++B) ∧ RootPadding q (K++B) (K++E) := by
  intro B q
  have le : H.length≤K.length := by
    have z : H.length+1≤g (H.length+1) := h.mono.id_le _
    omega
  have keep : ∀ x≤K.length,q x=x := fun _ hx=>archive_fixed hx
  have Fs : Ren H.length K.length (fun _=>True) (archiveAction g H.length K.length) := by
    refine ⟨hlen,le,fun _ _=>trivial,?_,fun _ _=>trivial,?_,fun _ _ e=>archive_relocate_strict h.mono le cut e⟩
    · intro x hx;unfold archiveAction;rw [if_pos (hx.trans hlen),h.fix _ hx]
    · intro x hx;exact if_neg (not_le.mpr hx)
  refine ⟨⟨archive_owners_strict h.mono le cut,fun x hx=>keep _ (hx.trans w.1.base_len),?_⟩,
    ren_tape Fs v w (fun _ _ _ _=>trivial),?_⟩
  · intro j hj
    by_cases old : j<K.length
    · rw [keep _ (by omega),Nat.add_sub_cancel,List.getD_append _ _ _ _ old,
        List.getD_eq_getElem _ _ old,List.getElem_append_left old]
      exact ⟨by rw [List.length_append];omega,(role_self w.1 keep old).symm⟩
    let k := j-K.length
    have kj : k<D.length := by
      rw [List.length_append] at hj
      change j<K.length+(D.map _).length at hj
      rw [List.length_map] at hj
      unfold k
      omega
    have oldJ : H.length+k<(H++D).length := by rw [List.length_append];omega
    let x := H.length+k+1
    have eqj : j+1=x+(K.length-H.length) := by unfold x k;omega
    have sh := h.atRow (H.length+k) oldJ
    have a : q (j+1)=g x := by rw [eqj];exact archive_tail le (by unfold x;omega)
    have e := sh.2
    simp only [List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at e
    rw [a,List.getElem_append_right (by omega)]
    have km : k<(D.map (mapRow (archiveAction g H.length K.length))).length := by rw [List.length_map];exact kj
    change _ ∧ _ = roleRow q ((D.map (mapRow (archiveAction g H.length K.length)))[k]'km)
    rw [List.getElem_map]
    have row := v.1.rows (H.length+k) oldJ
    simp only [List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at row
    exact ⟨sh.1,e.trans (archive_role h.mono le cut row).symm⟩
  · intro j hj no
    have large : K.length≤j := by
      by_contra! old
      exact no (j+1) (by omega) (by rw [List.length_append];omega) (keep _ (by omega))
    apply roots j hj
    intro i i0 il eq
    have later : H.length < i := by
      by_contra! low
      have past := (h.mono.monotone low).trans (archive_stays h.mono cut)
      omega
    have top : i+(K.length-H.length)≤(K++B).length := by
      rw [List.length_append] at il
      simp only [B,List.length_append,List.length_map]
      omega
    exact no _ (by omega) top ((archive_tail le later).trans eq)

theorem root_shadow_block_at_owner
    (h : RoleShadow g (H++D) (K++E)) (cut : g (H.length+1)=K.length+1)
    (v : Unbounded.Tape (H++D)) (w : Unbounded.Tape (K++E))
    (hlen : 2≤H.length) (roots : RootPadding g (H++D) (K++E))
    (save : ∀ a∈Γ,a≤H.length)
    (cert : Worlds.Block Unbounded.Tape Γ (H.length+1) D) :
    Worlds.Block Unbounded.Tape (Γ.map g) (K.length+1) E := by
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
  exact root_padded_block mirror (fun _ z=>archive_fixed z) vB w pads u

private theorem prefixes_at_owner
    (h : RoleShadow g P Q) (roots : RootPadding g P Q)
    {i : ℕ} (low : 0 < i) (high : i≤P.length) :
    let H := P.take (i-1)
    let K := Q.take (g i-1)
    RoleShadow g H K ∧ RootPadding g H K ∧ H.length=i-1 ∧ K.length=g i-1 := by
  intro H K
  have top : g i≤Q.length := by
    have e := h.atRow (i-1) (by omega)
    have b := e.1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at b
  have hlen : H.length=i-1 := by unfold H;rw [List.length_take,Nat.min_eq_left (by omega)]
  have klen : K.length=g i-1 := by unfold K;rw [List.length_take,Nat.min_eq_left (by omega)]
  have preH : H<+:P := List.take_prefix ..
  have preK : K<+:Q := List.take_prefix ..
  refine ⟨⟨h.mono,h.fix,?_⟩,?_,hlen,klen⟩
  · intro j hj
    have jI : j+1 < i := by rw [hlen] at hj;omega
    have lo := h.mono jI
    have g0 := h.mono (show 0<j+1 by omega)
    rw [h.fix 0 (by decide)] at g0
    have row := (h.atRow j (hj.trans_le preH.length_le)).2
    have b : g (j+1)-1<K.length := by rw [klen];omega
    obtain ⟨L,pre⟩ := preK
    rw [←pre,List.getD_append _ _ _ _ b] at row
    exact ⟨by rw [klen];omega,row.trans (congrArg (roleRow g) (preH.getElem hj).symm)⟩
  intro j hj unowned
  obtain ⟨a,b,e⟩ := roots j (hj.trans_le preK.length_le) (fun k k0 kp eq=>by
    have jK : j+1<g i := by rw [klen] at hj;omega
    have ki := h.mono.lt_iff_lt.mp (show g k<g i from eq ▸ jK)
    exact unowned k k0 (by rw [hlen];omega) eq)
  exact ⟨a,b,(preK.getElem hj).trans e⟩

private theorem all_saved_bound (real : Unbounded.Real Γ P) : ∀ a∈Γ,a≤P.length := by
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
theorem root_padded_worlds
    (h : RoleShadow g P Q) (roots : RootPadding g P Q)
    (v : Unbounded.Tape P) (w : Unbounded.Tape Q)
    (cert : Unbounded.Real Γ P) : Unbounded.Real (Γ.map g) Q := by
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
    have c : Worlds.Block Unbounded.Tape Γ (H.length+1) D := by
      have e : H.length+1=i := by unfold H;omega
      rwa [e]
    have s : ∀ a∈Γ,a≤H.length := all_saved_bound archive
    have result := root_shadow_block_at_owner
      ((nEq.symm ▸ qEq.symm ▸ h) : RoleShadow g (H++D) (K++E)) cut
      (nEq.symm ▸ v) (qEq.symm ▸ w) nLen (nEq.symm ▸ qEq.symm ▸ roots) s c
    have e : K.length+1=g i := by unfold K;omega
    rwa [e] at result

#print axioms detach_root_shadow
#print axioms root_shadow_block_at_owner
#print axioms root_padded_worlds
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
