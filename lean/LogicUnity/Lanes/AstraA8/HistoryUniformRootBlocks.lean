import LogicUnity.Lanes.AstraA8.HistoryRebaseRootPadding

/-! Root padding preserves the native block certificate
in every compatible saved receiving world, not just at
the archive where the original placement was given. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient RawStableSweep
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K D E F : Pat} {g f : ℕ→ℕ} {Γ : List ℕ}

private theorem core_split {i : ℕ} {r : R} (row : RowAt i r) :
    r.1=r.1.dropLast++[i+1] := by
  have e := row_split_last row
  conv_lhs => rw [e]
  conv_rhs =>
    enter [1,1]
    rw [e]
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp [List.append_assoc]

private theorem marker_distinct_core {i x : ℕ} {r : R} (u : RowAt i r)
    (lo : x < i+1) (mem : x∈r.1) : x∈r.1.dropLast := by
  rw [core_split u] at mem
  exact (List.mem_append.mp mem).resolve_right (by simpa using lo.ne)

private theorem role_src {i : ℕ} {r : R} (u : RowAt i r)
    (m : StrictMono g) (fix : ∀ x≤2,g x=x) : src (roleRow g r)=g (src r) := by
  unfold src
  rw [role_head u]
  by_cases low : hd r<3
  · rw [if_pos low,if_pos (by rw [fix _ (by omega)];exact low)]
    exact role_end (by decide) u.nontrivial
  have l : 3≤g (hd r) := (by omega : 3≤hd r).trans (m.id_le _)
  rw [if_neg low,if_neg (by omega)]
  exact (role_cuts u).1

private theorem padded_lookup
    (h : RoleShadow g (H++D) (H++E)) {j : ℕ} (hj : j<D.length) :
    ∃ (k : ℕ) (hk : k<E.length), g (H.length+j+1)=H.length+k+1 ∧ E[k]=roleRow g D[j] := by
  have pos : H.length<g (H.length+j+1) :=
    (show H.length<H.length+j+1 by omega).trans_le (h.mono.id_le _)
  have x := h.atRow (H.length+j) (by rw [List.length_append];omega)
  let k := g (H.length+j+1)-1-H.length
  have x1 := x.1
  rw [List.length_append] at x1
  have hk : k<E.length := by unfold k;omega
  have e := x.2
  rw [List.getD_append_right _ _ _ _ (by omega),List.getD_eq_getElem _ _ hk] at e
  simp only [List.getElem_append_right (show H.length≤H.length+j by omega),Nat.add_sub_cancel_left] at e
  exact ⟨k,hk,by unfold k;omega,e⟩

theorem shadow_names
    (h : RoleShadow g (H++D) (H++E)) (same : ∀ x≤H.length,g x=x)
    (v : Valid (H++D)) :
    ∀ x, Names Γ (H.length+1) D x → Names Γ (H.length+1) E x := by
  rintro x (lo|mem|top|⟨t,mt,mx⟩)
  · exact .inl lo
  · exact .inr (.inl mem)
  · exact .inr (.inr (.inl top))
  by_cases tail : H.length+1≤x
  · exact .inr (.inr (.inl tail))
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mt
  obtain ⟨k,hk,_,map⟩ := padded_lookup h hj
  have row := v.rows (H.length+j) (by rw [List.length_append];omega)
  simp only [List.getElem_append_right (show H.length≤H.length+j by omega),Nat.add_sub_cancel_left] at row
  have old : x∈D[j].1.dropLast := marker_distinct_core row (by omega) mx
  have actual : x∈E[k].1.dropLast := by
    rw [map,role_core,←same x (by omega)]
    exact List.mem_map_of_mem old
  exact .inr (.inr (.inr ⟨_,List.getElem_mem hk,(List.dropLast_sublist _).subset actual⟩))


/-- In the old archive exactly the same tested references
are present, except for roots, which mention only base
values. So an actual sparse relocation can be used for
the native certified block as well. -/
theorem shadow_sparse_move
    (h : RoleShadow g (H++D) (H++E)) (same : ∀ x≤H.length,g x=x)
    (v : Valid (H++D)) (move : SparseMove Γ (H.length+1) E f) :
    SparseMove Γ (H.length+1) D f :=
  ⟨move.positive,move.nonshrinking,move.fix,move.tail,
    fun a b lt=> move.lt (shadow_names h same v _ a) (shadow_names h same v _ b) lt⟩

/-- Clear is unchanged on the old references. The
exception for unsaved passive references still uses the
same test against the row's actual source. -/
theorem shadow_clear
    (h : RoleShadow g (H++D) (H++E)) (same : ∀ x≤H.length,g x=x)
    (v : Valid (H++D)) (w : Valid (H++E))
    (roots : RootPadding g (H++D) (H++E)) (clear : Clear Γ (H.length+1) D) :
    Clear Γ (H.length+1) E := by
  intro t mt x mx
  by_cases hi : H.length+1≤x
  · exact .inr (.inr (.inl hi))
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem mt
  let u := H.length+k+1
  by_cases pad : Unowned g (H++D).length u
  · have atR : H.length+k<(H++E).length := by rw [List.length_append];omega
    obtain ⟨a,b,e⟩ := roots (H.length+k) atR pad
    have row := w.rows (H.length+k) atR
    simp only [List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at e row
    rw [e] at row mx
    have own : a=u := row.own
    have next : b=u+1 := row.next
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
    rcases mx with rfl|rfl|rfl|rfl|rfl
    · exact .inl (by decide)
    · exact .inl (by decide)
    · exact .inl (by decide)
    · unfold u at own;omega
    · unfold u at next;omega
  classical
  unfold Unowned at pad
  push Not at pad
  obtain ⟨i,pos,il,eq⟩ := pad
  have higher : H.length < i := by
    by_contra! low
    rw [same _ low] at eq
    unfold u at eq
    omega
  let j := i-1-H.length
  have hj : j<D.length := by
    rw [List.length_append] at il
    unfold j
    omega
  have ei : H.length+j+1=i := by unfold j;omega
  obtain ⟨b,bok,addr,er⟩ := padded_lookup h hj
  have bk : b=k := by
    rw [ei,eq] at addr
    unfold u at addr
    omega
  subst b
  have r := v.rows (H.length+j) (by rw [List.length_append];omega)
  simp only [List.getElem_append_right (show H.length≤H.length+j by omega),Nat.add_sub_cancel_left] at r
  have s := role_rowAt h.mono r
  rw [ei,eq] at s
  have core := marker_distinct_core s (by unfold u;omega) (er ▸ mx)
  rw [role_core] at core
  obtain ⟨y,my,yEq⟩ := List.mem_map.mp core
  have yLow : y≤H.length := by have z : y≤g y := h.mono.id_le _;omega
  have e : y=x := (same _ yLow).symm.trans yEq
  subst y
  rcases clear _ (List.getElem_mem hj) _ ((List.dropLast_sublist _).subset my) with p|p|p|⟨after,ne⟩
  · exact .inl p
  · exact .inr (.inl p)
  · omega
  refine .inr (.inr (.inr ⟨after,?_⟩))
  rw [er,role_src r h.mono h.fix,←same x (by omega)]
  exact fun e=>ne (h.mono.injective e)

/-- Every actual receiving prefix retains precisely an
initial segment of the native owners, even when the
receiving cut lands in a gap. -/
theorem shadow_crop_prefix
    (h : RoleShadow g (H++D) (H++E)) (same : ∀ x≤H.length,g x=x)
    (roots : RootPadding g (H++D) (H++E)) (sub : F<+:E) :
    ∃ B, B<+:D ∧ RoleShadow g (H++B) (H++F) ∧ RootPadding g (H++B) (H++F) := by
  let w := (H++F).length
  let p := fun k=>g (H.length+k)≤w
  let k := Nat.findGreatest p D.length
  have kmax : k≤D.length := Nat.findGreatest_le ..
  have nz : p 0 := by
    change g (H.length+0)≤(H++F).length
    rw [Nat.add_zero,same _ le_rfl,List.length_append]
    omega
  have keep : p k := Nat.findGreatest_spec (m:=0) (Nat.zero_le _) nz
  let B := D.take k
  have lenB : B.length=k := by unfold B;rw [List.length_take,Nat.min_eq_left kmax]
  have preD : (H++B)<+:(H++D) := (List.prefix_append_right_inj ..).2 (List.take_prefix ..)
  have preE : (H++F)<+:(H++E) := (List.prefix_append_right_inj ..).2 sub
  have rep := preE
  obtain ⟨extra,eq⟩ := rep
  have short : ∀ i≤(H++B).length,g i≤w := by
    intro i bound
    rw [List.length_append,lenB] at bound
    exact (h.mono.monotone bound).trans keep
  have big : ∀ i≤(H++D).length,g i≤w → i≤(H++B).length := by
    intro i bound hi
    rw [List.length_append] at bound
    rw [List.length_append,lenB]
    by_cases older : i≤H.length
    · omega
    have e : H.length+(i-H.length)=i := by omega
    have q : p (i-H.length) := by unfold p;rw [e];exact hi
    have lim : i-H.length≤k := Nat.le_findGreatest (by omega) q
    omega
  refine ⟨B,List.take_prefix ..,⟨h.mono,h.fix,?_⟩,?_⟩
  · intro j hj
    have old := h.atRow j (hj.trans_le preD.length_le)
    have b := short (j+1) (by omega)
    have pos := h.mono (show 0<j+1 by omega)
    rw [h.fix 0 (by decide)] at pos
    have place : g (j+1)-1<(H++F).length := by change g (j+1)≤(H++F).length at b;omega
    have r := old.2
    rw [←eq,List.getD_append _ _ _ _ place] at r
    exact ⟨b,r.trans (congrArg (roleRow g) (preD.getElem hj).symm)⟩
  intro j hj no
  have ofOld : Unowned g (H++D).length (j+1) := by
    intro i i0 il r
    have b : g i≤w := by rw [r];change j+1≤(H++F).length;omega
    exact no i i0 (big i il b) r
  obtain ⟨a,b,e⟩ := roots j (hj.trans_le preE.length_le) ofOld
  exact ⟨a,b,(preE.getElem hj).trans e⟩

/-- Uniform moving closure for adding arbitrary canonical
root gaps **inside a certified block**. Quantifies over
all valid receiving prefixes, all sparse actions on the
actual supported names, and all receiving saved worlds.
Neither a fixed receiving tape nor a bound on gaps is
imposed. -/
theorem root_padded_block
    (h : RoleShadow g (H++D) (H++E)) (same : ∀ x≤H.length,g x=x)
    (v : Unbounded.Tape (H++D)) (w : Unbounded.Tape (H++E))
    (roots : RootPadding g (H++D) (H++E))
    (cert : Worlds.Block Unbounded.Tape Γ (H.length+1) D) :
    Worlds.Block Unbounded.Tape Γ (H.length+1) E := by
  refine ⟨shadow_clear h same v.1 w.1 roots cert.1,?_⟩
  intro T pre f move K len u receiving
  obtain ⟨B,sub,shadow,pads⟩ := shadow_crop_prefix h same roots pre
  have pref : H++B<+:H++D := (List.prefix_append_right_inj ..).2 sub
  have hl : 2≤H.length := by have := move.positive;omega
  have vb := Unbounded.closed.pre v pref
    (List.prefix_of_prefix_length_le v.1.starts pref (by change 2≤(H++B).length;rw [List.length_append];omega))
  have kl := (Worlds.Real.base u).1
  have vk := Unbounded.closed.pre receiving (List.prefix_append ..)
    (List.prefix_of_prefix_length_le receiving.1.starts (List.prefix_append ..) kl)
  have step := shadow_sparse_move shadow same vb.1 move
  have F := step.ren
  rw [Nat.add_sub_cancel,←len,Nat.add_sub_cancel] at F
  have refs : OnRows (Names Γ (H.length+1) B) B :=
    fun r mem x mx=>.inr (.inr (.inr ⟨r,mem,mx⟩))
  obtain ⟨align,tape⟩ := shadow_rebase shadow same vb vk F refs
  have pa := rebase_root_padding shadow vk.1 same F pads
  have rank := cert.2 B sub f step K len u tape
  exact root_padded_rank ⟨_,_,_,align,tape,receiving⟩ pa rank

#print axioms shadow_sparse_move
#print axioms shadow_clear
#print axioms shadow_crop_prefix
#print axioms root_padded_block
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
