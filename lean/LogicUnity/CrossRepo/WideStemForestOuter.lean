import LogicUnity.CrossRepo.WideStemForestView

/-! Outer expansion copies a valid stable bare body
together with any even decoration. The old histories
remain readable in the first retained copy. -/
namespace LogicUnity.CrossRepo.WideStemForest

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideOuterHeadTail WideOuterHeadBody
open LogicUnity.CrossRepo.WideHeadRowTrace WideNativeEmptyLead
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy

def suffixGate {h d : ℕ} (C : Body h d) (T : Pat) : Pat :=
  (C.prefix++T)++[nodeRow C.H.a (C.prefix.length+T.length+1)]

theorem suffixGate_limit {h d : ℕ} (C : Body h d) (T : Pat) : case (suffixGate C T)=.limit := by
  have p : base<+:(C.prefix++T) := C.valid.starts.trans (List.prefix_append ..)
  obtain ⟨D,e⟩ := p
  have pos : C.H.a≠0 := by have := C.H.old; omega
  unfold suffixGate
  rw [←e,case_node]
  simp [pos]

theorem open_suffix {h d : ℕ} (C : Body h d) (T : Pat)
    (even : ∀ r∈T,suitable r.1=false) (named : C.H.names T) (good : Valid (suffixGate C T)) (m : ℕ) :
    ∃ (D : Body h d) (e : ℕ),D.H=C.H.shift e ∧ D.block=C.block.map (mapRow (sh C.H.a e)) ∧ C.pre<+:D.pre ∧ C.archiveSuitable D ∧ C.archiveNames D ∧
      E (suffixGate C T) (m+1)=some (D.prefix++T.map (mapRow (sh C.H.a e))) := by
  let U := C.pre
  let a := C.H.a
  let W := C.block++T
  have v : Valid (U++W) := by
    apply good.prefix
    · exact C.valid.starts.trans (by simp only [W,←List.append_assoc]; exact List.prefix_append ..)
    · change U++(C.block++T)<+:(C.prefix++T)++[_]
      rw [←List.append_assoc]
      exact List.prefix_append ..
  have s : Stable (U++W) := by
    rw [←List.append_assoc]
    exact stable_even_suffix C.stable even
  have pos : 0<W.length := by
    have := C.nonempty
    simp only [W,List.length_append]
    omega
  let bd := copy_width C.addr v
  let F := suffixLayout a W pos bd
  let b := WideNativePortWarmLanding.copies m
  let Q := U++F.blocks a b
  let e := F.width*b
  have bp : 0<b := by
    unfold b WideNativePortWarmLanding.copies
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  have be : b+1=2^(m+1) := by
    unfold b WideNativePortWarmLanding.copies
    have := Nat.two_pow_pos (m+1)
    omega
  have hit : E ((U++W)++[nodeRow a (C.prefix.length+T.length+1)]) (m+1)=
      some (U++F.blocks a (2^(m+1))) := E_suffix C.addr (by have := C.H.old; omega) pos bd
        (C.prefix.length+T.length+1) (m+1)
  have stateEq : suffixGate C T=((U++W)++[nodeRow a (C.prefix.length+T.length+1)]) := by
    unfold suffixGate
    simp only [Body.prefix,U,W,a,List.append_assoc]
  rw [←stateEq,←be,Layout.blocks] at hit
  have hit' : E (suffixGate C T) (m+1)=some (Q++W.map (mapRow (sh a e))) := by
    apply hit.trans
    congr 1
    rw [←List.append_assoc]
    change Q++W.map (mapRow (sh a (a+e-a)))=Q++W.map (mapRow (sh a e))
    rw [Nat.add_sub_cancel_left]
  have qlen : Q.length=U.length+e := by
    dsimp only [Q]
    rw [List.length_append,F.blocks_len (show F.floor≤a from le_rfl)]
  have qu : U<+:Q := List.prefix_append ..
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  have keepW : W<+:F.blocks a b := by rw [eq]; exact first_block_prefix k
  have keep : C.prefix<+:Q := by
    obtain ⟨L,Lq⟩ := keepW
    change W++L=F.blocks a b at Lq
    refine ⟨T++L,?_⟩
    change (U++C.block)++(T++L)=U++F.blocks a b
    rw [←Lq]
    simp [W,List.append_assoc]
  have qst : Stable Q := by
    change Stable (U++F.blocks a b)
    rw [eq]
    exact stable_blocks C.addr pos bd v s k
  have span : Valid (Q++W.map (mapRow (sh a e))) := by
    obtain ⟨A,ea,va⟩ := limit_E_total good (suffixGate_limit C T) (m+1)
    exact (Option.some.inj (ea.symm.trans hit')) ▸ va
  let B := C.block.map (mapRow (sh a e))
  have bodyIn : Q++B<+:(Q++W.map (mapRow (sh a e))) := by
    rw [show W=C.block++T from rfl,List.map_append,←List.append_assoc]
    exact List.prefix_append ..
  have bodyValid := span.prefix ((C.valid.starts.trans keep).trans (List.prefix_append Q B)) bodyIn
  have bodyStable := stable_after_copy C.valid C.stable qu qst
  have cut : Q.length-U.length=e := by omega
  change Stable (Q++C.block.map (mapRow (sh (U.length+1) (Q.length-U.length)))) at bodyStable
  rw [C.addr,cut] at bodyStable
  let D : Body h d := ⟨Q,B,C.H.shift e,by have eqA : U.length+1=a := C.addr; change Q.length+1=a+e; omega,
    by simpa [B] using C.nonempty,bodyValid,bodyStable,
    C.first.extend (keep.trans (List.prefix_append Q B)),C.lead.extend (keep.trans (List.prefix_append Q B))⟩
  have archive : C.archiveSuitable D := by
    intro r hr fit
    change r∈(C.pre++F.blocks a b).drop C.pre.length at hr
    rw [List.drop_left] at hr
    exact archive_blocks C T even pos bd b r hr fit
  have named' : C.archiveNames D := by
    intro r hr x hx
    change r∈(C.pre++F.blocks a b).drop C.pre.length at hr
    rw [List.drop_left] at hr
    exact archive_blocks_names C T named pos bd b r hr x hx
  refine ⟨D,e,rfl,rfl,qu,archive,named',?_⟩
  rw [show W=C.block++T from rfl,List.map_append,←List.append_assoc] at hit'
  exact hit'

end LogicUnity.CrossRepo.WideStemForest
