import LogicUnity.Lanes.AstraA8.HistoryShadowCopy

/-! Canonical E is a finite number of exact doublings.
The matched virtual owner just after a tape survives each
doubling, even when its physical last row is padding. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure RawReplicaSweep LogicUnity.Lanes.AstraA8.Wide
variable {P Q : Pat} {g : ℕ→ℕ}

def duplicate (a : ℕ) (P : Pat) : Pat :=
  P++(P.drop (a-1)).map (mapRow (sh a (P.drop (a-1)).length))

def affineTerminal (a i : ℕ) : R := ([a,i,i+1],1)

private theorem affine_row (a i : ℕ) (lt : a < i) : RowAt i (affineTerminal a i) := by
  refine ⟨?_,by simp [affineTerminal],rfl,rfl,?_⟩
  · change List.Pairwise (·<·) [a,i,i+1]
    simp
    omega
  change StepAllowed 3 1
  exact .inl ⟨by decide,by decide⟩

private theorem affine_role {a i : ℕ} (_lt : a < i) :
    roleRow g (affineTerminal a i)=affineTerminal (g a) (g i) := by
  unfold roleRow affineTerminal
  simp [fromEnd]

private theorem affine_span {a : ℕ} (p : a≤P.length) (pos : 0<a) :
    spanRows P (affineTerminal a (P.length+1))=P.drop (a-1) := by
  unfold spanRows
  change (P.drop (a-1)).take (P.length+1-a)=P.drop (a-1)
  apply List.take_of_length_le
  rw [List.length_drop]
  omega

private theorem affine_fits {a : ℕ} (v : Valid P) (lower : 3≤a) (upper : a≤P.length) :
    Fits (affineTerminal a (P.length+1)) (spanRows P (affineTerminal a (P.length+1))) := by
  rw [affine_span upper (by omega)]
  intro t m x mx
  obtain ⟨j,jl,e⟩ := List.getElem_of_mem (List.mem_of_mem_drop m)
  have r := v.rows j jl
  rw [e] at r
  have mb := r.entry_le mx
  have rx := affine_row a (P.length+1) (by omega)
  by_cases small : x < a
  · refine ⟨x,?_⟩
    unfold apEntry
    erw [if_neg (show ¬P.length+1<x by omega),
      if_pos (show x<(affineTerminal a (P.length+1)).1.headD 0 from small)]
  exact ⟨_,entry_affine rx.increasing rx.step_fits (by change a≤x;omega) (by change x≤P.length+1;omega)⟩

private theorem affine_act {a : ℕ} (lower : 3≤a) (upper : a≤P.length) :
    act (affineTerminal a (P.length+1))=sh a (P.drop (a-1)).length := by
  funext x
  have row := affine_row a (P.length+1) (by omega)
  by_cases lo : x < a
  · exact (Loose.fix row lo).trans (if_pos lo).symm
  unfold act sh
  change (if x < a then _ else x+(P.length+1-a)) =
    (if x < a then x else x+(P.drop (a-1)).length)
  rw [if_neg lo,if_neg lo,List.length_drop]
  omega

/-- The synthetic affine triple is used only to compare
the actual doubling of the suffix. It is not claimed
to be a canonical Clean limit row. -/
theorem shadow_duplicate {a : ℕ} (sh : RoleShadow g P Q)
    (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape P) (w : Unbounded.Tape Q)
    (lo : 3≤a) (hi : a≤P.length) :
    let u := duplicate a P
    let z := duplicate (g a) Q
    let f := continueRole g a (P.length+1)
    RoleShadow f u z ∧ Unbounded.Tape u ∧ Unbounded.Tape z ∧
      f (u.length+1)=z.length+1 ∧ f a=g a := by
  intro u z f
  let t := affineTerminal a (P.length+1)
  have targetEq : roleRow g t=affineTerminal (g a) (Q.length+1) := by
    unfold t
    rw [affine_role (by omega),endAt]
  have lower : 3≤g a := lo.trans (sh.mono.id_le _)
  have upper : g a≤Q.length := by
    have e := sh.mono (show a < P.length+1 by omega)
    rw [endAt] at e
    omega
  have v' := valid_snoc v.1 (affine_row a (P.length+1) (by omega))
  have w' : Valid (Q++[roleRow g t]) := by
    rw [targetEq]
    exact valid_snoc w.1 (affine_row (g a) (Q.length+1) (by omega))
  have fit : Fits (roleRow g t) (spanRows Q (roleRow g t)) := by
    rw [targetEq]
    exact affine_fits w.1 lower upper
  obtain ⟨_,_,shadow,nv,nc,tv,tc⟩ := shadow_clean_M_step sh v' w' v.2 w.2 endAt lo fit
  have eqU : P++(spanRows P t).map (mapRow (act t))=u := by
    unfold u duplicate t
    rw [affine_span hi (by omega),affine_act lo hi]
  have eqZ : Q++(spanRows Q (roleRow g t)).map (mapRow (act (roleRow g t)))=z := by
    unfold z duplicate
    rw [targetEq,affine_span upper (by omega),affine_act lower upper]
  have cc : cutLo t=a := rfl
  rw [cc,eqU,eqZ] at shadow
  rw [eqU] at nv nc
  rw [eqZ] at tv tc
  refine ⟨shadow,⟨nv,nc⟩,⟨tv,tc⟩,?_,if_pos (by omega)⟩
  have lenU : u.length=P.length+(P.length-(a-1)) := by
    unfold u duplicate
    rw [List.length_append,List.length_map,List.length_drop]
  have lenZ : z.length=Q.length+(Q.length-(g a-1)) := by
    unfold z duplicate
    rw [List.length_append,List.length_map,List.length_drop]
  unfold f continueRole
  rw [lenU,lenZ,if_neg (by omega)]
  rw [show a+(P.length+(P.length-(a-1))+1-(P.length+1))=P.length+1 by omega,endAt]
  omega

private theorem copies_append_at (a : ℕ) (B : Pat) (m n : ℕ) :
    copies a B (m+n)=copies a B m++(copies a B n).map (mapRow (sh a (B.length*m))) := by
  induction n with
  | zero => simp [RawTransientClosure.copies]
  | succ n ih =>
    rw [Nat.add_succ,RawTransientClosure.copies,ih,RawTransientClosure.copies,List.map_append,List.map_map,List.append_assoc]
    congr 1
    apply congrArg (fun S=> (copies a B n).map (mapRow (sh a (B.length*m))) ++ S)
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply,mapRow,Prod.mk.injEq,List.map_map,and_true]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,sh,Nat.mul_add]
    split_ifs <;> omega

def duplicateIter (c : ℕ) (P : Pat) : ℕ→Pat
  | 0=>P
  | n+1=>duplicate c (duplicateIter c P n)

theorem duplicateIter_actual (a : ℕ) (upper : a≤P.length) (n : ℕ) :
    duplicateIter a P n=P.take (a-1)++copies a (P.drop (a-1)) (2^n) := by
  induction n with
  | zero => simp [duplicateIter,copies_one,List.take_append_drop]
  | succ n ih =>
    let H := P.take (a-1)
    let B := P.drop (a-1)
    have hl : H.length=a-1 := by unfold H;rw [List.length_take,Nat.min_eq_left (by omega)]
    have hd : (H++RawTransientClosure.copies a B (2^n)).drop (a-1)=RawTransientClosure.copies a B (2^n) := by
      rw [←hl,List.drop_left]
    rw [duplicateIter,ih,duplicate]
    change (H++RawTransientClosure.copies a B (2^n))++
      ((H++RawTransientClosure.copies a B (2^n)).drop (a-1)).map
        (mapRow (sh a ((H++RawTransientClosure.copies a B (2^n)).drop (a-1)).length))=
      H++RawTransientClosure.copies a B (2^(n+1))
    rw [hd,copies_len,pow_succ,Nat.mul_two,copies_append_at,List.append_assoc]

theorem shadow_E_copies {a : ℕ} (h : RoleShadow g P Q)
    (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape P) (w : Unbounded.Tape Q)
    (lo : 3≤a) (hi : a≤P.length) (n : ℕ) :
    ∃ f, RoleShadow f (duplicateIter a P n) (duplicateIter (g a) Q n) ∧
      Unbounded.Tape (duplicateIter a P n) ∧ Unbounded.Tape (duplicateIter (g a) Q n) ∧
      f ((duplicateIter a P n).length+1)=(duplicateIter (g a) Q n).length+1 ∧
      f a=g a := by
  induction n with
  | zero => exact ⟨g,h,v,w,endAt,rfl⟩
  | succ n ih =>
    obtain ⟨f,hf,vf,wf,last,source⟩ := ih
    have before : ∀ k,P<+:duplicateIter a P k := by
      intro k
      induction k with
      | zero => exact List.prefix_rfl
      | succ k e => exact e.trans (List.prefix_append ..)
    obtain ⟨u,vU,wZ,lastZ,src⟩ := shadow_duplicate hf last vf wf lo (hi.trans (before n).length_le)
    simp only [source] at u wZ lastZ
    exact ⟨_,u,vU,wZ,lastZ,src.trans source⟩

#print axioms shadow_E_copies
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {P Q : Pat} {r s : R} {g : ℕ→ℕ}

/-- A canonical E may duplicate internal padding any
number of times. Each actual index gives a shadow of the
corresponding native raw E, with real validity and Clean
invariants on both sides. -/
theorem shadow_aligned_limit {Y : Pat}
    (h : RoleShadow g (P++[r]) (Q++[s]))
    (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape (P++[r])) (w : Unbounded.Tape (Q++[s]))
    (kind : Raw.case (Q++[s])=.limit)
    (child : StepR rawStep Y (Q++[s])) :
    ∃ X f,StepR rawStep X (P++[r]) ∧
      RoleShadow f X Y ∧ Unbounded.Tape X ∧ Unbounded.Tape Y := by
  obtain ⟨rfl,shadow⟩ := h.drop_terminal endAt
  have wLen : 2≤Q.length := by
    by_contra! small
    have base := w.1.base_len
    rw [List.length_append,List.length_singleton] at base
    have eq : (Q++[roleRow g r]).length=2 := by rw [List.length_append,List.length_singleton];omega
    unfold Raw.case at kind
    rw [if_pos eq] at kind
    contradiction
  have baseP : 2≤P.length := by
    by_contra! small
    have base := v.1.base_len
    rw [List.length_append,List.length_singleton] at base
    have eq : P.length+1=2 := by omega
    rw [eq,h.fix _ (by decide)] at endAt
    omega
  -- The source terminal is canonical too: a root has the
  -- wrong width, and a high head cannot project to zero.
  obtain ⟨c,d,e,receivingForm⟩ := limit_shape wLen kind
  have nativeNice := clean_tail v.1 v.2 baseP r (by simp)
  rcases nativeNice with ⟨i,j,rfl⟩|⟨a,i,j,lo,rfl⟩|high
  · have e := congrArg (fun t : R=>t.1.length) receivingForm
    rw [role_length (by simp)] at e
    change 5=6 at e
    omega
  · let tag : R := ([0,1,2,a,i,j],3)
    have cutTag : roleRow g tag=([0,1,2,g a,g i,g i+1],3) := by
      simp [tag,roleRow,fromEnd,h.fix _ (by decide : (0:ℕ)≤2),
        h.fix _ (by decide : (1:ℕ)≤2),h.fix _ (by decide : (2:ℕ)≤2)]
    have bounded := (node_run lo v.1 0).1
    have recvLo := lo.trans (h.mono.id_le a)
    have nativePrefix : Unbounded.Tape P :=
      Unbounded.closed.pre v (List.prefix_append ..)
        (List.prefix_of_prefix_length_le v.1.starts (List.prefix_append ..) baseP)
    have recvPrefix : Unbounded.Tape Q :=
      Unbounded.closed.pre w (List.prefix_append ..)
        (List.prefix_of_prefix_length_le w.1.starts (List.prefix_append ..) wLen)
    obtain ⟨k,raw⟩ := child
    have runN := (node_run lo v.1 k).2
    have wNode : Valid (Q++[([0,1,2,g a,g i,g i+1],3)]) := cutTag ▸ w.1
    have boundedQ := (node_run recvLo wNode k).1
    have runQ := (node_run recvLo wNode k).2
    rw [←cutTag,←duplicateIter_actual (g a) boundedQ] at runQ
    rw [runQ] at raw
    obtain rfl := Option.some.inj raw
    obtain ⟨f,replay,tx,ty,_,_⟩ :=
      shadow_E_copies shadow endAt nativePrefix recvPrefix lo bounded (k+1)
    rw [←duplicateIter_actual a bounded] at runN
    exact ⟨_,f,⟨k,runN⟩,replay,tx,ty⟩
  have z := congrArg hd receivingForm
  rw [role_head (rowAt_last v.1)] at z
  change g (hd r)=0 at z
  have b := high.1.trans (h.mono.id_le (hd r))
  omega

#print axioms shadow_aligned_limit
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
