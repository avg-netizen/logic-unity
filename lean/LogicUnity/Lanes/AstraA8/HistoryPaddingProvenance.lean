import LogicUnity.Lanes.AstraA8.HistoryShadowPaddingExit

/-! A copied gap is not created from nowhere. If an output
owner has no native preimage, the corresponding receiving
donor owner had no native preimage either. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {P Q : Pat} {g : ℕ→ℕ}

def Unowned (g : ℕ→ℕ) (length address : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ length → g i ≠ address

def PaddingOnly (g : ℕ→ℕ) (P Q : Pat) (Tag : R→Prop) : Prop :=
  ∀ j (h : j<Q.length), Unowned g P.length (j+1) → Tag Q[j]

def RootPadding (g : ℕ→ℕ) (P Q : Pat) : Prop :=
  PaddingOnly g P Q (fun t=>∃ i j,t=([0,1,2,i,j],2))

/-- The inverse address of an unowned output row is either
the same unowned old address or an unowned donor address
in the interval actually read. No rank or stability premise
is used in the provenance calculation. -/
theorem padding_graft_inherits {a b : ℕ} {U : Pat} {send : ℕ→ℕ} {Tag : R→Prop}
    (mono : StrictMono g) (endAt : g (P.length+1)=Q.length+1)
    (a0 : 0<g a) (ab : a≤b)
    (lengthU : U.length=P.length+(b-a))
    (old : PaddingOnly g P Q Tag)
    (keeps : ∀ t,Tag t → Tag (mapRow send t)) :
    PaddingOnly (continueRole g a (P.length+1)) U
      (Q++((Q.drop (g a-1)).take (g b-g a)).map (mapRow send)) Tag := by
  let f := continueRole g a (P.length+1)
  let D := (Q.drop (g a-1)).take (g b-g a)
  let Y := Q++D.map (mapRow send)
  intro j hj no
  change j<Y.length at hj
  by_cases small : j<Q.length
  · have was : Unowned g P.length (j+1) := by
      intro i i0 il e
      apply no i i0 (by rw [lengthU];omega)
      rw [continueRole,if_pos (by omega)]
      exact e
    exact List.getElem_append_left small ▸ old j small was
  let k := j-Q.length
  have km : k<D.length := by
    unfold Y at hj
    rw [List.length_append,List.length_map] at hj
    unfold k
    omega
  have top : k<g b-g a := km.trans_le (List.length_take_le ..)
  let x := g a+k
  have born : Unowned g P.length x := by
    intro i i0 iP e
    have low : a ≤ i := mono.le_iff_le.mp (by unfold x at e;omega)
    have high : i < b := mono.lt_iff_lt.mp (by unfold x at e;omega)
    let j' := P.length+1+(i-a)
    have slot : 0<j' := by unfold j';omega
    have bound : j'≤U.length := by unfold j';rw [lengthU];omega
    apply no j' slot bound
    unfold continueRole j'
    rw [if_neg (by omega),endAt,show a+(P.length+1+(i-a)-(P.length+1))=i by omega,e]
    unfold x k
    omega
  have ki : k<(Q.drop (g a-1)).length := km.trans_le (List.take_prefix ..).length_le
  have zp : g a-1+k<Q.length := by
    rw [List.length_drop] at ki
    omega
  have past := old (g a-1+k) zp
  have wr : g a-1+k+1=x := by unfold x;omega
  rw [wr] at past
  have result := keeps _ (past born)
  change Tag Y[j]
  unfold Y
  rw [List.getElem_append_right (by omega)]
  have mk : k < (D.map (mapRow send)).length := by simpa only [List.length_map] using km
  change Tag ((D.map (mapRow send))[k]'mk)
  rw [List.getElem_map]
  unfold D
  simpa only [List.getElem_take,List.getElem_drop] using result

private theorem root_copy_closed {i : ℕ} {q : R} (row : RowAt i q) (big : 3≤hd q) :
    ∀ t : R,(∃ a b,t=([0,1,2,a,b],2)) →
      ∃ a b,mapRow (act q) t=([0,1,2,a,b],2) := by
  rintro t ⟨a,b,rfl⟩
  have F := act_ren row big
  refine ⟨act q a,act q b,?_⟩
  simp only [mapRow,List.map_cons,List.map_nil,F.fix _ (by decide : (0:ℕ)≤2),
    F.fix _ (by decide : (1:ℕ)≤2),F.fix _ (by decide : (2:ℕ)≤2)]

theorem root_padding_M {r : R} (sh : RoleShadow g P Q)
    (v : Valid (P++[r])) (w : Valid (Q++[roleRow g r]))
    (endAt : g (P.length+1)=Q.length+1) (big : 3≤hd r)
    (old : RootPadding g P Q) :
    let W := P++(spanRows P r).map (mapRow (act r))
    let Y := Q++(spanRows Q (roleRow g r)).map (mapRow (act (roleRow g r)))
    RootPadding (continueRole g (cutLo r) (P.length+1)) W Y := by
  intro W Y
  have rR := rowAt_last v
  have qR := rowAt_last w
  have spanN := (cuts rR).1.le
  have spanU := (cuts rR).2
  have lower : 3≤cutLo r := big.trans (head_le_cut rR.increasing rR.step_fits)
  obtain ⟨a,b⟩ := role_cuts (g:=g) rR
  have qbig : 3≤hd (roleRow g r) := by rw [role_head rR];exact big.trans (sh.mono.id_le _)
  have ln : W.length=P.length+(cutHi r-cutLo r) := by
    unfold W spanRows
    simp only [List.length_append,List.length_map,List.length_take,List.length_drop]
    rw [Nat.min_eq_left (by omega)]
  have pos : 0<g (cutLo r) := (by omega : 0<cutLo r).trans_le (sh.mono.id_le _)
  have shape : (spanRows Q (roleRow g r))=
      (Q.drop (g (cutLo r)-1)).take (g (cutHi r)-g (cutLo r)) := by
    unfold spanRows
    rw [a,b]
  change PaddingOnly _ _ Y (fun t=>∃ i j,t=([0,1,2,i,j],2))
  unfold Y
  rw [shape]
  exact padding_graft_inherits sh.mono endAt pos spanN ln old (root_copy_closed qR qbig)

theorem root_padding_duplicate {a : ℕ}
    (sh : RoleShadow g P Q) (endAt : g (P.length+1)=Q.length+1)
    (lo : 3≤a) (hi : a≤P.length) (old : RootPadding g P Q) :
    RootPadding (continueRole g a (P.length+1)) (duplicate a P) (duplicate (g a) Q) := by
  have prev : 0<g a := (by omega : 0<a).trans_le (sh.mono.id_le _)
  have ub : g a≤Q.length := by
    have lt := sh.mono (show a<P.length+1 by omega)
    rw [endAt] at lt
    omega
  have eq : ((Q.drop (g a-1)).take (g (P.length+1)-g a))=Q.drop (g a-1) := by
    rw [endAt,List.take_of_length_le (by rw [List.length_drop];omega)]
  have eqP : (duplicate a P).length=P.length+(P.length+1-a) := by
    unfold duplicate
    rw [List.length_append,List.length_map,List.length_drop]
    omega
  change PaddingOnly _ _ _ (fun t=>∃ i j,t=([0,1,2,i,j],2))
  have keeps : ∀ t,(∃ i j,t=([0,1,2,i,j],2)) →
      ∃ i j,mapRow (Raw.sh (g a) (Q.drop (g a-1)).length) t=([0,1,2,i,j],2) := by
    rintro t ⟨i,j,rfl⟩
    have low : 3≤g a := lo.trans (sh.mono.id_le _)
    refine ⟨Raw.sh (g a) (Q.drop (g a-1)).length i,
      Raw.sh (g a) (Q.drop (g a-1)).length j,?_⟩
    simp only [mapRow,List.map_cons,List.map_nil,Raw.sh,if_pos (by omega : 0<g a),
      if_pos (by omega : 1<g a),if_pos (by omega : 2<g a)]
  have pass := padding_graft_inherits sh.mono endAt prev
    (show a≤P.length+1 by omega) eqP old keeps
  rw [eq] at pass
  exact pass

/-- No new unowned type of row is born even after an
arbitrary number of copies of a suffix. -/
theorem root_padding_E_copies {a : ℕ} (h : RoleShadow g P Q)
    (endAt : g (P.length+1)=Q.length+1)
    (v : Unbounded.Tape P) (w : Unbounded.Tape Q)
    (lo : 3≤a) (hi : a≤P.length) (old : RootPadding g P Q) (n : ℕ) :
    ∃ f, RoleShadow f (duplicateIter a P n) (duplicateIter (g a) Q n) ∧
      Unbounded.Tape (duplicateIter a P n) ∧ Unbounded.Tape (duplicateIter (g a) Q n) ∧
      f ((duplicateIter a P n).length+1)=(duplicateIter (g a) Q n).length+1 ∧
      f a=g a ∧ RootPadding f (duplicateIter a P n) (duplicateIter (g a) Q n) := by
  induction n with
  | zero => exact ⟨g,h,v,w,endAt,rfl,old⟩
  | succ n ih =>
    obtain ⟨f,hf,vf,wf,last,source,roots⟩ := ih
    have before : ∀ k,P<+:duplicateIter a P k := by
      intro k
      induction k with
      | zero => exact List.prefix_rfl
      | succ k e => exact e.trans (List.prefix_append ..)
    have fits := hi.trans (before n).length_le
    obtain ⟨u,vU,wZ,lastZ,src⟩ := shadow_duplicate hf last vf wf lo fits
    have roots' := root_padding_duplicate hf last lo fits roots
    simp only [source] at u wZ lastZ roots'
    exact ⟨_,u,vU,wZ,lastZ,src.trans source,roots'⟩

/-- Truncating a receiving tape cannot introduce a new
unowned row if no native owner is erased. -/
theorem PaddingOnly.receiving_prefix {B : Pat} {Tag : R→Prop}
    (roots : PaddingOnly g P Q Tag) (pre : B<+:Q) : PaddingOnly g P B Tag := by
  intro j hj no
  obtain ⟨V,rfl⟩ := pre
  have larger := hj.trans_le (List.length_append .. ▸ Nat.le_add_right B.length V.length)
  have old := roots j larger no
  rwa [List.getElem_append_left hj] at old

/-- When both actual terminal owners coincide, popping
both preserves the same invariant. The only erased
native owner was paired with the erased receiving owner. -/
theorem PaddingOnly.aligned_pop {r s : R} {Tag : R→Prop}
    (old : PaddingOnly g (P++[r]) (Q++[s]) Tag)
    (endAt : g (P.length+1)=Q.length+1) : PaddingOnly g P Q Tag := by
  intro j hj no
  have l : j < (Q++[s]).length := by rw [List.length_append];omega
  have e := old j l
  rw [List.getElem_append_left hj] at e
  apply e
  unfold Unowned at no ⊢
  simp only [List.length_append,List.length_singleton]
  intro i i0 il
  rcases il.eq_or_lt with eq|less
  · rw [eq,endAt]
    omega
  exact no i i0 (by omega)

#print axioms padding_graft_inherits
#print axioms root_padding_M
#print axioms root_padding_duplicate
#print axioms root_padding_E_copies
#print axioms PaddingOnly.aligned_pop
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
