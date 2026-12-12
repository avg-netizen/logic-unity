import LogicUnity.CrossRepo.RawReplicaCompletion

/-! Complete one original row in every replica, from
right to left. Later replicas are transported by their
uniform translation under the new insertion. -/
namespace LogicUnity.CrossRepo.RawReplicaSweep

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawCompletionPrefix RawCompletionLocality
open LogicUnity.CrossRepo.RawNormalizationReduction RawReplicaCompletion RawPersistentPrefix RawStableSweep RawCompletionTransport RawStablePrefixAccess

theorem map_blocks_shift (A : Layout) {a j : ℕ} (floor : A.floor≤ a) (base : a≤ j)
    (h n : ℕ) :
    (A.blocks j n).map (mapRow (sh a h))=A.blocks (j+h) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Layout.blocks,Layout.blocks,List.map_append,ih,A.move _ _ _ floor (by omega)]
    rw [show j+A.width*n+h=j+h+A.width*n by omega]

theorem head_block (A : Layout) (a q : ℕ) :
    A.atRow a++A.blocks (a+A.width) q=A.blocks a (q+1) := by
  induction q with
  | zero => simp [Layout.blocks]
  | succ q ih =>
    rw [Layout.blocks,←List.append_assoc,ih]
    change A.blocks a (q+1)++A.atRow (a+A.width+A.width*q)=
      A.blocks a (q+1)++A.atRow (a+A.width*(q+1))
    rw [show a+A.width+A.width*q=a+A.width*(q+1) by simp [Nat.mul_succ]; omega]

theorem blocks_prefix (A : Layout) (a : ℕ) {p q : ℕ} (fit : p≤ q) :
    A.blocks a p <+: A.blocks a q := by
  induction fit with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (by rw [Layout.blocks]; exact List.prefix_append ..)

theorem band_names {a j : ℕ} (atJ : a≤ j) (B : Pat) (pos : 0< B.length)
    (bd : ∀ r∈B,∀ x∈r.1,x≤ a+B.length) (n : ℕ) :
    ∀ r∈(suffixLayout a B pos bd).blocks j n,∀ x∈r.1,x< a ∨ j≤ x := by
  induction n with
  | zero => simp [Layout.blocks]
  | succ n ih =>
    intro r hr x hx
    rw [Layout.blocks] at hr
    rcases List.mem_append.mp hr with earlier|recent
    · exact ih r earlier x hx
    · obtain ⟨old,_,rfl⟩ := List.mem_map.mp recent
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      change sh a (j+B.length*n-a) y< a ∨ j≤ sh a (j+B.length*n-a) y
      unfold sh
      split <;> omega

theorem move_trailing {a j i h : ℕ} (left : a≤ i+1) (right : i+1≤ j) (atJ : a≤ j)
    (B : Pat) (pos : 0< B.length) (bd : ∀ r∈B,∀ x∈r.1,x≤ a+B.length) (q : ℕ) :
    ((suffixLayout a B pos bd).blocks j q).map (laterRow i h)=
      (suffixLayout a B pos bd).blocks (j+h) q := by
  let A := suffixLayout a B pos bd
  rw [←map_blocks_shift A (show A.floor≤ a from le_rfl) atJ h q]
  apply List.map_congr_left
  intro r hr
  simp only [mapRow,laterRow,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x hx
  rcases band_names atJ B pos bd q r hr x hx with low|high
  · simp [bump,sh,low,show x≤ i by omega]
  · simp [bump,sh,show ¬ (x< a) by omega,show ¬ (x≤ i) by omega]

theorem valid_suffix_bounds {P U B : Pat} (v : Valid P) (split : P=U++B)
    {a : ℕ} (atU : U.length+1=a) :
    ∀ r∈B,∀ x∈r.1,x≤ a+B.length := by
  intro r hr x hx
  have mem : r∈P := split ▸ List.mem_append_right U hr
  obtain ⟨i,fit,eq⟩ := List.getElem_of_mem mem
  have h := v.rows i fit
  rw [eq] at h
  have bound := h.entry_le hx
  have len : P.length=U.length+B.length := by rw [split,List.length_append]
  omega

theorem normalize_replicas {U B : Pat} (vu : Valid U) (v : Valid (U++B)) {j : ℕ}
    (fit : j< B.length) (awake : suitable B[j].1=true) (p : ℕ) :
    let a := U.length+1
    let i := U.length+j
    let P' := fullcomp (U++B) (i+1)
    let B' := P'.drop U.length
    ∃ (pos : 0< B.length) (bd : ∀ r∈B,∀ x∈r.1,x≤ a+B.length)
      (pos' : 0< B'.length) (bd' : ∀ r∈B',∀ x∈r.1,x≤ a+B'.length),
      Valid (U++(suffixLayout a B pos bd).blocks a p) →
      Normalizes (U++(suffixLayout a B pos bd).blocks a p)
        (U++(suffixLayout a B' pos' bd').blocks a p) := by
  intro a i P' B'
  let r := B[j]
  let h := (inserted (U++B) (gapLo r) (gapHi r)).length
  have pFit : i<(U++B).length := by simp [i]; omega
  have pRow : (U++B)[i]=r := by
    simp only [i,List.getElem_append_right (by omega : U.length≤ U.length+j),Nat.add_sub_cancel_left,r]
  have pOn : suitable (U++B)[i].1=true := by rw [pRow]; exact awake
  have pv : Valid P' := (fullcomp_post v pFit pOn).1
  have pKeep : U<+:P' := by
    have old := (List.prefix_append U B).take i
    rw [List.take_of_length_le (by dsimp [i]; omega : U.length ≤ i)] at old
    exact old.trans (fullcomp_keeps_before (U++B) i)
  have split : P'=U++B' := by
    exact (List.take_append_drop U.length P').symm.trans
      (congrArg (·++B') (List.prefix_iff_eq_take.mp pKeep).symm)
  have w : B'.length=B.length+h := by
    have e := full_length pFit
    rw [pRow] at e
    have len : P'.length=U.length+B'.length := by rw [split,List.length_append]
    change P'.length=(U++B).length+h at e
    simp only [List.length_append] at e
    omega
  have pos : 0< B.length := by omega
  have bd := valid_suffix_bounds v rfl (a:=a) rfl
  have pos' : 0< B'.length := by omega
  have bd' := valid_suffix_bounds pv split (a:=a) rfl
  refine ⟨pos,bd,pos',bd',?_⟩
  let A := suffixLayout a B pos bd
  let C := suffixLayout a B' pos' bd'
  let mid (p q : ℕ) := (U++A.blocks a p)++C.blocks (a+B.length*p) q
  have go : ∀ p q,Valid (mid p q)→Normalizes (mid p q) (U++C.blocks a (p+q)) := by
    intro p
    induction p with
    | zero =>
      intro q _
      simp only [mid,Layout.blocks,List.append_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
      exact .refl
    | succ p ih =>
      intro q vm
      let X := U++A.blocks a p
      let d := B.length*p
      let f := sh a d
      let Y := X++B.map (mapRow f)
      let b := a+d+B.length
      let s := X.length+j
      have lenX : X.length=U.length+d := by
        have e := A.blocks_len (a:=a) (show A.floor≤ a from le_rfl) p
        simpa only [X,List.length_append,d,A,suffixLayout] using congrArg (U.length+·) e
      have lenY : Y.length=U.length+d+B.length := by simp [Y,lenX,List.length_append]
      have addr : Y.length+1=b := by dsimp [a,b]; omega
      have form : mid (p+1) q=Y++C.blocks b q := by
        have e : a+B.length*(p+1)=b := by simp [b,d,Nat.mul_succ,Nat.add_assoc]
        have e' : a+B.length*p-a=d := Nat.add_sub_cancel_left ..
        simp only [mid,Layout.blocks,List.append_assoc,e]
        have row : A.atRow (a+A.width*p)=B.map (mapRow f) := by
          change B.map (mapRow (sh a (a+B.length*p-a)))=_
          rw [e']
        rw [row]
        simp only [Y,X,List.append_assoc]
      have pre : Y<+:mid (p+1) q := by rw [form]; exact List.prefix_append ..
      have UX : U<+:X := List.prefix_append ..
      have baseU : base<+:U := vu.starts
      have vy : Valid Y := vm.prefix (baseU.trans (UX.trans (List.prefix_append ..))) pre
      have sy : s< Y.length := by dsimp [s]; omega
      have act : Y[s]=mapRow f r := by
        have dd : X.length-U.length=d := by omega
        simpa only [Y,s,a,r,f,dd] using replica_source (U:=U) (X:=X) fit
      have awakeY : suitable Y[s].1=true := by rw [act]; simpa [mapRow,suitable] using awake
      have stepFit : s<(mid (p+1) q).length := sy.trans_le pre.length_le
      have stepAwake : suitable (mid (p+1) q)[s].1=true := by
        exact (congrArg (fun r : Row×ℕ => suitable r.1) (pre.getElem sy)).symm.trans awakeY
      have eq : fullcomp (mid (p+1) q) (s+1)=mid p (q+1) := by
        have dd : X.length-U.length=d := by omega
        have first : fullcomp Y (s+1)=X++B'.map (mapRow f) := by
          simpa only [a,i,P',B',Y,s,f,dd] using replica_step v UX fit awake
        have ins : (inserted Y (gapLo Y[s]) (gapHi Y[s])).length=h := by
          have g := (gap_bounds (v.rows i pFit) pOn).2.1
          rw [pRow] at g
          have z := copied_insertions v UX (l:=gapLo r) (show gapHi r≤(U++B).length by omega)
          have f0 : f 0=0 := by simp [f,a,sh]
          rw [act]
          have e : (inserted (U++B) (gapLo r) (gapHi r)).map f=
              inserted Y (gapLo (mapRow f r)) (gapHi (mapRow f r)) := by
            simpa only [Y,f,a,dd,gapLo,gapHi,mapRow,mapped_getD _ _ f0] using z
          rw [←e,List.length_map]
        rw [form,fullcomp_append vy sy awakeY,first,ins]
        rw [move_trailing (show a≤ s+2 by dsimp [a,s]; omega)
          (show s+2≤ b by omega) (show a≤ b by dsimp [b]; omega) B' pos' bd']
        have posB : b+h=a+d+C.width := by change b+h=a+d+B'.length; omega
        have orig : C.atRow (a+d)=B'.map (mapRow f) := by
          simp only [C,suffixLayout,Nat.add_sub_cancel_left,f]
        rw [posB,←orig,List.append_assoc,head_block]
      have one : CompleteStep (mid (p+1) q) (mid p (q+1)) := by
        rw [←eq]
        exact .atRow s stepFit stepAwake
      have rest := ih (q+1) (completes_valid (.single one) vm)
      rw [show p+1+q=p+(q+1) by omega]
      exact .head one rest
  intro start
  have g := go p 0 (by simpa only [mid,Layout.blocks,List.append_nil] using start)
  simpa only [mid,Layout.blocks,List.append_nil,Nat.add_zero] using g

end LogicUnity.CrossRepo.RawReplicaSweep
