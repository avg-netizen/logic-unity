import LogicUnity.CrossRepo.RawCompleteReduction

/-! A normalization is not merely possible: its complete
literal result is unique. Two original suitable rows may
be processed in either order, with the exact later index
shift accounting for the inserted faces. -/
namespace LogicUnity.CrossRepo.RawCompletionConfluence

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawCompletionPrefix RawCompletionLocality
open LogicUnity.CrossRepo.RawStablePrefixAccess RawNormalizationReduction RawCompletionTransport
open LogicUnity.CrossRepo.RawReplicaCompletion RawStableSweep RawCompletionNormal RawPersistentPrefix

theorem fullcomp_shift {P : Pat} (v : Valid P) {i : ℕ} (fit : i< P.length)
    (awake : suitable P[i].1=true) {l u : ℕ} (high : u≤ P.length) :
    let h := (inserted P (gapLo P[i]) (gapHi P[i])).length
    let f := sh (i+2) h
    (inserted P l u).map f=inserted (fullcomp P (i+1)) (f l) (f u) := by
  intro h f
  let T := inserted P (gapLo P[i]) (gapHi P[i])
  have e : fullcomp P (i+1)=comp P (i+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem fit]
    rfl
  by_cases z : T=[]
  · have e' : fullcomp P (i+1)=P := by rw [e,z]; simp [comp]
    have f' : f=id := by
      funext x
      have z' : h=0 := by change T.length=0; rw [z]; rfl
      simp [f,z',sh]
    simp [f',e']
  · let S := T.insertionSort (·≤·)
    have ord := inserted_sort v (lo:=gapLo P[i]) (show gapHi P[i]≤ P.length by
      have b := (gap_bounds (v.rows i fit) awake).2.1
      omega)
    have sz : S.length=h := (List.perm_insertionSort ..).length_eq
    have alive : S≠[] := by
      have nz := List.length_pos_of_ne_nil z
      exact List.ne_nil_of_length_pos (sz.symm ▸ nz)
    rw [e,splice_relation i (List.getElem?_eq_getElem fit) z]
    simpa only [S,sz] using spliced_insertions v fit awake alive ord.1 ord.2 high (l:=l)

theorem exchange {P : Pat} (v : Valid P) {i j : ℕ} (ord : i< j)
    (ifi : i< P.length) (ifj : j< P.length)
    (wi : suitable P[i].1=true) (wj : suitable P[j].1=true) :
    let h := (inserted P (gapLo P[i]) (gapHi P[i])).length
    fullcomp (fullcomp P (i+1)) (j+h+1)=fullcomp (fullcomp P (j+1)) (i+1) := by
  intro h
  let U := P.take (i+1)
  let B := P.drop (i+1)
  let X := fullcomp U (i+1)
  let k := j-U.length
  let f := sh (i+2) h
  have uLen : U.length=i+1 := by simp [U,ifi]
  have pForm : U++B=P := List.take_append_drop ..
  have uKeep : U<+:P := List.take_prefix ..
  have inU : i< U.length := by omega
  have uAwake : suitable U[i].1=true := by rw [uKeep.getElem inU]; exact wi
  have uBase : base<+:U := by
    have h := v.starts.take (i+1)
    rw [List.take_of_length_le (show base.length≤ i+1 by
      have b := suitable_after_base v ifi wi
      change 2≤ i+1
      omega)] at h
    exact h
  have vu := v.prefix uBase uKeep
  have lK : U.length+k=j := by dsimp [k]; omega
  have fitK : k< B.length := by
    have n := congrArg List.length pForm
    simp only [List.length_append] at n
    omega
  have old : P[j]=B[k] := by
    have zz : P[j]?=(U++B)[U.length+k]? := by rw [pForm,lK]
    rw [List.getElem?_eq_getElem ifj,List.getElem?_append_right (by omega : U.length≤ U.length+k),
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem fitK] at zz
    exact Option.some.inj zz
  have hOrig : (inserted U (gapLo U[i]) (gapHi U[i])).length=h := by
    have g := (gap_bounds (vu.rows i inU) uAwake).2.1
    have ins := inserted_prefix vu uKeep (l:=gapLo U[i]) (show gapHi U[i]≤ U.length by omega)
    exact (congrArg List.length ins).trans
      (congrArg (fun r => (inserted P (gapLo r) (gapHi r)).length) (uKeep.getElem inU))
  have xLen : X.length=U.length+h := by
    have r := full_length inU
    change X.length=U.length+(inserted U (gapLo U[i]) (gapHi U[i])).length at r
    rw [hOrig] at r
    exact r
  have f0 : f 0=0 := by simp [f,sh]
  have mapF : laterRow (i+1) h=mapRow f := by
    funext r
    simp only [laterRow,mapRow,f,bump_eq]
  have aForm : fullcomp P (i+1)=X++B.map (mapRow f) := by
    have r := fullcomp_append (D:=B) vu inU uAwake
    simp only [pForm,hOrig,mapF] at r
    exact r
  have go := affine_completion (X:=X) (show U.length≤ X.length by omega) fitK
    (by
      intro g r
      have gd : g=f := by
        change sh (U.length+1) (X.length-U.length)=sh (i+2) h
        rw [show X.length-U.length=h by omega,uLen]
      have z := fullcomp_shift v ifi wi (l:=gapLo P[j]) (u:=gapHi P[j])
        (by have q := (gap_bounds (v.rows j ifj) wj).2.1; omega)
      change (inserted P (gapLo P[j]) (gapHi P[j])).map f=
        inserted (fullcomp P (i+1)) (f (gapLo P[j])) (f (gapHi P[j])) at z
      rw [old,aForm] at z
      simpa only [pForm,r,gd,gapLo,gapHi,mapRow,mapped_getD _ _ f0] using z)
  let R := fullcomp P (j+1)
  let D := R.drop U.length
  have left : fullcomp (fullcomp P (i+1)) (j+h+1)=X++D.map (mapRow f) := by
    change fullcomp (X++B.map (mapRow (sh (U.length+1) (X.length-U.length)))) (X.length+k+1)=
      X++((fullcomp (U++B) (U.length+k+1)).drop U.length).map
        (mapRow (sh (U.length+1) (X.length-U.length))) at go
    rw [pForm,lK,show X.length-U.length=h by omega,
      show U.length+1=i+2 by omega,show X.length+k+1=j+h+1 by omega] at go
    rw [aForm]
    exact go
  have kept : U<+:R := by
    have x := uKeep.take j
    rw [List.take_of_length_le (show U.length≤ j by omega)] at x
    exact x.trans (fullcomp_keeps_before P j)
  have rForm : R=U++D :=
    (List.take_append_drop U.length R).symm.trans
      (congrArg (·++D) (List.prefix_iff_eq_take.mp kept).symm)
  rw [left,show fullcomp P (j+1)=U++D from rForm]
  have right := fullcomp_append (D:=D) vu inU uAwake
  simpa only [mapF,hOrig] using right.symm

theorem later_fullcomp {P : Pat} {i j : ℕ} (ord : i< j) (fit : j< P.length) :
    let h := (inserted P (gapLo (P[i]'(by omega))) (gapHi (P[i]'(by omega)))).length
    let Q := fullcomp P (i+1)
    ∃ f : j+h< Q.length,Q[j+h]=laterRow (i+1) h P[j] := by
  intro h Q
  let r := P[i]'(by omega)
  let T := inserted P (gapLo r) (gapHi r)
  have ip : i< P.length := by omega
  have form : Q=comp P (i+1) T := by
    unfold Q fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem ip]
    rfl
  have inside : j+h< Q.length := by
    have e := full_length ip
    change Q.length=P.length+h at e
    omega
  refine ⟨inside,?_⟩
  by_cases z : T=[]
  · have zero : h=0 := by change T.length=0; simp [z]
    have eq : Q=P := by rw [form,z]; simp [comp]
    have eq' : j+h=j := by omega
    have row : Q[j+h]?=P[j]? := by rw [eq,eq']
    simp only [List.getElem?_eq_getElem inside,List.getElem?_eq_getElem fit,Option.some.injEq] at row
    simpa only [zero,later_zero,id_eq] using row
  · let S := T.insertionSort (·≤·)
    have sz : S.length=h := (List.perm_insertionSort ..).length_eq
    have eq : Q=splice P i r S :=
      form.trans (splice_relation i (List.getElem?_eq_getElem ip) z)
    have row := get_splice_later ord fit r S
    rw [←eq,sz,List.getD_eq_getElem _ _ inside,List.getD_eq_getElem _ _ fit] at row
    exact row

abbrev MaybeComplete (P Q : Pat) := P=Q ∨ CompleteStep P Q

theorem optional_path {P Q : Pat} (h : MaybeComplete P Q) : Normalizes P Q :=
  h.elim (fun e=>e ▸ .refl) .single

theorem swap_lt {P : Pat} (v : Valid P) {i j : ℕ} (lt : i< j)
    (pI : i< P.length) (pJ : j< P.length) (wi : suitable P[i].1=true)
    (wj : suitable P[j].1=true) :
    ∃ Z,MaybeComplete (fullcomp P (i+1)) Z ∧ MaybeComplete (fullcomp P (j+1)) Z := by
  let S := fullcomp P (i+1)
  let T := fullcomp P (j+1)
  let h := (inserted P (gapLo P[i]) (gapHi P[i])).length
  obtain ⟨next,row⟩ := later_fullcomp lt pJ
  have awakeS : suitable S[j+h].1=true := by rw [row]; simpa only [laterRow,suitable,List.length_map] using wj
  have left := fullcomp_keeps_before P j
  have ii : i<(P.take j).length := by simp [List.length_take]; omega
  have ij : (P.take j)[i]=P[i] := (List.take_prefix j P).getElem ii
  have inside : i< T.length := ii.trans_le left.length_le
  have awakeT : suitable T[i].1=true := by
    have qr : T[i]=P[i] := (left.getElem ii).symm.trans ij
    rw [qr]
    exact wi
  refine ⟨fullcomp T (i+1),.inr ?_,.inr (.atRow i inside awakeT)⟩
  rw [←exchange v lt pI pJ wi wj]
  exact .atRow (j+h) next awakeS

theorem weak_diamond {P X Y : Pat} (v : Valid P)
    (a : MaybeComplete P X) (b : MaybeComplete P Y) :
    ∃ Z,MaybeComplete X Z ∧ MaybeComplete Y Z := by
  rcases a with rfl|a
  · exact ⟨Y,b,.inl rfl⟩
  rcases b with rfl|b
  · exact ⟨X,.inl rfl,.inr a⟩
  cases a with
  | atRow i fi ai =>
    cases b with
    | atRow j fj aj =>
      rcases lt_trichotomy i j with lt|eq|gt
      · exact swap_lt v lt fi fj ai aj
      · subst j
        exact ⟨_,.inl rfl,.inl rfl⟩
      · obtain ⟨Z,right,left⟩ := swap_lt v gt fj fi aj ai
        exact ⟨Z,left,right⟩

theorem postpone {P X Y : Pat} (v : Valid P) (a : MaybeComplete P X) (b : Normalizes P Y) :
    ∃ Z,Normalizes X Z ∧ MaybeComplete Y Z := by
  induction b with
  | refl => exact ⟨X,.refl,a⟩
  | tail path step ih =>
    obtain ⟨W,right,next⟩ := ih
    obtain ⟨Z,first,last⟩ := weak_diamond (completes_valid path v) next (.inr step)
    exact ⟨Z,right.trans (optional_path first),last⟩

theorem confluence {P X Y : Pat} (v : Valid P) (a : Normalizes P X) (b : Normalizes P Y) :
    ∃ Z,Normalizes X Z ∧ Normalizes Y Z := by
  induction a with
  | refl => exact ⟨Y,b,.refl⟩
  | tail path step ih =>
    obtain ⟨W,first,last⟩ := ih
    obtain ⟨Z,right,more⟩ := postpone (completes_valid path v) (.inr step) first
    exact ⟨Z,right,last.trans (optional_path more)⟩

theorem stable_fixed {P Q : Pat} (s : Stable P) (a : Normalizes P Q) : P=Q := by
  induction a with
  | refl => rfl
  | tail path step ih =>
    subst ih
    cases step with
    | atRow i fit awake =>
      have z : inserted P (gapLo P[i]) (gapHi P[i])=[] := by
        have st := s [] P[i] (List.getElem_mem fit) awake
        simpa only [List.append_nil,Triv,inserted,gapLo,gapHi] using st
      symm
      unfold fullcomp
      rw [Nat.add_sub_cancel,List.getElem?_eq_getElem fit]
      change comp P (i+1) (inserted P (gapLo P[i]) (gapHi P[i]))=P
      rw [z]
      simp [comp]

theorem unique_complete {P X Y : Pat} (v : Valid P) (x : Normalizes P X) (y : Normalizes P Y)
    (sx : Stable X) (sy : Stable Y) : X=Y := by
  obtain ⟨Z,a,b⟩ := confluence v x y
  exact (stable_fixed sx a).trans (stable_fixed sy b).symm

def canonical (P : Pat) : Pat :=
  (schedule P P.length).foldl (fun Q i=>fullcomp Q (i+1)) P

theorem canonical_path (P : Pat) : Normalizes P (canonical P) :=
  sweep_normalizes P P.length le_rfl rfl

theorem canonical_stable {P : Pat} (v : Valid P) : Stable (canonical P) :=
  to_stable (completes_valid (canonical_path P) v)
    (sweep_ready P P.length v le_rfl rfl (fun _ ge lt=>(Nat.not_lt_of_ge ge lt).elim))

theorem canonical_limit {P Q : Pat} {m : ℕ} (v : Valid P) (lim : case P=.limit) (e : E P m=some Q) :
    case (canonical P)=.limit ∧ E (canonical P) m=some (canonical Q) := by
  obtain ⟨Z,k,ex,track⟩ := RawCompleteReduction.normalization_limit v (canonical_path P) lim e
  obtain ⟨R,re,rv⟩ := limit_E_total v lim m
  have qv : Valid Q := (Option.some.inj (re.symm.trans e)) ▸ rv
  have vv := completes_valid (canonical_path P) v
  have st : Stable Z := by
    obtain ⟨r,last,pos,fit⟩ := limit_terminal vv k
    have more : 2<(canonical P).length := by
      have b := vv.base_len
      by_contra! small
      have two : (canonical P).length=2 := by omega
      simp [case,two] at k
    apply RawStableFrontier.Eiter_stable (vv.dropLast more)
      (RawStableFrontier.stable_prefix vv (canonical_stable v) (List.dropLast_prefix _)) pos fit
    simpa [E,last] using ex
  have eq := unique_complete qv track (canonical_path Q) st (canonical_stable qv)
  exact ⟨k,eq ▸ ex⟩

end LogicUnity.CrossRepo.RawCompletionConfluence
