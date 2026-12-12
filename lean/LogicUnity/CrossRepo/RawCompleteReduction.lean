import LogicUnity.CrossRepo.RawReplicaSweep

/-! The complete literal component suffices for general I-1.
Limit steps commute with a finite normalization, exactly
on the canonical fundamental child, not merely up to an
address embedding. -/
namespace LogicUnity.CrossRepo.RawCompleteReduction

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawCompletionPrefix RawCompletionLocality
open LogicUnity.CrossRepo.RawNormalizationReduction RawReplicaSweep RawPersistentPrefix
open LogicUnity.CrossRepo.RawStableSweep RawExpansionCompletion RawLinearExpansion RawStableFrontier
open LogicUnity.CrossRepo.RawCallOrder RawStablePrefixAccess RawMacroLeaves

theorem node_inside_shift {i a n h : ℕ} (afterBase : 2≤ i) (cut : a≤ i+1)
    (fit : i+1< n) (pos : 3≤ a) :
    laterRow (i+1) h (nodeRow a n)=nodeRow a (n+h) := by
  have a0 : a≠0 := by omega
  simp only [laterRow,bump_eq,nodeRow,a0,if_false,List.map_cons,List.map_nil,sh,
    if_pos (show 0< i+2 by omega),if_pos (show 1< i+2 by omega),
    if_pos (show 2< i+2 by omega),if_pos (show a< i+2 by omega),
    if_neg (show ¬ (n< i+2) by omega),if_neg (show ¬ (n+1< i+2) by omega),Nat.add_assoc]
  rw [show 1+h=h+1 by omega]

theorem terminal_limit {A : Pat} (b : base<+:A) {a n : ℕ} (pos : 3≤ a) :
    case (A++[nodeRow a n])=.limit := by
  obtain ⟨X,rfl⟩ := b
  rw [case_node,if_neg (by omega)]

theorem complete_limit_one {P P' Q : Pat} {m : ℕ} (v : Valid P) (h : CompleteStep P P')
    (lim : case P=.limit) (e : E P m=some Q) :
    ∃ Q',case P'=.limit ∧ E P' m=some Q' ∧ Normalizes Q Q' := by
  cases h with
  | atRow i fit awake =>
    obtain ⟨a,pos,cap,form⟩ := limit_row_form v lim
    let A := P.dropLast
    let U := A.take (a-1)
    let B := A.drop (a-1)
    let n := P.length
    change a≤A.length at cap
    have lenA : A.length=P.length-1 := List.length_dropLast
    have part : U++B=A := List.take_append_drop .. 
    have pu : U<+:A := List.take_prefix ..
    have addr : U.length+1=a := by
      simp only [U,List.length_take,Nat.min_eq_left (show a-1≤ A.length by omega)]
      omega
    have av : Valid A := v.dropLast (by omega)
    have va : Valid (U++B) := part ▸ av
    have baseU : base<+:U := by
      have t := av.starts.take (a-1)
      rw [List.take_of_length_le (by change 2≤a-1; omega)] at t
      exact t
    have uv : Valid U := av.prefix baseU pu
    have nz : 0< B.length := by simp only [B,List.length_drop]; omega
    have bd := valid_suffix_bounds va rfl addr
    have pform : P=(U++B)++[nodeRow a n] := by rw [part]; exact form
    have partLen : A.length+1=n := by have := v.base_len; simp only [A,n,List.length_dropLast]; omega
    have iA : i< A.length := by
      by_contra! bad
      have eq : i=A.length := by dsimp [n] at partLen; omega
      have row : P[i]?=some (nodeRow a n) := by
        rw [form,eq,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
      have exactRow := Option.some.inj ((List.getElem?_eq_getElem fit).symm.trans row)
      rw [exactRow] at awake
      simp [nodeRow,show a≠0 by omega,suitable] at awake
    have preserve : P[i]=A[i] := (List.dropLast_prefix P).getElem iA |>.symm
    have onA : suitable A[i].1=true := by rw [←preserve]; exact awake
    let h := (inserted A (gapLo A[i]) (gapHi A[i])).length
    let A' := fullcomp A (i+1)
    have av' : Valid A' := (fullcomp_post av iA onA).1
    have p' : fullcomp P (i+1)=A'++[laterRow (i+1) h (nodeRow a n)] := by
      have f := fullcomp_append (D:=[nodeRow a n]) av iA onA
      change fullcomp (A++[nodeRow a n]) (i+1)=_ at f
      rw [show P=A++[nodeRow a n] from form]
      simpa only [List.map_singleton] using f
    by_cases early : i< U.length
    · have before : i+1< a := by omega
      have iu : 2≤ i := suitable_after_base av iA onA
      have nFit : a≤ n := by omega
      have lim' : case (fullcomp P (i+1))=.limit := by
        rw [p',node_earlier_shift iu before nFit]
        exact terminal_limit av'.starts (by omega)
      have awakeU : suitable U[i].1=true :=
        (congrArg (fun r : Row×ℕ=>suitable r.1) (pu.getElem early)).trans onA
      have copy := complete_before_cut uv addr nFit early awakeU nz bd m
      have e' : E (fullcomp P (i+1)) m=some (fullcomp Q (i+1)) := by
        simpa only [←pform,e,Option.map_some] using copy
      have qpre := pu.trans (expansion_preserves e)
      have qFit := early.trans_le qpre.length_le
      have qOn := (congrArg (fun r : Row×ℕ=>suitable r.1) (qpre.getElem early)).symm.trans awakeU
      exact ⟨_,lim',e',.single (.atRow i qFit qOn)⟩
    · have aFit : a≤ i+1 := by omega
      have iu : 2≤ i := suitable_after_base av iA onA
      have jFit : i+1< n := by omega
      have terminal : fullcomp P (i+1)=A'++[nodeRow a (n+h)] := by
        rw [p',node_inside_shift iu aFit jFit pos]
      have lim' : case (fullcomp P (i+1))=.limit := by
        rw [terminal]
        exact terminal_limit av'.starts pos
      let j := i-U.length
      have ij : U.length+j=i := by dsimp [j]; omega
      have iLen : A.length=U.length+B.length := by rw [←part,List.length_append]
      have inside : j< B.length := by omega
      have bRow : A[i]=B[j] := by
        have c : A[i]?=(U++B)[U.length+j]? := by rw [part,ij]
        rw [List.getElem?_eq_getElem iA,List.getElem?_append_right (show U.length≤ U.length+j by omega),
          Nat.add_sub_cancel_left,List.getElem?_eq_getElem inside] at c
        exact Option.some.inj c
      have bOn : suitable B[j].1=true := by rw [←bRow]; exact onA
      have keep : U<+:A' := by
        have b := pu.take i
        rw [List.take_of_length_le (show U.length≤ i by omega)] at b
        exact b.trans (fullcomp_keeps_before A i)
      let B' := A'.drop U.length
      have whole : A'=U++B' :=
        (List.take_append_drop U.length A').symm.trans
          (congrArg (·++B') (List.prefix_iff_eq_take.mp keep).symm)
      obtain ⟨cp,cb,cp',cb',sweep⟩ := normalize_replicas uv va inside bOn (2^m)
      simp only [part,ij,addr] at sweep cp' cb' cb
      have qe : Q=U++(suffixLayout a B cp cb).blocks a (2^m) := by
        have old := E_suffix addr pos cp cb n m
        rw [←pform,e] at old
        exact Option.some.inj old
      obtain ⟨R,re,rv⟩ := limit_E_total v lim m
      have qv : Valid Q := (Option.some.inj (re.symm.trans e)) ▸ rv
      let Q' := U++(suffixLayout a B' cp' cb').blocks a (2^m)
      have eh : E (fullcomp P (i+1)) m=some Q' := by
        rw [terminal,whole,E_suffix addr pos cp' cb']
      exact ⟨Q',lim',eh,qe.symm ▸ sweep (qe ▸ qv)⟩

theorem normalization_limit {P P' Q : Pat} {m : ℕ} (v : Valid P) (h : Normalizes P P')
    (lim : case P=.limit) (e : E P m=some Q) :
    ∃ Q',case P'=.limit ∧ E P' m=some Q' ∧ Normalizes Q Q' := by
  induction h with
  | refl => exact ⟨Q,lim,e,.refl⟩
  | tail path step ih =>
    obtain ⟨R,mid,es,right⟩ := ih
    obtain ⟨Z,last,out,norm⟩ := complete_limit_one (completes_valid path v) step mid es
    exact ⟨Z,last,out,right.trans norm⟩

theorem general_i1_iff_complete :
    (∀ P, Valid P→Ranked P) ↔ (∀ P, Valid P→Stable P→Ranked P) :=
  ⟨fun all P v _=>all P v,
    fun s=>full_rank_from_complete s (fun v cert _ lim e=>normalization_limit v cert lim e)⟩

end LogicUnity.CrossRepo.RawCompleteReduction

#print axioms LogicUnity.CrossRepo.RawCompleteReduction.general_i1_iff_complete
