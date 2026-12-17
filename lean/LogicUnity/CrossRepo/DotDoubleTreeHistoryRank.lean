import LogicUnity.CrossRepo.DoubleTreeQiDerivedWQO
import LogicUnity.CrossRepo.RankLowerBounds

/-! Copy-history diagrams (even enriched by row arities) can identify
different Qi ranks on whole families of actual, positive E computations. -/
namespace LogicUnity.CrossRepo.DotDoubleTreeHistoryRank

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open DoubleTreeQiDiagrams DoubleTreeQiDerivedWQO RawBLPWellFormed
open scoped Ordinal

/-- Certified newest-first log of the *actual* affine copies in Eiter. -/
inductive Logged (a : ℕ) : ℕ → Pat → CopyHistory → Pat → Prop
  | zero (P : Pat) : Logged a 0 P [] P
  | cons {m : ℕ} {P Q R : Pat} {h : CopyHistory}
      (lt : a<P.length+1) (copy : Estep a P=some Q)
      (tail : Logged a m Q h R) :
      Logged a (m+1) P (h++[⟨a,P.length+1,lt⟩]) R

theorem Logged.run {a m : ℕ} {P Q : Pat} {h : CopyHistory} (t : Logged a m P h Q) :
    Eiter a m P=some Q := by
  induction t with
  | zero => rfl
  | cons _ e _ ih => rw [Eiter,e,Option.bind_some,ih]

theorem Logged.exists_pair {a : ℕ} (pos : 0<a) (m : ℕ) {P Q : Pat}
    (vP : Valid P) (vQ : Valid Q) (len : P.length=Q.length) (ha : a≤P.length) :
    ∃ h U V, Logged a m P h U ∧ Logged a m Q h V ∧ U.length=V.length := by
  induction m generalizing P Q with
  | zero => exact ⟨[],P,Q,.zero P,.zero Q,len⟩
  | succ m ih =>
    obtain ⟨U,stepU,okU,lU⟩ := estep_total vP pos ha
    have hq : a≤Q.length := len ▸ ha
    obtain ⟨V,stepV,okV,lV⟩ := estep_total vQ pos hq
    obtain ⟨h,R,S,T,W,H⟩ := ih okU okV (by omega) (by omega)
    have ep : a<P.length+1 := by omega
    have eq : a<Q.length+1 := by omega
    refine ⟨h++[⟨a,P.length+1,ep⟩],R,S,.cons ep stepU T,?_,H⟩
    have e : (⟨a,P.length+1,ep⟩ : CopyStep)=⟨a,Q.length+1,eq⟩ := by simp [len]
    rw [e]
    exact .cons eq stepV W

def line : ℕ → F
  | 0 => .nil
  | n+1 => .snoc .nil (line n)

def star (k : ℕ) : F := .snoc .nil (F.rep k .nil .nil)
def tall (k : ℕ) : F := .snoc .nil (line k)
def suffix : F := .snoc .nil .nil
def root (i : F) : Pat := pat (.snoc i suffix)
def child (i : F) (m : ℕ) : Pat := pat (F.rep (2^m) i .nil)
def body (i : F) : Pat := pat (.snoc i .nil)
def cut (i : F) : ℕ := size i+3

theorem line_size (n : ℕ) : size (line n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [line,size,ih]

theorem forest_rep_leaf_size (n : ℕ) (i : F) : size (F.rep n i .nil)=size i+n := by
  induction n with
  | zero => simp [F.rep]
  | succ n ih => simp [F.rep,size,ih,Nat.add_assoc]

theorem star_size (k : ℕ) : size (star k)=k+1 := by
  simp [star,size,forest_rep_leaf_size]
theorem tall_size (k : ℕ) : size (tall k)=k+1 := by
  simp [tall,size,line_size]

theorem root_shape (i : F) : root i=body i++[nodeRow (cut i) (cut i+1)] := by
  simp [root,body,suffix,pat,enc,cut,size,List.append_assoc,Nat.add_comm]

theorem body_len (i : F) : (body i).length=cut i := by
  simp [body,pat,length_enc,base,size,cut]

theorem root_case (i : F) : Raw.case (root i)=.limit := by
  rw [root_shape]
  unfold body pat
  rw [case_node]
  simp [cut]

theorem root_E (i : F) (m : ℕ) : E (root i) m=some (child i m) := by
  simpa only [root,child,suffix,F.E_leaf] using E_pat m i suffix (by simp [suffix])

theorem root_Eiter (i : F) (m : ℕ) : E (root i) m=Eiter (cut i) m (body i) := by
  rw [root_shape]
  have e : cut i≠0 := by simp [cut]
  simp [nodeRow,e,E_concat]
  rfl

theorem child_len (i : F) (m : ℕ) : (child i m).length=(cut i-1)+2^m := by
  simp [child,pat,base,length_enc,forest_rep_leaf_size,cut]
  omega

/-- (arity, step): preserves the entire sequence of these row data, not
just their histogram. The internal parent is precisely what is erased. -/
def arities (P : Pat) : List (ℕ×ℕ) := P.map fun r=>(r.1.length,r.2)

def headerTag (p : ℕ) : ℕ × ℕ := if p=0 then (5,2) else (6,3)

private theorem node_tag (p j : ℕ) : arities [nodeRow p j]=[headerTag p] := by
  by_cases h : p=0 <;> simp [arities,nodeRow,headerTag,h]

private theorem tag_append (P Q : Pat) : arities (P++Q)=arities P++arities Q := List.map_append ..

private theorem tag_line_pos (n : ℕ) (p a : ℕ) (ha : 0<a) :
    arities (enc (line n) p a)=
      if n=0 then [] else headerTag p :: List.replicate (n-1) (6,3) := by
  induction n generalizing p a with
  | zero => rfl
  | succ n ih =>
    simp only [line,enc,size,List.nil_append,Nat.add_zero,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    have e : arities (nodeRow p a :: enc (line n) a (a+1))=
        [headerTag p] ++ arities (enc (line n) a (a+1)) := by
      rw [←node_tag p a]
      rfl
    rw [e,ih a (a+1) (by omega)]
    cases n <;> simp [headerTag,ha.ne',List.replicate_succ]

private theorem tag_flat (n p a : ℕ) :
    arities (enc (F.rep n .nil .nil) p a)=List.replicate n (headerTag p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [F.rep,enc,tag_append,ih]
    rw [node_tag]
    exact List.replicate_succ'.symm

theorem seed_arities (k a : ℕ) (ha : 0<a) :
    arities (enc (star k) 0 a)=arities (enc (tall k) 0 a) := by
  have eq (t : F) : arities (enc (.snoc .nil t) 0 a)=
      (5,2)::arities (enc t a (a+1)) := rfl
  rw [star,tall,eq,eq,tag_flat,tag_line_pos _ _ _ (by omega)]
  cases k <;> simp [headerTag,ha.ne',List.replicate_succ]

theorem child_arities (k m : ℕ) : arities (child (star k) m)=arities (child (tall k) m) := by
  unfold child pat
  rw [enc_rep .nil (star k) 0 3,enc_rep .nil (tall k) 0 3]
  simp only [tag_append,seed_arities k 3 (by decide),star_size,tall_size]

theorem rank_child (i : F) (m : ℕ) : HasRankRaw (child i m) (i.o+(2^m:ℕ)) := by
  have h := raw_theorem_O (F.rep (2^m) i .nil)
  rw [F.o_rep] at h
  simpa [child,F.o] using h

theorem star_o (k : ℕ) : (star k).o=ω^(k:Ordinal.{0}) := by
  simp [star,F.o,F.o_rep]

theorem tall_o (k : ℕ) : (tall k).o=ω^(line k).o := by simp [tall,F.o]

theorem line_large (k : ℕ) (h : 2≤k) : ω≤(line k).o := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  induction n with
  | zero => simp [line,F.o]
  | succ n ih =>
    have e : 2+(n+1)=(2+n)+1 := by omega
    rw [e,line,F.o,F.o,zero_add]
    exact (opow_one ω).symm.le.trans (opow_le_opow_right omega0_pos (one_lt_omega0.le.trans (ih (by omega))))

theorem rank_separates {k : ℕ} (h : 2≤k) (m : ℕ) :
    (star k).o+(2^m:ℕ) < (tall k).o+(2^m:ℕ) := by
  have base : (ω:Ordinal.{0})^ω≤(tall k).o := by
    rw [tall_o]
    exact opow_le_opow_right omega0_pos (line_large k h)
  have a : (star k).o<(ω:Ordinal.{0})^ω := by
    rw [star_o]
    exact (isNormal_opow one_lt_omega0).strictMono (natCast_lt_omega0 k)
  have b : ((2^m:ℕ):Ordinal.{0})<(ω:Ordinal.{0})^ω := by
    exact (natCast_lt_omega0 (2^m)).trans_le (right_le_opow ω one_lt_omega0)
  exact ((isPrincipal_add_omega0_opow ω) a b).trans_le (base.trans le_self_add)

/-- Equal whole copy logs, equal sizes, equal row arity/step sequences,
but strictly different exact raw ranks, for every size k≥2 and every
positive E parameter (indeed the statement includes m=0). -/
theorem aliased_actual_runs (k m : ℕ) :
    ∃ h, Logged (cut (star k)) m (body (star k)) h (child (star k) m) ∧
      Logged (cut (tall k)) m (body (tall k)) h (child (tall k) m) ∧
      Valid (root (star k)) ∧ Valid (root (tall k)) ∧
      Raw.case (root (star k))=.limit ∧ Raw.case (root (tall k))=.limit ∧
      E (root (star k)) m=some (child (star k) m) ∧
      E (root (tall k)) m=some (child (tall k) m) ∧
      (child (star k) m).length=(child (tall k) m).length ∧
      arities (child (star k) m)=arities (child (tall k) m) := by
  have ce : cut (star k)=cut (tall k) := by simp [cut,star_size,tall_size]
  have le : cut (star k)≤(body (star k)).length := (body_len _).ge
  obtain ⟨h,U,V,T,W,UV⟩ := Logged.exists_pair (a:=cut (star k)) (P:=body (star k)) (Q:=body (tall k))
    (by simp [cut]) m (RankLowerBounds.valid_pat _) (RankLowerBounds.valid_pat _)
    (by rw [body_len,body_len,ce]) le
  have X : U=child (star k) m := Option.some.inj (T.run.symm.trans (by rw [←root_Eiter]; exact root_E ..))
  rw [ce] at W
  have Y : V=child (tall k) m := Option.some.inj (W.run.symm.trans (by rw [←root_Eiter]; exact root_E ..))
  subst U V
  exact ⟨h,T,W,RankLowerBounds.valid_pat _,RankLowerBounds.valid_pat _,root_case _,root_case _,
    root_E ..,root_E ..,UV,child_arities k m⟩

theorem DoubleCover.refl {k : ℕ} (D : DerivedQiDiagram k) : DoubleCover D D :=
  ⟨id,strictMono_id,fun _ _ h=>h,fun _ _ h=>h,fun _=>rfl⟩

/-- Even enrichments with arbitrary functions of the full log and the
complete arity sequence leave these two complete diagrams identical. -/
theorem history_only_not_rank_mono {k : ℕ}
    (label : CopyHistory → List (ℕ×ℕ) → ℕ → Fin k) (n m : ℕ) (hn : 2≤n) :
    ∃ (h : CopyHistory) (D E : DerivedQiDiagram k) (lo hi : Ordinal.{0}),
      D=⟨h,(child (tall n) m).length+1,label h (arities (child (tall n) m))⟩ ∧
      E=⟨h,(child (star n) m).length+1,label h (arities (child (star n) m))⟩ ∧
      DoubleCover D E ∧ HasRankRaw (child (tall n) m) hi ∧
      HasRankRaw (child (star n) m) lo ∧ lo<hi := by
  obtain ⟨h,_,_,_,_,_,_,_,_,len,tag⟩ := aliased_actual_runs n m
  refine ⟨h,_,_,_,_,rfl,rfl,?_,rank_child _ _,rank_child _ _,rank_separates hn m⟩
  rw [←len,←tag]
  exact DoubleCover.refl _

/-- The complete sequence of arity/step snapshots during one E, rather
than just the final observation. It is executable from the raw calls. -/
def arityTrace (a : ℕ) : ℕ → Pat → Option (List (List (ℕ×ℕ)))
  | 0,P => some [arities P]
  | m+1,P => (Estep a P).bind (fun Q=>(arityTrace a m Q).map (arities P :: ·))

theorem step_arities {a : ℕ} {P Q : Pat} (V : Valid P) (l : 0<a) (fit : a≤P.length)
    (e : Estep a P=some Q) :
    arities Q=arities P++(arities P).drop (a-1) := by
  have ex := RawAncestrySignatures.affine_Estep V l fit
  rw [e] at ex
  rw [Option.some.inj ex,tag_append]
  congr 1
  simp [arities,List.map_map,Function.comp_def,mapRow,List.map_drop]

theorem arity_trace_congr {a : ℕ} (p : 0<a) (m : ℕ) {U V : Pat}
    (u : Valid U) (v : Valid V) (fit : a≤U.length) (arity : arities U=arities V) :
    arityTrace a m U=arityTrace a m V := by
  induction m generalizing U V with
  | zero => simp only [arityTrace,arity]
  | succ m ih =>
    have len : U.length=V.length := by simpa [arities] using congrArg List.length arity
    have fit' : a≤V.length := len ▸ fit
    obtain ⟨U',eU,vU,lU⟩ := estep_total u p fit
    obtain ⟨V',eV,vV,_⟩ := estep_total v p fit'
    have eq' : arities U'=arities V' := by
      rw [step_arities u p fit eU,step_arities v p fit' eV,arity]
    rw [arityTrace,arityTrace,eU,eV,Option.bind_some,Option.bind_some,
      ih vU vV (by omega) eq',arity]

theorem same_arity_trace (k m : ℕ) :
    arityTrace (cut (star k)) m (body (star k))=arityTrace (cut (tall k)) m (body (tall k)) := by
  have ce : cut (star k)=cut (tall k) := by simp [cut,star_size,tall_size]
  rw [←ce]
  apply arity_trace_congr (by simp [cut]) m (RankLowerBounds.valid_pat _)
    (RankLowerBounds.valid_pat _) ((body_len _).ge)
  exact child_arities k 0

/-- Full traces of the arity/step snapshots still cannot repair this quotient. -/
theorem arity_history_not_rank_mono {k : ℕ}
    (label : CopyHistory → Option (List (List (ℕ×ℕ))) → ℕ → Fin k)
    (n m : ℕ) (hn : 2≤n) :
    ∃ (h : CopyHistory) (D E : DerivedQiDiagram k) (lo hi : Ordinal.{0}),
      Logged (cut (tall n)) m (body (tall n)) h (child (tall n) m) ∧
      Logged (cut (star n)) m (body (star n)) h (child (star n) m) ∧
      D=⟨h,(child (tall n) m).length+1,label h (arityTrace (cut (tall n)) m (body (tall n)))⟩ ∧
      E=⟨h,(child (star n) m).length+1,label h (arityTrace (cut (star n)) m (body (star n)))⟩ ∧
      DoubleCover D E ∧ HasRankRaw (child (tall n) m) hi ∧
      HasRankRaw (child (star n) m) lo ∧ lo<hi := by
  obtain ⟨h,T,W,_,_,_,_,_,_,len,_⟩ := aliased_actual_runs n m
  refine ⟨h,_,_,_,_,W,T,rfl,rfl,?_,rank_child _ _,rank_child _ _,rank_separates hn m⟩
  rw [len,same_arity_trace]
  exact DoubleCover.refl _

#print axioms step_arities
#print axioms same_arity_trace
#print axioms arity_history_not_rank_mono

open R1Calculator in
private def noteOne : ONote := .oadd .zero 1 .zero
open R1Calculator in
private def noteTwo : ONote := .oadd .zero 2 .zero
open R1Calculator in
private def noteOmega : ONote := .oadd noteOne 1 .zero
open R1Calculator in
private def sampleLo : ONote := .oadd noteTwo 1 noteTwo
open R1Calculator in
private def sampleHi : ONote := .oadd noteOmega 1 noteTwo

/-- Concrete sub-ε₀ cross-checks for the k=2, m=1 rank comparison.
R1Calculator's endpoint is a separate row-one observable. -/
theorem rank_value_checks :
    R1Calculator.endpoint sampleLo=sampleLo ∧
    R1Calculator.endpoint sampleHi=sampleHi ∧
    R1Calculator.intervalCheck ⟨sampleLo,by decide⟩ ⟨sampleHi,by decide⟩=false ∧
    R1Calculator.intervalCheck ⟨sampleLo,by decide⟩ ⟨sampleLo,by decide⟩=true ∧
    R1Calculator.intervalCheck ⟨sampleHi,by decide⟩ ⟨sampleHi,by decide⟩=true := by decide

theorem example_raw_ranks : HasRankRaw (child (star 2) 1) (ω^(2:Ordinal.{0})+2) ∧
    HasRankRaw (child (tall 2) 1) (ω^ω+2) := by
  constructor
  · convert rank_child (star 2) 1 using 1
    norm_num [star_o]
  · convert rank_child (tall 2) 1 using 1
    norm_num [tall_o,line,F.o]

#print axioms rank_value_checks
#print axioms example_raw_ranks

/-- A logged record is precisely the parent relation of the numbered
fresh pins of the actual expansion tag, not an invented annotation. -/
theorem expansion_parent_exact {P : Pat} {a x : ℕ} (fit : a≤P.length)
    (lo : a<x) (hi : x≤P.length+1) :
    (⟨a,P.length+1,by omega⟩ : CopyStep).parent (x+(P.length+1-a))=some x ∧
      apEntry (expansionTag a P.length).1 1 x = some (x+(P.length+1-a)) := by
  have tag := expansionTag_at fit
  have e : a+(P.length+1-a)=P.length+1 := by omega
  have app := apEntry_shift (a:=a) (d:=P.length+1-a) (x:=x) (by omega)
  rw [e] at app
  have app' : apEntry (expansionTag a P.length).1 1 x = some (x+(P.length+1-a)) := by
    simpa [expansionTag,sh,show ¬x<a by omega] using app
  have parent := copyStep_parent_eq_apEntry tag (by change a<P.length+1;omega)
    (by exact lo) hi app'
  exact ⟨parent,app'⟩

#print axioms expansion_parent_exact

#print axioms Logged.exists_pair
#print axioms child_arities
#print axioms aliased_actual_runs
#print axioms rank_separates
#print axioms history_only_not_rank_mono

end LogicUnity.CrossRepo.DotDoubleTreeHistoryRank
