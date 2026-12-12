import LogicUnity.CrossRepo.RawCompleteObstruction

/-! Erase rows that do not serve as a limit terminal to
ordinary root nodes. During an M-free descent this
preserves every E choice and every terminal drop. -/
namespace LogicUnity.CrossRepo.RawNodeProjection

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawReplicaCompletion
open LogicUnity.CrossRepo.RawCompleteReduction RawStableFrontier RawCallOrder RawMacroLeaves RawStableCopy
open LogicUnity.CrossRepo.RawEarlierCut

def skeletal (r : Row×ℕ) : Row×ℕ :=
  let p := fromEnd r.1 3
  let n := fromEnd r.1 2
  if n≤2 ∨ (3≤ p ∧ r=nodeRow p n) then r else nodeRow 0 n

def skeleton (P : Pat) : Pat := P.map skeletal

def Pure (P : Pat) : Prop := skeleton P=P

theorem root_row {n : ℕ} (n3 : 3≤ n) : RowAt n (nodeRow 0 n) := by
  refine ⟨?_,by simp [nodeRow],by simp [nodeRow,fromEnd],
    by simp [nodeRow,fromEnd],?_⟩
  · simp [nodeRow,Increasing,List.pairwise_cons]
    omega
  · simp [nodeRow,StepAllowed]

theorem skeletal_at {n : ℕ} {r : Row×ℕ} (v : RowAt n r) : RowAt n (skeletal r) := by
  unfold skeletal
  dsimp
  split
  · exact v
  · next no =>
    have n3 : 3≤ n := by rw [v.own] at no; omega
    rw [v.own]
    exact root_row n3

theorem skeletal_base : skeleton base=base := by decide

theorem skeleton_valid {P : Pat} (v : Valid P) : Valid (skeleton P) := by
  refine ⟨?_,?_⟩
  · change base<+:skeleton P
    rw [←skeletal_base]
    exact v.starts.map skeletal
  · intro j fit
    simp only [skeleton,List.getElem_map]
    exact skeletal_at (v.rows j (by simpa [skeleton] using fit))

theorem skeleton_length (P : Pat) : (skeleton P).length=P.length :=
  List.length_map ..

theorem skeleton_dropLast (P : Pat) : (skeleton P).dropLast=skeleton P.dropLast := by
  simp only [skeleton,List.map_dropLast]

theorem skeletal_node {p n : ℕ} (pos : 3≤ p) :
    skeletal (nodeRow p n)=nodeRow p n := by
  simp [skeletal,nodeRow,fromEnd,show p≠0 by omega,pos]

theorem skeletal_snoc (A : Pat) (r : Row×ℕ) :
    skeleton (A++[r])=skeleton A++[skeletal r] := by
  simp only [skeleton,List.map_append,List.map_singleton]

theorem mapped_fromEnd (f : ℕ→ℕ) (zero : f 0=0) (r : Row×ℕ) (k : ℕ) :
    fromEnd (mapRow f r).1 k=f (fromEnd r.1 k) := by
  simp only [fromEnd,mapRow,List.length_map,mapped_getD _ _ zero]

theorem mapped_node {a n p d : ℕ} (a3 : 3≤ a) (an : a≤ n) (p3 : p=0 ∨ 3≤ p) :
    mapRow (sh a d) (nodeRow p n)=nodeRow (sh a d p) (sh a d n) := by
  have lo0 : 0< a := by omega
  have lo1 : 1< a := by omega
  have lo2 : 2< a := by omega
  have hi : ¬n< a := by omega
  have hi' : ¬n+1< a := by omega
  have add : n+1+d=n+d+1 := by omega
  rcases p3 with rfl|ge
  · simp [mapRow,nodeRow,sh,lo0,lo1,lo2,hi,hi',add]
  · have nz : p≠0 := by omega
    have nz' : sh a d p≠0 := by unfold sh; split <;> omega
    have nn : sh a d n=n+d := if_neg hi
    simp only [mapRow,nodeRow,nz,nz',if_false,List.map_cons,List.map_nil,nn]
    rw [show sh a d 0=0 from if_pos lo0,show sh a d 1=1 from if_pos lo1,
      show sh a d 2=2 from if_pos lo2,show sh a d (n+1)=n+1+d from if_neg hi',add]

theorem mapRow_injective {f : ℕ→ℕ} (mono : StrictMono f) : Function.Injective (mapRow f) := by
  rintro ⟨a,l⟩ ⟨b,m⟩ e
  have words : a.map f=b.map f := congrArg Prod.fst e
  have steps : l=m := congrArg Prod.snd e
  exact Prod.ext ((List.map_injective_iff.mpr mono.injective) words) steps

theorem skeletal_copy {a d : ℕ} (a3 : 3≤ a) (r : Row×ℕ) (own : a≤ fromEnd r.1 2) :
    skeletal (mapRow (sh a d) r)=mapRow (sh a d) (skeletal r) := by
  let f := sh a d
  let n := fromEnd r.1 2
  let p := fromEnd r.1 3
  have fn : f n=n+d := if_neg (by omega)
  have f0 : f 0=0 := if_pos (by omega)
  have gn : ¬n≤2 := by omega
  have gfn : ¬f n≤2 := by rw [fn]; omega
  change skeletal (mapRow f r)=mapRow f (skeletal r)
  simp only [skeletal,mapped_fromEnd _ f0]
  change (if f n≤2 ∨ 3≤ f p ∧ mapRow f r=nodeRow (f p) (f n) then mapRow f r else nodeRow 0 (f n))=
    mapRow f (if n≤2 ∨ 3≤ p ∧ r=nodeRow p n then r else nodeRow 0 n)
  simp only [gn,gfn,false_or]
  have root := mapped_node (p:=0) (d:=d) a3 own (.inl rfl)
  change mapRow f (nodeRow 0 n)=nodeRow (f 0) (f n) at root
  rw [f0] at root
  by_cases h : 3≤ p
  · have hp : 3≤ f p := by change 3≤ sh a d p; unfold sh; split <;> omega
    have cast := mapped_node (d:=d) a3 own (.inr h)
    change mapRow f (nodeRow p n)=nodeRow (f p) (f n) at cast
    have injective : Function.Injective (mapRow f) := mapRow_injective (shift_mono ..)
    by_cases same : r=nodeRow p n
    · have ok : mapRow f r=nodeRow (f p) (f n) := (congrArg (mapRow f) same).trans cast
      rw [if_pos ⟨hp,ok⟩,if_pos ⟨h,same⟩]
    · have no : mapRow f r≠nodeRow (f p) (f n) := fun e=>same (injective (e.trans cast.symm))
      simp only [h,hp,true_and,no,same,if_false,root]
  · have hp : ¬3≤ f p := by
      have e : f p=p := if_pos (by omega)
      rwa [e]
    simp only [h,hp,false_and,if_false,root]

theorem skeleton_blocks {a : ℕ} {B : Pat} (a3 : 3≤ a)
    (pos : 0< B.length) (bd : ∀ r∈B,∀ x∈r.1,x≤ a+B.length)
    (owns : ∀ r∈B,a≤ fromEnd r.1 2)
    (pos' : 0<(skeleton B).length)
    (bd' : ∀ r∈skeleton B,∀ x∈r.1,x≤ a+(skeleton B).length)
    (k : ℕ) :
    skeleton ((suffixLayout a B pos bd).blocks a k)=
      (suffixLayout a (skeleton B) pos' bd').blocks a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Layout.blocks,Layout.blocks]
    unfold skeleton
    rw [List.map_append]
    change skeleton ((suffixLayout a B pos bd).blocks a k)++_ = _
    rw [ih]
    congr 1
    simp only [suffixLayout,List.length_map,List.map_map]
    apply List.map_congr_left
    intro r hr
    exact skeletal_copy a3 r (owns r hr)

theorem skeleton_E {P Q : Pat} {m : ℕ} (v : Valid P) (lim : case P=.limit) (e : E P m=some Q) :
    case (skeleton P)=.limit ∧ E (skeleton P) m=some (skeleton Q) := by
  obtain ⟨a,a3,cap,form⟩ := RawLinearExpansion.limit_row_form v lim
  let U := P.dropLast.take (a-1)
  let B := P.dropLast.drop (a-1)
  have part : U++B=P.dropLast := List.take_append_drop ..
  have fit : U.length+1=a := by
    simp only [U,List.length_take,Nat.min_eq_left (by omega : a-1≤ P.dropLast.length)]
    omega
  have keep : 2< P.length := by simp only [List.length_dropLast] at cap; omega
  have vd : Valid P.dropLast := v.dropLast keep
  have pos : 0< B.length := by simp only [B,List.length_drop]; omega
  have bound := valid_suffix_bounds vd part.symm fit
  have own : ∀ r∈B,a≤ fromEnd r.1 2 := by
    intro r hr
    obtain ⟨j,jb,row⟩ := List.getElem_of_mem hr
    have posP : U.length+j<(U++B).length := by simp; omega
    have eq : (U++B)[U.length+j]=r := by
      simp only [List.getElem_append_right (by omega : U.length≤ U.length+j),Nat.add_sub_cancel_left,row]
    have old : Valid (U++B) := part ▸ vd
    have n := (old.rows (U.length+j) posP).own
    rw [eq] at n
    omega
  have pos' : 0<(skeleton B).length := by rw [skeleton_length]; exact pos
  have fit' : (skeleton U).length+1=a := by rw [skeleton_length]; exact fit
  have part' : skeleton P.dropLast=skeleton U++skeleton B := by rw [←part]; exact List.map_append ..
  have bound' := valid_suffix_bounds (skeleton_valid vd) part' fit'
  have form' : skeleton P=(skeleton U++skeleton B)++[nodeRow a P.length] := by
    calc
      _ = skeleton P.dropLast++[skeletal (nodeRow a P.length)] :=
        (congrArg skeleton form).trans (skeletal_snoc ..)
      _ = _ := by rw [part',skeletal_node a3]
  have c : case (skeleton P)=.limit := by
    rw [form',←part']
    exact terminal_limit (skeleton_valid vd).starts a3
  have x := E_suffix fit a3 pos bound P.length m
  rw [part,←form,e] at x
  have q := Option.some.inj x
  refine ⟨c,?_⟩
  rw [form',E_suffix fit' a3 pos' bound',q]
  congr 1
  rw [show skeleton (U++(suffixLayout a B pos bound).blocks a (2^m))=
        skeleton U++skeleton ((suffixLayout a B pos bound).blocks a (2^m)) from List.map_append ..,
    skeleton_blocks a3 pos bound own pos' bound']

theorem skeletal_root (n : ℕ) : skeletal (nodeRow 0 n)=nodeRow 0 n := by
  simp [skeletal,nodeRow,fromEnd]

theorem skeletal_idempotent (r : Row×ℕ) : skeletal (skeletal r)=skeletal r := by
  let p := fromEnd r.1 3
  let n := fromEnd r.1 2
  have e : skeletal r=(if n≤2 ∨ (3≤ p ∧ r=nodeRow p n) then r else nodeRow 0 n) := rfl
  by_cases w : n≤2 ∨ (3≤ p ∧ r=nodeRow p n)
  · conv_lhs => arg 1; rw [e,if_pos w]
  · rw [e,if_neg w]
    exact skeletal_root _

theorem skeleton_pure (P : Pat) : Pure (skeleton P) := by
  simp only [Pure,skeleton,List.map_map]
  apply List.map_congr_left
  intro r _
  exact skeletal_idempotent r

theorem terminal_other {P : Pat} (v : Valid P) (long : 2< P.length) (notLim : case P≠.limit) :
    case (skeleton P)=.successor := by
  have inP : P.length-1< P.length := by omega
  let r := P[P.length-1]
  have last : P.getLast?=some r := by rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem inP]
  have whole : P=P.dropLast++[r] :=
    (List.dropLast_append_getLast? r (by rw [last]; simp)).symm
  have v' := v.dropLast long
  have info := v.rows (P.length-1) inP
  have own : fromEnd r.1 2=P.length := by rw [←show P.length-1+1=P.length by omega]; exact info.own
  have root : skeletal r=nodeRow 0 P.length := by
    unfold skeletal
    simp only [own,not_le.mpr long,false_or]
    split
    · next cond =>
      exfalso
      have shape : P=P.dropLast++[nodeRow (fromEnd r.1 3) P.length] :=
        whole.trans (congrArg (fun x=>P.dropLast++[x]) cond.2)
      apply notLim
      rw [shape]
      exact terminal_limit v'.starts cond.1
    · rfl
  have mapP : skeleton P=skeleton P.dropLast++[nodeRow 0 P.length] := by
    calc
      _ = skeleton P.dropLast++[skeletal r] :=
        (congrArg skeleton whole).trans (skeletal_snoc ..)
      _ = _ := by rw [root]
  rw [mapP]
  obtain ⟨D,split⟩ := (skeleton_valid v').starts
  have ds : skeleton P.dropLast=base++D := split.symm
  rw [ds,case_node,if_pos rfl]

theorem projected_call {P Q : Pat} {k : ℕ} (v : Valid P) (h : rawStep P k=some Q)
    (noM : case P≠.M) : rawStep (skeleton P) k=some (skeleton Q) := by
  match c : case P with
  | .zero => simp [rawStep,c] at h
  | .M => exact (noM c).elim
  | .limit =>
    have move : E P (k+1)=some Q := by simpa [rawStep,c] using h
    obtain ⟨kept,copy⟩ := skeleton_E v c move
    simpa [rawStep,kept] using copy
  | .del | .successor =>
    have data : k=0 ∧ P.dropLast=Q := by simpa [rawStep,c] using h
    have long : 2< P.length := by
      have b := v.base_len
      by_contra! s
      have eq : P.length=2 := by omega
      simp [case,eq] at c
    have notLim : case P≠.limit := by rw [c]; decide
    have new := terminal_other v long notLim
    simp [rawStep,new,data.1,←data.2,skeleton_dropLast]

theorem pure_no_M {P : Pat} (v : Valid P) (pure : Pure P) : case P≠.M := by
  intro c
  have big : 2< P.length := by
    have b := v.base_len
    by_contra! s
    have eq : P.length=2 := by omega
    simp [case,eq] at c
  have notLim : case P≠.limit := by rw [c]; decide
  have succ := terminal_other v big notLim
  rw [show skeleton P=P from pure,c] at succ
  contradiction

theorem pure_closed {P Q : Pat} (v : Valid P) (pure : Pure P)
    (move : StepR rawStep Q P) : Pure Q := by
  obtain ⟨k,e⟩ := move
  have pr := projected_call v e (pure_no_M v pure)
  rw [show skeleton P=P from pure,e] at pr
  exact (Option.some.inj pr).symm

theorem beforeM_iff_pure :
    (∀ P,Valid P→Acc BeforeM P) ↔ (∀ P,Valid P→Pure P→Ranked P) := by
  constructor
  · intro all P v pure
    apply (ranked_iff_acc v).mpr
    by_contra bad
    obtain ⟨w,initial,go⟩ := not_acc_iff_exists_descending_chain.mp bad
    have inherit (n : ℕ) : Valid (w n) ∧ Pure (w n) := by
      induction n with
      | zero => exact initial.symm ▸ ⟨v,pure⟩
      | succ n ih =>
        obtain ⟨k,step⟩ := go n
        exact ⟨raw_call_valid ih.1 step,pure_closed ih.1 ih.2 (go n)⟩
    exact (not_acc_iff_exists_descending_chain.mpr
      ⟨w,initial,fun n=>⟨go n,pure_no_M (inherit n).1 (inherit n).2⟩⟩) (all P v)
  · intro all P v
    by_contra bad
    obtain ⟨w,initial,go⟩ := not_acc_iff_exists_descending_chain.mp bad
    have good (n : ℕ) : Valid (w n) := by
      induction n with
      | zero => exact initial.symm ▸ v
      | succ n ih =>
        obtain ⟨k,step⟩ := (go n).1
        exact raw_call_valid ih step
    have phys : ∀ n,StepR rawStep (skeleton (w (n+1))) (skeleton (w n)) := by
      intro n
      obtain ⟨k,step⟩ := (go n).1
      exact ⟨k,projected_call (good n) step (go n).2⟩
    have sv := skeleton_valid (good 0)
    exact (not_acc_iff_exists_descending_chain.mpr ⟨skeleton ∘ w,rfl,phys⟩)
      ((ranked_iff_acc sv).mp (all _ sv (skeleton_pure _)))

theorem node_row {a n : ℕ} (n3 : 3≤ n) (allowed : a=0 ∨ 3≤ a ∧ a< n) :
    RowAt n (nodeRow a n) := by
  rcases allowed with rfl|⟨lo,lt⟩
  · exact root_row n3
  · have a0 : a≠0 := by omega
    refine ⟨?_,by simp [nodeRow,a0],by simp [nodeRow,a0,fromEnd],
      by simp [nodeRow,a0,fromEnd],?_⟩
    · simp [nodeRow,a0,Increasing,List.pairwise_cons]
      omega
    · simp [nodeRow,a0,StepAllowed]

theorem pure_rows {P : Pat} (v : Valid P) :
    Pure P ↔ ∀ j (fit : j< P.length),2≤ j→
      ∃ a,(a=0 ∨ (3≤ a ∧ a< j+1)) ∧ P[j]=nodeRow a (j+1) := by
  constructor
  · intro h j fit jb
    have sf : j<(skeleton P).length := by simpa only [skeleton_length] using fit
    have e : skeletal P[j]=P[j] := by
      have q : (skeleton P)[j]?=P[j]? := congrArg (fun L : Pat=>L[j]?) h
      rw [List.getElem?_eq_getElem sf,List.getElem?_eq_getElem fit] at q
      simpa only [skeleton,List.getElem_map] using Option.some.inj q
    have own := (v.rows j fit).own
    let a := fromEnd P[j].1 3
    have before : a<j+1 := by
      simpa only [predecessor,Nat.add_sub_cancel,List.getD_eq_getElem _ _ fit,a] using
        predecessor_lt v (show 0<j+1 by omega) (show j+1≤P.length by omega)
    have mapR : skeletal P[j]=(if 3≤ a ∧ P[j]=nodeRow a (j+1)
        then P[j] else nodeRow 0 (j+1)) := by
      unfold skeletal
      simp only [own,show ¬(j+1≤2) by omega,false_or,a]
    rw [mapR] at e
    split at e
    · next agree => exact ⟨a,.inr ⟨agree.1,before⟩,agree.2⟩
    · exact ⟨0,.inl rfl,e.symm⟩
  · intro all
    apply List.ext_getElem (skeleton_length P)
    intro j sr fit
    simp only [skeleton,List.getElem_map]
    by_cases jb : 2≤ j
    · obtain ⟨a,rule,row⟩ := all j fit jb
      rw [row]
      rcases rule with rfl|⟨lo,_⟩
      · exact skeletal_root _
      · exact skeletal_node lo
    · have fitb : j< base.length := by change j<2; omega
      have same : base[j]=P[j] := v.starts.getElem fitb
      rw [←same]
      have e : (skeleton base)[j]?=base[j]? := congrArg (fun L : Pat=>L[j]?) skeletal_base
      rw [List.getElem?_eq_getElem (by rw [skeleton_length]; exact fitb),List.getElem?_eq_getElem fitb] at e
      simpa only [skeleton,List.getElem_map] using Option.some.inj e

theorem pure_stable {P : Pat} (v : Valid P) (p : Pure P) : Stable P := by
  intro D r mem suit
  obtain ⟨j,fit,row⟩ := List.getElem_of_mem mem
  have jb := suitable_after_base v fit (by rw [row]; exact suit)
  obtain ⟨a,allowed,data⟩ := (pure_rows v).mp p j fit jb
  have data' : r=nodeRow a (j+1) := row.symm.trans data
  rw [data'] at suit ⊢
  rcases allowed with rfl|⟨lo,_⟩
  · have b : base<+:P++D := v.starts.trans (List.prefix_append ..)
    obtain ⟨T,shape⟩ := b
    have base2 : (P++D).getD 1 ([],0)=([0,1,2,3],1) := by rw [←shape]; rfl
    exact triv_root _ base2 _
  · simp [nodeRow,show a≠0 by omega,suitable] at suit


def NoRecurringM : Prop :=
  ∀ w : ℕ→Pat,(∀ n,Valid (w n) ∧ Stable (w n))→RawCompleteObstruction.Moves w→
    ¬ (∀ N,∃ n,N≤ n ∧ case (w n)=.M)

theorem pure_and_M :
    (∀ P,Valid P→Ranked P) ↔ (∀ P,Valid P→Pure P→Ranked P) ∧ NoRecurringM := by
  constructor
  · intro all
    refine ⟨fun P v _=>all P v,fun w ok steps _=>?_⟩
    have v := (ok 0).1
    exact (not_acc_iff_exists_descending_chain.mpr ⟨w,rfl,steps⟩)
      ((ranked_iff_acc v).mp (all _ v))
  · rintro ⟨pure,nom⟩
    by_contra! fail
    have refute : ¬ ∀ P,Valid P→Ranked P := fun yes=>by
      obtain ⟨P,v,no⟩ := fail
      exact no (yes P v)
    obtain ⟨w,ok,steps,grows,h⟩ := RawCompleteObstruction.failure_iff_remaining.mp refute
    have ac := beforeM_iff_pure.mpr pure
    have never := nom w ok steps
    push Not at never
    obtain ⟨N,pre⟩ := never
    let t (n : ℕ) := w (N+n)
    have ds (n : ℕ) : BeforeM (t (n+1)) (t n) := by
      refine ⟨?_,?_⟩
      · simpa only [t,Nat.add_assoc] using steps (N+n)
      · exact pre (N+n) (Nat.le_add_right ..)
    exact (not_acc_iff_exists_descending_chain.mpr ⟨t,rfl,ds⟩) (ac _ (ok N).1)


end LogicUnity.CrossRepo.RawNodeProjection
