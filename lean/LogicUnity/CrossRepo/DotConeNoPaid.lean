import LogicUnity.CrossRepo.DotConeDescent
import LogicUnity.CrossRepo.RawCaseFaithful

namespace LogicUnity.CrossRepo.DotConeDescent
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableSweep RawPersistentPrefix
open RawStablePrefixAccess RawStableFrontier RawCaseFaithful RawAncestrySignatures
open RawMacroLeaves RawCallOrder RawLiteralReach CheckedRawCallOrder

/-- A possible successor row, expressed without its final position. -/
def PaidShape (r : Row×ℕ) : Prop := r.1.take 3=[0,1,2] ∧ r.1.length=5 ∧ r.2=2
instance : DecidablePred PaidShape := fun r=>inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def NoPaid (p : Pat) : Prop := ∀ r∈p, ¬ PaidShape r

theorem NoPaid.prefix {p q : Pat} (h : NoPaid q) (e : p<+:q) : NoPaid p :=
  fun r m=>h r (e.sublist.subset m)

theorem shape_backward {r s : Row×ℕ} (ord : Increasing r.1)
    (le : List.Forall₂ (·≤·) r.1 s.1) (step : r.2=s.2) (h : PaidShape s) : PaidShape r := by
  have L : r.1.length=5 := le.length_eq.trans h.2.1
  obtain ⟨a,b,c,t,u,rs⟩ : ∃ a b c t u, r.1=[a,b,c,t,u] := by
    match r.1,L with
    | [a,b,c,t,u],_ => exact ⟨a,b,c,t,u,rfl⟩
  obtain ⟨d,e,ss⟩ := five_shape h.1 h.2.1
  rw [rs,ss] at le
  rw [rs] at ord
  have oab : a<b := (List.pairwise_cons.mp ord).1 _ (by simp)
  have obc : b<c := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 _ (by simp)
  have p := List.forall₂_cons.mp le
  have q := List.forall₂_cons.mp p.2
  have u := List.forall₂_cons.mp q.2
  have ha : a=0 := by omega
  have hb : b=1 := by omega
  have hc : c=2 := by omega
  exact ⟨by simp [rs,ha,hb,hc],L,step.trans h.2.2⟩

theorem valid_row_mem {p : Pat} {r : Row×ℕ} (V : Valid p) (m : r∈p) :
    ∃ i, RowAt i r := by
  obtain ⟨i,j,e⟩ := List.getElem_of_mem m
  exact ⟨i+1,e ▸ V.rows i j⟩

theorem map_noPaid {f : ℕ→ℕ} (ge : ∀ x,x≤f x) {r : Row×ℕ}
    (o : Increasing r.1) (H : ¬ PaidShape r) : ¬ PaidShape (mapRow f r) := by
  intro h
  apply H
  refine shape_backward (r:=r) (s:=mapRow f r) o ?_ rfl h
  change List.Forall₂ (·≤·) r.1 (r.1.map f)
  induction r.1 with
  | nil => exact .nil
  | cons x xs ih => exact .cons (ge x) ih

theorem apEntry_ge {t : Row} {l x y : ℕ} (o : Increasing t) (pos : 0<l)
    (span : l+2≤t.length) (e : apEntry t l x=some y) : x≤y := by
  unfold apEntry at e
  split at e
  · contradiction
  split at e
  · exact (Option.some.inj e).le
  · rename_i high
    split at e
    · rename_i h
      split at e
      · rename_i mem
        have i : t.idxOf x<t.length := List.idxOf_lt_length_iff.2 mem
        have j : t.length-(l+2)<t.length := by omega
        have f : t[t.idxOf x]'i=x := List.getElem_idxOf i
        have low : t.idxOf x<t.length-(l+2) := by
          by_contra! bad
          have z : t[t.length-(l+2)]'j ≤ t[t.idxOf x]'i := by
            rcases eq_or_lt_of_le bad with eq|lt
            · simp only [eq]; exact le_rfl
            · exact (List.pairwise_iff_getElem.mp o _ _ j i lt).le
          rw [f,←List.getD_eq_getElem _ _ j] at z
          exact h.not_ge z
        have d : t.idxOf x+l<t.length := by omega
        rw [←Option.some.inj e,List.getD_eq_getElem _ _ d]
        have cmp := (List.pairwise_iff_getElem.mp o _ _ i d (by omega : t.idxOf x<t.idxOf x+l)).le
        exact f.ge.trans cmp
      · contradiction
    · rename_i h
      have K : fromEnd t (l+2) ≤ fromEnd t 2 :=
        fromEnd_antitone o (by omega) (by omega) span
      rw [←Option.some.inj e]
      omega

theorem ap_noPaid {s t r : Row} {k l : ℕ} (ord : Increasing t) (src : Increasing s)
    (pos : 0<l) (fit : l+2≤t.length) (H : ¬ PaidShape (s,k))
    (e : ap s t l=some r) : ¬ PaidShape (r,k) :=
  mt (shape_backward (r:=(s,k)) (s:=(r,k)) src ((ap_rel e).imp (by intro x y m; exact apEntry_ge ord pos fit m)) rfl) H

theorem optMap_has_source {α β : Type} {f : α→Option β} {xs : List α} {ys : List β}
    (H : optMap f xs=some ys) {b : β} (m : b∈ys) : ∃ a∈xs,f a=some b := by
  have t := optMap_rel f H
  clear H
  induction t with
  | nil => simp at m
  | cons e _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,e⟩
    · obtain ⟨a,h,r⟩ := ih m
      exact ⟨a,List.mem_cons_of_mem _ h,r⟩

theorem noPaid_copy {p q : Pat} (V : Valid p) (H : NoPaid p) (e : copied p=some q) :
    NoPaid q := by
  unfold copied at e
  split at e
  · contradiction
  cases z : p.getLast? with
  | none => simp [z] at e
  | some t =>
    obtain ⟨x,l⟩ := t
    simp only [z] at e
    obtain ⟨_,T⟩ := valid_row_mem V (List.mem_of_getLast? z)
    unfold copiedWith at e
    split at e
    · contradiction
    · rename_i bound
      obtain ⟨C,rc,eQ⟩ := Option.map_eq_some_iff.mp e
      subst q
      intro r m
      rcases List.mem_append.mp m with pre|m
      · exact H r ((List.dropLast_prefix p).sublist.subset pre)
      · obtain ⟨a,src,z⟩ := optMap_has_source rc m
        have aP : a∈p := List.mem_of_mem_drop (List.mem_of_mem_take src)
        obtain ⟨b,e,eq⟩ := Option.map_eq_some_iff.mp z
        subst r
        exact ap_noPaid T.increasing (valid_row_mem V aP).choose_spec.increasing T.step_pos
          T.step_fits (H a aP) e

theorem noPaid_affine {p q : Pat} {a : ℕ} (V : Valid p) (H : NoPaid p)
    (lo : 0<a) (fit : a≤p.length) (e : Estep a p=some q) : NoPaid q := by
  have eq := affine_Estep V lo fit
  rw [e] at eq
  obtain rfl := Option.some.inj eq
  intro r m
  rcases List.mem_append.mp m with h|h
  · exact H _ h
  · obtain ⟨r,z,rfl⟩ := List.mem_map.mp h
    have z' : r∈p := List.mem_of_mem_drop z
    exact map_noPaid (fun x=>by simp [sh]; split <;> omega)
      (valid_row_mem V z').choose_spec.increasing (H r z')

theorem noPaid_eiter {a : ℕ} (lo : 0<a) : ∀ {n p q}, Valid p → NoPaid p →
    a≤p.length → Eiter a n p=some q → NoPaid q := by
  intro n
  induction n with
  | zero => intro p q _ H _ e; exact (Option.some.inj e) ▸ H
  | succ n ih =>
    intro p q V H fit e
    obtain ⟨r,step,e'⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨u,es,Vu,L⟩ := estep_total V lo fit
    obtain rfl := Option.some.inj (step.symm.trans es)
    exact ih Vu (noPaid_affine V H lo fit step) (by omega) e'

theorem noPaid_E {p q : Pat} {n : ℕ} (V : Valid p) (H : NoPaid p)
    (tag : Raw.case p=.limit) (e : E p n=some q) : NoPaid q := by
  obtain ⟨r,z,lo,fit⟩ := limit_terminal V tag
  have size : 2<p.length := case_nonzero_size V (by rw [tag];decide)
  have h : Eiter (fromEnd r.1 3) n p.dropLast=some q := by simpa [E,z] using e
  exact noPaid_eiter lo (V.dropLast size) (H.prefix (List.dropLast_prefix _)) fit h


open RawSpineCompletion RawCompletionNormal

theorem noPaid_comp {p : Pat} (V : Valid p) (H : NoPaid p) {i : ℕ} {T : List ℕ}
    (A : ∀ r, p[i-1]?=some r → suitable r.1=true) : NoPaid (comp p i T) := by
  unfold comp
  dsimp only
  split
  · exact H
  · split
    · exact H
    · rename_i s l eq
      have awake := A (s,l) eq
      obtain ⟨_,row⟩ := valid_row_mem V (List.mem_of_getElem? eq)
      have lfit := row.step_fits
      change l+2≤s.length at lfit
      have wide : 5≤s.length := by
        unfold suitable at awake
        have w := Bool.and_eq_true_iff.mp awake
        have gt : 3<s.length := of_decide_eq_true w.1
        have odd : s.length%2=1 := of_decide_eq_true w.2
        omega
      have nLen : (s.take l).length + (s.drop l).dropLast.length ≥ s.length-1 := by
        simp [List.length_take,List.length_dropLast,List.length_drop]; omega
      intro z zM
      simp only [List.mem_append] at zM
      rcases zM with ((pre|mid)|last)|tail
      · exact H z (List.mem_of_mem_take pre)
      · obtain ⟨k,kM,rfl⟩ := List.mem_map.mp mid
        have hk := List.mem_range.mp kM
        intro b
        have bL := b.2.1
        simp only [List.length_append,List.length_take,List.length_range',List.length_insertionSort] at bL
        have SL : min l s.length = l := min_eq_left (by omega)
        have TL : min (k+1) T.length = k+1 := min_eq_left (by simpa using Nat.succ_le_of_lt hk)
        rw [SL,TL] at bL
        simp only [List.length_dropLast,List.length_drop] at bL
        simp only [List.length_insertionSort] at hk
        omega
      · obtain rfl := List.mem_singleton.mp last
        intro b
        have bL := b.2.1
        simp only [List.length_append,List.length_range',List.length_insertionSort,List.length_take,List.length_dropLast,List.length_drop,min_eq_left (show l≤s.length by omega)] at bL
        simp only [List.length_insertionSort] at *
        omega
      · obtain ⟨r,m,rfl⟩ := List.mem_map.mp tail
        have src := List.mem_of_mem_drop m
        exact map_noPaid (fun x=>by split <;> omega) (valid_row_mem V src).choose_spec.increasing (H _ src)

theorem noPaid_fullcomp {p : Pat} (V : Valid p) (H : NoPaid p) {j : ℕ}
    (awake : suitable (p.getD j ([],0)).1=true) : NoPaid (fullcomp p (j+1)) := by
  unfold fullcomp
  rw [Nat.add_sub_cancel]
  cases e : p[j]? with
  | none => exact H
  | some r =>
    apply noPaid_comp V H
    intro s es
    rw [Nat.add_sub_cancel,e] at es
    obtain rfl := Option.some.inj es
    have jv : j<p.length := (List.getElem?_eq_some_iff.mp e).1
    rw [List.getD_eq_getElem _ _ jv] at awake
    exact ((List.getElem?_eq_some_iff.mp e).2) ▸ awake

theorem noPaid_schedule (c : Pat) : ∀ k {p : Pat}, Valid p → NoPaid p →
    k≤p.length → c.take k=p.take k →
    NoPaid ((schedule c k).foldl (fun x j=>fullcomp x (j+1)) p) := by
  intro k
  induction k with
  | zero => intro p _ H _ _; simpa [schedule] using H
  | succ k ih =>
    intro p V H bound pref
    have fit : k<p.length := by omega
    have loc := lookup_same pref (Nat.lt_succ_self k)
    have atK : c.getD k ([],0)=p[k] := by
      rw [List.getD_eq_getElem?_getD,loc,List.getElem?_eq_getElem fit]
      rfl
    rw [schedule_succ,atK]
    by_cases awake : suitable p[k].1=true
    · simp only [awake,if_true,List.singleton_append,List.foldl_cons]
      obtain ⟨w,prior,len⟩ := fullcomp_post V fit awake
      have h : suitable (p.getD k ([],0)).1=true := by rw [List.getD_eq_getElem _ _ fit]; exact awake
      have cut : p.take k=(fullcomp p (k+1)).take k := by
        have keep := fullcomp_keeps_before p k
        simpa only [List.take_take,min_self] using prefix_take (k:=k) keep (by simp [List.length_take,fit.le])
      exact ih w (noPaid_fullcomp V H h) (fit.le.trans len)
        ((take_eq pref (Nat.le_succ _)).trans cut)
    · simp only [awake,if_false,List.nil_append]
      exact ih V H fit.le (take_eq pref (Nat.le_succ _))

theorem noPaid_M {p q : Pat} (V : Valid p) (H : NoPaid p) (e : M p=some q) :
    NoPaid q := by
  unfold M at e
  obtain ⟨c,k,rfl⟩ := Option.map_eq_some_iff.mp e
  exact noPaid_schedule c c.length (copied_valid V k) (noPaid_copy V H k) le_rfl rfl

theorem noPaid_succ_absurd {p : Pat} (H : NoPaid p) (V : Valid p)
    (c : Raw.case p=.successor) : False := by
  have big : 2<p.length := case_nonzero_size V (by rw [c];decide)
  obtain ⟨r,last⟩ : ∃ r,p.getLast?=some r := ⟨_,List.getLast?_eq_getLast_of_ne_nil
    (by intro z; simp [z] at big)⟩
  have rm := List.mem_of_getLast? last
  obtain ⟨_,R⟩ := valid_row_mem V rm
  have k : kind p = .successor := by
    unfold Raw.case at c
    rw [if_neg (by omega)] at c
    split at c
    · contradiction
    · exact c
  obtain ⟨r,l⟩ := r
  simp only [kind,if_neg (show p.length≠2 by omega),last] at k
  split at k
  · contradiction
  split at k
  · rename_i W
    have eq : l=2 := by
      have w := R.step
      change StepAllowed r.length l at w
      rcases w with h|h|h <;> omega
    exact H _ rm ⟨W.1,W.2,eq⟩
  · contradiction

theorem noPaid_rank_zero {P : Pat} {a : Ordinal.{0}}
    (rank : HasRankRaw P a) (V : Valid P) (H : NoPaid P) : a=0 := by
  induction rank with
  | zero _ => rfl
  | @del p a t h ih =>
    have e : rawStep p 0=some p.dropLast := by simp [rawStep,t]
    exact ih (raw_call_valid V e) (H.prefix (List.dropLast_prefix _))
  | succ t h ih => exact (noPaid_succ_absurd H V t).elim
  | @trans p q a t m h ih =>
    have e : rawStep p 0=some q := by simp [rawStep,t,m]
    exact ih (raw_call_valid V e) (noPaid_M V H m)
  | @lim p f qs t e h ih =>
    have z (i : ℕ) : f i=0 := by
      have m : rawStep p i=some (qs i) := by simpa [rawStep,t] using e i
      exact ih i (raw_call_valid V m) (noPaid_E V H t (e i))
    simp [z]

open Gain2StrictPrefix

theorem paid_prefix_kind {P : Pat} (v : Valid P) {i : ℕ} (fit : i<P.length)
    (paid : PaidShape P[i]) : kind (P.take (i+1))=.successor := by
  have i2 : (2 : ℕ) ≤ i := by
    by_contra! tiny
    interval_cases i
    · have e := v.starts.getElem (i:=0) (by decide)
      exact (by decide : ¬ PaidShape (([0,1,2],1) : Row×ℕ)) ((congrArg PaidShape e.symm).mp paid)
    · have e := v.starts.getElem (i:=1) (by decide)
      exact (by decide : ¬ PaidShape (([0,1,2,3],1) : Row×ℕ)) ((congrArg PaidShape e.symm).mp paid)
  have L : (P.take (i+1)).length=i+1 := List.length_take_of_le (by omega)
  have last : (P.take (i+1)).getLast?=some P[i] := by
    have ne : P.take (i+1)≠[] := by intro h; simp [h] at L
    rw [List.getLast?_eq_getLast_of_ne_nil ne,List.getLast_eq_getElem]
    simp [L,List.getElem_take]
  obtain ⟨u,w,sf⟩ := five_shape paid.1 paid.2.1
  have e : P[i]=([0,1,2,u,w],2) := Prod.ext sf paid.2.2
  simp [kind,L,show i+1≠2 by omega,last,e]

theorem rank_zero_iff_noPaid {P : Pat} {a : Ordinal.{0}} (v : Valid P) (st : Stable P)
    (rank : HasRankRaw P a) : a=0 ↔ NoPaid P := by
  refine ⟨?_,noPaid_rank_zero rank v⟩
  intro az r m paid
  obtain ⟨i,fit,eq⟩ := List.getElem_of_mem m
  have row := v.rows i fit
  have paid' : PaidShape P[i] := eq ▸ paid
  let Q := P.take (i+1)
  have kindQ := paid_prefix_kind v fit paid'
  have qlen : Q.length=i+1 := List.length_take_of_le (by omega)
  have qnon : Q.length≠2 := by intro h; simp [kind,Q,h] at kindQ
  have kmin : (2 : ℕ) ≤ i+1 := by
    by_contra! h
    have iz : i=0 := by omega
    subst i
    have z := v.starts.getElem (i:=0) (by decide)
    exact (by decide : ¬ PaidShape (([0,1,2],1) : Row×ℕ)) ((congrArg PaidShape z.symm).mp paid')
  have pre : Q<+:P := List.take_prefix _ _
  have bQ : base<+:Q := by
    rw [show base=P.take 2 by
      symm; simpa [base] using (prefix_take v.starts (k:=2) (by decide)).symm]
    have h := List.take_prefix 2 Q
    simpa [Q,List.take_take,min_eq_left kmin] using h
  have vQ := v.prefix bQ pre
  have tag : Raw.case Q=.successor := (case_eq_kind vQ (.inl kindQ)).trans kindQ
  obtain ⟨b,le,h⟩ := prefix_rank_le v st rank pre (by omega : (2 : ℕ) ≤ Q.length)
  have bpos : 0<b := by
    cases h with
    | succ _ _ => exact zero_le.trans_lt (lt_add_one _)
    | zero z | del z _ | trans z _ _ | lim _ _ z _ _ => rw [tag] at z; cases z
  exact (not_lt_of_ge (az ▸ le)) bpos

def hasPaid (P : Pat) : Bool := P.any (fun r=>decide (PaidShape r))

theorem rank_zero_iff_hasPaid_false {P : Pat} {a : Ordinal.{0}} (v : Valid P) (st : Stable P)
    (rank : HasRankRaw P a) : a=0 ↔ hasPaid P=false := by
  rw [rank_zero_iff_noPaid v st rank]
  simp [hasPaid,NoPaid,List.any_eq_false]

#print axioms rank_zero_iff_hasPaid_false
#print axioms noPaid_M
#print axioms noPaid_rank_zero
#print axioms noPaid_copy
#print axioms noPaid_E
end LogicUnity.CrossRepo.DotConeDescent

