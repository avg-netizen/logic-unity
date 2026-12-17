import LogicUnity.CrossRepo.Wilken2021W88SuccessorRootAssignment
import LogicUnity.CrossRepo.Wilken2021W24Case42

namespace LogicUnity.CrossRepo.Wilken2021W89PrincipalGridRecognition
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
noncomputable section

def singleRow (s : List O) (h : s≠[]) : IndexChain :=
  ⟨[s],by simp,by simpa using h⟩

private theorem eps_end {a : O} (e : IsEps a) : tEnd a=a :=
  tEnd_of_principal (epsP₁₉ e).1 (epsP₁₉ e).2

private theorem root_index {l : O} {m : ℕ} (h : m≠0) :
    ∃ k, (l+(m:O))=l+(k:O)+1 := by
  cases m with
  | zero => contradiction
  | succ k => exact ⟨k,by rw [Nat.cast_succ,← add_assoc]⟩

private theorem root_members {l : O} {m : ℕ} :
    ∀ a∈segPrefix l m, IsEps a ∧ a≤upsilon (l+(m:O)) ∧ upsilon l<a := by
  induction m with
  | zero => simp [segPrefix]
  | succ m ih =>
    intro a ha
    simp only [segPrefix,List.mem_append,List.mem_singleton] at ha
    rw [Nat.cast_succ,← add_assoc]
    rcases ha with h|rfl
    · obtain ⟨e,le,lt⟩ := ih _ h
      exact ⟨e,le.trans (upsilon_strictMono (lt_add_one _)).le,lt⟩
    · exact ⟨upsilon_succ_eps _,le_rfl,upsilon_strictMono (le_self_add.trans_lt (lt_add_one _))⟩

private theorem root_chain (l : O) (m : ℕ) :
    (segPrefix l m).Pairwise (· < ·) ∧ (segPrefix l m).IsChain NuEdge := by
  induction m with
  | zero => simp [segPrefix]
  | succ m ih =>
    rw [segPrefix]
    refine ⟨List.pairwise_append.2 ⟨ih.1,by simp,?_⟩,ih.2.append (by simp) ?_⟩
    · intro a ha b hb
      simp at hb
      rw [hb]
      exact (root_members _ ha).2.1.trans_lt (upsilon_strictMono (lt_add_one _))
    · intro a ha b hb
      simp at hb
      subst b
      cases m with
      | zero => simp [segPrefix] at ha
      | succ k =>
        rw [segPrefix,List.getLast?_concat] at ha
        have ea := Option.some.inj (Option.mem_def.1 ha)
        subst a
        have E := upsilon_succ_eps (l+(k:O))
        rw [NuEdge,eps_end E,segmentMu_endpoint]
        exact ⟨E,by simp [Nat.cast_succ,add_assoc]⟩

private theorem interior_chain {l : O} {m : ℕ} (L : l=0 ∨ IsSuccLimit l)
    {s : List O} {a : O} (h : RefEnd (max (upsilon (l+(m:O))) 1) s a) :
    s.Pairwise (· < ·) ∧ s.IsChain NuEdge := by
  induction h with
  | first => simp
  | @step s a b h ab be bi bm ih =>
    refine ⟨List.pairwise_append.2 ⟨ih.1,by simp,?_⟩,ih.2.append (by simp) ?_⟩
    · intro x hx y hy
      have e : x≤a := by
        obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.1 h.facts.1
        rcases List.mem_append.1 hx with hm|hm
        · exact ((List.pairwise_append.1 ih.1).2.2 x hm a (by simp)).le
        · exact (List.mem_singleton.1 hm).le
      have e' : y=b := by simpa using hy
      exact e.trans_lt (ab.trans_eq e'.symm)
    · intro x hx y hy
      rw [h.facts.1] at hx
      have ea : a=x := Option.some.inj (Option.mem_def.1 hx)
      have eb : b=y := by simpa using hy
      subst x
      subst y
      rw [NuEdge,eps_end h.facts.2.2.1,segmentMu_interior L h.facts.2.1 h.facts.2.2.2.1]
      exact ⟨h.facts.2.2.1,bm⟩

private theorem anchored_chain {l a : O} {r : List O} (L : l=0 ∨ IsSuccLimit l)
    (h : LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension.Anchored l r a) :
    r.Pairwise (· < ·) ∧ r.IsChain NuEdge ∧ ∀ x∈r, IsEps x := by
  cases h with
  | root m => exact ⟨(root_chain l m).1,(root_chain l m).2,fun x hx => (root_members x hx).1⟩
  | @inner m s a R =>
    have I := interior_chain L R
    have P := root_chain l m
    refine ⟨List.pairwise_append.2 ⟨P.1,I.1,?_⟩,P.2.append I.2 ?_,?_⟩
    · intro x hx y hy
      exact ((root_members x hx).2.1.trans (le_max_left _ _)).trans_lt (R.facts.2.2.2.2 y hy).1
    · intro x hx y hy
      cases m with
      | zero => simp [segPrefix] at hx
      | succ k =>
        rw [segPrefix,List.getLast?_concat] at hx
        have e : upsilon (l+(k:O)+1)=x := Option.some.inj (Option.mem_def.1 hx)
        subst x
        have ym : y∈s := List.mem_of_mem_head? hy
        have E := upsilon_succ_eps (l+(k:O))
        have Y := (R.facts.2.2.2.2 y ym).2
        rw [NuEdge,eps_end E,segmentMu_endpoint]
        refine ⟨E,?_⟩
        rw [Nat.cast_succ,← add_assoc,← upsilon_add_one] at Y
        exact Y.le
    · intro x hx
      rcases List.mem_append.1 hx with hm|ht
      · exact (root_members x hm).1
      · exact R.all_eps x ht

open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored anchored_last anchored_rs)

theorem reference_anchor {l : O} {r : List O} (h : IsLamRS l r) :
    ∃ a, Anchored l r a := by
  obtain ⟨L,m,s,rfl,h⟩ := h
  rcases h with rfl|⟨a,R⟩
  · simp only [List.append_nil]
    exact ⟨_,.root m⟩
  · exact ⟨a,.inner m R⟩

private theorem seg_take {l : O} {m k : ℕ} (h : k ≤ m) :
    (segPrefix l m).take k=segPrefix l k := by
  induction m with
  | zero =>
    have e : k=0 := by omega
    simp [e,segPrefix]
  | succ m ih =>
    by_cases e : k=m+1
    · subst k
      exact List.take_of_length_le (by rw [LogicUnity.CrossRepo.Wilken2021.segPrefix_length])
    · rw [segPrefix,List.take_append_of_le_length (by rw [LogicUnity.CrossRepo.Wilken2021.segPrefix_length]; omega)]
      exact ih (by omega)

theorem take_refs {l : O} {r : List O} (h : IsLamRS l r) (n : ℕ) : IsLamRS l (r.take n) := by
  obtain ⟨L,m,s,rfl,h⟩ := h
  by_cases fit : n ≤ m
  · rw [List.take_append_of_le_length (by rwa [LogicUnity.CrossRepo.Wilken2021.segPrefix_length]),seg_take fit]
    exact ⟨L,n,[],by simp,.inl rfl⟩
  · rw [List.take_append,LogicUnity.CrossRepo.Wilken2021.segPrefix_length,
      List.take_of_length_le (by rw [LogicUnity.CrossRepo.Wilken2021.segPrefix_length]; omega)]
    refine ⟨L,m,s.take (n-m),rfl,?_⟩
    rcases h with rfl|⟨a,R⟩
    · simp
    · by_cases H : s.take (n-m)=[]
      · exact .inl H
      · exact .inr (R.prefix _ (s.drop (n-m)) (List.take_append_drop _ _).symm H)

theorem tracking_prefix_ts {l : O} {r : List O} (h : IsLamTS l r) {n : ℕ}
    (p : 0 < n) (q : n ≤ r.length) : IsLamTS l (r.take n) := by
  by_cases e : n=r.length
  · simpa [e] using h
  obtain ⟨L,b,bp,H⟩ := h
  rcases H with ⟨rfl,_,_⟩ | ⟨s,a,rfl,rs,_,_⟩
  · simp at q e; omega
  · have N : n ≤ (s++[a]).length := by simp at e q ⊢; omega
    have E : s++[a,b]=(s++[a])++[b] := by simp [List.append_assoc]
    rw [E,List.take_append_of_le_length N]
    apply lamRS_to_TS _ (List.ne_nil_of_length_pos (by simp [List.length_take,p]))
    exact take_refs rs n

private theorem first_reference {l : O} {r : List O} (h : IsLamRS l r) (ne : r≠[]) :
    max (upsilon l) 1 < headVal r ∧ headVal r ≤ upsilon (l+1) := by
  obtain ⟨L,m,s,rfl,h⟩ := h
  cases m with
  | zero =>
    rcases h with rfl|⟨a,R⟩
    · exact (ne rfl).elim
    · cases s with
      | nil => exact (R.ne_nil rfl).elim
      | cons a s =>
        obtain ⟨lo,hi⟩ := R.facts.2.2.2.2 a (by simp)
        simp only [Nat.cast_zero,add_zero] at lo hi
        exact ⟨lo,(hi.trans_eq (upsilon_add_one _).symm).le⟩
  | succ m =>
    have E : (segPrefix l m.succ).head?=some (upsilon (l+1)) := by
      clear h ne
      induction m with
      | zero => simp [segPrefix]
      | succ n ih => rw [segPrefix,List.head?_append,ih]; rfl
    have F : headVal (segPrefix l (m+1)++s)=upsilon (l+1) := by simp [headVal,List.head?_append,E]
    rw [F]
    exact ⟨max_lt (upsilon_strictMono (lt_add_one l)) (one_lt_of_eps (upsilon_succ_eps l)),le_rfl⟩

theorem ts_row_geometry {l : O} {r : List O} (h : IsLamTS l r) :
    (∀ a∈r, IsAddPrincipal a) ∧ NuRegularRows [r] ∧
      upsilon l ≤ headVal r ∧ headVal r ≤ upsilon (l+1) ∧
      (1 < r.length → max (upsilon l) 1 < headVal r) := by
  obtain ⟨L,b,bp,H⟩ := h
  rcases H with ⟨rfl,lo,hi⟩ | ⟨s,a,rfl,rs,b1,bm⟩
  · simp [bp,NuRegularRows,headVal,lo,hi]
  · obtain ⟨x,ax⟩ := reference_anchor rs
    have xa : x=a := Option.some.inj ((anchored_last ax (by simp)).symm.trans List.getLast?_concat)
    subst x
    obtain ⟨pw,ch,mem⟩ := anchored_chain L ax
    have H : (s++[a]++[b]).IsChain NuEdge := ch.append (by simp) (by
      intro x hx y hy
      rw [List.getLast?_concat] at hx
      have ex : a=x := Option.some.inj (Option.mem_def.1 hx)
      have ey : b=y := by simpa using hy
      subst x
      subst y
      have E := mem a (by simp)
      rw [NuEdge,eps_end E]
      exact ⟨E,bm⟩)
    have P : ∀ x∈s++[a]++[b], IsAddPrincipal x := by
      intro x hx
      rcases List.mem_append.1 hx with xh|xh
      · exact epsP₁₉ (mem x xh)
      · exact (List.mem_singleton.1 xh).symm ▸ bp
    have pw' : (s++[a]).Pairwise (fun x y => tEnd x < tEnd y) :=
      List.pairwise_iff_getElem.2 fun i j hi hj ij =>
        by simpa [eps_end (mem _ (List.getElem_mem hi)),eps_end (mem _ (List.getElem_mem hj))] using
          List.pairwise_iff_getElem.1 pw i j hi hj ij
    have ⟨a1,a2⟩ := first_reference rs (by simp)
    have eq : headVal (s++[a]++[b])=headVal (s++[a]) := by cases s <;> rfl
    rw [show s++[a,b]=(s++[a])++[b] by simp [List.append_assoc]]
    refine ⟨P,?_,?_,?_,?_⟩
    · simpa [NuRegularRows] using And.intro pw' H
    · rw [eq]; exact (le_max_left _ _).trans a1.le
    · exact eq.trans_le a2
    · exact fun _ => eq.symm ▸ a1

private theorem max_eq_add_root (l : O) : max (upsilon l) 1=1+upsilon l := by
  by_cases h : l=0
  · simp [h,upsilon_zero]
  · have E := upsilon_eps l h
    have A := (epsP₁₉ E).1.add_eq_right (one_lt_of_eps E)
    rw [max_eq_left (one_lt_of_eps E).le,A]

theorem row_initial_limit {l : O} {s : List O} (h : IsLamTS l s) :
    (initialSegment [s]).1=l := by
  obtain ⟨_,_,lo,hi,_⟩ := ts_row_geometry h
  change (upsilonSeg (headVal s)).1=l
  rcases hi.eq_or_lt with eq|lt
  · rw [eq,upsilonSeg_unique (m := 1) h.1 (by simp)
      (by simpa [add_assoc] using upsilon_strictMono (lt_add_one (l+1)))]
  · rw [upsilonSeg_unique (m := 0) h.1 (by simpa using lo) (by simpa using lt)]

theorem row_no_marks {l : O} {s : List O} (h : IsLamTS l s) :
    signature [s]=[] := by
  obtain ⟨P,_,lo,_,_⟩ := ts_row_geometry h
  have E : headVal (s.map tEnd)=headVal s := by
    cases s with
    | nil => rfl
    | cons a r => exact tEnd_of_principal (P a (by simp)).1 (P a (by simp)).2
  unfold signature
  rw [row_initial_limit h]
  simp [assoc,scan,E,lo.not_gt]

theorem ts_row_regular {l : O} {s : List O} (h : IsLamTS l s) (ne : s≠[]) :
    KappaNuUpsilon (singleRow s ne) := by
  obtain ⟨P,N,lo,hi,strict⟩ := ts_row_geometry h
  have ll := row_initial_limit h
  refine ⟨N,?_,?_,?_⟩
  · unfold Segmented
    change upsilon (initialSegment [s]).1 ≤ headVal s ∧
      headVal s ≤ upsilon ((initialSegment [s]).1+1) ∧
      (headVal s=upsilon (initialSegment [s]).1 → ∃ y, [s]=[[y]]) ∧ _
    rw [ll]
    refine ⟨lo,hi,?_,?_,?_,?_⟩
    · intro eq
      cases s with
      | nil => contradiction
      | cons a t =>
        cases t with
        | nil => exact ⟨a,rfl⟩
        | cons b t =>
          exact ((strict (by simp)).not_ge (eq.trans_le (le_max_left _ _))).elim
    · exact .inr (by simpa [singleRow] using fun x hx => (P x hx).2)
    · simp [headSegments,singleRow]
    · simp [headSegments,assoc,singleRow]
  · intro i il iu w
    change i ≤ 1 at iu
    have e : i=1 := by omega
    subst i
    have no : ¬ (candidates [s] 1).Nonempty := by
      rintro ⟨u,hu⟩
      obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1 (show toLex (ofLex u)∈candidates [s] 1 from hu)
      omega
    change (unit [s] 1).value < endpoint [s] 1 1
    have F : endpoint [s] 1 1=tEnd (headVal s) := by cases s <;> rfl
    rw [F]
    rw [unit_virtual no]
    have E : tEnd (headVal s)=headVal s := by
      cases s with
      | nil => contradiction
      | cons a r => exact tEnd_of_principal (P a (by simp)).1 (P a (by simp)).2
    rw [E]
    have U : (fallback [s] 1).value=1+upsilon l := by simp [fallback,row_no_marks h,ll]
    rw [U,← max_eq_add_root]
    exact strict w
  · intro i lo hi
    change i < 1 at hi
    omega

private theorem proper_single {s : List O} {q : Grid} (e : ProperPrefix q [s]) :
    ∃ j, 0 < j ∧ j < s.length ∧ q=[s.take j] := by
  obtain ⟨⟨i,j⟩,p,eq,ne⟩ := e
  have i0 : i=0 := by
    by_contra hi
    have E : ([s] : Grid)[i]?=none := List.getElem?_eq_none (by simp; omega)
    simp [Wilken2021W48IndexSegmentation.dom,entryAt,E] at p
  subst i
  have qj : j < s.length := by
    by_contra! jh
    have E : s[j]?=none := List.getElem?_eq_none jh
    change (s[j]?).isSome=true at p
    rw [E] at p
    contradiction
  change q=[s.take (j+1)] at eq
  have jt : j+1 < s.length := by
    by_contra! e
    exact ne (eq.trans (congrArg (fun x => [x]) (List.take_of_length_le e)))
  exact ⟨j+1,by omega,jt,eq⟩

theorem principal_tracking {l : O} {s : List O} (h : IsLamTS l s) (ne : s≠[]) :
    Tracking (singleRow s ne) := by
  have aux : ∀ n, ∀ s : List O, s.length=n → ∀ (ne : s≠[]), IsLamTS l s → Tracking (singleRow s ne) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s len ne hs
      refine .intro _ (ts_row_regular hs ne) ?_ ?_
      · intro q eq
        obtain ⟨j,jp,jl,qr⟩ := proper_single eq
        have nt : (s.take j)≠[] := List.ne_nil_of_length_pos (by simp [List.length_take]; omega)
        have et : q=singleRow (s.take j) nt := by cases q; simpa [singleRow] using qr
        have Tr := ih (s.take j).length (by rw [List.length_take]; omega) (s.take j) rfl nt
          (tracking_prefix_ts hs jp jl.le)
        exact et.symm ▸ Tr
      · intro w p H
        obtain ⟨a,b,_,hb,_⟩ := H.1.1
        change s.length=1 at w
        have E : entryAt [s] p.1 (p.2+1)=none := by
          cases n : p.1 with
          | zero =>
            change s[p.2+1]?=none
            exact List.getElem?_eq_none (by omega)
          | succ i => simp [entryAt]
        change entryAt [s] p.1 (p.2+1)=some b at hb
        rw [E] at hb
        contradiction
  exact aux _ s rfl ne h

end
end LogicUnity.CrossRepo.Wilken2021W89PrincipalGridRecognition
open LogicUnity.CrossRepo.Wilken2021W89PrincipalGridRecognition
#print axioms take_refs
#print axioms tracking_prefix_ts
#print axioms ts_row_regular
#print axioms principal_tracking
