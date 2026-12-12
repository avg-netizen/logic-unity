import LogicUnity.CrossRepo.WideWarmPortArchive

/-! A long copy with a nonzero head. Entries below that head
are fixed; named entries in it are relocated by their index. -/
namespace LogicUnity.CrossRepo.WideWarmPortTall

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideCompletionRibbon

def head (u v q₀ : ℕ) (w : List ℕ) : Row := [u,v,q₀]++w

def step (w : List ℕ) : ℕ := w.length+3

def tall (u v q₀ : ℕ) (w : List ℕ) (a c pad : ℕ) : Row :=
  (head u v q₀ w++[a])++List.range' c (step w-pad)

theorem head_length (u v q₀ : ℕ) (w : List ℕ) : (head u v q₀ w).length=step w := by simp [head,step]

theorem tall_length (u v q₀ : ℕ) (w : List ℕ) (a c pad : ℕ) :
    (tall u v q₀ w a c pad).length=step w+1+(step w-pad) := by simp [tall,head_length]; omega

theorem tall_ordered {u v q₀ : ℕ} {w : List ℕ} {a c pad : ℕ}
    (uv : u<v) (vq : v<q₀) (old : w.Pairwise (·<·)) (lo : ∀ x∈w,q₀<x)
    (hi : ∀ x∈w,x<a) (al : q₀<a) (ac : a<c) :
    (tall u v q₀ w a c pad).Pairwise (·<·) := by
  have hordered : (head u v q₀ w).Pairwise (·<·) := by
    rw [head,List.pairwise_append]
    refine ⟨by simp [uv,vq,show u<q₀ by omega],old,?_⟩
    intro x hx y hy
    have := lo y hy
    simp at hx
    omega
  have olda : ∀ x∈head u v q₀ w,x<a := by
    intro x hx
    rcases List.mem_append.mp hx with base|mem
    · simp at base
      omega
    · exact hi _ mem
  rw [tall,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨hordered,by simp,?_⟩,List.pairwise_lt_range',?_⟩
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact olda _ hx
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hy
    rcases List.mem_append.mp hx with pre|last
    · have := olda _ pre
      omega
    · rw [List.mem_singleton.mp last]
      omega

theorem at_own (u v q₀ : ℕ) (w : List ℕ) (a c pad : ℕ) (small : pad≤1) :
    fromEnd (tall u v q₀ w a c pad) 2=c+(step w-pad-2) := by
  have len := tall_length u v q₀ w a c pad
  have pre : (head u v q₀ w++[a]).length=step w+1 := by simp [head_length]
  have big : 3≤step w := by simp [step]
  unfold fromEnd
  rw [len,tall,List.getD_append_right _ _ _ _ (by omega),
    show (step w+1+(step w-pad)-2)-(head u v q₀ w++[a]).length=step w-pad-2 by omega]
  have lt : step w-pad-2<(List.range' c (step w-pad)).length := by simp; omega
  rw [List.getD_eq_getElem _ _ lt,List.getElem_range']
  simp

theorem at_read_start (u v q₀ : ℕ) (w : List ℕ) (a c pad : ℕ) (small : pad≤1) :
    fromEnd (tall u v q₀ w a c pad) (step w+2)=(head u v q₀ w).getD (step w-1-pad) 0 := by
  have len := tall_length u v q₀ w a c pad
  have big : 3≤step w := by simp [step]
  unfold fromEnd
  rw [len,show step w+1+(step w-pad)-(step w+2)=step w-1-pad by omega]
  unfold tall
  rw [List.append_assoc,List.getD_append _ _ _ _ (by rw [head_length]; omega)]

theorem at_read_stop (u v q₀ : ℕ) (w : List ℕ) (a c pad : ℕ) (small : pad≤1) :
    fromEnd (tall u v q₀ w a c pad) (step w+1)=(head u v q₀ w++[a]).getD (step w-pad) 0 := by
  have len := tall_length u v q₀ w a c pad
  have pre : (head u v q₀ w++[a]).length=step w+1 := by simp [head_length]
  unfold fromEnd
  rw [len,show step w+1+(step w-pad)-(step w+1)=step w-pad by omega]
  unfold tall
  rw [List.getD_append _ _ _ _ (by omega)]

theorem odd_read_cuts (u v q₀ : ℕ) (w : List ℕ) (p a c : ℕ) :
    fromEnd (tall u v q₀ (w++[p]) a c 0) (step (w++[p])+2)=p ∧
    fromEnd (tall u v q₀ (w++[p]) a c 0) (step (w++[p])+1)=a := by
  rw [at_read_start _ _ _ _ _ _ _ (by decide),at_read_stop _ _ _ _ _ _ _ (by decide)]
  have E : step (w++[p])=step w+1 := by simp [step]
  constructor
  · rw [E,show step w+1-1-0=step w by omega]
    have h : head u v q₀ (w++[p])=head u v q₀ w++[p] := by simp [head]
    rw [h,←head_length u v q₀ w]
    simp
  · rw [Nat.sub_zero,←head_length u v q₀ (w++[p])]
    simp

theorem even_read_cuts (u v q₀ : ℕ) (w : List ℕ) (p q a c : ℕ) :
    fromEnd (tall u v q₀ (w++[p,q]) a c 1) (step (w++[p,q])+2)=p ∧
    fromEnd (tall u v q₀ (w++[p,q]) a c 1) (step (w++[p,q])+1)=q := by
  rw [at_read_start _ _ _ _ _ _ _ (by decide),at_read_stop _ _ _ _ _ _ _ (by decide)]
  have E : step (w++[p,q])=step w+2 := by simp [step]
  have h : head u v q₀ (w++[p,q])=head u v q₀ w++[p,q] := by simp [head]
  constructor
  · rw [E,show step w+2-1-1=step w by omega,h,←head_length u v q₀ w]
    simp
  · rw [E,show step w+2-1=step w+1 by omega,h,←head_length u v q₀ w]
    simp [List.append_assoc]

theorem tall_target_at {u v q₀ : ℕ} {w : List ℕ} {a c pad i : ℕ} (il : i≤step w-pad) :
    (tall u v q₀ w a c pad).getD (step w+i) 0=(if i=0 then a else c+i-1) := by
  by_cases iz : i=0
  · subst i
    simp only [Nat.add_zero,tall,List.append_assoc]
    rw [←head_length u v q₀ w]
    simp
  · have pre : (head u v q₀ w++[a]).length=step w+1 := by simp [head_length]
    unfold tall
    rw [List.getD_append_right _ _ _ _ (by omega),
      show step w+i-(head u v q₀ w++[a]).length=i-1 by omega]
    have lt : i-1<(List.range' c (step w-pad)).length := by simp; omega
    rw [List.getD_eq_getElem _ _ lt,List.getElem_range',if_neg iz]
    omega

def relocate (u v q₀ : ℕ) (w : List ℕ) (a c pad x : ℕ) : ℕ :=
  let t := tall u v q₀ w a c pad
  let cut := fromEnd t (step w+2)
  if x<u then x else if x<cut then
    let i := t.idxOf x
    if i=0 then a else c+i-1
  else fromEnd t 2+x-cut

theorem tall_entry {u v q₀ : ℕ} {w : List ℕ} {a c pad x : ℕ}
    (_small : pad≤1) (ordered : (tall u v q₀ w a c pad).Pairwise (·<·))
    (upper : x≤fromEnd (tall u v q₀ w a c pad) (step w+1))
    (named : u≤x → x<fromEnd (tall u v q₀ w a c pad) (step w+2) → x∈tall u v q₀ w a c pad) :
    apEntry (tall u v q₀ w a c pad) (step w) x=some (relocate u v q₀ w a c pad x) := by
  let t := tall u v q₀ w a c pad
  let low := fromEnd t (step w+2)
  let i := t.idxOf x
  have head0 : t.headD 0=u := rfl
  unfold apEntry relocate
  dsimp only
  rw [if_neg (not_lt.mpr upper),head0]
  by_cases pre : x<u
  · rw [if_pos pre,if_pos pre]
  rw [if_neg pre,if_neg pre]
  by_cases lt : x<low
  · have mem : x∈t := named (by omega) lt
    rw [if_pos lt,if_pos mem,if_pos lt]
    have ii : i<t.length := List.idxOf_lt_length_iff.mpr mem
    have iw : i≤step w-pad := by
      have ln : t.length=step w+1+(step w-pad) := tall_length _ _ _ _ _ _ _
      have step3 : 3≤step w := by simp [step]
      have irr : t.length-(step w+2)<t.length := by omega
      have e : low=t[t.length-(step w+2)] := by
        unfold low fromEnd
        rw [List.getD_eq_getElem _ _ irr]
      have ix : t[i]=x := List.getElem_idxOf ii
      by_contra bad
      have cmp : t[t.length-(step w+2)]<t[i] :=
        List.pairwise_iff_getElem.mp ordered _ _ irr ii (by omega)
      omega
    rw [show t.idxOf x+step w=step w+i by omega,tall_target_at iw]
  · rw [if_neg lt,if_neg lt]

/-- Indexed relabeling of a named head entry, before the two
read endpoints. This avoids re-deriving idxOf for each copy. -/
theorem relocate_head_at {u v q₀ : ℕ} {w : List ℕ} {a c pad i : ℕ} (small : pad≤1)
    (ordered : (tall u v q₀ w a c pad).Pairwise (·<·)) (before : i<step w-1-pad) :
    relocate u v q₀ w a c pad ((head u v q₀ w).getD i 0)=(if i=0 then a else c+i-1) := by
  let t := tall u v q₀ w a c pad
  let k := step w-1-pad
  let x := (head u v q₀ w).getD i 0
  have hlen : (head u v q₀ w).length=step w := head_length _ _ _ _
  have tlen := tall_length u v q₀ w a c pad
  have iH : i<(head u v q₀ w).length := by omega
  have kH : k<(head u v q₀ w).length := by dsimp [k]; omega
  have iT : i<t.length := by change i<(tall u v q₀ w a c pad).length; omega
  have kT : k<t.length := by change k<(tall u v q₀ w a c pad).length; omega
  have get (r : ℕ) (rH : r<(head u v q₀ w).length) (rT : r<t.length) :
      t[r]=(head u v q₀ w).getD r 0 := by
    rw [←List.getD_eq_getElem _ _ rT]
    dsimp only [t,tall]
    rw [List.append_assoc,List.getD_append _ _ _ _ rH]
  have n : t.Nodup := List.nodup_iff_pairwise_ne.mpr (ordered.imp fun h=>ne_of_lt h)
  have idx : t.idxOf x=i := by
    change t.idxOf ((head u v q₀ w).getD i 0)=i
    rw [←get i iH iT]
    exact n.idxOf_getElem i iT
  have before' : x<fromEnd t (step w+2) := by
    rw [at_read_start _ _ _ _ _ _ _ small]
    change (head u v q₀ w).getD i 0<(head u v q₀ w).getD k 0
    rw [←get i iH iT,←get k kH kT]
    exact List.pairwise_iff_getElem.mp ordered _ _ iT kT before
  have zeroH : 0<(head u v q₀ w).length := by simp [head_length,step]
  have zeroT : 0<t.length := by change 0<(tall u v q₀ w a c pad).length; omega
  have uge : u≤x := by
    by_cases z : i=0
    · dsimp only [x]
      rw [z]
      exact le_rfl
    · have ii := List.pairwise_iff_getElem.mp ordered 0 i zeroT iT (by omega)
      have H : (head u v q₀ w).getD 0 0=u := rfl
      calc
        u = t[0]'zeroT := H.symm.trans (get _ zeroH zeroT).symm
        _ ≤ t[i]'iT := ii.le
        _ = x := get _ iH iT
  change (if x<u then x else if x<fromEnd t (step w+2) then
    (if t.idxOf x=0 then a else c+t.idxOf x-1) else _)=_
  rw [if_neg (not_lt.mpr uge),if_pos before',idx]

open LogicUnity.CrossRepo.WideArchive
open LogicUnity.Lanes.AstraA6

def tallRequest (u v q₀ : ℕ) (w : List ℕ) (a c pad : ℕ) : Row×ℕ :=
  (tall u v q₀ w a c pad,step w)

theorem tall_slice_copied (Q : Pat) (S : Slice) (u v q₀ : ℕ) (w : List ℕ) (a c pad : ℕ)
    (small : pad≤1) (ordered : (tall u v q₀ w a c pad).Pairwise (·<·))
    (present : S.Present Q)
    (lo : S.start=fromEnd (tall u v q₀ w a c pad) (step w+2))
    (hi : S.stop=fromEnd (tall u v q₀ w a c pad) (step w+1))
    (size : Q.length≠1)
    (bounds : ∀ r∈S.rows,∀ x∈r.1, x≤S.stop ∧
      (u≤x → x<S.start → x∈tall u v q₀ w a c pad)) :
    copied (Q++[tallRequest u v q₀ w a c pad]) =
      some (Q++S.rows.map (mapRow (relocate u v q₀ w a c pad))) := by
  obtain ⟨P,D,pbeg,rfl⟩ := present
  have positive : 0<S.start := by omega
  have len : S.rows.length=fromEnd (tall u v q₀ w a c pad) (step w+1)-
      fromEnd (tall u v q₀ w a c pad) (step w+2) := by
    rw [←lo,←hi,Slice.stop]
    omega
  have map : optMap (fun r : Row×ℕ =>
        (ap r.1 (tall u v q₀ w a c pad) (step w)).map (fun u=>(u,r.2))) S.rows =
      some (S.rows.map (mapRow (relocate u v q₀ w a c pad))) := by
    apply optMap_eq_map
    intro r hr
    have E : ap r.1 (tall u v q₀ w a c pad) (step w) =
        some (r.1.map (relocate u v q₀ w a c pad)) := by
      apply ap_of_entries
      · rw [tall_length,←lo]
        have : 3≤step w := by simp [step]
        omega
      · intro x hx
        have b := bounds _ hr _ hx
        exact tall_entry small ordered (hi ▸ b.1) (fun xu lt=>b.2 xu (lo.symm ▸ lt))
    rw [E]
    rfl
  have n : step w+2≤(tall u v q₀ w a c pad).length := by
    rw [tall_length]
    have : 3≤step w := by simp [step]
    omega
  exact copied_block n (pbeg.trans lo) len
    (by simpa only [List.length_append] using size) map

theorem tall_slice_M (Q : Pat) (S : Slice) (u v q₀ : ℕ) (w : List ℕ) (a c pad : ℕ)
    (small : pad≤1) (ordered : (tall u v q₀ w a c pad).Pairwise (·<·))
    (present : S.Present Q)
    (lo : S.start=fromEnd (tall u v q₀ w a c pad) (step w+2))
    (hi : S.stop=fromEnd (tall u v q₀ w a c pad) (step w+1))
    (size : Q.length≠1)
    (bounds : ∀ r∈S.rows,∀ x∈r.1, x≤S.stop ∧
      (u≤x → x<S.start → x∈tall u v q₀ w a c pad))
    (st : Stable Q)
    (local' : ∀ r∈S.rows.map (mapRow (relocate u v q₀ w a c pad)),
      suitable r.1=true → Local (Q++S.rows.map (mapRow (relocate u v q₀ w a c pad))) r) :
    M (Q++[tallRequest u v q₀ w a c pad]) =
      some (Q++S.rows.map (mapRow (relocate u v q₀ w a c pad))) := by
  apply M_of_triv (tall_slice_copied Q S u v q₀ w a c pad small ordered present lo hi size bounds)
  intro r hr hs
  rcases List.mem_append.mp hr with old|new
  · exact st _ _ old hs
  · let A := Q++S.rows.map (mapRow (relocate u v q₀ w a c pad))
    have loc := local' r new hs
    let hi := r.1.getD r.2 0
    let lo := r.1.getD (r.2-1) 0
    change hi≤lo ∨ (hi-1<A.length ∧ completionPredecessor A hi≤lo) at loc
    change ((chainXs A lo hi hi).drop 1).dropLast=[]
    rcases loc with le|⟨hix,edge⟩
    · rw [chainXs_stop _ (not_lt.mpr le)]
      rfl
    · by_cases small : hi≤lo
      · rw [chainXs_stop _ (not_lt.mpr small)]
        rfl
      · have ch : chainXs A lo hi hi=hi::[completionPredecessor A hi] := by
          conv_lhs => arg 3; rw [show hi=hi-1+1 by omega]
          rw [chainXs_follow_gap _ (by omega : lo<hi) rfl,
            chainXs_stop _ (not_lt.mpr edge)]
        rw [ch]
        rfl

end LogicUnity.CrossRepo.WideWarmPortTall

#print axioms LogicUnity.CrossRepo.WideWarmPortTall.tall_entry
#print axioms LogicUnity.CrossRepo.WideWarmPortTall.tall_slice_M
