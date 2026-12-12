import LogicUnity.CrossRepo.WidePackedBottom
import LogicUnity.CrossRepo.WideWarmExit

/-! A terminal even row on a consecutive named spine
reads one original even row. The new row has the older
producer's head and the new anchor and destination. -/
namespace LogicUnity.CrossRepo.WidePackedEvenRead

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideWarmTall WideWarmRibbon WideHeadCompletion WideWarmEven
open LogicUnity.CrossRepo.WidePackedBottom WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmExit (case_of_copy)

def form (u v a c i : ℕ) : Row×ℕ := evenHead [u,v,v+1] (List.range' (v+2) i) a c i

theorem sameTall (u v a c i : ℕ) :
    form u v a c i=tallRequest u v (List.range' (v+2) i) a c 1 := by
  have len : (List.range' (v+2) i).length=i := by simp
  simp [form,evenHead,tallRequest,tall,head,step,len,List.take_of_length_le len.le,
    List.append_assoc,show i+3-1=i+2 by omega]

theorem indexed (u v i j : ℕ) (lo : 0 < j) (hi : j < i + 3) :
    (head u v (List.range' (v+2) i)).getD j 0=v+j-1 := by
  have eq : head u v (List.range' (v+2) i)=u::List.range' v (i+2) := by
    rw [show i+2=2+i by omega,←List.range'_append]
    rfl
  rw [eq]
  cases j with
  | zero => omega
  | succ j =>
    change (List.range' v (i+2)).getD j 0=_
    rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_range']
    omega

theorem ordered (u v a c i : ℕ) (uv : u<v) (fit : v+i+1<a) (ac : a<c) :
    (form u v a c i).1.Pairwise (·<·) := by
  rw [sameTall]
  have before : v+1<a := by omega
  exact tall_ordered uv (List.pairwise_lt_range' 1)
    (fun x hx=>by obtain ⟨d,_,eq⟩ := List.mem_range'.mp hx; omega)
    (fun x hx=>by obtain ⟨d,hd,eq⟩ := List.mem_range'.mp hx; omega) before ac

theorem cuts (u v a c i : ℕ) :
    let t := form u v a c i
    fromEnd t.1 (t.2+2)=v+i ∧ fromEnd t.1 (t.2+1)=v+i+1 ∧ fromEnd t.1 2=c+i := by
  let w := List.range' (v+2) i
  have len : step w=i+3 := by simp [w,step]
  rw [sameTall]
  change fromEnd (tall u v w a c 1) (step w+2)=v+i ∧
    fromEnd (tall u v w a c 1) (step w+1)=v+i+1 ∧
      fromEnd (tall u v w a c 1) 2=c+i
  rw [at_read_start _ _ _ _ _ _ (by decide),at_read_stop _ _ _ _ _ _ (by decide),
    at_own _ _ _ _ _ _ (by decide)]
  have ll : (head u v w).length=step w := WideWarmTall.head_length _ _ _
  rw [List.getD_append _ _ _ _ (by omega),len]
  have b1 := indexed u v i (i+1) (by omega) (by omega)
  have b2 := indexed u v i (i+2) (by omega) (by omega)
  rw [show i+3-1-1=i+1 by omega,show i+3-1=i+2 by omega,b1,b2]
  exact ⟨by omega,by omega,by omega⟩

theorem partial_map (u v a c i : ℕ) (uv : u<v) (fit : v+i+1<a) (ac : a<c)
    (x : ℕ) (named : bottomNames u v x) (cap : x≤v+i+1) :
    apEntry (form u v a c i).1 (form u v a c i).2 x=some (bottomMap u v a c x) := by
  let w := List.range' (v+2) i
  let t := tall u v w a c 1
  have ord := ordered u v a c i uv fit ac
  rw [sameTall] at ord ⊢
  change apEntry t (step w) x=_
  obtain ⟨rd,rs,own⟩ := cuts u v a c i
  rw [sameTall] at rd rs own
  change fromEnd t (step w+2)=v+i at rd
  change fromEnd t (step w+1)=v+i+1 at rs
  change fromEnd t 2=c+i at own
  have len : step w=i+3 := by simp [w,step]
  have zero : t.headD 0=u := rfl
  have choose {j : ℕ} (jlt : j<step w-1-1) (eq : (head u v w).getD j 0=x) :
      x∈t ∧ relocate u v w a c 1 x=(if j=0 then a else c+j-1) := by
    have jl : j<(head u v w).length := by rw [WideWarmTall.head_length]; omega
    have e := relocate_head_at (i:=j) (by decide : 1≤1) ord jlt
    rw [eq] at e
    have q := eq
    rw [List.getD_eq_getElem _ _ jl] at q
    have mem : x∈head u v w := q ▸ List.getElem_mem ..
    exact ⟨List.mem_append_left _ (List.mem_append_left _ mem),e⟩
  by_cases old : x<u
  · unfold apEntry
    rw [rs,if_neg (not_lt.mpr cap),zero,if_pos old,bottomMap,if_pos old]
  by_cases eq : x=u
  · subst x
    obtain ⟨mem,im⟩ := choose (j:=0) (by omega) rfl
    rw [tall_entry (by decide : 1≤1) ord (rs.symm ▸ cap) (fun _ _=>mem),im]
    simp [bottomMap]
  have ge : v≤x := by unfold bottomNames at named; omega
  by_cases buried : x<v+i
  · let j := x-v+1
    have jlt : j<step w-1-1 := by dsimp [j]; omega
    have idx := indexed u v i j (by dsimp [j]; omega) (by omega)
    have atX : (head u v w).getD j 0=x := idx.trans (by dsimp [j]; omega)
    obtain ⟨mem,im⟩ := choose jlt atX
    rw [tall_entry (by decide : 1≤1) ord (rs.symm ▸ cap) (fun _ _=>mem),im,bottomMap,
      if_neg old,if_neg eq,if_neg (by dsimp [j]; omega : j≠0)]
    congr 1
    dsimp [j]
    omega
  · simp only [apEntry,rs,not_lt.mpr cap,if_false,zero,old,rd,buried,own,
      bottomMap,eq]
    congr 1
    omega

theorem earlier_even {Q : Pat} (H W : List ℕ) {u v a c i : ℕ}
    (iPos : 0 < i) (uv : u<v) (fit : v+i+1<a) (ac : a<c)
    (size : Q.length≠1) (stable : Stable Q)
    (headOld : ∀ x∈H,x<u) (spineOld : ∀ x∈W.take i,x<u)
    (original : (⟨v+i,[evenHead H W u v i]⟩ : Slice).Present Q)
    (hLen : H.length=3) (width : i≤W.length) :
    Replay 1 (Q++[form u v a c i]) (Q++[evenHead H W a c i]) := by
  let t := form u v a c i
  let r := evenHead H W u v i
  let A : Slice := ⟨v+i,[r]⟩
  let f := bottomMap u v a c
  have pad : t.2+2≤t.1.length := by
    simp [t,form,evenHead] <;> omega
  have ⟨lo,hi,own⟩ := cuts u v a c i
  change fromEnd t.1 (t.2+2)=v+i at lo
  change fromEnd t.1 (t.2+1)=v+i+1 at hi
  have view (x : ℕ) (h : x∈r.1) : bottomNames u v x ∧ x≤v+i+1 := by
    simp only [r,evenHead,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_range',Nat.one_mul] at h
    unfold bottomNames
    rcases h with ((head|spine)|rfl)|⟨k,hk,rfl⟩
    · have := headOld _ head
      omega
    · have := spineOld _ spine
      omega
    · omega
    · omega
  have mapped : r.1.map f=(evenHead H W a c i).1 := by
    have h : H.map f=H := (List.map_congr_left (fun x hx=>if_pos (headOld _ hx))).trans (List.map_id _)
    have w : (W.take i).map f=W.take i :=
      (List.map_congr_left (fun x hx=>if_pos (spineOld _ hx))).trans (List.map_id _)
    have orig : f u=a := by simp [f,bottomMap]
    have lift (n : ℕ) : f (v+n)=c+n := by
      simp [f,bottomMap,show ¬v+n<u by omega,show v+n≠u by omega]; omega
    simp only [r,evenHead,List.map_append,List.map_cons,List.map_nil,h,w,orig]
    rw [WideCompletionRibbon.ranges_map _ _ _ _ (fun n _=>lift n)]
  have im := ap_of_entries (s:=r.1) (g:=f) (by change ¬(t.1.length<t.2+2 ∨ fromEnd t.1 (t.2+2)=0); omega)
    (fun x hx=>partial_map u v a c i uv fit ac x (view x hx).1 (view x hx).2)
  change ap r.1 t.1 t.2=some _ at im
  rw [mapped] at im
  obtain ⟨P,D,hp,eq⟩ := original
  change P.length+1=v+i at hp
  change Q=P++[r]++D at eq
  have cp := copied_block (pre:=P) (blk:=[r]) (mid:=D) (blk':=[evenHead H W a c i])
    pad (hp.trans lo.symm) (by change 1=fromEnd t.1 (t.2+1)-fromEnd t.1 (t.2+2); omega)
    (by rw [eq] at size; simpa only [List.length_append] using size)
    (by
      simp only [optMap,im,Option.map_some]
      rfl)
  rw [←eq] at cp
  have even : suitable (evenHead H W a c i).1=false := by
    exact evens_unsuitable H W a c hLen _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
  have m := M_of_triv cp (by
    intro q h good
    rcases List.mem_append.mp h with old|last
    · exact stable [_] q old good
    · obtain rfl := List.mem_singleton.mp last
      rw [even] at good
      contradiction)
  have tlen : t.1.length=2*i+6 := by
    simp [t,form,evenHead]
    omega
  have notLim : ¬(t.1.take 3=[0,1,2] ∧ t.1.length=6 ∧ t.2=3) := by
    intro x
    have z := x.2.1
    omega
  have nonFive : t.1.length≠5 := by omega
  exact .transient (case_of_copy size cp notLim nonFive) m (.done _)

end LogicUnity.CrossRepo.WidePackedEvenRead
