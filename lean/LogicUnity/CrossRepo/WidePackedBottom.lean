import LogicUnity.CrossRepo.WideWarmSourceCopies
import LogicUnity.CrossRepo.WideCleanupLocal

/-! In a translated late source the whole old spine is
consecutive. Its bottom read acts by one affine translation
on that spine and the entire following band, including any
extra interval inserted by an enclosing body copy. -/
namespace LogicUnity.CrossRepo.WidePackedBottom

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideWarmSourceCopies (Packed)
open LogicUnity.CrossRepo.WideAlternatingSeam WideWarmRibbon WideWarmSweep WideWarmTall WideWarmRun WideWarmPair WideWarmEven WideHeadCompletion
open LogicUnity.CrossRepo.WideWarmArchive WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

def bottomMap (u v a c : ℕ) (x : ℕ) : ℕ :=
  if x<u then x else if x=u then a else c+x-v

def bottomNames (u v x : ℕ) : Prop := x≤u ∨ v≤x

theorem cuts {k : ℕ} (S : HeadSite k) (e : Bool) (a c : ℕ)
    (h : AnchorBottom S e a) :
    let w := bottomSpine S e
    let t := tall S.u S.v w a c (parityPad e)
    fromEnd t (step w+2)=S.parent ∧ fromEnd t (step w+1)=S.start ∧
      fromEnd t 2=c+S.spine.length+2 := by
  cases e with
  | false =>
    have m := odd_read_cuts S.u S.v S.spine S.parent S.start c
    rw [h.1 rfl]
    refine ⟨by simpa [bottomSpine,parityPad] using m.1,by simpa [bottomSpine,parityPad] using m.2,?_⟩
    rw [at_own _ _ _ _ _ _ (by decide)]
    simp [bottomSpine,step,parityPad] <;> omega
  | true =>
    have m := even_read_cuts S.u S.v S.spine S.parent S.start a c
    refine ⟨?_,?_,?_⟩
    · simpa [bottomSpine,parityPad,List.append_assoc] using m.1
    · simpa [bottomSpine,parityPad,List.append_assoc] using m.2
    · rw [at_own _ _ _ _ _ _ (by decide)]
      simp [bottomSpine,step,parityPad] <;> omega

theorem bottom_order {k : ℕ} (S : HeadSite k) (pack : Packed S) (e : Bool) {a c : ℕ}
    (b : AnchorBottom S e a) (ac : a<c) :
    (tall S.u S.v (bottomSpine S e) a c (parityPad e)).Pairwise (·<·) := by
  have p := S.parent_before.trans S.seam_before
  have v := S.parent_large
  have bound : S.start≤a := by cases e; exact (b.1 rfl).ge; exact (b.2 rfl).le
  have ord : S.spine.Pairwise (·<·) := pack.1.symm ▸ List.pairwise_lt_range' 1
  have old : ∀ x∈S.spine,S.v+1<x := by
    intro x hx
    rw [pack.1] at hx
    obtain ⟨j,lt,eq⟩ := List.mem_range'.mp hx
    omega
  apply tall_ordered S.head_increases _ _ _ (by omega) ac
  · unfold bottomSpine
    rw [List.pairwise_append,List.pairwise_append]
    refine ⟨⟨ord,by simp,?_⟩,?_,?_⟩
    · intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact S.older _ hx
    · cases e <;> simp
    · intro x hx y hy
      cases e with
      | false => simp at hy
      | true =>
        simp only [ite_true,List.mem_singleton] at hy
        rw [hy]
        rcases List.mem_append.mp hx with xs|xp
        · exact (S.older _ xs).trans p
        · rwa [List.mem_singleton.mp xp]
  · intro x hx
    unfold bottomSpine at hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with (sp|rfl)|tail
    · exact old _ sp
    · exact v
    · cases e with
      | false => simp at tail
      | true => simp only [ite_true,List.mem_singleton] at tail; omega
  · intro x hx
    unfold bottomSpine at hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with (sp|rfl)|tail
    · exact ((S.older _ sp).trans p).trans_le bound
    · exact p.trans_le bound
    · cases e with
      | false => simp at tail
      | true => simp only [ite_true,List.mem_singleton] at tail; exact tail ▸ b.2 rfl

theorem named_index {k : ℕ} (S : HeadSite k) (pack : Packed S) (e : Bool)
    {x : ℕ} (xlo : S.v≤x) (xhi : x<S.parent) :
    let w := bottomSpine S e
    let i := x-S.v+1
    (head S.u S.v w).getD i 0=x ∧ i<step w-1-parityPad e := by
  let w := bottomSpine S e
  let i := x-S.v+1
  have xlen := pack.2
  have v := S.parent_large
  have idx : i<step w-1-parityPad e := by
    dsimp [i,w]
    cases e <;> simp [bottomSpine,step,parityPad] <;> omega
  refine ⟨?_,idx⟩
  by_cases l : x=S.v
  · subst x
    rw [Nat.sub_self,Nat.zero_add]
    rfl
  by_cases l' : x=S.v+1
  · subst x
    have eq : S.v+1-S.v+1=2 := by omega
    change (head S.u S.v w).getD (S.v+1-S.v+1) 0=S.v+1
    rw [eq]
    rfl
  have idxLo : 3 ≤ i := by dsimp [i]; omega
  have sl : i-3<S.spine.length := by dsimp [i]; omega
  change ([S.u,S.v,S.v+1]++(S.spine++[S.parent]++(if e then [S.start] else []))).getD i 0=x
  rw [List.getD_append_right _ _ _ _ (by simpa using idxLo)]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,List.append_assoc]
  rw [List.getD_append _ _ _ _ sl]
  conv_lhs => rw [pack.1]
  rw [List.getD_eq_getElem _ _ (by simpa using sl),List.getElem_range']
  dsimp [i]
  omega

theorem relocate_eq {k : ℕ} (S : HeadSite k) (pack : Packed S) (e : Bool)
    {a c x : ℕ} (b : AnchorBottom S e a) (ac : a<c) (named : bottomNames S.u S.v x) :
    relocate S.u S.v (bottomSpine S e) a c (parityPad e) x=bottomMap S.u S.v a c x := by
  let w := bottomSpine S e
  let pad := parityPad e
  have uv := S.head_increases
  have v := S.parent_large
  obtain ⟨lo,hi,own⟩ := cuts S e a c b
  have small : pad≤1 := by cases e <;> decide
  have ord := bottom_order S pack e b ac
  by_cases hx : x<S.u
  · simp [relocate,bottomMap,hx]
  by_cases he : x=S.u
  · subst x
    have lt : 0<step w-1-pad := by cases e <;> simp [w,pad,bottomSpine,step,parityPad]
    have eu := relocate_head_at (i:=0) small ord lt
    change relocate S.u S.v w a c pad S.u=a at eu
    simpa [bottomMap] using eu
  have xv : S.v≤x := by unfold bottomNames at named; omega
  by_cases xp : x<S.parent
  · obtain ⟨key,k⟩ := named_index S pack e xv xp
    have m := relocate_head_at small ord k
    change (head S.u S.v w).getD (x-S.v+1) 0=x at key
    rw [key,if_neg (by omega : ¬x-S.v+1=0)] at m
    rw [bottomMap,if_neg hx,if_neg he]
    exact m.trans (by omega)
  · change (if x<S.u then x else if x<fromEnd (tall S.u S.v w a c pad) (step w+2) then _
      else fromEnd (tall S.u S.v w a c pad) 2+x-fromEnd (tall S.u S.v w a c pad) (step w+2))=_
    rw [if_neg hx,lo,if_neg xp,own,bottomMap,if_neg hx,if_neg he]
    have eq := pack.2
    omega

theorem mapped_bottom {k : ℕ} (S : HeadSite k) (pack : Packed S) (e : Bool)
    {P : Pat} {a c : ℕ} (b : AnchorBottom S e a) (ac : a<c)
    (A : Slice) (lo : A.start=S.parent) (hi : A.stop=S.start)
    (present : A.Present P) (size : P.length≠1)
    (names : ∀ r∈A.rows,∀ x∈r.1,x≤S.start ∧ bottomNames S.u S.v x) :
    let Q := P++evens [S.u,S.v,S.v+1] (bottomSpine S false) a c
    copied (bottom S e P a c)=some (Q++A.rows.map (mapRow (bottomMap S.u S.v a c))) := by
  let Q := P++evens [S.u,S.v,S.v+1] (bottomSpine S false) a c
  let w := bottomSpine S e
  let pad := parityPad e
  obtain ⟨l,h,own⟩ := cuts S e a c b
  have small : pad≤1 := by cases e <;> decide
  have n : Q.length≠1 := by
    have ll := evens_length [S.u,S.v,S.v+1] (bottomSpine S false) a c
    simp only [bottomSpine,Bool.false_eq_true,if_false,List.append_nil,List.length_append,
      List.length_singleton,Q] at ll ⊢
    omega
  have inHead : ∀ r∈A.rows,∀ x∈r.1,x≤A.stop ∧
      (S.u≤x→x<A.start→x∈tall S.u S.v w a c pad) := by
    intro r hr x hx
    obtain ⟨u,ns⟩ := names r hr x hx
    refine ⟨hi ▸ u,?_⟩
    intro ux xl
    by_cases eq : x=S.u
    · subst x
      simp [tall,head]
    · have v : S.v≤x := by unfold bottomNames at ns; omega
      obtain ⟨hit,ix⟩ := named_index S pack e v (lo ▸ xl)
      have il : x-S.v+1<(head S.u S.v w).length := by
        rw [WideWarmTall.head_length]
        change x-S.v+1<step w-1-pad at ix
        omega
      change (head S.u S.v w).getD (x-S.v+1) 0=x at hit
      rw [List.getD_eq_getElem _ _ il] at hit
      rw [←hit]
      exact List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem ..))
  have path := tall_slice_copied Q A S.u S.v w a c pad small (bottom_order S pack e b ac)
    (present.extend (List.prefix_append ..)) (lo.trans l.symm) (hi.trans h.symm) n inHead
  change copied (bottom S e P a c)=_ at path
  rw [path]
  congr 2
  apply List.map_congr_left
  intro row hr
  apply Prod.ext
  · apply List.map_congr_left
    intro x hx
    exact relocate_eq S pack e b ac (names row hr x hx).2
  · rfl

theorem bottom_missing {k : ℕ} (S : HeadSite k) (pack : Packed S) (e : Bool)
    {P : Pat} {a c : ℕ} (b : AnchorBottom S e a) (ac : a<c)
    (A : Slice) (lo : A.start=S.parent) (hi : A.stop=S.start)
    (present : A.Present P) (size : P.length≠1)
    (missing : ∃ r∈A.rows,∃ x∈r.1,S.u<x ∧ x<S.v) :
    Replay 1 (bottom S e P a c) (P++evens [S.u,S.v,S.v+1] (bottomSpine S false) a c) := by
  let Q := P++evens [S.u,S.v,S.v+1] (bottomSpine S false) a c
  let w := bottomSpine S e
  let t := tall S.u S.v w a c (parityPad e)
  obtain ⟨rd,rs,own⟩ := cuts S e a c b
  have above : S.parent<S.start := S.parent_before.trans S.seam_before
  have v := S.parent_large
  have bound : S.start≤a := by cases e; exact (b.1 rfl).ge; exact (b.2 rfl).le
  have old : ∀ y∈w,S.v<y := by
    intro y hy
    simp only [w,bottomSpine,List.mem_append,List.mem_singleton] at hy
    rcases hy with (sp|rfl)|tail
    · rw [pack.1] at sp
      obtain ⟨i,_,z⟩ := List.mem_range'.mp sp
      omega
    · omega
    · cases e with
      | false => simp at tail
      | true => simp only [ite_true,List.mem_singleton] at tail; omega
  have n : Q.length≠1 := by
    have ll := evens_length [S.u,S.v,S.v+1] (bottomSpine S false) a c
    simp only [bottomSpine,Bool.false_eq_true,if_false,List.append_nil,List.length_append,
      List.length_singleton,Q] at ll ⊢
    omega
  obtain ⟨H,D,beg,eq⟩ := present.extend (List.prefix_append P _)
  change H.length+1=A.start at beg
  change Q=H++A.rows++D at eq
  have nl : step w+2≤t.length := by
    rw [tall_length]
    have big : 3≤step w := by simp [step]
    have p : parityPad e≤1 := by cases e <;> decide
    omega
  have L : A.rows.length=fromEnd t (step w+1)-fromEnd t (step w+2) := by
    rw [rs,rd,←lo,←hi,Slice.stop]
    omega
  obtain ⟨r,hr,x,hx,ux,xv⟩ := missing
  have no : x∉t := by
    intro m
    simp only [t,tall,head,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_range',Nat.one_mul] at m
    rcases m with ((head|sp)|rfl)|⟨i,_,rfl⟩
    · omega
    · exact (not_lt_of_ge (old _ sp).le xv).elim
    · omega
    · omega
  have cc := WideCleanupLocal.case_block_missing (P:=H) (B:=A.rows) (D:=D) nl
    (beg.trans (lo.trans rd.symm)) L
    (by rw [eq] at n; simpa only [List.length_append] using n)
    ⟨r,hr,x,hx,by change S.u≤x; omega,by rw [rd]; omega,no⟩
  rw [←eq] at cc
  change Replay 1 (Q++[(t,step w)]) Q
  exact .remove cc (by simpa only [List.dropLast_concat] using Replay.done Q)

end LogicUnity.CrossRepo.WidePackedBottom
