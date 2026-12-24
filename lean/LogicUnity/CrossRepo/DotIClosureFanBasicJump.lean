import LogicUnity.CrossRepo.DotIClosureFanLimit

namespace LogicUnity.CrossRepo.DotIClosureLinked
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {W : List Ω} {l : ℕ} {c t b : Ω} {F : Finset Ω} {g : Ω→Ω}

def TestAt (c : Ω) (V : List Ω) (l : ℕ) (F : Finset Ω) : Prop :=
  ∃ f, (∀ x∈F,∀ y∈F,x<y→f x<f y) ∧
    (∀ x∈F,(∀ y∈V,x<y)→f x=x) ∧
    (∀ i x y,V[i]?=some x→V[i+l]?=some y→y∈F→f y=x) ∧
    (∀ zs m,BelowR Fact c zs m→(∀ y∈zs,y∈F)→BelowR Fact c (zs.map f) m)

/-- A single finite reflection test transfers through any actual
positive map lowering only the last proper pin. -/
theorem test_lower_last (w : 0<l) (ne : W≠[]) (bt : b<t) (tc : t<c)
    (wb : ∀ x∈W,x<b) (low : ∀ x∈F,x<c)
    (r : Refl (BelowR Fact c) (W++[b]) c l)
    (pos : PosCopy b (F∪W.toFinset∪{t}) g)
    (val : g t=b) (bd : ∀ x∈F,g x<c) :
    TestAt c (W++[t]) l F := by
  classical
  have sub (x) (i : x∈F) : x∈F∪W.toFinset∪{t} :=
    Finset.mem_union_left _ (Finset.mem_union_left _ i)
  have fix (x) (i : x∈W) : g x=x :=
    pos.2.1 _ (by simp [i]) (wb _ i)
  have mapEq : (W++[t]).map g=W++[b] := by
    rw [List.map_append,List.map_singleton,val]
    congr 1
    exact (List.map_congr_left (g:=id) fix).trans (List.map_id _)
  have img (x) (i : x∈F.image g) : x<c := by
    obtain ⟨y,j,rfl⟩:=Finset.mem_image.mp i
    exact bd _ j
  have before : ∀ y∈W++[b],y<c := by
    intro y m
    rcases List.mem_append.mp m with h|h
    · exact (wb _ h).trans (bt.trans tc)
    exact (List.mem_singleton.mp h).trans_lt (bt.trans tc)
  obtain ⟨f,bnd,k,hfix,pin,keep⟩:=bounded_refl before r img
  have im (x) (i : x∈F) : g x∈F.image g := Finset.mem_image_of_mem _ i
  refine ⟨f∘g,fun x i y j xy=>k _ (im _ i) _ (im _ j) (pos.1 _ (sub _ i) _ (sub _ j) xy),?_,?_,?_⟩
  · intro x i h
    obtain ⟨y,ym⟩ := List.exists_mem_of_ne_nil _ ne
    have xb : x<b := (h y (List.mem_append_left _ ym)).trans (wb y ym)
    have eq := pos.2.1 _ (sub _ i) xb
    refine (hfix _ (im _ i) ?_).trans eq
    intro y j
    rw [eq]
    rcases List.mem_append.mp j with k|k
    · exact h _ (List.mem_append_left _ k)
    exact (List.mem_singleton.mp k) ▸ xb
  · intro j x y hx hy i
    have gx : g x=x := by
      have jfit := (List.getElem?_eq_some_iff.mp hy).1
      have jlt : j<W.length := by simp at jfit;omega
      have mem : x∈W := by
        rw [List.getElem?_append_left jlt] at hx
        exact List.mem_of_getElem? hx
      exact fix _ mem
    have leq (i : ℕ) (s : Ω) (e : (W++[t])[i]?=some s) : (W++[b])[i]?=some (g s) := by
      rw [←mapEq,List.getElem?_map,e,Option.map_some]
    exact (pin j (g x) (g y) (leq _ _ hx) (leq _ _ hy) (im _ i)).trans gx
  · intro zs m h onF
    have good := pos.2.2 _ _ (fun x i=>sub _ (onF _ i)) h.1
    refine ⟨?_,?_⟩
    · rw [←List.map_map]
      exact keep _ _ good (fun x i=>by
        obtain ⟨y,j,rfl⟩:=List.mem_map.mp i
        exact im _ (onF _ j))
    intro x j
    obtain ⟨y,i,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? j)
    exact bnd _ (im _ (onF _ i))

/-- A basic jump at the limit is witnessed by one fixed finite
test. Every earlier reply with a true Basic clause is defeated by
that same test, not a support chosen separately for each reply. -/
theorem basic_jump_support (w : 3≤l) (len : W.length+1=2*l) (ne : W≠[])
    (tc : t<c) (wt : ∀ x∈W,x<t)
    (sh : ShapedFacts.Shape (W++[t]++[c]) l)
    (bad : ¬Basic (BelowR Fact c) c (W++[t]++[c]) l) :
    ∃ F : Finset Ω,(∀ x∈F,x<c) ∧
      ∀ b<t,(∀ x∈W,x<b)→Basic (BelowR Fact c) c (W++[b]++[c]) l →
        ∀ g,PosCopy b (F∪W.toFinset∪{t}) g → g t=b →
          ∃ x∈F,c≤g x := by
  classical
  have h : ¬Refl (BelowR Fact c) (W++[t]) c l := by
    intro r
    exact bad ⟨sh,by rwa [List.dropLast_concat],by simp;omega⟩
  change ¬(∀ F : Finset Ω,(∀ x∈F,x<c)→TestAt c (W++[t]) l F) at h
  push Not at h
  obtain ⟨F,low,fail⟩:=h
  refine ⟨F,low,?_⟩
  intro b bt wb good g pos val
  by_contra! bd
  have r := good.2.1
  rw [List.dropLast_concat] at r
  exact fail (test_lower_last (by omega) ne bt tc wb low r pos val bd)

/-- In particular the long triple from any late basic-good reply to
the limit is false. There is a uniform finite reason. -/
theorem basic_jump_long_triple (w : 3≤l) (len : W.length+1=2*l) (ne : W≠[])
    (tc : t<c) (wt : ∀ x∈W,x<t)
    (sh : ShapedFacts.Shape (W++[t]++[c]) l)
    (bad : ¬Basic (BelowR Fact c) c (W++[t]++[c]) l) :
    ∃ F : Finset Ω,(∀ x∈F,x<c) ∧
      ∀ b<t,(∀ x∈W,x<b)→Basic (BelowR Fact c) c (W++[b]++[c]) l →
        ¬Fact [b,t,c] 1 := by
  classical
  obtain ⟨F,bd,k⟩:=basic_jump_support w len ne tc wt sh bad
  refine ⟨F,bd,?_⟩
  intro b bt wb good tr
  let H := F∪W.toFinset∪{t}
  have low : ∀ x∈H,x<c := by
    intro x j
    rcases Finset.mem_union.mp j with u|u
    · rcases Finset.mem_union.mp u with v|v
      · exact bd _ v
      exact (wt _ (List.mem_toFinset.mp v)).trans tc
    exact (Finset.mem_singleton.mp u).trans_lt tc
  obtain ⟨g,pos,val,up⟩:=(triple_iff bt tc).mp tr H (by simp [H]) low
  obtain ⟨x,i,no⟩:=k b bt wb good g pos val
  exact no.not_gt (up x (by simp [H,i]))

#print axioms test_lower_last
#print axioms basic_jump_support
#print axioms basic_jump_long_triple
end LogicUnity.CrossRepo.DotIClosureLinked
