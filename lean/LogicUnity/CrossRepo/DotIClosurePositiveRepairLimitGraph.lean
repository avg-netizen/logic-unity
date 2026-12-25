import LogicUnity.CrossRepo.DotIClosurePositiveRepairLadderLimit

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {p q r a b x y z d:Ω} {P Q:List (Ω×Ω)}
variable {l n:ℕ} {W:List Ω}

include reg in
/-- Under a fixed lower global cut every recurring row headed
below it holds at EVERY intermediate roof above it. -/
theorem recurrent_at_all_roofs (C:Cut q) (pq:p<q) (hd:W.head?=some p)
    (len:l+1≤W.length) (R:Recurs d W l) (qr:q≤r) (rd:r<d) :
    Fact (W++[r]) l := by
  obtain ⟨z,zd,bound,T⟩:=R {r} (by simp [rd])
  have rz:r<z:=bound _ (by simp)
  exact C.descend reg qr rz.le (cut_shortens_row C hd pq len T) T

include reg in
/-- A least-wide escaping ladder yields one FIXED exterior roof
at which every finite prefix is a genuine Fact, while the
completed limiting pair is false. It is not merely a family
of true rows at unrelated roofs. The interior cut is used
to align all the source rows. -/
theorem ladder_fixed_roof (C:Cut q) (qd:q<d) (h:Ω×Ω)
    (head:P.head?=some h) (pq:h.1<q) (wide:3≤P.length)
    {A B:ℕ→Ω}
    (prefixRec:∀ n,Recurs d (pairedProper (P++((List.range n).map (fun i=>(A i,B i)))) []) (P.length+n))
    (notRec:¬Recurs d (pairedProper (P++[(x,y)]) []) (P.length+1)) :
    ∃ r,q≤r∧r<d∧
      (∀ n,Fact (pairedProper (P++((List.range n).map (fun i=>(A i,B i)))) []++[r]) (P.length+n))∧
      ¬Fact (pairedProper (P++[(x,y)]) []++[r]) (P.length+1) := by
  classical
  let Z:=pairedProper (P++[(x,y)]) []
  have hh:P≠[]:=by intro E;simp [E] at wide
  have zhead:(P++[(x,y)]).head?=some h:=by
    obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp head
    simp [E]
  have Zhd:Z.head?=some h.1:=paired_head zhead
  have Zlen:(P.length+1)+1≤Z.length:=by
    dsimp [Z]
    simp [paired_empty_length]
  have no : ¬ ∀ r : Ω, q ≤ r → r < d → Fact (Z++[r]) (P.length+1):=by
    intro all
    have G:=all q le_rfl qd
    have low:=cut_shortens_row C Zhd pq Zlen G
    apply notRec
    intro F FL
    -- d is a limit in the actual application; here the
    -- existence of a recurring source row supplies arbitrary
    -- late roofs without imposing a separate limit axiom.
    let A:=insert q F
    obtain ⟨r,rd,Ar,_⟩:=prefixRec 0 A
      (fun z hz=>(Finset.mem_insert.mp hz).elim (fun E=>E.symm ▸ qd) (FL _))
    exact ⟨r,rd,fun z hz=>Ar _ (Finset.mem_insert_of_mem hz),
      all r (Ar _ (by simp [A])).le rd⟩
  push Not at no
  obtain ⟨r,qr,rd,N⟩:=no
  refine ⟨r,qr,rd,?_,N⟩
  intro n
  let P':=P++((List.range n).map (fun i=>(A i,B i)))
  have hP:P'.head?=some h:=by
    obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp head
    simp [P',E]
  have hd: (pairedProper P' []).head?=some h.1:=paired_head hP
  have ll:(P.length+n)+1≤(pairedProper P' []).length:=by
    simp [paired_empty_length,P']
    omega
  exact recurrent_at_all_roofs reg C pq hd ll (prefixRec n) qr rd

/-- All the countably many ordered pins of the coherent ladder
can be tested together in the original finite-support
reflection sense. This is NOT a countable embedding:
the map is still chosen separately for each finite test. -/
def LadderRefl (p q:Ω) (P:List (Ω×Ω)) (A B:ℕ→Ω) : Prop :=
  ∀ F:Finset Ω,(∀ z∈F,z<q)→∃ f:Ω→Ω,
    (∀ x∈F,∀ y∈F,x<y→f x<f y)∧(∀ z∈F,z<p→f z=z)∧
    (∀ v∈P,v.2∈F→f v.2=v.1)∧
    (∀ n,B n∈F→f (B n)=A n)∧
    (∀ zs l,BelowR Fact q zs l→(∀ z∈zs,z∈F)→BelowR Fact q (zs.map f) l)

theorem ladder_reflects (h:Ω×Ω) (head:P.head?=some h)
    {A B:ℕ→Ω} (mono:StrictMono B)
    (T:∀ n,Fact (pairedProper (P++((List.range n).map (fun i=>(A i,B i)))) []++[r])
       (P.length+n)) : LadderRefl h.1 r P A B := by
  classical
  intro F low
  have bound' (G:Finset Ω):∃ n,∀ i,B i∈G→i<n:=by
    induction G using Finset.induction_on with
    | empty=> exact ⟨0,by simp⟩
    | @insert z F hz ih=>
      obtain ⟨n,H⟩:=ih
      by_cases ex:∃ i,B i=z
      · obtain ⟨j,eq⟩:=ex
        refine ⟨max n (j+1),fun i hi=>?_⟩
        rcases Finset.mem_insert.mp hi with E|E
        · have e:i=j:=mono.injective (E.trans eq.symm)
          exact e.symm ▸ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
        exact (H _ E).trans_le (le_max_left _ _)
      · exact ⟨n,fun i hi=>(H _ ((Finset.mem_insert.mp hi).resolve_left
          (fun eq=>ex ⟨_,eq⟩)))⟩
  obtain ⟨n,H⟩:=bound' F
  let Q:=P++((List.range n).map (fun i=>(A i,B i)))
  have Qh:Q.head?=some h:=by
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp head
    simp [Q,e]
  have T':Fact (pairedProper Q []++[r]) Q.length:=by simpa [Q] using T n
  have pw: (pairedProper Q []).Pairwise (·<·):=(List.pairwise_append.mp (fact_shape T').1).1
  have ref:Refl (BelowR Fact r) (pairedProper Q []) r (Q.length+([ ]:List Ω).length):=by
    simpa using (fact_unfold (c:=r) (by simp) T').1.2.1
  have PR:PRefl h.1 r Q:=(prefl_iff (paired_head Qh) pw).mpr ref
  obtain ⟨f,M,fix,pin,keep⟩:=PR F low
  refine ⟨f,M,fix,fun v hv E=>pin _ (List.mem_append_left _ hv) E,?_,keep⟩
  intro i hi
  exact pin (A i,B i) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (H _ hi)))) hi

/-- Extend the countable ladder by its limit pin. This is the
exact additional reflection requirement, not automatically
available from finite-prefix reflection. -/
def LimitLadderRefl (p q:Ω) (P:List (Ω×Ω)) (A B:ℕ→Ω) (x y:Ω) : Prop :=
  LadderRefl p q (P++[(x,y)]) A B

/-- A non-sparse response limit forces a non-sparse request
limit if the countable paired demand extends to the limit pin.
This is a concrete positive-origin compatibility test. It
does not assume arbitrary finite maps preserve an infinitary
rank: all evidence of an origin is loaded as an actual triple. -/
theorem limit_ladder_origin_transfer {A B:ℕ→Ω} (L:LimitLadderRefl p r P A B x y)
    (cof:∀ t<x,∃ n,t<A n) (low:∀ n,B n<y)
    (yr:stepUp reg y<r) (N:¬Sparse y) :
    ¬Sparse x := by
  intro sp
  obtain ⟨F,FL,no⟩:=sp
  classical
  rcases F.eq_empty_or_nonempty with e|ne
  · subst F
    have J:¬∀ z<y,(∀ w∈({B 0}:Finset Ω),w<z)→∀ q,¬Fact [z,y,q] 1:=
      fun H=>N ⟨{B 0},by simp [low 0],H⟩
    push Not at J
    obtain ⟨z,zy,K,q,T⟩:=J
    have T':Fact [z,y,stepUp reg y] 1:=triple_drop T (cov_step reg y)
    obtain ⟨f,M,fix,pin,Ladder,keep⟩:=L {B 0,z,y,stepUp reg y}
      (by simp [(low 0).trans ((cov_step reg y).1.trans yr),zy.trans ((cov_step reg y).1.trans yr),
         (cov_step reg y).1.trans yr,yr])
    have fy:f y=x:=pin (x,y) (by simp) (by simp)
    have P:=keep [z,y,stepUp reg y] 1 ⟨T',by simp [yr]⟩ (by simp)
    simp only [List.map_cons,List.map_nil,fy] at P
    exact no _ (triple_shape P.1).1 (by simp) _ P.1
  · obtain ⟨n,high⟩:=cof _ (FL _ (F.max'_mem ne))
    have J:¬∀ z<y,(∀ w∈({B n}:Finset Ω),w<z)→∀ q,¬Fact [z,y,q] 1:=
      fun H=>N ⟨{B n},by simp [low n],H⟩
    push Not at J
    obtain ⟨z,zy,K,q,T⟩:=J
    have T':Fact [z,y,stepUp reg y] 1:=triple_drop T (cov_step reg y)
    obtain ⟨f,M,fix,pin,Ladder,keep⟩:=L {B n,z,y,stepUp reg y}
      (by simp [(low n).trans ((cov_step reg y).1.trans yr),zy.trans ((cov_step reg y).1.trans yr),
        (cov_step reg y).1.trans yr,yr])
    have fy:f y=x:=pin (x,y) (by simp) (by simp)
    have fB:f (B n)=A n:=Ladder n (by simp)
    have bz:A n<f z:=fB.symm.trans_lt (M _ (by simp) _ (by simp) (K _ (by simp)))
    have P:=keep [z,y,stepUp reg y] 1 ⟨T',by simp [yr]⟩ (by simp)
    simp only [List.map_cons,List.map_nil,fy] at P
    exact no _ (triple_shape P.1).1 (fun w hw=>(F.le_max' _ hw).trans_lt (high.trans bz)) _ P.1

#print axioms recurrent_at_all_roofs
#print axioms ladder_fixed_roof
#print axioms ladder_reflects
#print axioms limit_ladder_origin_transfer
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
