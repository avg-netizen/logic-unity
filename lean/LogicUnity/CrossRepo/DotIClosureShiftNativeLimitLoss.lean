
import LogicUnity.CrossRepo.DotIClosureFanMatrix
import LogicUnity.CrossRepo.ImageCoreExchangeProfiles

namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {reg : Reg Ω} {d p q b x : Ω} {xs : List Ω} {l : ℕ} {Y B : ℕ→Ω}

def replaceAt (b v : Ω) (z : Ω) : Ω := if z=b then v else z

/-- At a depth-zero matrix discontinuity, one FIXED native fact
actually loses under cofinally many literal replacements of the
limit reply by earlier replies. This strengthens a fixed finite
challenge to a fixed native witness, with every other label fixed. -/
theorem matrix_basic_fixed_loss (m : ReplyMatrix reg d p xs l x q b Y B)
    (N : ¬Basic (BelowR Fact q) q (extendPair xs l x b++[q]) (l+1)) :
    ∃ zs n,(∀ z∈zs,z<q) ∧ b∈zs ∧ Fact zs n ∧
      ∀ L : ℕ,∃ i ≥ L,¬Fact (zs.map (replaceAt b (B i))) n := by
  classical
  rcases matrix_dichotomy m with H|⟨H,_⟩
  · obtain ⟨F,LF,fail⟩:=H
    let W := xs.take l++[x]++xs.drop l
    let G : Finset Ω := F∪W.toFinset∪{b}
    have len := m.test.size
    have endpoint := ((answer_one_iff len).mp m.endpoint).2.2
    have eq : extendPair xs l x b=W++[b] := rfl
    rw [eq] at endpoint
    have Wlow := before_last endpoint
    have lowG (z) (hz : z∈G) : z<q := by
      simp only [G,Finset.mem_union,Finset.mem_singleton] at hz
      rcases hz with (hz|hz)|rfl
      exacts [LF _ hz,(Wlow _ (List.mem_toFinset.mp hz)).trans m.inside,m.inside]
    let A := G.filter (· < b)
    have late : ∃ j : ℕ, ∀ z∈G,z<b→z<B j := by
      by_cases H : A.Nonempty
      · have la : A.max' H<b := (Finset.mem_filter.mp (A.max'_mem H)).2
        obtain ⟨j,h⟩:=m.full _ la
        exact ⟨j,fun z hz zb=>(A.le_max' _ (Finset.mem_filter.mpr ⟨hz,zb⟩)).trans_lt h⟩
      · exact ⟨0,fun z hz zb=>(H ⟨z,Finset.mem_filter.mpr ⟨hz,zb⟩⟩).elim⟩
    obtain ⟨j,Hj⟩:=late
    have loss (i : ℕ) (ji : j ≤ i) : ∃ k∈profileTests G,Fact k.1 k.2 ∧
        ¬Fact (k.1.map (replaceAt b (B i))) k.2 := by
      let f := replaceAt b (B i)
      have Bbound := m.bounded i
      have late' (z) (hz : z∈G) (zb : z<b) := (Hj _ hz zb).trans_le (m.replies.monotone ji)
      have mono : ∀ y∈G,∀ z∈G,y<z→f y<f z := by
        intro y hy z hz yz
        by_cases e : y=b
        · subst y
          simpa [f,replaceAt,yz.ne'] using Bbound.trans yz
        by_cases r : z=b
        · subst z
          simpa [f,replaceAt,e] using late' y hy yz
        simpa only [f,replaceAt,if_neg e,if_neg r] using yz
      have fix : ∀ y∈G,y<B i→f y=y := by
        intro y hy yB
        exact if_neg (yB.trans Bbound).ne
      have fB : f b=B i := if_pos rfl
      by_contra! no
      have Pos : PosCopy (B i) G f := by
        refine ⟨mono,fix,?_⟩
        intro zs n onG T
        have shape := fact_shape T
        have k := profileTests.mem shape.1 onG (by have := shape.2.2;omega : n ≤ zs.length)
        exact no _ k T
      obtain ⟨z,hz,r⟩ := (fail i).2 f Pos fB
      have fl : f z<q := by
        by_cases e : z=b
        · simpa [f,replaceAt,e] using Bbound.trans m.inside
        simpa only [f,replaceAt,if_neg e] using LF _ hz
      exact r.not_gt fl
    have persistent : ∃ k∈profileTests G,Fact k.1 k.2 ∧
        ∀ L : ℕ,∃ i ≥ L,¬Fact (k.1.map (replaceAt b (B i))) k.2 := by
      by_contra! no
      have bound (A : Finset (List Ω×ℕ)) (I : A⊆profileTests G) :
          ∃ n : ℕ,∀ k∈A,Fact k.1 k.2→∀ i ≥ n,Fact (k.1.map (replaceAt b (B i))) k.2 := by
        induction A using Finset.induction_on with
        | empty=>exact ⟨0,by simp⟩
        | @insert a A ha ih=>
          obtain ⟨n,P⟩:=ih (fun _ z=>I (Finset.mem_insert_of_mem z))
          by_cases E : Fact a.1 a.2
          · obtain ⟨m,Q⟩:=no _ (I (Finset.mem_insert_self _ _)) E
            refine ⟨max n m,?_⟩
            intro k hk T i hi
            rcases Finset.mem_insert.mp hk with rfl|h
            · exact Q _ ((le_max_right _ _).trans hi)
            exact P _ h T _ ((le_max_left _ _).trans hi)
          · refine ⟨n,?_⟩
            intro k hk T i hi
            rcases Finset.mem_insert.mp hk with rfl|h
            · exact (E T).elim
            exact P _ h T _ hi
      obtain ⟨n,H⟩:=bound (profileTests G) (Finset.Subset.refl _)
      obtain ⟨k,hk,T,N⟩:=loss (max j n) (le_max_left _ _)
      exact N (H _ hk T _ (le_max_right _ _))
    obtain ⟨⟨zs,n⟩,hz,T,N⟩:=persistent
    have sub : ∀ z∈zs,z∈G := by
      rw [profileTests] at hz
      obtain ⟨ys,hy,k⟩:=Finset.mem_biUnion.mp hz
      obtain ⟨i,hi,eq⟩:=Finset.mem_image.mp k
      have eq' : ys=zs := congrArg Prod.fst eq
      subst ys
      have S : zs.Sublist (G.sort (·≤·)) := List.mem_sublists.mp (List.mem_toFinset.mp hy)
      intro z hz
      simpa using S.subset hz
    refine ⟨zs,n,fun _ hz=>lowG _ (sub _ hz),?_,T,N⟩
    by_contra bN
    obtain ⟨i,_,bad⟩:=N 0
    exact bad (by
      have eq : zs.map (replaceAt b (B i))=zs := (List.map_congr_left (g:=id)
        (fun z hz=>show replaceAt b (B i) z=z from if_neg (fun eq : z=b=>bN (eq ▸ hz)))).trans (List.map_id _)
      simpa only [eq] using T)
  exact (N H).elim

#print axioms matrix_basic_fixed_loss
end LogicUnity.CrossRepo.DotIClosureShiftNative
