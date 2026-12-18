import LogicUnity.CrossRepo.DotRelativeCanonicalHost
import LogicUnity.CrossRepo.RelativeRowTwoLaws

namespace LogicUnity.CrossRepo.DotLinkSixRelativeWall
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel2_le_rel1 rel1_spec)
open DotWilkenHeight RelativeKappaWallRecurrence DotRelativeCanonicalHost
open RnKappaIndex (IsLh)
open RnCarlson2016Part1Sec2

/-- At any positive base and any finite length at least two, the first
chain is itself the full finite witness to its row-one component wall. -/
theorem least_relative_chain_is_witnessed_wall {ρ t : O} (p : 0<ρ) {d : ℕ}
    (least : IsLeast {z : O | RelativeChainTop ρ d z} t) :
    IsLh (rel1 ρ) (relRoot ρ t) t ∧ RelWitnessed ρ t := by
  obtain ⟨f,S,E,last⟩ := least.1
  let Z := Finset.univ.image f
  have mem (i : Fin (d+2)) : f i∈Z := Finset.mem_image_of_mem f (Finset.mem_univ i)
  have range (z : O) (hz : z∈Z) : ∃ i, f i=z := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.1 hz
    exact ⟨i,e⟩
  have tm : t∈Z := last ▸ mem (nativeChainLast (n:=d))
  have cl : IsRhoClosed ρ (↑Z : Set O) := by
    apply (lemma_2_2_3_f0 p).2
    intro z hz
    change z∈Z at hz
    obtain ⟨i,rfl⟩ := range z hz
    rw [(fOp_zero_eq_self_iff_dvd p).2 (relative_chain_positive_grid p S E i).2]
    exact hz
  have upper (z : O) (hz : z∈Z) : z≤t := by
    obtain ⟨i,rfl⟩ := range z hz
    exact (S.monotone (nativeChain_le_last i)).trans_eq last
  have minimal (g : O→O) (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Z : Set O) g) :
      t≤g t := by
    apply least.2
    refine ⟨g ∘ f,fun i j ij => G.2.1.1 (mem i) (mem j) (S ij),
      fun i j ij => (G.2.2 _ (mem i) _ (mem j)).2 (E i j ij),?_⟩
    exact congrArg g last
  refine ⟨⟨relRoot_reaches ρ t,?_⟩,⟨Z,cl,tm,upper,minimal⟩⟩
  intro b B
  by_contra! tb
  have zB (z : O) (hz : z∈Z) : relRoot ρ t≤z ∧ z<b := by
    obtain ⟨i,rfl⟩ := range z hz
    have R := rel2_le_rel1 (E i (nativeChainLast (n:=d)) (nativeChain_le_last i))
    exact ⟨relRoot_le (last ▸ R),(upper _ hz).trans_lt tb⟩
  obtain ⟨g,G,_,bound,_⟩ := (rel1_spec.1 B).2 ∅ Z (by simp) zB (by simpa using cl)
  have ht := minimal g (by simpa using G.1)
  exact (bound t tm).not_ge ((relRoot_le (rel1_refl ρ t)).trans ht)

/-- Every canonical relative chain root has bounded, witnessed reach.
The least chain at the base is a certificate, not an appeal to a
supplied bound on exceptional roots. -/
theorem canonical_host_has_witnessed_wall {ρ c : O} (p : 0<ρ) {d : ℕ}
    (C : CanonicalHost ρ c d) :
    ∃ t, IsLeast {z : O | RelativeChainTop ρ d z} t ∧
      IsLh (rel1 ρ) c t ∧ RelWitnessed ρ t := by
  obtain ⟨u,U,cu⟩ := C.witness
  let Z : Set O := {z : O | RelativeChainTop ρ d z}
  have least : IsLeast Z (sInf Z) :=
    ⟨csInf_mem ⟨u,U⟩,fun z hz => csInf_le' (s:=Z) hz⟩
  have ck : c=relRoot ρ (sInf Z) :=
    (C.first _ least.1).antisymm ((relative_root_mono ρ (least.2 U)).trans (relRoot_le cu))
  exact ⟨sInf Z,least,ck.symm ▸ (least_relative_chain_is_witnessed_wall p least)⟩

/-- Each vertex of a first chain has the first chain top as its
exact row-two reach. The witnessed row-one wall gives the upper bound
without any ε-clipping or formula for μ. -/
theorem least_relative_chain_second_walls {ρ t : O} (p : 0<ρ) {d : ℕ}
    (least : IsLeast {z : O | RelativeChainTop ρ d z} t)
    {f : Fin (d+2)→O} (E : ∀ i j, i≤j → rel2 ρ (f i) (f j))
    (last : f (nativeChainLast (n:=d))=t) (i : Fin (d+2)) :
    IsGreatest {z : O | rel2 ρ (f i) z} t := by
  have reach : rel2 ρ (f i) t := last ▸ E i _ (nativeChain_le_last i)
  have root := relRoot_reaches ρ t
  have cr : rel1 ρ (relRoot ρ t) (f i) :=
    relative_first_between (relRoot_le (rel2_le_rel1 reach))
      (DotAnswerCoreWall.rel2_le reach) root
  refine ⟨reach,?_⟩
  intro z rz
  exact (least_relative_chain_is_witnessed_wall p least).1.2
    (relative_first_trans p cr (rel2_le_rel1 rz))

/-- A first chain starts at the least row-two predecessor of its top.
An earlier row-two predecessor could be prepended and the final node
dropped, contradicting minimality of the top. -/
theorem least_relative_chain_starts_at_second_root {ρ t : O} (p : 0<ρ) {d : ℕ}
    (least : IsLeast {z : O | RelativeChainTop ρ d z} t)
    {f : Fin (d+2)→O} (S : StrictMono f)
    (E : ∀ i j, i≤j → rel2 ρ (f i) (f j))
    (last : f (nativeChainLast (n:=d))=t)
    {s : O} (st : rel2 ρ s t) : f (nativeChainFirst (n:=d))≤s := by
  by_contra! hs
  let g : Fin (d+2)→O := Fin.cases s (fun i : Fin (d+1) => f i.castSucc)
  have M : StrictMono g := by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ h).elim
      | succ j =>
        change s<f j.castSucc
        exact hs.trans_le (S.monotone (nativeChainFirst_le _))
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) h).elim
      | succ j =>
        change f i.castSucc<f j.castSucc
        exact S (Fin.castSucc_lt_castSucc_iff.2 (Fin.succ_lt_succ_iff.1 h))
  have R : ∀ i j, i≤j → rel2 ρ (g i) (g j) := by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact rel2_refl ρ s
      | succ j =>
        change rel2 ρ s (f j.castSucc)
        exact RelativeRowTwoLaws.rel2_respects p
          (hs.le.trans (S.monotone (nativeChainFirst_le _))) st
          (rel2_le_rel1 (last ▸ E _ _ (nativeChain_le_last _)))
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Nat.not_succ_le_zero _ h).elim
      | succ j =>
        change rel2 ρ (f i.castSucc) (f j.castSucc)
        exact E _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.succ_le_succ_iff.1 h))
  have G : RelativeChainTop ρ d (g nativeChainLast) := ⟨g,M,R,rfl⟩
  have smaller : g (nativeChainLast (n:=d))<t := by
    change f (Fin.last d).castSucc<t
    exact (S (Fin.castSucc_lt_last (Fin.last d))).trans_eq last
  exact smaller.not_ge (least.2 G)

/-- If the next-length chain exists, its first component starts
strictly beyond the preceding chain's exact wall. Thus relative roots
and walls interlace, at any positive base, without a chart hypothesis. -/
theorem least_relative_chain_walls_interlace {ρ t u : O} (p : 0<ρ) {d : ℕ}
    (A : IsLeast {z : O | RelativeChainTop ρ d z} t)
    (B : IsLeast {z : O | RelativeChainTop ρ (d+1) z} u) :
    t<relRoot ρ u ∧ relRoot ρ u≤u := by
  obtain ⟨f,S,E,last⟩ := B.1
  let g : Fin (d+2)→O := fun i => f i.castSucc
  have T : RelativeChainTop ρ d (g nativeChainLast) :=
    ⟨g,fun i j h=>S (Fin.castSucc_lt_castSucc_iff.2 h),
      fun i j h=>E _ _ (Fin.castSucc_le_castSucc_iff.2 h),rfl⟩
  have tu : t<u := (A.2 T).trans_lt
    ((S (Fin.castSucc_lt_last (Fin.last (d+1)))).trans_eq last)
  have inc := relative_root_mono ρ tu.le
  have diff : relRoot ρ t<relRoot ρ u := inc.lt_of_ne (by
    intro h
    exact tu.not_ge ((least_relative_chain_is_witnessed_wall p A).1.2
      (h.symm ▸ relRoot_reaches ρ u)))
  refine ⟨?_,relRoot_le (rel1_refl ρ u)⟩
  by_contra! rt
  exact RelativeMinShift.no_rel1_across_min1 (relRoot_minimal p) diff rt
    (relRoot_reaches ρ t)

#print axioms least_relative_chain_is_witnessed_wall
#print axioms canonical_host_has_witnessed_wall
#print axioms least_relative_chain_second_walls
#print axioms least_relative_chain_starts_at_second_root
#print axioms least_relative_chain_walls_interlace
end LogicUnity.CrossRepo.DotLinkSixRelativeWall
