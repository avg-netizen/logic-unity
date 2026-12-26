import LogicUnity.CrossRepo.DotWidthFourDisplayConverse

namespace LogicUnity.CrossRepo.DotWidthFourDisplay

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.DisplayWidth

/-- Single-pin roof lowering by a genuine triple fact. -/
theorem lower_last {S:Sys O} {A:List O} {a b c:O} {l:ℕ}
    (ab:a<b) (bc:b<c) (lo:∀ x∈A,x<a)
    (r:S.Fact [a,b,c] 1) (f:S.Fact (A++[b]) l) :
    S.Fact (A++[a]) l := by
  classical
  let F := A.toFinset ∪ {b}
  have mb : b∈F := by simp [F]
  have ma : ∀ x∈A,x∈F := fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  have fl : ∀ x∈F,x<c := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (lo x (List.mem_toFinset.mp h)).trans (ab.trans bc)
    · obtain rfl := Finset.mem_singleton.mp h
      exact bc
  obtain ⟨g,_,fix,pin,keep⟩ := S.reflect [a,b] c 1 r F fl
  have gb : g b=a := pin 0 _ _ (by simp) (by simp) mb
  have ga : ∀ x∈A,g x=x := by
    intro x hx
    apply fix _ (ma x hx)
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    exacts [lo x hx,(lo x hx).trans ab]
  have e : A.map g=A := by
    conv_rhs => rw [←List.map_id A]
    exact List.map_congr_left fun x hx => ga x hx
  have t := keep _ _ f (by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact ma x h
    · simpa using (List.mem_singleton.mp h ▸ mb : x∈F))
  simpa [List.map_append,e,gb] using t

/-- Two adjacent targets lowered one step, but no suitable row is needed.
The four-entry fact shifts b→a and c→b, fixing the earlier entries. -/
theorem lower_pair {S:Sys O} {A:List O} {a b c e:O} {l:ℕ}
    (ab:a<b) (bc:b<c) (ce:c<e) (lo:∀ x∈A,x<a)
    (r:S.Fact [a,b,c,e] 1) (f:S.Fact (A++[b,c]) l) :
    S.Fact (A++[a,b]) l := by
  classical
  let F := A.toFinset ∪ {b,c}
  have mb : b∈F := by simp [F]
  have mc : c∈F := by simp [F]
  have ma : ∀ x∈A,x∈F := fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
  have fl : ∀ x∈F,x<e := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (lo x (List.mem_toFinset.mp h)).trans (ab.trans (bc.trans ce))
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      exacts [bc.trans ce,ce]
  obtain ⟨g,_,fix,pin,keep⟩ := S.reflect [a,b,c] e 1 r F fl
  have gb : g b=a := pin 0 _ _ (by simp) (by simp) mb
  have gc : g c=b := pin 1 _ _ (by simp) (by simp) mc
  have ga : ∀ x∈A,g x=x := by
    intro x hx
    apply fix _ (ma x hx)
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    exacts [lo x hx,(lo x hx).trans ab,(lo x hx).trans (ab.trans bc)]
  have eq : A.map g=A := by
    conv_rhs => rw [←List.map_id A]
    exact List.map_congr_left fun x hx => ga x hx
  have t := keep _ _ f (by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact ma x h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      exacts [mb,mc])
  simpa [List.map_append,eq,gb,gc] using t

/-- Four rows: the lifted demand, two adjacent-pin shifts, and an auxiliary
triple. Every extra row is of width at most four. -/
def Demand.plain {N n:ℕ} (d:Demand N n) (p:ℕ) : Pat :=
  [d.source p,([d.b,p+1,p+2,p+3],1),
    ([d.c,p+3,p+4],1),([p+1,p+3,p+4,p+5],1)]

theorem Demand.plain_valid {N n:ℕ} (d:Demand N n) {P:Pat} (v:Valid P)
    (hN:N≤P.length+1) :
    Valid (P++d.plain P.length) := by
  set p := P.length
  have cp : d.c<p+1 := d.le_bound hN
  have bp : d.b<p+1 := d.bc.trans cp
  have t1 := valid_snoc v (d.source_at hN)
  have t2 : RowAt ((P++[d.source p]).length+1) ([d.b,p+1,p+2,p+3],1) := by
    refine ⟨?_,by change 3≤4; decide,?_,?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · simp [Increasing,List.pairwise_cons] <;> omega
    · simp [fromEnd,p] <;> omega
    · simp [fromEnd,p] <;> omega
  have u2 := valid_snoc t1 t2
  have t3 : RowAt (((P++[d.source p])++[([d.b,p+1,p+2,p+3],1)]).length+1)
      ([d.c,p+3,p+4],1) := by
    refine ⟨?_,by change 3≤3; decide,?_,?_,by change StepAllowed 3 1; exact Or.inl ⟨rfl,rfl⟩⟩
    · simp [Increasing,List.pairwise_cons] <;> omega
    · simp [fromEnd,p] <;> omega
    · simp [fromEnd,p] <;> omega
  have u3 := valid_snoc u2 t3
  have t4 : RowAt ((((P++[d.source p])++[([d.b,p+1,p+2,p+3],1)])++
      [([d.c,p+3,p+4],1)]).length+1) ([p+1,p+3,p+4,p+5],1) := by
    refine ⟨?_,by change 3≤4; decide,?_,?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · simp [Increasing,List.pairwise_cons] <;> omega
    · simp [fromEnd,p] <;> omega
    · simp [fromEnd,p] <;> omega
  have u4 := valid_snoc u3 t4
  simpa [Demand.plain,List.append_assoc,p] using u4

theorem Demand.plain_width {N n p:ℕ} (d:Demand N n) (hn:4≤n) :
    ∀ r∈d.plain p,r.1.length≤n := by
  intro r hr
  simp only [Demand.plain,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · simpa [Demand.source] using d.legal.2.1
  · exact hn
  · change 3≤n;omega
  · exact hn

/-- The second shift creates the triple that lowers the intermediate roof.
This is an actual positive fact, not a subrow axiom. -/
theorem Demand.plain_realized {N n p:ℕ} (d:Demand N n) (hN:N≤p+1)
    {P:Pat} {S:Sys O} {θ:ℕ→O} (cert:Cert S P θ)
    (sz:p+5≤P.length+1) (mem:∀ r∈d.plain p,r∈P) :
    S.Fact (d.row.map θ) d.l := by
  have bc := d.bc
  have cp := d.le_bound hN
  have get (i j:ℕ) (ij:i<j) (j5:j≤p+5) := cert.mono i j ij (j5.trans sz)
  have lo : ∀ x∈d.left.map θ,x<θ d.b := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact get _ _ (d.left_lt hy) (by omega)
  have st : S.Fact ((d.left.map θ)++[θ (p+1),θ (p+2)]) d.l := by
    simpa [Demand.source] using cert.rows (d.source p) (mem _ (by simp [Demand.plain]))
  have r1 : S.Fact [θ d.b,θ (p+1),θ (p+2),θ (p+3)] 1 := by
    simpa using cert.rows (([d.b,p+1,p+2,p+3],1):Row×ℕ) (mem _ (by simp [Demand.plain]))
  have r2 : S.Fact [θ d.c,θ (p+3),θ (p+4)] 1 := by
    simpa using cert.rows (([d.c,p+3,p+4],1):Row×ℕ) (mem _ (by simp [Demand.plain]))
  have r3 : S.Fact [θ (p+1),θ (p+3),θ (p+4),θ (p+5)] 1 := by
    simpa using cert.rows (([p+1,p+3,p+4,p+5],1):Row×ℕ) (mem _ (by simp [Demand.plain]))
  have stage1 := lower_pair (get _ _ (by omega) (by omega)) (get _ _ (by omega) (by omega))
    (get _ _ (by omega) (by omega)) lo r1 st
  have mid := lower_pair (get _ _ (by omega) (by omega)) (get _ _ (by omega) (by omega))
    (get _ _ (by omega) (by omega))
    (A:=[θ d.c]) (l:=1) (by simpa using get _ _ cp (by omega)) r3 (by simpa using r2)
  have last : S.Fact ((d.left.map θ++[θ d.b])++[θ d.c]) d.l :=
    lower_last (get d.c (p+1) cp (by omega)) (get (p+1) (p+3) (by omega) (by omega)) (by
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact (lo x hx).trans (get _ _ bc (by omega))
      · rw [List.mem_singleton.mp hx]
        exact get _ _ bc (by omega)) (by simpa using mid) (by simpa [List.append_assoc] using stage1)
  simpa [Demand.row,List.append_assoc] using last

/-- The same encoding with no new width-five rows, hence applicable even
to width four and to width constraints on the auxiliary rows themselves. -/
theorem encode_plain_demands {N n:ℕ} (hn:4≤n) (D:List (Demand N n))
    {Q:Pat} (v:Valid Q) (hN:N≤Q.length+1) (w:∀ r∈Q,r.1.length≤n) :
    ∃ P:Pat, Valid P ∧ (∀ r∈P,r.1.length≤n) ∧ Q<+:P ∧
      Q.length≤P.length ∧
      ∀ (S:Sys O) (θ:ℕ→O), Cert S P θ →
        ∀ d∈D,S.Fact (d.row.map θ) d.l := by
  induction D with
  | nil => exact ⟨Q,v,w,List.prefix_rfl,le_rfl,by simp⟩
  | cons d D ih =>
    obtain ⟨P,vP,wP,pre,len,real⟩ := ih
    have NP : N≤P.length+1 := hN.trans (by omega)
    let R := P++d.plain P.length
    refine ⟨R,d.plain_valid vP NP,?_,pre.trans (List.prefix_append ..),by simp [R];omega,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr|hr
      · exact wP r hr
      · exact d.plain_width hn _ hr
    · intro S θ cert x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact x.plain_realized NP cert (by simp [R,Demand.plain])
          (by intro r hr; exact List.mem_append_right _ hr)
      · exact real S θ (cert_prefix cert) _ hx

#print axioms lower_last
#print axioms lower_pair
#print axioms Demand.plain_valid
#print axioms Demand.plain_realized
#print axioms encode_plain_demands
end LogicUnity.CrossRepo.DotWidthFourDisplay
