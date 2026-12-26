import LogicUnity.CrossRepo.RoadDisplayWeak
import LogicUnity.CrossRepo.RawValidExpansion

namespace LogicUnity.CrossRepo.DotWidthFourDisplay

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.DisplayWidth

abbrev O := Ordinal.{0}

/-- The two final pins of a demand may be arbitrary old addresses.
The new copy uses the two mandatory fresh owner addresses. -/
structure Demand (N n : ℕ) where
  left : List ℕ
  b : ℕ
  c : ℕ
  l : ℕ
  inc : (left ++ [b,c]).Pairwise (·<·)
  range : c < N
  legal : Legal n (left.length+2) l

def Demand.row {N n:ℕ} (d:Demand N n) : Row := d.left ++ [d.b,d.c]
def Demand.source {N n:ℕ} (d:Demand N n) (p:ℕ) : Row×ℕ :=
  (d.left ++ [p+1,p+2],d.l)
def Demand.relay {N n:ℕ} (d:Demand N n) (p:ℕ) : Row×ℕ :=
  ([d.b,d.c,p+1,p+2,p+3],2)

theorem Demand.bc {N n:ℕ} (d:Demand N n) : d.b<d.c := by
  have t := (List.pairwise_append.mp d.inc).2.1
  simpa using t

theorem Demand.left_lt {N n:ℕ} (d:Demand N n) {x:ℕ} (h:x∈d.left) : x<d.b :=
  (List.pairwise_append.mp d.inc).2.2 x h d.b (by simp)

theorem Demand.le_bound {N n p:ℕ} (d:Demand N n) (hN:N≤p+1) : d.c<p+1 :=
  d.range.trans_le hN

theorem Demand.source_at {N n p:ℕ} (d:Demand N n) (hN:N≤p+1) :
    RowAt (p+1) (d.source p) := by
  have bc := d.bc
  have cp := d.le_bound hN
  have hinc : d.left.Pairwise (·<·) := (List.pairwise_append.mp d.inc).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (d.left++[p+1,p+2]).Pairwise (·<·)
    rw [List.pairwise_append]
    refine ⟨hinc,by simp,?_⟩
    intro x hx y hy
    have xb := d.left_lt hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl <;> omega
  · simpa [Demand.source] using d.legal.1
  · simp [Demand.source,fromEnd,List.getD_eq_getElem?,List.getElem?_append_right]
  · simp [Demand.source,fromEnd,List.getD_eq_getElem?,List.getElem?_append_right]
  · simpa [Demand.source] using d.legal.2.2

theorem Demand.relay_at {N n p:ℕ} (d:Demand N n) (hN:N≤p+1) :
    RowAt (p+2) (d.relay p) := by
  have bc := d.bc
  have cp := d.le_bound hN
  refine ⟨?_,by change 3≤5; decide,rfl,rfl,by change StepAllowed 5 2; exact Or.inl ⟨rfl,rfl⟩⟩
  simp [Demand.relay,Increasing,List.pairwise_cons]
  omega

theorem Demand.extend_valid {N n:ℕ} (d:Demand N n) {P:Pat} (v:Valid P)
    (hN:N≤P.length+1) : Valid (P++[d.source P.length,d.relay P.length]) := by
  have h1 := valid_snoc v (d.source_at hN)
  have h2 := valid_snoc h1 (r:=d.relay P.length) (by
    simpa using d.relay_at hN)
  simpa [List.append_assoc] using h2

theorem cert_prefix {P Q:Pat} {S:Sys O} {θ:ℕ→O} (c:Cert S (P++Q) θ) :
    Cert S P θ := by
  refine ⟨fun i j ij hj => c.mono i j ij (by simp; omega),?_⟩
  intro r hr
  exact c.rows r (List.mem_append_left _ hr)

/-- A single actual width-five relay, not an assumed property of the system,
pins the last two addresses of the lifted demand and fixes every other one. -/
theorem Demand.realized {N n p:ℕ} (d:Demand N n) (hN:N≤p+1)
    {P:Pat} {S:Sys O} {θ:ℕ→O} (cc:Cert S P θ)
    (sz:p+3≤P.length+1)
    (src:d.source p∈P) (rel:d.relay p∈P) :
    S.Fact (d.row.map θ) d.l := by
  classical
  have bc := d.bc
  have cp := d.le_bound hN
  have hbc : θ d.b < θ d.c := cc.mono _ _ bc (by omega)
  have hcp : θ d.c < θ (p+1) := cc.mono _ _ cp (by omega)
  have hpq : θ (p+1) < θ (p+2) := cc.mono _ _ (by omega) (by omega)
  have hqr : θ (p+2) < θ (p+3) := cc.mono _ _ (by omega) sz
  have lowx : ∀ x∈d.left, θ x<θ d.b := fun x hx =>
    cc.mono _ _ (d.left_lt hx) (by omega)
  let F : Finset O := (d.left.map θ).toFinset ∪ {θ (p+1),θ (p+2)}
  have mem1 : θ (p+1)∈F := by simp [F]
  have mem2 : θ (p+2)∈F := by simp [F]
  have memL : ∀ x∈d.left, θ x∈F := fun x hx =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))
  have lowF : ∀ x∈F,x<θ (p+3) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact (lowx y hy).trans (hbc.trans (hcp.trans (hpq.trans hqr)))
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      exacts [hpq.trans hqr,hqr]
  have r : S.Fact ([θ d.b,θ d.c,θ (p+1),θ (p+2)]++[θ (p+3)]) 2 := by
    simpa [Demand.relay] using cc.rows _ rel
  obtain ⟨g,_,fix,pin,keep⟩ := S.reflect _ _ _ r F lowF
  have p1 : g (θ (p+1))=θ d.b := pin 0 _ _ (by simp) (by simp) mem1
  have p2 : g (θ (p+2))=θ d.c := pin 1 _ _ (by simp) (by simp) mem2
  have fx : ∀ x∈d.left,g (θ x)=θ x := by
    intro x hx
    apply fix _ (memL x hx)
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    exacts [lowx x hx,(lowx x hx).trans hbc,(lowx x hx).trans (hbc.trans hcp),
      (lowx x hx).trans (hbc.trans (hcp.trans hpq))]
  have st : S.Fact ((d.left++[p+1,p+2]).map θ) d.l := cc.rows _ src
  have st' := keep _ _ st (by
    intro x hx
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with hx|rfl|rfl
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact memL y hy
    · exact mem1
    · exact mem2)
  simp only [List.map_append,List.map_cons,List.map_nil,p1,p2] at st'
  have eq : (d.left.map θ).map g=d.left.map θ := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => fx x hx
  rw [eq] at st'
  simpa [Demand.row] using st'

/-- Extend any already valid tape to realize a finite family of demands,
with simultaneous certification by one system. -/
theorem encode_demands {N n:ℕ} (hn:5≤n) (D:List (Demand N n))
    {Q:Pat} (v:Valid Q) (hN:N≤Q.length+1)
    (w:∀ r∈Q,r.1.length≤n) :
    ∃ P:Pat, Valid P ∧ (∀ r∈P,r.1.length≤n) ∧ Q<+:P ∧
      Q.length≤P.length ∧
      ∀ (S:Sys O) (θ:ℕ→O), Cert S P θ →
        ∀ d∈D,S.Fact (d.row.map θ) d.l := by
  induction D with
  | nil => exact ⟨Q,v,w,List.prefix_rfl,le_rfl,by simp⟩
  | cons d D ih =>
    obtain ⟨P,vP,wP,pre,len,real⟩ := ih
    have NP : N≤P.length+1 := hN.trans (by omega)
    let R := P++[d.source P.length,d.relay P.length]
    refine ⟨R,d.extend_valid vP NP,?_,pre.trans (List.prefix_append ..),by simp [R];omega,?_⟩
    · intro r hr
      simp only [R,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with hr|rfl|rfl
      · exact wP r hr
      · simpa [Demand.source] using d.legal.2.1
      · simpa [Demand.relay] using hn
    · intro S θ c x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact x.realized NP c (by simp [R])
          (by simp [R]) (by simp [R])
      · exact real S θ (cert_prefix c) _ hx

#print axioms Demand.extend_valid
#print axioms Demand.realized
#print axioms encode_demands
end LogicUnity.CrossRepo.DotWidthFourDisplay
