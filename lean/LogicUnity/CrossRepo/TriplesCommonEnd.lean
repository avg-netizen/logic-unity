import LogicUnity.CrossRepo.TriplesNextMiddle
import LogicUnity.CrossRepo.TriplesTttfAndOmission

/-! One-start tables of any size whose chosen rows all end at the same point. Lean by Astra (6.3 high), 2026-12-17. -/
namespace LogicUnity.CrossRepo.TriplesCommonEnd
open ReflectionCertificates.RecursiveTriples TriplesNextMiddle TriplesLimitRoof
open RoadmapTriples TriplesTttfAndOmission

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b d e p q u v w : Ω} {n : ℕ}

/-- A clique with first point a and external common roof d. -/
def Block (n : ℕ) (a d : Ω) : Prop :=
  ∃ X : Fin (n+3) → Ω, X 0 = a ∧ StrictMono X ∧ (∀ i, X i < d) ∧
    ∀ i j, i < j → T (X i) (X j) d

theorem transport (B : Block n a d) (row : T u v w) (dw : d < w) :
    ∃ a' d', Block n a' d' ∧ d' < v ∧ (a = u → a' < a) ∧
      (a < u → a' = a) ∧ (d ≤ v → d' ≤ u) := by
  classical
  obtain ⟨X,h0,inc,low,cl⟩ := B
  obtain ⟨uv,vw,r⟩ := (unfold_T ..).mp row
  let F := insert v (insert d (insert u (Finset.univ.image X)))
  have m (i) : X i ∈ F := by simp [F]
  have ma : a ∈ F := h0 ▸ m 0
  have md : d ∈ F := by simp [F]
  have mv : v ∈ F := by simp [F]
  obtain ⟨f,fm,ff,fp,fb,fk⟩ := r F (by
    intro z hz
    simp only [F,Finset.mem_insert,Finset.mem_image] at hz
    rcases hz with rfl|rfl|rfl|⟨i,_,rfl⟩
    exacts [vw,dw,uv.trans vw,(low i).trans dw])
  refine ⟨f a,f d,⟨f ∘ X,congrArg f h0,fun i j ij => fm _ (m i) _ (m j) (inc ij),
    fun i => fm _ (m i) _ md (low i),
    fun i j ij => (fk _ (m i) _ (m j) _ md ⟨dw,cl i j ij⟩).2⟩,fb d md,?_,ff a ma,?_⟩
  · rintro rfl
    exact (fm _ ma _ mv uv).trans_eq (fp mv)
  · intro dv
    rcases dv.eq_or_lt with rfl|l
    · exact (fp mv).le
    · exact ((fm _ md _ mv l).trans_eq (fp mv)).le

theorem last_cover (B : Block n a d) (minD : ∀ z < d, ¬ Block n a z) :
    ∃ z, z ⋖ d := by
  obtain ⟨X,h0,inc,low,cl⟩ := B
  let l := Fin.last (n+2)
  refine ⟨X l,low l,fun z lz zd => minD z zd ⟨X,h0,inc,?_,?_⟩⟩
  · exact fun i => (inc.monotone (Fin.le_last i)).trans_lt lz
  · exact fun i j ij => top_down (cl i j ij) ((inc.monotone (Fin.le_last j)).trans_lt lz) zd

/-- In each gap use either a successor or the least middle that reaches d. -/
theorem slot (ap : a < p) (pq : p < q) (hq : T q u d)
    (hp : T a p d) (aq : T a q d) (P : Prop) :
    ∃ y, p < y ∧ y ≤ q ∧ (P → T a y d) ∧ (¬ P → ∀ z, ¬ T a y z) ∧
      ∀ v w, q < v → v < d → ¬ T y v w := by
  classical
  obtain ⟨qu,ud,_⟩ := (unfold_T ..).mp hq
  by_cases h : P
  · obtain ⟨y,⟨py,ay⟩,least⟩ := wellFounded_lt.has_min {z | p < z ∧ T a z d} ⟨q,pq,aq⟩
    have yq := not_lt.mp (least q ⟨pq,aq⟩)
    refine ⟨y,py,yq,fun _ => ay,fun no => (no h).elim,?_⟩
    intro v w qv vd trip
    obtain ⟨yv,vw,r⟩ := (unfold_T ..).mp trip
    obtain ⟨f,fm,ff,fp,_,fk⟩ := r {a,p,y,v} (by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      exacts [ap.trans (py.trans (yv.trans vw)),py.trans (yv.trans vw),yv.trans vw,vw])
    have fy := (fm y (by simp) v (by simp) yv).trans_eq (fp (by simp))
    have pf := fm p (by simp) y (by simp) py
    rw [ff p (by simp) py] at pf
    have t := (fk a (by simp) y (by simp) v (by simp) ⟨vw,top_down ay yv vd⟩).2
    rw [ff a (by simp) (ap.trans py),fp (by simp)] at t
    have tw := fixedPair trip t
    exact least _ ⟨pf,fixedPair hq (top_down tw (fy.trans_le yq) (qv.trans vw))⟩ fy
  · obtain ⟨y,py,least⟩ := wellFounded_lt.has_min {z | p < z} ⟨q,pq⟩
    have cov : p ⋖ y := ⟨py,fun z pz zy => least z pz zy⟩
    have yq := not_lt.mp (least q pq)
    exact ⟨y,py,yq,fun yes => (h yes).elim,
      fun _ _ => wide_blocks_next cov hp (yq.trans_lt (qu.trans ud)),
      fun _ _ _ _ => no_succ_start cov⟩

/-- Zero-based indices. Every chosen row before n ends at b n, and all
other rows are empty. The sequence can continue arbitrarily far. -/
theorem common_end [NoMaxOrder Ω] (n : ℕ) (J : Set ℕ)
    (Y : Fin (n+4) → Ω) (mono : StrictMono Y)
    (windows : ∀ i : ℕ, (h : i + 2 < n+4) →
      T (Y ⟨i, by omega⟩) (Y ⟨i + 1, by omega⟩) (Y ⟨i + 2, h⟩)) :
    ∃ (a : Ω) (b : ℕ → Ω), StrictMono b ∧ (∀ i, a < b i) ∧
      (∀ i j, T a (b i) (b j) ↔ i ∈ J ∧ i < j ∧ j ≤ n) ∧
      (∀ i j k, ¬ T (b i) (b j) (b k)) := by
  classical
  have cl := consec_finite_is_clique Y mono windows
  have init : Block n (Y 0) (Y (Fin.last (n+3))) :=
    ⟨fun i => Y i.castSucc,rfl,mono.comp Fin.strictMono_castSucc,
      fun i => mono (Fin.castSucc_lt_last i),
      fun i j ij => cl _ _ _ (Fin.strictMono_castSucc ij) (Fin.castSucc_lt_last j)⟩
  obtain ⟨a,⟨d₀,h₀⟩,minA⟩ := wellFounded_lt.has_min {z | ∃ d, Block n z d} ⟨_,_,init⟩
  obtain ⟨d,B,minD⟩ := wellFounded_lt.has_min {z | Block n a z} ⟨d₀,h₀⟩
  change Block n a d at B
  obtain ⟨pred,cover⟩ := last_cover B (fun z zd h => minD z h zd)
  have stop {v w} (h : T a v w) : w ≤ d := by
    by_contra! dw
    obtain ⟨a',d',h',_,l,_,_⟩ := transport B h dw
    exact minA a' ⟨d',h'⟩ (l rfl)
  have bar {y v w} (ay : a < y) (yd : y < d) (dv : d ≤ v) (h : T y v w) : False := by
    obtain ⟨a',d',h',_,_,e,l⟩ := transport B h (dv.trans_lt ((unfold_T ..).mp h).2.1)
    rw [e ay] at h'
    exact minD d' h' ((l dv).trans_lt yd)
  obtain ⟨X,h0,inc,low,clX⟩ := B
  let L (i : Fin n) : Fin (n+3) := ⟨i.val+1,by omega⟩
  let R (i : Fin n) : Fin (n+3) := ⟨i.val+2,by omega⟩
  have al (i) : a < X (L i) := h0 ▸ inc (show 0 < L i by simp [L,Fin.lt_def])
  have atA (i) (hi : 0 < i) : T a (X i) d := h0 ▸ clX 0 i hi
  have slots (i : Fin n) := slot (al i) (inc (show L i < R i by simp [L,R,Fin.lt_def]))
    (clX (R i) (Fin.last (n+2)) (by simp [R,Fin.lt_def]))
    (atA (L i) (by simp [L,Fin.lt_def])) (atA (R i) (by simp [R,Fin.lt_def])) (i.val ∈ J)
  choose y hy using slots
  have yd (i) := (hy i).2.1.trans_lt (low _)
  have gap {i j : Fin n} (ij : i < j) : X (R i) < y j := by
    refine (inc.monotone ?_).trans_lt (hy j).1
    simp only [L,R,Fin.le_def]
    omega
  have next (z : Ω) : ∃ w, z ⋖ w := by
    obtain ⟨w,zw,m⟩ := wellFounded_lt.has_min {w | z < w} (exists_gt z)
    exact ⟨w,zw,fun t zt tw => m t zt tw⟩
  choose g hg using next
  let tail (i : ℕ) := g^[i] d
  have step (i) : tail i ⋖ tail (i+1) := by
    simp only [tail,Function.iterate_succ_apply']
    exact hg _
  have ti : StrictMono tail := strictMono_nat_of_lt_succ fun i => (step i).lt
  have dt (i) : d ≤ tail i := ti.monotone (Nat.zero_le i)
  let b (i : ℕ) := if h : i < n then y ⟨i,h⟩ else tail (i-n)
  have bd (i) (hi : i < n) : b i = y ⟨i,hi⟩ := dif_pos hi
  have db (i) (hi : n ≤ i) : b i = tail (i-n) := dif_neg (not_lt.mpr hi)
  have bn : b n = d := by rw [db n le_rfl,Nat.sub_self]; rfl
  have bi : StrictMono b := by
    intro i j ij
    by_cases hj : j < n
    · rw [bd i (by omega),bd j hj]
      exact (hy _).2.1.trans_lt (gap ij)
    rw [db j (by omega)]
    by_cases hi : i < n
    · rw [bd i hi]
      exact (yd _).trans_le (dt _)
    rw [db i (by omega)]
    exact ti (by omega)
  have ad : a < d := h0 ▸ low 0
  have ab (i) : a < b i := by
    by_cases hi : i < n
    · rw [bd i hi]
      exact (al _).trans (hy _).1
    rw [db i (by omega)]
    exact ad.trans_le (dt _)
  refine ⟨a,b,bi,ab,?_,?_⟩
  · intro i j
    constructor
    · intro t
      have ij := bi.lt_iff_lt.mp ((unfold_T ..).mp t).2.1
      have jn := bi.le_iff_le.mp ((stop t).trans_eq bn.symm)
      refine ⟨?_,ij,jn⟩
      rw [bd i (by omega)] at t
      exact by_contra fun no => (hy _).2.2.2.1 no _ t
    · rintro ⟨m,ij,jn⟩
      have hi : i < n := by omega
      have h : T a (b i) d := by rw [bd i hi]; exact (hy _).2.2.1 m
      rcases jn.eq_or_lt with rfl|jl
      · rwa [bn]
      · exact top_down h (bi ij) ((bi jl).trans_eq bn)
  · intro i j k t
    have ij := bi.lt_iff_lt.mp ((unfold_T ..).mp t).1
    by_cases hi : i < n
    · by_cases hj : j < n
      · rw [bd i hi,bd j hj] at t
        exact (hy ⟨i,hi⟩).2.2.2.2 _ _ (gap (show (⟨i,hi⟩ : Fin n) < ⟨j,hj⟩ from ij)) (yd _) t
      · exact bar (ab i) ((bi hi).trans_eq bn) (bn.ge.trans (bi.monotone (by omega))) t
    rw [db i (by omega)] at t
    cases e : i-n with
    | zero => rw [e] at t; exact no_succ_start cover t
    | succ l => rw [e] at t; exact no_succ_start (step l) t

end LogicUnity.CrossRepo.TriplesCommonEnd
#print axioms LogicUnity.CrossRepo.TriplesCommonEnd.common_end
