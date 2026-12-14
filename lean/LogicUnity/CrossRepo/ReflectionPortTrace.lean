import LogicUnity.CrossRepo.ReflectionPortFusion
import LogicUnity.CrossRepo.ReflectionBaseCanonical

/-! A stationary-trace proof only needs an abstract normal positivity
predicate. It does not require traces of every stationary set. The
transitivity of ports is what returns the chosen fiber to the current
candidate set, even if the trace itself leaves that set. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.PortTrace

open RecursiveTriples BaseConstruction Ordinal Order
open LogicUnity.TrackA.Raw

variable {Ω : Type*} [LinearOrder Ω]

def Diagonal (A : Ω → Set Ω) : Set Ω :=
  {y | ∃ x < y, y ∈ A x}

def Candidates (P : Ω → Ω → Prop) (R : Set Ω) (K : List Ω) : Set Ω :=
  {y | y ∈ R ∧ ∀ x ∈ K, P x y}

/-- The uses of the reflection ideal, isolated from the set theory.
In an application `Trace S` consists of regular cuts in which `S`
is stationary, and `sample` meets the club of port predecessors there. -/
structure Supply (P : Ω → Ω → Prop) (R : Set Ω) where
  Positive : Set Ω → Prop
  Trace : Set Ω → Set Ω
  regular : Positive R
  upward : ∀ {S S' : Set Ω}, Positive S → S ⊆ S' → Positive S'
  inhabited : ∀ {S}, Positive S → S.Nonempty
  normal : ∀ A : Ω → Set Ω, Positive (Diagonal A) → ∃ x, Positive (A x)
  reflect : ∀ {S}, Positive S → Positive (Trace S)
  target : ∀ {S}, Trace S ⊆ R
  sample : ∀ {S y}, y ∈ Trace S → ∃ x ∈ S, x < y ∧ P x y

variable {P : Ω → Ω → Prop} {R : Set Ω}

theorem extend (H : Supply P R)
    (fuse : ∀ {x y z}, P x y → P y z → P x z) {K : List Ω}
    (good : H.Positive (Candidates P R K)) :
    ∃ x ∈ Candidates P R K, H.Positive (Candidates P R (x :: K)) := by
  let A (x : Ω) : Set Ω :=
    {y | x ∈ Candidates P R K ∧ y ∈ Candidates P R (x :: K)}
  have cover : H.Trace (Candidates P R K) ⊆ Diagonal A := by
    intro y hy
    obtain ⟨x,hx,xy,edge⟩ := H.sample hy
    refine ⟨x,xy,hx,H.target hy,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | old
    · exact edge
    · exact fuse (hx.2 q old) edge
  obtain ⟨x,hx⟩ := H.normal A (H.upward (H.reflect good) cover)
  obtain ⟨y,hy⟩ := H.inhabited hx
  exact ⟨x,hy.1,H.upward hx (fun _ h => h.2)⟩

private structure Stage (H : Supply P R) where
  points : List Ω
  good : H.Positive (Candidates P R points)

private noncomputable def next (H : Supply P R)
    (fuse : ∀ {x y z}, P x y → P y z → P x z) (S : Stage H) :
    {x : Ω // x ∈ Candidates P R S.points ∧
      H.Positive (Candidates P R (x :: S.points))} :=
  let e := extend H fuse S.good
  ⟨Classical.choose e,Classical.choose_spec e⟩

/-- Iterate in one ambient relation, without choosing a different
positive set at each height and then making a compactness inference. -/
theorem clique (H : Supply P R) (ord : ∀ {x y}, P x y → x < y)
    (fuse : ∀ {x y z}, P x y → P y z → P x z) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i, X i ∈ R) ∧ ∀ i j, i < j → P (X i) (X j) := by
  let S : ℕ → Stage H := Nat.rec ⟨[],by
    apply H.upward H.regular
    intro x hx
    exact ⟨hx,by simp⟩⟩ (fun _ K => ⟨(next H fuse K).val :: K.points,(next H fuse K).prop.2⟩)
  let X (i : ℕ) := (next H fuse (S i)).val
  have new (i : ℕ) : (S (i+1)).points = X i :: (S i).points := rfl
  have keep : ∀ i j, i < j → X i ∈ (S j).points := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih =>
      intro ij
      rw [new]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ij) with before | same
      · exact List.mem_cons_of_mem _ (ih before)
      · simp [same]
  have edge (i j : ℕ) (ij : i < j) : P (X i) (X j) :=
    (next H fuse (S j)).prop.1.2 _ (keep i j ij)
  exact ⟨X,fun _ _ ij => ord (edge _ _ ij),
    fun i => (next H fuse (S i)).prop.1.1,edge⟩

/-- Every increasing countable chart has a cofinal cut. The ambient
ordinal universe need not be bounded by the cardinal indexing the
ideal; only the chosen chart is used by the base constructor. -/
theorem ordinal_base_of_triangle_sequence {X : ℕ → Ordinal.{0}} (inc : StrictMono X)
    (tri : ∀ i j k, i < j → j < k → T (X i) (X j) (X k)) :
    ∃ a : Ordinal.{0}, ∃ S : Sys (PortConstruction.World (Set.Iio a)),
      ∃ θ, Cert S base θ := by
  classical
  let a := ⨆ i, X i
  have below (i : ℕ) : X i < a :=
    (inc (Nat.lt_succ_self i)).trans_le (Ordinal.le_iSup X (i+1))
  let Y (i : ℕ) : Set.Iio a := ⟨X i,below i⟩
  let U := Set.range Y
  have point (x : Set.Iio a) : ∃ i, x < Y i := by
    by_contra! h
    exact x.prop.not_ge (Ordinal.iSup_le fun i => h i)
  have C : Cofinal a U := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨Y 0,⟨0,rfl⟩,by simp⟩
    | insert x F _ ih =>
      obtain ⟨v,_,hv⟩ := ih
      obtain ⟨i,hi⟩ := point (max x v)
      refine ⟨Y i,⟨i,rfl⟩,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with hqx | hq
      · exact hqx.symm ▸ (le_max_left x v).trans_lt hi
      · exact (hv q hq).trans ((le_max_right x v).trans_lt hi)
  refine ⟨a,canonical_base_of_triangles C ?_ (lt_add_one a)
    (fun x xa => lt_add_one_iff.mp xa)⟩
  intro u hu v hv w hw uv vw
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  obtain ⟨k,rfl⟩ := hw
  exact tri i j k (inc.lt_iff_lt.mp uv) (inc.lt_iff_lt.mp vw)

theorem ordinal_base_of_port_trace {R : Set Ordinal.{0}} (H : Supply LongPair R) :
    ∃ a : Ordinal.{0}, ∃ S : Sys (PortConstruction.World (Set.Iio a)),
      ∃ θ, Cert S base θ := by
  obtain ⟨X,inc,_,all⟩ := clique H (fun h => h.1) LongPair.trans
  exact ordinal_base_of_triangle_sequence inc
    (fun i j k ij jk => (all i j ij).2 _ (inc jk))

end LogicUnity.CrossRepo.ReflectionCertificates.PortTrace

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.PortTrace.ordinal_base_of_port_trace
