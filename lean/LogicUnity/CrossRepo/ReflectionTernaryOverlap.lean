import LogicUnity.CrossRepo.ReflectionBaseLadder
import LogicUnity.CrossRepo.ReflectionBaseCanonical
import LogicUnity.CrossRepo.ReflectionRecursiveTriples
import LogicUnity.CrossRepo.ReflectionDiagramRecursion

/-! One overlapping elementary map of the capped canonical **ternary**
structures suffices for an infinite triangle clique. No nested sequence
of membership hulls is used. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.TernaryOverlap

open DiagramRecursion Ordinal Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

private noncomputable def asSys : Sys Ω where
  Fact := Act
  reflect := system.reflect
  pointer := by
    intro _ _ _ _ _ _ _ h
    obtain ⟨_,_,_,_,bad,_⟩ := h
    omega

private theorem act_sorted {xs : List Ω} {l : ℕ} (h : Act xs l) :
    xs.Pairwise (· < ·) ∧ l < xs.length := by
  obtain ⟨a,b,c,rfl,rfl,t⟩ := h
  obtain ⟨ab,bc,_⟩ := (unfold_T a b c).1 t
  simp [ab,bc,ab.trans bc]

omit [WellFoundedLT Ω] in
theorem reflect_stepOne_finite {R : Data Ω} {e c : Ω}
    (shaped : ∀ xs l, R xs l → xs.Pairwise (· < ·) ∧ l < xs.length)
    (f : Map R e c true) (F : Finset Ω) (bounded : ∀ x ∈ F, x ≤ c) :
    ∃ h : Ω → Ω,
      (∀ x ∈ F, h x ≤ e) ∧
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, ∀ p : Point e, (f.fn p).val = x → h x = p.val) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, R [x,y,z] 1 → R [h x,h y,h z] 1 := by
  classical
  let v (x : F) : Point c := ⟨x.val,bounded x.val x.prop⟩
  have shape (zs : List (Point c)) (l : ℕ) (h : view R c true zs l) :
      zs.Pairwise (· < ·) ∧ l < zs.length := by
    obtain ⟨sorted,sz⟩ := shaped _ _ h.1
    rw [List.pairwise_map] at sorted
    exact ⟨sorted,by simpa using sz⟩
  obtain ⟨g,ord,pins,keep⟩ :=
    DiagramLanguage.reflect_shaped_diagram (view R e true) (view R c true) f v shape
  let h (x : Ω) := if hx : x ∈ F then (g ⟨x,hx⟩).val else x
  have eq (x : Ω) (hx : x ∈ F) : h x = (g ⟨x,hx⟩).val := dif_pos hx
  refine ⟨h,?_ ,?_ ,?_ ,?_⟩
  · intro x hx
    rw [eq _ hx]
    exact (g ⟨x,hx⟩).prop
  · intro x hx y hy xy
    rw [eq _ hx,eq _ hy]
    exact ord ⟨x,hx⟩ ⟨y,hy⟩ xy
  · intro x hx p ep
    rw [eq _ hx]
    exact congrArg Subtype.val (pins ⟨x,hx⟩ p (Subtype.ext ep.symm))
  · intro x hx y hy z hz t
    let x' : F := ⟨x,hx⟩
    let y' : F := ⟨y,hy⟩
    let z' : F := ⟨z,hz⟩
    have live : view R c true ([x',y',z'].map v) 1 := ⟨t,Or.inr ⟨rfl,rfl⟩⟩
    have move := (keep [x',y',z'] 1 live).1
    simpa only [List.map_cons,List.map_nil,eq _ hx,eq _ hy,eq _ hz] using move

private theorem reflect_ternary_finite {e c : Ω}
    (f : Map Act e c true) (F : Finset Ω) (bounded : ∀ x ∈ F, x ≤ c) :
    ∃ h : Ω → Ω,
      (∀ x ∈ F, h x ≤ e) ∧
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, ∀ p : Point e, (f.fn p).val = x → h x = p.val) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (h x) (h y) (h z) := by
  obtain ⟨h,bd,ord,pin,keep⟩ := reflect_stepOne_finite (fun _ _ h => act_sorted h) f F bounded
  exact ⟨h,bd,ord,pin,fun x hx y hy z hz t =>
    (act_triple ..).1 (keep x hx y hy z hz ((act_triple ..).2 t))⟩

theorem first_triangle {a e c : Ω} (ae : a < e) (ec : e < c)
    (f : Map Act e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val = e) (cap : (f.fn ⟨e,le_rfl⟩).val = c) :
    T a e c := by
  classical
  apply (unfold_T ..).2
  refine ⟨ae,ec,?_⟩
  intro F lt
  let G := insert c F
  have mem (x : Ω) (hx : x ∈ F) : x ∈ G := Finset.mem_insert_of_mem hx
  obtain ⟨h,_,ord,pin,keep⟩ := reflect_ternary_finite f G (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hf
    · rfl
    · exact (lt x hf).le)
  have hc : h c = e := pin _ (by simp [G]) _ cap
  have down (x : Ω) (hx : x ∈ F) : h x < e :=
    hc ▸ ord x (mem x hx) c (by simp [G]) (lt x hx)
  refine ⟨h,fun x hx y hy hxy => ord x (mem _ hx) y (mem _ hy) hxy,?_ ,?_ , down,?_⟩
  · intro x hx xa
    exact pin x (mem _ hx) ⟨x,xa.le.trans ae.le⟩ (fixed _ xa)
  · intro hx
    exact pin _ (mem _ hx) _ hit
  · intro x hx y hy z hz old
    exact ⟨(down _ hz).trans ec,keep x (mem _ hx) y (mem _ hy) z (mem _ hz) old.2⟩

omit [WellFoundedLT Ω] in
/-- A single common pullback supplies the entire finite marked-ladder
step whenever the first triple is visible in the high target view. -/
theorem extension_of_stepOne_overlap (S : Sys Ω) {a e c : Ω} (ae : a < e) (ec : e < c)
    (shape : ∀ xs l, S.Fact xs l → xs.Pairwise (· < ·) ∧ l < xs.length)
    (first : BaseLadder.Triple S a e c)
    (f : Map S.Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val = e) (cap : (f.fn ⟨e,le_rfl⟩).val = c) :
    BaseLadder.Extension S a e := by
  classical
  intro q qa K small marks
  let F := insert q (insert a (insert e (insert c K)))
  obtain ⟨h,_,ord,pin,keep⟩ := reflect_stepOne_finite shape f F (by
    intro x hx
    simp only [F,Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact (qa.trans (ae.trans ec)).le
    · exact (ae.trans ec).le
    · exact ec.le
    · rfl
    · exact ((small x hx).trans (ae.trans ec)).le)
  have pE : h e = a := pin _ (by simp [F]) _ hit
  have pC : h c = e := pin _ (by simp [F]) _ cap
  have p (x : Ω) (hx : x ∈ F) (xa : x < a) : h x = x :=
    pin x hx ⟨x,xa.le.trans ae.le⟩ (fixed _ xa)
  have qF : q ∈ F := by simp [F]
  have aF : a ∈ F := by simp [F]
  have eF : e ∈ F := by simp [F]
  have cF : c ∈ F := by simp [F]
  have Kf (x : Ω) (hx : x ∈ K) : x ∈ F := by simp [F,hx]
  refine ⟨h a,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · simpa only [p q qF qa] using ord q qF a aF qa
  · simpa only [pE] using ord a aF e eF ae
  · intro x hx
    simpa only [BaseLadder.Triple,p x (Kf x hx) (small x hx)] using ord x (Kf x hx) a aF (small x hx)
  · simpa only [BaseLadder.Triple,pE,pC] using keep a aF e eF c cF first
  · intro x hx
    simpa only [BaseLadder.Triple,p x (Kf x hx) (small x hx),pE] using
      keep x (Kf x hx) a aF e eF (marks x hx)
  · intro x hx y hy yes
    simpa only [BaseLadder.Triple,p x (Kf x hx) (small x hx), p y (Kf y hy) (small y hy)] using
      keep x (Kf x hx) y (Kf y hy) a aF yes

/-- A single ternary overlap gives all triangle edges jointly. -/
theorem clique_of_overlap {a e c q : Ω} (qa : q < a) (ae : a < e) (ec : e < c)
    (f : Map Act e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val = e) (cap : (f.fn ⟨e,le_rfl⟩).val = c) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i, X i < a) ∧
      ∀ i j k, i < j → j < k → T (X i) (X j) (X k) := by
  obtain ⟨X,inc,less,_,edges⟩ := BaseLadder.ladder_of_extension asSys
    (extension_of_stepOne_overlap asSys ae ec (fun _ _ h => act_sorted h)
      ((act_triple ..).2 (first_triangle ae ec f fixed hit cap)) f fixed hit cap) (fun _ => q) (fun _ => qa)
  exact ⟨X,inc,fun i => (less i).2.1,fun i j k ij jk => (act_triple ..).1 (edges i j k ij jk)⟩

/-- Turn the clique into the full two-row base using its own successor
mark, without any further sampling hypothesis. The ordinal collapse is
the supremum of the actual countable chart. -/
theorem full_base_of_clique (X : ℕ → Ordinal.{0}) (inc : StrictMono X)
    (tri : ∀ i j k, i < j → j < k → T (X i) (X j) (X k)) :
    ∃ s : Ordinal.{0}, ∃ S : Sys (PortConstruction.World (Set.Iio s)),
      ∃ θ, Cert S LogicUnity.TrackA.Raw.base θ := by
  classical
  let s := ⨆ n, X n
  have xs (i : ℕ) : X i < s :=
    (inc (Nat.lt_succ_self i)).trans_le (Ordinal.le_iSup X (i+1))
  let Y (i : ℕ) : Set.Iio s := ⟨X i,xs i⟩
  let U := Set.range Y
  have cofinal : BaseConstruction.Cofinal s U := by
    intro F
    by_cases non : F.Nonempty
    · let m := F.max' non
      obtain ⟨i,mi⟩ := Ordinal.lt_iSup_iff.mp m.prop
      exact ⟨Y i,Set.mem_range_self i,fun x hx => (Finset.le_max' _ x hx).trans_lt mi⟩
    · refine ⟨Y 0,Set.mem_range_self _,?_⟩
      exact fun x hx => (non ⟨x,hx⟩).elim
  have chart : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, u < v → v < w → T u.val v.val w.val := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ uv vw
    exact tri i j k (inc.lt_iff_lt.mp uv) (inc.lt_iff_lt.mp vw)
  exact ⟨s,BaseConstruction.canonical_base_of_triangles cofinal chart
    (lt_add_one s) (fun x hx => lt_add_one_iff.mp hx)⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.TernaryOverlap

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.TernaryOverlap.first_triangle
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.TernaryOverlap.clique_of_overlap

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.TernaryOverlap.full_base_of_clique
