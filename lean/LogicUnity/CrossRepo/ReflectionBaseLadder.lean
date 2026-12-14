import LogicUnity.CrossRepo.ReflectionForestOrbit
import LogicUnity.CrossRepo.ReflectionCertificates

/-! A full certificate even of the two base rows forces an infinite
jointly marked ladder. The four-entry reflector, not repeated use of
one triple alone, supplies its successor construction. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.BaseLadder

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo.ReflectionCertificates

variable {Ω : Type*} [LinearOrder Ω]

def Triple (S : Sys Ω) (x y z : Ω) : Prop := S.Fact [x,y,z] 1

/-- The top of any finite set of old ports can be moved together far
up the original lower region. No separate sampling choices are needed. -/
theorem clone_boundary (S : Sys Ω) {a b c q : Ω}
    (ab : a < b) (bc : b < c) (qa : q < a) (first : Triple S a b c)
    (K : Finset Ω) (small : ∀ x ∈ K, x < a) :
    ∃ t, q < t ∧ t < a ∧
      ∀ x ∈ K, ∀ y ∈ K, Triple S x y a → Triple S x y t := by
  classical
  let F := insert q (insert a (insert b K))
  obtain ⟨h,hm,fix,pin,move⟩ := S.reflect [a,b] c 1 first F (by
    intro x hx
    simp only [F,Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact qa.trans (ab.trans bc)
    · exact ab.trans bc
    · exact bc
    · exact (small x hx).trans (ab.trans bc))
  have pinned : h b = a := pin 0 a b rfl rfl (by simp [F])
  have keep (x : Ω) (hx : x ∈ F) (xa : x < a) : h x = x :=
    fix x hx (by simp; exact ⟨xa,xa.trans ab⟩)
  refine ⟨h a, ?_, ?_, ?_⟩
  · simpa only [keep q (by simp [F]) qa] using hm q (by simp [F]) a (by simp [F]) qa
  · simpa only [pinned] using hm a (by simp [F]) b (by simp [F]) ab
  · intro x hx y hy edge
    have mx : x ∈ F := by simp [F,hx]
    have my : y ∈ F := by simp [F,hy]
    have moved := move [x,y,a] 1 edge (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact mx
      · exact my
      · simp [F])
    simpa only [Triple,List.map_cons,List.map_nil,keep x mx (small x hx),
      keep y my (small y hy)] using moved

/-- Reflecting the second base row moves a shared boundary as well
as both columns. A mixed fact keeps the new point marked for reuse. -/
theorem extend (S : Sys Ω) {a b c d q : Ω}
    (ab : a < b) (bc : b < c) (cd : c < d) (qa : q < a)
    (first : Triple S a b c) (second : S.Fact [a,b,c,d] 1)
    (K : Finset Ω) (small : ∀ x ∈ K, x < a)
    (marked : ∀ x ∈ K, Triple S x a b) :
    ∃ u, q < u ∧ u < a ∧ (∀ x ∈ K, x < u) ∧ Triple S u a b ∧
      (∀ x ∈ K, Triple S x u a) ∧
      ∀ x ∈ K, ∀ y ∈ K, Triple S x y a → Triple S x y u := by
  classical
  let F := insert q (insert a (insert b (insert c K)))
  obtain ⟨h,hm,fix,pin,move⟩ := S.reflect [a,b,c] d 1 second F (by
    intro x hx
    simp only [F,Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact qa.trans (ab.trans (bc.trans cd))
    · exact ab.trans (bc.trans cd)
    · exact bc.trans cd
    · exact cd
    · exact (small x hx).trans (ab.trans (bc.trans cd)))
  have pb : h b = a := pin 0 a b rfl rfl (by simp [F])
  have pc : h c = b := pin 1 b c rfl rfl (by simp [F])
  have keep (x : Ω) (hx : x ∈ F) (xa : x < a) : h x = x :=
    fix x hx (by simp; exact ⟨xa,xa.trans ab,xa.trans (ab.trans bc)⟩)
  have someTrip (x y z : Ω) (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
      (fact : Triple S x y z) : Triple S (h x) (h y) (h z) :=
    move [x,y,z] 1 fact (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> assumption)
  refine ⟨h a,?_,?_,?_,?_,?_,?_⟩
  · simpa only [keep q (by simp [F]) qa] using hm q (by simp [F]) a (by simp [F]) qa
  · simpa only [pb] using hm a (by simp [F]) b (by simp [F]) ab
  · intro x hx
    have xf : x ∈ F := by simp [F,hx]
    simpa only [keep x xf (small x hx)] using hm x xf a (by simp [F]) (small x hx)
  · simpa only [pb,pc] using someTrip a b c (by simp [F]) (by simp [F]) (by simp [F]) first
  · intro x hx
    have xf : x ∈ F := by simp [F,hx]
    simpa only [keep x xf (small x hx),pb] using
      someTrip x a b xf (by simp [F]) (by simp [F]) (marked x hx)
  · intro x hx y hy edge
    have xf : x ∈ F := by simp [F,hx]
    have yf : y ∈ F := by simp [F,hy]
    simpa only [keep x xf (small x hx),keep y yf (small y hy)] using
      someTrip x y a xf yf (by simp [F]) edge

private structure Stage (S : Sys Ω) (a b : Ω) where
  points : List Ω
  below : ∀ x ∈ points, x < a
  marked : ∀ x ∈ points, Triple S x a b
  boundary : ∀ x ∈ points, ∀ y ∈ points, x < y → Triple S x y a

private structure Next {S : Sys Ω} {a b : Ω} (K : Stage S a b) (q : Ω) where
  u : Ω
  higher : q < u
  below : u < a
  above : ∀ x ∈ K.points, x < u
  mark : Triple S u a b
  boundary : ∀ x ∈ K.points, Triple S x u a
  triangle : ∀ x ∈ K.points, ∀ y ∈ K.points, Triple S x y a → Triple S x y u

/-- The one finite joint-sampling step used by the marked ladder.
It can be supplied by an elementary cap map or a four-row reflector. -/
def Extension (S : Sys Ω) (a b : Ω) : Prop :=
  ∀ q < a, ∀ K : Finset Ω, (∀ x ∈ K, x < a) →
    (∀ x ∈ K, Triple S x a b) →
    ∃ u, q < u ∧ u < a ∧ (∀ x ∈ K, x < u) ∧ Triple S u a b ∧
      (∀ x ∈ K, Triple S x u a) ∧
      ∀ x ∈ K, ∀ y ∈ K, Triple S x y a → Triple S x y u

private noncomputable def chooseNext {S : Sys Ω} {a b q : Ω}
    (sample : Extension S a b) (qa : q < a) (K : Stage S a b) :
    Next K q := by
  classical
  let rule := sample q qa K.points.toFinset
    (fun x hx => K.below x (List.mem_toFinset.mp hx))
    (fun x hx => K.marked x (List.mem_toFinset.mp hx))
  let u := Classical.choose rule
  obtain ⟨qa,ua,above,marked,edge,tri⟩ := Classical.choose_spec rule
  exact ⟨u,qa,ua,fun x hx => above x (List.mem_toFinset.mpr hx),marked,
    fun x hx => edge x (List.mem_toFinset.mpr hx),
    fun x hx y hy f => tri x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) f⟩

private def Next.push {S : Sys Ω} {a b q : Ω} {K : Stage S a b} (N : Next K q) : Stage S a b where
  points := K.points ++ [N.u]
  below := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact K.below x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact N.below
  marked := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact K.marked x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact N.mark
  boundary := by
    intro x hx y hy xy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
    · exact K.boundary x hx y hy xy
    · obtain rfl := List.mem_singleton.mp hy
      exact N.boundary x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact False.elim (lt_asymm xy (N.above y hy))
    · exact False.elim ((ne_of_lt xy) ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm))

/-- The ladder can run above any prescribed sequence of cutoffs. In
particular, if that sequence is cofinal, the resulting ladder is cofinal.
All triples of distinct increasing ladder indices are genuine facts. -/
theorem ladder_of_extension (S : Sys Ω) {a b : Ω} (sample : Extension S a b)
    (q : ℕ → Ω) (cut : ∀ i, q i < a) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i, q i < X i ∧ X i < a ∧ Triple S (X i) a b) ∧
      (∀ i j, i < j → Triple S (X i) (X j) a) ∧
      ∀ i j k, i < j → j < k → Triple S (X i) (X j) (X k) := by
  classical
  let E (i : ℕ) (K : Stage S a b) := chooseNext sample (cut i) K
  let stage : ℕ → Stage S a b := Nat.rec ⟨[],by simp,by simp,by simp⟩
    (fun i K => (E i K).push)
  let X (i : ℕ) := (E i (stage i)).u
  have next (i : ℕ) : (stage (i+1)).points = (stage i).points ++ [X i] := rfl
  have mem : ∀ i n, i < n → X i ∈ (stage n).points := by
    intro i n
    induction n with
    | zero => omega
    | succ n ih =>
      intro h
      rw [next]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact List.mem_append_left _ (ih h)
      · simp
  have strict : StrictMono X := fun i j ij => (E j (stage j)).above (X i) (mem i j ij)
  refine ⟨X,strict,fun i => ⟨(E i (stage i)).higher,(E i (stage i)).below,(E i (stage i)).mark⟩,
    fun i j ij => (E j (stage j)).boundary (X i) (mem i j ij),?_⟩
  intro i j k ij jk
  exact (E k (stage k)).triangle (X i) (mem i k (ij.trans jk)) (X j) (mem j k jk)
    ((stage k).boundary (X i) (mem i k (ij.trans jk)) (X j) (mem j k jk) (strict ij))

theorem ladder (S : Sys Ω) {a b c d : Ω} (ab : a < b) (bc : b < c) (cd : c < d)
    (first : Triple S a b c) (second : S.Fact [a,b,c,d] 1)
    (q : ℕ → Ω) (cut : ∀ i, q i < a) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i, q i < X i ∧ X i < a ∧ Triple S (X i) a b) ∧
      (∀ i j, i < j → Triple S (X i) (X j) a) ∧
      ∀ i j k, i < j → j < k → Triple S (X i) (X j) (X k) :=
  ladder_of_extension S (fun _ qa _ => extend S ab bc cd qa first second _) q cut

theorem base_ladder (S : Sys Ω) {θ : ℕ → Ω} (C : Cert S base θ) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i, X i < θ 0) ∧
      (∀ i j, i < j → Triple S (X i) (X j) (θ 0)) ∧
      ∀ i j k, i < j → j < k → Triple S (X i) (X j) (X k) := by
  classical
  let a := θ 0
  let b := θ 1
  let c := θ 2
  let d := θ 3
  have ab : a < b := C.mono 0 1 (by decide) (by decide)
  have bc : b < c := C.mono 1 2 (by decide) (by decide)
  have cd : c < d := C.mono 2 3 (by decide) (by decide)
  have first : Triple S a b c := C.rows ([0,1,2],1) (by decide)
  have second : S.Fact [a,b,c,d] 1 := C.rows ([0,1,2,3],1) (by decide)
  have exists_q : ∃ q : Ω, q < a := by
    obtain ⟨h,hm,_,pin,_⟩ := S.reflect [a,b,c] d 1 second {a,b} (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ab.trans (bc.trans cd)
      · exact bc.trans cd)
    exact ⟨h a,by simpa only [pin 0 a b rfl rfl (by simp)] using hm a (by simp) b (by simp) ab⟩
  obtain ⟨q,qa⟩ := exists_q
  obtain ⟨X,inc,all,bound,tri⟩ := ladder S ab bc cd first second (fun _ => q) (fun _ => qa)
  exact ⟨X,inc,fun i => (all i).2.1,bound,tri⟩

/-- A certificate even of the full two-row base already supplies all
finite Clean forests in its underlying reflection system. -/
theorem all_clean_forests_of_base (S : Sys Ω) {θ : ℕ → Ω} (C : Cert S base θ)
    (f : F) :
    ∃ η, CleanRows.Cert (⟨S.Fact,S.reflect⟩ : CleanRows.Sys Ω)
      (pat f) η := by
  obtain ⟨X,inc,_,_,tri⟩ := base_ladder S C
  exact ⟨X,ForestOrbit.cert_of_triangles ⟨S.Fact,S.reflect⟩ f X
    (fun i j ij _ => inc ij) (fun i j k ij jk _ => tri i j k ij jk)⟩

/-- Every valid fully certified tape carries the two base rows. Thus
any such witness, regardless of later rows, already gives every Clean forest
in the same carrier. -/
theorem all_clean_forests_of_any_cert (S : Sys Ω) {P : Pat} {θ : ℕ → Ω}
    (v : Valid P) (C : Cert S P θ) (f : F) :
    ∃ η, CleanRows.Cert (⟨S.Fact,S.reflect⟩ : CleanRows.Sys Ω) (pat f) η := by
  apply all_clean_forests_of_base S (θ := θ) _ f
  refine ⟨?_,?_⟩
  · intro i j ij bound
    have len := v.starts.length_le
    exact C.mono i j ij (by omega)
  · intro r hr
    exact C.rows r (v.starts.sublist.subset hr)

end LogicUnity.CrossRepo.ReflectionCertificates.BaseLadder

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BaseLadder.base_ladder
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BaseLadder.all_clean_forests_of_base

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BaseLadder.all_clean_forests_of_any_cert
