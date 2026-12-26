import LogicUnity.CrossRepo.CodexFirstRoofLift
import LogicUnity.CrossRepo.ReflectionTernaryProfileCuts

/-!
# Where the cuts come from

Inside the old segment alone, sample finite signed diagrams including
the binary relation of reaching all old roofs. These are the exact
samples already used by the canonical ternary library.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof

open Order Condensation

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c k u v w z : Ω} {F : Finset Ω}

/-- Sampling is only inside the old part. The condition asks nothing
about the upper interval under investigation. -/
def Samples (b : Ω) : Prop :=
  ∀ p < b, ∃ n : Set.Iio b, p < n.val ∧ ProfileInitial (fun _ => False) n

theorem Samples.clr (s : Samples b) {n : Set.Iio b} (h : StableRoof n) :
    Clear n.val b := by
  intro x y yn t
  obtain ⟨xy,_,_⟩ := (unfold_T ..).mp t
  apply top_cofinal xy (yn.trans n.prop)
  intro p pb
  obtain ⟨r,pr,_⟩ := s (max p y) (max_lt pb (yn.trans n.prop))
  let X : Set.Iio b := ⟨x,(xy.trans yn).trans n.prop⟩
  let Y : Set.Iio b := ⟨y,yn.trans n.prop⟩
  have e : T X Y n := (initial_agrees ..).mp t
  have yr := (le_max_right p y).trans_lt pr
  exact ⟨_,(le_max_left _ _).trans_lt pr,r.prop,(initial_agrees ..).mpr (h xy yn e r yr)⟩

variable [SuccOrder Ω] [NoMaxOrder Ω]

theorem mark_of_port {n : Set.Iio b} (h : PortInitial n) : Mark n.val b := by
  classical
  apply (mark_iff n.prop).mpr
  intro F low
  let f : Ω → Set.Iio b := fun x => if h : x < b then ⟨x,h⟩ else n
  let G := F.image f
  have mem (x) (hx : x ∈ F) : f x ∈ G := Finset.mem_image_of_mem _ hx
  have val (x) (hx : x ∈ F) : (f x).val = x := by simp [f,low _ hx]
  obtain ⟨g,bd,fix,inc,keep,pair⟩ := h G (G.filter (· < n)) (Finset.filter_subset _ _)
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  refine ⟨fun x => (g (f x)).val,fun _ hx => bd _ (mem _ hx),?_,?_,?_,?_⟩
  · intro x hx xn
    have eq := fix (f x) (Finset.mem_filter.mpr ⟨mem _ hx,val _ hx |>.trans_lt xn⟩)
    exact (congrArg Subtype.val eq).trans (val _ hx)
  · intro x hx y hy xy
    exact inc _ (mem _ hx) _ (mem _ hy) ((val _ hx).trans_lt (xy.trans_eq (val _ hy).symm))
  · intro x hx y hy t ht p
    apply (initial_agrees b _ _ _).mpr
    apply keep _ (mem _ hx) _ (mem _ hy) _ (mem _ ht)
    apply (initial_agrees b _ _ _).mp
    rwa [val _ hx,val _ hy,val _ ht]
  · intro x hx y hy p
    have lp : LongPair (f x) (f y) := by
      have xy := ((unfold_T ..).mp p).1
      refine ⟨(val _ hx).trans_lt (xy.trans_eq (val _ hy).symm),fun t yt => ?_⟩
      apply (initial_agrees b _ _ _).mp
      rw [val _ hx,val _ hy]
      exact top_down p ((val _ hy).symm.trans_lt yt) t.prop
    exact (initial_agrees b _ _ _).mpr ((pair _ (mem _ hx) _ (mem _ hy) lp).2 n (bd _ (mem _ hy)))

theorem Samples.frequent (s : Samples b) (seed : a < b) : Frequent b := by
  classical
  intro F lo
  let G := insert a F
  have ne : G.Nonempty := ⟨a,by simp [G]⟩
  have lt : G.max' ne < b := by
    rcases Finset.mem_insert.mp (G.max'_mem ne) with h|h
    · exact h.trans_lt seed
    · exact lo _ h
  obtain ⟨n,hn,p⟩ := s _ lt
  exact ⟨n.val,⟨n.prop,s.clr p.stable,mark_of_port p.port⟩,
    fun x hx => (G.le_max' _ (Finset.mem_insert_of_mem hx)).trans_lt hn⟩

/-- In the full setting of A-R1417 a first failure is strictly past all
tests made on b, b+1, b+2. There may be any number of protected points. -/
theorem past_three (s : Samples b) (l : Lasts b z) (e : T a k b) (bz : b < z)
    (bad : ¬ T a k z) : succ (succ (succ b)) < z := by
  have fr := s.frequent ((unfold_T ..).mp e).2.1
  obtain ⟨t,rfl,F,bd,_,_,n⟩ := first_failure fr.often l e bz bad
  by_contra! ht
  have tt := succ_le_succ_iff.mp ht
  apply n
  rcases tt.lt_or_eq with h | h
  · apply copy_last_two fr.often l (fun x hx => lt_succ_iff.mpr (bd _ hx))
    intro x _ bx y _ xy r hr yr
    exact (succ_le_iff.mpr (bx.trans_lt xy)).not_gt (yr.trans_le
      ((bd _ hr).trans (le_of_lt_succ h)))
  · subst t
    apply copy_boundary fr l (lt_succ _) (lt_succ _)
    intro x hx bx
    rcases (bd x hx).lt_or_eq with xx|xx
    · rcases (le_of_lt_succ xx).lt_or_eq with t|t
      · exact .inl (le_antisymm (le_of_lt_succ t) bx)
      · exact .inr (.inl t)
    · exact .inr (.inr xx)

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
