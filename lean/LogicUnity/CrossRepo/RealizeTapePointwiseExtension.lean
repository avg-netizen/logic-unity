import LogicUnity.CrossRepo.RealizeAdmittedChart
import LogicUnity.CrossRepo.JointPinsFullCriticalJump

/-!
# Which prefixes of an unlabelled chart extend?

Shorten every row at the proposed cut, including rows owned beyond
the cut. A nonempty remaining part must still be realized at its
original stride. Under totality of the critical action these local
conditions suffice. Every sufficiently large next address works.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeQiLeast RealizeQiUniversality RealizeAbstractTables
open AppDyadicCritical (Leveled)

variable {P : Pat} {xs ys zs : List ℕ} {k n : ℕ}

def Pass (xs : List ℕ) (k : ℕ) : Prop :=
  xs = [] ∨ (witness xs k).isSome = true

theorem Pass.restrict (p : Pass ys k) (s : xs <+: ys) : Pass xs k := by
  by_cases e : xs = []
  · exact .inl e
  have u : 0 < xs.length := List.length_pos_iff.mpr e
  have v := s.length_le
  let N := ys.foldr max 0 + 1
  have g : ∀ i ∈ ys, i < N := fun _ h => Nat.lt_succ_of_le (mem_max h)
  obtain ⟨a,⟨_,h⟩,f⟩ := (witness_at g k).mp (p.resolve_left (by
    intro l
    rw [l,List.length_nil] at v
    omega))
  refine .inr ((witness_at (N:=N) (fun _ m => g _ (s.mem m)) k).mpr
    ⟨a,⟨u,h.trans (s.getElem u).symm⟩,?_⟩)
  intro i b
  rw [s.getElem (by omega : i < xs.length),s.getElem b]
  exact f _ _

variable (H : Leveled)

private theorem actual (xs : List ℕ) (k : ℕ) :
    (witness xs k).isSome = true ↔
      ∃ w, RowActs (initial H) (term (initial H) (root H) w) xs k := by
  rw [witness_iff (E:=initial H) (root H)]
  have e : gamma (initial H) (root H) = id := funext (initial_gamma H)
  rw [e,List.map_id]

private theorem move {i j : ℕ} (lt : i < j) :
    ∃ w, (initial H).crit (term (initial H) (root H) w) = i ∧
      (initial H).act (term (initial H) (root H) w) i = j := by
  obtain ⟨w,a,b⟩ := JointPinsRoom.Full.Critical.all_pairs (B:=initial H) (root H) lt
  rw [initial_gamma] at a
  rw [initial_gamma,initial_gamma] at b
  exact ⟨_,a,b⟩

include H in
theorem Pass.raise {a b : ℕ} (p : Pass (xs ++ [a]) k)
    (endpt : ∀ x ∈ xs, x < a) (lt : a ≤ b) : Pass (xs ++ [b]) k := by
  rcases lt.eq_or_lt with rfl|l
  · exact p
  obtain ⟨w,h⟩ := (actual H _ _).mp (p.resolve_left (by simp))
  obtain ⟨v,c,e⟩ := move H l
  have t := rowActs_app (initial H) h (term (initial H) (root H) v)
  have f : xs.map ((initial H).act (term (initial H) (root H) v)) = xs := by
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x m
    exact (initial H).crit_fix _ _ (by rw [c]; exact endpt _ m)
  rw [List.map_append,f,List.map_singleton,e] at t
  exact .inr ((actual H _ _).mpr ⟨.dot v w,t⟩)

include H in
theorem Pass.extend (p : Pass xs k) (ord : xs.Pairwise (· < ·)) (pos : 0 < k) :
    ∃ N, ∀ t, N ≤ t → Pass (xs ++ [t]) k := by
  have r : ∃ t, (∀ i ∈ xs, i < t) ∧ Pass (xs ++ [t]) k := by
    let b := xs.foldr max 0 + 1
    have hb : ∀ i ∈ xs, i < b := fun _ m => Nat.lt_succ_of_le (mem_max m)
    by_cases e : xs = []
    · subst xs
      refine ⟨b,hb,.inr ((actual H _ _).mpr ?_)⟩
      obtain ⟨w,c,_⟩ := move H (Nat.lt_succ_self b)
      refine ⟨w,⟨by simp,c⟩,?_⟩
      intro i l
      simp only [List.nil_append,List.length_singleton] at l
      omega
    have h : 0 < xs.length := List.length_pos_iff.mpr e
    rcases le_or_gt xs.length k with lk|lk
    · obtain ⟨w,c,d⟩ := move H (hb _ (List.getElem_mem h))
      refine ⟨b,hb,.inr ((actual H _ _).mpr ⟨w,⟨by simp,?_⟩,?_⟩)⟩
      · rw [List.getElem_append_left h,c]
      · intro i l
        rw [List.length_append,List.length_singleton] at l
        obtain rfl : i = 0 := by omega
        obtain rfl : k = xs.length := by omega
        simpa only [List.getElem_append_left h,Nat.zero_add,List.getElem_append_right le_rfl,
          Nat.sub_self,List.getElem_cons_zero] using d
    obtain ⟨w,⟨_,c⟩,d⟩ := (actual H _ _).mp (p.resolve_left e)
    let j := xs.length - k
    have jl : j < xs.length := by unfold j;omega
    have js : j + k = xs.length := by unfold j;omega
    let t := (initial H).act (term (initial H) (root H) w) xs[j]
    refine ⟨t,?_,.inr ((actual H _ _).mpr ⟨w,⟨by simp,?_⟩,?_⟩)⟩
    · intro i m
      obtain ⟨z,x,rfl⟩ := List.mem_iff_getElem.mp m
      have lt : j-1 < j := by unfold j;omega
      have a : xs[j-1+k]'(by omega) < t := by
        rw [← d]
        exact (initial H).act_strictMono _ (List.pairwise_iff_getElem.mp ord _ _ _ _ lt)
      rcases lt_or_eq_of_le (show z ≤ j-1+k by omega) with b|rfl
      · exact (List.pairwise_iff_getElem.mp ord _ _ _ _ b).trans a
      · exact a
    · rw [List.getElem_append_left h,c]
    · intro i l
      rw [List.length_append,List.length_singleton] at l
      rw [List.getElem_append_left (by omega : i < xs.length)]
      rcases lt_or_eq_of_le (show i+k ≤ xs.length by omega) with g|g
      · rw [List.getElem_append_left g,d i g]
      · rw [List.getElem_append_right g.ge]
        have eq : i = j := by omega
        subst i
        simp only [js,Nat.sub_self,List.getElem_cons_zero]
        rfl
  obtain ⟨t,a,d⟩ := r
  exact ⟨t,fun _ l => d.raise H a l⟩


/-- The part of a row that can already be tested. -/
def pins (xs r : List ℕ) : List ℕ :=
  (r.filter (fun i => i < xs.length)).map (RealizeTapeRecognition.read xs)

private theorem cut_step {r : List ℕ} (ord : r.Pairwise (· < ·)) (n : ℕ) :
    r.filter (fun i => i < n+1) =
      r.filter (fun i => i < n) ++ (if n ∈ r then [n] else []) := by
  induction r with
  | nil => simp
  | cons a s ih =>
    obtain ⟨h,l⟩ := List.pairwise_cons.mp ord
    rcases lt_trichotomy a n with e|rfl|e
    · rw [List.filter_cons,List.filter_cons,ih l]
      simp [e,e.le,Ne.symm e.ne]
    · have u : s.filter (fun i => i < a+1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i p
        rw [decide_eq_true_eq]
        exact (Nat.not_lt.mpr (h i p))
      have v : s.filter (fun i => i < a) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i p
        rw [decide_eq_true_eq]
        exact (h i p).not_gt
      rw [List.filter_cons,List.filter_cons,u,v]
      simp
    · have u : s.filter (fun i => i < n+1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i p
        rw [decide_eq_true_eq]
        exact (Nat.not_lt.mpr (e.trans (h i p)))
      have v : s.filter (fun i => i < n) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i p
        rw [decide_eq_true_eq]
        exact (e.trans (h i p)).not_gt
      have d : n ∉ s := fun m => (h _ m).not_ge e.le
      rw [List.filter_cons,List.filter_cons,u,v]
      simp [e.ne,e.not_gt,e.not_ge,d]

theorem pins_step {r : List ℕ} (ord : r.Pairwise (· < ·)) (xs : List ℕ) (a : ℕ) :
    pins (xs ++ [a]) r = pins xs r ++ (if xs.length ∈ r then [a] else []) := by
  unfold pins
  rw [List.length_append,List.length_singleton,cut_step ord,List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i m
    have u : i < xs.length := of_decide_eq_true (List.mem_filter.mp m).2
    rw [RealizeTapeRecognition.read,RealizeTapeRecognition.read,List.getD_eq_getElem _ _
      (by simp;omega),List.getElem_append_left u,List.getD_eq_getElem _ _ u]
  · split <;> simp [RealizeTapeRecognition.read]

theorem pins_sorted {r : List ℕ} (ord : r.Pairwise (· < ·)) (h : xs.Pairwise (· < ·)) :
    (pins xs r).Pairwise (· < ·) := by
  rw [pins,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (ord.filter _)
  intro i j hi hj l
  have u : i < xs.length := of_decide_eq_true (List.mem_filter.mp hi).2
  have v : j < xs.length := of_decide_eq_true (List.mem_filter.mp hj).2
  rw [RealizeTapeRecognition.read,RealizeTapeRecognition.read,
    List.getD_eq_getElem _ _ u,List.getD_eq_getElem _ _ v]
  exact List.pairwise_iff_getElem.mp h _ _ _ _ l

theorem pins_prefix {r : List ℕ} (ord : r.Pairwise (· < ·)) (s : xs <+: ys) :
    pins xs r <+: pins ys r := by
  obtain ⟨zs,rfl⟩ := s
  induction zs using List.reverseRecOn with
  | nil => simp
  | append_singleton zs a ih =>
    rw [← List.append_assoc,pins_step ord]
    exact ih.trans ⟨_,rfl⟩

structure Project (P : Pat) (xs : List ℕ) : Prop where
  valid : Valid P
  length : xs.length ≤ P.length+2
  sorted : xs.Pairwise (· < ·)
  rows : ∀ r ∈ P, Pass (pins xs r.1) r.2

private theorem row_props (v : Valid P) {r : List ℕ × ℕ} (m : r ∈ P) :
    r.1.Pairwise (· < ·) ∧ 0 < r.2 := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨(v.rows i h).increasing,(v.rows i h).step_pos⟩

theorem Project.restrict (a : Project P ys) (s : xs <+: ys) : Project P xs := by
  refine ⟨a.valid,s.length_le.trans a.length,a.sorted.sublist s.sublist,fun r m => ?_⟩
  exact (a.rows r m).restrict (pins_prefix (row_props a.valid m).1 s)

theorem finished (l : xs.length = P.length+2) : Project P xs ↔ Admitted P xs := by
  have eq (v : Valid P) (r) (m : r ∈ P) :
      Pass (pins xs r.1) r.2 ↔ (test xs r).isSome = true := by
    have f : r.1.filter (fun i => i < xs.length) = r.1 := by
      refine List.filter_eq_self.mpr (fun i h => decide_eq_true ?_)
      rw [l]
      exact Nat.lt_succ_of_le (AppMixedSuffix.valid_bounded v _ m _ h)
    have ne : (r.1.map (RealizeTapeRecognition.read xs)) ≠ [] := by
      obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
      have := (v.rows i h).nontrivial
      apply List.ne_nil_of_length_pos
      rw [List.length_map]
      omega
    rw [Pass,pins,f,or_iff_right ne]
    rfl
  exact ⟨fun a => ⟨a.valid,l,a.sorted,fun r m => (eq a.valid r m).mp (a.rows r m)⟩,
    fun a => ⟨a.valid,l.le,a.sorted,fun r m => (eq a.valid r m).mpr (a.rows r m)⟩⟩

theorem restrict (a : Admitted P ys) (s : xs <+: ys) : Project P xs :=
  ((finished a.length).mpr a).restrict s

private theorem bound {α : Type*} (ys : List α) (R : α → ℕ → Prop)
    (b : ∀ r ∈ ys, ∃ N, ∀ a, N ≤ a → R r a) :
    ∃ N, ∀ a, N ≤ a → ∀ r ∈ ys, R r a := by
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons r ys ih =>
    obtain ⟨l,p⟩ := b r (by simp)
    obtain ⟨k,q⟩ := ih (fun _ m => b _ (List.mem_cons_of_mem _ m))
    refine ⟨max l k,fun a t s m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact p a ((le_max_left ..).trans t)
    · exact q a ((le_max_right ..).trans t) s m

include H in
theorem Project.next (a : Project P xs) (l : xs.length < P.length+2) :
    ∃ N, ∀ t, N ≤ t → Project P (xs ++ [t]) := by
  have b (r) (m : r ∈ P) : ∃ N, ∀ t, N ≤ t → Pass (pins (xs ++ [t]) r.1) r.2 := by
    obtain ⟨e,d⟩ := row_props a.valid m
    obtain ⟨N,h⟩ := (a.rows r m).extend H (pins_sorted e a.sorted) d
    refine ⟨N,fun t u => ?_⟩
    rw [pins_step e]
    split
    · exact h t u
    · rw [List.append_nil]; exact a.rows r m
  obtain ⟨u,v⟩ := bound P (fun r t => Pass (pins (xs ++ [t]) r.1) r.2) b
  refine ⟨max u (xs.foldr max 0 + 1),fun t ht => ⟨a.valid,by simp;omega,?_,
    v t ((le_max_left ..).trans ht)⟩⟩
  refine List.pairwise_append.mpr ⟨a.sorted,by simp,?_⟩
  intro i hi j hj
  obtain rfl := List.mem_singleton.mp hj
  exact (Nat.lt_succ_of_le (mem_max hi)).trans_le ((le_max_right ..).trans ht)

include H in
theorem Project.extend (a : Project P xs) : ∃ ys, Admitted P ys ∧ xs <+: ys := by
  suffices ∀ d, xs.length + d = P.length+2 → ∃ ys, Admitted P ys ∧ xs <+: ys from
    this _ (Nat.add_sub_of_le a.length)
  intro d
  induction d generalizing xs with
  | zero =>
    intro h
    exact ⟨_,(finished h).mp a,List.prefix_refl _⟩
  | succ d ih =>
    intro l
    obtain ⟨N,b⟩ := a.next H (by omega)
    obtain ⟨ys,c,h⟩ := ih (b N le_rfl) (by simp;omega)
    exact ⟨ys,c,List.IsPrefix.trans ⟨[N],rfl⟩ h⟩

include H in
theorem project_iff : Project P xs ↔ ∃ ys, Admitted P ys ∧ xs <+: ys :=
  ⟨Project.extend H,by rintro ⟨_,a,l⟩; exact restrict a l⟩

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Pass.extend
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Project.next
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.project_iff

