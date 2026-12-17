import LogicUnity.CrossRepo.JointPins
import LogicUnity.CrossRepo.SubtleReflection

/-! Joint-pin rows of every width on a homogeneous chart.

On a chart that is homogeneous for the finite types of the joint-pin relation `E`, every pair of
increasing index lists `I ≤ J` gives a row.  So paths with any number of joint pins exist, the
hierarchy of `JointPins.strict` is not empty, and every valid Qi pattern is certified. -/
namespace LogicUnity.CrossRepo.JointPins
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo.SubtleReflection (HomogFor Homog sublist_range)

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Number of points, places of the parameters, places of the tuple, and rows. -/
abbrev Code := ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × List ℕ × List ℕ)

def at' (w : List ℕ) (e : ℕ → Ω) (i : ℕ) : Ω := e (w.getD i 0)

structure Realizes (zs p : List Ω) (k : Code) (e : ℕ → Ω) : Prop where
  mono : ∀ i j, i < j → j < k.1 → e i < e j
  param : k.2.1.map e = p
  pos : ∀ q ∈ k.2.2.1, zs[q.1]? = some (e q.2)
  cap : ∀ t, zs.getLast? = some t → ∀ j < k.1, e j < t
  rows : ∀ q ∈ k.2.2.2, E q.1 (at' q.2.1 e) (at' q.2.2 e)

def types (zs : List Ω) : Set (List Ω × ℕ) :=
  {q | ∃ k : Code, Encodable.encode k = q.2 ∧ ∃ e, Realizes zs q.1 k e}

theorem getD_range_map (f : ℕ → ℕ) {m i : ℕ} (h : i ≤ m) :
    ((List.range (m + 1)).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- **Every comparable pair of index lists is a row on a chart.** -/
theorem chart {N : ℕ} {X : ℕ → Ω} (H : HomogFor types N X) {n : ℕ} {I J : ℕ → ℕ}
    (hI : ∀ i j, i < j → j ≤ n → I i < I j) (hJ : ∀ i j, i < j → j ≤ n → J i < J j)
    (le : ∀ i ≤ n, I i ≤ J i) (top : J n ≤ N) : E n (X ∘ I) (X ∘ J) := by
  classical
  have mon (w : ℕ → ℕ) (hw : ∀ i j, i < j → j ≤ n → w i < w j) (i) (hi : i ≤ n) : w i ≤ w n := by
    rcases hi.eq_or_lt with rfl | l
    exacts [le_rfl, (hw i n l le_rfl).le]
  have JN (i) (hi : i ≤ n) : J i ≤ N := (mon J hJ i hi).trans top
  have IN (i) (hi : i ≤ n) : I i ≤ N := (le i hi).trans (JN i hi)
  have Xle (i j : ℕ) (ij : i ≤ j) (hj : j ≤ N) : X i ≤ X j := by
    rcases ij.eq_or_lt with rfl | l
    exacts [le_rfl, (H.1 i j l hj).le]
  refine unfold_E.mpr ⟨⟨fun i j ij jn => H.1 _ _ (hI i j ij jn) (IN j jn),
    fun i j ij jn => H.1 _ _ (hJ i j ij jn) (JN j jn), fun i hi => Xle _ _ (le i hi) (JN i hi)⟩,
    fun F low => ?_⟩
  change ∀ p ∈ F, p < X (J n) at low
  -- enumerate the test
  let Y := F.sort (· ≤ ·)
  have incY : Y.Pairwise (· < ·) := (F.sortedLT_sort).pairwise
  have memY (a : Ω) : a ∈ Y ↔ a ∈ F := Finset.mem_sort _
  let e (j : ℕ) : Ω := Y.getD j (X 0)
  have eget (j : ℕ) (hj : j < Y.length) : e j = Y[j] := List.getD_eq_getElem _ _ hj
  let ix (a : Ω) : ℕ := Y.idxOf a
  have ixlt (a : Ω) (ha : a ∈ F) : ix a < Y.length := List.idxOf_lt_length_of_mem ((memY a).2 ha)
  have eix (a : Ω) (ha : a ∈ F) : e (ix a) = a := by
    rw [eget _ (ixlt a ha)]; exact List.getElem_idxOf (ixlt a ha)
  have emono (i j : ℕ) (ij : i < j) (hj : j < Y.length) : e i < e j := by
    rw [eget _ (ij.trans hj), eget _ hj]
    exact List.pairwise_iff_getElem.mp incY _ _ _ hj ij
  have ixmono (a b : Ω) (ha : a ∈ F) (hb : b ∈ F) (ab : a < b) : ix a < ix b := by
    by_contra! no
    rcases no.eq_or_lt with q | g
    · have := eix b hb
      rw [q, eix a ha] at this
      exact ab.ne this
    · have := emono _ _ g (ixlt a ha)
      rw [eix a ha, eix b hb] at this
      exact lt_asymm ab this
  let p := Y.filter (fun a => decide (a < X (I 0)))
  have pmem (a : Ω) : a ∈ p ↔ a ∈ F ∧ a < X (I 0) := by simp [p, memY]
  let J' := (List.range (n + 1)).map J
  let I' := (List.range (n + 1)).map I
  have at_ (w : ℕ → ℕ) (i) (hi : i ≤ n) :
      (((List.range (n + 1)).map w).map X)[i]? = some (X (w i)) := by
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  have last_ (w : ℕ → ℕ) : (((List.range (n + 1)).map w).map X).getLast? = some (X (w n)) := by
    rw [List.range_succ]; simp
  let pos : List (ℕ × ℕ) := ((List.range (n + 1)).product (List.range Y.length)).filter
    (fun q => decide (X (J q.1) = e q.2))
  let rows : List (ℕ × List ℕ × List ℕ) :=
    ((List.range Y.length).product
      ((List.range Y.length).sublists.product (List.range Y.length).sublists)).filter
      (fun q => decide (E q.1 (at' q.2.1 e) (at' q.2.2 e)))
  let k : Code := (Y.length, p.map ix, pos, rows)
  have real : Realizes (J'.map X) p k e := by
    refine ⟨emono, ?_, ?_, ?_, ?_⟩
    · change (p.map ix).map e = p
      rw [List.map_map]
      calc p.map (e ∘ ix) = p.map id :=
            List.map_congr_left fun a ha => eix a ((pmem a).1 ha).1
        _ = p := List.map_id _
    · intro q hq
      obtain ⟨hq, eq⟩ := List.mem_filter.mp hq
      have hi := List.mem_range.mp (List.mem_product.mp hq).1
      rw [at_ J q.1 (by omega)]
      exact congrArg some (by simpa using eq)
    · intro t ht j hj
      rw [last_ J] at ht
      cases ht
      rw [eget _ hj]
      exact low _ ((memY _).1 (List.getElem_mem _))
    · intro q hq
      simpa using (List.mem_filter.mp hq).2
  have inc' (w : ℕ → ℕ) (hw : ∀ i j, i < j → j ≤ n → w i < w j) :
      ((List.range (n + 1)).map w).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun {a b} _ hb ab =>
      hw a b ab (by have := List.mem_range.mp hb; omega)
  have moved := H.2 I' J' (inc' I hI) (inc' J hJ)
    (by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun i hi => le i (by have := List.mem_range.mp hi; omega))
    (by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      exact JN i (by have := List.mem_range.mp hi; omega))
    (I 0) (by simp [I', List.head?_range]) p (Encodable.encode k)
    (fun a ha => ((pmem a).1 ha).2) ⟨k, rfl, e, real⟩
  obtain ⟨k', ek, e', real'⟩ := moved
  obtain rfl : k' = k := Encodable.encode_injective ek
  refine ⟨fun a => e' (ix a), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a ha b hb ab => real'.mono _ _ (ixmono a b ha hb ab) (ixlt b hb)
  · intro a ha l
    have q : (p.map ix).map e' = p := real'.param
    rw [List.map_map] at q
    have q' : p.map (e' ∘ ix) = p.map id := by rw [q, List.map_id]
    exact List.map_inj_left.mp q' a ((pmem a).2 ⟨ha, l⟩)
  · intro i hi hy
    have inpos : (i, ix (X (J i))) ∈ pos := by
      refine List.mem_filter.mpr ⟨List.mem_product.mpr
        ⟨List.mem_range.mpr (by omega), List.mem_range.mpr (ixlt _ hy)⟩, ?_⟩
      simpa using (eix _ hy).symm
    have out := real'.pos _ inpos
    simp only at out
    rw [at_ I i hi] at out
    exact (Option.some.inj out).symm
  · exact fun a ha => real'.cap _ (last_ I) _ (ixlt a ha)
  · intro m u v old inF
    have code (w : ℕ → Ω) (inc : ∀ i j, i < j → j ≤ m → w i < w j) (hw : ∀ i ≤ m, w i ∈ F) :
        ((List.range (m + 1)).map (ix ∘ w)).Sublist (List.range Y.length) ∧
          (∀ (d : ℕ → Ω), ∀ i ≤ m, at' ((List.range (m + 1)).map (ix ∘ w)) d i = d (ix (w i))) := by
      refine ⟨sublist_range ?_ ?_, fun d i hi => ?_⟩
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp_of_mem fun {a b} _ hb ab => by
          have := List.mem_range.mp hb
          exact ixmono _ _ (hw a (by omega)) (hw b (by omega)) (inc a b ab (by omega))
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact ixlt _ (hw i (by have := List.mem_range.mp hi; omega))
      · exact congrArg d (getD_range_map _ hi)
    obtain ⟨su, du⟩ := code u old.shape.left fun i hi => (inF i hi).1
    obtain ⟨sv, dv⟩ := code v old.shape.right fun i hi => (inF i hi).2
    have mY : m < Y.length := by simpa using su.length_le
    have inrows : (m, (List.range (m + 1)).map (ix ∘ u), (List.range (m + 1)).map (ix ∘ v))
        ∈ rows := by
      refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨List.mem_range.mpr mY,
        List.mem_product.mpr ⟨List.mem_sublists.mpr su, List.mem_sublists.mpr sv⟩⟩, ?_⟩
      simp only [decide_eq_true_eq]
      exact old.congr (fun i hi => by rw [du e i hi, eix _ (inF i hi).1])
        fun i hi => by rw [dv e i hi, eix _ (inF i hi).2]
    exact (real'.rows _ inrows).congr (fun i hi => du e' i hi) fun i hi => dv e' i hi

/-- Paths with any number of joint pins exist on charts. -/
theorem path_of_chart {N k : ℕ} {X : ℕ → Ω} (H : HomogFor types N X) : Path k N X := by
  refine ⟨H.1, fun i hi => ?_⟩
  exact chart H (I := fun j => i + j) (J := fun j => i + 1 + j) (by omega) (by omega)
    (by omega) (by omega)

/-- **The hierarchy is not empty**: for every `k`, a path with `k` joint pins whose start does not
carry `k + 1` of them. -/
theorem strict_of_homog {N k : ℕ} (H : Homog Ω N) (kN : k + 2 ≤ N) :
    ∃ X : ℕ → Ω, Path k N X ∧ ¬ Window (k + 1) X 0 := by
  obtain ⟨X, hX⟩ := H types
  exact strict kN ⟨X, path_of_chart hX⟩

theorem act_chart {N : ℕ} {X : ℕ → Ω} (H : HomogFor types N X) {L : List ℕ} {l : ℕ}
    (inc : L.Pairwise (· < ·)) (bd : ∀ i ∈ L, i ≤ N) (l0 : 0 < l) (fit : l < L.length) :
    Act (L.map X) l := by
  obtain ⟨n, hn⟩ : ∃ n, L.length = n + l + 1 := ⟨L.length - l - 1, by omega⟩
  have get (i) (hi : i < L.length) : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
  have mono (i j) (ij : i < j) (hj : j < L.length) : L.getD i 0 < L.getD j 0 := by
    rw [get i (by omega), get j hj]
    exact List.pairwise_iff_getElem.mp inc _ _ _ hj ij
  refine ⟨l0, n, fun i => X (L.getD i 0), ?_, ?_⟩
  · apply List.ext_getElem (by simp [hn])
    intro i h1 h2
    simp only [List.length_map] at h1
    simp [List.getElem?_eq_getElem h1]
  · exact chart H (I := fun i => L.getD i 0) (J := fun i => L.getD (i + l) 0)
      (fun i j ij jn => mono i j ij (by omega)) (fun i j ij jn => mono _ _ (by omega) (by omega))
      (fun i hi => (mono i (i + l) (by omega) (by omega)).le)
      (by rw [get _ (by omega)]; exact bd _ (List.getElem_mem _))

/-- **Every valid pattern is certified in the joint-pin relation** on such a chart. -/
theorem cert_of_chart {P : Pat} (v : Valid P) {X : ℕ → Ω}
    (H : HomogFor types (P.length + 1) X) :
    ReflectionCertificates.CleanRows.Cert (system Ω) P X := by
  refine ⟨fun i j ij hj => H.1 i j ij hj, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  have bd : ∀ x ∈ P[i].1, x ≤ P.length + 1 := fun x hx => by
    have := row.entry_le hx
    omega
  refine ⟨fun _ => act_chart H row.increasing bd row.step_pos (by have := row.step_fits; omega), ?_⟩
  intro p a b eq
  have inc := row.increasing
  rw [eq] at inc bd
  exact act_chart (L := [p, a, b]) H (inc.sublist (List.sublist_append_right [0, 1, 2] [p, a, b]))
    (fun x hx => bd x (List.mem_append_right [0, 1, 2] hx)) (by omega) (by simp)

end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.chart
#print axioms LogicUnity.CrossRepo.JointPins.strict_of_homog
#print axioms LogicUnity.CrossRepo.JointPins.cert_of_chart
