import LogicUnity.CrossRepo.TriplesLimitRoof

/-! One-start tables with roofs at most the next point, on any number of points.

`Comb k a`: cofinally below `a` there are `s 0 < … < s k = a` with `T (s 0) (s i) (s (i+1))` for
`0 < i < k`.  At the least point with `Comb k`, no smaller point starts a triple whose middle is
`a, a+1, …`, and so `T a (a+j) (a+j+1)` holds for `0 < j ≤ k`, while `T a (a+j) (a+j+2)` fails.
Subtables then give every one-start table in which each roof is at most the next point. -/
namespace LogicUnity.CrossRepo.TriplesOneStart
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.RoadmapTriples
open LogicUnity.CrossRepo.TriplesLimitRoof

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `s 0 < … < s k = a`, starting above `p`, with the unit triples from `s 0`. -/
def Teeth (k : ℕ) (a p : Ω) (s : ℕ → Ω) : Prop :=
  p < s 0 ∧ (∀ i < k, s i < s (i + 1)) ∧ s k = a ∧
    ∀ i, 0 < i → i < k → T (s 0) (s i) (s (i + 1))

def Comb (k : ℕ) (a : Ω) : Prop := (∃ z, z < a) ∧ ∀ p < a, ∃ s, Teeth k a p s

theorem Teeth.lt {k : ℕ} {a p : Ω} {s : ℕ → Ω} (h : Teeth k a p s) {i j : ℕ} (ij : i < j)
    (jk : j ≤ k) : s i < s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have l := h.2.1 j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp ij with q | rfl
    · exact (ih q (by omega)).trans l
    · exact l

/-- A start whose middle carries combs is itself a comb point. -/
theorem comb_of_mid {k : ℕ} {u m e : Ω} (h : T u m e)
    (rich : ∀ p < u, ∃ s, Teeth k m p s) : Comb k u := by
  classical
  refine ⟨below_start h, fun p pu => ?_⟩
  obtain ⟨s, hs⟩ := rich p pu
  obtain ⟨um, me, r⟩ := (unfold_T ..).mp h
  have sm (i) (hi : i ≤ k) : s i ≤ m := by
    rcases hi.eq_or_lt with rfl | l
    · exact hs.2.2.1.le
    · exact (hs.lt l le_rfl).le.trans hs.2.2.1.le
  obtain ⟨f, mono, fix, pin, -, keep⟩ := r (insert p ((Finset.range (k + 1)).image s)) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (pu.trans um).trans me
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (sm i (by simpa [Nat.lt_succ_iff] using hi)).trans_lt me)
  have mem (i) (hi : i ≤ k) : s i ∈ insert p ((Finset.range (k + 1)).image s) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem s (by simpa [Nat.lt_succ_iff] using hi))
  refine ⟨fun i => f (s i), ?_, fun i hi => ?_, ?_, fun i i0 ik => ?_⟩
  · have := mono p (by simp) (s 0) (mem 0 (by omega)) hs.1
    rwa [fix p (by simp) pu] at this
  · exact mono _ (mem i (by omega)) _ (mem (i + 1) (by omega)) (hs.2.1 i hi)
  · have mk := mem k le_rfl
    change f (s k) = u
    rw [hs.2.2.1] at mk ⊢
    exact pin mk
  · exact (keep _ (mem 0 (by omega)) _ (mem i (by omega)) _ (mem (i + 1) (by omega))
      ⟨(sm _ (by omega)).trans_lt me, hs.2.2.2 i i0 ik⟩).2

section Least
variable {k : ℕ} {a : Ω} {v : ℕ → Ω}

/-- `v 0 = a, v 1, v 2, …` are consecutive points. -/
def Run (a : Ω) (v : ℕ → Ω) : Prop := v 0 = a ∧ ∀ i, v i ⋖ v (i + 1)

omit [WellFoundedLT Ω] in
theorem Run.mono (h : Run a v) : StrictMono v := strictMono_nat_of_lt_succ fun i => (h.2 i).lt

omit [WellFoundedLT Ω] in
theorem Run.exact (h : Run a v) {x : Ω} (ax : a ≤ x) {n : ℕ} (xn : x < v n) :
    ∃ i < n, x = v i := by
  induction n with
  | zero => exact absurd (xn.trans_eq h.1) ax.not_gt
  | succ n ih =>
    rcases ((h.2 n).le_of_lt xn).eq_or_lt with e | l
    · exact ⟨n, by omega, e⟩
    · obtain ⟨i, hi, e⟩ := ih l
      exact ⟨i, by omega, e⟩

/-- No smaller start has its middle at `v j`, once the row of `v j` itself is known. -/
theorem no_cross (hk : 1 ≤ k) (ha : Comb k a) (least : ∀ u < a, ¬ Comb k u) (hv : Run a v)
    {j : ℕ} (row : 0 < j → T a (v j) (v (j + 1))) {u e : Ω} (ua : u < a) : ¬ T u (v j) e := by
  refine fun h => least u ua (comb_of_mid h fun p pu => ?_)
  obtain ⟨s, hs⟩ := ha.2 p (pu.trans ua)
  rcases Nat.eq_zero_or_pos j with rfl | jp
  · exact ⟨s, by rwa [hv.1]⟩
  have av : a < v j := hv.1 ▸ hv.mono jp
  have below (i) (hi : i < k) : s i < a := (hs.lt hi le_rfl).trans_eq hs.2.2.1
  refine ⟨Function.update s k (v j), ?_, fun i hi => ?_, by simp, fun i i0 ik => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact hs.1
  · rw [Function.update_of_ne (by omega)]
    by_cases e : i + 1 = k
    · rw [e, Function.update_self]; exact (below i hi).trans av
    · rw [Function.update_of_ne e]; exact hs.2.1 i hi
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega : i ≠ k)]
    by_cases e : i + 1 = k
    · rw [e, Function.update_self]
      have t := hs.2.2.2 i i0 ik
      rw [e, hs.2.2.1] at t
      exact top_down (fixedPair (row jp) t) ((below i ik).trans av) (hv.2 j).lt
    · rw [Function.update_of_ne e]; exact hs.2.2.2 i i0 ik

/-- A roof beyond the next point needs a smaller start with middle `a`. -/
theorem roof_le (hk : 1 ≤ k) (ha : Comb k a) (least : ∀ u < a, ¬ Comb k u) (hv : Run a v)
    {j : ℕ} {z : Ω} (h : T a (v j) z) : z ≤ v (j + 1) := by
  classical
  by_contra! lt
  have t := top_down h (hv.2 j).lt lt
  obtain ⟨aj, -, r⟩ := (unfold_T ..).mp h
  obtain ⟨f, mono, -, pin, -, keep⟩ := r {a, v j, v (j + 1)} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [(aj.trans (hv.2 j).lt).trans lt, (hv.2 j).lt.trans lt, lt])
  have q := (keep a (by simp) (v j) (by simp) (v (j + 1)) (by simp) ⟨lt, t⟩).2
  rw [pin (by simp)] at q
  refine no_cross (j := 0) hk ha least hv (fun h => absurd h (lt_irrefl _))
    ((unfold_T ..).mp q).1 (e := f (v (j + 1))) ?_
  rwa [hv.1]

/-- **The rows at the least comb point.** -/
theorem rows (ha : Comb k a) (least : ∀ u < a, ¬ Comb k u) (hv : Run a v) :
    ∀ j, 0 < j → j ≤ k → T a (v j) (v (j + 1)) := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro j0 jk
  have hk : 1 ≤ k := j0.trans_le jk
  have cross (i) (hi : i < j) {u e : Ω} (ua : u < a) : ¬ T u (v i) e :=
    no_cross hk ha least hv (fun i0 => ih i hi i0 (by omega)) ua
  have av (i) : a ≤ v i := hv.1 ▸ hv.mono.monotone (Nat.zero_le i)
  have aj : a < v j := hv.1 ▸ hv.mono j0
  refine (unfold_T ..).mpr ⟨aj, (hv.2 j).lt, fun F low => ?_⟩
  -- room below `a` for the part of `F` there
  obtain ⟨p, s, hs, big⟩ : ∃ p s, Teeth k a p s ∧ ∀ x ∈ F, x < a → x < s 0 := by
    rcases (F.filter (· < a)).eq_empty_or_nonempty with e | ne
    · obtain ⟨z, hz⟩ := ha.1
      obtain ⟨s, h⟩ := ha.2 z hz
      exact ⟨z, s, h, fun x hx l =>
        absurd (e ▸ Finset.mem_filter.mpr ⟨hx, l⟩ : x ∈ (∅ : Finset Ω)) (Finset.notMem_empty x)⟩
    · obtain ⟨s, h⟩ := ha.2 _ (Finset.mem_filter.mp (Finset.max'_mem _ ne)).2
      exact ⟨_, s, h, fun x hx l =>
        (Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, l⟩)).trans_lt h.1⟩
  -- the images of `v 0, …, v j`: the first tooth, then the last teeth, ending at `a`
  let t : ℕ → Ω := fun i => if i = 0 then s 0 else s (k - j + i)
  have t0 : t 0 = s 0 := rfl
  have ts (i) (h : 0 < i) : t i = s (k - j + i) := if_neg h.ne'
  have tj : t j = a := by rw [ts j j0, show k - j + j = k by omega, hs.2.2.1]
  have tlt (i l) (il : i < l) (lj : l ≤ j) : t i < t l := by
    rw [ts l (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [t0]; exact hs.lt (by omega) (by omega)
    · rw [ts i i0]; exact hs.lt (by omega) (by omega)
  have tle (i) (ij : i ≤ j) : t i ≤ a := by
    rcases ij.eq_or_lt with rfl | l
    exacts [tj.le, (tlt i j l le_rfl).le.trans_eq tj]
  have tbig (i) (ij : i ≤ j) : s 0 ≤ t i := by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    exacts [le_rfl, (tlt 0 i i0 ij).le]
  have tt (i) (i0 : 0 < i) (ij : i < j) : T (t 0) (t i) (t (i + 1)) := by
    rw [ts i i0, ts (i + 1) (by omega), t0]
    exact hs.2.2.2 (k - j + i) (by omega) (by omega)
  have inv : Function.LeftInverse (Function.invFun v) v :=
    Function.leftInverse_invFun hv.mono.injective
  let h : Ω → Ω := fun x => if x < a then x else t (Function.invFun v x)
  have h0 {x} (l : x < a) : h x = x := if_pos l
  have h1 (i) : h (v i) = t i := by
    change (if v i < a then v i else t (Function.invFun v (v i))) = t i
    rw [if_neg (av i).not_gt, inv i]
  have kinds (x) (hx : x ∈ F) : x < a ∨ ∃ i ≤ j, x = v i := by
    rcases lt_or_ge x a with l | l
    · exact .inl l
    · obtain ⟨i, hi, e⟩ := hv.exact l (low x hx)
      exact .inr ⟨i, by omega, e⟩
  refine ⟨h, ?_, fun x _ l => h0 l, fun _ => by rw [h1, tj], ?_, ?_⟩
  · intro x hx y hy xy
    rcases kinds x hx with l | ⟨i, ij, rfl⟩ <;> rcases kinds y hy with m | ⟨n, nj, rfl⟩
    · rwa [h0 l, h0 m]
    · rw [h0 l, h1]; exact (big x hx l).trans_le (tbig n nj)
    · exact absurd (xy.trans m) (av i).not_gt
    · rw [h1, h1]; exact tlt i n (hv.mono.lt_iff_lt.mp xy) nj
  · intro x hx
    rcases kinds x hx with l | ⟨i, ij, rfl⟩
    · rw [h0 l]; exact l.trans aj
    · rw [h1]; exact (tle i ij).trans_lt aj
  · rintro x hx y hy z hz ⟨-, old⟩
    obtain ⟨xy, yz, -⟩ := (unfold_T ..).mp old
    have top : a < v (j + 1) := aj.trans (hv.2 j).lt
    rcases kinds z hz with l | ⟨n, nj, rfl⟩
    · rw [h0 l, h0 (yz.trans l), h0 ((xy.trans yz).trans l)]
      exact ⟨l.trans top, old⟩
    rw [h1 n]
    refine ⟨(tle n nj).trans_lt top, ?_⟩
    rcases kinds y hy with m | ⟨i, ij, rfl⟩
    · rw [h0 m, h0 (xy.trans m)]
      have ya : T x y a := by
        rcases (av n).eq_or_lt with e | l
        · rwa [← e] at old
        · exact top_down old m l
      rcases (tle n nj).eq_or_lt with e | l
      · rwa [e]
      · exact top_down ya ((big y hy m).trans_le (tbig n nj)) l
    have iln : i < n := hv.mono.lt_iff_lt.mp yz
    rcases kinds x hx with m | ⟨l, lj, rfl⟩
    · exact absurd old (cross i (by omega) m)
    have li : l < i := hv.mono.lt_iff_lt.mp xy
    rcases Nat.eq_zero_or_pos l with rfl | l0
    · rw [hv.1] at old
      have e : n = i + 1 := by
        have := hv.mono.le_iff_le.mp (roof_le hk ha least hv old)
        omega
      subst e
      rw [h1, h1]
      exact tt i (by omega) (by omega)
    · have cov := hv.2 (l - 1)
      rw [show l - 1 + 1 = l by omega] at cov
      exact absurd old (no_succ_start cov)
end Least

/-- Enough consecutive rows from one start give a comb point. -/
theorem comb_of_path {k : ℕ} (hk : 1 ≤ k) {x : ℕ → Ω} (inc : StrictMono x)
    (h : ∀ i, 0 < i → i ≤ k → T (x 0) (x i) (x (i + 1))) : Comb k (x 0) := by
  classical
  refine ⟨below_start (h k hk le_rfl), fun p pa => ?_⟩
  obtain ⟨-, -, r⟩ := (unfold_T ..).mp (h k hk le_rfl)
  obtain ⟨f, mono, fix, pin, -, keep⟩ := r (insert p ((Finset.range (k + 1)).image x)) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact pa.trans (inc (by omega))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact inc (by simpa using hi))
  have mem (i) (hi : i ≤ k) : x i ∈ insert p ((Finset.range (k + 1)).image x) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (by simpa [Nat.lt_succ_iff] using hi))
  refine ⟨fun i => f (x i), ?_, fun i hi => ?_, pin (mem k le_rfl), fun i i0 ik => ?_⟩
  · have := mono p (by simp) (x 0) (mem 0 (by omega)) pa
    rwa [fix p (by simp) pa] at this
  · exact mono _ (mem i (by omega)) _ (mem (i + 1) (by omega)) (inc (by omega))
  · exact (keep _ (mem 0 (by omega)) _ (mem i (by omega)) _ (mem (i + 1) (by omega))
      ⟨inc (by omega), h i i0 (by omega)⟩).2

/-- Positions that jump by one after `j ∈ J` and by two otherwise. -/
noncomputable def place (J : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => place J j + (by classical exact if j ∈ J then 1 else 2)

theorem place_lt (J : Set ℕ) : StrictMono (place J) := by
  classical
  refine strictMono_nat_of_lt_succ fun j => ?_
  simp only [place]
  split <;> omega

theorem place_succ (J : Set ℕ) (j : ℕ) : place J (j + 1) = place J j + 1 ↔ j ∈ J := by
  classical
  simp only [place]
  split <;> simp_all

/-- **Every one-start table whose roofs are at most the next point, on any number of points.**
If one start has `n` consecutive rows for every `n`, then for all `m` and all `J` there are points
`b 0 < b 1 < … < b m` whose only triples are `(b 0, b j, b (j+1))` with `j ∈ J`. -/
theorem unit_tables [NoMaxOrder Ω]
    (long : ∀ k : ℕ, ∃ x : ℕ → Ω, StrictMono x ∧
      ∀ i, 0 < i → i ≤ k → T (x 0) (x i) (x (i + 1))) (m : ℕ) (J : Set ℕ) :
    ∃ b : ℕ → Ω, StrictMono b ∧ ∀ i ≤ m, ∀ j ≤ m, ∀ l ≤ m,
      T (b i) (b j) (b l) ↔ i = 0 ∧ 0 < j ∧ j ∈ J ∧ l = j + 1 := by
  classical
  let k := place J m + 1
  have hk : 1 ≤ k := by omega
  obtain ⟨x, inc, hx⟩ := long k
  obtain ⟨a, ha, low⟩ := wellFounded_lt.has_min {a : Ω | Comb k a} ⟨_, comb_of_path hk inc hx⟩
  have least : ∀ u < a, ¬ Comb k u := fun u ua hu => low u hu ua
  have next (y : Ω) : ∃ z, y ⋖ z := by
    obtain ⟨z, hz, q⟩ := wellFounded_lt.has_min {z | y < z} (exists_gt y)
    exact ⟨z, hz, fun w yw wz => q w yw wz⟩
  choose g hg using next
  let v : ℕ → Ω := fun n => g^[n] a
  have hv : Run a v := ⟨rfl, fun i => by
    change g^[i] a ⋖ g^[i + 1] a
    rw [Function.iterate_succ_apply']; exact hg _⟩
  have row := rows ha least hv
  have pl := place_lt J
  refine ⟨fun i => v (place J i), hv.mono.comp pl, fun i hi j hj l hl => ?_⟩
  constructor
  · intro t
    obtain ⟨ij, jl, -⟩ := (unfold_T ..).mp t
    have ij' : i < j := pl.lt_iff_lt.mp (hv.mono.lt_iff_lt.mp ij)
    have jl' : j < l := pl.lt_iff_lt.mp (hv.mono.lt_iff_lt.mp jl)
    have i0 : i = 0 := by
      by_contra ne
      have pos : 0 < place J i := by
        have := pl (Nat.pos_of_ne_zero ne)
        omega
      have cov := hv.2 (place J i - 1)
      rw [show place J i - 1 + 1 = place J i by omega] at cov
      exact no_succ_start cov t
    subst i0
    have le := roof_le hk ha least hv (j := place J j) (z := v (place J l))
      (by simpa [place, hv.1] using t)
    have le' := hv.mono.le_iff_le.mp le
    have s1 : place J j < place J (j + 1) := pl (Nat.lt_succ_self j)
    have s2 : place J (j + 1) ≤ place J l := pl.monotone (Nat.succ_le_of_lt jl')
    have eq : place J (j + 1) = place J l := by omega
    exact ⟨rfl, ij', (place_succ J j).mp (by omega), (pl.injective eq).symm⟩
  · rintro ⟨rfl, j0, jJ, rfl⟩
    have pos : 0 < place J j := by
      have := pl j0
      omega
    have le : place J j ≤ place J m := pl.monotone hj
    have := row (place J j) pos (by omega)
    rw [← (place_succ J j).mpr jJ] at this
    simpa [place, hv.1] using this

end LogicUnity.CrossRepo.TriplesOneStart

#print axioms LogicUnity.CrossRepo.TriplesOneStart.rows
#print axioms LogicUnity.CrossRepo.TriplesOneStart.unit_tables
