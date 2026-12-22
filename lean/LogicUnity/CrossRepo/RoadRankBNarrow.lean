import LogicUnity.CrossRepo.BOPathIntervalBareCommon

/-!
# Narrow tapes lie below the first point of every display

Roadmap Active 2, RANK, test (b).  `T` is an arbitrary ordinal image system and `v` a full
positive display of `n + 1` points, `2 ≤ n`.  Only the reflection axiom and the single fact
on all `n + 1` points with step 1 are used.

Reflecting that fact with the finite set `ys ∪ {v 0, …, v (n-1)}` fixes the points `ys` below
`v 0`, shifts `v (i+1)` to `v i`, and sends `v 0` to a new point strictly between `ys` and
`v 0`.  Iterating gives arbitrarily long increasing lists below `v 0` on which every increasing
sublist of at most `n` entries is a fact at every legal step (`chain`, invariant `Inv`).

Hence every valid tape whose rows have length at most `n` is certified below `v 0`, whatever
its number of rows (`narrow_cert`), and its literal call height is below `v 0`
(`narrow_calls`), below the bare width `w(n)` and below the bare start `b_(n+1)`
(`narrow_width`, `narrow_start`).
-/

namespace LogicUnity.CrossRepo.RoadRankB
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open LogicUnity.CrossRepo.BOPath.Interval
open scoped Ordinal
private abbrev O := Ordinal.{0}
open BOPath.Projection (calls rank_le_calls)
open JointPinsFullDemandReduction

variable {T : ImageSys O} {n : ℕ} {v : Fin (n+1) → O} {P : Pat}

/-- The display points, indexed by natural numbers. -/
def pt (v : Fin (n+1) → O) (i : ℕ) : O := v ⟨min i n, by omega⟩

/-- The first `k` display points. -/
def init (v : Fin (n+1) → O) (k : ℕ) : List O := (List.range k).map (pt v)

theorem pt_lt (d : Displays T v) {i j : ℕ} (h : i < j) (hj : j ≤ n) : pt v i < pt v j := by
  apply d.1
  simp only [Fin.lt_def]
  omega

theorem init_fact (d : Displays T v) {k l : ℕ} (hk : k ≤ n+1) (hl : 0 < l) (hlk : l < k) :
    T.Fact (init v k) l := by
  have m : ((List.range k).map (fun i => (⟨min i n, by omega⟩ : Fin (n+1))), l) ∈ FullFactDemand n := by
    refine mem_fullFactDemand_iff.mpr ⟨?_, hl, by simpa using hlk⟩
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {a b} _ hb ab => ?_
    have := List.mem_range.mp hb
    simp only [Fin.lt_def]
    omega
  have := d.2 _ m
  rw [List.map_map] at this
  exact this

/-- Every increasing list of at most `n` entries from `ys`, followed by an initial segment of
the display, is a fact at every legal step. -/
def Inv (T : ImageSys O) (v : Fin (n+1) → O) (ys : List O) : Prop :=
  ∀ (B : List O) (k l : ℕ), B.Pairwise (· < ·) → (∀ b ∈ B, b ∈ ys) → B.length + k ≤ n →
    0 < l → l < B.length + k → T.Fact (B ++ init v k) l

theorem inv_nil (d : Displays T v) : Inv T v [] := by
  intro B k l _ sub len lp ll
  have e : B = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb => by simpa using sub b hb
  subst e
  simp only [List.length_nil, zero_add, List.nil_append] at *
  exact init_fact d (by omega) lp ll

theorem step (d : Displays T v) (hn : 2 ≤ n) {ys : List O} (lo : ∀ y ∈ ys, y < pt v 0)
    (I : Inv T v ys) :
    ∃ y, (∀ z ∈ ys, z < y) ∧ y < pt v 0 ∧ Inv T v (ys ++ [y]) := by
  classical
  have full : T.Fact (init v n ++ [pt v n]) 1 := by
    have := init_fact d (k:=n+1) le_rfl one_pos (by omega)
    simpa only [init, List.range_succ, List.map_append, List.map_singleton] using this
  let F : Finset O := ys.toFinset ∪ (init v n).toFinset
  have memv : ∀ i, i < n → pt v i ∈ F := fun i hi =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have memy : ∀ y ∈ ys, y ∈ F := fun y hy => Finset.mem_union_left _ (List.mem_toFinset.mpr hy)
  have below : ∀ y ∈ F, y < pt v n := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact (lo y (List.mem_toFinset.mp h)).trans (pt_lt d (by omega) le_rfl)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact pt_lt d (List.mem_range.mp hi) le_rfl
  obtain ⟨h, mono, fix, pin, keep⟩ := T.reflect _ _ _ full F below
  have ge0 : ∀ i, i ≤ n → pt v 0 ≤ pt v i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | p
    · exact le_rfl
    · exact (pt_lt d p hi).le
  have fixy : ∀ y ∈ ys, h y = y := fun y hy => fix y (memy y hy) (by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact (lo y hy).trans_le (ge0 i (List.mem_range.mp hi).le))
  have shift : ∀ i, i+1 < n → h (pt v (i+1)) = pt v i := fun i hi =>
    pin i _ _ (by simp [init, show i < n by omega]) (by simp [init, hi]) (memv _ hi)
  have new_gt : ∀ z ∈ ys, z < h (pt v 0) := by
    intro z hz
    have := mono _ (memy z hz) _ (memv 0 (by omega)) (lo z hz)
    rwa [fixy z hz] at this
  refine ⟨h (pt v 0), new_gt, ?_, ?_⟩
  · have := mono _ (memv 0 (by omega)) _ (memv 1 (by omega)) (pt_lt d one_pos (by omega))
    rwa [shift 0 (by omega)] at this
  · intro B k l pw sub len lp ll
    rcases B.eq_nil_or_concat' with rfl | ⟨B0, b, rfl⟩
    · exact I [] k l .nil (by simp) (by simpa using len) lp (by simpa using ll)
    · have pw' := List.pairwise_append.mp pw
      have lastlt : ∀ c ∈ B0, c < b := fun c hc => pw'.2.2 c hc b (by simp)
      have hb := sub b (by simp)
      rcases List.mem_append.mp hb with hb | hb
      · refine I _ k l pw (fun c hc => ?_) len lp ll
        rcases List.mem_append.mp hc with h1 | h1
        · rcases List.mem_append.mp (sub c (List.mem_append_left _ h1)) with h2 | h2
          · exact h2
          · have e : c = h (pt v 0) := by simpa using h2
            exact absurd ((lastlt c h1).trans (new_gt b hb)) (by rw [e]; exact lt_irrefl _)
        · have e : c = b := by simpa using h1
          exact e ▸ hb
      · have eb : b = h (pt v 0) := by simpa using hb
        subst eb
        have sub0 : ∀ c ∈ B0, c ∈ ys := by
          intro c hc
          rcases List.mem_append.mp (sub c (List.mem_append_left _ hc)) with h2 | h2
          · exact h2
          · have e : c = h (pt v 0) := by simpa using h2
            exact absurd (lastlt c hc) (by rw [e]; exact lt_irrefl _)
        simp only [List.length_append, List.length_singleton] at len ll
        have key := I B0 (k+1) l pw'.1 sub0 (by omega) lp (by omega)
        have inF : ∀ y ∈ B0 ++ init v (k+1), y ∈ F := by
          intro y hy
          rcases List.mem_append.mp hy with h1 | h1
          · exact memy y (sub0 y h1)
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
            exact memv i (by have := List.mem_range.mp hi; omega)
        have img := keep _ _ key inF
        have e : (B0 ++ init v (k+1)).map h = (B0 ++ [h (pt v 0)]) ++ init v k := by
          rw [List.map_append, List.map_congr_left (fun c hc => fixy c (sub0 c hc)), List.map_id',
            List.append_assoc]
          congr 1
          simp only [init, List.range_succ_eq_map, List.map_cons, List.map_map, List.singleton_append,
            List.cons.injEq, true_and]
          refine List.map_congr_left fun i hi => ?_
          have := List.mem_range.mp hi
          exact shift i (by omega)
        rwa [e] at img

theorem chain (d : Displays T v) (hn : 2 ≤ n) (m : ℕ) :
    ∃ ys : List O, ys.length = m ∧ ys.Pairwise (· < ·) ∧ (∀ y ∈ ys, y < pt v 0) ∧ Inv T v ys := by
  induction m with
  | zero => exact ⟨[], rfl, .nil, by simp, inv_nil d⟩
  | succ m ih =>
    obtain ⟨ys, len, pw, lo, I⟩ := ih
    obtain ⟨y, gt, lt, J⟩ := step d hn lo I
    refine ⟨ys ++ [y], by simp [len], ?_, ?_, J⟩
    · exact List.pairwise_append.mpr ⟨pw, List.pairwise_singleton _ _, fun a ha b hb => by
        have e : b = y := by simpa using hb
        exact e ▸ gt a ha⟩
    · intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact lo z h
      · have e : z = y := by simpa using h
        exact e ▸ lt

/-- **Narrow tapes are certified below the first point of a display.** -/
theorem narrow_cert (d : Displays T v) (hn : 2 ≤ n) (w : Valid P)
    (nar : ∀ r ∈ P, r.1.length ≤ n) :
    ∃ θ : ℕ → O, Cert T.toSys P θ ∧ θ (P.length+1) < v 0 := by
  obtain ⟨ys, len, pw, lo, I⟩ := chain d hn (P.length+2)
  let θ : ℕ → O := fun i => ys.getD i 0
  have val : ∀ i (h : i < ys.length), θ i = ys[i] := fun i h => by simp [θ, h]
  have inc : ∀ i j, i < j → j ≤ P.length + 1 → θ i < θ j := by
    intro i j ij hj
    rw [val i (by omega), val j (by omega)]
    exact List.pairwise_iff_getElem.mp pw i j (by omega) (by omega) ij
  refine ⟨θ, ⟨inc, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨i, j, rfl⟩ := List.getElem_of_mem hr
    have tag := w.rows i j
    have top : ∀ x ∈ P[i].1, x ≤ P.length + 1 := fun x hx => (tag.entry_le hx).trans (by omega)
    have f := I (P[i].1.map θ) 0 P[i].2
      (List.pairwise_map.mpr (tag.increasing.imp_of_mem fun {a b} _ hb ab => inc a b ab (top b hb)))
      (by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        rw [val x (by have := top x hx; omega)]
        exact List.getElem_mem _)
      (by simpa using nar _ (List.getElem_mem j)) tag.step_pos
      (by have := tag.step_fits; simp; omega)
    simpa [init] using f
  · rw [val _ (by omega)]
    have := lo _ (List.getElem_mem (l:=ys) (show P.length+1 < ys.length by omega))
    simpa [pt] using this

theorem narrow_calls (d : Displays T v) (hn : 2 ≤ n) (w : Valid P)
    (nar : ∀ r ∈ P, r.1.length ≤ n) : calls P < v 0 := by
  obtain ⟨θ, c, lt⟩ := narrow_cert d hn w nar
  exact (calls_below T.chainImage w c).trans_lt lt


theorem first_le_width (t : Bare.Available) {U : ImageSys O} {u : Fin (n+1) → O}
    (d : Displays U u) (e : u (Fin.last n) ≤ Bare.width t n) : u 0 ≤ Bare.width t n :=
  (d.1.monotone (Fin.zero_le _)).trans e

/-- Call heights of narrow tapes are below the bare width of the same index. -/
theorem narrow_width (t : Bare.Available) (hn : 2 ≤ n) (w : Valid P)
    (nar : ∀ r ∈ P, r.1.length ≤ n) : calls P < Bare.width t n := by
  obtain ⟨U, _, u, d, e⟩ := Bare.fits_width t n
  exact (narrow_calls d hn w nar).trans_le (first_le_width t d e)

theorem width_le_start (t : Bare.Available) (k : ℕ) : Bare.width t k ≤ Bare.start t (k+1) := by
  rw [Bare.start]
  exact le_add_self

/-- Call heights of narrow tapes are below the next bare display start. -/
theorem narrow_start (t : Bare.Available) (hn : 2 ≤ n) (w : Valid P)
    (nar : ∀ r ∈ P, r.1.length ≤ n) : calls P < Bare.start t (n+1) :=
  (narrow_width t hn w nar).trans_le (width_le_start t n)

theorem narrow_rank (t : Bare.Available) (hn : 2 ≤ n) (w : Valid P)
    (nar : ∀ r ∈ P, r.1.length ≤ n) {a : O} (r : HasRankRaw P a) : a < Bare.start t (n+1) :=
  (rank_le_calls r).trans_lt (narrow_start t hn w nar)

end LogicUnity.CrossRepo.RoadRankB

#print axioms LogicUnity.CrossRepo.RoadRankB.chain
#print axioms LogicUnity.CrossRepo.RoadRankB.narrow_cert
#print axioms LogicUnity.CrossRepo.RoadRankB.narrow_calls
#print axioms LogicUnity.CrossRepo.RoadRankB.narrow_width
#print axioms LogicUnity.CrossRepo.RoadRankB.narrow_start
#print axioms LogicUnity.CrossRepo.RoadRankB.narrow_rank
