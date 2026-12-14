import LogicUnity.CrossRepo.ReflectionCertificates
import LogicUnity.CrossRepo.RawValidCompletion

/-! Certificates through completion.

`ReflectionCertificates` certifies the copy, the deletion and the expansion of a limit
row by reflection alone.  `M` also completes: after the copy, `fullcomp` at a suitable
row `i` (odd length `2l+1`, `l ≥ 2`) replaces it by `u+1` rows built from the names
`T₀ < … < T_(u-1)` strictly between its entries `l-1` and `l`, and renames every
name `x > i` to `x + u`.  The `u` new names `i+1 … i+u` need points.

**The image axiom** (`ImageSys.image`).  For a fact `xs` of length `2l+1` with step
`l ≥ 2` and points `us` strictly between its entries `l-1` and `l` there are points
`ys`, as many and strictly between its last two entries, such that the `u+1` lists of
`comp` are facts.  Under it a certificate of `P` gives one of `comp P i T` with the
*same* top point: names `≤ i` keep their points, the new names get `ys`, and a name
`x > i` keeps its point under its new name `x + u`.  So `M` lowers the top point
exactly as the copy does, and the theorem of `ReflectionCertificates` extends to all
valid patterns (`ranked_of_imageCert`). -/

namespace LogicUnity.CrossRepo.ReflectionCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient
open ReflectionCertificates

/-- The facts and ordered names required by one completion request. -/
def ImageAt {Ω : Type*} [LinearOrder Ω] (S : Sys Ω)
    (xs : List Ω) (l : ℕ) (us : List Ω) : Prop :=
  ∃ ys : List Ω, ys.length = us.length ∧ ys.Pairwise (· < ·) ∧
    (∀ y ∈ ys, (∀ x ∈ xs.dropLast, x < y) ∧ (∀ x ∈ xs.drop (2 * l), y < x)) ∧
    (∀ k, k < us.length →
      S.Fact (xs.take l ++ us.take (k + 1) ++ (xs.drop l).dropLast ++ ys.take (k + 1))
        (l + k + 1)) ∧
    S.Fact (xs.take l ++ us ++ (xs.drop l).dropLast ++ ys ++ xs.drop (2 * l)) (l + us.length)

/-- A system of facts with the image axiom: the points that completion inserts exist. -/
structure ImageSys (Ω : Type*) [LinearOrder Ω] extends Sys Ω where
  image : ∀ (xs : List Ω) (l : ℕ) (us : List Ω), Fact xs l → xs.length = 2 * l + 1 → 2 ≤ l →
    us ≠ [] → us.Pairwise (· < ·) →
    (∀ u ∈ us, (∀ x ∈ xs.take l, x < u) ∧ (∀ x ∈ xs.drop l, u < x)) →
    ImageAt toSys xs l us

variable {Ω : Type*} [LinearOrder Ω]

set_option linter.unusedSectionVars false

/-- The image axiom only constrains facts of odd length `2l+1` with `l ≥ 2` (the facts of
suitable rows).  A system with no such fact satisfies it vacuously; such a system can
certify only patterns without suitable rows, where `M` performs no completion. -/
def ImageSys.ofNoSuitable (S : Sys Ω)
    (none : ∀ xs l, S.Fact xs l → xs.length = 2 * l + 1 → l < 2) : ImageSys Ω where
  toSys := S
  image xs l _ f len l2 := absurd (none xs l f len) (by omega)

theorem le_of_mem_drop {t : Row} (inc : Increasing t) {n : ℕ} (hn : n < t.length) {w : ℕ}
    (hw : w ∈ t.drop n) : t[n] ≤ w := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  rw [List.getElem_drop]
  rcases Nat.eq_zero_or_pos j with rfl | jp
  · simp
  · rw [List.length_drop] at hj
    exact (List.pairwise_iff_getElem.mp inc _ _ hn (by omega) (by omega)).le

/-- The points of a completed pattern: names `≤ i` keep their points, the new names
`i+1 … i+u` get `ys`, and a later name `x + u` gets the point of `x`. -/
def compPts (θ : ℕ → Ω) (i u : ℕ) (ys : List Ω) (y : ℕ) : Ω :=
  if y ≤ i then θ y else if y ≤ i + u then ys.getD (y - i - 1) (θ 0) else θ (y - u)

theorem compPts_low {θ : ℕ → Ω} {i u : ℕ} {ys : List Ω} {y : ℕ} (h : y ≤ i) :
    compPts θ i u ys y = θ y := by
  simp [compPts, h]

theorem compPts_mid {θ : ℕ → Ω} {i u : ℕ} {ys : List Ω} (len : ys.length = u) {y : ℕ}
    (h1 : i < y) (h2 : y ≤ i + u) : compPts θ i u ys y = ys[y - i - 1]'(by omega) := by
  simp only [compPts, show ¬y ≤ i by omega, h2, if_false, if_true]
  rw [List.getD_eq_getElem]

theorem compPts_high {θ : ℕ → Ω} {i u : ℕ} {ys : List Ω} {y : ℕ} (h : i + u < y) :
    compPts θ i u ys y = θ (y - u) := by
  simp only [compPts, show ¬y ≤ i by omega, show ¬y ≤ i + u by omega, if_false]

theorem compPts_bump (θ : ℕ → Ω) (i u : ℕ) (ys : List Ω) (x : ℕ) :
    compPts θ i u ys (bump i u x) = θ x := by
  unfold bump
  split
  · rw [compPts_high (by omega)]
    congr 1
    omega
  · exact compPts_low (by omega)

theorem compPts_range {θ : ℕ → Ω} {i u : ℕ} {ys : List Ω} (len : ys.length = u) (m : ℕ)
    (hm : m ≤ u) : (List.range' (i + 1) m).map (compPts θ i u ys) = ys.take m := by
  apply List.ext_getElem
  · simp [len]; omega
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range', List.getElem_take]
    simp only [List.length_map, List.length_range'] at h1
    rw [compPts_mid len (by omega) (by omega)]
    congr 1
    omega

/-- **The completion step.**  Under the image axiom, a certificate of `P` gives a
certificate of `comp P i T` (for a suitable row `i` and names `T` in its gap) with the
*same* top point. -/
theorem cert_comp_at (S : Sys Ω) {P : Pat} (v : Valid P) {i : ℕ} (pos : 0 < i)
    (inP : i ≤ P.length) {r : Row × ℕ} (eq : P[i - 1]'(by omega) = r)
    (suit : suitable r.1 = true) (T : Row)
    (ord : Increasing (T.insertionSort (· ≤ ·)))
    (bin : ∀ x ∈ T.insertionSort (· ≤ ·), gapLo r < x ∧ x < gapHi r)
    {θ : ℕ → Ω} (c : Cert S P θ)
    (provide : S.Fact (r.1.map θ) r.2 → (r.1.map θ).length = 2 * r.2 + 1 → 2 ≤ r.2 →
      ((T.insertionSort (· ≤ ·)).map θ) ≠ [] →
      ((T.insertionSort (· ≤ ·)).map θ).Pairwise (· < ·) →
      (∀ u ∈ (T.insertionSort (· ≤ ·)).map θ,
        (∀ x ∈ (r.1.map θ).take r.2, x < u) ∧ (∀ x ∈ (r.1.map θ).drop r.2, u < x)) →
      ImageAt S (r.1.map θ) r.2 ((T.insertionSort (· ≤ ·)).map θ)) :
    ∃ θ', Cert S (comp P i T) θ' ∧ θ' ((comp P i T).length + 1) = θ (P.length + 1) := by
  classical
  have last : P[i - 1]? = some r :=
    (List.getElem?_eq_getElem (by omega)).trans (congrArg some eq)
  by_cases z : (T.insertionSort (· ≤ ·)).length = 0
  · have e : comp P i T = P := by unfold comp; rw [if_pos z]
    rw [e]
    exact ⟨θ, c, rfl⟩
  have e : comp P i T = (P.take (i - 1) ++ compBlock r i (T.insertionSort (· ≤ ·))) ++
      (P.drop i).map (laterRow i (T.insertionSort (· ≤ ·)).length) := by
    unfold comp
    rw [if_neg z, last]
    simp only [compBlock, completedCore, List.append_assoc]
    rfl
  rw [e]
  generalize T.insertionSort (· ≤ ·) = Sx at ord bin z provide
  generalize hu : Sx.length = u at z
  have row : RowAt i r := by
    have := v.rows (i - 1) (by omega)
    rwa [eq, show i - 1 + 1 = i by omega] at this
  obtain ⟨sz, l2⟩ := suitable_size row suit
  obtain ⟨gl, ghi, gpre, gpost⟩ := gap_bounds row suit
  have rmem : r ∈ P := eq ▸ List.getElem_mem _
  have fact := c.rows r rmem
  have entry : ∀ x ∈ r.1, x ≤ i + 1 := fun x hx => row.entry_le hx
  have hiEq : gapHi r = r.1[r.2]'(by omega) := List.getD_eq_getElem _ _ _
  have ownEq : r.1[r.1.length - 2]'(by omega) = i := by
    have := row.own
    unfold fromEnd at this
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  have nextEq : r.1[2 * r.2]'(by omega) = i + 1 := by
    have := row.next
    unfold fromEnd at this
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    rw [← this]
    congr 1
    omega
  -- the points `us` of the inserted names
  have usPair : (Sx.map θ).Pairwise (· < ·) :=
    List.pairwise_map.mpr (ord.imp_of_mem (fun _ hb hab =>
      c.mono _ _ hab (by have := bin _ hb; omega)))
  have usB : ∀ w ∈ Sx.map θ, (∀ x ∈ (r.1.map θ).take r.2, x < w) ∧
      (∀ x ∈ (r.1.map θ).drop r.2, w < x) := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    have bt := bin t ht
    constructor
    · intro x hx
      rw [← List.map_take] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact c.mono _ _ (lt_of_le_of_lt (gpre a ha) bt.1) (by omega)
    · intro x hx
      rw [← List.map_drop] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have := le_of_mem_drop row.increasing (n := r.2) (by omega) ha
      have am := entry a (List.mem_of_mem_drop ha)
      exact c.mono _ _ (by omega) (by omega)
  have usNe : Sx.map θ ≠ [] := by
    intro h
    rw [List.map_eq_nil_iff] at h
    rw [h] at hu
    simp at hu
    omega
  obtain ⟨ys, ylen, ypair, ybound, yrows, yfinal⟩ :=
    provide fact (by simp [sz]) l2 usNe usPair usB
  rw [List.length_map, hu] at ylen
  have dropEq : (r.1.map θ).drop (2 * r.2) = [θ (i + 1)] := by
    rw [← List.map_drop, List.drop_eq_getElem_cons (by omega), nextEq,
      List.drop_eq_nil_of_le (by omega)]
    rfl
  have ownMem : θ i ∈ (r.1.map θ).dropLast := by
    rw [← List.map_dropLast]
    apply List.mem_map_of_mem
    have := List.getElem_mem (l := r.1.dropLast) (n := r.1.length - 2) (by simp; omega)
    rwa [List.getElem_dropLast, ownEq] at this
  have yIn : ∀ y ∈ ys, θ i < y ∧ y < θ (i + 1) := by
    intro y hy
    obtain ⟨a, b⟩ := ybound y hy
    exact ⟨a _ ownMem, b _ (by rw [dropEq]; simp)⟩
  have lenU : ((P.take (i - 1) ++ compBlock r i Sx) ++ (P.drop i).map (laterRow i u)).length =
      P.length + u := by
    simp only [List.length_append, List.length_take, comp_block_length, List.length_map,
      List.length_drop, hu]
    omega
  have iN : i < P.length + 1 := by omega
  have mono : ∀ a b, a < b → b ≤ P.length + u + 1 → (compPts θ i u ys) a < (compPts θ i u ys) b := by
    intro a b ab top
    by_cases bi : b ≤ i
    · rw [compPts_low (by omega), compPts_low bi]
      exact c.mono _ _ ab (by omega)
    by_cases bm : b ≤ i + u
    · rw [compPts_mid ylen (by omega) bm]
      by_cases ai : a ≤ i
      · rw [compPts_low ai]
        exact lt_of_le_of_lt (c.le ai (by omega)) (yIn _ (List.getElem_mem _)).1
      · rw [compPts_mid ylen (by omega) (by omega)]
        exact List.pairwise_iff_getElem.mp ypair _ _ _ _ (by omega)
    · rw [compPts_high (y := b) (by omega)]
      have up : θ (i + 1) ≤ θ (b - u) := c.le (by omega) (by omega)
      by_cases ai : a ≤ i
      · rw [compPts_low ai]
        exact lt_of_lt_of_le (lt_of_le_of_lt (c.le ai (by omega))
          (c.mono i (i + 1) (by omega) (by omega))) up
      by_cases am : a ≤ i + u
      · rw [compPts_mid ylen (by omega) am]
        exact lt_of_lt_of_le (yIn _ (List.getElem_mem _)).2 up
      · rw [compPts_high (y := a) (by omega)]
        exact c.mono _ _ (by omega) (by omega)
  -- the completed rows are the lists of the image axiom
  have coreMap : ∀ W : Row, (∀ x ∈ completedCore r W, x ≤ i) →
      (completedCore r W).map (compPts θ i u ys) =
        (r.1.map θ).take r.2 ++ W.map θ ++ ((r.1.map θ).drop r.2).dropLast := by
    intro W hW
    rw [List.map_congr_left (fun x hx => compPts_low (hW x hx))]
    simp only [completedCore, List.map_append, List.map_take, List.map_drop, List.map_dropLast]
  refine ⟨compPts θ i u ys, ⟨fun a b ab top => mono a b ab (by rw [lenU] at top; exact top), ?_⟩, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | later
    · rcases List.mem_append.mp hq with old | blk
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem old
        rw [List.getElem_take]
        have kl : k < i - 1 := by simp only [List.length_take] at hk; omega
        have rk := v.rows k (by omega)
        rw [List.map_congr_left (fun x hx => compPts_low (by have := rk.entry_le hx; omega))]
        exact c.rows _ (List.getElem_mem _)
      · unfold compBlock at blk
        rcases List.mem_append.mp blk with mid | fin
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mid
          have ku : k < u := by rw [← hu]; simpa using hk
          have b (x : ℕ) (hx : x ∈ Sx.take (k + 1)) := bin x ((List.take_sublist ..).subset hx)
          have core := (core_order row suit ord.take b).2.1
          change S.Fact ((completedCore r (Sx.take (k + 1)) ++
            List.range' (i + 1) (k + 1)).map (compPts θ i u ys)) (r.2 + k + 1)
          rw [List.map_append, coreMap _ core, compPts_range ylen _ (by omega)]
          simp only [List.map_take]
          have := yrows k (by simp; omega)
          simpa only [List.append_assoc] using this
        · obtain rfl := List.mem_singleton.mp fin
          have core := (core_order row suit ord bin).2.1
          change S.Fact ((completedCore r Sx ++ List.range' (i + 1) (Sx.length + 1)).map (compPts θ i u ys))
            (r.2 + Sx.length)
          rw [hu, List.map_append, coreMap _ core, List.range'_concat, List.map_append,
            compPts_range ylen _ le_rfl, List.take_of_length_le (l := ys) (by omega)]
          have top : (compPts θ i u ys) (i + 1 + 1 * u) = θ (i + 1) := by
            rw [compPts_high (by omega)]
            congr 1
            omega
          simp only [List.map_cons, List.map_nil, top]
          have := yfinal
          rw [dropEq, List.length_map, hu] at this
          simpa only [List.append_assoc] using this
    · obtain ⟨q0, h0, rfl⟩ := List.mem_map.mp later
      have back : (compPts θ i u ys ∘ bump i u) = θ := funext (compPts_bump θ i u ys)
      simp only [laterRow, List.map_map, back]
      exact c.rows _ (List.mem_of_mem_drop h0)
  · rw [lenU, compPts_high (by omega)]
    congr 1
    omega

/-- Unrestricted image supply gives the original completion theorem. -/
theorem cert_comp (S : ImageSys Ω) {P : Pat} (v : Valid P) {i : ℕ} (pos : 0 < i)
    (inP : i ≤ P.length) {r : Row × ℕ} (eq : P[i - 1]'(by omega) = r)
    (suit : suitable r.1 = true) (T : Row)
    (ord : Increasing (T.insertionSort (· ≤ ·)))
    (bin : ∀ x ∈ T.insertionSort (· ≤ ·), gapLo r < x ∧ x < gapHi r)
    {θ : ℕ → Ω} (c : Cert S.toSys P θ) :
    ∃ θ', Cert S.toSys (comp P i T) θ' ∧ θ' ((comp P i T).length + 1) = θ (P.length + 1) :=
  cert_comp_at S.toSys v pos inP eq suit T ord bin c (S.image _ _ _)

/-- Only the actual chain queried by `fullcomp` needs an image, for a current
valid certified context. No supply is requested for the empty chain. -/
def ChainImage (S : Sys Ω) : Prop :=
  ∀ (P : Pat), Valid P → ∀ (k : ℕ) (idx : k < P.length), suitable P[k].1 = true →
    ∀ (θ : ℕ → Ω), Cert S P θ →
    let r := P[k]
    let us := ((inserted P (gapLo r) (gapHi r)).insertionSort (· ≤ ·)).map θ
    S.Fact (r.1.map θ) r.2 → (r.1.map θ).length = 2 * r.2 + 1 → 2 ≤ r.2 →
    us ≠ [] → us.Pairwise (· < ·) →
    (∀ u ∈ us, (∀ x ∈ (r.1.map θ).take r.2, x < u) ∧ (∀ x ∈ (r.1.map θ).drop r.2, u < x)) →
    ImageAt S (r.1.map θ) r.2 us

theorem ImageSys.chainImage (S : ImageSys Ω) : ChainImage S.toSys :=
  fun _ _ _ _ _ _ _ => S.image _ _ _

/-- `fullcomp` at a suitable row keeps a certificate and its top point. -/
theorem cert_fullcomp_chain (S : Sys Ω) (supply : ChainImage S) {P : Pat} (v : Valid P) {k : ℕ} (idx : k < P.length)
    (suit : suitable P[k].1 = true) {θ : ℕ → Ω} (c : Cert S P θ) :
    ∃ θ', Cert S (fullcomp P (k + 1)) θ' ∧
      θ' ((fullcomp P (k + 1)).length + 1) = θ (P.length + 1) := by
  let r := P[k]
  let T := inserted P (gapLo r) (gapHi r)
  have row : RowAt (k + 1) r := v.rows k idx
  have bound : gapHi r ≤ P.length := by have := (gap_bounds row suit).2.1; omega
  have defn : fullcomp P (k + 1) = comp P (k + 1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel, List.getElem?_eq_getElem idx]
    rfl
  have h := inserted_sort v (lo := gapLo r) bound
  rw [defn]
  exact cert_comp_at S v (i := k + 1) (by omega) (by omega) (r := r) (by congr 1) suit T h.1 h.2 c
    (supply P v k idx suit θ c)

/-- The fold of `M`: completing at a decreasing list of suitable rows keeps a certificate
and its top point. -/
theorem cert_complete_chain (S : Sys Ω) (supply : ChainImage S) {Q : Pat} :
    ∀ (is : List ℕ) {P : Pat} {θ : ℕ → Ω}, Valid P → List.Pairwise (· > ·) is →
      (∀ k ∈ is, ∃ h : k < P.length, ∃ g : k < Q.length, P[k] = Q[k] ∧
        suitable Q[k].1 = true) →
      Cert S P θ →
      ∃ θ', Cert S (is.foldl (fun X k => fullcomp X (k + 1)) P) θ' ∧
        θ' ((is.foldl (fun X k => fullcomp X (k + 1)) P).length + 1) = θ (P.length + 1)
  | [], _, θ, _, _, _, c => ⟨θ, c, rfl⟩
  | k :: K, P, θ, v, order, items, c => by
    obtain ⟨hk, hq, eq, suit⟩ := items k (List.mem_cons_self ..)
    have good : suitable P[k].1 = true := by rwa [eq]
    obtain ⟨new, kept, len⟩ := fullcomp_post v hk good
    obtain ⟨θ₁, c₁, top₁⟩ := cert_fullcomp_chain S supply v hk good c
    have items' : ∀ j ∈ K, ∃ h : j < (fullcomp P (k + 1)).length, ∃ g : j < Q.length,
        (fullcomp P (k + 1))[j] = Q[j] ∧ suitable Q[j].1 = true := by
      intro j hj
      obtain ⟨jp, jq, same, fit⟩ := items j (List.mem_cons_of_mem _ hj)
      have earlier := (List.pairwise_cons.mp order).1 j hj
      have jl : j < (P.take k).length := by rw [List.length_take]; omega
      have eq' := kept.getElem jl
      rw [List.getElem_take] at eq'
      exact ⟨jp.trans_le len, jq, eq'.symm.trans same, fit⟩
    obtain ⟨θ₂, c₂, top₂⟩ := cert_complete_chain S supply K new (List.pairwise_cons.mp order).2 items' c₁
    exact ⟨θ₂, c₂, top₂.trans top₁⟩

/-- **`M` with completion.**  Under the image axiom a certificate of a valid pattern gives
one of its `M` call with a strictly smaller top point: the copy lowers it, and every
completion keeps it. -/
theorem cert_M_chain (S : Sys Ω) (supply : ChainImage S) {P Q : Pat} (v : Valid P) (run : M P = some Q)
    {θ : ℕ → Ω} (c : Cert S P θ) :
    ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) := by
  unfold M at run
  obtain ⟨C, cp, rfl⟩ := Option.map_eq_some_iff.mp run
  have h := copied_valid v cp
  obtain ⟨θ₁, c₁, lt⟩ := cert_copied S v cp c
  obtain ⟨θ₂, c₂, eq⟩ := cert_complete_chain S supply (Q := C)
    ((List.range C.length).reverse.filter (fun k => suitable (C.getD k ([], 0)).1)) h
    (List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse)
    (by
      intro k hk
      have mem := List.mem_filter.mp hk
      have bound := List.mem_range.mp (List.mem_reverse.mp mem.1)
      exact ⟨bound, bound, rfl, by simpa only [List.getD_eq_getElem _ _ bound] using mem.2⟩)
    c₁
  exact ⟨θ₂, c₂, eq ▸ lt⟩

/-- An actual raw call carries a certificate to a strictly smaller top.
This is valid independently of well-foundedness of the carrier. -/
theorem cert_call_chain (S : Sys Ω) (supply : ChainImage S) {P Q : Pat} {θ : ℕ → Ω}
    (v : Valid P) (c : Cert S P θ) (step : StepR rawStep Q P) :
    ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) := by
  obtain ⟨m, hm⟩ := step
  have size : 2 < P.length := by
    have := v.base_len
    by_contra! no
    exact step_zero (by simp [Raw.case, show P.length = 2 by omega]) hm
  cases e : Raw.case P with
  | zero => exact (step_zero e hm).elim
  | del =>
    rw [step_del e hm]
    exact ⟨θ, cert_dropLast c (by omega)⟩
  | successor =>
    rw [step_succ e hm]
    exact ⟨θ, cert_dropLast c (by omega)⟩
  | limit =>
    obtain ⟨Y, a, rfl, pa, le⟩ := limit_node v e
    rw [node_step v pa le] at hm
    cases hm
    have two : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by
      have := Nat.one_le_two_pow (n := m + 1)
      omega
    obtain ⟨θ', c', inv⟩ := cert_copies S v pa le c (2 ^ (m + 1) - 1)
    rw [← two] at c'
    refine ⟨θ', c', ?_⟩
    have lenQ : (Y.take (a - 1) ++ copies a (Y.drop (a - 1)) (2 ^ (m + 1))).length + 1 =
        a + (Y.length + 1 - a) * (2 ^ (m + 1) - 1) + (Y.length + 1 - a) := by
      simp only [List.length_append, List.length_take, copies_len, List.length_drop]
      have e1 : min (a - 1) Y.length = a - 1 := by omega
      rw [e1]
      have e2 : Y.length - (a - 1) = Y.length + 1 - a := by omega
      rw [e2]
      conv_lhs => rw [two, Nat.mul_succ]
      omega
    rw [lenQ, inv _ le_rfl]
    exact c.mono _ _ (by simp; omega) (by simp)
  | M =>
    have run : M P = some Q :=
      (show m = 0 ∧ M P = some Q by simpa [rawStep, e] using hm).2
    exact cert_M_chain S supply v run c

/-- **Every valid certified pattern is accessible**, over a well-order and with
chain image supply. No restriction on the class of patterns. -/
theorem acc_of_chainCert [WellFoundedLT Ω] (S : Sys Ω) (supply : ChainImage S) {P : Pat} {θ : ℕ → Ω}
    (v : Valid P) (c : Cert S P θ) : Acc (StepR rawStep) P := by
  suffices H : ∀ cap : Ω, ∀ P θ, θ (P.length + 1) = cap → Valid P → Cert S P θ →
      Acc (StepR rawStep) P from H _ P θ rfl v c
  intro cap
  induction cap using WellFoundedLT.induction with
  | ind cap ih =>
    intro P θ top v c
    refine .intro P ?_
    intro Q step
    obtain ⟨θ', c', lt⟩ := cert_call_chain S supply v c step
    obtain ⟨_, hm⟩ := step
    exact ih _ (top ▸ lt) Q θ' rfl (raw_call_valid v hm) c'

/-- **General I-1 from certificates.**  A valid pattern with a certificate in a system
with the image axiom over a well-order has a rank. -/
theorem ranked_of_chainCert [WellFoundedLT Ω] (S : Sys Ω) (supply : ChainImage S) {P : Pat} {θ : ℕ → Ω}
    (v : Valid P) (c : Cert S P θ) : Ranked P :=
  (ranked_iff_acc v).mpr (acc_of_chainCert S supply v c)

theorem cert_fullcomp (S : ImageSys Ω) {P : Pat} (v : Valid P) {k : ℕ} (idx : k < P.length)
    (suit : suitable P[k].1 = true) {θ : ℕ → Ω} (c : Cert S.toSys P θ) :
    ∃ θ', Cert S.toSys (fullcomp P (k + 1)) θ' ∧
      θ' ((fullcomp P (k + 1)).length + 1) = θ (P.length + 1) :=
  cert_fullcomp_chain S.toSys S.chainImage v idx suit c

theorem cert_complete (S : ImageSys Ω) {Q : Pat} :
    ∀ (is : List ℕ) {P : Pat} {θ : ℕ → Ω}, Valid P → List.Pairwise (· > ·) is →
      (∀ k ∈ is, ∃ h : k < P.length, ∃ g : k < Q.length, P[k] = Q[k] ∧
        suitable Q[k].1 = true) →
      Cert S.toSys P θ →
      ∃ θ', Cert S.toSys (is.foldl (fun X k => fullcomp X (k + 1)) P) θ' ∧
        θ' ((is.foldl (fun X k => fullcomp X (k + 1)) P).length + 1) = θ (P.length + 1) :=
  cert_complete_chain S.toSys S.chainImage

theorem cert_M (S : ImageSys Ω) {P Q : Pat} (v : Valid P) (run : M P = some Q)
    {θ : ℕ → Ω} (c : Cert S.toSys P θ) :
    ∃ θ', Cert S.toSys Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) :=
  cert_M_chain S.toSys S.chainImage v run c

theorem acc_of_imageCert [WellFoundedLT Ω] (S : ImageSys Ω) {P : Pat} {θ : ℕ → Ω}
    (v : Valid P) (c : Cert S.toSys P θ) : Acc (StepR rawStep) P :=
  acc_of_chainCert S.toSys S.chainImage v c

theorem ranked_of_imageCert [WellFoundedLT Ω] (S : ImageSys Ω) {P : Pat} {θ : ℕ → Ω}
    (v : Valid P) (c : Cert S.toSys P θ) : Ranked P :=
  ranked_of_chainCert S.toSys S.chainImage v c

end LogicUnity.CrossRepo.ReflectionCompletion

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.cert_comp
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.cert_M
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.acc_of_imageCert
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.ranked_of_imageCert
