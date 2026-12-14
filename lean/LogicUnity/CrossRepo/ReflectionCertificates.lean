import LogicUnity.Lanes.AstraA8.Blocks

/-! Certificates by reflection of finite configurations.

A certificate of a pattern is a strictly increasing assignment of points of a linear
order to the names `0, …, length + 1`, such that every row is a *fact* at its points.
The only properties of facts used are

* `reflect`: for a fact at `x₀ < … < x_(k-1) < top` with step `l`, every finite set
  of points below `top` has an order-preserving map `h` that is the identity below
  the fact's points, sends `x_(i+l)` to `x_i`, and sends facts to facts;
* `pointer`: a fact at `x₀, x₁, x₂, a, b, c` with step 3, together with the fact of
  the first base row at `x₀, x₁, x₂`, gives a fact at `a, b, c` with step 1.

No map is applied upward, no new point is ever created above an old one, and no
change of model occurs: the copy of a pattern, the deletion of its last row and
every expansion of a limit row have certificates in the same system whose top
point is strictly smaller.  Over a well-order every certified pattern of a class
that is closed under calls and performs no completion is therefore accessible.
Clean patterns form such a class.  `ReflectionCertificatesClean` weakens the
hypothesis for them: only rows with head at least 3 and the pointer triples of limit
rows need to reflect.

Completion (the insertion of rows after a copy) is not covered here: it needs the
image of a point under the map of a fact, which reflection does not supply. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA8

/-- Facts on finite lists of points, closed under reflection of finite configurations. -/
structure Sys (Ω : Type*) [LinearOrder Ω] where
  Fact : List Ω → ℕ → Prop
  reflect : ∀ (xs : List Ω) (top : Ω) (l : ℕ), Fact (xs ++ [top]) l →
    ∀ F : Finset Ω, (∀ y ∈ F, y < top) →
    ∃ h : Ω → Ω, (∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z) ∧
      (∀ y ∈ F, (∀ z ∈ xs, y < z) → h y = y) ∧
      (∀ i a b, xs[i]? = some a → xs[i + l]? = some b → b ∈ F → h b = a) ∧
      (∀ ys m, Fact ys m → (∀ y ∈ ys, y ∈ F) → Fact (ys.map h) m)
  pointer : ∀ x0 x1 x2 a b c, Fact [x0, x1, x2] 1 → Fact [x0, x1, x2, a, b, c] 3 → Fact [a, b, c] 1

variable {Ω : Type*} [LinearOrder Ω]

/-- A certificate: increasing points for the names, every row a fact. -/
structure Cert (S : Sys Ω) (P : Pat) (θ : ℕ → Ω) : Prop where
  mono : ∀ i j, i < j → j ≤ P.length + 1 → θ i < θ j
  rows : ∀ r ∈ P, S.Fact (r.1.map θ) r.2

theorem Cert.le {S : Sys Ω} {P : Pat} {θ : ℕ → Ω} (c : Cert S P θ) {i j : ℕ} (ij : i ≤ j)
    (top : j ≤ P.length + 1) : θ i ≤ θ j := by
  rcases eq_or_lt_of_le ij with rfl | lt
  · exact le_rfl
  · exact (c.mono i j lt top).le

/-- Deleting the last row keeps the certificate and lowers the top point. -/
theorem cert_dropLast {S : Sys Ω} {P : Pat} {θ : ℕ → Ω} (c : Cert S P θ) (pos : 0 < P.length) :
    Cert S P.dropLast θ ∧ θ (P.dropLast.length + 1) < θ (P.length + 1) := by
  have len : P.dropLast.length = P.length - 1 := List.length_dropLast
  refine ⟨⟨fun i j ij top => c.mono i j ij (by omega),
    fun r hr => c.rows r (List.mem_of_mem_dropLast hr)⟩, ?_⟩
  exact c.mono _ _ (by omega) le_rfl

theorem index_lt {t : Row} (inc : Increasing t) {i j : ℕ} (hi : i < t.length) (hj : j < t.length)
    (lt : t[i] < t[j]) : i < j := by
  by_contra! le
  rcases eq_or_lt_of_le le with rfl | less
  · exact lt_irrefl _ lt
  · have := List.pairwise_iff_getElem.mp inc _ _ hj hi less
    omega

/-- The three ways an entry is copied. -/
theorem entry_cases {n x y : ℕ} {r : Row × ℕ} (tag : RowAt n r)
    (e : apEntry r.1 r.2 x = some y) :
    (x < r.1.headD 0 ∧ y = x) ∨
    (∃ i, i + r.2 + 2 < r.1.length ∧ r.1[i]? = some x ∧ r.1[i + r.2]? = some y) ∨
    (cutLo r ≤ x ∧ x ≤ cutHi r ∧ y = n + x - cutLo r) := by
  have fit := tag.step_fits
  unfold apEntry at e
  split at e
  · contradiction
  rename_i hi
  split at e
  · rename_i low
    exact .inl ⟨low, (Option.some.inj e).symm⟩
  rename_i high
  split at e
  · rename_i below
    split at e
    · rename_i mem
      right; left
      have il : r.1.idxOf x < r.1.length := List.idxOf_lt_length_of_mem mem
      have at_i : r.1[r.1.idxOf x] = x := List.getElem_idxOf il
      have cut : r.1.length - (r.2 + 2) < r.1.length := by omega
      have lt : r.1[r.1.idxOf x] < r.1[r.1.length - (r.2 + 2)] := by
        rw [at_i]
        simpa only [fromEnd, List.getD_eq_getElem _ _ cut] using below
      have idx := index_lt tag.increasing il cut lt
      have room : r.1.idxOf x + r.2 < r.1.length := by omega
      refine ⟨r.1.idxOf x, by omega, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem il, at_i]
      · rw [List.getElem?_eq_getElem room]
        rw [List.getD_eq_getElem _ _ room] at e
        exact e
    · contradiction
  · rename_i above
    right; right
    refine ⟨by simpa only [cutLo, not_lt] using above, by simpa only [cutHi, not_lt] using hi, ?_⟩
    have own := tag.own
    have eq := Option.some.inj e
    simp only [cutLo]
    omega

theorem map_of_forall₂ {α β : Type} {γ : Type*} {R : α → β → Prop} {f : β → γ} {g : α → γ}
    {s : List α} {t : List β} (rel : List.Forall₂ R s t) (h : ∀ x y, R x y → f y = g x) :
    t.map f = s.map g := by
  induction rel with
  | nil => rfl
  | cons hd _ ih => simp only [List.map_cons, h _ _ hd, ih]

/-- **The copy.** A certificate of a pattern gives a certificate of its copy with a
strictly smaller top point.  The old rows sit at reflected points; each copied row
sits at the points of the row it was copied from. -/
theorem cert_copiedWith (S : Sys Ω) {P Q : Pat} {r : Row × ℕ} {θ : ℕ → Ω} (hp : Valid P)
    (size : 2 < P.length) (tag : RowAt P.length r) (last : r ∈ P)
    (run : copiedWith P r.1 r.2 = some Q) (c : Cert S P θ) :
    ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) := by
  classical
  let L := P.dropLast
  have validL := hp.dropLast size
  have lenL : L.length = P.length - 1 := List.length_dropLast
  have bound := cuts tag
  have fit := tag.step_fits
  have three := tag.nontrivial
  change (if r.1.length < r.2 + 2 ∨ cutLo r < 1 then none else
    (optMap (remap r) (spanRows P r)).map (L ++ ·)) = some Q at run
  split at run
  · contradiction
  rename_i ok
  have pos : 0 < cutLo r := by
    by_contra h
    exact ok (Or.inr (by omega))
  cases mapE : optMap (remap r) (spanRows P r) with
  | none => simp [mapE] at run
  | some C =>
    have eq : L ++ C = Q := by simpa [mapE] using run
    subst Q
    have rel := optMap_rel _ mapE
    have lenC : C.length = cutHi r - cutLo r :=
      rel.length_eq.symm.trans (span_length pos bound.2)
    set n := P.length with hn
    -- the last row as a list of points with its top
    have ne : r.1 ≠ [] := by
      intro h
      rw [h] at three
      simp at three
    have lastIdx : r.1.length - 1 < r.1.length := by omega
    have ownIdx : r.1.length - 2 < r.1.length := by omega
    have loIdx : r.1.length - (r.2 + 2) < r.1.length := by omega
    have topEq : r.1.getLast ne = n + 1 := by
      rw [List.getLast_eq_getElem]
      have := tag.next
      rwa [fromEnd, List.getD_eq_getElem _ _ lastIdx] at this
    have ownEq : r.1[r.1.length - 2] = n := by
      have := tag.own
      rwa [fromEnd, List.getD_eq_getElem _ _ ownIdx] at this
    have loEq : r.1[r.1.length - (r.2 + 2)] = cutLo r := by
      simp only [cutLo, fromEnd, List.getD_eq_getElem _ _ loIdx]
    have split : r.1 = r.1.dropLast ++ [n + 1] := by
      rw [← topEq]
      exact (List.dropLast_append_getLast ne).symm
    have lenD : r.1.dropLast.length = r.1.length - 1 := List.length_dropLast
    have getD' : ∀ j (hj : j < r.1.length - 1),
        (r.1.dropLast.map θ)[j]? = some (θ (r.1[j]'(by omega))) := by
      intro j hj
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [lenD]; exact hj),
        List.getElem_dropLast]
      rfl
    have fact : S.Fact (r.1.dropLast.map θ ++ [θ (n + 1)]) r.2 := by
      have := c.rows r last
      rw [split, List.map_append] at this
      simpa using this
    -- entries of the last row
    have entry_le_top : ∀ x ∈ r.1, x ≤ n + 1 := fun x hx => tag.entry_le hx
    have head_le : ∀ x ∈ r.1, r.1.headD 0 ≤ x := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have z : 0 < r.1.length := by omega
      rw [head_getD, List.getD_eq_getElem _ _ z]
      rcases Nat.eq_zero_or_pos j with rfl | jp
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp tag.increasing _ _ z hj jp).le
    have head_lt_own : r.1.headD 0 < n := by
      have z : 0 < r.1.length := by omega
      rw [head_getD, List.getD_eq_getElem _ _ z, ← ownEq]
      exact List.pairwise_iff_getElem.mp tag.increasing _ _ z ownIdx (by omega)
    let F : Finset Ω := (Finset.range (n + 1)).image θ
    have inF : ∀ x, x ≤ n → θ x ∈ F := fun x hx =>
      Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩
    have below : ∀ y ∈ F, y < θ (n + 1) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact c.mono i (n + 1) (Finset.mem_range.mp hi) le_rfl
    obtain ⟨h, hmono, hfix, hstep, hfact⟩ := S.reflect _ _ _ fact F below
    -- the own point of the last row is sent to the lower cut
    have own_to_cut : h (θ n) = θ (cutLo r) := by
      have a := getD' (r.1.length - (r.2 + 2)) (by omega)
      have b := getD' (r.1.length - 2) (by omega)
      rw [loEq] at a
      rw [ownEq] at b
      have idx : r.1.length - (r.2 + 2) + r.2 = r.1.length - 2 := by omega
      exact hstep _ _ _ a (idx ▸ b) (inF n le_rfl)
    let θ' : ℕ → Ω := fun y => if y < n then h (θ y) else θ (y + cutLo r - n)
    have low : ∀ x, x ≤ n → θ' x = h (θ x) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | lt
      · simp only [θ', lt_irrefl, if_false]
        rw [own_to_cut]
        congr 1
        omega
      · simp only [θ', lt, if_true]
    have high : ∀ y, n ≤ y → θ' y = θ (y + cutLo r - n) := by
      intro y hy
      simp only [θ', show ¬y < n by omega, if_false]
    -- every copied entry keeps its point
    have keep : ∀ x y, apEntry r.1 r.2 x = some y → θ' y = θ x := by
      intro x y e
      rcases entry_cases tag e with ⟨lowx, rfl⟩ | ⟨i, room, xi, yi⟩ | ⟨lo, up, rfl⟩
      · rw [low y (by omega)]
        apply hfix _ (inF y (by omega))
        intro z hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        have wr := List.mem_of_mem_dropLast hw
        exact c.mono y w (lt_of_lt_of_le lowx (head_le w wr)) (entry_le_top w wr)
      · have il : i < r.1.length := by omega
        have jl : i + r.2 < r.1.length := by omega
        rw [List.getElem?_eq_getElem il] at xi
        rw [List.getElem?_eq_getElem jl] at yi
        have ex := Option.some.inj xi
        have ey := Option.some.inj yi
        have yn : y < n := by
          rw [← ey, ← ownEq]
          exact List.pairwise_iff_getElem.mp tag.increasing _ _ jl ownIdx (by omega)
        rw [low y yn.le]
        have a := getD' i (by omega)
        have b := getD' (i + r.2) (by omega)
        rw [ex] at a
        rw [ey] at b
        exact hstep _ _ _ a b (inF y yn.le)
      · rw [high _ (by omega)]
        congr 1
        omega
    refine ⟨θ', ⟨?_, ?_⟩, ?_⟩
    · -- order
      intro i j ij top
      simp only [List.length_append, lenL, lenC] at top
      by_cases jn : j < n
      · rw [low i (by omega), low j jn.le]
        exact hmono _ (inF i (by omega)) _ (inF j jn.le) (c.mono i j ij (by omega))
      · rw [high j (by omega)]
        by_cases i_lt : i < n
        · rw [low i i_lt.le]
          have first : h (θ i) < θ (cutLo r) := by
            rw [← own_to_cut]
            exact hmono _ (inF i i_lt.le) _ (inF n le_rfl) (c.mono i n i_lt (by omega))
          exact lt_of_lt_of_le first (c.le (by omega) (by omega))
        · rw [high i (by omega)]
          exact c.mono _ _ (by omega) (by omega)
    · -- rows
      intro q hq
      rcases List.mem_append.mp hq with old | new
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem old
        have row := validL.rows i hi
        have small : ∀ x ∈ L[i].1, x ≤ n := by
          intro x hx
          have := row.entry_le hx
          omega
        have eqm : L[i].1.map θ' = (L[i].1.map θ).map h := by
          rw [List.map_map]
          exact List.map_congr_left (fun x hx => low x (small x hx))
        rw [eqm]
        apply hfact _ _ (c.rows _ (List.mem_of_mem_dropLast (List.getElem_mem hi)))
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact inF x (small x hx)
      · obtain ⟨k, kc, rfl⟩ := List.getElem_of_mem new
        have ks : k < (spanRows P r).length := by rw [rel.length_eq]; exact kc
        have hm := rel.get ks kc
        have src : (spanRows P r)[k] ∈ P :=
          List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem ks))
        change remap r (spanRows P r)[k] = some C[k] at hm
        generalize (spanRows P r)[k] = a at hm src
        unfold remap at hm
        obtain ⟨t, ht, eqt⟩ := Option.map_eq_some_iff.mp hm
        rw [← eqt]
        unfold ap at ht
        split at ht
        · contradiction
        have rows := optMap_rel _ ht
        change S.Fact (t.map θ') a.2
        rw [map_of_forall₂ rows keep]
        exact c.rows a src
    · -- the top point
      have len : (L ++ C).length + 1 = n + (cutHi r - cutLo r) := by
        simp only [List.length_append, lenL, lenC]
        omega
      rw [len, high _ (by omega)]
      exact c.mono _ _ (by omega) le_rfl

theorem cert_copied (S : Sys Ω) {P Q : Pat} {θ : ℕ → Ω} (hp : Valid P) (run : copied P = some Q)
    (c : Cert S P θ) : ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) := by
  unfold copied at run
  split at run
  · contradiction
  rename_i len
  have size : 2 < P.length := by have := hp.base_len; omega
  cases endR : P.getLast? with
  | none => simp [endR] at run
  | some x =>
    rcases x with ⟨t, l⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at endR
    have tag := hp.rows (P.length - 1) (by omega)
    rw [Option.some.inj endR, show P.length - 1 + 1 = P.length by omega] at tag
    have mem : (t, l) ∈ P := Option.some.inj endR ▸ List.getElem_mem _
    simp only [List.getLast?_eq_getElem?] at run
    rw [List.getElem?_eq_getElem (by omega)] at run
    simp only [Option.some.inj endR] at run
    exact cert_copiedWith S hp size tag mem run c

theorem copies_entries {a b : ℕ} {B : Pat} (len : B.length = b)
    (bound : ∀ s ∈ B, ∀ x ∈ s.1, x ≤ a + b) (j : ℕ) :
    ∀ s ∈ copies a B j, ∀ x ∈ s.1, x ≤ a + b * j := by
  induction j with
  | zero => intro s hs; simp [copies] at hs
  | succ j ih =>
    intro s hs x hx
    rcases List.mem_append.mp hs with old | new
    · have := ih s old x hx
      rw [Nat.mul_succ]
      omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp new
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      have := bound q hq w hw
      rw [len, Nat.mul_succ]
      unfold sh
      split <;> omega

/-- **Expansion of a limit row.** Every number of block copies has a certificate
whose top point is the own point of the limit row. -/
theorem cert_copies (S : Sys Ω) {Y : Pat} {a : ℕ} {θ : ℕ → Ω}
    (v : Valid (Y ++ [nodeRow a (Y.length + 1)])) (a3 : 3 ≤ a) (aY : a ≤ Y.length)
    (c : Cert S (Y ++ [nodeRow a (Y.length + 1)]) θ) (k : ℕ) :
    ∃ θ', Cert S (Y.take (a - 1) ++ copies a (Y.drop (a - 1)) (k + 1)) θ' ∧
      ∀ r, r ≤ Y.length + 1 - a →
        θ' (a + (Y.length + 1 - a) * k + r) = θ (a + r) := by
  classical
  set U := Y.take (a - 1) with hU
  set B := Y.drop (a - 1) with hB
  set b := Y.length + 1 - a with hb
  set N := Y.length + 1 with hN
  have lenU : U.length = a - 1 := by rw [hU, List.length_take]; omega
  have lenB : B.length = b := by rw [hB, List.length_drop]; omega
  have split : U ++ B = Y := List.take_append_drop _ _
  have size : 2 < (Y ++ [nodeRow a N]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have vY : Valid Y := by simpa using v.dropLast size
  have cY : Cert S Y θ := by
    have := (cert_dropLast c (by simp)).1
    simpa using this
  have boundB : ∀ s ∈ B, ∀ x ∈ s.1, x ≤ a + b := by
    intro s hs x hx
    have inY : s ∈ Y := List.mem_of_mem_drop hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inY
    have := (vY.rows i hi).entry_le hx
    omega
  have boundU : ∀ s ∈ U, ∀ x ∈ s.1, x ≤ a := by
    intro s hs x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have iY : i < Y.length := by rw [lenU] at hi; omega
    have e : U[i] = Y[i] := by simp only [hU, List.getElem_take]
    rw [e] at hx
    have := (vY.rows i iY).entry_le hx
    rw [lenU] at hi
    omega
  have nodeEq : nodeRow a N = ([0, 1, 2, a, N, N + 1], 3) := by
    unfold nodeRow
    rw [if_neg (by omega)]
  have ptr : S.Fact [θ a, θ N, θ (N + 1)] 1 := by
    have := c.rows (nodeRow a N) (by simp)
    rw [nodeEq] at this
    have b0 : (([0, 1, 2], 1) : Row × ℕ) ∈ Y ++ [nodeRow a N] :=
      v.starts.subset (by simp [base])
    exact S.pointer _ _ _ _ _ _ (c.rows _ b0) this
  have topC : (Y ++ [nodeRow a N]).length + 1 = N + 1 := by simp [hN]
  induction k with
  | zero =>
    refine ⟨θ, ?_, fun r _ => by simp⟩
    have id : B.map (mapRow (sh a (B.length * 0))) = B := by
      have e : sh a 0 = id := by funext x; simp [sh]
      have e' : mapRow (sh a 0) = id := by
        funext s
        simp [mapRow, e]
      rw [Nat.mul_zero, e', List.map_id]
    change Cert S (U ++ (copies a B 0 ++ B.map (mapRow (sh a (B.length * 0))))) θ
    rw [id]
    simpa [copies, split] using cY
  | succ k ih =>
    obtain ⟨θ₁, c₁, inv⟩ := ih
    set T := a + b * (k + 1) with hT
    have lenX : (U ++ copies a B (k + 1)).length + 1 = T := by
      simp only [List.length_append, lenU, copies_len, lenB, hT]
      omega
    have topPt : θ₁ T = θ N := by
      have := inv b le_rfl
      rw [show a + b * k + b = T by rw [hT, Nat.mul_succ]; omega] at this
      rw [this]
      congr 1
      omega
    have startPt : θ₁ (a + b * k) = θ a := by simpa using inv 0 (Nat.zero_le _)
    have aN : θ a < θ N := c.mono a N (by omega) (by omega)
    let F : Finset Ω := (Finset.range (T + 1)).image θ₁
    have inF : ∀ x, x ≤ T → θ₁ x ∈ F := fun x hx =>
      Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩
    have below : ∀ y ∈ F, y < θ (N + 1) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have le : θ₁ i ≤ θ₁ T := c₁.le (by have := Finset.mem_range.mp hi; omega) (by omega)
      rw [topPt] at le
      exact lt_of_le_of_lt le (c.mono N (N + 1) (by omega) (by omega))
    obtain ⟨h, hmono, hfix, hstep, hfact⟩ := S.reflect [θ a, θ N] (θ (N + 1)) 1 ptr F below
    have top_to_start : h (θ₁ T) = θ a := by
      rw [topPt]
      exact hstep 0 (θ a) (θ N) rfl rfl (topPt ▸ inF T le_rfl)
    let θ₂ : ℕ → Ω := fun y => if y < T then h (θ₁ y) else θ₁ (y - b)
    have bpos : 0 < b := by omega
    have low : ∀ x, x ≤ T → θ₂ x = h (θ₁ x) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | lt
      · simp only [θ₂, lt_irrefl, if_false]
        rw [top_to_start, ← startPt]
        congr 1
        rw [hT, Nat.mul_succ]
        omega
      · simp only [θ₂, lt, if_true]
    have high : ∀ y, T ≤ y → θ₂ y = θ₁ (y - b) := by
      intro y hy
      simp only [θ₂, show ¬y < T by omega, if_false]
    have fixedLow : ∀ x, x < a → h (θ₁ x) = θ₁ x := by
      intro x hx
      apply hfix _ (inF x (by rw [hT]; nlinarith [Nat.zero_le (b * (k + 1))]))
      have lt : θ₁ x < θ a := by
        rw [← startPt]
        exact c₁.mono _ _ (by nlinarith [Nat.zero_le (b * k)]) (by rw [lenX, hT, Nat.mul_succ]; omega)
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact lt
      · exact lt.trans aN
    have TT : T + b = a + b * (k + 1 + 1) := by rw [hT, Nat.mul_succ b (k + 1)]; omega
    refine ⟨θ₂, ⟨?_, ?_⟩, ?_⟩
    · intro i j ij top
      have top' : j ≤ T + b := by
        simp only [List.length_append, lenU, copies_len, lenB] at top
        rw [TT]
        omega
      by_cases jn : j < T
      · rw [low i (by omega), low j jn.le]
        exact hmono _ (inF i (by omega)) _ (inF j jn.le) (c₁.mono i j ij (by omega))
      · rw [high j (by omega)]
        by_cases i_lt : i < T
        · rw [low i i_lt.le]
          have first : h (θ₁ i) < θ₁ (a + b * k) := by
            rw [startPt, ← top_to_start]
            exact hmono _ (inF i i_lt.le) _ (inF T le_rfl) (c₁.mono i T i_lt (by omega))
          refine lt_of_lt_of_le first (c₁.le ?_ (by omega))
          rw [hT, Nat.mul_succ] at jn
          omega
        · rw [high i (by omega)]
          have bT : b ≤ T := by rw [hT, Nat.mul_succ]; omega
          exact c₁.mono _ _ (by omega) (by omega)
    · intro q hq
      change q ∈ U ++ (copies a B (k + 1) ++ B.map (mapRow (sh a (B.length * (k + 1))))) at hq
      rw [← List.append_assoc] at hq
      rcases List.mem_append.mp hq with old | new
      · have small : ∀ x ∈ q.1, x ≤ T := by
          intro x hx
          rcases List.mem_append.mp old with u | w
          · have := boundU q u x hx
            rw [hT]
            nlinarith [Nat.zero_le (b * (k + 1))]
          · exact copies_entries lenB boundB (k + 1) q w x hx
        have eqm : q.1.map θ₂ = (q.1.map θ₁).map h := by
          rw [List.map_map]
          exact List.map_congr_left (fun x hx => low x (small x hx))
        rw [eqm]
        apply hfact _ _ (c₁.rows q old)
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact inF x (small x hx)
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp new
        have prev : mapRow (sh a (B.length * k)) s ∈ U ++ copies a B (k + 1) := by
          apply List.mem_append_right
          change _ ∈ copies a B k ++ B.map (mapRow (sh a (B.length * k)))
          exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
        have fact := c₁.rows _ prev
        have same : (mapRow (sh a (B.length * (k + 1))) s).1.map θ₂ =
            (mapRow (sh a (B.length * k)) s).1.map θ₁ := by
          simp only [mapRow, List.map_map]
          apply List.map_congr_left
          intro x hx
          have xb := boundB s hs x hx
          simp only [Function.comp, sh, lenB]
          by_cases xa : x < a
          · rw [if_pos xa, if_pos xa, low x (by rw [hT]; nlinarith [Nat.zero_le (b * (k + 1))]),
              fixedLow x xa]
          · rw [if_neg xa, if_neg xa, high _ (by rw [hT]; omega)]
            congr 1
            rw [Nat.mul_succ]
            omega
        change S.Fact ((mapRow (sh a (B.length * (k + 1))) s).1.map θ₂) s.2
        rw [same]
        exact fact
    · intro r hr
      rw [high _ (by rw [hT]; nlinarith [Nat.zero_le r])]
      rw [← inv r hr]
      congr 1
      rw [hT, Nat.mul_succ]
      omega

/-- Over a well-order, a certified pattern of a class that is closed under calls and
whose `M` calls are plain copies is accessible. -/
theorem acc_of_cert [WellFoundedLT Ω] (S : Sys Ω) (K : Pat → Prop)
    (valid : ∀ P, K P → Valid P)
    (closed : ∀ P Q, K P → StepR rawStep Q P → K Q)
    (calm : ∀ P Q, K P → Raw.case P = .M → M P = some Q → copied P = some Q)
    {P : Pat} {θ : ℕ → Ω} (k : K P) (c : Cert S P θ) : Acc (StepR rawStep) P := by
  suffices H : ∀ cap : Ω, ∀ P θ, θ (P.length + 1) = cap → K P → Cert S P θ →
      Acc (StepR rawStep) P from H _ P θ rfl k c
  intro cap
  induction cap using WellFoundedLT.induction with
  | ind cap ih =>
    intro P θ top k c
    have v := valid P k
    refine .intro P ?_
    rintro Q ⟨m, hm⟩
    have kQ := closed P Q k ⟨m, hm⟩
    have size : 2 < P.length := by
      have := v.base_len
      by_contra! no
      exact step_zero (by simp [Raw.case, show P.length = 2 by omega]) hm
    suffices goal : ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) by
      obtain ⟨θ', c', lt⟩ := goal
      exact ih _ (top ▸ lt) Q θ' rfl kQ c'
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
      exact cert_copied S v (calm P Q k e run) c

/-- **Clean patterns.** A valid clean pattern with a certificate over a well-order has
a rank.  So `Fresh` (every valid clean pattern has a rank) follows from the existence
of certificates for the valid clean patterns. -/
theorem clean_ranked_of_cert [WellFoundedLT Ω] (S : Sys Ω) {P : Pat} {θ : ℕ → Ω}
    (v : Valid P) (cl : Clean P) (c : Cert S P θ) : Ranked P := by
  apply (ranked_iff_acc v).mpr
  refine acc_of_cert S (fun P => Valid P ∧ Clean P) (fun _ h => h.1) ?_ ?_ ⟨v, cl⟩ c
  · rintro P Q ⟨v, cl⟩ ⟨m, hm⟩
    exact ⟨raw_call_valid v hm, clean_step v cl ⟨m, hm⟩⟩
  · rintro P Q ⟨v, cl⟩ e run
    have size : 2 < P.length := by
      have := v.base_len
      by_contra! no
      simp [Raw.case, show P.length = 2 by omega] at e
    rcases nil_or_last P with rfl | ⟨Z, r, rfl⟩
    · simp at size
    have vz : Valid Z := by simpa using v.dropLast size
    have pre : Clean Z := clean_pre cl (List.prefix_append Z [r])
    have t := rowAt_last v
    have a : 3 ≤ hd r := by
      rcases cl r (by simp) (by rw [t.own]; have := vz.base_len; omega) with
        ⟨i, j, rfl⟩ | ⟨q, i, j, pa, rfl⟩ | h
      · exact ((root_case vz.starts).1 e).elim
      · unfold Raw.case at e
        rw [kind_concat (by have := vz.base_len; omega)] at e
        simp at e
        split_ifs at e
      · exact h.1
    have co : copied (Z ++ [r]) ≠ none := by
      intro no
      unfold Raw.case at e
      rw [if_neg size.ne', if_pos no] at e
      contradiction
    have fit := fits_of_copy v a co
    have m := m_run v pre a fit
    rw [m] at run
    rw [copied_of_fits v a fit, ← Option.some.inj run]

end LogicUnity.CrossRepo.ReflectionCertificates

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.cert_copied
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.cert_copies
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.acc_of_cert
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.clean_ranked_of_cert
