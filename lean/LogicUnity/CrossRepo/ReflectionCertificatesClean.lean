import LogicUnity.CrossRepo.ReflectionCertificates

/-! Certificates for clean patterns, with the weakest hypothesis found so far.

In a clean pattern the only rows that are ever copied *from* (the last row of an
`M` call) have head at least 3, and a limit row is used only through its pointer
triple.  So a certificate need not say anything about the base rows or the roots:

* a row with head at least 3 is an *active* fact at its points;
* a limit row `(0,1,2,p,i,j)/3` gives an active fact at the points of `p, i, j`
  with step 1.

Active facts reflect finite configurations of active facts, as in
`ReflectionCertificates`.  There is no other axiom.  `omega_ranked` is a check that
the hypothesis can be met: a system with one active fact on the ordinals below
`ω + 3` certifies Qi's pattern of rank `ω`. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo.ReflectionCertificates (entry_cases map_of_forall₂ copies_entries index_lt)

/-- Active facts, closed under reflection of finite configurations. -/
structure Sys (Ω : Type*) [LinearOrder Ω] where
  Act : List Ω → ℕ → Prop
  reflect : ∀ (xs : List Ω) (top : Ω) (l : ℕ), Act (xs ++ [top]) l →
    ∀ F : Finset Ω, (∀ y ∈ F, y < top) →
    ∃ h : Ω → Ω, (∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z) ∧
      (∀ y ∈ F, (∀ z ∈ xs, y < z) → h y = y) ∧
      (∀ i a b, xs[i]? = some a → xs[i + l]? = some b → b ∈ F → h b = a) ∧
      (∀ ys m, Act ys m → (∀ y ∈ ys, y ∈ F) → Act (ys.map h) m)

variable {Ω : Type*} [LinearOrder Ω]

/-- What a certificate says about one row. -/
def Holds (S : Sys Ω) (θ : ℕ → Ω) (r : Row × ℕ) : Prop :=
  (3 ≤ hd r → S.Act (r.1.map θ) r.2) ∧
    ∀ p i j, r = ([0, 1, 2, p, i, j], 3) → S.Act [θ p, θ i, θ j] 1

structure Cert (S : Sys Ω) (P : Pat) (θ : ℕ → Ω) : Prop where
  mono : ∀ i j, i < j → j ≤ P.length + 1 → θ i < θ j
  rows : ∀ r ∈ P, Holds S θ r

theorem Cert.le {S : Sys Ω} {P : Pat} {θ : ℕ → Ω} (c : Cert S P θ) {i j : ℕ} (ij : i ≤ j)
    (top : j ≤ P.length + 1) : θ i ≤ θ j := by
  rcases eq_or_lt_of_le ij with rfl | lt
  · exact le_rfl
  · exact (c.mono i j lt top).le

theorem cert_dropLast {S : Sys Ω} {P : Pat} {θ : ℕ → Ω} (c : Cert S P θ) (pos : 0 < P.length) :
    Cert S P.dropLast θ ∧ θ (P.dropLast.length + 1) < θ (P.length + 1) := by
  have len : P.dropLast.length = P.length - 1 := List.length_dropLast
  refine ⟨⟨fun i j ij top => c.mono i j ij (by omega),
    fun r hr => c.rows r (List.mem_of_mem_dropLast hr)⟩, ?_⟩
  exact c.mono _ _ (by omega) le_rfl

/-- A row whose names are sent through a reflection keeps what the certificate says. -/
theorem holds_image {S : Sys Ω} {θ θ' : ℕ → Ω} {h : Ω → Ω} {F : Finset Ω} {r : Row × ℕ}
    (im : ∀ x ∈ r.1, θ' x = h (θ x)) (inF : ∀ x ∈ r.1, θ x ∈ F)
    (hfact : ∀ ys m, S.Act ys m → (∀ y ∈ ys, y ∈ F) → S.Act (ys.map h) m)
    (old : Holds S θ r) : Holds S θ' r := by
  constructor
  · intro big
    have eqm : r.1.map θ' = (r.1.map θ).map h := by
      rw [List.map_map]
      exact List.map_congr_left im
    rw [eqm]
    apply hfact _ _ (old.1 big)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact inF x hx
  · rintro p i j rfl
    have a := hfact _ _ (old.2 p i j rfl) (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact inF _ (by simp))
    simpa [im p (by simp), im i (by simp), im j (by simp)] using a

/-- Below a caller of head at least 3 the names `0, 1, 2` are neither moved nor hit. -/
theorem low_names {n x y : ℕ} {r : Row × ℕ} (tag : RowAt n r) (big : 3 ≤ hd r)
    (e : apEntry r.1 r.2 x = some y) : (x < 3 → y = x) ∧ (y < 3 → x = y) := by
  have three := tag.nontrivial
  have z : 0 < r.1.length := by omega
  have ownIdx : r.1.length - 2 < r.1.length := by omega
  have headEq : hd r = r.1[0] := by
    unfold hd
    rw [head_getD, List.getD_eq_getElem _ _ z]
  have head_le : ∀ j (hj : j < r.1.length), hd r ≤ r.1[j] := by
    intro j hj
    rw [headEq]
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp tag.increasing _ _ z hj jp).le
  have own : r.1[r.1.length - 2] = n := by
    have := tag.own
    rwa [fromEnd, List.getD_eq_getElem _ _ ownIdx] at this
  have cutIdx : r.1.length - (r.2 + 2) < r.1.length := by have := tag.step_fits; omega
  have cut : cutLo r = r.1[r.1.length - (r.2 + 2)] := by
    simp only [cutLo, fromEnd, List.getD_eq_getElem _ _ cutIdx]
  have hn := head_le _ ownIdx
  have hc := head_le _ cutIdx
  rcases entry_cases tag e with ⟨_, rfl⟩ | ⟨i, room, xi, yi⟩ | ⟨lo, up, rfl⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have il : i < r.1.length := by omega
    have jl : i + r.2 < r.1.length := by omega
    rw [List.getElem?_eq_getElem il] at xi
    rw [List.getElem?_eq_getElem jl] at yi
    have ex := Option.some.inj xi
    have ey := Option.some.inj yi
    have a := head_le i il
    have b := head_le _ jl
    constructor <;> intro <;> omega
  · constructor <;> intro <;> omega

/-- A copied row keeps what the certificate says, at the points of its source. -/
theorem holds_copy {S : Sys Ω} {θ θ' : ℕ → Ω} {n : ℕ} {r a : Row × ℕ} {t : Row}
    (tag : RowAt n r) (big : 3 ≤ hd r)
    (rows : List.Forall₂ (fun x y => apEntry r.1 r.2 x = some y) a.1 t)
    (keep : ∀ x y, apEntry r.1 r.2 x = some y → θ' y = θ x)
    (old : Holds S θ a) : Holds S θ' (t, a.2) := by
  constructor
  · intro bigT
    change S.Act (t.map θ') a.2
    rw [map_of_forall₂ rows keep]
    apply old.1
    rcases a with ⟨row, l⟩
    change List.Forall₂ _ row t at rows
    rcases t with _ | ⟨y, t'⟩
    · simp [hd] at bigT
    · obtain ⟨x, u, e, _, rfl⟩ := List.forall₂_cons_right_iff.mp rows
      change 3 ≤ y at bigT
      change 3 ≤ x
      by_contra! small
      have := (low_names tag big e).1 small
      omega
  · intro p i j eq
    have et : t = [0, 1, 2, p, i, j] := congrArg Prod.fst eq
    have es : a.2 = 3 := congrArg Prod.snd eq
    subst et
    obtain ⟨x0, u0, e0, r0, a0⟩ := List.forall₂_cons_right_iff.mp rows
    obtain ⟨x1, u1, e1, r1, a1⟩ := List.forall₂_cons_right_iff.mp r0
    obtain ⟨x2, u2, e2, r2, a2⟩ := List.forall₂_cons_right_iff.mp r1
    obtain ⟨x3, u3, e3, r3, a3⟩ := List.forall₂_cons_right_iff.mp r2
    obtain ⟨x4, u4, e4, r4, a4⟩ := List.forall₂_cons_right_iff.mp r3
    obtain ⟨x5, u5, e5, r5, a5⟩ := List.forall₂_cons_right_iff.mp r4
    have nil := List.forall₂_nil_right_iff.mp r5
    subst nil a5 a4 a3 a2 a1
    have z0 := (low_names tag big e0).2 (by omega)
    have z1 := (low_names tag big e1).2 (by omega)
    have z2 := (low_names tag big e2).2 (by omega)
    subst z0 z1 z2
    have src : a = ([0, 1, 2, x3, x4, x5], 3) := Prod.ext a0 es
    have := old.2 x3 x4 x5 src
    rwa [keep _ _ e3, keep _ _ e4, keep _ _ e5]

/-- A shifted block row keeps what the certificate says, at the points of the previous
copy of the same row. -/
theorem holds_shift {S : Sys Ω} {θ₁ θ₂ : ℕ → Ω} {a d₁ d₂ : ℕ} {s : Row × ℕ} (a3 : 3 ≤ a)
    (same : ∀ x ∈ s.1, θ₂ (sh a d₂ x) = θ₁ (sh a d₁ x))
    (old : Holds S θ₁ (mapRow (sh a d₁) s)) : Holds S θ₂ (mapRow (sh a d₂) s) := by
  have eqm : (mapRow (sh a d₂) s).1.map θ₂ = (mapRow (sh a d₁) s).1.map θ₁ := by
    simp only [mapRow, List.map_map]
    exact List.map_congr_left same
  have lowsh : ∀ d x, sh a d x < 3 → sh a d x = x := by
    intro d x hx
    unfold sh at hx ⊢
    split at hx
    · rename_i xa; rw [if_pos xa]
    · omega
  constructor
  · intro big
    change S.Act ((mapRow (sh a d₂) s).1.map θ₂) s.2
    rw [eqm]
    apply old.1
    rcases s with ⟨_ | ⟨x, rest⟩, l⟩
    · simp [hd, mapRow] at big
    · change 3 ≤ sh a d₂ x at big
      change 3 ≤ sh a d₁ x
      unfold sh at big ⊢
      split at big <;> split <;> omega
  · intro p i j eq
    rcases s with ⟨row, l⟩
    have et : row.map (sh a d₂) = [0, 1, 2, p, i, j] := congrArg Prod.fst eq
    have es : l = 3 := congrArg Prod.snd eq
    obtain ⟨x0, u0, rfl, e0, t0⟩ := List.map_eq_cons_iff.mp et
    obtain ⟨x1, u1, rfl, e1, t1⟩ := List.map_eq_cons_iff.mp t0
    obtain ⟨x2, u2, rfl, e2, t2⟩ := List.map_eq_cons_iff.mp t1
    obtain ⟨x3, u3, rfl, e3, t3⟩ := List.map_eq_cons_iff.mp t2
    obtain ⟨x4, u4, rfl, e4, t4⟩ := List.map_eq_cons_iff.mp t3
    obtain ⟨x5, u5, rfl, e5, t5⟩ := List.map_eq_cons_iff.mp t4
    have nil := List.map_eq_nil_iff.mp t5
    subst nil
    have z0 := lowsh d₂ x0 (by omega)
    have z1 := lowsh d₂ x1 (by omega)
    have z2 := lowsh d₂ x2 (by omega)
    have y0 : x0 = 0 := by omega
    have y1 : x1 = 1 := by omega
    have y2 : x2 = 2 := by omega
    subst y0 y1 y2 es
    have fix0 : sh a d₁ 0 = 0 := by simp [sh]; omega
    have fix1 : sh a d₁ 1 = 1 := by simp [sh]; omega
    have fix2 : sh a d₁ 2 = 2 := by simp [sh]; omega
    have prev : mapRow (sh a d₁) ([0, 1, 2, x3, x4, x5], 3) =
        ([0, 1, 2, sh a d₁ x3, sh a d₁ x4, sh a d₁ x5], 3) := by
      simp [mapRow, fix0, fix1, fix2]
    have := old.2 _ _ _ prev
    rw [← same x3 (by simp), ← same x4 (by simp), ← same x5 (by simp), e3, e4, e5] at this
    exact this

/-- **The copy.** A certificate of a pattern gives a certificate of its copy with a
strictly smaller top point.  The old rows sit at reflected points; each copied row
sits at the points of the row it was copied from. -/
theorem cert_copiedWith (S : Sys Ω) {P Q : Pat} {r : Row × ℕ} {θ : ℕ → Ω} (hp : Valid P)
    (size : 2 < P.length) (tag : RowAt P.length r) (last : r ∈ P) (big : 3 ≤ hd r)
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
    have fact : S.Act (r.1.dropLast.map θ ++ [θ (n + 1)]) r.2 := by
      have := (c.rows r last).1 big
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
        exact holds_image (fun x hx => low x (small x hx)) (fun x hx => inF x (small x hx)) hfact
          (c.rows _ (List.mem_of_mem_dropLast (List.getElem_mem hi)))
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
        exact holds_copy tag big rows keep (c.rows a src)
    · -- the top point
      have len : (L ++ C).length + 1 = n + (cutHi r - cutLo r) := by
        simp only [List.length_append, lenL, lenC]
        omega
      rw [len, high _ (by omega)]
      exact c.mono _ _ (by omega) le_rfl

theorem cert_copied (S : Sys Ω) {P Q : Pat} {θ : ℕ → Ω} (hp : Valid P) (run : copied P = some Q)
    (big : ∀ r, P.getLast? = some r → 3 ≤ hd r) (c : Cert S P θ) : ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) := by
  unfold copied at run
  split at run
  · contradiction
  rename_i len
  have size : 2 < P.length := by have := hp.base_len; omega
  cases endR : P.getLast? with
  | none => simp [endR] at run
  | some x =>
    rcases x with ⟨t, l⟩
    have big' : 3 ≤ hd (t, l) := big _ endR
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at endR
    have tag := hp.rows (P.length - 1) (by omega)
    rw [Option.some.inj endR, show P.length - 1 + 1 = P.length by omega] at tag
    have mem : (t, l) ∈ P := Option.some.inj endR ▸ List.getElem_mem _
    simp only [List.getLast?_eq_getElem?] at run
    rw [List.getElem?_eq_getElem (by omega)] at run
    simp only [Option.some.inj endR] at run
    exact cert_copiedWith S hp size tag mem big' run c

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
  have ptr : S.Act [θ a, θ N, θ (N + 1)] 1 :=
    (c.rows (nodeRow a N) (by simp)).2 a N (N + 1) nodeEq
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
        exact holds_image (fun x hx => low x (small x hx)) (fun x hx => inF x (small x hx)) hfact
          (c₁.rows q old)
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp new
        have prev : mapRow (sh a (B.length * k)) s ∈ U ++ copies a B (k + 1) := by
          apply List.mem_append_right
          change _ ∈ copies a B k ++ B.map (mapRow (sh a (B.length * k)))
          exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
        have fact := c₁.rows _ prev
        refine holds_shift a3 ?_ fact
        intro x hx
        have xb := boundB s hs x hx
        simp only [sh, lenB]
        by_cases xa : x < a
        · rw [if_pos xa, if_pos xa, low x (by rw [hT]; nlinarith [Nat.zero_le (b * (k + 1))]),
            fixedLow x xa]
        · rw [if_neg xa, if_neg xa, high _ (by rw [hT]; omega)]
          congr 1
          rw [Nat.mul_succ]
          omega
    · intro r hr
      rw [high _ (by rw [hT]; nlinarith [Nat.zero_le r])]
      rw [← inv r hr]
      congr 1
      rw [hT, Nat.mul_succ]
      omega

/-- **Clean patterns.** A valid clean pattern with a certificate over a well-order has
a rank.  Only rows with head at least 3 and the pointer triples of limit rows are
required to reflect. -/
theorem clean_ranked_of_cert [WellFoundedLT Ω] (S : Sys Ω) {P : Pat} {θ : ℕ → Ω}
    (v : Valid P) (cl : Clean P) (c : Cert S P θ) : Ranked P := by
  apply (ranked_iff_acc v).mpr
  suffices H : ∀ cap : Ω, ∀ P θ, θ (P.length + 1) = cap → Valid P → Clean P → Cert S P θ →
      Acc (StepR rawStep) P from H _ P θ rfl v cl c
  intro cap
  induction cap using WellFoundedLT.induction with
  | ind cap ih =>
  intro P θ top v cl c
  refine .intro P ?_
  rintro Q ⟨m, hm⟩
  have vQ := raw_call_valid v hm
  have clQ := clean_step v cl ⟨m, hm⟩
  have size : 2 < P.length := by
    have := v.base_len
    by_contra! no
    exact step_zero (by simp [Raw.case, show P.length = 2 by omega]) hm
  suffices goal : ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) by
    obtain ⟨θ', c', lt⟩ := goal
    exact ih _ (top ▸ lt) Q θ' rfl vQ clQ c'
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
    have mr := m_run v pre a fit
    rw [mr] at run
    have cp : copied (Z ++ [r]) = some Q := by
      rw [copied_of_fits v a fit, ← Option.some.inj run]
    exact cert_copied S v cp (fun r' hr' => by
      rw [List.getLast?_concat] at hr'
      exact Option.some.inj hr' ▸ a) c


/-! ### The hypothesis can be met

One active fact, at `ω, ω + 1, ω + 2` with step 1.  It reflects: a finite set below
`ω + 2` is moved by sending `ω + 1` to `ω` and `ω` to a natural number above the
finite part of the set. -/

open Ordinal in
/-- The system with a single active fact. -/
noncomputable def single : Sys Ordinal.{0} where
  Act ys m := ys = [ω, ω + 1, ω + 2] ∧ m = 1
  reflect := by
    classical
    rintro xs top l ⟨e, rfl⟩ F below
    have len : xs.length = 2 := by
      have := congrArg List.length e
      simpa using this
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at len
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    let G := F.filter (· < ω)
    let N : Ordinal.{0} := G.sup id + 1
    have supLt : G.sup id < ω := by
      rw [Finset.sup_lt_iff (Ordinal.omega0_pos)]
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    have Nlt : N < ω := (Ordinal.isSuccLimit_omega0).succ_lt supLt
    have small : ∀ y ∈ F, y < ω → y < N := by
      intro y hy lt
      have : y ≤ G.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hy, lt⟩)
      exact lt_of_le_of_lt this (lt_add_one _)
    have one : (ω : Ordinal.{0}) < ω + 1 := lt_add_one _
    have two : (ω : Ordinal.{0}) + 1 < ω + 2 := by
      have : (ω : Ordinal.{0}) + 2 = ω + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
      rw [this]
      exact lt_add_one _
    have top : ∀ y, y < ω + 2 → y < ω ∨ y = ω ∨ y = ω + 1 := by
      intro y hy
      have e2 : (ω : Ordinal.{0}) + 2 = ω + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
      rw [e2, Order.lt_add_one_iff] at hy
      rcases eq_or_lt_of_le hy with h | h
      · exact .inr (.inr h)
      · rw [Order.lt_add_one_iff] at h
        rcases eq_or_lt_of_le h with h | h
        · exact .inr (.inl h)
        · exact .inl h
    refine ⟨fun y => if y < ω then y else if y = ω then N else if y = ω + 1 then ω else y,
      ?_, ?_, ?_, ?_⟩
    · intro y hy z hz yz
      rcases top z (below z hz) with zl | rfl | rfl
      · have yl : y < ω := yz.trans zl
        simp only [yl, zl, if_true]
        exact yz
      · simp only [yz, if_true, lt_irrefl, if_false]
        exact small y hy yz
      · rcases top y (below y hy) with yl | rfl | rfl
        · simp only [yl, if_true, not_lt_of_gt one, if_false, (ne_of_gt one), if_true]
        · simp only [lt_irrefl, if_false, if_true, not_lt_of_gt one, (ne_of_gt one)]
          exact Nlt
        · exact (lt_irrefl _ yz).elim
    · intro y _ hy
      have : y < ω := hy ω (by simp)
      simp only [this, if_true]
    · intro i a b ha hb _
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hb
        subst ha hb
        simp only [not_lt_of_gt one, if_false, (ne_of_gt one), if_true]
      · simp at hb
    · rintro ys m ⟨rfl, rfl⟩ sub
      exact (lt_irrefl _ (below _ (sub _ (by simp)))).elim

open Ordinal in
/-- Points for the two examples: `0, 1, 2` and then `ω, ω + 1, ω + 2`. -/
noncomputable def pts (n : ℕ) : Ordinal.{0} := if n < 3 then (n : Ordinal) else ω + ((n - 3 : ℕ) : Ordinal)

open Ordinal in
theorem pts_mono : ∀ i j, i < j → pts i < pts j := by
  intro i j ij
  unfold pts
  by_cases hj : j < 3
  · rw [if_pos hj, if_pos (by omega)]
    exact_mod_cast ij
  · rw [if_neg hj]
    by_cases hi : i < 3
    · rw [if_pos hi]
      exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 i) le_self_add
    · rw [if_neg hi]
      exact (add_lt_add_iff_left _).mpr (by exact_mod_cast (show i - 3 < j - 3 by omega))

/-- Qi's pattern of rank `ω`. -/
def omegaPat : Pat := base ++ [([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3)]

/-- A clean pattern whose last row is a caller of head 3. -/
def callerPat : Pat := base ++ [([0, 1, 2, 3, 4], 2), ([3, 4, 5], 1)]

open Ordinal in
theorem pts_fact : single.Act [pts 3, pts 4, pts 5] 1 := by
  refine ⟨?_, rfl⟩
  simp only [pts, show ¬(3 < 3) by decide, show ¬(4 < 3) by decide, show ¬(5 < 3) by decide,
    if_false]
  norm_num

theorem omega_cert : Cert single omegaPat pts := by
  refine ⟨fun i j ij _ => pts_mono i j ij, ?_⟩
  intro r hr
  simp only [omegaPat, base, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨fun big => by simp [hd] at big, fun p i j eq => by simp at eq⟩
  · exact ⟨fun big => by simp [hd] at big, fun p i j eq => by simp at eq⟩
  · exact ⟨fun big => by simp [hd] at big, fun p i j eq => by simp at eq⟩
  · refine ⟨fun big => by simp [hd] at big, ?_⟩
    intro p i j eq
    simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact pts_fact

theorem caller_cert : Cert single callerPat pts := by
  refine ⟨fun i j ij _ => pts_mono i j ij, ?_⟩
  intro r hr
  simp only [callerPat, base, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨fun big => by simp [hd] at big, fun p i j eq => by simp at eq⟩
  · exact ⟨fun big => by simp [hd] at big, fun p i j eq => by simp at eq⟩
  · exact ⟨fun big => by simp [hd] at big, fun p i j eq => by simp at eq⟩
  · exact ⟨fun _ => pts_fact, fun p i j eq => by simp at eq⟩

theorem omega_valid : Valid omegaPat := valid_iff_syntax.mpr (by decide)
theorem caller_valid : Valid callerPat := valid_iff_syntax.mpr (by decide)

theorem omega_clean : Clean omegaPat := by
  intro r hr big
  simp only [omegaPat, base, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp [fromEnd] at big
  · simp [fromEnd] at big
  · exact .inl ⟨3, 4, rfl⟩
  · exact .inr (.inl ⟨3, 4, 5, le_rfl, rfl⟩)

theorem caller_clean : Clean callerPat := by
  intro r hr big
  simp only [callerPat, base, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simp [fromEnd] at big
  · simp [fromEnd] at big
  · exact .inl ⟨3, 4, rfl⟩
  · exact .inr (.inr ⟨by simp [hd], by decide⟩)

/-- The certificate theorem applied: both examples have ranks. -/
theorem omega_ranked : Ranked omegaPat := clean_ranked_of_cert single omega_valid omega_clean omega_cert
theorem caller_ranked : Ranked callerPat :=
  clean_ranked_of_cert single caller_valid caller_clean caller_cert

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.clean_ranked_of_cert
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.omega_ranked
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.caller_ranked
