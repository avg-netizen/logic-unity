import LogicUnity.CrossRepo.ReflectionCertificatesClean
import LogicUnity.CrossRepo.ReflectionShapedFacts
import Mathlib.Data.List.TakeWhile

/-! The largest system of facts that asks only for reflection of finite positive
configurations, and its facts on a homogeneous chart.

`Act` is defined by recursion on the top point: a shaped list is a fact when every
finite set of points below its top has the reflecting map demanded by `Sys.reflect`,
with respect to the facts that have a smaller top.  No elementary map, no model and
no game occurs.

`Homog Ω N` is regressive homogeneity for a chart `X 0 < … < X N`: for every
assignment `S` of a set of finite parameter lists to each tuple, the members of
`S (X ∘ J)` with parameters below `X (min I)` belong to `S (X ∘ I)` whenever
`I ≤ J` pointwise.  It follows from `N`-ineffability, so it is far below the
iterability used for elementary certificates.

Main results: on such a chart every increasing list is a fact of every step
(`act_chart`), so every valid pattern of length below `N` has a full certificate
(`cert_of_homog`), and every valid clean pattern has a rank (`clean_ranked`). -/

namespace LogicUnity.CrossRepo.SubtleReflection

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA8

variable {Ω : Type*} [LinearOrder Ω]

local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-- The demand of `Sys.reflect` for one list, relative to a family `R` of facts. -/
def Refl (R : List Ω → ℕ → Prop) (xs : List Ω) (top : Ω) (l : ℕ) : Prop :=
  ∀ F : Finset Ω, (∀ y ∈ F, y < top) →
    ∃ h : Ω → Ω, (∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z) ∧
      (∀ y ∈ F, (∀ z ∈ xs, y < z) → h y = y) ∧
      (∀ i a b, xs[i]? = some a → xs[i + l]? = some b → b ∈ F → h b = a) ∧
      (∀ ys m, R ys m → (∀ y ∈ ys, y ∈ F) → R (ys.map h) m)

def older (c : Ω) (prev : ∀ d < c, List Ω → ℕ → Prop) (ys : List Ω) (m : ℕ) : Prop :=
  ∃ d, ys.getLast? = some d ∧ ∃ h : d < c, prev d h ys m

def Good (c : Ω) (prev : ∀ d < c, List Ω → ℕ → Prop) (zs : List Ω) (l : ℕ) : Prop :=
  Shape zs l ∧ Refl (older c prev) zs.dropLast c l

/-- The second conjunct is the pointer axiom, stated positively. -/
def step (c : Ω) (prev : ∀ d < c, List Ω → ℕ → Prop) (zs : List Ω) (l : ℕ) : Prop :=
  Good c prev zs l ∧ (l = 3 → zs.length = 6 → Good c prev (zs.drop 3) 1)

variable [WellFoundedLT Ω]

noncomputable def atTop (c : Ω) : List Ω → ℕ → Prop := wellFounded_lt.fix step c

def Act (zs : List Ω) (l : ℕ) : Prop := ∃ c, zs.getLast? = some c ∧ atTop c zs l

theorem atTop_eq (c : Ω) : atTop c = step c (fun d _ => atTop d) :=
  wellFounded_lt.fix_eq _ _

theorem older_iff {c : Ω} {ys : List Ω} {m : ℕ} :
    older c (fun d _ => atTop d) ys m ↔ Act ys m ∧ ∀ d, ys.getLast? = some d → d < c := by
  constructor
  · rintro ⟨d, e, lt, f⟩
    exact ⟨⟨d, e, f⟩, fun d' e' => by rw [e] at e'; cases e'; exact lt⟩
  · rintro ⟨⟨d, e, f⟩, lt⟩
    exact ⟨d, e, lt d e, f⟩

/-- The facts with top strictly below `c`. -/
def Below (c : Ω) (ys : List Ω) (m : ℕ) : Prop := Act ys m ∧ ∀ d, ys.getLast? = some d → d < c

theorem older_eq (c : Ω) : older c (fun d _ => atTop d) = Below c := by
  funext ys m
  exact propext older_iff

theorem act_iff {zs : List Ω} {c : Ω} {l : ℕ} (e : zs.getLast? = some c) :
    Act zs l ↔ (Shape zs l ∧ Refl (Below c) zs.dropLast c l) ∧
      (l = 3 → zs.length = 6 →
        Shape (zs.drop 3) 1 ∧ Refl (Below c) (zs.drop 3).dropLast c 1) := by
  have : Act zs l ↔ atTop c zs l :=
    ⟨fun ⟨d, e', f⟩ => by rw [e] at e'; cases e'; exact f, fun f => ⟨c, e, f⟩⟩
  rw [this, atTop_eq, step, Good, Good, older_eq]

theorem act_shape {zs : List Ω} {l : ℕ} (f : Act zs l) : Shape zs l := by
  obtain ⟨c, e, _⟩ := id f
  exact ((act_iff e).1 f).1.1

theorem below_mono {c : Ω} {h : Ω → Ω} {F : Finset Ω} (lt : ∀ y ∈ F, y < c)
    (keep : ∀ ys m, Below c ys m → (∀ y ∈ ys, y ∈ F) → Below c (ys.map h) m)
    (ys : List Ω) (m : ℕ) (f : Act ys m) (inF : ∀ y ∈ ys, y ∈ F) : Act (ys.map h) m :=
  (keep ys m ⟨f, fun d e => lt d (inF d (List.mem_of_getLast? e))⟩ inF).1

/-- The full system, with the pointer axiom. -/
noncomputable def system (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] :
    ReflectionCertificates.Sys Ω where
  Fact := Act
  reflect := by
    intro xs top l f F lt
    have e : (xs ++ [top]).getLast? = some top := by simp
    obtain ⟨h, hm, fix, pin, keep⟩ := ((act_iff e).1 f).1.2 F lt
    rw [List.dropLast_concat] at fix pin
    exact ⟨h, hm, fix, pin, below_mono lt keep⟩
  pointer := by
    intro x0 x1 x2 a b c _ f
    have g := ((act_iff (by rfl : [x0, x1, x2, a, b, c].getLast? = some c)).1 f).2 rfl rfl
    exact (act_iff (by rfl : [a, b, c].getLast? = some c)).2 ⟨g, by omega⟩

/-- The same facts as a system for clean patterns. -/
noncomputable def cleanSystem (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] :
    ReflectionCertificates.CleanRows.Sys Ω where
  Act := Act
  reflect := (system Ω).reflect

/-! ### Finite configurations -/

/-- Number of points, which of them are entries of the tuple, and a list of facts. -/
abbrev Code := ℕ × List (ℕ × ℕ) × List (List ℕ × ℕ)

/-- `y` realizes the configuration over the tuple `zs`, with first points `p`, below
the last entry of `zs`. -/
structure Realizes (zs p : List Ω) (k : Code) (y : ℕ → Ω) : Prop where
  mono : ∀ i j, i < j → j < k.1 → y i < y j
  param : ∀ j x, p[j]? = some x → y j = x
  pos : ∀ q ∈ k.2.1, zs[q.1]? = some (y q.2)
  cap : ∀ t, zs.getLast? = some t → ∀ j < k.1, y j < t
  facts : ∀ q ∈ k.2.2, Act (q.1.map y) q.2

def types (zs : List Ω) : Set (List Ω × ℕ) :=
  {q | ∃ k : Code, Encodable.encode k = q.2 ∧ ∃ y, Realizes zs q.1 k y}

omit [WellFoundedLT Ω] in
/-- Regressive homogeneity of a chart with `N + 1` points, for all tuples of indices. -/
def HomogFor (S : List Ω → Set (List Ω × ℕ)) (N : ℕ) (X : ℕ → Ω) : Prop :=
  (∀ i j, i < j → j ≤ N → X i < X j) ∧
  ∀ I J : List ℕ, I.Pairwise (· < ·) → J.Pairwise (· < ·) → List.Forall₂ (· ≤ ·) I J →
    (∀ j ∈ J, j ≤ N) → ∀ i₀, I.head? = some i₀ → ∀ p n, (∀ x ∈ p, x < X i₀) →
      (p, n) ∈ S (J.map X) → (p, n) ∈ S (I.map X)

def Homog (Ω : Type*) [LinearOrder Ω] (N : ℕ) : Prop :=
  ∀ S : List Ω → Set (List Ω × ℕ), ∃ X, HomogFor S N X

theorem sublist_range {w : List ℕ} {f : ℕ} (inc : w.Pairwise (· < ·)) (lt : ∀ x ∈ w, x < f) :
    w.Sublist (List.range f) := by
  apply List.sublist_of_subperm_of_pairwise (r := (· < ·)) _ inc List.pairwise_lt_range
  exact List.subperm_of_subset (inc.imp (fun h => ne_of_lt h))
    (fun x hx => List.mem_range.mpr (lt x hx))

/-- **Homogeneity gives reflection.** -/
theorem refl_of_homog {N : ℕ} {X : ℕ → Ω} (H : HomogFor types N X) {L : List ℕ} {l : ℕ}
    (inc : L.Pairwise (· < ·)) (bd : ∀ i ∈ L, i ≤ N) (lp : 0 < l) (fit : l < L.length)
    {c : Ω} (top : (L.map X).getLast? = some c) :
    Refl (Below c) (L.map X).dropLast c l := by
  classical
  intro F lt
  set r := L.length - l with hr
  have rp : 0 < r := by omega
  let I := L.take r
  let J := L.drop l
  have lenI : I.length = r := by simp [I]; omega
  have lenJ : J.length = r := by simp [J, hr]
  have zero : 0 < L.length := by omega
  have le_of (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (ij : i ≤ j) : L[i] ≤ L[j] := by
    rcases eq_or_lt_of_le ij with rfl | lt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp inc _ _ hi hj lt).le
  have Xle (i j : ℕ) (ij : i ≤ j) (hj : j ≤ N) : X i ≤ X j := by
    rcases eq_or_lt_of_le ij with rfl | lt
    · exact le_rfl
    · exact (H.1 i j lt hj).le
  have topJ : (J.map X).getLast? = some c := by
    rw [← top, List.map_drop, List.getLast?_drop, if_neg (by simp; omega)]
  -- enumerate the test
  let Y := F.sort (· ≤ ·)
  have incY : Y.Pairwise (· < ·) := (F.sortedLT_sort).pairwise
  have memY (x : Ω) : x ∈ Y ↔ x ∈ F := Finset.mem_sort _
  let x₀ := X L[0]
  let y (j : ℕ) : Ω := Y.getD j x₀
  have yget (j : ℕ) (hj : j < Y.length) : y j = Y[j] := List.getD_eq_getElem _ _ hj
  let ix (x : Ω) : ℕ := Y.idxOf x
  have ixlt (x : Ω) (hx : x ∈ F) : ix x < Y.length :=
    List.idxOf_lt_length_of_mem ((memY x).2 hx)
  have yix (x : Ω) (hx : x ∈ F) : y (ix x) = x := by
    rw [yget _ (ixlt x hx)]
    exact List.getElem_idxOf (ixlt x hx)
  have ymono (i j : ℕ) (ij : i < j) (hj : j < Y.length) : y i < y j := by
    rw [yget _ (ij.trans hj), yget _ hj]
    exact List.pairwise_iff_getElem.mp incY _ _ _ hj ij
  have ixmono (a b : Ω) (ha : a ∈ F) (hb : b ∈ F) (ab : a < b) : ix a < ix b := by
    by_contra! no
    rcases eq_or_lt_of_le no with e | g
    · have := yix b hb
      rw [e, yix a ha] at this
      exact ab.ne this
    · have := ymono _ _ g (ixlt a ha)
      rw [yix a ha, yix b hb] at this
      exact lt_asymm ab this
  let p := Y.takeWhile (fun x => decide (x < x₀))
  have ppre : p <+: Y := List.takeWhile_prefix _
  have plow : ∀ x ∈ p, x < x₀ := fun x hx => by
    simpa using List.mem_takeWhile_imp hx
  let pos : List (ℕ × ℕ) := ((List.range r).product (List.range Y.length)).filter
    (fun q => decide ((J.map X)[q.1]? = some (y q.2)))
  let facts : List (List ℕ × ℕ) :=
    ((List.range Y.length).sublists.product (List.range (Y.length + 1))).filter
      (fun q => decide (Act (q.1.map y) q.2))
  let k : Code := (Y.length, pos, facts)
  have real : Realizes (J.map X) p k y := by
    refine ⟨fun i j ij hj => ymono i j ij hj, ?_, ?_, ?_, ?_⟩
    · intro j x hx
      obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.mp hx
      rw [yget _ (hj.trans_le ppre.length_le), ← e]
      exact (ppre.getElem hj).symm
    · intro q hq
      simpa using (List.mem_filter.mp hq).2
    · intro t ht j hj
      rw [topJ] at ht
      cases ht
      rw [yget _ hj]
      exact lt _ ((memY _).1 (List.getElem_mem _))
    · intro q hq
      simpa using (List.mem_filter.mp hq).2
  have moved := H.2 I J (inc.sublist (List.take_sublist _ _)) (inc.sublist (List.drop_sublist _ _))
    (by
      apply List.forall₂_iff_get.mpr
      refine ⟨lenI.trans lenJ.symm, ?_⟩
      intro i h₁ h₂
      simp only [List.get_eq_getElem, I, J, List.getElem_take, List.getElem_drop]
      exact le_of _ _ _ _ (by omega))
    (fun j hj => bd j (List.mem_of_mem_drop hj)) L[0]
    (by
      rw [List.head?_eq_getElem?, List.getElem?_take_of_lt rp]
      exact List.getElem?_eq_getElem zero)
    p (Encodable.encode k) plow ⟨k, rfl, y, real⟩
  obtain ⟨k', ek, y', real'⟩ := moved
  obtain rfl : k' = k := Encodable.encode_injective ek
  have capI : ∃ e, (I.map X).getLast? = some e ∧ e < c := by
    have ne : I.map X ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [lenI] at this
      omega
    refine ⟨(I.map X).getLast ne, List.getLast?_eq_some_getLast ne, ?_⟩
    have ne' : L.map X ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      simp [this] at zero
    have ec : (L.map X).getLast ne' = c := by
      rw [List.getLast?_eq_some_getLast ne'] at top
      exact Option.some.inj top
    rw [← ec, List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [List.getElem_map, I, List.getElem_take, List.length_map, List.length_take]
    apply H.1
    · exact List.pairwise_iff_getElem.mp inc _ _ _ _ (by omega)
    · exact bd _ (List.getElem_mem _)
  obtain ⟨e, eI, ec⟩ := capI
  refine ⟨fun x => y' (ix x), ?_, ?_, ?_, ?_⟩
  · intro a ha b hb ab
    exact real'.mono _ _ (ixmono a b ha hb ab) (ixlt b hb)
  · intro a ha low
    have a0 : a < x₀ := by
      apply low
      have : (L.map X).dropLast[0]'(by simp; omega) ∈ (L.map X).dropLast := List.getElem_mem _
      simpa [x₀] using this
    have hit : p[ix a]? = some a := by
      have inY := ixlt a ha
      have Ya : Y[ix a] = a := List.getElem_idxOf inY
      have inp : ix a < p.length := by
        by_contra! no
        -- the first omitted point is not below x₀
        have pl : p.length < Y.length := lt_of_le_of_lt no inY
        have bad : ¬ (Y[p.length] < x₀) := by
          intro h
          have := List.takeWhile_append_dropWhile (p := fun x => decide (x < x₀)) (l := Y)
          have ne : Y.dropWhile (fun x => decide (x < x₀)) ≠ [] := by
            intro z
            rw [z, List.append_nil] at this
            exact pl.ne (congrArg List.length this)
          have hd := List.head_dropWhile_not (fun x => decide (x < x₀)) ne
          have eq : (Y.dropWhile (fun x => decide (x < x₀))).head ne = Y[p.length] := by
            have q : Y[p.length]? = (p ++ Y.dropWhile (fun x => decide (x < x₀)))[p.length]? := by
              rw [this]
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_getElem pl,
              ← List.head?_eq_getElem?, List.head?_eq_some_head ne] at q
            exact (Option.some.inj q).symm
          rw [eq] at hd
          simp [h] at hd
        apply bad
        rcases eq_or_lt_of_le no with q | q
        · have : Y[p.length] = Y[ix a] := by congr 1
          exact lt_of_eq_of_lt (this.trans Ya) a0
        · exact (List.pairwise_iff_getElem.mp incY _ _ pl inY q).trans (lt_of_eq_of_lt Ya a0)
      rw [List.getElem?_eq_getElem inp]
      exact congrArg some ((ppre.getElem inp).trans Ya)
    exact real'.param _ _ hit
  · intro i a b ha hb inF
    have len : (L.map X).dropLast.length = L.length - 1 := by simp
    have bi := (List.getElem?_eq_some_iff.mp hb).1
    have ai := (List.getElem?_eq_some_iff.mp ha).1
    rw [len] at ai bi
    have eb : b = X (L[i + l]'(by omega)) := by
      have := (List.getElem?_eq_some_iff.mp hb).2
      rw [← this]; simp
    have ea : a = X (L[i]'(by omega)) := by
      have := (List.getElem?_eq_some_iff.mp ha).2
      rw [← this]; simp
    have ir : i < r := by omega
    have inpos : (i, ix b) ∈ pos := by
      refine List.mem_filter.mpr ⟨List.mem_product.mpr
        ⟨List.mem_range.mpr ir, List.mem_range.mpr (ixlt b inF)⟩, ?_⟩
      simp only [decide_eq_true_eq]
      rw [yix b inF, eb, List.getElem?_map, List.getElem?_eq_getElem (by rw [lenJ]; exact ir)]
      simp [J, Nat.add_comm]
    have out := real'.pos _ inpos
    simp only at out
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [lenI]; exact ir)] at out
    have := Option.some.inj out
    simp only [I, List.getElem_take] at this
    rw [ea]
    exact this.symm
  · intro ys m ⟨f, _⟩ inF
    have sh := act_shape f
    have eqy : (ys.map ix).map y = ys := by
      rw [List.map_map]
      calc ys.map (y ∘ ix) = ys.map id := List.map_congr_left (fun x hx => yix x (inF x hx))
        _ = ys := List.map_id _
    have incw : (ys.map ix).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact sh.1.imp_of_mem (fun {a b} ha hb ab => ixmono a b (inF a ha) (inF b hb) ab)
    have ltw : ∀ x ∈ ys.map ix, x < Y.length := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact ixlt z (inF z hz)
    have sub := sublist_range incw ltw
    have infacts : (ys.map ix, m) ∈ facts := by
      refine List.mem_filter.mpr ⟨List.mem_product.mpr
        ⟨List.mem_sublists.mpr sub, List.mem_range.mpr ?_⟩, ?_⟩
      · have a := sh.2.2
        have b := sub.length_le
        simp only [List.length_map, List.length_range] at b
        omega
      · simp only [decide_eq_true_eq]
        rw [eqy]
        exact f
    have out := real'.facts _ infacts
    have eqm : (ys.map ix).map y' = ys.map (fun x => y' (ix x)) := by rw [List.map_map]; rfl
    simp only [eqm] at out
    refine ⟨out, ?_⟩
    intro d hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
    exact (real'.cap e eI _ (ixlt z (inF z hz))).trans ec

/-- On a homogeneous chart every increasing list is a fact of every step. -/
theorem act_chart {N : ℕ} {X : ℕ → Ω} (H : HomogFor types N X) {L : List ℕ} {l : ℕ}
    (inc : L.Pairwise (· < ·)) (bd : ∀ i ∈ L, i ≤ N) (lp : 0 < l) (fit : l < L.length) :
    Act (L.map X) l := by
  have ne : L.map X ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    simp [this] at fit
  have top := List.getLast?_eq_some_getLast ne
  have shape (M : List ℕ) (m : ℕ) (i : M.Pairwise (· < ·)) (b : ∀ i ∈ M, i ≤ N) (mp : 0 < m)
      (mf : m < M.length) : Shape (M.map X) m := by
    refine ⟨?_, mp, by simpa using mf⟩
    rw [List.pairwise_map]
    exact i.imp_of_mem (fun {a b'} _ hb ab => H.1 a b' ab (b b' hb))
  refine (act_iff top).2 ⟨⟨shape L l inc bd lp fit, refl_of_homog H inc bd lp fit top⟩, ?_⟩
  intro _ len
  simp only [List.length_map] at len
  have i' := inc.sublist (List.drop_sublist 3 L)
  have b' : ∀ i ∈ L.drop 3, i ≤ N := fun i hi => bd i (List.mem_of_mem_drop hi)
  have f' : 1 < (L.drop 3).length := by simp [len]
  have t' : ((L.drop 3).map X).getLast? = some ((L.map X).getLast ne) := by
    rw [← top, List.map_drop, List.getLast?_drop]
    simp [len]
  rw [← List.map_drop]
  exact ⟨shape _ 1 i' b' (by omega) f', refl_of_homog H i' b' (by omega) f' t'⟩

/-- **Every valid pattern has a full certificate**, all rows included, in the system
with the pointer axiom.  Only the image axiom (completion) is not supplied. -/
theorem cert_of_homog {P : Pat} (v : Valid P) {X : ℕ → Ω}
    (H : HomogFor types (P.length + 1) X) :
    ReflectionCertificates.Cert (system Ω) P X := by
  refine ⟨fun i j ij hj => H.1 i j ij hj, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  refine act_chart H row.increasing (fun x hx => ?_) row.step_pos ?_
  · have := row.entry_le hx
    omega
  · have := row.step_fits
    omega

theorem clean_cert_of_homog {P : Pat} (v : Valid P) {X : ℕ → Ω}
    (H : HomogFor types (P.length + 1) X) :
    ReflectionCertificates.CleanRows.Cert (cleanSystem Ω) P X := by
  refine ⟨fun i j ij hj => H.1 i j ij hj, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  have bd : ∀ x ∈ P[i].1, x ≤ P.length + 1 := fun x hx => by
    have := row.entry_le hx
    omega
  refine ⟨fun _ => act_chart H row.increasing bd row.step_pos (by have := row.step_fits; omega),
    ?_⟩
  intro p a b e
  have inc := row.increasing
  rw [e] at inc bd
  exact act_chart (L := [p, a, b]) H (inc.sublist (List.sublist_append_right [0, 1, 2] [p, a, b]))
    (fun x hx => bd x (List.mem_append_right [0, 1, 2] hx)) (by omega) (by simp)

/-- **Clean patterns.**  Part (I) of rank existence from regressive homogeneity:
each pattern may use its own well-order. -/
theorem clean_ranked.{u} (supply : ∀ N : ℕ, ∃ (Ω : Type u) (_ : LinearOrder Ω) (_ : WellFoundedLT Ω),
    Homog Ω N) : ∀ P : Pat, Valid P → Clean P → Ranked P := by
  intro P v cl
  obtain ⟨Ω, o, w, H⟩ := supply (P.length + 1)
  obtain ⟨X, hX⟩ := H types
  exact ReflectionCertificates.CleanRows.clean_ranked_of_cert (cleanSystem Ω) v cl
    (clean_cert_of_homog v hX)

end LogicUnity.CrossRepo.SubtleReflection

#print axioms LogicUnity.CrossRepo.SubtleReflection.refl_of_homog
#print axioms LogicUnity.CrossRepo.SubtleReflection.act_chart
#print axioms LogicUnity.CrossRepo.SubtleReflection.cert_of_homog
#print axioms LogicUnity.CrossRepo.SubtleReflection.clean_ranked
