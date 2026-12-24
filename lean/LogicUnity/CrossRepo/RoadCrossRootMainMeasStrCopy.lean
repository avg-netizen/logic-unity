import LogicUnity.CrossRepo.RoadCrossRootMainBenchSheDef

/-!
# The copies of a pattern of a closed set, along an arbitrary linear order

No statement here needs a well-order. D is a pattern that satisfies the list `Ax`, X a linear order.

* `copy_fs`, `copy_of_fs`: a tuple is a copy of D iff it is increasing and has the structure of D; the computed tuple `rx` is a copy (`rx_strict`, `rx_fs`).
* `le_all`: **a copy is determined by its seeds and its marks, in an increasing way**: if the seeds and the marks of one copy are at most those of another, all points are.
  `eq_all`: the same with equality.
* `nu_low`: the marks of `rx` are the least possible ones.
* `Fst X m`: X has first m elements: an increasing m-tuple that is pointwise below all others. `Good X`: this holds for every m for which there are m elements.
* `rx_least`: with first seeds, `rx` is the least copy. `least_iff`: **every pattern with a copy along X has a least copy if and only if X is good.**
* `ini_tup`, `least_ini`: if the good order X is an initial part of Y, the least copy along X goes to the least copy along Y.
* `minimal_iff`: every nonempty set of copies of every pattern has a minimal element if and only if X is a well-order.
* `cov_lin`, `rep_lin`: representation along every linear order. `occ_lin`: occurrence. `rec_lin`: **recovery of the shifts along every linear order.**
-/

namespace LogicUnity.CrossRepo.MainMeasStr
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax LogicUnity.CrossRepo.MainMeasShe
open LogicUnity.CrossRepo.MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {X : Type v} [LinearOrder X] {D : Dat}

theorem copy_fs (C : Canon D) (F : Fmt D) {x : Fin D.1 → (plus r h).Iter X} (H : CopY r h D x) : StrictMono x ∧ fsT r h x = fsD D := by
  have t {c : Cd} (l : c.1 < 8) : Tr D c ↔ fa r h x c := (iff_of_eq (congrArg (fun D => Tr D c) (canon_eq r h C H))).trans (tr_typ r h x l)
  have m : StrictMono x := fun a b l => (fa_lt r h x a b a).mp ((t (by norm_num)).mp ((F.lt a b a).mpr l))
  exact ⟨m, (fs_of_copy r h C m H).2⟩

/-- A larger mark gives a larger product. -/
theorem mul_mono_num {j k : ℕ} (l : j ≤ k) (p : (plus r h).Iter X) : imul r h j p ≤ imul r h k p := by
  obtain ⟨L, n, rfl⟩ := normal_name r h p
  rcases L with _ | ⟨⟨o, q⟩, N⟩
  · rw [imul_nil, imul_nil]
  · have d : Down nlt ((o, q) :: N) := ((nrm_iff _).mp n).2
    rw [imul_head r h j o q N d, imul_head r h k o q N d]
    refine not_lt.mp ?_
    obtain ⟨s, g⟩ := fine_nonempty r h (supp [((o, q) : Nm X)])
    have ov := over_supp [((o, q) : Nm X)] List.mem_cons_self
    rw [one_lt r h g (show Over _ (o, q ++ [k]) from ov) (show Over _ (o, q ++ [j]) from ov), ex_mul s (o, q) k, ex_mul s (o, q) j, not_lt]
    exact add_le_add_right (MainCoitPart.W_le l) _

theorem seed_lt' {Y : Type w} [LinearOrder Y] {i j : Y} (l : i < j) : pt r h [(some i, [])] < pt r h [(some j, [])] :=
  (seed_lt r h).mpr l

/-- The mark values of a copy are at least the numbers `nu`. -/
theorem nu_low {n : ℕ} {R : Fs n} {z o : Fin n} (A : Axs R z o) {x : Fin n → (plus r h).Iter X} (mx : StrictMono x) (H : fsT r h x = R) :
    ∀ k : ℕ, ∀ m : Fin n, (m = o ∨ R.M m) → (∀ m', R.M m' → m'.1 ≤ k → m' ≤ m) → ∀ v, x m = qp r h v → nu R k ≤ v := by
  have G (Q : Fs n → Prop) : Q (fsT r h x) ↔ Q R := iff_of_eq (congrArg Q H)
  have xo : x o = qp r h 0 := (G fun R => R.O o).mpr ((A.one o).mpr rfl)
  have val {m} (q : m = o ∨ R.M m) : ∃ v, x m = qp r h v := by
    rcases q with rfl | q
    · exact ⟨0, xo⟩
    · obtain ⟨j, e⟩ := (G fun R => R.M m).mpr q; exact ⟨j+1, e⟩
  intro k
  induction k with
  | zero => intro m _ _ v _; exact Nat.zero_le v
  | succ k ih =>
    intro m qm hm v e
    change nu R k + nuS R (k+1) ≤ v
    by_cases mk : ∃ hk : k + 1 < n, R.M ⟨k+1, hk⟩
    swap
    · rw [nuS_other fun hk q => mk ⟨hk, q⟩]
      exact ih m qm (fun m' q l => hm m' q (l.trans (Nat.le_succ k))) v e
    obtain ⟨hk, mq⟩ := mk
    let q : Fin n := ⟨k+1, hk⟩
    obtain ⟨vq, eq⟩ := val (.inr mq)
    have le : vq ≤ v := by
      have := mx.monotone (hm q mq le_rfl)
      rw [eq, e] at this; exact (qp_strict r h).le_iff_le.mp this
    refine le_trans ?_ le
    -- the mark before q, or 1
    obtain ⟨p, qp', lp, mp⟩ : ∃ p, (p = o ∨ R.M p) ∧ p < q ∧ ∀ m', R.M m' → m'.1 ≤ k → m' ≤ p := by
      classical
      let S := Finset.univ.filter fun m' : Fin n => m' = o ∨ R.M m' ∧ m'.1 ≤ k
      have ne : S.Nonempty := ⟨o, by simp [S]⟩
      have hp := S.max'_mem ne
      refine ⟨S.max' ne, ?_, ?_, fun m' h1 h2 => S.le_max' _ (by simp [S, h1, h2])⟩
      · rcases (Finset.mem_filter.mp hp).2 with e | e
        · exact .inl e
        · exact .inr e.1
      · rcases (Finset.mem_filter.mp hp).2 with e | e
        · rw [e]; exact A.mark_o mq
        · exact Fin.lt_def.mpr (Nat.lt_succ_of_le e.2)
    obtain ⟨vp, ep⟩ := val qp'
    have b := ih p qp' mp vp ep
    have lv : vp < vq := by
      have := mx lp
      rw [ep, eq] at this; exact (qp_strict r h).lt_iff_lt.mp this
    by_cases ex : ∃ a, R.X a q
    · have : nuS R (k+1) = 1 := (nuS_mark mq).2.mpr ex
      omega
    · have two : nuS R (k+1) ≤ 2 := by
        classical
        unfold nuS
        split_ifs
        all_goals decide
      have : vq ≠ vp + 1 := fun e' => ex ⟨p, (G fun R => R.X p q).mp ⟨vp, ep, e' ▸ eq⟩⟩
      omega

variable {n : ℕ} {R : Fs n} {z o : Fin n} (A : Axs R z o)
include A

/-- **A copy is determined by its seeds and marks, in an increasing way.** -/
theorem le_all {x y : Fin n → (plus r h).Iter X} (Hx : fsT r h x = R) (Hy : fsT r h y = R) (hs : ∀ p, Sd R o p → x p ≤ y p) (hm : ∀ p, R.M p → x p ≤ y p) : x ≤ y := by
  have Gx (Q : Fs n → Prop) : Q (fsT r h x) ↔ Q R := iff_of_eq (congrArg Q Hx)
  have Gy (Q : Fs n → Prop) : Q (fsT r h y) ↔ Q R := iff_of_eq (congrArg Q Hy)
  intro p
  induction p using WellFoundedLT.induction with
  | _ p ih =>
  by_cases ez : p = z
  · have s : R.S p p p := by rw [ez]; exact (A.s0 z z).mpr rfl
    have e : x p = o0 r h := (fa_zero r h x p).mp ((fa_sum r h x p p p).mpr ((Gx fun R => R.S p p p).mpr s))
    rw [e]; exact zero_le r h _
  by_cases i : R.I p
  · by_cases c : R.C p
    · rcases closed_place A c with e | e | s
      · exact absurd e ez
      · have a1 : x p = o1 r h := (Gx fun R => R.O p).mpr ((A.one p).mpr e)
        have a2 : y p = o1 r h := (Gy fun R => R.O p).mpr ((A.one p).mpr e)
        rw [a1, a2]
      · exact hs p s
    · obtain ⟨q, m, H⟩ := (A.fac p i).mp c
      obtain ⟨j, e1, e2⟩ := (Gx fun R => R.T q m p).mpr H.2.1
      obtain ⟨k, e3, e4⟩ := (Gy fun R => R.T q m p).mpr H.2.1
      have l := hm m (A.fac_m H)
      rw [e1, e3] at l
      have l := (pow_strict r h).le_iff_le.mp l
      rw [← e2, ← e4]
      exact (mul_mono r h j (ih q (A.facL _ _ _ H).1)).trans (mul_mono_num r h l _)
  · obtain ⟨a, b, ne, H⟩ := A.nonind ez i
    have e1 : iadd r h (x a) (x b) = x p := (Gx fun R => R.S a b p).mpr H.1
    have e2 : iadd r h (y a) (y b) = y p := (Gy fun R => R.S a b p).mpr H.1
    rw [← e1, ← e2]
    exact add_mono r h (ih a (A.cutL _ _ _ H).1) (ih b (A.cut_lt ne H))

theorem eq_all {x y : Fin n → (plus r h).Iter X} (Hx : fsT r h x = R) (Hy : fsT r h y = R) (hs : ∀ p, Sd R o p → x p = y p) (hm : ∀ p, R.M p → x p = y p) : x = y :=
  le_antisymm (le_all r h A Hx Hy (fun p s => (hs p s).le) fun p s => (hm p s).le) (le_all r h A Hy Hx (fun p s => (hs p s).ge) fun p s => (hm p s).ge)

/-- The seeds of a copy. -/
theorem seeds_of {x : Fin n → (plus r h).Iter X} (Hx : fsT r h x = R) {p : Fin n} (s : Sd R o p) : ∃ i : X, x p = pt r h [(some i, [])] := by
  have Gx (Q : Fs n → Prop) : Q (fsT r h x) ↔ Q R := iff_of_eq (congrArg Q Hx)
  rcases seed_of r h ((Gx fun R => R.C p).mpr s.1) ((Gx fun R => R.I p).mpr s.2.1) with e | H
  · exact absurd ((A.one p).mp ((Gx fun R => R.O p).mp e)) s.2.2
  · exact H

/-- **With first seeds the computed tuple is the least copy.** -/
theorem rx_least (τ : Fin n → Option X) (hτ : SdM R o τ) (fst : ∀ f : {p // Sd R o p} → X, StrictMono f → ∀ p, ∃ i, τ p.1 = some i ∧ i ≤ f p)
    {y : Fin n → (plus r h).Iter X} (my : StrictMono y) (Hy : fsT r h y = R) : rx r h R z o τ ≤ y := by
  refine le_all r h A (rx_fs r h A τ hτ) Hy (fun p s => ?_) fun p m => ?_
  · choose f hf using fun p : {p // Sd R o p} => seeds_of r h A Hy p.2
    have mf : StrictMono f := fun p q l => by
      rw [← seed_lt r h, ← hf, ← hf]; exact my l
    obtain ⟨i, e, l⟩ := fst f mf ⟨p, s⟩
    rw [rx_seed r h A τ s, e, hf ⟨p, s⟩]
    exact not_lt.mp fun k => absurd ((seed_lt r h).mp k) (not_lt.mpr l)
  · have e1 : rx r h R z o τ p = pow r h (nu R p.1 - 1) := by
      rw [rx_fac r h A τ (A.mark p m), rx_o r h A τ]; exact mul_one' r h _
    obtain ⟨j, e2⟩ : Mark r h (y p) := (iff_of_eq (congrArg (fun R : Fs n => R.M p) Hy)).mpr m
    have := nu_low r h A my Hy p.1 p (.inr m) (fun m' _ l => Fin.le_def.mpr l) (j+1) e2
    rw [e1, e2]
    exact (pow_strict r h).monotone (by omega)

end

/-! ### Good orders -/

/-- X has first m elements: an increasing m-tuple that is pointwise below all others. -/
def Fst (X : Type v) [LinearOrder X] (m : ℕ) : Prop := ∃ e : Fin m → X, StrictMono e ∧ ∀ f : Fin m → X, StrictMono f → e ≤ f

/-- X has m elements iff there is an increasing m-tuple. -/
theorem tup_iff' {X : Type v} [LinearOrder X] {m : ℕ} : (m : ℕ∞) ≤ ENat.card X ↔ ∃ f : Fin m → X, StrictMono f := by
  constructor
  · intro l
    rw [← encard_univ] at l
    obtain ⟨S, -, e⟩ := exists_subset_encard_eq l
    have fS : S.Finite := finite_of_encard_eq_coe e
    have c : fS.toFinset.card = m := by
      have := fS.encard_eq_coe_toFinset_card
      rw [e] at this; exact (Nat.cast_injective this).symm
    exact ⟨fS.toFinset.orderEmbOfFin c, (fS.toFinset.orderEmbOfFin c).strictMono⟩
  · rintro ⟨f, hf⟩
    have := ENat.card_le_card_of_injective hf.injective
    simpa using this

/-- **Good**: for every m, if X has m elements, it has first m elements. -/
def Good (X : Type v) [LinearOrder X] : Prop := ∀ m, (∃ f : Fin m → X, StrictMono f) → Fst X m

section
variable {X : Type v} [LinearOrder X]

/-- For a finite linear order P in place of the numbers below m. -/
theorem Good.on (G : Good X) {P : Type w} [LinearOrder P] [Fintype P] (H : ∃ f : P → X, StrictMono f) : ∃ e : P → X, StrictMono e ∧ ∀ f : P → X, StrictMono f → e ≤ f := by
  let i := Fintype.orderIsoFinOfCardEq P rfl
  obtain ⟨f, hf⟩ := H
  obtain ⟨e, he, l⟩ := G _ ⟨f ∘ i, hf.comp i.strictMono⟩
  refine ⟨e ∘ i.symm, he.comp i.symm.strictMono, fun g hg p => ?_⟩
  have := l (g ∘ i) (hg.comp i.strictMono) (i.symm p)
  simpa using this

/-- en lists the first elements of X. -/
def Ini (en : ℕ → X) : Prop := StrictMono en ∧ ∀ x k, x < en k → ∃ i, en i = x

theorem Ini.good {en : ℕ → X} (H : Ini en) : Good X := fun m _ => by
  refine ⟨fun i => en i.1, fun _ _ l => H.1 l, fun f hf i => not_lt.mp fun l => ?_⟩
  have ex (j : Fin m) : j ≤ i → ∃ a, en a = f j := fun k => H.2 _ _ (lt_of_le_of_lt (hf.monotone k) l)
  have up : ∀ k : ℕ, ∀ hk : k < m, k ≤ i.1 → ∃ a, k ≤ a ∧ en a = f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk le; obtain ⟨a, e⟩ := ex ⟨0, hk⟩ le; exact ⟨a, Nat.zero_le a, e⟩
    | succ k ih =>
      intro hk le
      obtain ⟨a, la, ea⟩ := ih (by omega) (by omega)
      obtain ⟨b, eb⟩ := ex ⟨k+1, hk⟩ le
      have : en a < en b := by rw [ea, eb]; exact hf (Fin.lt_def.mpr (Nat.lt_succ_self k))
      have := H.1.lt_iff_lt.mp this
      exact ⟨b, by omega, eb⟩
  obtain ⟨a, la, ea⟩ := up i.1 i.2 le_rfl
  have : en a < en i.1 := by rw [ea]; exact l
  have := H.1.lt_iff_lt.mp this
  omega

/-- Every well-order is good. The proof takes a minimal tuple. -/
theorem good_wf [WellFoundedLT X] : Good X := by
  rintro m ⟨f, hf⟩
  obtain ⟨e, he⟩ := exists_minimal_of_wellFoundedLT (fun f : Fin m → X => StrictMono f) ⟨f, hf⟩
  refine ⟨e, he.prop, fun g hg => ?_⟩
  have m1 : StrictMono (e ⊓ g) := fun a b l => lt_min ((min_le_left _ _).trans_lt (he.prop l)) ((min_le_right _ _).trans_lt (hg l))
  exact (he.le_of_le m1 inf_le_left).trans inf_le_right

/-- **The good orders are the finite ones and those that begin with ω.** -/
theorem good_iff : Good X ↔ Finite X ∨ ∃ en : ℕ → X, Ini en := by
  classical
  constructor
  swap
  · rintro (f | ⟨en, H⟩)
    · exact good_wf
    · exact H.good
  intro G
  rcases finite_or_infinite X with f | inf
  · exact .inl f
  refine .inr ?_
  have ex (m : ℕ) : ∃ f : Fin m → X, StrictMono f := by
    obtain ⟨S, c⟩ := Infinite.exists_subset_card_eq X m
    exact ⟨S.orderEmbOfFin c, (S.orderEmbOfFin c).strictMono⟩
  choose e he le using fun m => G m (ex m)
  -- the tuples continue each other
  have cont (m) (i : Fin m) : e (m+1) i.castSucc = e m i := by
    refine le_antisymm ?_ (le m (fun i => e (m+1) i.castSucc) (fun a b l => he (m+1) (Fin.castSucc_lt_castSucc_iff.mpr l)) i)
    let g : Fin (m+1) → X := Fin.snoc (e m) (e (m+1) (Fin.last m))
    have hg : StrictMono g := by
      intro a b
      induction b using Fin.lastCases with
      | last =>
        induction a using Fin.lastCases with
        | last => exact fun l => absurd l (lt_irrefl _)
        | cast a =>
          intro _
          simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_le_of_lt (le m (fun i => e (m+1) i.castSucc) (fun a b l => he (m+1) (Fin.castSucc_lt_castSucc_iff.mpr l)) a) (he (m+1) (Fin.castSucc_lt_last a))
      | cast b =>
        induction a using Fin.lastCases with
        | last => exact fun l => absurd (l.trans (Fin.castSucc_lt_last b)) (lt_irrefl _)
        | cast a =>
          intro l
          simp only [g, Fin.snoc_castSucc]
          exact he m (Fin.castSucc_lt_castSucc_iff.mp l)
    have := le (m+1) g hg i.castSucc
    simpa [g] using this
  have all : ∀ d m (i : Fin m), e (m+d) ⟨i.1, by omega⟩ = e m i := by
    intro d
    induction d with
    | zero => intro m i; rfl
    | succ d ih => intro m i; rw [← ih m i]; exact cont (m+d) ⟨i.1, by omega⟩
  let en (k : ℕ) : X := e (k+1) (Fin.last k)
  have en_eq (m) (i : Fin m) : en i.1 = e m i := by
    have := all (m - (i.1+1)) (i.1+1) (Fin.last i.1)
    refine Eq.trans (this.symm : en i.1 = _) ?_
    have q : i.1 + 1 + (m - (i.1+1)) = m := by have := i.2; omega
    have : ∀ (m' : ℕ) (q : m' = m) (hi : i.1 < m'), e m' ⟨i.1, hi⟩ = e m i := by rintro _ rfl _; rfl
    exact this _ q _
  refine ⟨en, strictMono_nat_of_lt_succ fun k => ?_, fun x k l => ?_⟩
  · rw [en_eq (k+2) ⟨k, by omega⟩, en_eq (k+2) ⟨k+1, by omega⟩]; exact he _ (Fin.lt_def.mpr (Nat.lt_succ_self k))
  · by_contra nx
    push Not at nx
    let S : Finset X := insert x ((Finset.range k).image en)
    have me : StrictMono en := strictMono_nat_of_lt_succ fun k => by
      rw [en_eq (k+2) ⟨k, by omega⟩, en_eq (k+2) ⟨k+1, by omega⟩]; exact he _ (Fin.lt_def.mpr (Nat.lt_succ_self k))
    have cS : S.card = k+1 := by
      rw [Finset.card_insert_of_notMem fun hx => by obtain ⟨i, -, e⟩ := Finset.mem_image.mp hx; exact nx i e,
        Finset.card_image_of_injective _ me.injective, Finset.card_range]
    have h1 := le (k+1) (S.orderEmbOfFin cS) (S.orderEmbOfFin cS).strictMono (Fin.last k)
    have h2 : S.orderEmbOfFin cS (Fin.last k) < en k := by
      rcases Finset.mem_insert.mp (S.orderEmbOfFin_mem cS (Fin.last k)) with e | hx
      · rw [e]; exact l
      · obtain ⟨i, hi, e⟩ := Finset.mem_image.mp hx
        rw [← e]; exact me (Finset.mem_range.mp hi)
    exact absurd h2 (not_lt.mpr h1)

end

/-! ### Finite support -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {X Y : Type v} [LinearOrder X] [LinearOrder Y]

theorem nrm_shf {σ : X → Y} (hσ : StrictMono σ) {L : Tm X} (n : nrm L = L) : nrm (L.map (ren σ)) = L.map (ren σ) := by
  obtain ⟨h1, h2⟩ := (nrm_iff L).mp n
  refine (nrm_iff _).mpr ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨⟨o, l⟩, ht', rfl⟩ := List.mem_map.mp ht
    have : norm l = l := congrArg Prod.snd (h1 _ ht')
    exact Prod.ext rfl this
  · refine List.pairwise_map.mpr (h2.imp fun {a b} t => ?_)
    rw [MainMeasExp.nlt_ren (B := fun _ => True) (fun _ _ _ _ l => hσ l) (fun _ _ => trivial) fun _ _ => trivial]; exact t

theorem shf_last {σ : X → Y} (hσ : StrictMono σ) {p a b : (plus r h).Iter X} (H : Last r h p a b) :
    Last r' h' (shf r h r' h' σ p) (shf r h r' h' σ a) (shf r h r' h' σ b) := by
  rcases split_last r h p with e | ⟨A, t, n, rfl⟩
  · exact absurd e (last_ne r h H)
  · obtain ⟨rfl, rfl⟩ := last_unique r h n H
    rw [shf_pt r h r' h' hσ, shf_pt r h r' h' hσ, shf_pt r h r' h' hσ, List.map_append]
    refine last_pt r' h' ?_
    have := nrm_shf hσ n
    rwa [List.map_append] at this

theorem shf_fac {σ : X → Y} (hσ : StrictMono σ) {p x m : (plus r h).Iter X} (H : Fac r h p x m) :
    Fac r' h' (shf r h r' h' σ p) (shf r h r' h' σ x) (shf r h r' h' σ m) := by
  rcases split_ind r h H.1 with ⟨o, rfl⟩ | ⟨o, l, j, n, rfl⟩
  · exact (fac_base r h H.2.1).elim
  · obtain ⟨rfl, rfl⟩ := fac_unique r h n H
    have e : shf r h r' h' σ (pow r h j) = pow r' h' j := shf_pt r h r' h' hσ _
    rw [shf_pt r h r' h' hσ, shf_pt r h r' h' hσ, e]
    have : norm (l ++ [j]) = l ++ [j] := congrArg Prod.snd n
    exact fac_pt r' h' (Prod.ext rfl this)

/-- **A set is closed iff its shift is closed.** -/
theorem cl_image {σ : X → Y} (hσ : StrictMono σ) (S : Set ((plus r h).Iter X)) : Cl r' h' (shf r h r' h' σ '' S) ↔ Cl r h S := by
  have inj := (shf_strict r h r' h' hσ).injective
  constructor
  · intro H
    refine ⟨?_, ?_, fun p hp a b L => ?_, fun p hp a b L => ?_⟩
    · obtain ⟨p, hp, e⟩ := H.zero
      rw [← shf_zero r h r' h' hσ] at e; exact inj e ▸ hp
    · obtain ⟨p, hp, e⟩ := H.one
      rw [← shf_one r h r' h' hσ] at e; exact inj e ▸ hp
    · obtain ⟨⟨a', ha, e1⟩, ⟨b', hb, e2⟩⟩ := H.sum _ ⟨p, hp, rfl⟩ _ _ (shf_last r h r' h' hσ L)
      exact ⟨inj e1 ▸ ha, inj e2 ▸ hb⟩
    · obtain ⟨⟨a', ha, e1⟩, ⟨b', hb, e2⟩⟩ := H.mul _ ⟨p, hp, rfl⟩ _ _ (shf_fac r h r' h' hσ L)
      exact ⟨inj e1 ▸ ha, inj e2 ▸ hb⟩
  · intro H
    refine ⟨⟨_, H.zero, shf_zero r h r' h' hσ⟩, ⟨_, H.one, shf_one r h r' h' hσ⟩, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ a b L
      obtain ⟨a', b', K⟩ := last_ex r h (p := p) fun e => last_ne r' h' L (by rw [e, shf_zero r h r' h' hσ])
      obtain ⟨rfl, rfl⟩ := last_uniq r' h' L (shf_last r h r' h' hσ K)
      obtain ⟨h1, h2⟩ := H.sum p hp _ _ K
      exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ a b L
      have i : Ind r h p := (rel_shf r h r' h' hσ Rl.ind ![p]).mp L.1
      have nc : ¬ Closed r h p := fun c => (fac_or r' h' L.1).mpr ⟨_, _, L⟩ ((rel_shf r h r' h' hσ Rl.closed ![p]).mpr c)
      obtain ⟨a', b', K⟩ := (fac_or r h i).mp nc
      obtain ⟨rfl, rfl⟩ := fac_uniq r' h' L (shf_fac r h r' h' hσ K)
      obtain ⟨h1, h2⟩ := H.mul p hp _ _ K
      exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩

theorem pull_tuple {n : ℕ} (x : Fin n → (plus r h).Iter X) : ∃ (A : Finset X) (x' : Fin n → (plus r h).Iter A), shf r h r h Subtype.val ∘ x' = x := by
  obtain ⟨A, hA⟩ := ex_on_all r h x
  choose x' hx using hA
  exact ⟨A, x', funext hx⟩

/-- **Representation along every linear order**: the copies of the patterns that satisfy the list are exactly the finite closed sets. -/
theorem rep_lin (S : Set ((plus r h).Iter X)) : S.Finite ∧ Cl r h S ↔ ∃ D, Ax D ∧ Is r h D S := by
  constructor
  · rintro ⟨f, C⟩
    obtain ⟨n, x, mx, rfl⟩ := exists_list r h S f
    obtain ⟨A, x', rfl⟩ := pull_tuple r h x
    have sv := val_strict A
    have mx' : StrictMono x' := fun a b l => (shf_strict r h r h sv).lt_iff_lt.mp (mx l)
    rw [range_comp, cl_image r h r h sv] at C
    exact ⟨typ r h x', (ax_iff _).mpr (cp_typ r h mx' (cl_cls r h true C)), _, (shf_copy r h r h sv _ x').mpr (typ_copy r h x'), rfl⟩
  · rintro ⟨D, A, y, hy, rfl⟩
    refine ⟨finite_range y, ?_⟩
    obtain ⟨B, y', rfl⟩ := pull_tuple r h y
    have sv := val_strict B
    rw [range_comp, cl_image r h r h sv]
    exact (cp_of_copy r h ((ax_iff D).mp A) ((shf_copy r h r h sv _ y').mp hy)).2.2.1 rfl

/-- Each closed set has one pattern, and copies are increasing. -/
theorem uniq_lin {D E : Dat} (A : Ax D) (B : Ax E) {S : Set ((plus r h).Iter X)} (H : Is r h D S) (H' : Is r h E S) : D = E := by
  obtain ⟨x, hx, rfl⟩ := H
  obtain ⟨y, hy, e⟩ := H'
  obtain ⟨c, e'⟩ := mono_unique r h (copy_fs r h A.1.canon A.1 hx).1 (copy_fs r h B.1.canon B.1 hy).1 e.symm
  rw [canon_eq r h A.1.canon hx, canon_eq r h B.1.canon hy]
  have : ∀ {n m : ℕ} (c : n = m) (x : Fin n → (plus r h).Iter X) (y : Fin m → (plus r h).Iter X), x = y ∘ Fin.cast c → typ r h x = typ r h y := by
    rintro n _ rfl x y rfl; rfl
  exact this c _ _ e'

/-- **Every finite tuple lies in a copy**, along every linear order; the copy can be taken over the seeds in the tuple. -/
theorem cov_lin {k : ℕ} (x : Fin k → (plus r h).Iter X) : ∃ D, Ax D ∧ ∃ (y : Fin D.1 → (plus r h).Iter X) (s : Fin k → Fin D.1), CopY r h D y ∧ x = y ∘ s := by
  obtain ⟨A, x', rfl⟩ := pull_tuple r h x
  obtain ⟨m, y, s, hy, C, rfl, -⟩ := in_hull r h x'
  have A1 : Ax (typ r h y) := (ax_iff _).mpr (cp_typ r h hy (cl_cls r h true C))
  have c1 := (shf_copy r h r h (val_strict A) (typ r h y) y).mpr (typ_copy r h y)
  exact ⟨typ r h y, A1, shf r h r h Subtype.val ∘ y, s, c1, (Function.comp_assoc _ _ _).symm⟩

/-- **Occurrence along every linear order**: only the number of indices counts. -/
theorem occ_lin {D : Dat} (A : Ax D) : (∃ x, CopY r h (I := X) D x) ↔ (sdN D : ℕ∞) ≤ ENat.card X := by
  classical
  have c : ENat.card {p : Fin D.1 // SdP D p} = sdN D := ENat.card_eq_coe_fintype_card
  obtain ⟨F, z, o, Q⟩ := A
  have sd (p : Fin D.1) : Sd (fsD D) o p ↔ SdP D p := and_congr Iff.rfl (and_congr Iff.rfl (not_congr
    ⟨fun e => by rw [e]; exact Q.o1, fun e => Fin.ext (e.trans Q.o1.symm)⟩))
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨m, e⟩ := copy_fs r h F.canon F hx
    choose f hf using fun p : {p : Fin D.1 // SdP D p} => seeds_of r h Q e ((sd p.1).mpr p.2)
    rw [← c]
    exact ENat.card_le_card_of_injective (f := f) fun p q e => Subtype.ext (m.injective ((hf p).trans ((congrArg (fun i => pt r h [(some i, [])]) e).trans (hf q).symm)))
  · intro l
    let i0 : {p : Fin D.1 // SdP D p} ≃o Fin (sdN D) := (Fintype.orderIsoFinOfCardEq _ rfl).symm
    obtain ⟨g, hg⟩ := tup_iff'.mp l
    let f (p : {p : Fin D.1 // SdP D p}) : X := g (i0 p)
    have hf : StrictMono f := hg.comp i0.strictMono
    let τ (p : Fin D.1) : Option X := if q : SdP D p then some (f ⟨p, q⟩) else none
    have val (p) (s : Sd (fsD D) o p) : τ p = some (f ⟨p, (sd p).mp s⟩) := dif_pos ((sd p).mp s)
    have hτ : SdM (fsD D) o τ := by
      refine ⟨fun p s => ⟨_, val p s⟩, fun p q i j s t l e e' => ?_⟩
      rw [val p s] at e; rw [val q t] at e'
      rw [← Option.some.inj e, ← Option.some.inj e']; exact hf l
    exact ⟨_, copy_of_fs r h F (rx_strict r h Q τ hτ) (rx_fs r h Q τ hτ)⟩

/-! ### Least copies -/

/-- Along a good order every pattern with a copy has a least copy, the computed one. No induction along X is used. -/
theorem least_good (G : Good X) {D : Dat} (A : Ax D) (H : ∃ x, CopY r h (I := X) D x) : ∃ c, CopY r h (I := X) D c ∧ ∀ d, CopY r h (I := X) D d → c ≤ d := by
  classical
  obtain ⟨F, z, o, Q⟩ := A
  obtain ⟨x, hx⟩ := H
  obtain ⟨m, e⟩ := copy_fs r h F.canon F hx
  choose f hf using fun p : {p : Fin D.1 // Sd (fsD D) o p} => seeds_of r h Q e p.2
  have mf : StrictMono f := fun p q l => by rw [← seed_lt r h, ← hf, ← hf]; exact m l
  obtain ⟨g, hg, lg⟩ := G.on ⟨f, mf⟩
  let τ (p : Fin D.1) : Option X := if q : Sd (fsD D) o p then some (g ⟨p, q⟩) else none
  have val (p) (s : Sd (fsD D) o p) : τ p = some (g ⟨p, s⟩) := dif_pos s
  have hτ : SdM (fsD D) o τ := by
    refine ⟨fun p s => ⟨_, val p s⟩, fun p q i j s t l e e' => ?_⟩
    rw [val p s] at e; rw [val q t] at e'
    rw [← Option.some.inj e, ← Option.some.inj e']; exact hg l
  refine ⟨_, copy_of_fs r h F (rx_strict r h Q τ hτ) (rx_fs r h Q τ hτ), fun d hd => ?_⟩
  obtain ⟨md, ed⟩ := copy_fs r h F.canon F hd
  exact rx_least r h Q τ hτ (fun f hf p => ⟨_, val p.1 p.2, lg f hf p⟩) md ed

/-- A pattern whose seeds are the elements of a finite set A of indices. -/
theorem seed_pat (A : Finset X) : ∃ (D : Dat) (y : Fin D.1 → (plus r h).Iter A) (s : A → Fin D.1), Ax D ∧ CopY r h D y ∧ ∀ i : A, y (s i) = pt r h [(some i, [])] := by
  let i0 := Fintype.orderIsoFinOfCardEq A rfl
  obtain ⟨m, y, s, hy, C, e, -⟩ := in_hull r h fun j => pt r h [(some (i0 j), [])]
  exact ⟨typ r h y, y, s ∘ i0.symm, (ax_iff _).mpr (cp_typ r h hy (cl_cls r h true C)), typ_copy r h y, fun i => by
    have := congrFun e (i0.symm i)
    simp only [Function.comp, OrderIso.apply_symm_apply] at this
    exact this.symm⟩

/-- In a copy of it these places hold seeds. -/
theorem seed_at {D : Dat} (Q : Ax D) {A : Finset X} {y : Fin D.1 → (plus r h).Iter A} (hy : CopY r h D y) {p : Fin D.1} {i : A} (e : y p = pt r h [(some i, [])])
    {x : Fin D.1 → (plus r' h').Iter Y} (hx : CopY r' h' D x) : ∃ j : Y, x p = pt r' h' [(some j, [])] := by
  obtain ⟨F, z, o, Q⟩ := Q
  have G (P : Fs D.1 → Prop) : P (fsT r h y) ↔ P (fsD D) := iff_of_eq (congrArg P (copy_fs r h F.canon F hy).2)
  refine seeds_of r' h' Q (copy_fs r' h' F.canon F hx).2 ⟨(G fun R => R.C p).mp ?_, (G fun R => R.I p).mp ?_, fun e' => ?_⟩
  · change Closed r h (y p); rw [e]; exact closed_base r h _
  · change Ind r h (y p); rw [e]; exact ind_pt r h _
  · have : y p = o1 r h := (G fun R => R.O p).mpr ((Q.one p).mpr e')
    rw [e] at this; exact absurd this (one_seed r h i).ne'

/-- **Least copies along X exist, for all patterns with a copy, if and only if X is good**: finite, or beginning with ω. -/
theorem least_iff : (∀ D, Ax D → (∃ x, CopY r h (I := X) D x) → ∃ c, CopY r h (I := X) D c ∧ ∀ d, CopY r h (I := X) D d → c ≤ d) ↔ Good X := by
  classical
  refine ⟨fun H m ⟨f, hf⟩ => ?_, fun G D A => least_good r h G A⟩
  let A : Finset X := Finset.univ.image f
  let j (a : Fin m) : A := ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
  have hj : StrictMono j := fun a b l => hf l
  have sj : Function.Surjective j := by
    rintro ⟨x, hx⟩; obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨a, rfl⟩
  let i0 : Fin m ≃o A := hj.orderIsoOfSurjective j sj
  obtain ⟨D, y, s, Q, hy, e⟩ := seed_pat r h A
  obtain ⟨c, hc, lc⟩ := H D Q ⟨_, (shf_copy r h r h (val_strict A) D y).mpr hy⟩
  choose g hg using fun a => seed_at r h r h Q hy (e (j a)) hc
  have mc := (copy_fs r h Q.1.canon Q.1 hc).1
  have my := (copy_fs r h Q.1.canon Q.1 hy).1
  refine ⟨g, fun a b l => ?_, fun g' hg' a => ?_⟩
  · rw [← seed_lt r h, ← hg, ← hg]
    exact mc (my.lt_iff_lt.mp (by rw [e, e, seed_lt]; exact hj l))
  · have m' : StrictMono (g' ∘ i0.symm) := hg'.comp i0.symm.strictMono
    have := lc _ ((shf_copy r h r h m' D y).mpr hy) (s (j a))
    rw [hg, Function.comp, e, shf_seed r h r h m'] at this
    have e' : i0.symm (j a) = a := i0.symm_apply_apply a
    simp only [Function.comp, e'] at this
    exact not_lt.mp fun k => absurd ((seed_lt r h).mpr k) (not_lt.mpr this)

/-- **Every nonempty set of copies, of any pattern, has a minimal element, if and only if X is a well-order.** Patterns with one seed are enough. -/
theorem minimal_iff : (∀ D, Ax D → ∀ C : Set (Fin D.1 → (plus r h).Iter X), C.Nonempty → (∀ x ∈ C, CopY r h D x) → ∃ c, Minimal (· ∈ C) c) ↔ WellFoundedLT X := by
  classical
  constructor
  swap
  · intro _ D _ C ne _
    have := iter_wf r h X
    exact exists_minimal_of_wellFoundedLT (· ∈ C) ne
  intro H
  refine ⟨WellFounded.wellFounded_iff_has_min.mpr fun S ⟨i, hi⟩ => ?_⟩
  let A : Finset X := {i}
  let a : A := ⟨i, Finset.mem_singleton_self i⟩
  have one (b : A) : b = a := Subtype.ext (Finset.mem_singleton.mp b.2)
  have hc (j : X) : StrictMono fun _ : A => j := fun b c l => absurd l (by rw [one b, one c]; exact lt_irrefl _)
  obtain ⟨D, y, s, Q, hy, e⟩ := seed_pat r h A
  have at_s (j : X) : shf r h r h (fun _ : A => j) (y (s a)) = pt r h [(some j, [])] := by rw [e, shf_seed r h r h (hc j)]
  obtain ⟨c, ⟨j, hj, rfl⟩, mc⟩ := H D Q ((fun j => shf r h r h (fun _ : A => j) ∘ y) '' S) ⟨_, i, hi, rfl⟩
    (by rintro _ ⟨j, -, rfl⟩; exact (shf_copy r h r h (hc j) D y).mpr hy)
  refine ⟨j, hj, fun k hk l => ?_⟩
  have le : shf r h r h (fun _ : A => k) ∘ y ≤ shf r h r h (fun _ : A => j) ∘ y := by
    refine le_all r h Q.2.choose_spec.choose_spec (copy_fs r h Q.1.canon Q.1 ((shf_copy r h r h (hc k) D y).mpr hy)).2
      (copy_fs r h Q.1.canon Q.1 ((shf_copy r h r h (hc j) D y).mpr hy)).2 (fun p sp => ?_) fun p mp => ?_
    · obtain ⟨b, eb⟩ := seeds_of r h Q.2.choose_spec.choose_spec (copy_fs r h Q.1.canon Q.1 hy).2 sp
      simp only [Function.comp]
      rw [eb, shf_seed r h r h (hc k), shf_seed r h r h (hc j)]; exact ((seed_lt r h).mpr l).le
    · obtain ⟨t, et⟩ : Mark r h (y p) := (iff_of_eq (congrArg (fun R : Fs D.1 => R.M p) (copy_fs r h Q.1.canon Q.1 hy).2)).mpr mp
      have sp (σ : A → X) (hσ : StrictMono σ) : shf r h r h σ (pow r h t) = pow r h t := shf_pt r h r h hσ _
      simp only [Function.comp]
      rw [et, sp _ (hc k), sp _ (hc j)]
  have := mc ⟨k, hk, rfl⟩ le (s a)
  simp only [Function.comp] at this
  rw [at_s, at_s] at this
  exact absurd ((seed_lt r h).mpr l) (not_lt.mpr this)

/-! ### From one order to another -/

/-- First elements stay first when X is an initial part of Y. -/
theorem ini_tup {X : Type v} {Y : Type w} [LinearOrder X] [LinearOrder Y] {σ : X → Y} (hσ : StrictMono σ) (ini : ∀ x y, y < σ x → ∃ x', σ x' = y) {P : Type*} [LinearOrder P]
    {g : P → X} (hg : StrictMono g) (lg : ∀ f : P → X, StrictMono f → g ≤ f) {f : P → Y} (hf : StrictMono f) (p : P) : σ (g p) ≤ f p := by
  classical
  refine not_lt.mp fun l => ?_
  have ex (q : P) (k : q ≤ p) : ∃ t, σ t = f q := ini _ _ ((hf.monotone k).trans_lt l)
  let t (q : P) : X := if k : q ≤ p then (ex q k).choose else g q
  have t1 (q) (k : q ≤ p) : σ (t q) = f q := by simp only [t, dif_pos k]; exact (ex q k).choose_spec
  have t2 (q) (k : ¬ q ≤ p) : t q = g q := dif_neg k
  have ht : StrictMono t := by
    intro a b ab
    by_cases kb : b ≤ p
    · rw [← hσ.lt_iff_lt, t1 a (ab.le.trans kb), t1 b kb]; exact hf ab
    · rw [t2 b kb]
      by_cases ka : a ≤ p
      · refine lt_trans ?_ (hg (not_le.mp kb))
        rw [← hσ.lt_iff_lt, t1 a ka]; exact (hf.monotone ka).trans_lt l
      · rw [t2 a ka]; exact hg ab
  have := hσ.monotone (lg t ht p)
  rw [t1 p le_rfl] at this
  exact absurd l (not_lt.mpr this)

/-- **The least copy along X goes to the least copy along Y**, when the good order X is an initial part of Y. -/
theorem least_ini {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {X : Type v} {Y : Type w} [LinearOrder X] [LinearOrder Y] (G : Good X)
    {σ : X → Y} (hσ : StrictMono σ) (ini : ∀ x y, y < σ x → ∃ x', σ x' = y) {D : Dat} (A : Ax D) {c : Fin D.1 → (plus r h).Iter X}
    (hc : CopY r h D c) (lc : ∀ d, CopY r h D d → c ≤ d) {d : Fin D.1 → (plus r' h').Iter Y} (hd : CopY r' h' D d) : shf r h r' h' σ ∘ c ≤ d := by
  classical
  obtain ⟨F, z, o, Q⟩ := A
  obtain ⟨m, e⟩ := copy_fs r h F.canon F hc
  choose f hf using fun p : {p : Fin D.1 // Sd (fsD D) o p} => seeds_of r h Q e p.2
  have mf : StrictMono f := fun p q l => by rw [← seed_lt r h, ← hf, ← hf]; exact m l
  obtain ⟨g, hg, lg⟩ := G.on ⟨f, mf⟩
  let τ (p : Fin D.1) : Option X := if q : Sd (fsD D) o p then some (g ⟨p, q⟩) else none
  have val (p) (s : Sd (fsD D) o p) : τ p = some (g ⟨p, s⟩) := dif_pos s
  have hτ : SdM (fsD D) o τ := by
    refine ⟨fun p s => ⟨_, val p s⟩, fun p q i j s t l e e' => ?_⟩
    rw [val p s] at e; rw [val q t] at e'
    rw [← Option.some.inj e, ← Option.some.inj e']; exact hg l
  have cx : c ≤ rx r h (fsD D) z o τ := lc _ (copy_of_fs r h F (rx_strict r h Q τ hτ) (rx_fs r h Q τ hτ))
  obtain ⟨md, ed⟩ := copy_fs r' h' F.canon F hd
  have es := (copy_fs r' h' F.canon F ((shf_copy r h r' h' hσ D c).mpr hc)).2
  refine le_all r' h' Q es ed (fun p s => ?_) fun p mp => ?_
  · choose f' hf' using fun p : {p : Fin D.1 // Sd (fsD D) o p} => seeds_of r' h' Q ed p.2
    have mf' : StrictMono f' := fun p q l => by
      have := md l
      rw [hf', hf', ← not_le] at this
      refine not_le.mp fun k => this ?_
      rcases k.lt_or_eq with k | k
      · exact (seed_lt' r' h' k).le
      · rw [k]
    refine ((shf_strict r h r' h' hσ).monotone (cx p)).trans ?_
    rw [rx_seed r h Q τ s, val p s, shf_pt r h r' h' hσ, hf' ⟨p, s⟩]
    rcases (ini_tup hσ ini hg lg mf' ⟨p, s⟩).lt_or_eq with k | k
    · exact (seed_lt' r' h' k).le
    · exact (congrArg (fun i => pt r' h' [(some i, [])]) k).le
  · have e1 : rx r h (fsD D) z o τ p = pow r h (nu (fsD D) p.1 - 1) := by
      rw [rx_fac r h Q τ (Q.mark p mp), rx_o r h Q τ]; exact mul_one' r h _
    obtain ⟨j, e2⟩ : Mark r' h' (d p) := (iff_of_eq (congrArg (fun R : Fs D.1 => R.M p) ed)).mpr mp
    have := nu_low r' h' Q md ed p.1 p (.inr mp) (fun m' _ l => Fin.le_def.mpr l) (j+1) e2
    refine ((shf_strict r h r' h' hσ).monotone (cx p)).trans ?_
    rw [e1, e2, pow, shf_pt r h r' h' hσ]
    exact (pow_strict r' h').monotone (by omega)

/-! ### Recovery -/

/-- **Recovery along arbitrary linear orders**: a map between the points carries copies to copies, for all patterns that satisfy the list, if and only if it is a shift. -/
theorem rec_lin (g : (plus r h).Iter X → (plus r' h').Iter Y) : (∀ D, Ax D → ∀ x, CopY r h D x → CopY r' h' D (g ∘ x)) ↔
    ∃ σ : X → Y, StrictMono σ ∧ ∀ p, g p = shf r h r' h' σ p := by
  constructor
  swap
  · rintro ⟨σ, hσ, e⟩ D _ x hx
    rw [show g ∘ x = shf r h r' h' σ ∘ x from funext fun a => e _]; exact (shf_copy r h r' h' hσ D x).mpr hx
  intro H
  -- relations are kept
  have keep {k : ℕ} (R : Rl k) (x : Fin k → (plus r h).Iter X) (t : MainMeasShe.rel r h R x) : MainMeasShe.rel r' h' R (g ∘ x) := by
    obtain ⟨D, A, y, s, hy, rfl⟩ := cov_lin r h x
    have e1 := (copy_fs r h A.1.canon A.1 hy)
    have e2 := (copy_fs r' h' A.1.canon A.1 (H D A y hy))
    have E := e1.2.trans e2.2.symm
    have G (Q : Fs D.1 → Prop) : Q (fsT r h y) ↔ Q (fsT r' h' (g ∘ y)) := iff_of_eq (congrArg Q E)
    cases R with
    | lt => exact e2.1 (e1.1.lt_iff_lt.mp t)
    | sum => exact (G fun R => R.S (s 0) (s 1) (s 2)).mp t
    | closed => exact (G fun R => R.C (s 0)).mp t
    | one => exact (G fun R => R.O (s 0)).mp t
    | ind => exact (G fun R => R.I (s 0)).mp t
    | tim => exact (G fun R => R.T (s 0) (s 1) (s 2)).mp t
    | mark => exact (G fun R => R.M (s 0)).mp t
    | next => exact (G fun R => R.X (s 0) (s 1)).mp t
  have mg : StrictMono g := fun p q l => keep .lt ![p, q] l
  have g1 : g (o1 r h) = o1 r' h' := keep .one ![o1 r h] rfl
  have sd (i : X) : ∃ j : Y, g (pt r h [(some i, [])]) = pt r' h' [(some j, [])] := by
    rcases seed_of r' h' (keep .closed ![pt r h [(some i, [])]] (closed_base r h _)) (keep .ind ![pt r h [(some i, [])]] (ind_pt r h _)) with e | H
    · exact absurd (mg.injective ((show g (pt r h [(some i, [])]) = _ from e).trans g1.symm)) (one_seed r h i).ne'
    · exact H
  choose σ hσ using sd
  have mσ : StrictMono σ := fun i j l => by rw [← seed_lt r' h', ← hσ, ← hσ]; exact mg ((seed_lt r h).mpr l)
  have gq (v : ℕ) : g (qp r h v) = qp r' h' v := by
    induction v with
    | zero => exact g1
    | succ v ih =>
      obtain ⟨v', e1, e2⟩ := keep .next ![qp r h v, qp r h (v+1)] ⟨v, rfl, rfl⟩
      have e1 : g (qp r h v) = qp r' h' v' := e1
      rw [ih] at e1
      have := (qp_strict r' h').injective e1; subst this; exact e2
  refine ⟨σ, mσ, fun p => ?_⟩
  obtain ⟨D, A, y, s, hy, e⟩ := cov_lin r h ![p]
  have e0 : p = y (s 0) := congrFun e 0
  have E := (copy_fs r h A.1.canon A.1 hy).2
  have := eq_all r' h' A.2.choose_spec.choose_spec (copy_fs r' h' A.1.canon A.1 (H D A y hy)).2
    (copy_fs r' h' A.1.canon A.1 ((shf_copy r h r' h' mσ D y).mpr hy)).2 (fun q sq => by
      obtain ⟨i, ei⟩ := seeds_of r h A.2.choose_spec.choose_spec E sq
      simp only [Function.comp]
      rw [ei, hσ, shf_seed r h r' h' mσ]) fun q mq => by
      obtain ⟨t, et⟩ : Mark r h (y q) := (iff_of_eq (congrArg (fun R : Fs D.1 => R.M q) E)).mpr mq
      simp only [Function.comp]
      rw [et]
      exact (gq (t+1)).trans (shf_pt r h r' h' mσ [((none, [t]) : Nm X)]).symm
  rw [e0]; exact congrFun this (s 0)

end

end LogicUnity.CrossRepo.MainMeasStr
