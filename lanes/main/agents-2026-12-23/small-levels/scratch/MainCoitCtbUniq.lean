import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbDef
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbFull

/-!
# Two small levels

`SameTh`: (L_d[W], ∈, W, q) and (L_d'[W'], ∈, W', q') satisfy the same formulas. `ptw_into`: if each element of L_d[W] is definable from q, then there is an elementary map L_d[W] → L_d'[W'] with q ↦ q', and d ≤ d'.
`ptw_unique`: **if this holds for both, then d = d', W and W' agree on L_d[W] = L_d'[W'], and q = q'**: such a level is determined by its theory. `ptw_mem`: membership between two elements is a sentence of the theory.

`emap_part`: for J : L_d[W] → L_δ[V], J' : L_d'[W'] → L_δ[V] elementary, if the range of J is contained in that of J', then L_d[W] has an elementary map into L_d'[W'] and d ≤ d'; if the ranges are equal, the levels are.

`full_ptw`: **from a normal measure on all subsets of κ alone, there is exactly one level with the theory of (L_δ[U], ∈, U) in which each element is definable.** It is countable, has a normal measure and well-founded iterates.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

/-- The same formulas hold for q and q'. -/
def SameTh {m : ℕ} {W W' : Set ZFSet.{u}} {d d' : Ordinal.{u}} (q : Fin m → Lev W d) (q' : Fin m → Lev W' d') : Prop := ∀ φ : F m, In' W (Lev W d) φ q ↔ In' W' (Lev W' d') φ q'

section Two
variable {m : ℕ} {W W' : Set ZFSet.{u}} {d d' : Ordinal.{u}} {q : Fin m → Lev W d} {q' : Fin m → Lev W' d'} (hd : Order.IsSuccLimit d) (hd' : Order.IsSuccLimit d')

theorem SameTh.symm (h : SameTh q q') : SameTh q' q := fun φ => (h φ).symm

theorem EMap.sameTh {J : Lev W d → Lev W' d'} (h : EMap W d W' d' J) (e : ∀ i, J (q i) = q' i) : SameTh q q' := fun φ => by
  obtain rfl : (fun i => J (q i)) = q' := funext e
  exact h _ φ q

include hd hd' in
theorem SameTh.uf (h : SameTh q q') {Q : LvR.{u} m} (hQ : UF m Q) : Q W d q ↔ Q W' d' q' := by
  obtain ⟨φ, k⟩ := hQ
  exact (k W d hd q).trans ((h φ).trans (k W' d' hd' q').symm)

/-- "φ(q, ·) has exactly one solution." -/
theorem uf_one (φ : F (m+1)) : UF.{u} m fun V δ x => ∃ y, ∀ z, In' V (Lev V δ) φ (Fin.snoc x z : Fin (m+1) → Lev V δ) ↔ z = y := by
  refine UF.ex (Q := fun V δ x y => ∀ z, In' V (Lev V δ) φ (Fin.snoc x z : Fin (m+1) → Lev V δ) ↔ z = y) ?_
  refine UF.all (Q := fun V δ (x : Fin (m+1) → Lev V δ) z => In' V (Lev V δ) φ (Fin.snoc (Fin.init x) z : Fin (m+1) → Lev V δ) ↔ z = x (Fin.last m)) (UF.iff ?_ ?_)
  · refine ((UF.of φ).rename (Fin.snoc (fun i => i↟↟) (Fin.last (m+1)) : Fin (m+1) → Fin (m+2))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.init]
  · exact (UF.eq (Fin.last (m+1)) (Fin.last m)↟).congr fun V δ _ x => Subtype.ext_iff

include hd hd' in
/-- **The level with names is mapped into each level with the same theory.** -/
theorem ptw_into (P : Ptw W d q) (h : SameTh q q') : ∃ j : Lev W d → Lev W' d', EMap W d W' d' j ∧ (∀ i, j (q i) = q' i) ∧
    ∀ (x : Lev W d) (φ : F (m+1)), (∀ z, In' W (Lev W d) φ (Fin.snoc q z : Fin (m+1) → Lev W d) ↔ z = x) → ∀ z, In' W' (Lev W' d') φ (Fin.snoc q' z : Fin (m+1) → Lev W' d') ↔ z = j x := by
  choose φ hφ using P
  choose j hj using fun x => (h.uf hd hd' (uf_one (φ x))).mp ⟨x, hφ x⟩
  have el : EMap W d W' d' j := fun n ψ x => by
    have U : UF.{u} m fun V δ v => ∃ w : Fin n → Lev V δ, (∀ i, In' V (Lev V δ) (φ (x i)) (Fin.snoc v (w i) : Fin (m+1) → Lev V δ)) ∧ In' V (Lev V δ) ψ w := by
      refine (UF.exN (n := m) n (Q := fun V δ v => (∀ i, In' V (Lev V δ) (φ (x i)) (Fin.snoc (fun j => v (Fin.castAdd n j)) (v (Fin.natAdd m i)) : Fin (m+1) → Lev V δ)) ∧
        In' V (Lev V δ) ψ fun i => v (Fin.natAdd m i)) (UF.and (UF.fin fun i => ?_) ((UF.of ψ).rename _))).congr fun V δ _ v => ?_
      · refine ((UF.of (φ (x i))).rename (Fin.snoc (fun j => Fin.castAdd n j) (Fin.natAdd m i) : Fin (m+1) → Fin (m+n))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      · simp only [Fin.append_left, Fin.append_right]
    have one {W : Set ZFSet.{u}} {d : Ordinal.{u}} {q : Fin m → Lev W d} {y : Fin n → Lev W d} (hy : ∀ i z, In' W (Lev W d) (φ (x i)) (Fin.snoc q z : Fin (m+1) → Lev W d) ↔ z = y i) :
        (∃ w : Fin n → Lev W d, (∀ i, In' W (Lev W d) (φ (x i)) (Fin.snoc q (w i) : Fin (m+1) → Lev W d)) ∧ In' W (Lev W d) ψ w) ↔ In' W (Lev W d) ψ y :=
      ⟨fun ⟨w, h1, h2⟩ => by obtain rfl : w = y := funext fun i => (hy i _).mp (h1 i); exact h2, fun k => ⟨y, fun i => (hy i _).mpr rfl, k⟩⟩
    exact (one fun i => hφ (x i)).symm.trans ((h.uf hd hd' U).trans (one fun i => hj (x i)))
  have qq (i) : j (q i) = q' i := by
    have U : UF.{u} m fun V δ v => In' V (Lev V δ) (φ (q i)) (Fin.snoc v (v i) : Fin (m+1) → Lev V δ) := by
      refine ((UF.of (φ (q i))).rename (Fin.snoc id i : Fin (m+1) → Fin m)).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    exact ((hj _ _).mp ((h.uf hd hd' U).mp ((hφ (q i) _).mpr rfl))).symm
  refine ⟨j, el, qq, fun x χ hχ => ?_⟩
  obtain ⟨y, hy⟩ := (h.uf hd hd' (uf_one χ)).mp ⟨x, hχ⟩
  have e : j x = y := by
    refine (hy _).mp ?_
    have := (el _ χ _).mp ((hχ x).mpr rfl)
    refine Eq.mp (congrArg _ (funext fun i => ?_)) this
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [qq]
  exact e ▸ hy

include hd hd' in
/-- An elementary map does not make a level longer. -/
theorem EMap.le {j : Lev W d → Lev W' d'} (h : EMap W d W' d' j) : d ≤ d' := by
  have o (a : Iio d) : ∃ b : Iio d', (j ⟨a.1.toZFSet, (ord_mem _ _).mpr a.2⟩).1 = b.1.toZFSet := by
    have := (h.uf hd hd' (uf_ord (0 : Fin 1)) ![⟨a.1.toZFSet, (ord_mem _ _).mpr a.2⟩]).mp (ZFSet.isOrdinal_toZFSet a.1)
    obtain ⟨b, hb⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp this
    have hb : b.toZFSet = (j ⟨a.1.toZFSet, (ord_mem _ _).mpr a.2⟩).1 := hb
    exact ⟨⟨b, (ord_mem _ _).mp (hb ▸ (j _).2)⟩, hb.symm⟩
  choose f hf using o
  have mono (a b : Iio d) (l : a < b) : f a < f b := by
    have := (h.mem ⟨a.1.toZFSet, (ord_mem _ _).mpr a.2⟩ ⟨b.1.toZFSet, (ord_mem _ _).mpr b.2⟩).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    rw [hf, hf] at this
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp this
  have ge : ∀ a : Iio d, a.1 ≤ (f a).1 := fun a => by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
    by_contra k
    have k : (f a).1 < a.1 := not_le.mp k
    let b : Iio d := ⟨(f a).1, k.trans a.2⟩
    exact absurd (mono b a k) (not_lt.mpr (ih b k))
  exact not_lt.mp fun l => absurd (f ⟨d', l⟩).2 (not_lt.mpr (ge ⟨d', l⟩))

/-- An elementary map onto the other level: the two levels are the same, and the map is the identity. -/
theorem EMap.onto {j : Lev W d → Lev W' d'} (h : EMap W d W' d' j) (s : Function.Surjective j) :
    d = d' ∧ Lev W d = Lev W' d' ∧ (∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W') ∧ ∀ x, (j x).1 = x.1 := by
  let e : Str.Iso (levZ W d) (levZ W' d') := ⟨Equiv.ofBijective j ⟨h.inj, s⟩, fun x y => h.mem x y, fun x => h.big x⟩
  have id (x) : (j x).1 = x.1 := iso_id e x
  have eM : Lev W d = Lev W' d' := by
    ext y
    refine ⟨fun k => by have := (j ⟨y, k⟩).2; rwa [id] at this, fun k => ?_⟩
    obtain ⟨x, hx⟩ := s ⟨y, k⟩
    have := id x
    rw [hx] at this
    exact (show y = x.1 from this) ▸ x.2
  refine ⟨eq_of_forall_lt_iff fun o => ?_, eM, fun y hy => (h.big ⟨y, hy⟩).trans (by rw [id]), id⟩
  rw [← ord_mem (V := W), eM, ord_mem]

include hd hd' in
/-- **A level with names is determined by its theory.** -/
theorem ptw_unique (P : Ptw W d q) (P' : Ptw W' d' q') (h : SameTh q q') :
    d = d' ∧ Lev W d = Lev W' d' ∧ (∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W') ∧ ∀ i, (q i).1 = (q' i).1 := by
  obtain ⟨j, hj, qj, k⟩ := ptw_into hd hd' P h
  obtain ⟨h1, h2, h3, h4⟩ := hj.onto fun x' => by
    obtain ⟨φ, hφ⟩ := P' x'
    obtain ⟨x, hx⟩ := (h.uf hd hd' (uf_one φ)).mpr ⟨x', hφ⟩
    exact ⟨x, ((k x φ hx x').mp ((hφ x').mpr rfl)).symm⟩
  exact ⟨h1, h2, h3, fun i => (h4 (q i)).symm.trans (congrArg Subtype.val (qj i))⟩

include hd in
/-- **Membership, equality and W are read from the theory**: for x, y with the definitions φ, ψ, "x ∈ y" is the sentence ∃a ∃b (φ(a) ∧ ψ(b) ∧ a ∈ b). -/
theorem ptw_mem (φ ψ : F (m+1)) : ∃ σ : F m, ∀ x y : Lev W d, (∀ z, In' W (Lev W d) φ (Fin.snoc q z : Fin (m+1) → Lev W d) ↔ z = x) →
    (∀ z, In' W (Lev W d) ψ (Fin.snoc q z : Fin (m+1) → Lev W d) ↔ z = y) → (x.1 ∈ y.1 ↔ In' W (Lev W d) σ q) := by
  have U : UF.{u} m fun V δ v => ∃ a b : Lev V δ, In' V (Lev V δ) φ (Fin.snoc v a : Fin (m+1) → Lev V δ) ∧ In' V (Lev V δ) ψ (Fin.snoc v b : Fin (m+1) → Lev V δ) ∧ a.1 ∈ b.1 := by
    refine UF.ex (Q := fun V δ v a => ∃ b : Lev V δ, In' V (Lev V δ) φ (Fin.snoc v a : Fin (m+1) → Lev V δ) ∧ In' V (Lev V δ) ψ (Fin.snoc v b : Fin (m+1) → Lev V δ) ∧ a.1 ∈ b.1) ?_
    refine UF.ex (Q := fun V δ (v : Fin (m+1) → Lev V δ) b => In' V (Lev V δ) φ (Fin.snoc (Fin.init v) (v (Fin.last m)) : Fin (m+1) → Lev V δ) ∧ In' V (Lev V δ) ψ (Fin.snoc (Fin.init v) b : Fin (m+1) → Lev V δ) ∧ (v (Fin.last m)).1 ∈ b.1)
      (UF.and ?_ (UF.and ?_ (UF.mem (Fin.last m)↟ (Fin.last (m+1)))))
    · refine ((UF.of φ).rename (fun i => i↟ : Fin (m+1) → Fin (m+2))).congr fun V δ _ x => iff_of_eq (congrArg _ ?_)
      exact Fin.snoc_init_self (Fin.init x)
    · refine ((UF.of ψ).rename (Fin.snoc (fun i => i↟↟) (Fin.last (m+1)) : Fin (m+1) → Fin (m+2))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp [Fin.init]
  obtain ⟨σ, hσ⟩ := U
  refine ⟨σ, fun x y hx hy => Iff.trans ?_ (hσ W d hd q)⟩
  exact ⟨fun k => ⟨x, y, (hx x).mpr rfl, (hy y).mpr rfl, k⟩, fun ⟨a, b, h1, h2, k⟩ => by rw [← (hx a).mp h1, ← (hy b).mp h2]; exact k⟩

variable {V : Set ZFSet.{u}} {δ : Ordinal.{u}} {J : Lev W d → Lev V δ} {J' : Lev W' d' → Lev V δ}

/-- **Two parts of the same level, one contained in the other.** -/
theorem emap_part (h : EMap W d V δ J) (h' : EMap W' d' V δ J') (s : range J ⊆ range J') : ∃ j : Lev W d → Lev W' d', EMap W d W' d' j ∧ ∀ x, J' (j x) = J x := by
  choose j hj using fun x => s ⟨x, rfl⟩
  refine ⟨j, fun n φ x => (h n φ x).trans (Iff.trans (iff_of_eq (congrArg _ (funext fun i => (hj (x i)).symm))) (h' n φ _).symm), hj⟩

theorem emap_same (h : EMap W d V δ J) (h' : EMap W' d' V δ J') (s : range J = range J') : d = d' ∧ Lev W d = Lev W' d' ∧ ∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W' := by
  obtain ⟨j, k, hj⟩ := emap_part h h' s.le
  obtain ⟨h1, h2, h3, -⟩ := k.onto fun x' => by
    obtain ⟨x, hx⟩ := s.ge ⟨x', rfl⟩
    exact ⟨x, h'.inj ((hj x).trans hx)⟩
  exact ⟨h1, h2, h3⟩

end Two

/-! ### From a normal measure on all subsets -/

section Full
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (U : NormalMeasure (Iio c))

/-- **One level with names.** U is a normal measure on all subsets of κ, and the members of `fixC κ` are unbounded in δ. There is a countable level (L_d[W], ∈, W) with the theory of (L_δ[U], ∈, U), in which each element is the only
solution of a formula; W is normal on a κ' < d, d is ample, and the iterates along well-orders are well-founded. Each level at a limit with this theory and with names is the same, and each level at a limit with this theory has length ≥ d and an elementary map from it. -/
theorem full_ptw (l : LongC (place c) (typeLT A)) : ∃ (W : Set ZFSet.{u}) (κ' d : Ordinal.{u}), (Lev W d).Countable ∧ κ' < d ∧ Ample d ∧ NormalAt W κ' d ∧ W ⊆ Lev W d ∧ Ptw W d Fin.elim0 ∧
    SameTh (Fin.elim0 : Fin 0 → Lev W d) (Fin.elim0 : Fin 0 → Lev (ofZ U) (typeLT A)) ∧
    (∀ (A' : Type u) [LinearOrder A'] [WellFoundedLT A'] (c' : A') (hE' : Ample (typeLT A')) (H' : NormalAt W (place c') (typeLT A')), typeLT A' = d → place c' = κ' →
      ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], WellFounded (SIter.mem hE' H' I)) ∧
    ∀ (W' : Set ZFSet.{u}) (d' : Ordinal.{u}), Order.IsSuccLimit d' → SameTh (Fin.elim0 : Fin 0 → Lev W' d') (Fin.elim0 : Fin 0 → Lev (ofZ U) (typeLT A)) →
      (d ≤ d' ∧ ∃ j, EMap W d W' d' j) ∧ (Ptw W' d' Fin.elim0 → d = d' ∧ Lev W d = Lev W' d' ∧ ∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W') := by
  have hE := l.ample
  have H := normalAt_ofZ U (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨W, κ', d, J, q, h, -, -, Ld, cL, N, WL, ⟨kd, hk⟩, hq, P, -⟩ := exists_ptw hE (typein_lt_type _ c) H (Fin.elim0 : Fin 0 → _)
  obtain rfl : q = Fin.elim0 := Subsingleton.elim _ _
  have l' := h.long Ld LE H.sub kd hk l
  have T := h.sameTh (q := Fin.elim0) (q' := Fin.elim0) fun i => i.elim0
  refine ⟨W, κ', d, cL, kd, l'.ample, N, WL, P, T, fun A' _ _ c' hE' H' eA ec I _ _ => ?_, fun W' d' hd' T' => ⟨?_, fun P' => ?_⟩⟩
  · subst eA ec
    exact wf_down hE H hE' H' h (Subtype.ext hk) I (siter_wf_of_common hE H I fun S hS => by
      choose Y h1 _ h2 using hS
      obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable Y fun n => (mem_ofZ U (Y n)).mp (h2 n))
      exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩)
  · obtain ⟨j, hj, -⟩ := ptw_into Ld hd' P fun φ => (T φ).trans (T' φ).symm
    exact ⟨hj.le Ld hd', j, hj⟩
  · obtain ⟨h1, h2, h3, -⟩ := ptw_unique Ld hd' P P' fun φ => (T φ).trans (T' φ).symm
    exact ⟨h1, h2, h3⟩

end Full
end LogicUnity.CrossRepo.MainCoitPart
