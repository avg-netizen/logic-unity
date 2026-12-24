import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdCard

/-!
# When Łoś's theorem holds at a cardinal, and the exact conditions

M = (L_δ[V], ∈, V).

`cofK_next`: a nondecreasing unbounded function κ → δ is definable over M iff its graph is an element of L_{δ+1}[V], for some such function. `next_iff`: so **for a cardinal δ > κ
Łoś's theorem holds for all formulas iff L_{δ+1}[V] has no nondecreasing unbounded function κ → δ.** `reg_los`: it holds if no level L_E[V] has one, for example if δ is
regular in L[V].

`otp_iff`: let D ⊆ δ be unbounded and definable over M, with the increasing enumeration h : τ → D, τ < δ. Then such a function κ → δ exists iff M has a nondecreasing
unbounded function κ → τ. `type_iff`: this is the case for **the cardinals of L_δ[V] above β₀, if their order type is some τ < δ.**

`low_type`: if τ < κ, Łoś's theorem holds for all formulas.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section Hold
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

variable (c A) in
/-- The element G is the graph of a nondecreasing unbounded function κ → δ. -/
def Cof (G : ZFSet.{u}) : Prop := ∃ h : Iio c → Ordinal.{u}, (∀ x, h x < typeLT A) ∧ Monotone h ∧ (∀ b < typeLT A, ∃ x, b ≤ h x) ∧
  ∀ z, z ∈ G ↔ ∃ x, z = ZFSet.pair (place x.1).toZFSet (h x).toZFSet

include hE in
/-- **Definable over L_δ[V] means: in L_{δ+1}[V].** -/
theorem cofK_next : CofK c V ↔ ∃ G ∈ Lev V (Order.succ (typeLT A)), Cof A c G := by
  have t := lev_transitive (V := V) (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  have ordM {o : Ordinal.{u}} (h : o < typeLT A) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr h
  constructor
  · rintro ⟨h, h1, h2, h3, d⟩
    obtain ⟨G, hG, kG⟩ := Dl.cut (V := V) (a := typeLT A) (Q := fun z => ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (h x).toZFSet) (by
      refine (Df.exN (n := 1) (k := 2) (R := fun w : Fin 3 → Lev V (typeLT A) => (w 0).1 = ZFSet.pair (w 1).1 (w 2).1 ∧
        ∃ x : Iio c, (w 1).1 = (place x.1).toZFSet ∧ (w 2).1 = (h x).toZFSet) ((Dl.pair t _ _ _).and (d.rename ![(1 : Fin 3), 2]))).congr fun v => ?_
      constructor
      · rintro ⟨x, e⟩
        exact ⟨![⟨_, ordM (typein_lt_type (α := A) (· < ·) x.1)⟩, ⟨_, ordM (h1 x)⟩], e, x, rfl, rfl⟩
      · rintro ⟨w, e, x, e1, e2⟩
        exact ⟨x, e.trans (congrArg₂ _ e1 e2)⟩)
    exact ⟨G, hG, h, h1, h2, h3, fun z => (kG z).trans (and_iff_right_of_imp fun ⟨x, e⟩ => e ▸ pair_lim LE (ordM (typein_lt_type (α := A) (· < ·) x.1)) (ordM (h1 x)))⟩
  · rintro ⟨G, hG, h, h1, h2, h3, kG⟩
    refine ⟨h, h1, h2, h3, ?_⟩
    rw [lev_succ] at hG
    obtain ⟨n, φ, p, e⟩ := hG
    have dG : DM A V 1 fun v => (v 0).1 ∈ G := by
      refine ((Df.fixN (n := 1) (k := n) (R := fun w : Fin (1+n) → Lev V (typeLT A) => In' V (Lev V (typeLT A)) φ (w ∘ (Fin.snoc (Fin.natAdd 1) (Fin.castAdd n 0) : Fin (n+1) → Fin (1+n))))
        ((Dl.form φ).rename _) p)).congr fun v => ?_
      have : (Fin.append v p ∘ (Fin.snoc (Fin.natAdd 1) (Fin.castAdd n 0) : Fin (n+1) → Fin (1+n))) = (Fin.snoc p (v 0) : Fin (n+1) → _) := by
        funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [this, e]
      exact ⟨fun ⟨_, k⟩ => k, fun k => ⟨(v 0).2, k⟩⟩
    refine (Df.ex (Q := fun (v : Fin 2 → Lev V (typeLT A)) (z : Lev V (typeLT A)) => z.1 = ZFSet.pair (v 0).1 (v 1).1 ∧ z.1 ∈ G)
      ((Dl.pair t (2 : Fin 3) 0 1).and (dG.rename ![(2 : Fin 3)]))).congr fun v => ?_
    constructor
    · rintro ⟨x, e1, e2⟩
      exact ⟨⟨_, pair_lim LE (v 0).2 (v 1).2⟩, rfl, (kG _).mpr ⟨x, congrArg₂ ZFSet.pair e1 e2⟩⟩
    · rintro ⟨z, e1, e2⟩
      obtain ⟨x, e3⟩ := (kG _).mp e2
      exact ⟨x, ZFSet.pair_injective (e1.symm.trans e3)⟩

/-- **The exact condition in terms of L_{δ+1}[V]**, for a cardinal δ > κ. -/
theorem next_iff {μ : Cardinal.{u}} (h : ℵ₀ < μ) (e : typeLT A = μ.ord) (I : Type u) [LinearOrder I] [Nonempty I] :
    (LosAll hE H I ↔ ¬ ∃ G ∈ Lev V (Order.succ (typeLT A)), Cof A c G) ∧ (CstElem hE H I ↔ ¬ ∃ G ∈ Lev V (Order.succ (typeLT A)), Cof A c G) := by
  rw [← cofK_next hE]
  have := cst_elem_iff hE H (card_acc hE H h e) I
  exact ⟨this.2, this.1⟩

/-- **If no L_E[V] has a nondecreasing unbounded function κ → δ**, then Łoś's theorem holds for all formulas at the cardinal δ, and M → M_I is elementary. -/
theorem reg_los {μ : Cardinal.{u}} (h : ℵ₀ < μ) (e : typeLT A = μ.ord) (reg : ∀ E, ∀ G ∈ Lev V E, ¬ Cof A c G) (I : Type u) [LinearOrder I] :
    LosAll hE H I ∧ CstElem hE H I := by
  have no : ¬ CofK c V := fun k => by obtain ⟨G, hG, k⟩ := (cofK_next hE).mp k; exact reg _ G hG k
  have U := acc_unif hE H (card_acc hE H h e) no I
  exact ⟨(los_all_iff hE H).mpr U, fun _ φ x => cst_elem hE H U φ x⟩

/-! ### Sets of another order type -/

variable {D : Set Ordinal.{u}} {t : A} {h : Iio t → Ordinal.{u}}

variable (c V) in
/-- M has a nondecreasing unbounded function κ → τ, τ = place t. -/
def CofT (t : A) : Prop := ∃ k : Iio c → Iio t, Monotone k ∧ (∀ y, ∃ x, y ≤ k x) ∧
  ∃ G ∈ Lev V (typeLT A), ∀ z, z ∈ G ↔ ∃ x, z = ZFSet.pair (place x.1).toZFSet (place (k x).1).toZFSet

include hE in
/-- **The exact condition for a definable set D of order type τ < δ.** -/
theorem otp_iff (acc : Acc V (typeLT A)) (mh : StrictMono h) (rh : range h = D) (hD : DS A V D) (lh : ∀ x, h x < typeLT A) (ub : ∀ b < typeLT A, ∃ x, b ≤ h x) :
    CofK c V ↔ CofT c V t := by
  have tr := lev_transitive (V := V) (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  have ordM {o : Ordinal.{u}} (h : o < typeLT A) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr h
  have plM (x : A) : (place x).toZFSet ∈ Lev V (typeLT A) := ordM (typein_lt_type (α := A) (· < ·) x)
  have dh := dm_enum mh rh hE acc hD lh
  constructor
  · rintro ⟨g, g1, g2, g3, dg⟩
    choose k hk mk using fun x => (wellFounded_lt (α := Iio t)).has_min {y | g x ≤ h y} (ub _ (g1 x))
    have mk (x y) (l : g x ≤ h y) : k x ≤ y := not_lt.mp (mk x y l)
    refine ⟨k, fun x x' l => mk _ _ ((g2 l).trans (hk x')), fun y => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := g3 _ (lh y)
      exact ⟨x, mh.le_iff_le.mp (hx.trans (hk x))⟩
    have dk : DM A V 1 fun v => ∃ x : Iio c, (v 0).1 = ZFSet.pair (place x.1).toZFSet (place (k x).1).toZFSet := by
      refine (Df.exN (n := 1) (k := 4) (R := fun w : Fin 5 → Lev V (typeLT A) => (w 0).1 = ZFSet.pair (w 1).1 (w 2).1 ∧
        (∃ x : Iio c, (w 1).1 = (place x.1).toZFSet ∧ (w 3).1 = (g x).toZFSet) ∧ (∃ y : Iio t, (w 2).1 = (place y.1).toZFSet ∧ (w 4).1 = (h y).toZFSet) ∧
          ((w 3).1 ∈ (w 4).1 ∨ (w 3).1 = (w 4).1) ∧ ∀ q r : Lev V (typeLT A), q.1 ∈ (w 2).1 → (∃ y : Iio t, q.1 = (place y.1).toZFSet ∧ r.1 = (h y).toZFSet) → r.1 ∈ (w 3).1)
        ((Dl.pair tr _ _ _).and ((dg.rename ![(1 : Fin 5), 3]).and ((dh.rename ![(2 : Fin 5), 4]).and (((Dl.mem _ _).or (Dl.eq _ _)).and
          (Df.all (Q := fun (w : Fin 5 → Lev V (typeLT A)) (q : Lev V (typeLT A)) => ∀ r : Lev V (typeLT A), q.1 ∈ (w 2).1 → (∃ y : Iio t, q.1 = (place y.1).toZFSet ∧ r.1 = (h y).toZFSet) → r.1 ∈ (w 3).1)
            (Df.all (Q := fun (w : Fin 6 → Lev V (typeLT A)) (r : Lev V (typeLT A)) => (w 5).1 ∈ (w 2).1 → (∃ y : Iio t, (w 5).1 = (place y.1).toZFSet ∧ r.1 = (h y).toZFSet) → r.1 ∈ (w 3).1)
              ((Dl.mem (5 : Fin 7) 2).imp ((dh.rename ![(5 : Fin 7), 6]).imp (Dl.mem (6 : Fin 7) 3)))))))))).congr fun v => ?_
      constructor
      · rintro ⟨x, e⟩
        refine ⟨![⟨_, plM x.1⟩, ⟨_, plM (k x).1⟩, ⟨_, ordM (g1 x)⟩, ⟨_, ordM (lh (k x))⟩], e, ⟨x, rfl, rfl⟩, ⟨k x, rfl, rfl⟩,
          (hk x).lt_or_eq.imp (fun l => Ordinal.toZFSet_mem_toZFSet_iff.mpr l) fun l => congrArg Ordinal.toZFSet l, fun q r hq ⟨y, e1, e2⟩ => ?_⟩
        rw [e1] at hq
        have hq : (place y.1).toZFSet ∈ (place (k x).1).toZFSet := hq
        have l : y < k x := (place_lt (A := A)).mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hq)
        rw [e2]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (not_le.mp fun l' => not_le.mpr l (mk _ _ l'))
      · rintro ⟨w, e, ⟨x, e1, e2⟩, ⟨y, e3, e4⟩, l, m⟩
        have e1 : (w 0).1 = _ := e1
        have e2 : (w 2).1 = _ := e2
        have e3 : (w 1).1 = _ := e3
        have e4 : (w 3).1 = _ := e4
        have l : (w 2).1 ∈ (w 3).1 ∨ (w 2).1 = (w 3).1 := l
        rw [e2, e4] at l
        have l : g x ≤ h y := l.elim (fun l => (Ordinal.toZFSet_mem_toZFSet_iff.mp l).le) fun l => (Ordinal.toZFSet_injective l).le
        have ky : k x = y := by
          refine le_antisymm (mk _ _ l) (not_lt.mp fun l' => ?_)
          have m := m ⟨_, plM (k x).1⟩ ⟨_, ordM (lh (k x))⟩ (by change _ ∈ (w 1).1; rw [e3]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr l')) ⟨k x, rfl, rfl⟩
          have m : (h (k x)).toZFSet ∈ (w 2).1 := m
          rw [e2] at m
          exact not_lt.mpr (hk x) (Ordinal.toZFSet_mem_toZFSet_iff.mp m)
        exact ⟨x, by rw [ky, ← e1, ← e3]; exact e⟩
    obtain ⟨G, hG, kG⟩ := Dl.cut (Q := fun z => ∃ x : Iio c, z = ZFSet.pair (place x.1).toZFSet (place (k x).1).toZFSet) dk
    obtain ⟨d, h1, h2, h3⟩ := hE.lt_closed (max_lt (typein_lt_type (α := A) (· < ·) c) (typein_lt_type (α := A) (· < ·) t))
    have pr (x : Iio c) : ZFSet.pair (place x.1).toZFSet (place (k x).1).toZFSet ∈ Lev V d :=
      pair_lim h3.limit ((ord_mem _ _).mpr ((place_lt.mpr x.2).trans ((le_max_left _ _).trans_lt h1))) ((ord_mem _ _).mpr ((place_lt.mpr (k x).2).trans ((le_max_right _ _).trans_lt h1)))
    exact ⟨G, acc d h2 G hG fun z hz => by obtain ⟨-, x, rfl⟩ := (kG z).mp hz; exact pr x,
      fun z => (kG z).trans (and_iff_right_of_imp fun ⟨x, e⟩ => e ▸ lev_mono h2.le (pr x))⟩
  · rintro ⟨k, k1, k2, G, hG, kG⟩
    refine ⟨fun x => h (k x), fun x => lh _, fun x x' l => mh.monotone (k1 l), fun b hb => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := ub b hb
      obtain ⟨x, hx⟩ := k2 y
      exact ⟨x, hy.trans (mh.monotone hx)⟩
    refine (Df.ex (Q := fun (v : Fin 2 → Lev V (typeLT A)) (b : Lev V (typeLT A)) => ZFSet.pair (v 0).1 b.1 ∈ G ∧ ∃ y : Iio t, b.1 = (place y.1).toZFSet ∧ (v 1).1 = (h y).toZFSet)
      ((((Dl.at tr (Fin.last 3) 0 2).fix (⟨G, hG⟩ : Lev V (typeLT A))).congr fun v => Iff.rfl).and (dh.rename ![(2 : Fin 3), 1]))).congr fun v => ?_
    constructor
    · rintro ⟨x, e1, e2⟩
      exact ⟨⟨_, plM (k x).1⟩, (kG _).mpr ⟨x, by rw [e1]⟩, k x, rfl, e2⟩
    · rintro ⟨b, m, y, e1, e2⟩
      obtain ⟨x, e⟩ := (kG _).mp m
      obtain ⟨e3, e4⟩ := ZFSet.pair_injective e
      obtain rfl : y = k x := Subtype.ext (place_inj (Ordinal.toZFSet_injective (e1.symm.trans e4)))
      exact ⟨x, e3, e2⟩

include hE H in
/-- **A definable unbounded set of order type τ < κ** excludes a definable nondecreasing unbounded function κ → δ. -/
theorem low_type (acc : Acc V (typeLT A)) (mh : StrictMono h) (rh : range h = D) (hD : DS A V D) (lh : ∀ x, h x < typeLT A) (ub : ∀ b < typeLT A, ∃ x, b ≤ h x)
    (tc : t < c) : ¬ CofK c V := fun K => by
  obtain ⟨k, k1, k2, G, hG, kG⟩ := (otp_iff hE acc mh rh hD lh ub).mp K
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) m
  have LE := (hE.closed (pos_type c)).limit
  -- x ↦ k x is a function of the structure
  let f (s : Fin 1 → Iio c) : Iio c := ⟨(k (s 0)).1, (k (s 0)).2.trans tc⟩
  have hf : f ∈ M.fn 1 := by
    obtain ⟨d', hd'⟩ := (sfun_coord (n := 1) hV hE m 0).bounded hV hE
    obtain ⟨g, hg, kg⟩ := sfun_skolem hV hE m (F := ![fun s : Fin 1 → Iio c => (place (s 0).1).toZFSet, fun _ => G]) (Fin.forall_fin_two.mpr ⟨sfun_coord hV hE m 0, sfun_const hV hE m hG⟩) c
      (R := fun S x => S.Vl (x 1) (x 0) (x 2))
      (Bd.ex (Q := fun S x p => S.Pr p (x 0) (x 2)) ⟨1, fun _ _ => rfl⟩ (bd_pr ⟨3, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩))
    have val (s) : g s = (place (f s).1).toZFSet := by
      have : (ZV V).Vl G (place (s 0).1).toZFSet (g s) := kg s ⟨_, (ord_mem _ _).mpr (place_lt.mpr (f s).2), vlZ.mpr ((kG _).mpr ⟨s 0, rfl⟩)⟩
      obtain ⟨x, e⟩ := (kG _).mp (vlZ.mp this)
      obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
      obtain rfl : s 0 = x := Subtype.ext (place_inj (Ordinal.toZFSet_injective e1))
      exact e2
    obtain ⟨g', hg', kg'⟩ := num_ord hV hE hg
    have : (fun s => (f s).1) = g' := funext fun s => place_inj (Ordinal.toZFSet_injective ((val s).symm.trans (kg' s (by rw [val]; exact ZFSet.isOrdinal_toZFSet _))))
    change NumF c _ fun s => (f s).1
    rw [this]; exact hg'
  let J := ULift.{u} (Fin 1)
  obtain ⟨z, hz⟩ := low_const M (I := J) (f := fun s => f fun j => s ⟨j⟩) ⟨1, f, fun j => ⟨j⟩, hf, rfl⟩ (y := ⟨t, tc⟩) (ae_of_forall _ fun s => (k (s ⟨0⟩)).2)
  have big (x : Iio c) : (k x).1 ≤ z.1 := by
    have h2 : M.ae {s : J → Iio c | x < s ⟨0⟩} := M.ae_snoc (a := (Fin.elim0 : Fin 0 → J)) (fun k => k.elim0) (fun _ => Ioi x) (ae_of_forall _ fun _ => M.tail _)
    obtain ⟨s, s1, s2⟩ := M.ae_ne (AE.inter hz h2)
    have s1 : f (fun j => s ⟨j⟩) = z := s1
    rw [← s1]; exact k1 (show x ≤ s ⟨0⟩ from le_of_lt s2)
  have zt : z.1 < t := by
    obtain ⟨s, s1⟩ := M.ae_ne hz
    have s1 : f (fun j => s ⟨j⟩) = z := s1
    rw [← s1]; exact (k (s ⟨0⟩)).2
  obtain ⟨y, hy⟩ := ub _ (LE.succ_lt (lh ⟨z.1, zt⟩))
  obtain ⟨x, hx⟩ := k2 y
  exact absurd (Order.succ_le_iff.mp (hy.trans (mh.monotone (hx.trans (show k x ≤ ⟨z.1, zt⟩ from big x))))) (lt_irrefl _)

/-- **The exact condition for the cardinals of L_δ[V]**: δ > κ is a cardinal, and the cardinals of L_δ[V] above β₀ < δ have order type τ < δ and no bound below δ. Then Łoś's theorem
holds for all formulas iff L_δ[V] has no nondecreasing unbounded function κ → τ. -/
theorem type_iff {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) (e : typeLT A = μ.ord) {β₀ : Ordinal.{u}} (h₀ : β₀ < typeLT A) (mh : StrictMono h) (rh : range h = MCard A V β₀)
    (ub : ∀ b < typeLT A, ∃ x, b ≤ h x) (I : Type u) [LinearOrder I] [Nonempty I] : (LosAll hE H I ↔ ¬ CofT c V t) ∧ (CstElem hE H I ↔ ¬ CofT c V t) := by
  have acc := card_acc hE H hμ e
  rw [← otp_iff hE acc mh rh (ds_card h₀) (fun x => (rh ▸ mem_range_self x : h x ∈ MCard A V β₀).2.1) ub]
  have := cst_elem_iff hE H acc I
  exact ⟨this.2, this.1⟩

end Hold
end LogicUnity.CrossRepo.MainCoitPart
