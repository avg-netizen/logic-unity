import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyEnum

/-!
# Hulls of κ-many elements, listed inside L[V]

V = `fam U`, U a normal measure on all subsets of κ, m a long ordinal above κ. `hull U m p`: the elements of L_m[V] that are definable from κ, p and the elements of rank < κ.
* `hull_wit`: a formula with parameters in the hull that has a solution in L_m[V] has one in the hull.
* `hull_level`: if P is in the hull, all elements of P have rank < κ, and d is the least long ordinal with P ∈ L_d[V], then **all subsets of κ in L_d[V] are in the hull**.
* `hull_sol`: the hull by the truth relation T of L_m[V]: y is in it iff y is the only solution of a program c with a parameter o of rank < κ.
* `hull_list`: **the subsets of κ in the hull are the rows of one R ⊆ κ × κ in L[V].**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (fam Sp sp_elm dfS_sub)
open Dis Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

/-! ### Two definability lemmas with a constant -/

theorem Rel.Dl.atc {V S : Set ZFSet.{u}} (t : Trans' S) {F : ZFSet.{u}} (hF : F ∈ S) {n : ℕ} (i j : Fin n) : Dl V S n fun v => ZFSet.pair (v i).1 (v j).1 ∈ F :=
  ((Dl.at t (Fin.last n) i.castSucc j.castSucc).fix (⟨F, hF⟩ : S)).congr fun v => by simp

theorem Rel.Dl.pairc {V S : Set ZFSet.{u}} (t : Trans' S) {c : ZFSet.{u}} (hc : c ∈ S) {n : ℕ} (i j : Fin n) : Dl V S n fun v => (v i).1 = ZFSet.pair c (v j).1 :=
  ((Dl.pair t i.castSucc (Fin.last n) j.castSucc).fix (⟨c, hc⟩ : S)).congr fun v => by simp

namespace Mny

theorem left_of {S : Set ZFSet.{u}} (t : Trans' S) {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ S) : a ∈ S := by
  have h2 : ({a} : ZFSet.{u}) ∈ S := t _ h _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)
  exact t _ h2 _ (ZFSet.mem_singleton.mpr rfl)

/-- y is the only solution in M of the program c, with the parameters k, o, p; k is the pair (∅, κ). -/
def Sol (T M k p c o y : ZFSet.{u}) : Prop := y ∈ M ∧ ∀ x ∈ M, ZFSet.pair c (ZFSet.pair (ZFSet.pair (ZFSet.pair k o) p) x) ∈ T ↔ x = y

theorem dl_sol {V : Set ZFSet.{u}} {b : Ordinal.{u}} (L : Order.IsSuccLimit b) {T M k : ZFSet.{u}} (hT : T ∈ Lev V b) (hM : M ∈ Lev V b) (hk : k ∈ Lev V b) : Dl V (Lev V b) 4 fun v => Sol T M k (v 0).1 (v 1).1 (v 2).1 (v 3).1 := by
  have t := lev_transitive (V := V) b
  let S := Lev V b
  have h : Dl V S 5 fun v => ∃ u1 u2 u3 : S, u1.1 = ZFSet.pair k (v 2).1 ∧ u2.1 = ZFSet.pair u1.1 (v 0).1 ∧ u3.1 = ZFSet.pair u2.1 (v 4).1 ∧ ZFSet.pair (v 1).1 u3.1 ∈ T :=
    Df.ex (Q := fun (v : Fin 5 → S) (u1 : S) => ∃ u2 u3 : S, u1.1 = ZFSet.pair k (v 2).1 ∧ u2.1 = ZFSet.pair u1.1 (v 0).1 ∧ u3.1 = ZFSet.pair u2.1 (v 4).1 ∧ ZFSet.pair (v 1).1 u3.1 ∈ T)
      (Df.ex (Q := fun (v : Fin 6 → S) (u2 : S) => ∃ u3 : S, (v 5).1 = ZFSet.pair k (v 2).1 ∧ u2.1 = ZFSet.pair (v 5).1 (v 0).1 ∧ u3.1 = ZFSet.pair u2.1 (v 4).1 ∧ ZFSet.pair (v 1).1 u3.1 ∈ T)
        (Df.ex (Q := fun (v : Fin 7 → S) (u3 : S) => (v 5).1 = ZFSet.pair k (v 2).1 ∧ (v 6).1 = ZFSet.pair (v 5).1 (v 0).1 ∧ u3.1 = ZFSet.pair (v 6).1 (v 4).1 ∧ ZFSet.pair (v 1).1 u3.1 ∈ T)
          ((Dl.pairc t hk 5 2).and ((Dl.pair t 6 5 0).and ((Dl.pair t 7 6 4).and (Dl.atc t hT 1 7))))))
  refine ((Dl.memc hM 3).and (Df.all (Q := fun (v : Fin 4 → S) (x : S) => x.1 ∈ M → ((∃ u1 u2 u3 : S, u1.1 = ZFSet.pair k (v 2).1 ∧ u2.1 = ZFSet.pair u1.1 (v 0).1 ∧ u3.1 = ZFSet.pair u2.1 x.1 ∧ ZFSet.pair (v 1).1 u3.1 ∈ T) ↔ x.1 = (v 3).1))
    ((Dl.memc hM 4).imp ((h.congr fun v => Iff.rfl).iff (Dl.eq 4 3))))).congr fun v => ?_
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · refine Iff.trans ?_ (h x.1 hx)
    constructor
    · rintro ⟨u1, u2, u3, e1, e2, e3, m⟩; rwa [e3, e2, e1] at m
    · intro m
      exact ⟨⟨_, pair_lim L hk (v 2).2⟩, ⟨_, pair_lim L (pair_lim L hk (v 2).2) (v 0).2⟩, ⟨_, pair_lim L (pair_lim L (pair_lim L hk (v 2).2) (v 0).2) x.2⟩, rfl, rfl, rfl, m⟩
  · refine Iff.trans ?_ (h ⟨x, t _ hM _ hx⟩ hx)
    constructor
    · intro m
      have mx : x ∈ Lev V b := t _ hM _ hx
      exact ⟨⟨_, pair_lim L hk (v 2).2⟩, ⟨_, pair_lim L (pair_lim L hk (v 2).2) (v 0).2⟩, ⟨_, pair_lim L (pair_lim L (pair_lim L hk (v 2).2) (v 0).2) mx⟩, rfl, rfl, rfl, m⟩
    · rintro ⟨u1, u2, u3, e1, e2, e3, m⟩; rwa [e3, e2, e1] at m

theorem Sol.unique {T M k p c o y y' : ZFSet.{u}} (h : Sol T M k p c o y) (h' : Sol T M k p c o y') : y = y' := (h'.2 y h.1).mp ((h.2 y h.1).mpr rfl)

theorem snoc_val {S : Set ZFSet.{u}} (a b c z : S) : (fun i => ((Fin.snoc ![a, b, c] z : Fin 4 → S) i).1) = ![a.1, b.1, c.1, z.1] :=
  funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩⟩)

/-- The rank of a tuple. -/
theorem ztup_rank {o : Ordinal.{u}} (L : Order.IsSuccLimit o) : ∀ {n : ℕ} (w : Fin n → ZFSet.{u}), (∀ i, (w i).rank < o) → (ztup w).rank < o
  | 0, _, _ => by rw [ztup, ZFSet.rank_empty]; exact L.bot_lt
  | 1, _, h => h 0
  | n+2, w, h => pair_rank L (ztup_rank L (n := n+1) (Fin.init w) fun i => h i.castSucc) (h _)

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) (m : Ordinal.{u})

/-- **The hull** of p and the elements of rank < κ. -/
def hull (p : ZFSet.{u}) : Set ZFSet.{u} := Sp (Gs (fam U) (typeLT Ω) m p (typeLT Ω))

variable {m} (lm : LongC (typeLT Ω) m) (κm : typeLT Ω < m)
include lm κm

theorem hull_elm (p : ZFSet.{u}) : Elm (fam U) (Lev (fam U) m) (hull U m p) := sp_elm lm.ample κm (fam_normal U m) _

omit lm κm in
theorem hull_par {p : ZFSet.{u}} (hp : p ∈ Lev (fam U) m) : p ∈ hull U m p := Sp.self (y := ⟨p, hp⟩) (.inr (.inl rfl))

omit lm in
theorem hull_kap (p : ZFSet.{u}) : (typeLT Ω).toZFSet ∈ hull U m p := Sp.self (y := ⟨_, (ord_mem _ _).mpr κm⟩) (.inl rfl)

omit lm κm in
theorem hull_low {p x : ZFSet.{u}} (hx : x ∈ Lev (fam U) m) (r : x.rank < typeLT Ω) : x ∈ hull U m p := Sp.self (y := ⟨x, hx⟩) (.inr (.inr r))

omit lm in
theorem hull_ord {p : ZFSet.{u}} {a : Ordinal.{u}} (h : a ≤ typeLT Ω) : a.toZFSet ∈ hull U m p := by
  rcases h.lt_or_eq with h | rfl
  · exact hull_low U ((ord_mem _ _).mpr (h.trans κm)) (by rwa [Ordinal.rank_toZFSet])
  · exact hull_kap U κm p

/-- **Witnesses in the hull.** -/
theorem hull_wit {p : ZFSet.{u}} {n : ℕ} {Q : LvR.{u} (n+1)} (hQ : UF (n+1) Q) (v : Fin n → Lev (fam U) m) (hv : ∀ i, (v i).1 ∈ hull U m p) (ex : ∃ y, Q (fam U) m (Fin.snoc v y : Fin (n+1) → Lev (fam U) m)) :
    ∃ y : Lev (fam U) m, y.1 ∈ hull U m p ∧ Q (fam U) m (Fin.snoc v y : Fin (n+1) → Lev (fam U) m) := by
  have Lm := (lm.ample.closed (pos_of_gt κm)).limit
  obtain ⟨φ, hφ⟩ := hQ
  obtain ⟨s, E⟩ := hull_elm U lm κm p
  obtain ⟨y, hy⟩ := ex
  have h1 := (E n (ex' fun _ => φ) fun i => ⟨(v i).1, hv i⟩).mpr ((in_ex _ _).mpr ⟨y, (hφ _ _ Lm _).mp hy⟩)
  obtain ⟨z, hz⟩ := (in_ex _ _).mp h1
  refine ⟨⟨z.1, s z.2⟩, z.2, (hφ _ _ Lm _).mpr (Eq.mp (congrArg _ (funext fun i => ?_)) ((E _ φ _).mp hz))⟩
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- **Subsets of κ in the least level with P are in the hull**, if P is in the hull and has only elements of rank < κ. -/
theorem hull_level {p P : ZFSet.{u}} (hP : P ∈ hull U m p) (sub : ∀ z ∈ P, z.rank < typeLT Ω) {d : Ordinal.{u}} (lst : Lst (fam U) (typeLT Ω) d P) {y : ZFSet.{u}} (hy : y ∈ Lev (fam U) d) (yκ : y ⊆ (typeLT Ω).toZFSet) : y ∈ hull U m p := by
  have hV := (fam_normal U 0).sub
  have Lm := (lm.ample.closed (pos_of_gt κm)).limit
  have t := lev_transitive (V := fam U) m
  have E0 := hull_elm U lm κm p
  have h := E0.sub1 t
  have hκ : ∀ a ≤ typeLT Ω, a.toZFSet ∈ hull U m p := fun a ha => hull_ord U κm ha
  obtain ⟨d', dm, κd, Ld, main, i, hi, hlow, hfix⟩ := condensation h hV hκ lm.ample κm
  obtain ⟨sX, E⟩ := E0
  let J : Lev (fam U) d' → Lev (fam U) m := fun z => ⟨(i.e.symm z).1, sX (i.e.symm z).2⟩
  have eJ : EMap (fam U) d' (fam U) m J := fun n φ x => by
    refine Iff.trans ?_ (E n φ fun j => i.e.symm (x j))
    have := tr_equiv (E := fun a b : hull U m p => a.1 ∈ b.1) (P := fun a : hull U m p => a.1 ∈ fam U) (E' := fun a b : Lev (fam U) d' => a.1 ∈ b.1) (P' := fun a : Lev (fam U) d' => a.1 ∈ fam U) i.e i.mem i.big n φ
      fun j => i.e.symm (x j)
    refine Iff.trans (iff_of_eq (congrArg _ ?_)) this.symm
    funext j; exact (i.e.apply_symm_apply _).symm
  have Jκ : (J ⟨(typeLT Ω).toZFSet, (ord_mem _ _).mpr κd⟩).1 = (typeLT Ω).toZFSet := by
    have : i.e ⟨_, hκ _ le_rfl⟩ = ⟨(typeLT Ω).toZFSet, (ord_mem _ _).mpr κd⟩ := Subtype.ext (hlow ⟨_, hκ _ le_rfl⟩ fun _ h => h)
    change (i.e.symm _).1 = _
    rw [← this, Equiv.symm_apply_apply]
  have ld' := eJ.long Ld Lm hV κd Jκ lm
  -- P does not move
  have mP : P ∈ Lev (fam U) d' := by
    have e : (i.e ⟨P, hP⟩).1 = P := hfix {z | z = P ∨ z ∈ Lev (fam U) m ∧ z.rank < typeLT Ω} (by
      rintro z (rfl | ⟨hz, r⟩) w hw
      · exact .inr ⟨t _ (sX hP) _ hw, sub _ hw⟩
      · exact .inr ⟨t _ hz _ hw, (ZFSet.rank_lt_of_mem hw).trans r⟩) (by
      rintro z (rfl | ⟨hz, r⟩)
      · exact hP
      · exact hull_low U hz r) ⟨P, hP⟩ (.inl rfl)
    have := (i.e ⟨P, hP⟩).2
    rwa [e] at this
  have le : d ≤ d' := not_lt.mp fun l => lst.2 d' l ld' mP
  obtain ⟨x, hx, e⟩ := (main y).mp (lev_mono le hy)
  have := mos_low hκ hx (mos_sub h hκ hx (by rw [e]; exact yκ))
  rw [← e, this]; exact hx

/-- **The hull by the truth relation.** -/
theorem hull_sol {C T : ZFSet.{u}} (hT : Full (ZV (fam U)) (fun i => nu i) (lz (fam U) m) C T) {p : ZFSet.{u}} (hp : p ∈ Lev (fam U) m) {y : ZFSet.{u}} :
    y ∈ hull U m p ↔ ∃ c o, (c ∈ Lev (fam U) m ∧ c.rank < typeLT Ω) ∧ (o ∈ Lev (fam U) m ∧ o.rank < typeLT Ω) ∧ Sol T (lz (fam U) m) (ZFSet.pair ∅ (typeLT Ω).toZFSet) p c o y := by
  have Lm := (lm.ample.closed (pos_of_gt κm)).limit
  have Lκ := kap_lim U
  have g := goo_lz (V := fam U) Lm
  have κM : (typeLT Ω).toZFSet ∈ Lev (fam U) m := (ord_mem _ _).mpr κm
  have vt4 (a b c d : ZFSet.{u}) : vt ![a, b, c, d] = ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ a) b) c) d := rfl
  have fT := (Tru.full_iff g).mp hT
  have m0 : (∅ : ZFSet.{u}) ∈ Lev (fam U) m := by simpa using (ord_mem (V := fam U) m 0).mpr Lm.bot_lt
  constructor
  · rintro ⟨n, q, hq, hy, φ, hφ⟩
    classical
    -- the entries of rank < κ, in one tuple
    let w (i : Fin n) : Lev (fam U) m := if (q i).1.rank < typeLT Ω then q i else ⟨(0 : Ordinal.{u}).toZFSet, (ord_mem _ _).mpr Lm.bot_lt⟩
    have hw (i) : (w i).1.rank < typeLT Ω := by
      by_cases h : (q i).1.rank < typeLT Ω
      · simp only [w, if_pos h]; exact h
      · simp only [w, if_neg h, Ordinal.rank_toZFSet]; exact Lκ.bot_lt
    let o : Lev (fam U) m := ⟨ztup fun i => (w i).1, ztup_mem Lm fun i => (w i).2⟩
    -- which entry is meant
    let σ (i : Fin n) : Fin (4+n) := if (q i).1.rank < typeLT Ω then Fin.natAdd 4 i else if (q i).1 = (typeLT Ω).toZFSet then Fin.castAdd n 0 else Fin.castAdd n 2
    have Uf : UF.{u} 4 fun V δ v => ∃ z : Fin n → Lev V δ, (v 1).1 = ztup (fun i => (z i).1) ∧ In' V (Lev V δ) φ (Fin.snoc (fun i => (Fin.append v z : Fin (4+n) → Lev V δ) (σ i)) (v 3) : Fin (n+1) → Lev V δ) := by
      refine (UF.exN (n := 4) n (Q := fun V δ v => (v (Fin.castAdd n 1)).1 = ztup (fun i => (v (Fin.natAdd 4 i)).1) ∧ In' V (Lev V δ) φ (Fin.snoc (fun i => v (σ i)) (v (Fin.castAdd n 3)) : Fin (n+1) → Lev V δ))
        ((UF.tup _ _).and (((UF.of φ).rename (Fin.snoc σ (Fin.castAdd n 3) : Fin (n+1) → Fin (4+n))).congr fun V δ _ v => iff_of_eq (congrArg _ (funext fun i => ?_))))).congr fun V δ _ v => ?_
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Function.comp_apply, Fin.snoc_last]
        · simp only [Function.comp_apply, Fin.snoc_castSucc]
      · simp only [Fin.append_left, Fin.append_right]
    obtain ⟨χ, hχ⟩ := Uf
    obtain ⟨c, hc⟩ := Tru.truth_iff Lm hT χ
    have pick (i : Fin n) (x : Lev (fam U) m) : (Fin.append (![⟨_, κM⟩, o, ⟨p, hp⟩, x] : Fin 4 → Lev (fam U) m) w : Fin (4+n) → Lev (fam U) m) (σ i) = q i := by
      by_cases h : (q i).1.rank < typeLT Ω
      · simp only [σ, if_pos h, Fin.append_right, w]
      · by_cases h' : (q i).1 = (typeLT Ω).toZFSet
        · simp only [σ, if_neg h, if_pos h', Fin.append_left]; exact Subtype.ext h'.symm
        · simp only [σ, if_neg h, if_neg h', Fin.append_left]
          rcases hq i with k | k | k
          · exact absurd k h'
          · exact Subtype.ext k.symm
          · exact absurd k h
    refine ⟨gc c, o.1, ⟨(mem_lz _ _).mp (Tru.gc_mem g c), (gc_rank c).trans (om_kap U)⟩, ⟨o.2, ztup_rank Lκ _ hw⟩, (mem_lz _ _).mpr hy, fun x hx => ?_⟩
    let x' : Lev (fam U) m := ⟨x, (mem_lz _ _).mp hx⟩
    have h1 := hc ![⟨_, κM⟩, o, ⟨p, hp⟩, x']
    have h1 : In' (fam U) (Lev (fam U) m) χ ![⟨_, κM⟩, o, ⟨p, hp⟩, x'] ↔ ZFSet.pair (gc c) (vt ![(typeLT Ω).toZFSet, o.1, p, x]) ∈ T := h1.trans (iff_of_eq (by
      congr 2))
    rw [← vt4, ← h1, ← hχ _ _ Lm]
    have h2 := hφ x'
    constructor
    · rintro ⟨z, e, k⟩
      obtain rfl : w = z := funext fun i => Subtype.ext (congrFun (ztup_inj e) i)
      simp only [pick] at k
      exact congrArg Subtype.val (h2.mp k)
    · intro e
      refine ⟨w, rfl, ?_⟩
      simp only [pick]
      exact h2.mpr (Subtype.ext e)
  · rintro ⟨c, o, ⟨hc, rc⟩, ⟨ho, ro⟩, hy, h⟩
    obtain ⟨q, x0, -, e, -⟩ := (fT.2 _).mp ((h y hy).mpr rfl)
    obtain ⟨rfl, -⟩ := pair_iff.mp e
    have key (x) (hx : x ∈ Lev (fam U) m) : ev (fam U) (lz (fam U) m) q (vt ![(typeLT Ω).toZFSet, o, p, x]) ↔ x = y := by
      rw [← h x ((mem_lz _ _).mpr hx), fT.2]
      constructor
      · exact fun k => ⟨q, _, (mem_lz _ _).mpr (by exact pair_lim Lm (pair_lim Lm (pair_lim Lm (pair_lim Lm m0 κM) ho) hp) hx), rfl, k⟩
      · rintro ⟨q', x', -, e, k⟩
        obtain ⟨e1, e2⟩ := pair_iff.mp e
        obtain rfl := Tru.gc_inj e1
        rw [vt4, e2]; exact k
    obtain ⟨φ, hφ⟩ := uf_evv.{u} q 4
    refine ⟨3, ![⟨_, κM⟩, ⟨o, ho⟩, ⟨p, hp⟩], fun i => ?_, (mem_lz _ _).mp hy, φ, fun z => ?_⟩
    · fin_cases i
      · exact .inl rfl
      · exact .inr (.inr ro)
      · exact .inr (.inl rfl)
    · refine (hφ _ _ Lm _).symm.trans (Iff.trans (iff_of_eq ?_) ((key z.1 z.2).trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩))
      exact congrArg (fun w => ev (fam U) (lz (fam U) m) q (vt w)) (snoc_val _ _ _ _)

/-- **The subsets of κ in the hull are the rows of one relation on κ in L[V].** -/
theorem hull_list {p : ZFSet.{u}} (hp : p ∈ Lev (fam U) m) : ∃ E, ∃ R ∈ Lev (fam U) E, (∀ w ∈ R, ∃ a ∈ (typeLT Ω).toZFSet, ∃ z ∈ (typeLT Ω).toZFSet, w = ZFSet.pair a z) ∧ ∀ y ∈ hull U m p, y ⊆ (typeLT Ω).toZFSet → ∃ a < typeLT Ω, row R (typeLT Ω) a = y := by
  have Lm := (lm.ample.closed (pos_of_gt κm)).limit
  have Lκ := kap_lim U
  obtain ⟨C, -, T, hT, fT⟩ := Tru.truth_mem (V := fam U) Lm
  obtain ⟨E, s, hs, s1, s2⟩ := exists_enum U (pos_of_gt κm)
  obtain ⟨ν, ν0, -, h1, h2, h3, -⟩ := exists_big E (Order.succ (Order.succ m)) (typeLT Ω) 0
  have L : Order.IsSuccLimit ν.ord := isSuccLimit_ord ν0.le
  have t := lev_transitive (V := fam U) ν.ord
  have mκ : (typeLT Ω).toZFSet ∈ Lev (fam U) ν.ord := (ord_mem _ _).mpr h3
  have ms := lev_mono h1.le hs
  have mT := lev_mono h2.le hT
  have mM := lev_mono ((Order.lt_succ _).le.trans h2.le) (lz_mem (fam U) m)
  have up {x} (h : x ∈ Lev (fam U) m) : x ∈ Lev (fam U) ν.ord := lev_mono ((Order.lt_succ _).le.trans ((Order.lt_succ _).le.trans h2.le)) h
  have m0 : (∅ : ZFSet.{u}) ∈ Lev (fam U) ν.ord := by simpa using (ord_mem (V := fam U) ν.ord 0).mpr L.bot_lt
  have mk := pair_lim L m0 mκ
  set k := ZFSet.pair (∅ : ZFSet.{u}) (typeLT Ω).toZFSet with ek
  set M := lz (fam U) m with eM
  let S := Lev (fam U) ν.ord
  let B (a z : ZFSet.{u}) : Prop := ∃ b c o y : S, ZFSet.pair a b.1 ∈ fn s (typeLT Ω) ∧ b.1 = ZFSet.pair c.1 o.1 ∧ Sol T M k p c.1 o.1 y.1 ∧ z ∈ y.1
  have dB : Dl (fam U) S 2 fun v => B (v 0).1 (v 1).1 :=
    Df.ex (Q := fun (v : Fin 2 → S) (b : S) => ∃ c o y : S, ZFSet.pair (v 0).1 b.1 ∈ fn s (typeLT Ω) ∧ b.1 = ZFSet.pair c.1 o.1 ∧ Sol T M k p c.1 o.1 y.1 ∧ (v 1).1 ∈ y.1)
      (Df.ex (Q := fun (v : Fin 3 → S) (c : S) => ∃ o y : S, ZFSet.pair (v 0).1 (v 2).1 ∈ fn s (typeLT Ω) ∧ (v 2).1 = ZFSet.pair c.1 o.1 ∧ Sol T M k p c.1 o.1 y.1 ∧ (v 1).1 ∈ y.1)
        (Df.ex (Q := fun (v : Fin 4 → S) (o : S) => ∃ y : S, ZFSet.pair (v 0).1 (v 2).1 ∈ fn s (typeLT Ω) ∧ (v 2).1 = ZFSet.pair (v 3).1 o.1 ∧ Sol T M k p (v 3).1 o.1 y.1 ∧ (v 1).1 ∈ y.1)
          (Df.ex (Q := fun (v : Fin 5 → S) (y : S) => ZFSet.pair (v 0).1 (v 2).1 ∈ fn s (typeLT Ω) ∧ (v 2).1 = ZFSet.pair (v 3).1 (v 4).1 ∧ Sol T M k p (v 3).1 (v 4).1 y.1 ∧ (v 1).1 ∈ y.1)
            ((Dl.atc t ms 0 2).and ((Dl.pair t 2 3 4).and ((((((dl_sol L mT mM mk).rename (![6, 3, 4, 5] : Fin 4 → Fin 7)).fix (⟨p, up hp⟩ : S))).congr fun v => Iff.rfl).and (Dl.mem 1 5)))))))
  obtain ⟨R, hR, eR⟩ := Dl.cut (V := fam U) (a := ν.ord) (Q := fun w => ∃ a z : S, a.1 ∈ (typeLT Ω).toZFSet ∧ z.1 ∈ (typeLT Ω).toZFSet ∧ w = ZFSet.pair a.1 z.1 ∧ B a.1 z.1)
    (Df.ex (Q := fun (v : Fin 1 → S) (a : S) => ∃ z : S, a.1 ∈ (typeLT Ω).toZFSet ∧ z.1 ∈ (typeLT Ω).toZFSet ∧ (v 0).1 = ZFSet.pair a.1 z.1 ∧ B a.1 z.1)
      (Df.ex (Q := fun (v : Fin 2 → S) (z : S) => (v 1).1 ∈ (typeLT Ω).toZFSet ∧ z.1 ∈ (typeLT Ω).toZFSet ∧ (v 0).1 = ZFSet.pair (v 1).1 z.1 ∧ B (v 1).1 z.1)
        ((Dl.memc mκ 1).and ((Dl.memc mκ 2).and ((Dl.pair t 0 1 2).and (dB.rename ![1, 2]))))))
  refine ⟨_, R, hR, fun w hw => ?_, fun y hy yκ => ?_⟩
  · obtain ⟨-, a, z, h1, h2, h3, -⟩ := (eR w).mp hw; exact ⟨a.1, h1, z.1, h2, h3⟩
  · obtain ⟨c, o, ⟨hc, rc⟩, ⟨ho, ro⟩, hsol⟩ := (hull_sol U lm κm fT hp).mp hy
    obtain ⟨a, ha, ea⟩ := s2 _ (pair_lim Lm hc ho) (pair_rank Lκ rc ro)
    refine ⟨a, ha, ZFSet.ext fun z => ?_⟩
    rw [mem_row, eR]
    have am : a.toZFSet ∈ (typeLT Ω).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
    constructor
    · rintro ⟨hz, -, a', z', -, -, e, b, c', o', y', k1, k2, k3, k4⟩
      obtain ⟨e1, e2⟩ := pair_iff.mp e
      rw [← e1] at k1
      obtain ⟨j, -, e3⟩ := mem_fn.mp k1
      obtain ⟨e4, e5⟩ := pair_iff.mp e3
      rw [e5, ← Ordinal.toZFSet_injective e4, ea] at k2
      obtain ⟨e6, e7⟩ := pair_iff.mp k2
      rw [← e6, ← e7] at k3
      rw [hsol.unique k3, e2]; exact k4
    · intro hz
      have zκ := yκ hz
      exact ⟨zκ, pair_lim L (t _ mκ _ am) (t _ mκ _ zκ), ⟨_, t _ mκ _ am⟩, ⟨_, t _ mκ _ zκ⟩, am, zκ, rfl, ⟨_, up (s1 a).1⟩, ⟨_, up hc⟩, ⟨_, up ho⟩, ⟨_, up ((mem_lz _ _).mp hsol.1)⟩, mem_fn.mpr ⟨a, ha, rfl⟩, ea, hsol, hz⟩

end Main
end Mny
end LogicUnity.CrossRepo.MainCoitPart
