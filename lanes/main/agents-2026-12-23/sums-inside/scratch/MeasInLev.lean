import MeasInPat

/-!
# The level of the iterates with order, sums, indecomposable elements and points

`sumLevel hE H`: the worlds are all linear orders I; the points of the world I are the elements of the image of κ in M_I; the patterns are `SPat`; the
embeddings are the maps that come from increasing maps of the index orders.

1. `sum_occ`, `sum_occ_prog`: a pattern that occurs somewhere has a number m of points, and occurs along I iff I has m elements, **for every I**. One program
   decides occurrence from the pattern and the number of elements of I; it is the program for the iterates of ordinals with addition.
2. `sum_least`: all patterns that occur have least copies iff I is good (finite, or beginning with a copy of ω).
3. `sum_tests`, `sum_compare`: one program compares names for all good I, again that of the iterates of ordinals with addition.
4. `sum_agree`, `sum_agree_self`: all good I agree; a bad I does not even agree with itself.
-/

namespace LogicUnity.CrossRepo.MainMeasIn
open Set Ordinal Cardinal
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasExp (Fx Built Full Cop patx OccFin occ_infinite occFin_iff occ_primrec occFin_primrec)
open LogicUnity.CrossRepo.MainMeasPat (Ft Cd Dat)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainCoitPart.Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v b

section Level
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- x is a copy of the pattern D in M_I. -/
def SCop (I : Type u) [LinearOrder I] (D : SPat) (x : Fin D.1.1 → KI hE H I) : Prop := ACop (kiS hE H I) (KP hE H I) All (patx D.1) x

/-- **The level**: order, sums, indecomposable elements, points. -/
noncomputable def sumLevel : Level.{u+1, u+1} where
  Pat := SPat
  size D := D.1.1
  size_comp := (Primrec.fst.comp (Primrec.subtype_val (hp := ok_primrec))).to_comp
  World := Ix.{u}
  Pt w := KI hE H w.I
  Copy D w x := SCop hE H w.I D x
  Emb w w' g := ∃ (σ : w.I → w'.I) (h : StrictMono σ), g = kmap hE H h

/-! ### Embeddings keep copies -/

theorem kmap_cop {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) (D : SPat) (x : Fin D.1.1 → KI hE H I) :
    SCop hE H J D (kmap hE H hσ ∘ x) ↔ SCop hE H I D x := by
  refine and_congr (forall_congr' fun f => imp_congr_right fun hf => iff_congr ?_ Iff.rfl) (forall_congr' fun a => imp_congr_right fun _ => Iff.rfl)
  rcases f with ⟨(⟨a, b⟩ | ⟨a, b, d⟩ | a | a) | a | ⟨j, a, b⟩, s⟩
  · exact kmap_lt hE H hσ
  · change kadd hE H (kmap hE H hσ (x a)) (kmap hE H hσ (x b)) = kmap hE H hσ (x d) ↔ _
    rw [← kmap_add]; exact (kmap_mono hE H hσ).injective.eq_iff
  · exact kmap_point hE H hσ (x a)
  · exact Iff.rfl
  · exact kmap_ind hE H hσ (x a)
  · exact Iff.rfl

/-! ### The comparison worlds -/

/-- A regular uncountable cardinal. -/
noncomputable def th : Cardinal.{u} := Order.succ ℵ₀
theorem th_reg : (th.{u}).IsRegular := isRegular_succ le_rfl
theorem th_unc : ℵ₀ < th.{u} := Order.lt_succ _

theorem plus_fin {J : Type v} [LinearOrder J] [Finite J] {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (D : Dat) :
    OccFin (Nat.card J) D ↔ ∃ x : Fin D.1 → (plus r h).Iter J, Cop r h (patx D) x := by
  have := Fintype.ofFinite J
  let e : Fin (Nat.card J) ≃o J := Fintype.orderIsoFinOfCardEq J Nat.card_eq_fintype_card.symm
  refine (occFin_iff r h _ D).trans ⟨?_, ?_⟩
  · rintro ⟨x, H⟩
    choose L hL using fun a => all_named r h (x a)
    obtain rfl : (fun a => pt r h (L a)) = x := funext hL
    exact ⟨_, (cop_map r h r h e.strictMono L _).mpr H⟩
  · rintro ⟨x, H⟩
    choose L hL using fun a => all_named r h (x a)
    obtain rfl : (fun a => pt r h (L a)) = x := funext hL
    exact ⟨_, (cop_map r h r h e.symm.strictMono L _).mpr H⟩

/-! ### Occurrence -/

/-- **Part 1**: for a pattern with a copy in some system there is a number m such that it occurs along I iff I has at least m elements, for every linear
order I. If the pattern does not say of any variable that it is a point, then m = 0. -/
theorem sum_occ {D : SPat} {O₀ : Type (u+1)} [LinearOrder O₀] {S₀ : Sums O₀} {Q₀ G₀ : O₀ → Prop} {x₀ : Fin D.1.1 → O₀} (h₀ : ACop S₀ Q₀ G₀ (patx D.1) x₀) :
    ∃ m : ℕ, ((∀ a, (.base (.closed a), true) ∉ patx D.1) → m = 0) ∧ (∀ I : Ix.{u}, (sumLevel hE H).Occurs D I ↔ Has I.I m) ∧ ∀ (J : Type u) [LinearOrder J], MainBench.Good J →
      ((∃ y, ACop (plS th_reg.{u} th_unc.{u} J) (Closed th_reg.{u} th_unc.{u}) (Ne1 th_reg.{u} th_unc.{u} J) (patx D.1) y) ↔ Has J m) := by
  obtain ⟨m, N, -, k0, k⟩ := sys_least.{u} D.deco h₀
  refine ⟨m, k0, fun I => ⟨(k (ki_sys hE H I.I)).1, fun ⟨f, hf⟩ => ?_⟩, fun J _ g => ⟨(k (plus_sys th_reg.{u} th_unc.{u} J)).1, fun h => ⟨_, ((k (plus_sys th_reg.{u} th_unc.{u} J)).2 (.inl g) h).1⟩⟩⟩
  let F := ULift.{u} (Fin m)
  have g : MainBench.Good F := good_wo
  have h1 : Has F m := ⟨ULift.up, fun a b l => l⟩
  have hs : StrictMono fun x : F => f x.down := fun a b l => hf l
  exact ⟨_, (kmap_cop hE H hs D _).mpr ((k (ki_sys hE H F)).2 (.inl g) h1).1⟩

/-- **The program for occurrence**: N is the number of elements of I, `none` for infinitely many. -/
noncomputable def occS (q : Option ℕ × SPat) : Bool := by
  classical exact q.1.elim (decide (MainMeasExp.Occ (trP q.2).1)) fun N => decide (OccFin N (trP q.2).1)

theorem occS_comp : Computable occS := by
  classical
  have t : Primrec fun D : SPat => (trP D).1 := (Primrec.subtype_val (hp := MainMeasExp.isFull_primrec)).comp trP_primrec
  obtain ⟨_, h1⟩ := occ_primrec.comp t
  obtain ⟨_, h2⟩ := occFin_primrec.comp (Primrec.snd (α := Option ℕ × SPat) (β := ℕ)) (t.comp (Primrec.snd.comp Primrec.fst))
  have h1 := h1.comp (Primrec.snd (α := Option ℕ))
  refine ((Primrec.option_casesOn Primrec.fst h1 h2.to₂).to_comp).of_eq fun q => ?_
  obtain ⟨_ | N, D⟩ := q
  · simp only [occS, Option.elim_none]; congr
  · simp only [occS, Option.elim_some]; congr

theorem has_iff_num {I J : Type u} [LinearOrder I] [LinearOrder J] (e : numIx I = numIx J) (m : ℕ) : Has I m ↔ Has J m := by rw [has_num, has_num, e]

/-- **One program for occurrence**, for every I. -/
theorem sum_occ_prog : Computable occS ∧ ∀ (I : Ix.{u}) (D : SPat), occS (numIx I.I, D) = true ↔ (sumLevel hE H).Occurs D I := by
  refine ⟨occS_comp, fun I D => ?_⟩
  -- a well-order with as many elements
  have key (J : Type u) [LinearOrder J] (g : MainBench.Good J) (e : numIx I.I = numIx J) :
      (∃ x : Fin D.1.1 → (plus th_reg.{u} th_unc.{u}).Iter J, Cop th_reg.{u} th_unc.{u} (patx (trP D).1) x) ↔ (sumLevel hE H).Occurs D I := by
    refine (exists_congr fun x => cop_trP th_reg.{u} th_unc.{u} D x).trans ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨m, -, k1, k2⟩ := sum_occ hE H h.choose_spec
      exact (k1 I).mpr ((has_iff_num e m).mpr ((k2 J g).mp h))
    · obtain ⟨m, -, k1, k2⟩ := sum_occ hE H h.choose_spec
      exact (k2 J g).mpr ((has_iff_num e m).mp ((k1 I).mp h))
  by_cases f : Finite I.I
  · have e : numIx I.I = numIx (ULift.{u} (Fin (Nat.card I.I))) := by
      have k : Finite (ULift.{u} (Fin (Nat.card I.I))) := inferInstance
      rw [numIx, numIx, if_pos f, if_pos k, Nat.card_ulift, Nat.card_fin]
    have := (plus_fin (J := ULift.{u} (Fin (Nat.card I.I))) th_reg.{u} th_unc.{u} (trP D).1).trans (key _ good_wo e)
    rw [← this]
    simp only [occS, numIx, if_pos f, Option.elim_some, decide_eq_true_iff, Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin]
  · have e : numIx I.I = numIx (ULift.{u} ℕ) := by simp [numIx, f, not_finite_iff_infinite.mpr (inferInstance : Infinite (ULift.{u} ℕ))]
    rw [← (occ_infinite (J := ULift.{u} ℕ) th_reg.{u} th_unc.{u} (trP D).1).trans (key _ good_wo e)]
    simp only [occS, numIx, if_neg f, Option.elim_none, decide_eq_true_iff]

theorem sum_occ' (I : Ix.{u}) : (sumLevel hE H).Occ I :=
  computablePred_of ((sum_occ_prog hE H).1.comp ((Computable.const (numIx I.I)).pair .id)) fun p => (sum_occ_prog hE H).2 I p

/-! ### Least copies and comparison -/

/-- The least copy of a pattern along a good order, by names: for each variable a list of names (j, a); (0, a+1) is the value ω^a, and (j+1, a) is κ_j·ω^a for the
j-th point κ_j. The lists do not depend on I. -/
theorem sum_value {D : SPat} {I₀ : Ix.{u}} (h₀ : (sumLevel hE H).Occurs D I₀) : ∃ N : Fin D.1.1 → List (ℕ × ℕ), (∀ a, ∀ s ∈ N a, s ≠ (0, 0)) ∧
    ((∀ a, (.base (.closed a), true) ∉ patx D.1) → ∀ a, ∀ s ∈ N a, s.1 = 0) ∧
    ∀ I : Ix.{u}, (MainBench.Good I.I ∨ ∀ a, (.base (.closed a), true) ∉ patx D.1) → (sumLevel hE H).Occurs D I →
      (sumLevel hE H).LeastCopy D I (fun a => (kiS hE H I.I).isum ((N a).map (ki_sys hE H I.I).el)) ∧ ∀ a, ∀ s ∈ N a, Has I.I s.1 := by
  obtain ⟨m, N, a1, a0, a2⟩ := sys_least.{u} D.deco h₀.choose_spec
  refine ⟨N, fun a s hs => (a1 a s hs).1, fun h a s hs => Nat.le_zero.mp (a0 h ▸ (a1 a s hs).2), fun I g h => ?_⟩
  have hm := (a2 (ki_sys hE H I.I)).1 h
  exact ⟨(a2 (ki_sys hE H I.I)).2 (g.imp id a0) hm, fun a s hs => hm.mono (a1 a s hs).2⟩

/-- **Part 2**: exactly the good I. -/
theorem sum_least (I : Ix.{u}) : (sumLevel hE H).Least I ↔ MainBench.Good I.I := by
  constructor
  · intro h
    refine least_good (W := indW (kiS hE H I.I) (KP hE H I.I) All) (pt := kpW hE H I.I) (ki_sys hE H I.I).mono
      (fun x => (@decide_eq_true_iff _ (Classical.dec _)).trans ((ki_sys hE H I.I).pts x)) fun j => ?_
    rintro ⟨d, hd, cd⟩
    have pg (i : Fin (List.replicate (j+1) true).length) : (List.replicate (j+1) true).get i = true := by simp
    have len : (List.replicate (j+1) true).length = j+1 := List.length_replicate ..
    have il (i : Fin (List.replicate (j+1) true).length) : i.1 < j+1 := i.2.trans_eq len
    -- the pattern of j+1 points
    let D := typ (j+1) (fun a b => decide (a < b)) fun _ => true
    let S := kiS hE H I.I
    have mk (d : Fin (List.replicate (j+1) true).length → (indW (kiS hE H I.I) (KP hE H I.I) All).O) (hd : StrictMono d)
        (cd : ∀ i, (indW (kiS hE H I.I) (KP hE H I.I) All).col (d i) = true) :
        ∃ y : ℕ → KI hE H I.I, (∀ i : Fin (List.replicate (j+1) true).length, y i.1 = (d i).1) ∧ SCop hE H I.I D fun a => y a := by
      let e (i : ℕ) : KI hE H I.I := if hi : i < (List.replicate (j+1) true).length then (d ⟨i, hi⟩).1 else S.z
      let y (i : ℕ) : KI hE H I.I := if i < j+1 then e i else S.isum ((List.range (i - (j+1))).map e)
      have e1 (i : Fin (List.replicate (j+1) true).length) : e i.1 = (d i).1 := dif_pos i.2
      have y1 {i : ℕ} (hi : i < j+1) : y i = e i := if_pos hi
      have y2 (i : ℕ) : y (j+1+i) = S.isum ((List.range i).map e) := by
        have : ¬ j+1+i < j+1 := by omega
        simp only [y, if_neg this, Nat.add_sub_cancel_left]
      refine ⟨y, fun i => (y1 (il i)).trans (e1 i), (typ_cop y).mpr ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi k hk => ?_⟩⟩
      · have := y2 0; rw [add_zero] at this; rw [this]; exact S.add_z _
      · rw [y1 hi, e1 ⟨i, by omega⟩]
        exact ⟨(d _).2, iff_of_true ((@decide_eq_true_iff _ (Classical.dec _)).mp (cd _)) rfl⟩
      · rw [y1 hi, y2, add_assoc, y2, List.range_succ, List.map_append, S.isum_append, List.map_cons, List.map_nil, S.isum_one]
      · rw [y1 hi, y1 hk, e1 ⟨i, by omega⟩, e1 ⟨k, by omega⟩, decide_eq_true_iff]
        exact hd.lt_iff_lt (a := ⟨i, by omega⟩) (b := ⟨k, by omega⟩)
    obtain ⟨y, -, hy⟩ := mk d hd fun i => (cd i).trans (pg i)
    obtain ⟨z, hz, lz⟩ := h D ⟨_, hy⟩
    let z' (i : ℕ) : KI hE H I.I := if hi : i < 2*(j+1)+1 then z ⟨i, hi⟩ else S.z
    have ez (i : ℕ) (hi : i < 2*(j+1)+1) : z' i = z ⟨i, hi⟩ := dif_pos hi
    have hz' : SCop hE H I.I D fun a => z' a := by
      have : (fun a : Fin D.1.1 => z' a) = z := funext fun a => ez a.1 a.2
      rw [this]; exact hz
    obtain ⟨-, k2, -, k4⟩ := (typ_cop z').mp hz'
    refine ⟨fun i => ⟨z' i.1, (k2 i.1 (il i)).1⟩, ⟨fun a b l => (k4 a.1 (il a) b.1 (il b)).mpr (decide_eq_true l), fun i => ?_⟩, fun d' hd' i => ?_⟩
    · exact ((@decide_eq_true_iff _ (Classical.dec _)).mpr ((k2 i.1 (il i)).2.mpr rfl)).trans (pg i).symm
    · obtain ⟨y', f1, hy'⟩ := mk d' hd'.1 fun i => (hd'.2 i).trans (pg i)
      have hi : i.1 < 2*(j+1)+1 := by have := il i; omega
      have := lz _ hy' ⟨i.1, hi⟩
      change z' i.1 ≤ (d' i).1
      rw [ez i.1 hi, ← f1 i]; exact this
  · intro g D h
    obtain ⟨N, -, -, k⟩ := sum_value hE H h
    exact ⟨_, (k I (.inl g) h).1⟩

/-- **Part 3**: one program for all good I. -/
theorem sum_tests : ∃ t : (SPat × ℕ) × (SPat × ℕ) → Bool, Computable t ∧ ∀ I : Ix.{u}, MainBench.Good I.I → (sumLevel hE H).Tests t I := by
  obtain ⟨t, ct, ht⟩ := decomp_uniform.{u, u}
  have m : Computable fun p : SPat × ℕ => (trP p.1, p.2) := ((trP_primrec.comp Primrec.fst).pair Primrec.snd).to_comp
  refine ⟨fun q => t ((trP q.1.1, q.1.2), (trP q.2.1, q.2.2)), ct.comp ((m.comp .fst).pair (m.comp .snd)), fun I g D D' o o' => ?_⟩
  let w : Iterate.{u, u} := ⟨th, th_reg, th_unc, ULift.{u} ℕ⟩
  have tr (D : SPat) (x : Fin D.1.1 → (plus th_reg.{u} th_unc.{u}).Iter (ULift.{u} ℕ)) : decomp.Copy (trP D) w x ↔
      ACop (plS th_reg.{u} th_unc.{u} _) (Closed th_reg.{u} th_unc.{u}) (Ne1 th_reg.{u} th_unc.{u} _) (patx D.1) x := cop_trP th_reg.{u} th_unc.{u} D x
  have oc (D : SPat) (o : (sumLevel hE H).Occurs D I) : decomp.Occurs (trP D) w := by
    obtain ⟨m, -, -, k2⟩ := sum_occ hE H o.choose_spec
    obtain ⟨y, hy⟩ := (k2 (ULift.{u} ℕ) good_wo).mpr ⟨fun i => ⟨i.1⟩, fun a b l => l⟩
    exact ⟨y, (tr D y).mpr hy⟩
  have lc (D : SPat) {x} (h : decomp.LeastCopy (trP D) w x) : LCop (plS th_reg.{u} th_unc.{u} _) (Closed th_reg.{u} th_unc.{u}) (Ne1 th_reg.{u} th_unc.{u} _) (patx D.1) x :=
    ⟨(tr D x).mp h.1, fun y hy => h.2 y ((tr D y).mpr hy)⟩
  obtain ⟨c, d, hc, hd, k⟩ := ht w (trP D) (trP D') (oc D o) (oc D' o')
  obtain ⟨x, hx⟩ := (sum_least hE H I).mpr g D o
  obtain ⟨y, hy⟩ := (sum_least hE H I).mpr g D' o'
  exact ⟨x, y, hx, hy, fun i j => (k i j).trans (sys_agree (ki_sys hE H I.I) (plus_sys th_reg.{u} th_unc.{u} (ULift.{u} ℕ)) g good_wo D.deco D'.deco hx hy (lc D hc) (lc D' hd) i j).symm⟩

theorem sum_compare (I : Ix.{u}) : (sumLevel hE H).Compare I ↔ MainBench.Good I.I := by
  constructor
  · rintro ⟨t, -, h⟩
    refine (sum_least hE H I).mp fun p hp => ?_
    obtain ⟨c, -, hc, -⟩ := h p p hp hp
    exact ⟨c, hc⟩
  · obtain ⟨t, h1, h2⟩ := sum_tests hE H
    exact fun g => ⟨t, h1, h2 I g⟩

/-- **Part 4**: all good I and J agree. -/
theorem sum_agree (I J : Ix.{u}) (g : MainBench.Good I.I) (g' : MainBench.Good J.I) : (sumLevel hE H).Agree I J := by
  obtain ⟨t, -, h⟩ := sum_tests hE H
  exact agree_of_tests (h I g) (h J g')

theorem sum_agree_self (I : Ix.{u}) : (sumLevel hE H).Agree I I ↔ MainBench.Good I.I := by
  refine ⟨fun h => (sum_least hE H I).mp fun p hp => ?_, fun g => sum_agree hE H I I g g⟩
  obtain ⟨c, -, -, -, hc, -⟩ := h p p hp hp hp hp
  exact ⟨c, hc⟩
end Level
end LogicUnity.CrossRepo.MainMeasIn
#print axioms LogicUnity.CrossRepo.MainMeasIn.sum_occ_prog
#print axioms LogicUnity.CrossRepo.MainMeasIn.sum_compare
#print axioms LogicUnity.CrossRepo.MainMeasIn.sum_agree_self
