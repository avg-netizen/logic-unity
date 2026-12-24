import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvSys
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvLift

/-!
# Systems with infinite exponents

The unknowns are now ordinals, and h acts as `bar h`: the identity from ω on.

* `solo_least`: a system with a solution has a least one, for every strictly increasing H on the ordinals.
* `solo_prog`: **for computable h a program decides whether there is a solution and finds the least one**, as a number c and a list v: the unknowns below c are the numbers v, the others are ω, ω+1, ….
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasMov

set_option autoImplicit false

universe u

/-- V solves the system, for the map H on exponents. -/
def SolO (H : Ordinal.{u} → Ordinal.{u}) (s : Sys) (V : ℕ → Ordinal.{u}) : Prop := (∀ i < s.1, ∀ j < s.1, i < j → V i < V j) ∧
  (∀ p ∈ s.2.1, p.1 < s.1 ∧ p.2 < s.1 ∧ H (V p.1) = V p.2) ∧
  (∀ p ∈ s.2.2.1, p.1 < s.1 ∧ V p.1 = (p.2 : Ordinal.{u})) ∧ ∀ p ∈ s.2.2.2, p.1 < s.1 ∧ (p.2 : Ordinal.{u}) ≤ H (V p.1)

section
variable {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) {s : Sys}
include hH

theorem solo_min {v w : ℕ → Ordinal.{u}} (a : SolO H s v) (b : SolO H s w) : SolO H s fun i => min (v i) (w i) := by
  have m (x y : Ordinal.{u}) : H (min x y) = min (H x) (H y) := hH.monotone.map_min
  refine ⟨fun i hi j hj l => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact min_lt_min (a.1 i hi j hj l) (b.1 i hi j hj l)
  · obtain ⟨h1, h2, h3⟩ := a.2.1 p hp
    exact ⟨h1, h2, by dsimp only; rw [m, h3, (b.2.1 p hp).2.2]⟩
  · obtain ⟨h1, h3⟩ := a.2.2.1 p hp
    exact ⟨h1, by dsimp only; rw [h3, (b.2.2.1 p hp).2, min_self]⟩
  · obtain ⟨h1, h3⟩ := a.2.2.2 p hp
    exact ⟨h1, by dsimp only; rw [m]; exact le_min h3 (b.2.2.2 p hp).2⟩

/-- **The least solution.** -/
theorem solo_least (ex : ∃ v, SolO H s v) : ∃ v, SolO H s v ∧ ∀ w, SolO H s w → ∀ i < s.1, v i ≤ w i := by
  have : ∀ k, ∃ v, SolO H s v ∧ ∀ w, SolO H s w → ∀ i < k, v i ≤ w i := by
    intro k
    induction k with
    | zero => obtain ⟨v, hv⟩ := ex; exact ⟨v, hv, fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      obtain ⟨v, hv, B⟩ := ih
      obtain ⟨_, ⟨u, hu, rfl⟩, low⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min {x | ∃ w, SolO H s w ∧ w k = x} ⟨_, v, hv, rfl⟩
      refine ⟨_, solo_min hH hv hu, fun w hw i hi => ?_⟩
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | l
      · exact (min_le_right _ _).trans (not_lt.mp (low _ ⟨w, hw, rfl⟩))
      · exact (min_le_left _ _).trans (B w hw i l)
  exact this s.1

end

/-- The unknowns from c on can be infinite. -/
def Cut (s : Sys) (c : ℕ) : Prop := c ≤ s.1 ∧ (∀ p ∈ s.2.1, p.1 < s.1 ∧ p.2 < s.1 ∧ (p.1 < c ↔ p.2 < c) ∧ (c ≤ p.1 → p.1 = p.2)) ∧ (∀ p ∈ s.2.2.1, p.1 < c) ∧
  ∀ p ∈ s.2.2.2, p.1 < s.1

/-- The system for the unknowns below c. -/
def low (s : Sys) (c : ℕ) : Sys := (c, s.2.1.filter (fun p => decide (p.1 < c)), s.2.2.1, s.2.2.2.filter fun p => decide (p.1 < c))

/-- The numbers v below c, then ω, ω+1, …. -/
noncomputable def join (c : ℕ) (v : ℕ → ℕ) (a : ℕ) : Ordinal.{u} := if a < c then (v a : Ordinal.{u}) else ω + ((a - c : ℕ) : Ordinal.{u})

theorem join_big {c a : ℕ} (v : ℕ → ℕ) (h : c ≤ a) : ω ≤ join.{u} c v a := by rw [join, if_neg (not_lt.mpr h)]; exact le_self_add

section
variable {h : ℕ → ℕ} {s : Sys} {c : ℕ}

theorem join_sol {v : ℕ → ℕ} (hc : Cut s c) (hv : Sol h (low s c) v) : SolO (bar.{u} h) s (join c v) := by
  have sm {a : ℕ} (l : a < c) : join.{u} c v a = v a := if_pos l
  refine ⟨fun i hi j hj l => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rcases Nat.lt_or_ge j c with h2 | h2
    · rw [sm h2, sm (l.trans h2)]; exact Nat.cast_lt.mpr (hv.1 i (l.trans h2) j h2 l)
    · rcases Nat.lt_or_ge i c with h1 | h1
      · rw [sm h1]; exact (natCast_lt_omega0 _).trans_le (join_big v h2)
      · rw [join, join, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]
        exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (by omega))
  · obtain ⟨h1, h2, h3, h4⟩ := hc.2.1 p hp
    refine ⟨h1, h2, ?_⟩
    rcases Nat.lt_or_ge p.1 c with l | l
    · rw [sm l, sm (h3.mp l), bar_nat, (hv.2.1 p (List.mem_filter.mpr ⟨hp, decide_eq_true l⟩)).2.2]
    · rw [bar_big h (join_big v l), h4 l]
  · have l := hc.2.2.1 p hp
    exact ⟨l.trans_le hc.1, by rw [sm l, (hv.2.2.1 p hp).2]⟩
  · refine ⟨hc.2.2.2 p hp, ?_⟩
    rcases Nat.lt_or_ge p.1 c with l | l
    · rw [sm l, bar_nat]; exact Nat.cast_le.mpr (hv.2.2.2 p (List.mem_filter.mpr ⟨hp, decide_eq_true l⟩)).2
    · rw [bar_big h (join_big v l)]; exact (natCast_lt_omega0 _).le.trans (join_big v l)

/-- Every solution has a cut. -/
theorem cut_of_sol {V : ℕ → Ordinal.{u}} (hV : SolO (bar h) s V) : ∃ c, Cut s c ∧ (∃ v, Sol h (low s c) v ∧ ∀ a < c, V a = v a) ∧ ∀ a, c ≤ a → a < s.1 → ω ≤ V a := by
  classical
  have ex : ∃ c, c = s.1 ∨ (c < s.1 ∧ ω ≤ V c) := ⟨s.1, Or.inl rfl⟩
  set c := Nat.find ex with hc
  have cs : c ≤ s.1 := Nat.find_min' ex (Or.inl rfl)
  have lo (a : ℕ) (ha : a < c) : V a < ω := by
    have := Nat.find_min ex ha
    push Not at this
    exact this.2 (ha.trans_le cs)
  have hi (a : ℕ) (h1 : c ≤ a) (h2 : a < s.1) : ω ≤ V a := by
    rcases Nat.find_spec ex with e | ⟨l, w⟩
    · exact absurd (e.symm.trans_le h1) (not_le.mpr h2)
    · rcases h1.eq_or_lt with e | l'
      · rw [← e]; exact w
      · exact w.trans (hV.1 _ l _ h2 l').le
  have iff (a : ℕ) (ha : a < s.1) : a < c ↔ V a < ω := ⟨lo a, fun l => not_le.mp fun q => absurd (hi a q ha) (not_le.mpr l)⟩
  choose! v hv using fun a (ha : a < c) => lt_omega0.mp (lo a ha)
  refine ⟨c, ⟨cs, fun p hp => ?_, fun p hp => ?_, fun p hp => (hV.2.2.2 p hp).1⟩, ⟨v, ⟨fun i hi j hj l => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, hv⟩, hi⟩
  · obtain ⟨h1, h2, h3⟩ := hV.2.1 p hp
    refine ⟨h1, h2, ?_, fun l => ?_⟩
    · rw [iff _ h1, iff _ h2, ← h3]
      constructor
      · intro l
        obtain ⟨n, e⟩ := lt_omega0.mp l
        rw [e, bar_nat]; exact natCast_lt_omega0 _
      · intro l
        by_contra q
        rw [bar_big h (not_lt.mp q)] at l
        exact q l
    · rw [bar_big h (hi _ l h1)] at h3
      by_contra q
      rcases lt_or_gt_of_ne q with q | q
      · exact absurd h3 (hV.1 _ h1 _ h2 q).ne
      · exact absurd h3 (hV.1 _ h2 _ h1 q).ne'
  · obtain ⟨h1, h3⟩ := hV.2.2.1 p hp
    rw [iff _ h1, h3]; exact natCast_lt_omega0 _
  · have hi : i < c := hi
    have hj : j < c := hj
    have := hV.1 i (hi.trans_le cs) j (hj.trans_le cs) l
    rw [hv i hi, hv j hj] at this; exact Nat.cast_lt.mp this
  · obtain ⟨hp, l⟩ := List.mem_filter.mp hp
    have l : p.1 < c := of_decide_eq_true l
    obtain ⟨h1, h2, h3⟩ := hV.2.1 p hp
    have l2 : p.2 < c := by
      rw [iff _ h2, ← h3, hv _ l, bar_nat]; exact natCast_lt_omega0 _
    rw [hv _ l, hv _ l2, bar_nat] at h3
    exact ⟨l, l2, Nat.cast_injective h3⟩
  · obtain ⟨h1, h3⟩ := hV.2.2.1 p hp
    have l : p.1 < c := by rw [iff _ h1, h3]; exact natCast_lt_omega0 _
    rw [hv _ l] at h3
    exact ⟨l, Nat.cast_injective h3⟩
  · obtain ⟨hp, l⟩ := List.mem_filter.mp hp
    have l : p.1 < c := of_decide_eq_true l
    obtain ⟨h1, h3⟩ := hV.2.2.2 p hp
    rw [hv _ l, bar_nat] at h3
    exact ⟨l, Nat.cast_le.mp h3⟩

/-- **The solution with the largest cut is the least one.** -/
theorem join_least (hh : StrictMono h) {v : ℕ → ℕ} (hc : Cut s c) (hv : Sol h (low s c) v) (lv : ∀ w, Sol h (low s c) w → ∀ i < c, v i ≤ w i)
    (top : ∀ c', c < c' → Cut s c' → ¬ ∃ w, Sol h (low s c') w) {W : ℕ → Ordinal.{u}} (hW : SolO (bar h) s W) : ∀ i < s.1, join c v i ≤ W i := by
  obtain ⟨V, hV, least⟩ := solo_least (bar_strict hh) ⟨W, hW⟩
  obtain ⟨c', C, ⟨w, hw, e⟩, big⟩ := cut_of_sol hV
  have le : c' ≤ c := by by_contra q; exact top c' (not_le.mp q) C ⟨w, hw⟩
  have J := least _ (join_sol.{u} hc hv)
  have ec : c' = c := by
    by_contra q
    have q : c' < c := lt_of_le_of_ne le q
    have := (big c' le_rfl (q.trans_le hc.1)).trans (J c' (q.trans_le hc.1))
    rw [join, if_pos q] at this
    exact absurd this (not_le.mpr (natCast_lt_omega0 _))
  subst ec
  intro i hi
  refine le_trans ?_ (least W hW i hi)
  by_cases l : i < c'
  · rw [join, if_pos l, e i l]; exact Nat.cast_le.mpr (lv w hw i l)
  · rw [join, if_neg l]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp l)
    rw [Nat.add_sub_cancel_left]
    clear l
    induction k with
    | zero => simpa using big c' le_rfl (by simpa using hi)
    | succ k ih =>
      have := (ih (by omega)).trans_lt (hV.1 (c' + k) (by omega) (c' + (k+1)) hi (by omega))
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt this

end

/-- The test for one pair. -/
def CutP (R c a b : ℕ) : Prop := a < R ∧ b < R ∧ (a < c ↔ b < c) ∧ (c ≤ a → a = b)

theorem cutP_primrec {A : Type*} [Primcodable A] {R c a b : A → ℕ} (hR : Primrec R) (hc : Primrec c) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => CutP (R x) (c x) (a x) (b x) := by
  have h1 := pr_iff (pr_lt ha hc) (pr_lt hb hc)
  have h2 := pr_imp (pr_le hc ha) (pr_eq ha hb)
  exact (pr_lt ha hR).and ((pr_lt hb hR).and (h1.and h2))

theorem cut_primrec : PrimrecRel Cut := by
  have s : Primrec fun x : Sys × ℕ => x.1 := Primrec.fst
  have R : Primrec fun x : Sys × ℕ => x.1.1 := Primrec.fst.comp s
  have c : Primrec fun x : Sys × ℕ => x.2 := Primrec.snd
  have R' : Primrec fun y : (Sys × ℕ) × (ℕ × ℕ) => y.1.1.1 := R.comp Primrec.fst
  have c' : Primrec fun y : (Sys × ℕ) × (ℕ × ℕ) => y.1.2 := c.comp Primrec.fst
  have p1 : Primrec fun y : (Sys × ℕ) × (ℕ × ℕ) => y.2.1 := Primrec.fst.comp Primrec.snd
  have p2 : Primrec fun y : (Sys × ℕ) × (ℕ × ℕ) => y.2.2 := Primrec.snd.comp Primrec.snd
  have l1 : Primrec fun x : Sys × ℕ => x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp s)
  have l2 : Primrec fun x : Sys × ℕ => x.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp s))
  have l3 : Primrec fun x : Sys × ℕ => x.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp s))
  have a1 := pr_all (P := fun (x : Sys × ℕ) (p : ℕ × ℕ) => CutP x.1.1 x.2 p.1 p.2) l1 (cutP_primrec R' c' p1 p2)
  have a2 := pr_all (P := fun (x : Sys × ℕ) (p : ℕ × ℕ) => p.1 < x.2) l2 (pr_lt p1 c')
  have a3 := pr_all (P := fun (x : Sys × ℕ) (p : ℕ × ℕ) => p.1 < x.1.1) l3 (pr_lt p1 R')
  exact (pr_le c R).and (a1.and (a2.and a3))

theorem low_primrec : Primrec₂ low := by
  have R : PrimrecRel fun (p : ℕ × ℕ) (x : Sys × ℕ) => p.1 < x.2 := pr_lt (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  have s : Primrec fun x : Sys × ℕ => x.1 := Primrec.fst
  have f1 := R.listFilter.comp (Primrec.fst.comp (Primrec.snd.comp s)) Primrec.id
  have f2 := R.listFilter.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp s))) Primrec.id
  exact (Primrec.pair Primrec.snd (f1.pair ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp s))).pair f2))).of_eq fun x => rfl

/-- **The program.** -/
theorem solo_prog {h : ℕ → ℕ} (hh : StrictMono h) (ch : Computable h) (K : ℕ) : ∃ G : Sys → Option (ℕ × List ℕ), Computable G ∧ ∀ s, Low K s →
    ((∃ V : ℕ → Ordinal.{u}, SolO (bar h) s V) → ∃ r, G s = some r) ∧ ∀ r, G s = some r → SolO (bar.{u} h) s (join r.1 fun i => r.2.getD i 0) ∧
      ∀ W : ℕ → Ordinal.{u}, SolO (bar h) s W → ∀ i < s.1, join r.1 (fun i => r.2.getD i 0) i ≤ W i := by
  classical
  obtain ⟨F, cF, hF⟩ := sys_prog hh ch K
  -- one cut
  let T (s : Sys) (c : ℕ) : Option (ℕ × List ℕ) := bif decide (Cut s c) then (F (low s c)).map (fun l => (c, l)) else none
  have cT : Computable₂ T := by
    refine Computable.cond (cut_primrec.decide.to_comp) ?_ (Computable.const none)
    exact Computable.option_map (cF.comp low_primrec.to_comp) ((Computable.snd.comp Computable.fst).pair Computable.snd).to₂
  -- the largest one
  let B (s : Sys) (k : ℕ) : Option (ℕ × List ℕ) := Nat.rec (T s 0) (fun k r => Option.casesOn (T s (k+1)) r some) k
  have cB : Computable fun s => B s s.1 := by
    refine Computable.nat_rec (f := fun s : Sys => s.1) (g := fun s => T s 0) (h := fun s (p : ℕ × Option (ℕ × List ℕ)) => Option.casesOn (T s (p.1+1)) p.2 some)
      Computable.fst (cT.comp Computable.id (Computable.const 0)) ?_
    exact Computable.option_casesOn (cT.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd))) (Computable.snd.comp Computable.snd)
      (Computable.option_some.comp Computable.snd).to₂
  refine ⟨fun s => B s s.1, cB, fun s lo => ?_⟩
  have lo' (c : ℕ) : Low K (low s c) := ⟨lo.1, fun p hp => lo.2 p (List.mem_filter.mp hp).1⟩
  have hT (c : ℕ) : (Cut s c → (∃ v, Sol h (low s c) v) → ∃ r, T s c = some r) ∧ ∀ r, T s c = some r → r.1 = c ∧ Cut s c ∧ Sol h (low s c) (fun i => r.2.getD i 0) ∧
      ∀ w, Sol h (low s c) w → ∀ i < c, r.2.getD i 0 ≤ w i := by
    constructor
    · intro C ex
      obtain ⟨l, hl⟩ := (hF _ (lo' c)).1 ex
      exact ⟨(c, l), by simp only [T, C, decide_true, cond_true, hl]; rfl⟩
    · intro r hr
      by_cases C : Cut s c
      · simp only [T, C, decide_true, cond_true] at hr
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hr
        obtain ⟨h1, h2⟩ := (hF _ (lo' c)).2 l hl
        exact ⟨rfl, C, h1, h2⟩
      · simp [T, C] at hr
  have hB (k : ℕ) : (∀ c ≤ k, (∃ r, T s c = some r) → ∃ r, B s k = some r) ∧ ∀ r, B s k = some r → r.1 ≤ k ∧ T s r.1 = some r ∧ ∀ c, r.1 < c → c ≤ k → T s c = none := by
    induction k with
    | zero =>
      refine ⟨fun c hc e => by obtain rfl := Nat.le_zero.mp hc; exact e, fun r hr => ?_⟩
      have hr : T s 0 = some r := hr
      have e := ((hT 0).2 r hr).1
      exact ⟨e.le, by rw [e]; exact hr, fun c h1 h2 => by omega⟩
    | succ k ih =>
      have e : B s (k+1) = Option.casesOn (T s (k+1)) (B s k) some := rfl
      cases t : T s (k+1) with
      | none =>
        rw [t] at e
        have e : B s (k+1) = B s k := e
        rw [e]
        refine ⟨fun c hc ⟨r, hr⟩ => ?_, fun r hr => ?_⟩
        · rcases hc.eq_or_lt with rfl | l
          · rw [t] at hr; exact absurd hr (by simp)
          · exact ih.1 c (Nat.lt_succ_iff.mp l) ⟨r, hr⟩
        · obtain ⟨h1, h2, h3⟩ := ih.2 r hr
          refine ⟨h1.trans (Nat.le_succ k), h2, fun c l hc => ?_⟩
          rcases hc.eq_or_lt with rfl | l'
          exacts [t, h3 c l (Nat.lt_succ_iff.mp l')]
      | some r' =>
        rw [t] at e
        have e : B s (k+1) = some r' := e
        rw [e]
        refine ⟨fun _ _ _ => ⟨r', rfl⟩, fun r hr => ?_⟩
        obtain rfl := Option.some.inj hr
        have e' := ((hT (k+1)).2 r' t).1
        exact ⟨e'.le, by rw [e']; exact t, fun c h1 h2 => by omega⟩
  constructor
  · rintro ⟨V, hV⟩
    obtain ⟨c, C, ⟨v, hv, -⟩, -⟩ := cut_of_sol hV
    exact (hB s.1).1 c C.1 ((hT c).1 C ⟨v, hv⟩)
  · intro r hr
    obtain ⟨-, h2, h3⟩ := (hB s.1).2 r hr
    obtain ⟨-, C, sl, least⟩ := (hT r.1).2 r h2
    refine ⟨join_sol C sl, fun W hW => join_least hh C sl least (fun c' l C' ex => ?_) hW⟩
    obtain ⟨r', hr'⟩ := (hT c').1 C' ex
    rw [h3 c' l C'.1] at hr'; exact absurd hr' (by simp)

end LogicUnity.CrossRepo.MainBenchMrp
