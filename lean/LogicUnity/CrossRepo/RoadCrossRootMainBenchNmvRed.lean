import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvInf

/-!
# Copies as solutions

A copy of a structure that starts at 0 is given by the exponents V 0 < V 1 < … of its steps (`copyz_iff`). The condition that the mover takes the place i to the place j is a finite system for these
exponents: `pair_iff` for one pair, `sys_iff` for a list of pairs, with `sysOf` primitive recursive (`sysOf_primrec`).
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos Down)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ plc_zero cast_strict lnorm lnorm_spec lnorm_primrec nl right_nl)

set_option autoImplicit false

universe u

/-- A number above all entries. -/
def top (e : List ℕ) : ℕ := e.foldr (fun a m => max (a+1) m) 0

theorem lt_top {a : ℕ} : ∀ {e : List ℕ}, a ∈ e → a < top e
  | [], h => absurd h List.not_mem_nil
  | b :: e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_left (a+1) (top e))
    · exact (lt_top h).trans_le (le_max_right (b+1) (top e))

theorem top_mem : ∀ {e : List ℕ}, e ≠ [] → ∃ a ∈ e, top e = a + 1
  | [], h => absurd rfl h
  | b :: e, _ => by
    change ∃ a ∈ b :: e, max (b+1) (top e) = a + 1
    rcases le_total (top e) (b+1) with l | l
    · exact ⟨b, by simp, max_eq_left l⟩
    · rcases eq_or_ne e [] with rfl | h
      · exact ⟨b, by simp, max_eq_left (Nat.zero_le _)⟩
      · obtain ⟨a, ha, q⟩ := top_mem h
        exact ⟨a, by simp [ha], (max_eq_right l).trans q⟩

theorem top_primrec : Primrec top :=
  Primrec.list_foldr (h := fun (_ : List ℕ) (p : ℕ × ℕ) => max (p.1 + 1) p.2) Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂

/-- Every number below is a rank. -/
theorem Rank.onto {D : Dat} {e : List ℕ} (r : Rank D e) {a : ℕ} (h : a < top e) : ∃ s < D.1 - 1, e.getD s 0 = a := by
  have ne : e ≠ [] := by rintro rfl; exact absurd h (Nat.not_lt_zero _)
  obtain ⟨m, hm, q⟩ := top_mem ne
  obtain ⟨t, ht, em⟩ := List.mem_iff_getElem.mp hm
  have key (k : ℕ) (hk : k ≤ m) : ∃ s < D.1 - 1, e.getD s 0 = m - k := by
    induction k with
    | zero => exact ⟨t, r.1 ▸ ht, by rw [List.getD_eq_getElem _ _ ht, em]; rfl⟩
    | succ k ih =>
      obtain ⟨s, hs, es⟩ := ih (by omega)
      rcases r.2.2 s hs with z | ⟨s', hs', e'⟩
      · omega
      · exact ⟨s', hs', by omega⟩
  obtain ⟨s, hs, es⟩ := key (m - a) (by omega)
  exact ⟨s, hs, by omega⟩

/-- **The copies that start at 0**, by the exponents of the steps. -/
theorem copyz_iff {α : Ordinal.{u}} {D : Dat} (g : Good D) {e : List ℕ} (r : Rank D e) (x : Fin D.1 → Iio α) :
    (Copy D x ∧ ∀ i : Fin D.1, i.val = 0 → (x i : Ordinal.{u}) = 0) ↔ ∃ V : ℕ → Ordinal.{u}, StrictMono V ∧ ∀ i : Fin D.1, (x i : Ordinal.{u}) = plc V e i.val := by
  constructor
  · rintro ⟨hx, z⟩
    obtain ⟨ε, S, K⟩ := (copy_iff g x).mp hx
    obtain ⟨V, hV, E⟩ := exists_exponents r K
    refine ⟨V, hV, ?_⟩
    rintro ⟨i, hi⟩
    induction i with
    | zero => rw [z _ rfl]; exact (plc_zero V e).symm
    | succ i ih =>
      have := S i hi
      rw [this, ih (by omega)]
      change _ = plc V e (i+1)
      rw [plc_succ V e (by rw [r.1]; omega), E i (by omega)]
  · rintro ⟨V, hV, E⟩
    refine ⟨(copy_iff g x).mpr ⟨fun s => V (e.getD s 0), fun i hi => ?_, fun s hs t ht => hV.le_iff_le.trans (r.2.1 s hs t ht)⟩, fun i hi => ?_⟩
    · rw [E, E]; exact plc_succ V e (by rw [r.1]; omega)
    · rw [E, hi]; exact plc_zero V e

/-! ### One pair -/

/-- The lengths fit: L' has at most the terms of c more than L. -/
def Ok (c L L' : List ℕ) : Prop := L.length ≤ L'.length ∧ L'.length ≤ L.length + c.length ∧ (L'.length < L.length + c.length → L ≠ [])

/-- The pairs, the values and the bounds. -/
def q1 (L L' : List ℕ) : List (ℕ × ℕ) := L.zip (L'.drop (L'.length - L.length))
@[inherit_doc q1] def q2 (c L L' : List ℕ) : List (ℕ × ℕ) := (L'.take (L'.length - L.length)).zip (c.take (L'.length - L.length))
@[inherit_doc q1] def q3 (c L L' : List ℕ) : List (ℕ × ℕ) := if L'.length - L.length < c.length then [(L.getD 0 0, c.getD (L'.length - L.length) 0 + 1)] else []

theorem zip_eq {A B C : Type*} (f : A → C) (g : B → C) : ∀ (l : List A) (l' : List B), l.map f = l'.map g ↔ l.length = l'.length ∧ ∀ p ∈ l.zip l', f p.1 = g p.2
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: l' => by
    simp only [List.map_cons, List.cons.injEq, zip_eq f g l l', List.length_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, Nat.add_right_cancel_iff]
    tauto

theorem dn_map {V : ℕ → Ordinal.{u}} (hV : Monotone V) {L : List ℕ} (h : Down nl L) : Dn (L.map V) := by
  rw [Dn, List.pairwise_map]
  exact h.imp fun {a b} q => hV (by simpa [nl] using q)

/-- **One pair of the mover, as a system for the exponents.** -/
theorem pair_iff {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) {V : ℕ → Ordinal.{u}} (hV : StrictMono V) (b l l' : List ℕ) :
    sm Nat.cast b + lift H (sm V l) = sm V l' ↔ Ok (lnorm b) (lnorm l) (lnorm l') ∧ (∀ p ∈ q1 (lnorm l) (lnorm l'), H (V p.1) = V p.2) ∧
      (∀ p ∈ q2 (lnorm b) (lnorm l) (lnorm l'), V p.1 = (p.2 : Ordinal.{u})) ∧ ∀ p ∈ q3 (lnorm b) (lnorm l) (lnorm l'), (p.2 : Ordinal.{u}) ≤ H (V p.1) := by
  have hc := lnorm_spec cast_strict.{u} b
  have hL := lnorm_spec hV l
  have hL' := lnorm_spec hV l'
  set c := lnorm b
  set L := lnorm l
  set L' := lnorm l'
  have t (W : ℕ → Ordinal.{u}) (l : List ℕ) : sm id (l.map W) = sm W l := by rw [sm_map]; rfl
  have e1 : sm Nat.cast b + lift H (sm V l) = sm id (c.map (Nat.cast : ℕ → Ordinal.{u})) + sm id (L.map (H ∘ V)) := by
    rw [← hc.1, ← hL.1, ← t V L, lift_sm hH, t Nat.cast c, sm_map, sm_map]; rfl
  rw [e1, ← hL'.1, ← t V L', sums_eq (dn_map (hH.comp hV).monotone hL.2) (dn_map cast_strict.monotone hc.2) (dn_map hV.monotone hL'.2)]
  have get (m : ℕ) (hm : m < c.length) : (c.map (Nat.cast : ℕ → Ordinal.{u})).getD m 0 = (c.getD m 0 : ℕ) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getD_eq_getElem _ _ hm, List.getElem_map]
  have hd (y : Ordinal.{u}) : (∃ a ∈ (L.map (H ∘ V)).head?, y < a) ↔ L ≠ [] ∧ y < H (V (L.getD 0 0)) := by
    cases L <;> simp
  have cs (n : ℕ) (y : Ordinal.{u}) : ((n + 1 : ℕ) : Ordinal.{u}) ≤ y ↔ (n : Ordinal.{u}) < y := by
    rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one, Order.succ_le_iff]
  constructor
  · rintro ⟨m, hm, E, K⟩
    have hm : m ≤ c.length := by simpa using hm
    have len : L'.length = m + L.length := by
      have := congrArg List.length E
      simpa [hm] using this
    have em : L'.length - L.length = m := by omega
    have E1 := congrArg (List.take m) E
    have E2 := congrArg (List.drop m) E
    rw [List.take_left' (by simp [hm]), ← List.map_take, ← List.map_take] at E1
    rw [List.drop_left' (by simp [hm]), ← List.map_drop] at E2
    refine ⟨⟨by omega, by omega, fun l => ?_⟩, ?_, ?_, ?_⟩
    · exact ((hd _).mp (K (by simp; omega))).1
    · rw [q1, em]; exact ((zip_eq (H ∘ V) V L (L'.drop m)).mp E2.symm).2
    · rw [q2, em]; exact ((zip_eq V Nat.cast (L'.take m) (c.take m)).mp E1).2
    · rw [q3, em]
      split_ifs with q
      · intro p hp
        obtain rfl := List.mem_singleton.mp hp
        have := ((hd _).mp (K (by simpa using q))).2
        rw [get m q] at this
        exact (cs _ _).mpr this
      · intro p hp; exact absurd hp List.not_mem_nil
  · rintro ⟨⟨o1, o2, o3⟩, h1, h2, h3⟩
    set m := L'.length - L.length with em
    have hm : m ≤ c.length := by omega
    refine ⟨m, by simpa using hm, ?_, fun q => ?_⟩
    · rw [← List.take_append_drop m (L'.map V)]
      congr 1
      · rw [← List.map_take, ← List.map_take]
        refine (zip_eq V Nat.cast (L'.take m) (c.take m)).mpr ⟨by simp; omega, h2⟩
      · rw [← List.map_drop]
        exact ((zip_eq (H ∘ V) V L (L'.drop m)).mpr ⟨by simp; omega, h1⟩).symm
    · have q : m < c.length := by simpa using q
      refine (hd _).mpr ⟨o3 (by omega), ?_⟩
      rw [get m q]
      refine (cs _ _).mp (h3 (L.getD 0 0, c.getD m 0 + 1) ?_)
      rw [q3, if_pos q]; exact List.mem_singleton.mpr rfl

/-! ### All pairs -/

/-- The first i exponents, without the absorbed ones. -/
def nrm (e : List ℕ) (i : ℕ) : List ℕ := lnorm (e.take i)

theorem ok_primrec : PrimrecPred fun x : List ℕ × List ℕ × List ℕ => Ok x.1 x.2.1 x.2.2 := by
  have a : Primrec fun x : List ℕ × List ℕ × List ℕ => x.1.length := Primrec.list_length.comp Primrec.fst
  have b : Primrec fun x : List ℕ × List ℕ × List ℕ => x.2.1.length := Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have c : Primrec fun x : List ℕ × List ℕ × List ℕ => x.2.2.length := Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have s := Primrec.nat_add.comp b a
  have n : PrimrecPred fun x : List ℕ × List ℕ × List ℕ => x.2.1 ≠ [] := (pr_lt (Primrec.const 0) b).of_eq fun x => List.length_pos_iff
  exact (pr_le b c).and ((pr_le c s).and (pr_imp (pr_lt c s) n))

open Classical in
/-- **The system of a list of pairs.** -/
noncomputable def sysOf (c : List ℕ) (x : List ℕ × List (ℕ × ℕ)) : Sys := (top x.1, x.2.flatMap fun p => q1 (nrm x.1 p.1) (nrm x.1 p.2),
  x.2.flatMap (fun p => q2 c (nrm x.1 p.1) (nrm x.1 p.2) ++ if Ok c (nrm x.1 p.1) (nrm x.1 p.2) then [] else [(top x.1, 0)]),
  x.2.flatMap fun p => q3 c (nrm x.1 p.1) (nrm x.1 p.2))

theorem nrm_mem {e : List ℕ} {i a : ℕ} (h : a ∈ nrm e i) : a < top e :=
  nm_mem (lt := nl) (P := fun a => a < top e) (l := e.take i) (fun _ h => lt_top (List.mem_of_mem_take h)) a h

theorem q3_mem {c L L' : List ℕ} {p : ℕ × ℕ} (o : Ok c L L') (h : p ∈ q3 c L L') : p.1 ∈ L := by
  rw [q3] at h
  split_ifs at h with q
  · obtain rfl := List.mem_singleton.mp h
    have := o.2.2 (by have := o.1; omega)
    cases L with
    | nil => exact absurd rfl this
    | cons a L => simp
  · exact absurd h List.not_mem_nil

/-- **The mover takes the places as listed iff the exponents solve the system.** -/
theorem sys_iff {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) {V : ℕ → Ordinal.{u}} (hV : StrictMono V) (b e : List ℕ) (G : List (ℕ × ℕ)) :
    SolO H (sysOf (lnorm b) (e, G)) V ↔ ∀ p ∈ G, sm Nat.cast b + lift H (plc V e p.1) = plc V e p.2 := by
  classical
  constructor
  · rintro ⟨-, h1, h2, h3⟩ p hp
    refine (pair_iff hH hV b _ _).mpr ⟨?_, fun q hq => (h1 q (List.mem_flatMap.mpr ⟨p, hp, hq⟩)).2.2,
      fun q hq => (h2 q (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ hq⟩)).2, fun q hq => (h3 q (List.mem_flatMap.mpr ⟨p, hp, hq⟩)).2⟩
    by_contra o
    have := (h2 (top e, 0) (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ (by
      rw [if_neg (show ¬ Ok (lnorm b) (nrm e p.1) (nrm e p.2) from o)]; exact List.mem_singleton.mpr rfl)⟩)).1
    exact lt_irrefl _ this
  · intro K
    refine ⟨fun i _ j _ l => hV l, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨-, h1, -⟩ := (pair_iff hH hV b _ _).mp (K p hp)
      have m := List.of_mem_zip hq
      exact ⟨nrm_mem m.1, nrm_mem (List.mem_of_mem_drop m.2), h1 q hq⟩
    · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨o, -, h1, -⟩ := (pair_iff hH hV b _ _).mp (K p hp)
      rw [if_pos (show Ok (lnorm b) (nrm e p.1) (nrm e p.2) from o), List.append_nil] at hq
      exact ⟨nrm_mem (List.mem_of_mem_take (List.of_mem_zip hq).1), h1 q hq⟩
    · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨o, -, -, h1⟩ := (pair_iff hH hV b _ _).mp (K p hp)
      exact ⟨nrm_mem (q3_mem o hq), h1 q hq⟩

theorem sysOf_low (c : List ℕ) (x : List ℕ × List (ℕ × ℕ)) : Low (top c) (sysOf c x) := by
  classical
  constructor
  · intro q hq
    obtain ⟨p, -, hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (lt_top (List.mem_of_mem_take (List.of_mem_zip hq).2)).le
    · split_ifs at hq
      · exact absurd hq List.not_mem_nil
      · obtain rfl := List.mem_singleton.mp hq; exact Nat.zero_le _
  · intro q hq
    obtain ⟨p, -, hq⟩ := List.mem_flatMap.mp hq
    rw [q3] at hq
    split_ifs at hq with l
    · obtain rfl := List.mem_singleton.mp hq
      dsimp only
      rw [List.getD_eq_getElem _ _ l]; exact lt_top (List.getElem_mem l)
    · exact absurd hq List.not_mem_nil

section
variable {A : Type*} [Primcodable A]

theorem pr_zip {f g : A → List ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a).zip (g a) := by
  have m : Primrec fun a => min (f a).length (g a).length := Primrec.nat_min.comp (Primrec.list_length.comp hf) (Primrec.list_length.comp hg)
  refine (Primrec.list_map (g := fun a i => ((f a).getD i 0, (g a).getD i 0)) (Primrec.list_range.comp m)
    ((pr_get (hf.comp Primrec.fst) Primrec.snd).pair (pr_get (hg.comp Primrec.fst) Primrec.snd)).to₂).of_eq fun a => ?_
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range, lt_min_iff] at h1
  simp [List.getElem?_eq_getElem h1.1, List.getElem?_eq_getElem h1.2]

end

open Classical in
theorem sysOf_primrec (c : List ℕ) : Primrec (sysOf c) := by
  have e : Primrec fun x : List ℕ × List (ℕ × ℕ) => x.1 := Primrec.fst
  have G : Primrec fun x : List ℕ × List (ℕ × ℕ) => x.2 := Primrec.snd
  have e' : Primrec fun y : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => y.1.1 := e.comp Primrec.fst
  have L : Primrec fun y : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => nrm y.1.1 y.2.1 := lnorm_primrec.comp (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) e')
  have L' : Primrec fun y : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => nrm y.1.1 y.2.2 := lnorm_primrec.comp (Primrec.list_take.comp (Primrec.snd.comp Primrec.snd) e')
  have m := Primrec.nat_sub.comp (Primrec.list_length.comp L') (Primrec.list_length.comp L)
  have cc : Primrec fun _ : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => c := Primrec.const c
  have t : Primrec fun y : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => top y.1.1 := top_primrec.comp e'
  have f1 : Primrec fun y : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q1 (nrm y.1.1 y.2.1) (nrm y.1.1 y.2.2) := pr_zip L (Primrec.list_drop.comp m L')
  have f2 : Primrec fun y : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q2 c (nrm y.1.1 y.2.1) (nrm y.1.1 y.2.2) := pr_zip (Primrec.list_take.comp m L') (Primrec.list_take.comp m cc)
  have f3 : Primrec fun y : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q3 c (nrm y.1.1 y.2.1) (nrm y.1.1 y.2.2) :=
    Primrec.ite (pr_lt m (Primrec.const c.length)) (Primrec.list_cons.comp ((pr_get L (Primrec.const 0)).pair (Primrec.succ.comp (pr_get cc m))) (Primrec.const [])) (Primrec.const [])
  have f4 : Primrec fun y : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => if Ok c (nrm y.1.1 y.2.1) (nrm y.1.1 y.2.2) then ([] : List (ℕ × ℕ)) else [(top y.1.1, 0)] :=
    Primrec.ite (ok_primrec.comp (cc.pair (L.pair L'))) (Primrec.const []) (Primrec.list_cons.comp (t.pair (Primrec.const 0)) (Primrec.const []))
  exact (top_primrec.comp e).pair ((Primrec.list_flatMap G f1.to₂).pair ((Primrec.list_flatMap G (Primrec.list_append.comp f2 f4).to₂).pair (Primrec.list_flatMap G f3.to₂)))

/-- Exponents that increase below R agree there with a strictly increasing sequence. -/
theorem exists_strict (R : ℕ) (V : ℕ → Ordinal.{u}) (h : ∀ i < R, ∀ j < R, i < j → V i < V j) : ∃ W : ℕ → Ordinal.{u}, StrictMono W ∧ ∀ i < R, W i = V i := by
  let M := (Finset.range R).sup V
  have hM (i : ℕ) (hi : i < R) : V i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  refine ⟨fun i => if i < R then V i else Order.succ M + (i : ℕ), fun i j l => ?_, fun i hi => if_pos hi⟩
  dsimp only
  split_ifs with h1 h2 h2
  · exact h i h1 j h2 l
  · exact (Order.lt_succ_of_le (hM i h1)).trans_le le_self_add
  · omega
  · exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr l)

theorem solo_congr {H : Ordinal.{u} → Ordinal.{u}} {s : Sys} {V W : ℕ → Ordinal.{u}} (h : ∀ i < s.1, V i = W i) (a : SolO H s V) : SolO H s W := by
  refine ⟨fun i hi j hj l => by rw [← h i hi, ← h j hj]; exact a.1 i hi j hj l, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := a.2.1 p hp; exact ⟨h1, h2, by rw [← h _ h1, ← h _ h2, h3]⟩
  · obtain ⟨h1, h3⟩ := a.2.2.1 p hp; exact ⟨h1, by rw [← h _ h1, h3]⟩
  · obtain ⟨h1, h3⟩ := a.2.2.2 p hp; exact ⟨h1, by rw [← h _ h1]; exact h3⟩

theorem plc_congr {e : List ℕ} {V W : ℕ → Ordinal.{u}} (h : ∀ i < top e, V i = W i) (i : ℕ) : plc V e i = plc W e i :=
  sm_congr fun _ ha => h _ (lt_top (List.mem_of_mem_take ha))

theorem sm_le_sm {φ ψ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) (hψ : StrictMono ψ) : ∀ {l : List ℕ}, (∀ a ∈ l, φ a ≤ ψ a) → sm φ l ≤ sm ψ l
  | [], _ => le_rfl
  | a :: l, h => add_le_add (opow_le_opow_right omega0_pos (h a (by simp))) (sm_le_sm hφ hψ fun b hb => h b (by simp [hb]))

end LogicUnity.CrossRepo.MainBenchMrp
