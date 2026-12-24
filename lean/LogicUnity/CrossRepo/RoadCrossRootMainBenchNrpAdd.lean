import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpMin

/-!
# Programs for the closed sets, and ξ ↦ β + ξ for every β

* `ph Q (i, n)` = ω·Q i + n: codes for the exponents, for a strictly increasing Q : ℕ → ordinals; the order of the codes is lexicographic, whatever Q is.
* `prog_uniform`, `prog_occ`: if a candidate for the least copy is given by a primitive recursive function to codes, with a test, then one program compares the names in all worlds and occurrence is decidable.
* `add_passes`: **for every ordinal β the level of the closed sets of ξ ↦ β + ξ passes the five parts.** So the shifts of all stages of an iterate are covered.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos Down Right sm_lt ltG_primrec put_primrec)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ plc_zero cast_strict lnorm lnorm_spec lnorm_primrec nl right_nl exists_sum)
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u

/-! ### Codes of exponents -/

/-- The code (i, n) stands for ω·Q i + n. -/
noncomputable def ph (Q : ℕ → Ordinal.{u}) (a : ℕ × ℕ) : Ordinal.{u} := ω * Q a.1 + (a.2 : ℕ)

/-- The order of the codes. -/
def lx (a b : ℕ × ℕ) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

theorem ph_lt {Q : ℕ → Ordinal.{u}} (hQ : StrictMono Q) {a b : ℕ × ℕ} : ph Q a < ph Q b ↔ lx a b = true := by
  have up {a b : ℕ × ℕ} (h : a.1 < b.1) : ph Q a < ph Q b := by
    have : ω * Q a.1 + ω ≤ ω * Q b.1 := by
      rw [← mul_succ]; exact mul_le_mul_right (Order.succ_le_of_lt (hQ h)) _
    exact ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)).trans_le (this.trans le_self_add)
  rw [lx, decide_eq_true_iff]
  constructor
  · intro h
    rcases lt_trichotomy a.1 b.1 with q | q | q
    · exact Or.inl q
    · refine Or.inr ⟨q, ?_⟩
      rw [ph, ph, q] at h; exact Nat.cast_lt.mp ((add_lt_add_iff_left _).mp h)
    · exact absurd h (up q).not_gt
  · rintro (q | ⟨q, l⟩)
    · exact up q
    · rw [ph, ph, q]; exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr l)

theorem ph_right {Q : ℕ → Ordinal.{u}} (hQ : StrictMono Q) : Right lx (ph Q) fun _ => True := fun _ _ _ _ => (ph_lt hQ).symm

theorem lx_primrec : Primrec₂ lx := by
  have a1 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have a2 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have b1 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have b2 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  exact ((pr_lt a1 b1).or ((pr_eq a1 b1).and (pr_lt a2 b2))).decide

theorem le2x_primrec : Primrec₂ (le2 lx) := by
  have n : Primrec (nm lx) := Primrec.list_foldr (h := fun (_ : List (ℕ × ℕ)) (p : (ℕ × ℕ) × List (ℕ × ℕ)) => MainMeasSum.put lx p.1 p.2) Primrec.id (Primrec.const [])
    ((put_primrec lx_primrec).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.not.comp ((ltG_primrec lx_primrec).comp (n.comp Primrec.snd) (n.comp Primrec.fst))

theorem le2x_iff {Q : ℕ → Ordinal.{u}} (hQ : StrictMono Q) (l l' : List (ℕ × ℕ)) : le2 lx l l' = true ↔ sm (ph Q) l ≤ sm (ph Q) l' := le2_iff (ph_right hQ) (fun _ _ => trivial) fun _ _ => trivial

/-- Finitely many ordinals and 0 are among the values of some Q with Q 0 = 0. -/
theorem exists_Q (F : Finset Ordinal.{u}) : ∃ Q : ℕ → Ordinal.{u}, StrictMono Q ∧ Q 0 = 0 ∧ ∀ x ∈ F, ∃ i, Q i = x := by
  classical
  let T := insert 0 F
  let f := T.orderEmbOfFin rfl
  obtain ⟨W, hW, E⟩ := exists_strict T.card (fun i => if h : i < T.card then f ⟨i, h⟩ else 0) fun i hi j hj l => by
    rw [dif_pos hi, dif_pos hj]; exact f.strictMono l
  have mem (x : Ordinal.{u}) (hx : x ∈ T) : ∃ i, W i = x := by
    have : x ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    exact ⟨i.val, by rw [E i.val i.2, dif_pos i.2]⟩
  obtain ⟨i, hi⟩ := mem 0 (Finset.mem_insert_self _ _)
  exact ⟨W, hW, le_antisymm ((hW.monotone (Nat.zero_le i)).trans_eq hi) zero_le, fun x hx => mem x (Finset.mem_insert_of_mem hx)⟩

theorem ph_div {Q : ℕ → Ordinal.{u}} {e : Ordinal.{u}} (h : ∃ i, Q i = e / ω) : ∃ a, ph Q a = e := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨n, hn⟩ := lt_omega0.mp (mod_lt e omega0_ne_zero)
  exact ⟨(i, n), by rw [ph, hi, ← hn]; exact div_add_mod e ω⟩

theorem codes {Q : ℕ → Ordinal.{u}} {L : List Ordinal.{u}} (h : ∀ e ∈ L, ∃ i, Q i = e / ω) : ∃ l : List (ℕ × ℕ), l.map (ph Q) = L := by
  have : L ∈ Set.range (List.map (ph Q)) := by
    rw [Set.range_list_map]; exact fun e he => ph_div (h e he)
  exact this

/-! ### From a candidate to a program -/

section
variable {S : Ordinal.{u} → Ordinal.{u}} {Q : ℕ → Ordinal.{u}} (hQ : StrictMono Q) {g : Nam → ℕ → ℕ × ℕ} (pg : Primrec₂ g) {chk : Nam → Prop} (pc : PrimrecPred chk)

/-- g gives the exponents of the least copy, if there is a copy, and chk says if there is one. -/
def Cand (S : Ordinal.{u} → Ordinal.{u}) (Q : ℕ → Ordinal.{u}) (g : Nam → ℕ → ℕ × ℕ) (chk : Nam → Prop) : Prop := ∀ P, GoodN P →
  (chk P ↔ ∃ V, Val S P V) ∧ ((∃ V, Val S P V) → Val S P (fun a => ph Q (g P a)) ∧ ∀ W, Val S P W → ∀ a, ph Q (g P a) ≤ W a)

/-- The code of the place i. -/
noncomputable def cdp (g : Nam → ℕ → ℕ × ℕ) (P : Nam) (i : ℕ) : List (ℕ × ℕ) := ((rankOf P.1).take i).map (g P)

theorem cdp_val (P : Nam) (i : ℕ) : sm (ph Q) (cdp g P i) = plc (fun a => ph Q (g P a)) (rankOf P.1) i := sm_map _ _ _

include pg in
theorem cdp_primrec : Primrec₂ (cdp g) :=
  Primrec.list_map (Primrec.list_take.comp Primrec.snd (rankOf_primrec.comp (Primrec.fst.comp Primrec.fst))) (pg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

variable (C : Cand S Q g chk)
include hQ pg C

/-- **One program compares the names in all worlds.** -/
theorem prog_uniform : (rep S).Uniform := by
  letI := namCode
  have cN : Primrec fun n : {P : Nam // GoodN P} × ℕ => cdp g n.1.1 n.2 := (cdp_primrec pg).comp (nval_primrec.comp Primrec.fst) Primrec.snd
  refine ⟨fun p => le2 lx (cdp g p.1.1.1 p.1.2) (cdp g p.2.1.1 p.2.2), (le2x_primrec.comp (cN.comp Primrec.fst) (cN.comp Primrec.snd)).to_comp, fun (α : Ordinal.{u}) P R o o' => ?_⟩
  have get {P : (rep S).Pat} (o : (rep S).Occurs P α) : ∃ c : Fin ((rep S).size P) → Iio α, (rep S).LeastCopy P α c ∧ ∀ i, (c i : Ordinal.{u}) = sm (ph Q) (cdp g P.1 i.val) := by
    obtain ⟨x, hx⟩ := o
    obtain ⟨V, hV, -⟩ := (copyE_val P.2 x).mp hx
    obtain ⟨sV, lV⟩ := (C P.1 P.2).2 ⟨V, hV⟩
    simp only [cdp_val]
    exact (leastE_of sV fun W hW i _ => lV W hW i).1 α ⟨x, hx⟩
  obtain ⟨c, hc, ec⟩ := get o
  obtain ⟨d, hd, ed⟩ := get o'
  refine ⟨c, d, hc, hd, fun i j => ?_⟩
  dsimp only
  rw [le2x_iff hQ, ← ec, ← ed]
  exact Subtype.coe_le_coe

include pc in
/-- **Occurrence is decidable** in a world that has a code, or is longer than all values. -/
theorem prog_occ (α : Ordinal.{u}) (hα : (∃ l, sm (ph Q) l = α) ∨ ∀ l, sm (ph Q) l < α) : (rep S).Occ α := by
  classical
  letI := namCode
  obtain ⟨T, pT, hT⟩ : ∃ T : List (ℕ × ℕ) → Prop, PrimrecPred T ∧ ∀ l, T l ↔ sm (ph Q) l < α := by
    rcases hα with ⟨A, rfl⟩ | a
    · refine ⟨fun l => ¬ le2 lx A l = true, (Primrec.eq.comp (le2x_primrec.comp (Primrec.const A) Primrec.id) (Primrec.const true)).not, fun l => ?_⟩
      change ¬ (le2 lx A l = true) ↔ _
      rw [le2x_iff hQ, not_le]
    · exact ⟨fun _ => True, (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq fun _ => by simp, fun l => iff_of_true trivial (a l)⟩
  have R : PrimrecPred fun P : Nam => chk P ∧ ∀ i < P.1.1, T (cdp g P i) :=
    pc.and (pr_all_lt (P := fun (P : Nam) i => T (cdp g P i)) (Primrec.fst.comp Primrec.fst) (pT.comp (cdp_primrec pg)))
  obtain ⟨_, k⟩ := R
  refine computablePred_of (k.comp nval_primrec).to_comp fun P => decide_eq_true_iff.trans ?_
  change (chk P.1 ∧ ∀ i < P.1.1.1, T (cdp g P.1 i)) ↔ _
  rw [(C P.1 P.2).1]
  constructor
  · rintro ⟨ex, H⟩
    obtain ⟨sV, lV⟩ := (C P.1 P.2).2 ex
    exact ((leastE_of (P := P) sV fun W hW i _ => lV W hW i).2 α).mpr fun i hi => by rw [← cdp_val]; exact (hT _).mp (H i hi)
  · rintro ⟨x, hx⟩
    obtain ⟨V, hV, -⟩ := (copyE_val P.2 x).mp hx
    obtain ⟨sV, lV⟩ := (C P.1 P.2).2 ⟨V, hV⟩
    exact ⟨⟨V, hV⟩, fun i hi => (hT _).mpr (by rw [cdp_val]; exact ((leastE_of (P := P) sV fun W hW i _ => lV W hW i).2 α).mp ⟨x, hx⟩ i hi)⟩

end

/-! ### The candidate for ξ ↦ β + ξ -/

section
variable (bc : List (ℕ × ℕ))

/-- How many terms of β stay. -/
noncomputable def dif (P : Nam) (p : ℕ × ℕ) : ℕ := (nrm (rankOf P.1) p.2).length - (nrm (rankOf P.1) p.1).length

/-- Lower bounds for the exponents. -/
noncomputable def lowb (P : Nam) : List (ℕ × (ℕ × ℕ)) := P.2.flatMap fun p =>
  (List.range (dif P p)).map (fun t => ((nrm (rankOf P.1) p.2).getD t 0, bc.getD t (0, 0))) ++
    if dif P p < bc.length then [((nrm (rankOf P.1) p.1).getD 0 0, ((bc.getD (dif P p) (0, 0)).1, (bc.getD (dif P p) (0, 0)).2 + 1))] else []

/-- The largest of c and the bounds for a. -/
def mx (a : ℕ) (c : ℕ × ℕ) (l : List (ℕ × (ℕ × ℕ))) : ℕ × ℕ := l.foldr (fun p r => if p.1 = a ∧ lx r p.2 = true then p.2 else r) c

/-- Each exponent as small as the bounds allow. -/
def grd (lb : Nam → List (ℕ × (ℕ × ℕ))) (P : Nam) (a : ℕ) : ℕ × ℕ := Nat.rec (mx 0 (0, 0) (lb P)) (fun k r => mx (k+1) (r.1, r.2+1) (lb P)) a

theorem mx_spec {Q : ℕ → Ordinal.{u}} (hQ : StrictMono Q) (a : ℕ) (c : ℕ × ℕ) (l : List (ℕ × (ℕ × ℕ))) : ph Q c ≤ ph Q (mx a c l) ∧ (∀ p ∈ l, p.1 = a → ph Q p.2 ≤ ph Q (mx a c l)) ∧
    ∀ y, ph Q c ≤ y → (∀ p ∈ l, p.1 = a → ph Q p.2 ≤ y) → ph Q (mx a c l) ≤ y := by
  induction l with
  | nil => exact ⟨le_rfl, fun p hp => absurd hp List.not_mem_nil, fun y h _ => h⟩
  | cons p l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e : mx a c (p :: l) = if p.1 = a ∧ lx (mx a c l) p.2 = true then p.2 else mx a c l := rfl
    rw [e]
    split_ifs with q
    · have l' := (ph_lt hQ).mpr q.2
      refine ⟨h1.trans l'.le, fun p' hp' e' => ?_, fun y _ h => h p (by simp) q.1⟩
      rcases List.mem_cons.mp hp' with rfl | hp'
      exacts [le_rfl, (h2 p' hp' e').trans l'.le]
    · refine ⟨h1, fun p' hp' e' => ?_, fun y h h' => h3 y h fun p' hp' => h' p' (by simp [hp'])⟩
      rcases List.mem_cons.mp hp' with rfl | hp'
      · by_contra k
        exact q ⟨e', (ph_lt hQ).mp (not_le.mp k)⟩
      · exact h2 p' hp' e'

theorem ph_succ (Q : ℕ → Ordinal.{u}) (c : ℕ × ℕ) : ph Q (c.1, c.2+1) = Order.succ (ph Q c) := by
  rw [ph, ph, Nat.cast_add, Nat.cast_one, ← add_assoc, Order.succ_eq_add_one]

theorem grd_spec (lb : Nam → List (ℕ × (ℕ × ℕ))) {Q : ℕ → Ordinal.{u}} (hQ : StrictMono Q) (q0 : Q 0 = 0) (P : Nam) : StrictMono (fun a => ph Q (grd lb P a)) ∧ (∀ p ∈ lb P, ph Q p.2 ≤ ph Q (grd lb P p.1)) ∧
    ∀ V : ℕ → Ordinal.{u}, StrictMono V → (∀ p ∈ lb P, ph Q p.2 ≤ V p.1) → ∀ a, ph Q (grd lb P a) ≤ V a := by
  refine ⟨strictMono_nat_of_lt_succ fun a => ?_, fun p hp => ?_, fun V hV H a => ?_⟩
  · have := (mx_spec hQ (a+1) ((grd lb P a).1, (grd lb P a).2+1) (lb P)).1
    rw [ph_succ] at this
    exact Order.succ_le_iff.mp this
  · obtain ⟨a, c⟩ := p
    cases a with
    | zero => exact (mx_spec hQ 0 (0, 0) (lb P)).2.1 _ hp rfl
    | succ a => exact (mx_spec hQ (a+1) ((grd lb P a).1, (grd lb P a).2+1) (lb P)).2.1 _ hp rfl
  · induction a with
    | zero => exact (mx_spec hQ 0 (0, 0) (lb P)).2.2 _ (by simp [ph, q0]) fun p hp e => by rw [← e]; exact H p hp
    | succ a ih =>
      refine (mx_spec hQ (a+1) ((grd lb P a).1, (grd lb P a).2+1) (lb P)).2.2 _ ?_ fun p hp e => by rw [← e]; exact H p hp
      rw [ph_succ]; exact Order.succ_le_of_lt (ih.trans_lt (hV (Nat.lt_succ_self a)))

/-- **If there is a copy, the candidate is the least one.** -/
theorem grd_least {Q : ℕ → Ordinal.{u}} (hQ : StrictMono Q) (q0 : Q 0 = 0) (dB : Dn (bc.map (ph Q))) {P : Nam} (ex : ∃ V, Val (mvo (sm (ph Q) bc) id) P V) :
    Val (mvo (sm (ph Q) bc) id) P (fun a => ph Q (grd (lowb bc) P a)) ∧ ∀ W, Val (mvo (sm (ph Q) bc) id) P W → ∀ a, ph Q (grd (lowb bc) P a) ≤ W a := by
  have eB : sm id (bc.map (ph Q)) = sm (ph Q) bc := by rw [sm_map]; rfl
  obtain ⟨g1, g2, g3⟩ := grd_spec (lowb bc) hQ q0 P
  have get (t : ℕ) (ht : t < bc.length) : (bc.map (ph Q)).getD t 0 = ph Q (bc.getD t (0, 0)) := by
    rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getD_eq_getElem _ _ ht, List.getElem_map]
  -- the bounds hold in all copies
  have bounds {V : ℕ → Ordinal.{u}} (hV : Val (mvo (sm (ph Q) bc) id) P V) : ∀ p ∈ lowb bc P, ph Q p.2 ≤ V p.1 := by
    intro q hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨m, hm, a1, a2, a3, a4⟩ := (pairG strictMono_id dB eB hV.1 _ _).mp (hV.2.1 p hp)
    have hm : m ≤ bc.length := by simpa using hm
    have em : dif P p = m := by rw [dif, nrm, nrm, a1]; omega
    rw [em] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      have ht := List.mem_range.mp ht
      have e := congrArg (fun l => l.getD t 0) a2
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)] at e
      simp only [List.getElem_map, List.getElem_take, id] at e
      dsimp only
      rw [nrm, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), e]
    · split_ifs at hq with l
      · obtain rfl := List.mem_singleton.mp hq
        obtain ⟨a, ha, la⟩ := a4 (by simpa using l)
        rw [get m l] at la
        dsimp only
        rw [ph_succ, nrm]
        cases hL : lnorm ((rankOf P.1).take p.1) with
        | nil => rw [hL] at ha; simp at ha
        | cons x L =>
          rw [hL] at ha
          obtain rfl : x = a := by simpa using ha
          exact Order.succ_le_of_lt la
      · exact absurd hq List.not_mem_nil
  obtain ⟨V, hV⟩ := ex
  have below := g3 V hV.1 (bounds hV)
  refine ⟨⟨g1, fun p hp => ?_, fun j hj ⟨z, e⟩ => hV.2.2 j hj ?_⟩, fun W hW => g3 W hW.1 (bounds hW)⟩
  · obtain ⟨m, hm, a1, a2, a3, a4⟩ := (pairG strictMono_id dB eB hV.1 _ _).mp (hV.2.1 p hp)
    have hm' : m ≤ bc.length := by simpa using hm
    have em : dif P p = m := by rw [dif, nrm, nrm, a1]; omega
    refine (pairG strictMono_id dB eB g1 _ _).mpr ⟨m, hm, a1, ?_, ?_, fun q => ?_⟩
    · refine List.ext_getElem (by simp; omega) fun t h1 h2 => ?_
      have ht : t < m := by simp at h1; omega
      have e := congrArg (fun l => l.getD t 0) a2
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)] at e
      simp only [List.getElem_map, List.getElem_take, id] at e ⊢
      refine le_antisymm ((below _).trans_eq e) ?_
      have := g2 ((nrm (rankOf P.1) p.2).getD t 0, bc.getD t (0, 0)) (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)⟩)
      dsimp only at this
      rwa [nrm, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    · obtain ⟨l1, a3⟩ := (zip_eq V (id ∘ V) _ _).mp a3
      exact (zip_eq _ _ _ _).mpr ⟨l1, fun q hq => by rw [hV.1.injective (a3 q hq)]; rfl⟩
    · obtain ⟨a, ha, -⟩ := a4 q
      have q' : m < bc.length := by simpa using q
      refine ⟨a, ha, ?_⟩
      have := g2 _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ (by rw [em, if_pos q']; exact List.mem_singleton.mpr rfl)⟩)
      dsimp only at this
      rw [ph_succ, nrm] at this
      rw [get m q']
      cases hL : lnorm ((rankOf P.1).take p.1) with
      | nil => rw [hL] at ha; simp at ha
      | cons x L =>
        rw [hL] at ha this
        obtain rfl : x = a := by simpa using ha
        exact Order.succ_le_iff.mp this
  · rw [mvo_id] at e ⊢
    have : sm (ph Q) bc ≤ plc V (rankOf P.1) j := (le_self_add.trans_eq e).trans (sm_le_sm g1 hV.1 fun a _ => below a)
    exact ⟨_, Ordinal.add_sub_cancel_of_le this⟩

/-- The test. -/
def chkA (P : Nam) : Prop := (∀ p ∈ P.2, le2 lx (bc ++ cdp (grd (lowb bc)) P p.1) (cdp (grd (lowb bc)) P p.2) = true ∧ le2 lx (cdp (grd (lowb bc)) P p.2) (bc ++ cdp (grd (lowb bc)) P p.1) = true) ∧
  ∀ j < P.1.1, le2 lx bc (cdp (grd (lowb bc)) P j) = true → ∃ p ∈ P.2, p.2 = j

theorem chkA_iff {Q : ℕ → Ordinal.{u}} (hQ : StrictMono Q) (q0 : Q 0 = 0) (P : Nam) : chkA bc P ↔ Val (mvo (sm (ph Q) bc) id) P (fun a => ph Q (grd (lowb bc) P a)) := by
  rw [Val, and_iff_right (grd_spec (lowb bc) hQ q0 P).1, mvo_id]
  refine and_congr (forall₂_congr fun p _ => ?_) (forall₂_congr fun j _ => ?_)
  · rw [le2x_iff hQ, le2x_iff hQ, smA_app, cdp_val, cdp_val]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  · rw [le2x_iff hQ, cdp_val]
    refine imp_congr ⟨fun h => ⟨_, Ordinal.add_sub_cancel_of_le h⟩, fun ⟨z, e⟩ => le_self_add.trans_eq e⟩ ?_
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p.1, by rw [← e]; exact hp⟩, fun ⟨i, hi⟩ => ⟨_, hi, rfl⟩⟩

theorem cand_add {Q : ℕ → Ordinal.{u}} (hQ : StrictMono Q) (q0 : Q 0 = 0) (dB : Dn (bc.map (ph Q))) : Cand (mvo (sm (ph Q) bc) id) Q (grd (lowb bc)) (chkA bc) := fun P _ =>
  ⟨(chkA_iff bc hQ q0 P).trans ⟨fun h => ⟨_, h⟩, fun h => (grd_least bc hQ q0 dB h).1⟩, grd_least bc hQ q0 dB⟩

/-! ### The programs are primitive recursive -/

theorem nrm_primrec : Primrec₂ nrm := lnorm_primrec.comp (Primrec.list_take.comp Primrec.snd Primrec.fst)

theorem lowb_primrec : Primrec (lowb bc) := by
  have e : Primrec fun x : Nam × (ℕ × ℕ) => rankOf x.1.1 := rankOf_primrec.comp (Primrec.fst.comp Primrec.fst)
  have L : Primrec fun x : Nam × (ℕ × ℕ) => nrm (rankOf x.1.1) x.2.1 := nrm_primrec.comp e (Primrec.fst.comp Primrec.snd)
  have L' : Primrec fun x : Nam × (ℕ × ℕ) => nrm (rankOf x.1.1) x.2.2 := nrm_primrec.comp e (Primrec.snd.comp Primrec.snd)
  have m : Primrec fun x : Nam × (ℕ × ℕ) => dif x.1 x.2 := Primrec.nat_sub.comp (Primrec.list_length.comp L') (Primrec.list_length.comp L)
  have b {A : Type} [Primcodable A] {t : A → ℕ} (ht : Primrec t) : Primrec fun a => bc.getD (t a) (0, 0) := (Primrec.list_getD (0, 0)).comp (Primrec.const bc) ht
  have f1 : Primrec fun x : Nam × (ℕ × ℕ) => (List.range (dif x.1 x.2)).map (fun t => ((nrm (rankOf x.1.1) x.2.2).getD t 0, bc.getD t (0, 0))) :=
    Primrec.list_map (Primrec.list_range.comp m) ((pr_get (L'.comp Primrec.fst) Primrec.snd).pair (b Primrec.snd)).to₂
  have f2 : Primrec fun x : Nam × (ℕ × ℕ) => if dif x.1 x.2 < bc.length then [((nrm (rankOf x.1.1) x.2.1).getD 0 0, ((bc.getD (dif x.1 x.2) (0, 0)).1, (bc.getD (dif x.1 x.2) (0, 0)).2 + 1))] else [] :=
    Primrec.ite (pr_lt m (Primrec.const _)) (Primrec.list_cons.comp ((pr_get L (Primrec.const 0)).pair ((Primrec.fst.comp (b m)).pair (Primrec.succ.comp (Primrec.snd.comp (b m))))) (Primrec.const [])) (Primrec.const [])
  exact Primrec.list_flatMap Primrec.snd (Primrec.list_append.comp f1 f2).to₂

theorem mx_primrec : Primrec fun x : (ℕ × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ)) => mx x.1.1 x.1.2 x.2 := by
  refine Primrec.list_foldr (h := fun (x : (ℕ × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ))) (y : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) => if y.1.1 = x.1.1 ∧ lx y.2 y.1.2 = true then y.1.2 else y.2)
    Primrec.snd (Primrec.snd.comp Primrec.fst) ?_
  have p : Primrec fun z : ((ℕ × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ))) × ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) => z.2.1 := Primrec.fst.comp Primrec.snd
  have r : Primrec fun z : ((ℕ × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ))) × ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) => z.2.2 := Primrec.snd.comp Primrec.snd
  have a : Primrec fun z : ((ℕ × (ℕ × ℕ)) × List (ℕ × (ℕ × ℕ))) × ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) => z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact (Primrec.ite ((pr_eq (Primrec.fst.comp p) a).and (Primrec.eq.comp (lx_primrec.comp r (Primrec.snd.comp p)) (Primrec.const true))) (Primrec.snd.comp p) r).to₂

theorem grd_primrec {lb : Nam → List (ℕ × (ℕ × ℕ))} (hl : Primrec lb) : Primrec₂ (grd lb) := by
  have l : Primrec fun x : Nam × ℕ => lb x.1 := hl.comp Primrec.fst
  refine (Primrec.nat_rec' (f := fun x : Nam × ℕ => x.2) (g := fun x => mx 0 (0, 0) (lb x.1)) (h := fun x (y : ℕ × (ℕ × ℕ)) => mx (y.1+1) (y.2.1, y.2.2+1) (lb x.1)) Primrec.snd
    (mx_primrec.comp ((Primrec.const (0, (0, 0))).pair l)) ?_)
  have k : Primrec fun z : (Nam × ℕ) × (ℕ × (ℕ × ℕ)) => z.2.1 := Primrec.fst.comp Primrec.snd
  have r : Primrec fun z : (Nam × ℕ) × (ℕ × (ℕ × ℕ)) => z.2.2 := Primrec.snd.comp Primrec.snd
  exact (mx_primrec.comp (((Primrec.succ.comp k).pair ((Primrec.fst.comp r).pair (Primrec.succ.comp (Primrec.snd.comp r)))).pair (l.comp Primrec.fst))).to₂

theorem chkA_primrec : PrimrecPred (chkA bc) := by
  have c := cdp_primrec (grd_primrec (lowb_primrec bc))
  have cb : Primrec₂ fun (P : Nam) (i : ℕ) => bc ++ cdp (grd (lowb bc)) P i := Primrec.list_append.comp (Primrec.const bc) c
  refine PrimrecPred.and ?_ ?_
  · refine pr_all (P := fun (P : Nam) p => le2 lx (bc ++ cdp (grd (lowb bc)) P p.1) (cdp (grd (lowb bc)) P p.2) = true ∧ le2 lx (cdp (grd (lowb bc)) P p.2) (bc ++ cdp (grd (lowb bc)) P p.1) = true) Primrec.snd ?_
    have x1 : Primrec fun x : Nam × (ℕ × ℕ) => bc ++ cdp (grd (lowb bc)) x.1 x.2.1 := cb.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have x2 : Primrec fun x : Nam × (ℕ × ℕ) => cdp (grd (lowb bc)) x.1 x.2.2 := c.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
    exact (Primrec.eq.comp (le2x_primrec.comp x1 x2) (Primrec.const true)).and (Primrec.eq.comp (le2x_primrec.comp x2 x1) (Primrec.const true))
  · refine pr_all_lt (P := fun (P : Nam) j => le2 lx bc (cdp (grd (lowb bc)) P j) = true → ∃ p ∈ P.2, p.2 = j) (Primrec.fst.comp Primrec.fst) ?_
    refine pr_imp (Primrec.eq.comp (le2x_primrec.comp (Primrec.const bc) c) (Primrec.const true)) ?_
    have l : Primrec fun x : Nam × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
    have a : Primrec fun z : (Nam × ℕ) × (ℕ × ℕ) => z.2.2 := Primrec.snd.comp Primrec.snd
    have b : Primrec fun z : (Nam × ℕ) × (ℕ × ℕ) => z.1.2 := Primrec.snd.comp Primrec.fst
    have ab : PrimrecPred fun z : (Nam × ℕ) × (ℕ × ℕ) => z.2.2 = z.1.2 := pr_eq a b
    exact pr_ex (P := fun (x : Nam × ℕ) (p : ℕ × ℕ) => p.2 = x.2) l ab

end

/-- Codes for β and one more ordinal. -/
theorem exists_codes (β α : Ordinal.{u}) : ∃ (Q : ℕ → Ordinal.{u}) (bc ac : List (ℕ × ℕ)), StrictMono Q ∧ Q 0 = 0 ∧ Dn (bc.map (ph Q)) ∧ sm (ph Q) bc = β ∧ sm (ph Q) ac = α := by
  classical
  obtain ⟨B, dB, rfl⟩ := exists_nf β
  obtain ⟨A, -, rfl⟩ := exists_nf α
  obtain ⟨Q, hQ, q0, H⟩ := exists_Q ((B ++ A).map fun e => e / ω).toFinset
  have H (e : Ordinal.{u}) (he : e ∈ B ++ A) : ∃ i, Q i = e / ω := H _ (List.mem_toFinset.mpr (List.mem_map_of_mem he))
  obtain ⟨bc, rfl⟩ := codes fun e he => H e (List.mem_append_left _ he)
  obtain ⟨ac, rfl⟩ := codes fun e he => H e (List.mem_append_right _ he)
  exact ⟨Q, bc, ac, hQ, q0, dB, by rw [sm_map]; rfl, by rw [sm_map]; rfl⟩

/-- **The level of the closed sets of ξ ↦ β + ξ passes the five parts, for every ordinal β.** -/
theorem add_passes (β : Ordinal.{u}) : (rep fun x : Ordinal.{u} => β + x).Passes := by
  rw [← mvo_id]
  refine Level.passes_of (fun (α : Ordinal.{u}) => ?_) ?_ (rep_recover (mvo_strict β strictMono_id))
  · obtain ⟨Q, bc, ac, hQ, q0, dB, rfl, e⟩ := exists_codes β α
    exact prog_occ hQ (grd_primrec (lowb_primrec bc)) (chkA_primrec bc) (cand_add bc hQ q0 dB) α (Or.inl ⟨ac, e⟩)
  · obtain ⟨Q, bc, -, hQ, q0, dB, rfl, -⟩ := exists_codes β 0
    exact prog_uniform hQ (grd_primrec (lowb_primrec bc)) (cand_add bc hQ q0 dB)

end LogicUnity.CrossRepo.MainBenchMrp
