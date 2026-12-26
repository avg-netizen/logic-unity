import LogicUnity.CrossRepo.RoadFootTermRank
import LogicUnity.CrossRepo.RoadFootZerosSize
import LogicUnity.CrossRepo.RoadFootBoundOne

/-!
# Bounds 0 above, as a word without bounds

* `lit m`: the terms written out (`RoadFootTermMap`), with levels up to `m` at all depths, satisfy the axioms `RoadFootBuchholz.Bz m`.
* `zeros_eq`: **bounds of at least 2 (or none) on the kinds 1, …, K, K > 0, the bound 0 above: the word 0 (K + e + 2) has the same rank as the word
  0 (K + 2) (2K + 4) … (2K + 4), e times, without any bounds**, that is D_0 D_(K+1) (D_(K+1) 0 + … + D_(K+1) 0).
-/

namespace LogicUnity.CrossRepo.RoadFootTermSizes
open RoadFootRowOrder (T Ch ch cn cn_lt Mem not_lt_nil sz ch_lt)
open RoadFootRowOrder.T RoadFootTermMap RoadFootTermRank Ordinal
open RnDilatorIteratedCollapse (CNF cnf_lt_iff)
open RoadFootBuchholz (Bz Gi nl sg os osl os_mono pw)
open RoadFootReachMono RoadFootReachEnds
open RoadFootReachCount (Kd)
open RoadFootTwoAll (start)

/-! ## Rows as lists -/
section lists
variable {Y : Type} [LinearOrder Y] {g : Y → Ch}
def tt (g : Y → Ch) : List Y → T | [] => nil | y :: l => cons (ofLex (g y)).1 (ofLex (g y)).2 (tt g l)
theorem tt_lex (hg : StrictMono g) {l l' : List Y} (h : List.Lex (· < ·) l l') : tt g l < tt g l' := by
  induction h with
  | nil => exact nil_lt' _ _ _
  | rel h => exact cn_lt.2 (.inl (hg h))
  | cons h ih => exact cn_lt.2 (.inr ⟨rfl, ih⟩)
theorem tt_mono (hg : StrictMono g) : StrictMono fun a : CNF Y => tt g a.1 := fun a b h => tt_lex hg ((cnf_lt_iff a b).1 h)
omit [LinearOrder Y] in
theorem mem_tt {c} : ∀ {l : List Y}, Mem c (tt g l) ↔ ∃ y ∈ l, g y = c
  | [] => ⟨False.elim, fun ⟨_, h, _⟩ => by cases h⟩
  | y :: l => by
    rw [tt, mem_cons, mem_tt]
    constructor
    · rintro (rfl | ⟨z, h, e⟩)
      exacts [⟨y, by simp, rfl⟩, ⟨z, by simp [h], e⟩]
    · rintro ⟨z, h, e⟩
      rcases List.mem_cons.1 h with rfl | h
      exacts [.inl e.symm, .inr ⟨z, h, e⟩]
theorem ex_tt (hg : StrictMono g) : ∀ {t}, Fa t → (∀ k X, Mem (ch k X) t → ∃ y, g y = ch k X) → ∃ l : CNF Y, tt g l.1 = t
  | nil, _, _ => ⟨nl, rfl⟩
  | cons k X R, h, h' => by
    obtain ⟨⟨l, hl⟩, e⟩ := ex_tt hg h.2 fun k X m => h' k X (.inr m)
    obtain ⟨y, hy⟩ := h' k X (.inl rfl)
    refine ⟨⟨y :: l, List.pairwise_cons.2 ⟨fun z hz => ?_, hl⟩⟩, ?_⟩
    · have m : Mem (g z) R := e ▸ mem_tt.2 ⟨z, hz, rfl⟩
      refine hg.le_iff_le.1 ?_
      rw [hy]; exact le_ch.2 (h.1 (ofLex (g z)).1 (ofLex (g z)).2 m)
    · change cons (ofLex (g y)).1 (ofLex (g y)).2 (tt g l) = _
      rw [hy, show tt g l = R from e]; rfl
end lists

/-! ## The terms with levels up to m -/
def He (m : ℕ) : T → Prop | nil => True | cons k X R => k ≤ m ∧ He m X ∧ He m R
theorem he_iff {m} : ∀ {t}, He m t ↔ ∀ k X, Mem (ch k X) t → k ≤ m ∧ He m X
  | nil => ⟨fun _ _ _ h => h.elim, fun _ => trivial⟩
  | cons k X R => by
    constructor
    · intro h k' X' m
      rcases mem_cons'.1 m with ⟨rfl, rfl⟩ | m
      exacts [⟨h.1, h.2.1⟩, he_iff.1 h.2.2 k' X' m]
    · exact fun h => ⟨(h k X (.inl rfl)).1, (h k X (.inl rfl)).2, he_iff.2 fun k X m => h k X (.inr m)⟩
/-- `D_k a`, normal, all levels at most `m`. -/
abbrev Tm (m : ℕ) : Type := {c : Ch // (ofLex c).1 ≤ m ∧ B (ofLex c).1 (ofLex c).2 ∧ He m (ofLex c).2}
variable {m : ℕ}
abbrev vl : Tm m → Ch := Subtype.val
theorem vl_mono : StrictMono (vl (m := m)) := fun _ _ h => h
theorem ex_arg {t} (h : Nb t) (h' : He m t) : ∃ l : CNF (Tm m), tt vl l.1 = t :=
  ex_tt vl_mono (nb_fa h) fun k X q => ⟨⟨ch k X, (he_iff.1 h' k X q).1, nb_mem h q, (he_iff.1 h' k X q).2⟩, rfl⟩
noncomputable def arg (x : Tm m) : CNF (Tm m) := (ex_arg x.2.2.1.1 x.2.2.2).choose
theorem tt_arg (x : Tm m) : tt vl (arg x).1 = (ofLex x.1).2 := (ex_arg x.2.2.1.1 x.2.2.2).choose_spec
theorem tt_nb (l : CNF (Tm m)) : Nb (tt vl l.1) := by
  obtain ⟨l, h⟩ := l
  induction l with
  | nil => exact trivial
  | cons y l ih =>
    have h := List.pairwise_cons.1 h
    refine ⟨y.2.2.1, fun k X q => ?_, ih h.2⟩
    obtain ⟨z, hz, e⟩ := mem_tt.1 q
    have : ch k X ≤ vl y := e ▸ (h.1 z hz : z ≤ y)
    exact le_ch.1 this
theorem tt_he (l : List (Tm m)) : He m (tt vl l) := he_iff.2 fun k X q => by
  obtain ⟨z, hz, e⟩ := mem_tt.1 q
  have a := z.2.1
  have b := z.2.2.2
  change (ofLex (vl z)).1 ≤ m at a
  change He m (ofLex (vl z)).2 at b
  rw [e] at a b; exact ⟨a, b⟩
theorem gb_inv {k y} : ∀ {t}, Gb k y t → ∃ i X, Mem (ch i X) t ∧ k ≤ i ∧ (y = X ∨ Gb k y X)
  | nil, h => h.elim
  | cons i X R, h => by
    rcases h with h | h
    · exact ⟨i, X, .inl rfl, h⟩
    · obtain ⟨i, X, q, h⟩ := gb_inv h; exact ⟨i, X, .inr q, h⟩
theorem gi_gb {k} {τ σ : CNF (Tm m)} (h : Gi (fun x => (ofLex x.1).1) arg k τ σ) : Gb k (tt vl σ.1) (tt vl τ.1) := by
  induction h with
  | @mk τ y h q => exact gb_mem (k := (ofLex y.1).1) (X := (ofLex y.1).2) q (.inl (tt_arg y)) (mem_tt.2 ⟨y, h, rfl⟩)
  | @go τ y σ h q _ ih => exact gb_mem (k := (ofLex y.1).1) (X := (ofLex y.1).2) q (.inr (tt_arg y ▸ ih)) (mem_tt.2 ⟨y, h, rfl⟩)
theorem gb_gi {k y} : ∀ n (τ : CNF (Tm m)), sz (tt vl τ.1) ≤ n → Gb k y (tt vl τ.1) → ∃ σ, y = tt vl σ.1 ∧ Gi (fun x => (ofLex x.1).1) arg k τ σ := by
  intro n
  induction n with
  | zero =>
    intro τ h g
    have := gb_sz g; omega
  | succ n ih =>
    intro τ h g
    obtain ⟨i, X, q, l, g⟩ := gb_inv g
    obtain ⟨z, hz, e⟩ := mem_tt.1 q
    have e2 : (ofLex z.1).1 = i := by change (ofLex (vl z)).1 = i; rw [e]; rfl
    have e1 : tt vl (arg z).1 = X := by rw [tt_arg]; change (ofLex (vl z)).2 = X; rw [e]; rfl
    rcases g with rfl | g
    · exact ⟨arg z, e1.symm, .mk hz (by rw [e2]; exact l)⟩
    · have := RoadFootTermMap.sz_mem q
      obtain ⟨σ, a, b⟩ := ih (arg z) (by rw [e1]; omega) (by rw [e1]; exact g)
      exact ⟨σ, a, .go hz (by rw [e2]; exact l) b⟩
/-- **The terms written out are a model of the axioms.** -/
noncomputable def lit (m : ℕ) : Bz m (Tm m) where
  lv x := (ofLex x.1).1
  arg := arg
  lt_iff x y := by
    rw [← (tt_mono vl_mono).lt_iff_lt]
    change x.1 < y.1 ↔ _
    rw [tt_arg, tt_arg]; exact Prod.Lex.lt_iff
  nf x σ h := by
    rw [← (tt_mono vl_mono).lt_iff_lt]
    have := gi_gb h
    beta_reduce
    rw [tt_arg] at this ⊢; exact x.2.2.1.2 _ this
  ex k hk τ h := by
    refine ⟨⟨ch k (tt vl τ.1), hk, ⟨tt_nb τ, fun y g => ?_⟩, tt_he τ.1⟩, rfl, ?_⟩
    · have g0 : Gb k y (tt vl τ.1) := g
      obtain ⟨σ, rfl, g1⟩ := gb_gi _ τ le_rfl g0
      exact (tt_mono vl_mono) (h σ g1)
    · exact (tt_mono vl_mono).injective (tt_arg _)
  wf := Subrelation.wf (r := InvImage (· < ·) fun x : Tm m => sz (ofLex x.1).2)
    (fun {y x} h => by
      have : Mem (ch (ofLex y.1).1 (ofLex y.1).2) (tt vl (arg x).1) := mem_tt.2 ⟨y, h, rfl⟩
      rw [tt_arg] at this
      exact RoadFootTermMap.sz_mem this) (InvImage.wf _ Nat.lt_wfRel.wf)
theorem lit_le (x : Tm m) : (lit m).lv x ≤ m := x.2.1
theorem he_kinds {t} (h : He m t) : ∀ k X, Mem (ch k X) t → k ≤ m := fun k X q => (he_iff.1 h k X q).1
theorem gb_he {k y} : ∀ {t}, He m t → Gb k y t → He m y
  | nil, _, h => h.elim
  | cons i X R, h, g => by
    rcases g with ⟨_, rfl | g⟩ | g
    exacts [h.2.1, gb_he h.2.1 g, gb_he h.2.2 g]
theorem he_lt {t X R} (h : He m t) : t < cons (m + 1) X R := by
  cases t with
  | nil => exact nil_lt' _ _ _
  | cons k _ _ => exact cons_lt.2 (.inl (Nat.lt_succ_of_le h.1))
/-- `D_k a ↦ D_0 (D_(m+1) 0 + D_k a)`. -/
def up (x : Tm m) : T := cons 0 (cons (m + 1) nil (cons (ofLex x.1).1 (ofLex x.1).2 nil)) nil
theorem up_ot (x : Tm m) : Ot (up x) := by
  obtain ⟨c, h1, h2, h3⟩ := x
  refine ⟨⟨⟨⟨⟨trivial, fun _ h => h.elim⟩, fun k' X' q => .inl ?_, h2, fun _ _ h => h.elim, trivial⟩, fun y g => ?_⟩, fun _ _ h => h.elim, trivial⟩, fun k X q => ?_⟩
  · rcases mem_cons'.1 q with q | q
    · rw [q.1]; exact Nat.lt_succ_of_le h1
    · exact q.elim
  · rcases g with ⟨_, rfl | g⟩ | ⟨_, rfl | g⟩ | g
    exacts [nil_lt' _ _ _, g.elim, he_lt h3, he_lt (gb_he h3 g), g.elim]
  · exact (mem_cons'.1 q).elim And.left False.elim
instance : WellFoundedLT (Tm m) := ⟨Subrelation.wf (r := InvImage (· < ·) fun x : Tm m => (⟨up x, up_ot x⟩ : Terms))
  (fun {x y} h => by
    have h : x.1 < y.1 := h
    refine (cons_lt.2 (.inr ⟨rfl, .inl (cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩))⟩) : up x < up y)
    exact cn_lt.2 (.inl h)) (InvImage.wf _ wellFounded_lt)⟩

/-! ## Order types -/
theorem type_le_of {Y : Type} [LinearOrder Y] [WellFoundedLT Y] {f : Y → Ordinal.{0}} (hf : StrictMono f) {β} (h : ∀ y, f y < β) : typeLT Y ≤ β := by
  refine not_lt.1 fun c => ?_
  obtain ⟨y, e⟩ := typein_surj (α := Y) (· < ·) c
  have : ∀ y, typein (α := Y) (· < ·) y ≤ f y := fun y => by
    induction y using WellFoundedLT.induction with
    | _ y ih =>
      refine le_of_forall_lt fun o ho => ?_
      obtain ⟨z, rfl⟩ := typein_surj (α := Y) (· < ·) (ho.trans (typein_lt_type _ y))
      have l : z < y := (typein_lt_typein (α := Y) (· < ·)).1 ho
      exact (ih z l).trans_lt (hf l)
  exact absurd ((e ▸ this y).trans_lt (h y)) (lt_irrefl _)
theorem osl_type {Y : Type} [LinearOrder Y] [WellFoundedLT Y] : ∀ l : List Y, osl l < ω ^ typeLT Y
  | [] => opow_pos _ omega0_pos
  | y :: l => isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).2 (typein_lt_type _ y)) (osl_type l)

/-! ## Bounds 0 above -/
/-- `e` times `D_k 0`. -/
def reps (k : ℕ) : ℕ → T | 0 => nil | e + 1 => cons k nil (reps k e)
noncomputable def mm (K : ℕ) (i : ℕ) : ℕ∞ := if i ≤ K then ⊤ else 0
theorem bd_mm (K) : Bd (mm K) = RoadFootReachMono.Max (Set.Iic K) := by
  funext i A C; exact propext (bd_max (fun i h => if_neg h) (fun i h => if_pos h) i A C)
theorem R_Rz (K w) : RoadFootBoundOne.R (mm K) w = RoadFootZerosSize.Rz K w := by
  have q := bd_mm K
  unfold RoadFootBoundOne.R RoadFootZerosSize.Rz; congr 1; rw [q]
/-- The rank of 0 (n + 2) is an ε-number. -/
theorem start_eps (K n) : ω ^ RoadFootBoundOne.R (mm K) (start n) = RoadFootBoundOne.R (mm K) (start n) := by
  have key : ∀ β < RoadFootBoundOne.R (mm K) (start n), β + 1 < RoadFootBoundOne.R (mm K) (start n) ∧ ω ^ β < RoadFootBoundOne.R (mm K) (start n) := by
    intro β h
    obtain ⟨v, s, l⟩ := RoadFootBoundOne.lt_R h
    have kv : Kd n v := by
      have s : Step (RoadFootReachMono.Max (Set.Iic K)) (start n) v := bd_mm K ▸ s
      obtain ⟨k, rfl⟩ := RoadFootTwoAll.start_step s rfl
      refine ⟨trivial, Nat.zero_le _, ?_⟩
      clear * -
      induction k with
      | zero => exact trivial
      | succ k ih => exact ⟨trivial, le_rfl, ih⟩
    have b : RoadFootBoundOne.R (mm K) (F.pt F.nil 0 v) < RoadFootBoundOne.R (mm K) (start n) := by
      rw [R_Rz, R_Rz]; exact RoadFootZerosSize.below_start ⟨trivial, Nat.zero_le _, kv⟩
    have a := RoadFootBoundOne.add0 (m := mm K) v F.nil
    rw [RoadFootBoundOne.R_nil, zero_add] at a
    have c : RoadFootBoundOne.R (mm K) v < RoadFootBoundOne.R (mm K) (F.pt F.nil 0 (F.pt v 0 F.nil)) :=
      (RoadFootBoundOne.R_era [] v 0 F.nil).trans_le (RoadFootBoundOne.R_in _ _)
    refine ⟨(Order.add_one_le_of_lt (l.trans_lt c)).trans_lt ?_, ((opow_le_opow_right omega0_pos l).trans a).trans_lt b⟩
    rw [R_Rz, R_Rz]; exact RoadFootZerosSize.below_start ⟨trivial, Nat.zero_le _, kv, Nat.zero_le _, trivial⟩
  have pos : 0 < RoadFootBoundOne.R (mm K) (start n) := zero_le.trans_lt (RoadFootBoundOne.R_era (m := mm K) [] F.nil 0 (F.pt F.nil (n + 1) F.nil))
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  refine (opow_le_of_isSuccLimit omega0_ne_zero (RoadFootRankLow.lim_of pos fun b h => ⟨_, (key b h).1, lt_add_one _⟩)).2 fun b h => (key b h).2.le
/-- **Bounds 0 above the last bound ≥ 2: the rank of the start word is that of a word without bounds.** Here K = κ + 1. -/
theorem zeros_eq (κ e : ℕ) {m : ℕ → ℕ∞} (h2 : ∀ i, 0 < i → i ≤ κ + 1 → 2 ≤ m i) (h0 : ∀ i, κ + 1 < i → m i = 0) :
    (ends_bd m (start (κ + 1 + e))).rank = (ends (word (cons 0 (cons (κ + 2) (reps (κ + 2) e) nil) nil))).rank := by
  let Bl := lit (κ + 1 + 1)
  have hB : ∀ x, Bl.lv x ≤ κ + 1 + 1 := lit_le
  have h := fun {m : ℕ → ℕ∞} => RoadFootZerosSize.start_eq (B := Bl) (hB := hB) e (m := m)
  rw [h h2 h0]
  have al : typeLT (RoadFootZerosUp.Ze Bl hB e) = RoadFootBoundOne.R (mm (κ + 1)) (start (κ + 1 + e)) :=
    (h (m := mm (κ + 1)) (fun i _ q => by unfold mm; rw [if_pos q]; exact le_top) (fun i q => if_neg (not_le.2 q))).symm
  clear h
  have t0 : (Bl.tp hB nl).1 = ch (κ + 2) nil := by
    have a : (ofLex (Bl.tp hB nl).1).1 = κ + 2 := Bl.lv_tp hB nl
    have b : arg (Bl.tp hB nl) = nl := Bl.arg_tp hB nl
    have c := tt_arg (Bl.tp hB nl)
    rw [b] at c
    exact Prod.ext a c.symm
  have t1 : (Bl.tp hB (RoadFootZerosUp.om Bl hB e)).1 = ch (κ + 2) (reps (κ + 2) e) := by
    have a : (ofLex (Bl.tp hB (RoadFootZerosUp.om Bl hB e)).1).1 = κ + 2 := Bl.lv_tp hB _
    have b : arg (Bl.tp hB (RoadFootZerosUp.om Bl hB e)) = _ := Bl.arg_tp hB _
    have c := tt_arg (Bl.tp hB (RoadFootZerosUp.om Bl hB e))
    rw [b] at c
    refine Prod.ext a (c.symm.trans ?_)
    change tt vl (List.replicate e (Bl.tp hB nl)) = reps (κ + 2) e
    clear a b c al
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [List.replicate_succ, tt, ih]
      change cons (ofLex (Bl.tp hB nl).1).1 (ofLex (Bl.tp hB nl).1).2 _ = _
      rw [t0]; rfl
  set TH : T := cons (κ + 2) (reps (κ + 2) e) nil with hTH
  have ze : ∀ x : Tm (κ + 1 + 1), Bl.arg x < sg (Bl.tp hB (RoadFootZerosUp.om Bl hB e)) ↔ (ofLex x.1).2 < TH := fun x => by
    rw [← (tt_mono vl_mono).lt_iff_lt]
    change tt vl (arg x).1 < tt vl [_] ↔ _
    rw [tt_arg]
    change _ < cons (ofLex (Bl.tp hB (RoadFootZerosUp.om Bl hB e)).1).1 (ofLex (Bl.tp hB (RoadFootZerosUp.om Bl hB e)).1).2 nil ↔ _
    rw [t1]; rfl
  have reK : ∀ k X, Mem (ch k X) (reps (κ + 2) e) → k = κ + 2 ∧ X = nil := by
    clear * -
    induction e with
    | zero => exact fun _ _ h => h.elim
    | succ e ih => exact fun k X h => (mem_cons'.1 h).elim id (ih k X)
  have hTB : Ot (cons 0 TH nil) := by
    have reN : Nb (reps (κ + 2) e) := nb_iff.2 ⟨by
      clear * -
      induction e with
      | zero => trivial
      | succ e ih =>
        refine ⟨fun k X h => ?_, ih⟩
        have : ∀ {e}, Mem (ch k X) (reps (κ + 2) e) → k = κ + 2 ∧ X = nil := fun {e} => by
          induction e with
          | zero => exact fun h => h.elim
          | succ e ih => exact fun h => (mem_cons'.1 h).elim id ih
        exact .inr ⟨(this h).1, (this h).2.le⟩, fun k X h => by obtain ⟨rfl, rfl⟩ := reK k X h; exact ⟨trivial, fun _ h => h.elim⟩⟩
    have gr : ∀ {k y}, Gb k y (reps (κ + 2) e) → y = nil := fun g => by
      obtain ⟨i, X, q, _, g⟩ := gb_inv g
      obtain ⟨rfl, rfl⟩ := reK i X q
      exact g.elim id False.elim
    have rl : reps (κ + 2) e < TH := by
      cases e with
      | zero => exact nil_lt' _ _ _
      | succ e => exact cons_lt.2 (.inr ⟨rfl, .inl (nil_lt' _ _ _)⟩)
    have br : B (κ + 2) (reps (κ + 2) e) := ⟨reN, fun y g => by
      have := gr g
      subst this
      cases e with
      | zero => exact g.elim
      | succ e => exact nil_lt' _ _ _⟩
    refine ⟨⟨⟨⟨br, fun _ _ h => h.elim, trivial⟩, fun y g => ?_⟩, fun _ _ h => h.elim, trivial⟩, fun k X q => (mem_cons'.1 q).elim And.left False.elim⟩
    rcases g with ⟨_, rfl | g⟩ | g
    · exact rl
    · rw [gr g]; exact nil_lt' _ _ _
    · exact g.elim
  rw [rank_word hTB]
  refine le_antisymm ?_ ?_
  · refine type_le_iff'.2 ⟨(OrderEmbedding.ofStrictMono (fun x : RoadFootZerosUp.Ze Bl hB e =>
      (⟨⟨cons 0 (ofLex x.1.1).2 nil, ⟨?_, fun _ _ h => h.elim, trivial⟩, fun k X q => (mem_cons'.1 q).elim And.left False.elim⟩,
        cons_lt.2 (.inr ⟨rfl, .inl ((ze x.1).1 x.2.2)⟩)⟩ : {t : Terms // t.1 < cons 0 TH nil})) fun x y h => ?_).ltEmbedding⟩
    · have a := x.1.2.2.1
      rwa [show (ofLex x.1.1).1 = 0 from x.2.1] at a
    · have h : x.1.1 < y.1.1 := h
      rcases Prod.Lex.lt_iff.1 h with h | h
      · exact absurd h (by rw [show (ofLex x.1.1).1 = 0 from x.2.1, show (ofLex y.1.1).1 = 0 from y.2.1]; exact lt_irrefl _)
      · exact (cons_lt.2 (.inr ⟨rfl, .inl h.2⟩) : cons 0 _ nil < cons 0 _ nil)
  · have ep := start_eps (κ + 1) (κ + 1 + e)
    rw [← al] at ep
    rw [← ep]
    let gg : RoadFootZerosUp.Ze Bl hB e → Ch := fun x => x.1.1
    have hg : StrictMono gg := fun _ _ h => h
    have kin : ∀ {t}, t < TH → Fa t → ∀ k X, Mem (ch k X) t → k ≤ κ + 1 + 1 := fun {t} l f k X q => by
      cases t with
      | nil => exact q.elim
      | cons a Z R =>
        have ha : a ≤ κ + 2 := by rcases cons_lt.1 l with l | l <;> omega
        rcases mem_cons'.1 q with q | q
        · omega
        · have := f.1 k X q; omega
    have nbg : ∀ {t y k}, Nb t → Gb k y t → Nb y := fun {t} => by
      induction t with
      | nil => exact fun _ h => h.elim
      | cons i X R i1 i2 =>
        intro y k h g
        rcases g with ⟨_, rfl | g⟩ | g
        exacts [h.1.1, i1 h.1.1 g, i2 h.2.2 g]
    have hee : ∀ {t : T}, (∀ k X, Mem (ch k X) t → k ≤ κ + 1 + 1) → (∀ y, Gb 0 y t → ∀ k X, Mem (ch k X) y → k ≤ κ + 1 + 1) → He (κ + 1 + 1) t := fun {t} => by
      induction t with
      | nil => exact fun _ _ => trivial
      | cons i X R i1 i2 =>
        exact fun h h' => ⟨h i X (.inl rfl), i1 (h' X (.inl ⟨Nat.zero_le _, .inl rfl⟩)) fun y g => h' y (.inl ⟨Nat.zero_le _, .inr g⟩),
          i2 (fun k X q => h k X (.inr q)) fun y g => h' y (.inr g)⟩
    have ex : ∀ t : {t : Terms // t.1 < cons 0 TH nil}, ∃ l : CNF (RoadFootZerosUp.Ze Bl hB e), tt gg l.1 = t.1.1 := by
      rintro ⟨⟨t, ht⟩, l⟩
      refine ex_tt hg (nb_fa ht.1) fun k X q => ?_
      obtain rfl := ht.2 k X q
      have hX : B 0 X := nb_mem ht.1 q
      have lX : X < TH := by
        cases t with
        | nil => exact q.elim
        | cons a Z R =>
          have ha := ht.2 a Z (.inl rfl)
          subst ha
          have l : Z < TH := by
            rcases cons_lt.1 l with l | ⟨_, l | ⟨_, l⟩⟩
            exacts [absurd l (lt_irrefl _), l, absurd l (not_lt_nil _)]
          rcases mem_cons'.1 q with q | q
          · rw [q.2]; exact l
          · rcases ht.1.2.1 0 X q with c | c
            exacts [absurd c (lt_irrefl _), c.2.trans_lt l]
      have hh : He (κ + 1 + 1) X := hee (kin lX (nb_fa hX.1)) fun y g => kin ((hX.2 y g).trans lX) (nb_fa (nbg hX.1 g))
      exact ⟨⟨⟨ch 0 X, Nat.zero_le _, hX, hh⟩, rfl, (ze _).2 lX⟩, rfl⟩
    refine type_le_of (f := fun t => os (ex t).choose) (fun a b h => os_mono ?_) fun t => osl_type _
    rw [← (tt_mono hg).lt_iff_lt]
    rw [(ex a).choose_spec, (ex b).choose_spec]; exact h
end LogicUnity.CrossRepo.RoadFootTermSizes
