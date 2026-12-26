import LogicUnity.CrossRepo.RoadFootOnesUp
import LogicUnity.CrossRepo.RoadFootOnesLow
import LogicUnity.CrossRepo.RoadFootTermSizes

/-!
# Lists of bounds that end in 0 and 1: the exact size

A general system, one row of letters, changed at the end only: the kinds 1, …, K have no bound (K = 0 is allowed), the kinds K + 1, …, N have the
bounds 0 and 1 in any order, at least one of them 1. Let c be the number of bounds 1 and e the number of bounds 0 behind the last 1.
`size`: **the word 0 (N + 2) has the rank of the word 0 T(E^(e+1)) without bounds**, T = K + 1, E = T (T^c); as a term D_0 (Ω^(Ω^c · (1 + e))),
Ω = D_(K+1) 0. So a bound 0 before a later bound 1 does not count. `none_one`: bounds (none, 1), the word 0 4 has the rank of 0 3 6 9;
`one_one`: bounds (1, 1), the word 0 4 has the rank of 0 2 4 6 6. `size_le`: "at most" for any bounds on the kinds 1, …, K.

The upper half is `RoadFootOnesUp.start_le`, read in written terms (`RoadFootTermSizes.lit`), the lower half `RoadFootOnesLow.start_ge`.
-/

namespace LogicUnity.CrossRepo.RoadFootOnesSize
open RoadFootRowOrder (T Ch ch cn cn_lt Mem not_lt_nil sz ch_lt)
open RoadFootRowOrder.T RoadFootTermMap RoadFootTermRank RoadFootTermSizes RoadFootTermSelf Ordinal
open RnDilatorIteratedCollapse (CNF cnf_lt_iff)
open RoadFootBuchholz (Bz Gi nl sg os osl os_mono pw pl os_pl os_sg pw_abs osl_lt mem_pl)
open RoadFootBuchholz.Bz
open RoadFootZerosUp (om)
open RoadFootReachMono RoadFootReachEnds
open RoadFootReachCount (Kd)
open RoadFootRankNest (kd_plug)
open RoadFootTwoAll (start)
open RoadFootOnesUp (Nu Bds ofs Ze)
open RoadFootOnesLow (Kp tw ew)

/-! ### Only the kinds up to N count -/
theorem congr_le {m m' : ℕ → ℕ∞} {N} (h : ∀ i, 0 < i → i ≤ N → m i = m' i) {w} (a : Acc (Dn (Bd m)) w) (hw : Kd N w) : a.rank ≤ (ends_bd m' w).rank := by
  induction a with
  | intro w a ih =>
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ((ih v s (RoadFootOnesUp.kd_step' s hw)).trans_lt (Acc.rank_lt_of_rel (ends_bd m' w) (r := Dn (Bd m')) ?_))
    cases s with
    | top => exact .top _
    | zero P j B S k => exact .zero P j B S k
    | go A B S i k q =>
      obtain ⟨_, _, h3, _⟩ := kd_plug.1 hw
      have e := h (i + 1) (Nat.succ_pos i) h3
      exact .go A B S i k ⟨q.1, e ▸ q.2.1, fun f C e' l => (q.2.2 f C e' l).trans e⟩
theorem start_congr_le {m m' : ℕ → ℕ∞} {N} (h : ∀ i, 0 < i → i ≤ N → m i = m' i) : (ends_bd m (start N)).rank ≤ (ends_bd m' (start N)).rank := by
  rw [Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨v, s⟩ => ?_
  obtain ⟨k, rfl⟩ := RoadFootOnesUp.start_st s
  have hk : ∀ k, Kd N (it F.nil N [] k) := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨trivial, le_rfl, ih⟩
  refine Order.succ_le_of_lt ((congr_le h _ (w := F.pt F.nil 0 (it F.nil N [] k)) ⟨trivial, Nat.zero_le _, hk k⟩).trans_lt (Acc.rank_lt_of_rel (ends_bd m' _) (r := Dn (Bd m')) ?_))
  exact .go [] [(F.nil, 0)] F.nil N k ⟨by simp, by simp, fun f B' e h => by cases e; simp at h⟩
theorem start_congr {m m' : ℕ → ℕ∞} {N} (h : ∀ i, 0 < i → i ≤ N → m i = m' i) : (ends_bd m (start N)).rank = (ends_bd m' (start N)).rank :=
  le_antisymm (start_congr_le h) (start_congr_le fun i h1 h2 => (h i h1 h2).symm)

/-! ### Counting the bounds 1 -/
open Classical in
/-- The number of bounds 1 on the kinds K + 1, …, i. -/
noncomputable def nu (K : ℕ) (m : ℕ → ℕ∞) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if K ≤ i ∧ m (i + 1) = 1 then nu K m i + 1 else nu K m i
theorem nu_one {K m i} (h : K ≤ i) (h' : m (i + 1) = 1) : nu K m (i + 1) = nu K m i + 1 := if_pos ⟨h, h'⟩
theorem nu_no {K m i} (h' : m (i + 1) ≠ 1) : nu K m (i + 1) = nu K m i := if_neg fun h => h' h.2
instance nu_nu (K m) : Nu K (nu K m) where
  z k := by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro h; rw [nu, if_neg (by omega)]; exact ih (by omega)
  mono := monotone_nat_of_le_succ fun i => by rw [nu]; split_ifs <;> omega
/-- The kinds with the bound 1, one after the other. -/
theorem ex_kinds (K : ℕ) (m : ℕ → ℕ∞) : ∀ q, K ≤ q → ∃ κ : ℕ → ℕ, StrictMono κ ∧ (∀ j ≤ K, κ j = j) ∧ (∀ j, K < j → j ≤ K + nu K m q → m (κ j) = 1) ∧ κ (K + nu K m q) ≤ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => exact ⟨id, strictMono_id, fun _ _ => rfl, fun j h h' => by rw [(nu_nu K m).z K le_rfl] at h'; omega, by rw [(nu_nu K m).z K le_rfl]; exact le_rfl⟩
  | succ q hq ih =>
    obtain ⟨κ, h1, h2, h3, h4⟩ := ih
    by_cases h : m (q + 1) = 1
    · rw [nu_one hq h]
      refine ⟨fun j => if j ≤ K + nu K m q then κ j else q + 1 + (j - (K + nu K m q + 1)), strictMono_nat_of_lt_succ fun j => ?_, fun j hj => ?_, fun j a b => ?_, ?_⟩
      · by_cases c : j + 1 ≤ K + nu K m q
        · simp only [c, (Nat.le_succ j).trans c, if_true]; exact h1 (Nat.lt_succ_self j)
        · by_cases c' : j ≤ K + nu K m q
          · simp only [c, c', if_true, if_false]
            have := h1.monotone c'; omega
          · simp only [c, c', if_false]; omega
      · simp only [show j ≤ K + nu K m q by omega, if_true]; exact h2 j hj
      · by_cases c : j ≤ K + nu K m q
        · simp only [c, if_true]; exact h3 j a c
        · simp only [c, if_false]; rw [show q + 1 + (j - (K + nu K m q + 1)) = q + 1 by omega]; exact h
      · simp only [show ¬ K + (nu K m q + 1) ≤ K + nu K m q by omega, if_false]; omega
    · rw [nu_no h]; exact ⟨κ, h1, h2, h3, h4.trans (Nat.le_succ q)⟩
theorem ex_kp {K : ℕ} {m : ℕ → ℕ∞} {p e : ℕ} (hp : K ≤ p) (h1 : ∀ i, 0 < i → i ≤ K → m i = ⊤) (hp1 : m (p + 1) = 1) (h0 : ∀ i, p + 1 < i → i ≤ p + 1 + e → m i = 0) :
    ∃ κ, Kp K (nu K m (p + 1)) e κ m ∧ κ (K + nu K m (p + 1) + e) ≤ p + 1 + e := by
  obtain ⟨κ, k1, k2, k3, k4⟩ := ex_kinds K m p hp
  rw [nu_one hp hp1]
  set q := K + nu K m p with hq
  let κ' : ℕ → ℕ := fun j => if j ≤ q then κ j else p + 1 + (j - (q + 1))
  have a1 : ∀ {j}, j ≤ q → κ' j = κ j := fun h => if_pos h
  have a2 : ∀ {j}, q < j → κ' j = p + 1 + (j - (q + 1)) := fun h => if_neg (by omega)
  refine ⟨κ', ⟨strictMono_nat_of_lt_succ fun j => ?_, ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_⟩, ?_⟩
  · by_cases c : j + 1 ≤ q
    · rw [a1 c, a1 (by omega)]; exact k1 (Nat.lt_succ_self j)
    · by_cases c' : j ≤ q
      · rw [a1 c', a2 (by omega)]; have := k1.monotone c'; omega
      · rw [a2 (by omega), a2 (by omega)]; omega
  · rw [a1 (by omega)]; exact k2 0 (by omega)
  · rw [a1 (by omega), k2 j b]; exact h1 j a b
  · by_cases c : j ≤ q
    · rw [a1 c]; exact k3 j a c
    · rw [a2 (by omega), show p + 1 + (j - (q + 1)) = p + 1 by omega]; exact hp1
  · rw [a2 (by omega)]; exact h0 _ (by omega) (by omega)
  · rw [a2 (by omega)]; omega

/-! ### The exponent -/
section exp
variable {X : Type} [LinearOrder X] [WellFoundedLT X] {K : ℕ} (B : Bz (K + 1) X) (hB : ∀ x, B.lv x ≤ K + 1)
theorem pl_abs {v : CNF X} {y : X} (h : ∀ x ∈ v.1, x < y) : pl v (sg y) = sg y := os_mono.injective (by
  rw [os_pl, os_sg]; exact pw_abs (osl_lt _ h) le_rfl)
def rpl (n : ℕ) (y : X) : CNF X := ⟨List.replicate n y, List.pairwise_replicate.2 (.inr le_rfl)⟩
theorem rpl_s (n) (y : X) : pl (rpl n y) (sg y) = rpl (n + 1) y := os_mono.injective (by
  rw [os_pl, os_sg]
  induction n with
  | zero => change 0 + _ = _ + 0; rw [zero_add, add_zero]
  | succ n ih =>
    change pw y + os (rpl n y) + pw y = pw y + os (rpl (n + 1) y)
    rw [add_assoc, ih])
theorem mem_ofs' {ν i y} (h : y ∈ (ofs B hB ν i).1) : ∃ j < i, y = B.tp hB (om B hB (ν (K + 1 + j))) := by
  induction i with
  | zero => exact (nomatch h)
  | succ i ih =>
    rcases mem_pl _ h with h | h
    · obtain ⟨j, a, b⟩ := ih h; exact ⟨j, by omega, b⟩
    · exact ⟨i, Nat.lt_succ_self i, List.mem_singleton.1 h⟩
/-- Bounds 1 swallow what stood before; the exponent is Ω^c · (1 + e). -/
theorem ofs_eq {m : ℕ → ℕ∞} {p : ℕ} (hp : K ≤ p) (hp1 : m (p + 1) = 1) : ∀ e, (∀ i, p + 1 < i → i ≤ p + 1 + e → m i = 0) →
    ofs B hB (nu K m) (p + 1 + e - K) = rpl (e + 1) (B.tp hB (om B hB (nu K m (p + 1)))) := by
  intro e
  induction e with
  | zero =>
    intro _
    rw [show p + 1 + 0 - K = p - K + 1 by omega, ofs, show K + 1 + (p - K) = p + 1 by omega, pl_abs fun y hy => ?_]
    · rfl
    · obtain ⟨j, hj, rfl⟩ := mem_ofs' B hB hy
      refine (B.tp_lt hB).2 ?_
      have a : nu K m (K + 1 + j) ≤ nu K m p := (nu_nu K m).mono (by omega)
      have := RoadFootZerosUp.om_lt B hB (i := nu K m (K + 1 + j)) (j := nu K m (p + 1)) (v := nl) (fun y h => (nomatch h)) (by rw [nu_one hp hp1]; omega)
      rwa [RoadFootZerosDown.pl_nl] at this
  | succ e ih =>
    intro h
    have ih := ih fun i a b => h i a (by omega)
    rw [show p + 1 + (e + 1) - K = p + 1 + e - K + 1 by omega, ofs, ih, show K + 1 + (p + 1 + e - K) = p + 1 + (e + 1) by omega]
    have c : ∀ e', e' ≤ e + 1 → nu K m (p + 1 + e') = nu K m (p + 1) := fun e' => by
      induction e' with
      | zero => exact fun _ => rfl
      | succ e' i => exact fun l => by rw [← i (by omega)]; exact nu_no (i := p + 1 + e') (by rw [h (p + 1 + e' + 1) (by omega) (by omega)]; exact zero_ne_one)
    rw [c _ le_rfl]; exact rpl_s _ _
end exp

/-! ### Written terms -/
/-- n times D_k X. -/
def dls (k : ℕ) (X : T) : ℕ → T | 0 => T.nil | n + 1 => T.cons k X (dls k X n)
/-- D_0 (Ω^(Ω^c · (e + 1))), written out. -/
def exT (K c e : ℕ) : T := dls (K + 1) (dls (K + 1) T.nil c) (e + 1)
def term (K c e : ℕ) : T := cons 0 (cons (K + 1) (exT K c e) T.nil) T.nil
section lit
variable {K : ℕ}
local notation "Bl" => lit (K + 1)
theorem hBl : ∀ x, (lit (K + 1)).lv x ≤ K + 1 := lit_le
theorem tp_val (τ : CNF (Tm (K + 1))) : ((Bl).tp hBl τ).1 = ch (K + 1) (tt vl τ.1) := by
  have a : (ofLex ((Bl).tp hBl τ).1).1 = K + 1 := (Bl).lv_tp hBl τ
  have b : arg ((Bl).tp hBl τ) = τ := (Bl).arg_tp hBl τ
  have c := tt_arg ((Bl).tp hBl τ)
  rw [b] at c
  exact Prod.ext a c.symm
theorem tt_rpl {y : Tm (K + 1)} {X} (h : y.1 = ch (K + 1) X) : ∀ n, tt vl (rpl n y).1 = dls (K + 1) X n
  | 0 => rfl
  | n + 1 => by
    change cons (ofLex y.1).1 (ofLex y.1).2 (tt vl (rpl n y).1) = _
    rw [tt_rpl h n, h]; rfl
theorem tp_term (c e) : ((Bl).tp hBl (rpl (e + 1) ((Bl).tp hBl (om Bl hBl c)))).1 = ch (K + 1) (exT K c e) := by
  rw [tp_val]
  refine congrArg _ (tt_rpl ?_ (e + 1))
  rw [tp_val]
  exact congrArg _ (tt_rpl (tp_val nl) c)
theorem term_ot (c e) : Ot (term K c e) := by
  set y := (Bl).tp hBl (om Bl hBl c) with hy
  set x := (Bl).tp hBl (rpl (e + 1) y) with hx
  have lx : (Bl).lv x = K + 1 := (Bl).lv_tp hBl _
  have ly : (Bl).lv y = K + 1 := (Bl).lv_tp hBl _
  have ax : (Bl).arg x = rpl (e + 1) y := (Bl).arg_tp hBl _
  have ay : (Bl).arg y = om Bl hBl c := (Bl).arg_tp hBl _
  have hax : (Bl).arg x < sg x := (Bl).arg_lt hBl _ lx
  obtain ⟨z, hz1, hz2⟩ := (Bl).ex 0 (Nat.zero_le _) (sg x) fun σ g => by
    cases g with
    | mk a _ => rw [List.mem_singleton.1 a]; exact hax
    | go a _ g =>
      rw [List.mem_singleton.1 a, ax] at g
      have hyx : y ∈ ((Bl).arg x).1 := by rw [ax]; exact List.mem_cons_self
      cases g with
      | mk a _ => rw [List.eq_of_mem_replicate a]; exact ((Bl).nf x _ (.mk hyx (by omega))).trans hax
      | go a _ g => rw [List.eq_of_mem_replicate a, ay] at g; rw [RoadFootOnesUp.om_gi g]; exact RoadFootBuchholz.nl_lt_sg _
  have e1 : (ofLex z.1).2 = cons (K + 1) (exT K c e) T.nil := by
    have := tt_arg z
    rw [show arg z = sg x from hz2] at this
    rw [← this]
    change cons (ofLex x.1).1 (ofLex x.1).2 T.nil = _
    rw [hx, tp_term]; rfl
  have b := z.2.2.1
  rw [show (ofLex z.1).1 = 0 from hz1, e1] at b
  exact ⟨⟨b, fun _ _ h => h.elim, trivial⟩, fun k X q => (mem_cons'.1 q).elim And.left False.elim⟩
/-- The abstract size is at most the number of written terms below. -/
theorem ze_le {ν} [Nu K ν] {c e E} (h : ofs Bl hBl ν E = rpl (e + 1) ((Bl).tp hBl (om Bl hBl c))) :
    typeLT (Ze Bl hBl ν E) ≤ (ends (word (term K c e))).rank := by
  have ze : ∀ x : Tm (K + 1), (Bl).arg x < sg ((Bl).tp hBl (ofs Bl hBl ν E)) ↔ (ofLex x.1).2 < cons (K + 1) (exT K c e) T.nil := fun x => by
    rw [← (tt_mono vl_mono).lt_iff_lt]
    change tt vl (arg x).1 < tt vl [_] ↔ _
    rw [tt_arg, h]
    change _ < cons (ofLex ((Bl).tp hBl (rpl (e + 1) ((Bl).tp hBl (om Bl hBl c)))).1).1 (ofLex ((Bl).tp hBl (rpl (e + 1) ((Bl).tp hBl (om Bl hBl c)))).1).2 T.nil ↔ _
    rw [tp_term]; rfl
  rw [rank_word (term_ot c e)]
  refine type_le_iff'.2 ⟨(OrderEmbedding.ofStrictMono (fun x : Ze Bl hBl ν E =>
    (⟨⟨cons 0 (ofLex x.1.1).2 T.nil, ⟨?_, fun _ _ h => h.elim, trivial⟩, fun k X q => (mem_cons'.1 q).elim And.left False.elim⟩,
      cons_lt.2 (.inr ⟨rfl, .inl ((ze x.1).1 x.2.2)⟩)⟩ : {t : Terms // t.1 < term K c e})) fun x y h => ?_).ltEmbedding⟩
  · have a := x.1.2.2.1
    rwa [show (ofLex x.1.1).1 = 0 from x.2.1] at a
  · have h : x.1.1 < y.1.1 := h
    rcases Prod.Lex.lt_iff.1 h with h | h
    · exact absurd h (by rw [show (ofLex x.1.1).1 = 0 from x.2.1, show (ofLex y.1.1).1 = 0 from y.2.1]; exact lt_irrefl _)
    · exact (cons_lt.2 (.inr ⟨rfl, .inl h.2⟩) : cons 0 _ T.nil < cons 0 _ T.nil)
end lit
def pts (k : ℕ) (V : F) : ℕ → F | 0 => F.nil | n + 1 => F.pt (pts k V n) k V
theorem fo_dls {k X V} (h : fo X F.nil = V) : ∀ n j, fo (dls k X n) (pts k V j) = pts k V (n + j)
  | 0, j => by rw [Nat.zero_add]; rfl
  | n + 1, j => by
    change fo (dls k X n) (F.pt (pts k V j) k (fo X F.nil)) = _
    rw [h, show n + 1 + j = n + (j + 1) by omega]; exact fo_dls h n (j + 1)
theorem word_term (K c e) : word (term K c e) = F.pt F.nil 0 (F.pt F.nil (K + 1) (ew K c (e + 1))) := by
  have a : ∀ n, pts (K + 1) F.nil n = tw K n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pts, ih]; rfl
  have b : fo (dls (K + 1) T.nil c) F.nil = tw K c := by have := fo_dls (k := K + 1) (X := T.nil) (V := F.nil) rfl c 0; exact this.trans (a c)
  have d : ∀ n, pts (K + 1) (tw K c) n = ew K c n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pts, ih]; rfl
  have f : fo (dls (K + 1) (dls (K + 1) T.nil c) (e + 1)) F.nil = ew K c (e + 1) := by
    have := fo_dls (k := K + 1) b (e + 1) 0
    exact this.trans (d (e + 1))
  change F.pt F.nil 0 (F.pt F.nil (K + 1) (fo (dls (K + 1) (dls (K + 1) T.nil c) (e + 1)) F.nil)) = _
  exact congrArg _ (congrArg _ f)

/-! ### The size -/
variable {K p e : ℕ} {m : ℕ → ℕ∞}
open Classical in
/-- `m` up to N, no reach above. -/
noncomputable def cutm (K N : ℕ) (m : ℕ → ℕ∞) (i : ℕ) : ℕ∞ := if 0 < i ∧ i ≤ N then if i ≤ K then ⊤ else m i else 0
theorem cut_eq {N} (h1 : ∀ i, 0 < i → i ≤ K → m i = ⊤) (i) (h : 0 < i) (h' : i ≤ N) : cutm K N m i = m i := by
  unfold cutm; rw [if_pos ⟨h, h'⟩]; split_ifs with c
  · exact (h1 i h c).symm
  · rfl
theorem nu_congr {m' : ℕ → ℕ∞} : ∀ n, (∀ i, K < i → i ≤ n → m i = m' i) → nu K m n = nu K m' n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := nu_congr n fun i a b => h i a (by omega)
    unfold nu
    by_cases c : K ≤ n
    · rw [ih, h (n + 1) (by omega) le_rfl]
    · rw [if_neg (by omega), if_neg (by omega)]; exact ih
/-- **At most, for any bounds on the kinds 1, …, K.** The last bound 1 is at the kind p + 1. -/
theorem size_le (hp : K ≤ p) (h01 : ∀ i, K < i → i ≤ p + 1 → m i = 0 ∨ m i = 1) (hp1 : m (p + 1) = 1) (h0 : ∀ i, p + 1 < i → i ≤ p + 1 + e → m i = 0) :
    (ends_bd m (start (p + 1 + e))).rank ≤ (ends (word (term K (nu K m (p + 1)) e))).rank := by
  set m' := cutm K (p + 1 + e) m with hm'
  have a : ∀ i, K < i → i ≤ p + 1 + e → m' i = m i := fun i h h' => by rw [hm', cutm, if_pos ⟨by omega, h'⟩, if_neg (by omega)]
  have b : ∀ i, K < i → m' i = 0 ∨ m' i = 1 := fun i h => by
    by_cases c : i ≤ p + 1 + e
    · rw [a i h c]
      by_cases c' : i ≤ p + 1
      · exact h01 i h c'
      · exact .inl (h0 i (by omega) c)
    · exact .inl (if_neg (by omega))
  have t : ∀ i, 0 < i → i ≤ K → m' i = ⊤ := fun i h h' => by rw [hm', cutm, if_pos ⟨h, by omega⟩, if_pos h']
  -- first: greater bounds up to K, the same above
  let m1 : ℕ → ℕ∞ := fun i => if 0 < i ∧ i ≤ p + 1 + e then m i else 0
  have s1 : (ends_bd m (start (p + 1 + e))).rank = (ends_bd m1 (start (p + 1 + e))).rank := start_congr fun i h h' => (if_pos ⟨h, h'⟩).symm
  have s2 : (ends_bd m1 (start (p + 1 + e))).rank ≤ (ends_bd m' (start (p + 1 + e))).rank := by
    refine (RoadFootReachOne.less_reach1 (m := m1) (m' := m') (fun i => ?_) (fun i => ?_) (ends_bd m' _)).2
    · by_cases c : 0 < i ∧ i ≤ p + 1 + e
      · by_cases c' : i ≤ K
        · rw [t i c.1 c']; exact le_top
        · rw [a i (by omega) c.2]; exact le_of_eq (if_pos c)
      · rw [show m1 i = 0 from if_neg c]; exact zero_le
    · by_cases c : i ≤ K
      · rcases Nat.eq_zero_or_pos i with rfl | c0
        · exact .inl (if_neg (by omega))
        · exact .inr (.inr (t i c0 c))
      · exact (b i (by omega)).imp_right .inl
  have hb : Bds K (nu K m') m' := ⟨fun i h => t _ (Nat.succ_pos i) h, fun i h => (b (i + 1) (by omega)).imp_right fun q => ⟨q, by rw [nu_one h q]; exact Nat.lt_succ_self _⟩⟩
  have u := RoadFootOnesUp.start_le (lit (K + 1)) hBl (nu K m') (p + 1 + e - K) hb
  rw [show K + (p + 1 + e - K) = p + 1 + e by omega] at u
  have q1 : m' (p + 1) = 1 := by rw [a _ (by omega) (by omega)]; exact hp1
  have of := ofs_eq (lit (K + 1)) hBl (m := m') hp q1 e fun i h h' => by rw [a i (by omega) h']; exact h0 i h h'
  have := ze_le of
  rw [nu_congr (m := m') (m' := m) (p + 1) fun i h h' => a i h (by omega)] at this
  exact s1.trans_le (s2.trans (u.trans this))
/-- **The exact size.** No bound on the kinds 1, …, K, then bounds 0 and 1 in any order, the last bound 1 at the kind p + 1, then e bounds 0: the word
0 (p + e + 3) has the rank of the written term D_0 (Ω^(Ω^c · (1 + e))), read as a word without bounds; c is the number of bounds 1. -/
theorem size (hp : K ≤ p) (h1 : ∀ i, 0 < i → i ≤ K → m i = ⊤) (h01 : ∀ i, K < i → i ≤ p + 1 → m i = 0 ∨ m i = 1) (hp1 : m (p + 1) = 1)
    (h0 : ∀ i, p + 1 < i → i ≤ p + 1 + e → m i = 0) :
    (ends_bd m (start (p + 1 + e))).rank = (ends (word (term K (nu K m (p + 1)) e))).rank := by
  refine le_antisymm (size_le hp h01 hp1 h0) ?_
  let m1 : ℕ → ℕ∞ := fun i => if 0 < i ∧ i ≤ p + 1 + e then m i else 0
  have a : ∀ {i}, 0 < i → i ≤ p + 1 + e → m1 i = m i := fun h h' => if_pos ⟨h, h'⟩
  rw [start_congr (m := m) (m' := m1) fun i h h' => (a h h').symm, word_term, ← nu_congr (m := m1) (m' := m) (p + 1) fun i h h' => a (by omega) (by omega)]
  obtain ⟨κ, k1, k2⟩ := ex_kp (m := m1) (e := e) hp (fun i h h' => by rw [a h (by omega)]; exact h1 i h h') (by rw [a (by omega) (by omega)]; exact hp1)
    fun i h h' => by rw [a (by omega) h']; exact h0 i h h'
  refine RoadFootOnesLow.start_ge k1 (by rw [nu_one hp (by rw [a (by omega) (by omega)]; exact hp1)]; omega) (fun i => ?_) k2
  by_cases c : 0 < i ∧ i ≤ p + 1 + e
  · rw [a c.1 c.2]
    by_cases c1 : i ≤ K
    · exact .inr (.inr (h1 i c.1 c1))
    · by_cases c2 : i ≤ p + 1
      · exact (h01 i (by omega) c2).imp_right .inl
      · exact .inl (h0 i (by omega) c.2)
  · exact .inl (if_neg c)

/-- Bounds (none, 1): the word 0 4 has the rank of 0 3 6 9 without bounds. -/
theorem none_one (h1 : m 1 = ⊤) (h2 : m 2 = 1) :
    (ends_bd m (start 2)).rank = (ends (F.pt F.nil 0 (F.pt F.nil 2 (F.pt F.nil 2 (F.pt F.nil 2 F.nil))))).rank := by
  have := size (K := 1) (p := 1) (e := 0) (m := m) le_rfl (fun i a b => by rw [show i = 1 by omega]; exact h1) (fun i a b => .inr (by rw [show i = 2 by omega]; exact h2)) h2 fun i a b => by omega
  rw [nu_one le_rfl h2, (nu_nu 1 m).z 1 le_rfl, word_term] at this
  exact this
/-- Bounds (1, 1): the word 0 4 has the rank of 0 2 4 6 6 without bounds. -/
theorem one_one (h1 : m 1 = 1) (h2 : m 2 = 1) :
    (ends_bd m (start 2)).rank = (ends (F.pt F.nil 0 (F.pt F.nil 1 (F.pt F.nil 1 (F.pt (F.pt F.nil 1 F.nil) 1 F.nil))))).rank := by
  have := size (K := 0) (p := 1) (e := 0) (m := m) (Nat.zero_le _) (fun i a b => by omega) (fun i a b => .inr (by
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    exacts [h1, h2])) h2 fun i a b => by omega
  rw [nu_one (Nat.zero_le _) h2, nu_one le_rfl h1, (nu_nu 0 m).z 0 le_rfl, word_term] at this
  exact this
end LogicUnity.CrossRepo.RoadFootOnesSize
