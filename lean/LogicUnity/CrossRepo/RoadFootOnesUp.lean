import LogicUnity.CrossRepo.RoadFootZerosUp
import LogicUnity.CrossRepo.RoadFootRankLow

/-!
# Bounds 0 and 1 above the last kind without a bound: the upper half

A general system, one row of letters, changed at the end only. The kinds 1, …, K may have any bounds, the kinds above K have the bounds 0 and 1,
in any order. `start_le`: the word 0 (K + e + 2) has at most the size of the terms D_0 τ of Buchholz's notation with D_0, …, D_(K+1) and
τ < Ω^b, Ω = D_(K+1) 0. The exponent b starts at 1; a kind with the bound 0 adds the present power of Ω to b, a kind with the bound 1
takes b to the next power of Ω (`ofs`: in both cases one adds Ω^c, c the number of bounds 1 up to this kind, and the sum swallows).

The map. As in `RoadFootZerosUp`, but the contents of a point have one value for each kind i of the point they stand in, `oo W i`. A point of
kind k in the contents gives Ω^(ν (min k i)) · ω^(its entry), ν k the number of bounds 1 up to k. The entry of a point of kind k > K with contents Y
is D_K (M + Ω^(ofs k + oo Y k)). A last leaf with the bound 1 passes one point P k (·); behind it only `oo · k` falls and `oo · 0` may grow, but
the entry of the point P k (·) uses only `oo · k` (`lo_pass`).
-/

namespace LogicUnity.CrossRepo.RoadFootOnesUp
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal Set
open RnDilatorIteratedCollapse (CNF cnf_lt_iff)
open RoadFootTwoAll (start start_step)
open RoadFootRankNest (kd_plug kd_step)
open RoadFootBuchholz RoadFootBuchholz.Bz
open RoadFootZerosUp (gi_pos gi_pl pl_mono lt_pl_of Lw mx_le dn dn_spec H H_spec H_mono lt_H om om_succ om_le os_lw om_lt ma le_ma ma_or sd lt_of_arg arg_of_lt arg_le)

/-- ν counts bounds 1; there are none up to K. -/
class Nu (K : ℕ) (ν : ℕ → ℕ) : Prop where
  z : ∀ k ≤ K, ν k = 0
  mono : Monotone ν

variable {X : Type} [LinearOrder X] [WellFoundedLT X] {K : ℕ} (B : Bz (K + 1) X) (hB : ∀ x, B.lv x ≤ K + 1) (ν : ℕ → ℕ) [hν : Nu K ν]

/-! ### Grades -/
/-- Ω^a · ω^x. -/
noncomputable def gr : ℕ → X → X
  | 0, x => x
  | a + 1, x => B.tp hB (pl (om B hB a) (sg x))
omit [WellFoundedLT X] in
theorem lw_sg {x : X} (h : B.lv x ≤ K) : Lw B (sg x) := fun y hy => by rw [List.mem_singleton.1 hy]; exact h
theorem low_tp {x : X} (h : B.lv x ≤ K) (τ) : x < B.tp hB τ := (B.lt_iff _ _).2 (.inl (by rw [lv_tp]; omega))
theorem gr_lt {a b x y} (hx : B.lv x ≤ K) (h : a ≤ b) (l : x < y) : gr B hB a x < gr B hB b y := by
  rcases h.lt_or_eq with h | rfl
  · cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => exact low_tp B hB hx _
      | succ a => exact (B.tp_lt hB).2 ((om_lt B hB (lw_sg B hx) (by omega)).trans_le (le_pl' _ _))
  · cases a with
    | zero => exact l
    | succ a => exact (B.tp_lt hB).2 (pl_lt.2 (sg_lt l))
omit hν in
theorem gr_grade {a b x y} (hx : B.lv x ≤ K) (_ : B.lv y ≤ K) (h : a < b) : gr B hB a x < gr B hB b y := by
  cases b with
  | zero => omega
  | succ b =>
    cases a with
    | zero => exact low_tp B hB hx _
    | succ a => exact (B.tp_lt hB).2 ((om_lt B hB (lw_sg B hx) (by omega)).trans_le (le_pl' _ _))
theorem gr_bd {a b x} (hx : B.lv x ≤ K) (h : a ≤ b) : gr B hB a x < B.tp hB (om B hB b) := by
  cases a with
  | zero => exact low_tp B hB hx _
  | succ a => exact (B.tp_lt hB).2 (om_lt B hB (lw_sg B hx) (by omega))
/-- What the kinds up to K + i give to the exponent. -/
noncomputable def ofs : ℕ → CNF X
  | 0 => nl
  | i + 1 => pl (ofs i) (sg (B.tp hB (om B hB (ν (K + 1 + i)))))
omit hν in
theorem ofs_le {i j} (h : i ≤ j) : ofs B hB ν i ≤ ofs B hB ν j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_pl' _ _)
omit hν in
theorem mem_ofs {i y} (h : y ∈ (ofs B hB ν i).1) : ∃ a, y = B.tp hB (om B hB a) := by
  induction i with
  | zero => exact (nomatch h)
  | succ i ih =>
    rcases mem_pl _ h with h | h
    · exact ih h
    · exact ⟨_, List.mem_singleton.1 h⟩
theorem lt_sg_of {v : CNF X} {y : X} (h : ∀ x ∈ v.1, x < y) : v < sg y := os_mono.lt_iff_lt.1 (by rw [os_sg]; exact osl_lt _ h)
/-- Values of contents. -/
def Ow (o : ℕ → CNF X) : Prop := Lw B (o 0) ∧ ∀ k, ∀ y ∈ (o k).1, y < B.tp hB (om B hB (ν k))
/-- What the contents of a point of kind k give to its argument. -/
noncomputable def E (k : ℕ) (o : ℕ → CNF X) : X := if k ≤ K then H B hB (o 0) else B.tp hB (pl (ofs B hB ν (k - K - 1)) (o k))
omit hν in
theorem E_mono {k o o'} (h : Ow B hB ν o) (h' : Ow B hB ν o') (l0 : o 0 < o' 0) (l : o k < o' k) : E B hB ν k o < E B hB ν k o' := by
  unfold E; split_ifs
  · exact H_mono B hB h.1 h'.1 l0
  · exact (B.tp_lt hB).2 (pl_lt.2 l)
omit hν in
theorem E_mono' {k o o'} (hk : K < k) (l : o k < o' k) : E B hB ν k o < E B hB ν k o' := by
  unfold E; rw [if_neg (by omega), if_neg (by omega)]; exact (B.tp_lt hB).2 (pl_lt.2 l)
omit hν in
theorem E_bd {k e o} (h : Ow B hB ν o) (hk : k ≤ K + e) : E B hB ν k o < B.tp hB (ofs B hB ν e) := by
  unfold E; split_ifs with c
  · exact low_tp B hB (H_spec B hB _).1.le _
  · refine (B.tp_lt hB).2 (lt_of_lt_of_le ?_ (ofs_le B hB ν (by omega : k - K - 1 + 1 ≤ e)))
    have e : K + 1 + (k - K - 1) = k := by omega
    rw [ofs, e]
    exact pl_lt.2 (lt_sg_of (h.2 k))
omit hν in
theorem E_lt {i j o o'} (h : Ow B hB ν o) (l : i < j) (hj : K < j) : E B hB ν i o < E B hB ν j o' := by
  refine (E_bd B hB ν (e := j - K - 1) h (by omega)).trans_le ?_
  unfold E; rw [if_neg (by omega : ¬ j ≤ K)]
  exact (B.tp_mono hB).monotone (le_pl' _ _)

/-! ### The map -/
noncomputable def en (k : ℕ) (p : List X) (o : ℕ → CNF X) (q : List X) : X := dn B hB (min k K) (pl (ma B (min k K) (sd K k p ++ q)) (sg (E B hB ν k o)))
noncomputable def cod : F → (ℕ → CNF X) × List X
  | nil => (fun _ => nl, [])
  | pt S k Y => (fun i => pl ((cod S).1 i) (sg (gr B hB (ν (min k i)) (en B hB ν k (cod S).2 (cod Y).1 (cod Y).2))),
      en B hB ν k (cod S).2 (cod Y).1 (cod Y).2 :: ((cod S).2 ++ (cod Y).2.filter fun y => B.lv y < min k K))
/-- The value of W as contents of a point of kind i; `oo W 0` is the value of W as a word. -/
noncomputable def oo (W : F) : ℕ → CNF X := (cod B hB ν W).1
noncomputable def pp (W : F) : List X := (cod B hB ν W).2
/-- The entry of a point of kind k with contents Y, behind S. -/
noncomputable def ent (S : F) (k : ℕ) (Y : F) : X := en B hB ν k (pp B hB ν S) (oo B hB ν Y) (pp B hB ν Y)
omit hν in
theorem mem_pp {S k Y y} : y ∈ pp B hB ν (pt S k Y) ↔ y = ent B hB ν S k Y ∨ y ∈ pp B hB ν S ∨ y ∈ pp B hB ν Y ∧ B.lv y < min k K := by
  change y ∈ (_ :: (_ ++ _)) ↔ _
  rw [List.mem_cons, List.mem_append, List.mem_filter, decide_eq_true_iff]; rfl
/-- The parts that count for the entry. -/
def Cn (S : F) (k : ℕ) (Y : F) (y : X) : Prop := (K < k ∧ y ∈ pp B hB ν S) ∨ y ∈ pp B hB ν Y
theorem mem_cn {S k Y y} : y ∈ sd K k (pp B hB ν S) ++ pp B hB ν Y ↔ Cn B hB ν S k Y y := by
  unfold sd Cn
  split_ifs with h
  · simp [not_lt.2 h]
  · simp [not_le.1 h]

structure Inv (W : F) : Prop where
  lev : ∀ y ∈ pp B hB ν W, B.lv y ≤ K
  sub : ∀ k, ∀ y ∈ (oo B hB ν W k).1, ∃ a ≤ ν k, ∃ e ∈ pp B hB ν W, y = gr B hB a e
  nf : ∀ y ∈ pp B hB ν W, ∀ j ≤ B.lv y, ∀ σ, Gi B.lv B.arg j (B.arg y) σ → ∃ y' ∈ pp B hB ν W, j ≤ B.lv y' ∧ σ ≤ B.arg y'
variable {B hB ν}
theorem Inv.sub0 {W} (h : Inv B hB ν W) (y) (hy : y ∈ (oo B hB ν W 0).1) : y ∈ pp B hB ν W := by
  obtain ⟨a, ha, e, he, rfl⟩ := h.sub 0 y hy
  rw [hν.z 0 (Nat.zero_le _), Nat.le_zero] at ha
  subst ha; exact he
theorem Inv.lw {W} (h : Inv B hB ν W) : Ow B hB ν (oo B hB ν W) := ⟨fun y hy => h.lev y (h.sub0 y hy), fun k y hy => by
  obtain ⟨a, ha, e, he, rfl⟩ := h.sub k y hy
  exact gr_bd B hB (h.lev e he) ha⟩
theorem Inv.gi {W} (h : Inv B hB ν W) {j σ} (g : Gi B.lv B.arg j (oo B hB ν W 0) σ) : ∃ y' ∈ pp B hB ν W, j ≤ B.lv y' ∧ σ ≤ B.arg y' := by
  cases g with
  | mk a b => exact ⟨_, h.sub0 _ a, b, le_rfl⟩
  | go a b c => exact h.nf _ (h.sub0 _ a) _ b _ c
theorem om_gi {a j σ} (g : Gi B.lv B.arg j (om B hB a) σ) : σ = nl := by
  cases g with
  | mk a b => rw [List.eq_of_mem_replicate a, arg_tp]
  | go a b c => rw [List.eq_of_mem_replicate a, arg_tp] at c; exact absurd (gi_pos B c) (lt_irrefl _)
theorem E_gi {k j Y σ} (hY : Inv B hB ν Y) (hj : j ≤ K) (g : Gi B.lv B.arg j (sg (E B hB ν k (oo B hB ν Y))) σ) :
    (∀ M, B.mx K (oo B hB ν Y 0) ≤ M → σ < pl M (sg (E B hB ν k (oo B hB ν Y)))) ∨ ∃ y' ∈ pp B hB ν Y, j ≤ B.lv y' ∧ σ ≤ B.arg y' := by
  by_cases hk : k ≤ K
  · have e : E B hB ν k (oo B hB ν Y) = RoadFootZerosUp.E B hB k (oo B hB ν Y 0) := by unfold E RoadFootZerosUp.E; rw [if_pos hk, if_pos hk]
    rw [e] at g ⊢
    exact (RoadFootZerosUp.E_gi B hB hY.lw.1 hj g).imp_right hY.gi
  have e : E B hB ν k (oo B hB ν Y) = B.tp hB (pl (ofs B hB ν (k - K - 1)) (oo B hB ν Y k)) := if_neg hk
  rw [e] at g ⊢
  set x := B.tp hB (pl (ofs B hB ν (k - K - 1)) (oo B hB ν Y k)) with hx
  have lx : B.lv x = K + 1 := lv_tp B hB _
  have ax : B.arg x = pl (ofs B hB ν (k - K - 1)) (oo B hB ν Y k) := arg_tp B hB _
  have top : B.arg x < sg x := B.arg_lt hB _ lx
  have fin : ∀ {σ}, σ < sg x → ∀ M, B.mx K (oo B hB ν Y 0) ≤ M → σ < pl M (sg x) := fun h M _ => h.trans_le (le_pl _ _)
  have hi : ∀ y ∈ (B.arg x).1, B.lv y = K + 1 → B.arg y < sg x := fun y hy h => (B.nf x _ (.mk hy (by omega))).trans top
  have n0 : (nl : CNF X) < sg x := nl_lt_sg _
  cases g with
  | mk a b => rw [List.mem_singleton.1 a]; exact .inl (fin top)
  | go a b c =>
    rw [List.mem_singleton.1 a] at c
    have split : ∀ y ∈ (B.arg x).1, (B.lv y = K + 1 ∧ ∃ a, B.arg y = om B hB a) ∨ ∃ a, ∃ e ∈ pp B hB ν Y, y = gr B hB a e := fun y hy => by
      rw [ax] at hy
      rcases mem_pl _ hy with hy | hy
      · obtain ⟨a, rfl⟩ := mem_ofs B hB ν hy; exact .inl ⟨lv_tp B hB _, a, arg_tp B hB _⟩
      · obtain ⟨a, _, h⟩ := hY.sub k y hy; exact .inr ⟨a, h⟩
    cases c with
    | @mk _ y m l =>
      rcases split y m with ⟨h, _⟩ | ⟨a, e, he, h⟩
      · exact .inl (fin (hi y m h))
      · cases a with
        | zero => subst h; exact .inr ⟨_, he, l, le_rfl⟩
        | succ a => exact .inl (fin (hi y m (by rw [h]; exact lv_tp B hB _)))
    | @go _ y _ m l c =>
      rcases split y m with ⟨h, a, h'⟩ | ⟨a, e, he, h⟩
      · rw [h'] at c; rw [om_gi c]; exact .inl (fin n0)
      · cases a with
        | zero => subst h; exact .inr (hY.nf _ he _ l _ c)
        | succ a =>
          rw [h, gr, arg_tp] at c
          rcases gi_pl B c with c | c
          · rw [om_gi c]; exact .inl (fin n0)
          · cases c with
            | mk a b => rw [List.mem_singleton.1 a] at b ⊢; exact .inr ⟨_, he, b, le_rfl⟩
            | go a b c => rw [List.mem_singleton.1 a] at b c; exact .inr (hY.nf _ he _ b _ c)
theorem ent_gi {S k Y} (hS : Inv B hB ν S) (hY : Inv B hB ν Y) {j σ} (hj : j ≤ min k K)
    (g : Gi B.lv B.arg j (pl (ma B (min k K) (sd K k (pp B hB ν S) ++ pp B hB ν Y)) (sg (E B hB ν k (oo B hB ν Y)))) σ) :
    σ < pl (ma B (min k K) (sd K k (pp B hB ν S) ++ pp B hB ν Y)) (sg (E B hB ν k (oo B hB ν Y))) ∨
      ∃ y, Cn B hB ν S k Y y ∧ B.lv y < min k K ∧ j ≤ B.lv y ∧ σ ≤ B.arg y := by
  have dich : (∃ y, Cn B hB ν S k Y y ∧ j ≤ B.lv y ∧ σ ≤ B.arg y) → σ < pl (ma B (min k K) (sd K k (pp B hB ν S) ++ pp B hB ν Y)) (sg (E B hB ν k (oo B hB ν Y))) ∨
      ∃ y, Cn B hB ν S k Y y ∧ B.lv y < min k K ∧ j ≤ B.lv y ∧ σ ≤ B.arg y := by
    rintro ⟨y, h1, h2, h3⟩
    rcases lt_or_ge (B.lv y) (min k K) with q | q
    · exact .inr ⟨y, h1, q, h2, h3⟩
    · exact .inl ((h3.trans (le_ma B ((mem_cn B hB ν).2 h1) q)).trans_lt (lt_pl _ _))
  rcases gi_pl B g with g | g
  · rcases ma_or B (min k K) (sd K k (pp B hB ν S) ++ pp B hB ν Y) with e | ⟨y, h1, h2, e⟩
    · rw [e] at g; exact absurd (gi_pos B g) (lt_irrefl _)
    · rw [e] at g
      rcases (mem_cn B hB ν).1 h1 with ⟨q, h1⟩ | h1
      · obtain ⟨y', a, b, c⟩ := hS.nf y h1 j (hj.trans h2) σ g
        exact dich ⟨y', .inl ⟨q, a⟩, b, c⟩
      · obtain ⟨y', a, b, c⟩ := hY.nf y h1 j (hj.trans h2) σ g
        exact dich ⟨y', .inr a, b, c⟩
  · rcases E_gi hY (hj.trans (min_le_right _ _)) g with g | g
    · refine .inl (g _ ?_)
      rcases B.mx_or K (oo B hB ν Y 0) with e | g
      · rw [e]; exact nl_le _
      · obtain ⟨y', a, b, c⟩ := hY.gi g
        exact c.trans (le_ma B ((mem_cn B hB ν).2 (.inr a)) ((min_le_right _ _).trans b))
    · obtain ⟨y', a, b, c⟩ := g
      exact dich ⟨y', .inr a, b, c⟩
theorem ent_spec' {S k Y} (hS : Inv B hB ν S) (hY : Inv B hB ν Y) : B.lv (ent B hB ν S k Y) = min k K ∧
    B.arg (ent B hB ν S k Y) = pl (ma B (min k K) (sd K k (pp B hB ν S) ++ pp B hB ν Y)) (sg (E B hB ν k (oo B hB ν Y))) :=
  dn_spec B hB (B.ex _ ((min_le_right _ _).trans (Nat.le_succ K)) _ fun σ g => (ent_gi hS hY le_rfl g).resolve_right fun ⟨y, _, h1, h2, _⟩ => absurd h1 (not_lt.2 h2))
variable (B hB ν) in
theorem inv : ∀ W, Inv B hB ν W
  | nil => ⟨fun y h => (nomatch h), fun k y h => (nomatch h), fun y h => (nomatch h)⟩
  | pt S k Y => by
    have hS := inv S; have hY := inv Y
    obtain ⟨h1, h2⟩ := ent_spec' (k := k) hS hY
    refine ⟨fun y h => ?_, fun i y h => ?_, fun y h j hj σ g => ?_⟩
    · rcases (mem_pp B hB ν).1 h with rfl | h | h
      · rw [h1]; exact min_le_right _ _
      · exact hS.lev y h
      · exact hY.lev y h.1
    · rcases mem_pl _ h with h | h
      · obtain ⟨a, ha, e, he, h⟩ := hS.sub i y h
        exact ⟨a, ha, e, (mem_pp B hB ν).2 (.inr (.inl he)), h⟩
      · exact ⟨_, hν.mono (min_le_right _ _), _, (mem_pp B hB ν).2 (.inl rfl), List.mem_singleton.1 h⟩
    · rcases (mem_pp B hB ν).1 h with rfl | h | h
      · rw [h1] at hj; rw [h2] at g
        rcases ent_gi hS hY hj g with l | ⟨y, ⟨q, a⟩ | a, b, c, d⟩
        · exact ⟨_, (mem_pp B hB ν).2 (.inl rfl), h1 ▸ hj, by rw [h2]; exact l.le⟩
        · exact ⟨y, (mem_pp B hB ν).2 (.inr (.inl a)), c, d⟩
        · exact ⟨y, (mem_pp B hB ν).2 (.inr (.inr ⟨a, b⟩)), c, d⟩
      · obtain ⟨y', a, b⟩ := hS.nf y h j hj σ g
        exact ⟨y', (mem_pp B hB ν).2 (.inr (.inl a)), b⟩
      · obtain ⟨y', a, b, c⟩ := hY.nf y h.1 j hj σ g
        rcases lt_or_ge (B.lv y') (min k K) with q | q
        · exact ⟨y', (mem_pp B hB ν).2 (.inr (.inr ⟨a, q⟩)), b, c⟩
        · refine ⟨_, (mem_pp B hB ν).2 (.inl rfl), by rw [h1]; exact hj.trans h.2.le, ?_⟩
          rw [h2]
          exact (c.trans (le_ma B ((mem_cn B hB ν).2 (.inr a)) q)).trans (lt_pl _ _).le
theorem lv_ent (S k Y) : B.lv (ent B hB ν S k Y) = min k K := (ent_spec' (inv B hB ν S) (inv B hB ν Y)).1
theorem arg_ent (S k Y) : B.arg (ent B hB ν S k Y) = pl (ma B (min k K) (sd K k (pp B hB ν S) ++ pp B hB ν Y)) (sg (E B hB ν k (oo B hB ν Y))) :=
  (ent_spec' (inv B hB ν S) (inv B hB ν Y)).2

/-- The parts that count lie below. -/
theorem cn_lt {S k Y y} (h : Cn B hB ν S k Y y) (hy : min k K ≤ B.lv y) : B.arg y < B.arg (ent B hB ν S k Y) := by
  rw [arg_ent]; exact (le_ma B ((mem_cn B hB ν).2 h) hy).trans_lt (lt_pl _ _)
theorem lvE (S k Y) : B.lv (ent B hB ν S k Y) ≤ K := by rw [lv_ent]; exact min_le_right _ _
/-- How entries are compared. -/
theorem ent_lt {S S' k k' Y Y'} (hk : min k' K = min k K) (l : E B hB ν k' (oo B hB ν Y') < E B hB ν k (oo B hB ν Y))
    (h : ∀ y, Cn B hB ν S' k' Y' y → min k K ≤ B.lv y → B.arg y < B.arg (ent B hB ν S k Y)) : ent B hB ν S' k' Y' < ent B hB ν S k Y := by
  refine lt_of_arg (by rw [lv_ent, lv_ent, hk]) ?_
  rw [arg_ent] at h ⊢
  rw [arg_ent, hk]
  refine pl_sg_lt ?_ l
  rcases ma_or B (min k K) (sd K k' (pp B hB ν S') ++ pp B hB ν Y') with e | ⟨y, h1, h2, e⟩
  · rw [e]; exact (nl_le _).trans_lt (lt_pl _ _)
  · rw [e]; exact h y ((mem_cn B hB ν).1 h1) h2
variable (B hB ν) in
/-- All values fall. -/
def Fl (Y' Y : F) : Prop := ∀ i, oo B hB ν Y' i < oo B hB ν Y i
theorem lt_pt (P k Y) : Fl B hB ν P (pt P k Y) := fun _ => lt_pl _ _
theorem pt_mono {S P k k' Y Y'} (hk : k ≤ k') (h : ent B hB ν S k Y < ent B hB ν P k' Y') (l : Fl B hB ν S (pt P k' Y')) : Fl B hB ν (pt S k Y) (pt P k' Y') :=
  fun i => pl_sg_lt (l i) (gr_lt B hB (lvE _ _ _) (hν.mono (min_le_min_right i hk)) h)
theorem E_fl {k Y' Y} (h : Fl B hB ν Y' Y) : E B hB ν k (oo B hB ν Y') < E B hB ν k (oo B hB ν Y) := E_mono B hB ν (inv B hB ν _).lw (inv B hB ν _).lw (h 0) (h k)

/-! ### Along a call -/
variable (B hB ν) in
/-- `Y'` lies below `Y`, and so do the parts, but for those in `Q`. -/
def Rl (Q : X → Prop) (Y' Y : F) : Prop :=
  Fl B hB ν Y' Y ∧ ∀ y ∈ pp B hB ν Y', (∃ y' ∈ pp B hB ν Y, B.lv y = B.lv y' ∧ y ≤ y') ∨ Q y
theorem Rl.fall {Q Y' Y S k} (h : Rl B hB ν Q Y' Y) (hQ : ∀ y, Q y → min k K ≤ B.lv y → B.arg y < B.arg (ent B hB ν S k Y)) : ent B hB ν S k Y' < ent B hB ν S k Y := by
  refine ent_lt rfl (E_fl h.1) fun y hy hl => ?_
  rcases hy with hy | hy
  · exact cn_lt (.inl hy) hl
  · rcases h.2 y hy with ⟨y', h1, h2, h3⟩ | q
    · exact (arg_le h2 h3).trans_lt (cn_lt (.inr h1) (h2 ▸ hl))
    · exact hQ y q hl
theorem Rl.pt {Q Y' Y S k} (h : Rl B hB ν Q Y' Y) (hQ : ∀ y, Q y → min k K ≤ B.lv y → B.arg y < B.arg (ent B hB ν S k Y)) :
    Rl B hB ν (fun y => Q y ∧ B.lv y < min k K) (pt S k Y') (pt S k Y) := by
  have f := h.fall hQ
  refine ⟨pt_mono le_rfl f (lt_pt _ _ _), fun y hy => ?_⟩
  rcases (mem_pp B hB ν).1 hy with rfl | hy | ⟨hy, hl⟩
  · exact .inl ⟨_, (mem_pp B hB ν).2 (.inl rfl), by rw [lv_ent, lv_ent], f.le⟩
  · exact .inl ⟨y, (mem_pp B hB ν).2 (.inr (.inl hy)), rfl, le_rfl⟩
  · rcases h.2 y hy with ⟨y', h1, h2, h3⟩ | q
    · exact .inl ⟨y', (mem_pp B hB ν).2 (.inr (.inr ⟨h1, h2 ▸ hl⟩)), h2, h3⟩
    · exact .inr ⟨q, hl⟩
theorem Rl.mono {Q Q' Y' Y} (h : Rl B hB ν Q Y' Y) (hQ : ∀ y, Q y → (∃ y' ∈ pp B hB ν Y, B.lv y = B.lv y' ∧ y ≤ y') ∨ Q' y) : Rl B hB ν Q' Y' Y :=
  ⟨h.1, fun y hy => (h.2 y hy).elim .inl (hQ y)⟩
variable (B hB ν) in
abbrev Lo (Y' Y : F) : Prop := Rl B hB ν (fun _ => False) Y' Y
theorem lo_plug : ∀ (C : Ctx) {Y' Y}, Lo B hB ν Y' Y → Lo B hB ν (plug C Y') (plug C Y)
  | [], _, _, h => h
  | (P, k) :: C, _, _, h => lo_plug C ((h.pt (S := P) (k := k) fun _ h => h.elim).mono fun _ h => h.1.elim)
theorem lo_leaf (S k) : Lo B hB ν S (pt S k nil) := ⟨lt_pt _ _ _, fun y hy => .inl ⟨y, (mem_pp B hB ν).2 (.inr (.inl hy)), rfl, le_rfl⟩⟩

theorem lo_rep (P j S n) : Lo B hB ν (rep P j S n) (pt P j (pt S 0 nil)) := by
  have hl : ∀ S', (∀ y ∈ pp B hB ν S', min j K ≤ B.lv y → B.arg y < B.arg (ent B hB ν P j (pt S 0 nil))) → ent B hB ν S' j S < ent B hB ν P j (pt S 0 nil) := fun S' h =>
    ent_lt rfl (E_fl (lt_pt _ _ _)) fun y hy hl => by
      rcases hy with hy | hy
      · exact h y hy.2 hl
      · exact cn_lt (.inr ((mem_pp B hB ν).2 (.inr (.inl hy)))) hl
  have P0 : ∀ y ∈ pp B hB ν P, y ∈ pp B hB ν (pt P j (pt S 0 nil)) := fun y hy => (mem_pp B hB ν).2 (.inr (.inl hy))
  have S0 : ∀ y ∈ pp B hB ν S, B.lv y < min j K → y ∈ pp B hB ν (pt P j (pt S 0 nil)) := fun y hy l => (mem_pp B hB ν).2 (.inr (.inr ⟨(mem_pp B hB ν).2 (.inr (.inl hy)), l⟩))
  by_cases hj : j ≤ K
  · have hl : ∀ S', ent B hB ν S' j S < ent B hB ν P j (pt S 0 nil) := fun S' => by
      refine ent_lt rfl (E_fl (lt_pt _ _ _)) fun y hy hl => ?_
      rcases hy with hy | hy
      · exact absurd hy.1 (by omega)
      · exact cn_lt (.inr ((mem_pp B hB ν).2 (.inr (.inl hy)))) hl
    have one : ∀ S', Lo B hB ν S' (pt P j (pt S 0 nil)) → Lo B hB ν (pt S' j S) (pt P j (pt S 0 nil)) := fun S' h => by
      refine ⟨pt_mono le_rfl (hl _) h.1, fun y hy => ?_⟩
      rcases (mem_pp B hB ν).1 hy with rfl | hy | hy
      · exact .inl ⟨_, (mem_pp B hB ν).2 (.inl rfl), by rw [lv_ent, lv_ent], (hl _).le⟩
      · exact h.2 y hy
      · exact .inl ⟨y, S0 y hy.1 hy.2, rfl, le_rfl⟩
    have h0 : Lo B hB ν P (pt P j (pt S 0 nil)) := ⟨lt_pt _ _ _, fun y hy => .inl ⟨y, P0 y hy, rfl, le_rfl⟩⟩
    induction n with
    | zero => exact one P h0
    | succ n ih => exact one _ ih
  · -- a kind above K: what stands before counts, so the parts must lie strictly below
    have hj : K < j := not_le.1 hj
    let C : F → Prop := fun S' => Fl B hB ν S' (pt P j (pt S 0 nil)) ∧ ∀ y ∈ pp B hB ν S', (min j K ≤ B.lv y → B.arg y < B.arg (ent B hB ν P j (pt S 0 nil))) ∧
      ∃ y' ∈ pp B hB ν (pt P j (pt S 0 nil)), B.lv y = B.lv y' ∧ y ≤ y'
    have one : ∀ S', C S' → C (pt S' j S) := fun S' h => by
      have l := hl S' fun y hy => (h.2 y hy).1
      refine ⟨pt_mono le_rfl l h.1, fun y hy => ?_⟩
      rcases (mem_pp B hB ν).1 hy with rfl | hy | hy
      · exact ⟨fun _ => arg_of_lt (by rw [lv_ent, lv_ent]) l, _, (mem_pp B hB ν).2 (.inl rfl), by rw [lv_ent, lv_ent], l.le⟩
      · exact h.2 y hy
      · exact ⟨fun q => absurd hy.2 (not_lt.2 q), y, S0 y hy.1 hy.2, rfl, le_rfl⟩
    have h0 : C P := ⟨lt_pt _ _ _, fun y hy => ⟨cn_lt (.inl ⟨hj, hy⟩), y, P0 y hy, rfl, le_rfl⟩⟩
    have : C (rep P j S n) := by
      induction n with
      | zero => exact one P h0
      | succ n ih => exact one _ ih
    exact ⟨this.1, fun y hy => .inl (this.2 y hy).2⟩

/-- A leaf of kind above K stops at its parent. -/
theorem lo_it (S i n) (hi : K ≤ i) : Lo B hB ν (it S i [] n) (pt S (i + 1) nil) := by
  let C : F → Prop := fun S' => Fl B hB ν S' (pt S (i + 1) nil) ∧ ∀ y ∈ pp B hB ν S', (K ≤ B.lv y → B.arg y < B.arg (ent B hB ν S (i + 1) nil)) ∧
    (B.lv y < K → y ∈ pp B hB ν S)
  have m1 : min (i + 1) K = K := by omega
  have h0 : C S := ⟨lt_pt _ _ _, fun y hy => ⟨fun q => cn_lt (.inl ⟨by omega, hy⟩) (by omega), fun _ => hy⟩⟩
  have one : ∀ Z, C Z → C (pt S i Z) := fun Z h => by
    have l : ent B hB ν S i Z < ent B hB ν S (i + 1) nil := ent_lt (by omega) (E_lt B hB ν (inv B hB ν _).lw (Nat.lt_succ_self i) (by omega)) fun y hy hl => by
      rcases hy with hy | hy
      · exact cn_lt (.inl ⟨by omega, hy.2⟩) hl
      · exact (h.2 y hy).1 (by omega)
    have e : B.lv (ent B hB ν S i Z) = K := by rw [lv_ent]; omega
    refine ⟨pt_mono (Nat.le_succ i) l (lt_pt _ _ _), fun y hy => ?_⟩
    rcases (mem_pp B hB ν).1 hy with rfl | hy | hy
    · exact ⟨fun _ => arg_of_lt (by rw [e, lv_ent, m1]) l, fun q => by omega⟩
    · exact h0.2 y hy
    · exact ⟨fun q => by have := hy.2; omega, (h.2 y hy.1).2⟩
  have : C (it S i [] n) := by
    induction n with
    | zero => exact h0
    | succ n ih => exact one _ ih
  refine ⟨this.1, fun y hy => .inl ?_⟩
  have hy' := this.2 y hy
  rcases ((inv B hB ν _).lev y hy).lt_or_eq with q | q
  · exact ⟨y, (mem_pp B hB ν).2 (.inr (.inl (hy'.2 q))), rfl, le_rfl⟩
  · have e : B.lv y = B.lv (ent B hB ν S (i + 1) nil) := by rw [lv_ent, m1, q]
    exact ⟨_, (mem_pp B hB ν).2 (.inl rfl), e, (lt_of_arg e (hy'.1 q.ge)).le⟩

/-- A lower collapse has the greater argument. -/
theorem arg_anti {k i P S Y} (h : k ≤ i) (hi : i ≤ K) : B.arg (ent B hB ν S i Y) ≤ B.arg (ent B hB ν P k Y) := by
  rw [arg_ent, arg_ent]
  have e : E B hB ν i (oo B hB ν Y) = E B hB ν k (oo B hB ν Y) := by unfold E; rw [if_pos hi, if_pos (h.trans hi)]
  rw [e]
  refine pl_mono ?_
  rcases ma_or B (min i K) (sd K i (pp B hB ν S) ++ pp B hB ν Y) with e | ⟨y, h1, h2, e⟩
  · rw [e]; exact nl_le _
  · rw [e]
    refine le_ma B ((mem_cn B hB ν).2 ?_) (by omega)
    rcases (mem_cn B hB ν).1 h1 with h1 | h1
    · exact absurd h1.1 (by omega)
    · exact .inr h1

/-- **A leaf with the bound 1 passes one point.** -/
theorem lo_pass (P k S i n) (hi : K ≤ i) (hk : i + 1 ≤ k) (h1 : ν i < ν (i + 1)) : Lo B hB ν (pt P k (it S i [(P, k)] n)) (pt P k (pt S (i + 1) nil)) := by
  set X := pt S (i + 1) nil with hX
  set R := pt P k X with hR
  have mk : min k K = K := by omega
  have mi : min i K = K := by omega
  have low : ν (min i k) < ν (min (i + 1) k) := by rw [min_eq_left (by omega), min_eq_left hk]; exact h1
  -- the contents
  let C : F → Prop := fun Z => oo B hB ν Z k < oo B hB ν X k ∧ ∀ y ∈ pp B hB ν Z, (K ≤ B.lv y → B.arg y < B.arg (ent B hB ν P k X)) ∧
    (B.lv y < K → y ∈ pp B hB ν S ∨ y ∈ pp B hB ν P)
  have SX : ∀ y ∈ pp B hB ν S, y ∈ pp B hB ν X := fun y hy => (mem_pp B hB ν).2 (.inr (.inl hy))
  have h0 : C S := ⟨lt_pt _ _ _ k, fun y hy => ⟨fun q => cn_lt (.inr (SX y hy)) (by omega), fun _ => .inl hy⟩⟩
  have entP : ∀ Z, C Z → ent B hB ν P k Z < ent B hB ν P k X := fun Z h => ent_lt rfl (E_mono' B hB ν (by omega) h.1) fun y hy hl => by
    rcases hy with hy | hy
    · exact cn_lt (.inl hy) hl
    · exact (h.2 y hy).1 (by omega)
  have entS : ∀ Z, C Z → ent B hB ν S i (pt P k Z) < ent B hB ν P k X := fun Z h =>
    ent_lt (by omega) (E_lt B hB ν (inv B hB ν _).lw (by omega) (by omega)) fun y hy hl => by
      rcases hy with hy | hy
      · exact cn_lt (.inr (SX y hy.2)) hl
      · rcases (mem_pp B hB ν).1 hy with rfl | hy | hy
        · exact arg_of_lt (by rw [lv_ent, lv_ent]) (entP Z h)
        · exact cn_lt (.inl ⟨by omega, hy⟩) hl
        · exact (h.2 y hy.1).1 (by omega)
  have one : ∀ Z, C Z → C (pt S i (pt P k Z)) := fun Z h => by
    refine ⟨pl_sg_lt (lt_pt _ _ _ k) (gr_grade B hB (lvE _ _ _) (lvE _ _ _) low), fun y hy => ?_⟩
    rcases (mem_pp B hB ν).1 hy with rfl | hy | ⟨hy, hl⟩
    · exact ⟨fun _ => arg_of_lt (by rw [lv_ent, lv_ent]; omega) (entS Z h), fun q => by rw [lv_ent] at q; omega⟩
    · exact h0.2 y hy
    · refine ⟨fun q => by omega, fun q => ?_⟩
      rcases (mem_pp B hB ν).1 hy with rfl | hy | hy
      · rw [lv_ent] at q; omega
      · exact .inr hy
      · exact (h.2 y hy.1).2 q
  have all : C (it S i [(P, k)] n) := by
    induction n with
    | zero => exact h0
    | succ n ih => exact one _ ih
  have l := entP _ all
  refine ⟨pt_mono le_rfl l (lt_pt _ _ _), fun y hy => .inl ?_⟩
  rcases (mem_pp B hB ν).1 hy with rfl | hy | ⟨hy, hl⟩
  · exact ⟨_, (mem_pp B hB ν).2 (.inl rfl), by rw [lv_ent, lv_ent], l.le⟩
  · exact ⟨y, (mem_pp B hB ν).2 (.inr (.inl hy)), rfl, le_rfl⟩
  · refine ⟨y, (mem_pp B hB ν).2 ?_, rfl, le_rfl⟩
    rcases (all.2 y hy).2 (by omega) with h | h
    · exact .inr (.inr ⟨SX y h, hl⟩)
    · exact .inr (.inl h)

/-- The bounds: none up to K, above K 0 or 1, and ν grows at each 1. -/
structure Bds (K : ℕ) (ν : ℕ → ℕ) (m : ℕ → ℕ∞) : Prop where
  hi : ∀ i, i + 1 ≤ K → m (i + 1) = ⊤
  lo : ∀ i, K ≤ i → m (i + 1) = 0 ∨ m (i + 1) = 1 ∧ ν i < ν (i + 1)
/-- **Along each call the entry falls.** -/
theorem code_lt {m w v} (hm : Bds K ν m) (h : Step (Bd m) w v) : ent B hB ν nil 0 v < ent B hB ν nil 0 w := by
  cases h with
  | top => exact (lo_leaf v 0).fall fun _ h => h.elim
  | zero P j C S k => exact (lo_plug C (lo_rep P j S k)).fall fun _ h => h.elim
  | go A C S i k h =>
    by_cases hi : i + 1 ≤ K
    · have hA := h.1
      have hC : ∀ f B', C = f :: B' → f.2 < i + 1 := fun f B' e => by
        by_contra c
        have := h.2.2 f B' e (by omega)
        rw [hm.hi i hi] at this; simp at this
      set Y := plug A (pt S (i + 1) nil) with hY
      let Q : X → Prop := fun y => (B.lv y < i ∧ ∃ y' ∈ pp B hB ν Y, B.lv y = B.lv y' ∧ y ≤ y') ∨ B.lv y = i ∧ y < ent B hB ν nil i Y
      let Q' : X → Prop := fun y => B.lv y = i ∧ y < ent B hB ν nil i Y
      have up : ∀ A : Ctx, (∀ f ∈ A, i + 1 ≤ f.2) → ∀ Z' Z, Rl B hB ν Q Z' Z → Rl B hB ν Q (plug A Z') (plug A Z) := fun A => by
        induction A with
        | nil => exact fun _ _ _ h => h
        | cons f A ih =>
          intro h1 Z' Z h
          refine ih (fun g hg => h1 g (List.mem_cons_of_mem _ hg)) _ _ ((h.pt (S := f.1) (k := f.2) fun y hy hl => ?_).mono fun _ h => .inr h.1)
          have := h1 f List.mem_cons_self
          exfalso
          rcases hy with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have fin : ∀ {Z}, Rl B hB ν Q Z Y → Rl B hB ν Q' Z Y := fun h => h.mono fun y hy => hy.imp (fun h => h.2) fun h => h
      have un : ∀ {P k}, k ≤ i → ∀ y, Q' y → B.arg y < B.arg (ent B hB ν P k Y) := fun hk y hy =>
        (arg_of_lt (by rw [lv_ent]; have := hy.1; omega) hy.2).trans_le (arg_anti hk (by omega))
      have key : ∀ k, Rl B hB ν Q (it S i A k) (pt S (i + 1) nil) := fun k => by
        induction k with
        | zero => exact (lo_leaf S (i + 1)).mono fun _ h => h.elim
        | succ k ih =>
          have r := up A hA _ _ ih
          have u : ent B hB ν nil i (plug A (it S i A k)) < ent B hB ν nil i Y := (fin r).fall fun y hy _ => un le_rfl y hy
          have u' : ent B hB ν S i (plug A (it S i A k)) = ent B hB ν nil i (plug A (it S i A k)) := by
            unfold ent en sd; rw [if_pos (by omega), if_pos (by omega)]
          refine ⟨pt_mono (Nat.le_succ i) ((B.lt_iff _ _).2 (.inl (by rw [lv_ent, lv_ent]; omega))) (lt_pt _ _ _), fun y hy => ?_⟩
          rcases (mem_pp B hB ν).1 hy with rfl | hy | ⟨hy, hl⟩
          · exact .inr (.inr ⟨by rw [lv_ent]; omega, u' ▸ u⟩)
          · exact .inl ⟨y, (mem_pp B hB ν).2 (.inr (.inl hy)), rfl, le_rfl⟩
          · refine .inr (.inl ⟨by omega, ?_⟩)
            rcases r.2 y hy with h | h | h
            · exact h
            · exact h.2
            · omega
      have u := fin (up A hA _ _ (key k))
      rw [plug_app, plug_app]
      cases C with
      | nil => exact u.fall fun y hy _ => un (Nat.zero_le _) y hy
      | cons f C =>
        have hf : f.2 < i + 1 := hC f C rfl
        have := (u.pt (S := f.1) (k := f.2) fun y hy _ => un (by omega) y hy).mono (Q' := fun _ => False) fun y h => by have := h.1.1; have := h.2; omega
        exact (lo_plug C this).fall fun _ h => h.elim
    · rcases hm.lo i (by omega) with h0 | ⟨h1, hν1⟩
      · have : A = [] := by have := h.2.1; rw [h0] at this; simpa using this
        subst this
        exact (lo_plug C (lo_it S i k (by omega))).fall fun _ h => h.elim
      · cases A with
        | nil => exact (lo_plug C (lo_it S i k (by omega))).fall fun _ h => h.elim
        | cons f A =>
          have : A = [] := by
            have := h.2.1; rw [h1] at this
            have : (f :: A).length ≤ 1 := by exact_mod_cast this
            exact List.length_eq_zero_iff.1 (by simpa using this)
          subst this
          exact (lo_plug C (lo_pass f.1 f.2 S i k (by omega) (h.1 f (by simp)) hν1)).fall fun _ h => h.elim

/-- All arguments are below Ω^b. -/
theorem arg_bd {e} : ∀ W, Kd (K + e) W → ∀ y ∈ pp B hB ν W, B.arg y < sg (B.tp hB (ofs B hB ν e))
  | nil, _, y, h => (nomatch h)
  | pt S k Y, ⟨h1, h2, h3⟩, y, h => by
    rcases (mem_pp B hB ν).1 h with rfl | h | h
    · exact ent_bd S Y (arg_bd S h1) (arg_bd Y h3) h2
    · exact arg_bd S h1 y h
    · exact arg_bd Y h3 y h.1
where
  ent_bd {e k} (S Y) (hS : ∀ y ∈ pp B hB ν S, B.arg y < sg (B.tp hB (ofs B hB ν e))) (hY : ∀ y ∈ pp B hB ν Y, B.arg y < sg (B.tp hB (ofs B hB ν e))) (hk : k ≤ K + e) :
      B.arg (ent B hB ν S k Y) < sg (B.tp hB (ofs B hB ν e)) := by
    rw [arg_ent, ← os_mono.lt_iff_lt, os_pl, os_sg, os_sg]
    refine pw_add ?_ (pw_lt (E_bd B hB ν (inv B hB ν _).lw hk))
    rw [← os_sg]
    refine os_mono ?_
    rcases ma_or B (min k K) (sd K k (pp B hB ν S) ++ pp B hB ν Y) with e | ⟨y, h1, h2, e⟩
    · rw [e]; exact nl_lt_sg _
    · rw [e]
      rcases (mem_cn B hB ν).1 h1 with h1 | h1
      · exact hS y h1.2
      · exact hY y h1

variable (B hB ν) in
/-- The terms D_0 τ with τ < Ω^b, for e kinds above K. -/
abbrev Ze (e : ℕ) : Type := {x : X // B.lv x = 0 ∧ B.arg x < sg (B.tp hB (ofs B hB ν e))}
omit [WellFoundedLT X] hν in
theorem kd_step' {m : ℕ → ℕ∞} {b w v} (h : Step (Bd m) w v) (hw : Kd b w) : Kd b v := by
  cases h with
  | top => exact kd_step (.top _) hw
  | zero P j C S k => exact kd_step (.zero P j C S k) hw
  | go A C S i k h =>
    obtain ⟨h1, h2, h3, _⟩ := kd_plug.1 hw
    refine kd_plug.2 ⟨h1, ?_⟩
    induction k with
    | zero => exact h2
    | succ k ih => exact ⟨h2, by omega, kd_plug.2 ⟨fun f hf => h1 f (List.mem_append_left _ hf), ih⟩⟩
theorem rank_le {m e w} (hm : Bds K ν m) (a : Acc (Dn (Bd m)) w) (hw : Kd (K + e) w) :
    a.rank ≤ typein (α := Ze B hB ν e) (· < ·) ⟨ent B hB ν nil 0 w, by rw [lv_ent]; omega, arg_bd.ent_bd nil w (fun y h => (nomatch h)) (arg_bd w hw) (Nat.zero_le _)⟩ := by
  induction a with
  | intro w a ih =>
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ((ih v s (kd_step' s hw)).trans_lt ((typein_lt_typein _).2 (show ent B hB ν nil 0 v < ent B hB ν nil 0 w from code_lt hm s)))

omit [LinearOrder X] [WellFoundedLT X] hν in
theorem start_st {m : ℕ → ℕ∞} {s v} (h : Step (Bd m) (start s) v) : ∃ k, v = pt nil 0 (it nil s [] k) := by
  generalize e : start s = Y at h
  change plug [(nil, 0)] (pt nil (s + 1) nil) = Y at e
  cases h with
  | top S => have := (RoadFootRankLow.uniq (D' := []) e).1; cases this
  | zero P j B S n => have := (RoadFootRankLow.uniq e).2.2; omega
  | go A B S i n h =>
    obtain ⟨e1, rfl, e2⟩ := RoadFootRankLow.uniq e
    obtain rfl : i = s := by omega
    cases A with
    | nil => cases e1; exact ⟨n, rfl⟩
    | cons f A =>
      obtain ⟨rfl, _⟩ := List.cons.inj e1
      have := h.1 (nil, 0) (by simp); simp at this
variable (B hB ν) in
/-- **No bound on the kinds 1, …, K, above K the bounds 0 and 1 in any order: the word 0 (K + e + 2) has at most the size of the terms D_0 τ,
τ < Ω^b.** -/
theorem start_le (e : ℕ) {m : ℕ → ℕ∞} (hm : Bds K ν m) : (ends_bd m (start (K + e))).rank ≤ typeLT (Ze B hB ν e) := by
  rw [Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨v, s⟩ => ?_
  obtain ⟨k, rfl⟩ := start_st s
  have hk : ∀ k, Kd (K + e) (it nil (K + e) [] k) := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨trivial, le_rfl, ih⟩
  exact Order.succ_le_of_lt ((rank_le (B := B) (hB := hB) (ν := ν) (w := pt nil 0 (it nil (K + e) [] k)) hm _ ⟨trivial, Nat.zero_le _, hk k⟩).trans_lt (typein_lt_type _ _))
end LogicUnity.CrossRepo.RoadFootOnesUp
