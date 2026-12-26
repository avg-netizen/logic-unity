import LogicUnity.CrossRepo.RoadFootBuchholz

/-!
# Bounds 0 above the last kind without a bound: the upper half

A general system, one row of letters, changed at the end only. The kinds 1, …, K may have any bounds, finite or not, the kinds K + 1, … have
the bound 0 (their last leaf stops at its parent). `start_le`: the word 0 (K + e + 2) has at most the size of the terms D_0 τ of Buchholz's
notation with D_0, …, D_(K+1) and τ < Ω^(1+e), Ω = D_(K+1) 0.

The map. The value `vv W` of a word is the sum of the entries of its points; the terms that are swallowed in a sum are kept in the list `pp W`.
A point of kind k ≤ K with contents X has the entry D_k (M + H), M the greatest argument among the parts of X of level ≥ k, H = ω^(value of X)
(`E`). A point of kind K + i, i > 0, has the entry D_K (M + Ω^i · ω^(value of X)), and here M also counts the parts of what stands before the point.
-/

namespace LogicUnity.CrossRepo.RoadFootZerosUp
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal Set
open RnDilatorIteratedCollapse (CNF cnf_lt_iff)
open RoadFootTwoAll (start start_step)
open RoadFootRankNest (kd_plug kd_step)
open RoadFootBuchholz RoadFootBuchholz.Bz

variable {X : Type} [LinearOrder X] [WellFoundedLT X] {K : ℕ} (B : Bz (K + 1) X) (hB : ∀ x, B.lv x ≤ K + 1)

section gen
omit [WellFoundedLT X] in
theorem gi_pos {k τ σ} (g : Gi B.lv B.arg k τ σ) : nl < τ := by
  refine lt_of_le_of_ne (nl_le _) ?_
  rintro rfl
  cases g with | mk a => cases a | go a => cases a
theorem gi_pl {k a b σ} (g : Gi B.lv B.arg k (pl a b) σ) : Gi B.lv B.arg k a σ ∨ Gi B.lv B.arg k b σ := by
  cases g with
  | mk a b => exact (mem_pl _ a).imp (fun a => .mk a b) fun a => .mk a b
  | go a b c => exact (mem_pl _ a).imp (fun a => .go a b c) fun a => .go a b c
theorem pl_mono {a a' b : CNF X} (h : a ≤ a') : pl a b ≤ pl a' b := os_mono.le_iff_le.1 (by rw [os_pl, os_pl]; exact add_le_add_left (os_mono.monotone h) _)
theorem lt_pl_of {a b : CNF X} (h : nl < b) : a < pl a b := os_mono.lt_iff_lt.1 (by
  rw [os_pl]; exact lt_add_of_pos_right _ ((zero_le).trans_lt (os_mono h)))
omit [WellFoundedLT X] in
theorem ex_head {y : X} {v v' : CNF X} (hy : y ∈ v.1) (h : v < v') : ∃ z ∈ v'.1, y ≤ z := by
  obtain ⟨l, hl⟩ := v'
  have := (sg_le hy).trans_lt h
  cases l with
  | nil => exact absurd ((cnf_lt_iff _ _).1 this) (by rintro ⟨⟩)
  | cons z l =>
    refine ⟨z, List.mem_cons_self, ?_⟩
    cases (cnf_lt_iff _ _).1 this with
    | rel h => exact h.le
    | cons _ => exact le_rfl
end gen

/-- All terms of the sum have levels ≤ K. -/
def Lw (v : CNF X) : Prop := ∀ y ∈ v.1, B.lv y ≤ K
omit [WellFoundedLT X] in
theorem mx_le {v v' : CNF X} (h : Lw B v) (h' : Lw B v') (l : v < v') : B.mx K v ≤ B.mx K v' := by
  have key : ∀ y ∈ v.1, K ≤ B.lv y → B.arg y ≤ B.mx K v' := fun y hy hk => by
    obtain ⟨z, hz, q⟩ := ex_head hy l
    have h1 := h y hy; have h2 := h' z hz
    refine le_trans ?_ (B.le_mx (.mk hz ?_))
    · rcases q.lt_or_eq with q | rfl
      · rcases (B.lt_iff _ _).1 q with q | q
        · omega
        · exact q.2.le
      · exact le_rfl
    · rcases q.lt_or_eq with q | rfl
      · rcases (B.lt_iff _ _).1 q with q | q <;> omega
      · exact hk
  rcases B.mx_or K v with e | g
  · rw [e]; exact nl_le _
  · generalize B.mx K v = s at g
    cases g with
    | mk a b => exact key _ a b
    | @go _ y _ a b c => exact (B.nf y _ (c.anti (h y a))).le.trans (key y a b)

noncomputable def dn (k : ℕ) (τ : CNF X) : X := open Classical in if h : ∃ x, B.lv x = k ∧ B.arg x = τ then h.choose else B.tp hB nl
theorem dn_spec {k τ} (h : ∃ x, B.lv x = k ∧ B.arg x = τ) : B.lv (dn B hB k τ) = k ∧ B.arg (dn B hB k τ) = τ := by
  rw [dn, dif_pos h]; exact h.choose_spec
/-- ω^v, for v below Ω. -/
noncomputable def H (v : CNF X) : X := dn B hB K (pl (B.mx K v) v)
theorem H_spec (v : CNF X) : B.lv (H B hB v) = K ∧ B.arg (H B hB v) = pl (B.mx K v) v := by
  refine dn_spec B hB (B.ex K (Nat.le_succ K) _ fun σ g => ?_)
  have g : Gi B.lv B.arg K v σ := by
    rcases gi_pl B g with g | g
    · rcases B.mx_or K v with e | h
      · rw [e] at g; exact absurd (gi_pos B g) (lt_irrefl _)
      · exact h.trans g
    · exact g
  exact (B.le_mx g).trans_lt (lt_pl_of (gi_pos B g))
theorem H_mono {v v'} (h : Lw B v) (h' : Lw B v') (l : v < v') : H B hB v < H B hB v' := by
  refine (B.lt_iff _ _).2 (.inr ⟨by rw [(H_spec B hB v).1, (H_spec B hB v').1], ?_⟩)
  rw [(H_spec B hB v).2, (H_spec B hB v').2]
  exact (pl_mono (mx_le B h h' l)).trans_lt (pl_lt.2 l)
theorem lt_H {v} (h : Lw B v) : v < sg (H B hB v) := by
  obtain ⟨h1, h2⟩ := H_spec B hB v
  rcases (nl_le v).lt_or_eq with p | rfl
  · rcases e : v with ⟨l, hl⟩
    cases l with
    | nil => exact nl_lt_sg _
    | cons y l =>
      have hy : y ∈ v.1 := by rw [e]; exact List.mem_cons_self
      rw [← e]
      have : y < H B hB v := (B.lt_iff _ _).2 (by
        rw [h1, h2]
        exact (h y hy).lt_or_eq.imp_right fun q => ⟨q, (B.le_mx (.mk hy q.ge)).trans_lt (lt_pl_of p)⟩)
      conv_lhs => rw [e]
      exact (cnf_lt_iff _ _).2 (.rel this)
  · exact nl_lt_sg _
/-- Ω · i. -/
noncomputable def om (i : ℕ) : CNF X := ⟨List.replicate i (B.tp hB nl), List.pairwise_replicate.2 (.inr le_rfl)⟩
theorem om_succ (i) : os (om B hB (i + 1)) = os (om B hB i) + pw (B.tp hB nl) := by
  induction i with
  | zero => change pw _ + 0 = 0 + pw _; rw [add_zero, zero_add]
  | succ i ih =>
    change pw _ + os (om B hB (i + 1)) = pw _ + os (om B hB i) + pw _
    rw [ih, add_assoc]
theorem om_le {i j} (h : i ≤ j) : os (om B hB i) ≤ os (om B hB j) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Nat.succ_eq_add_one, om_succ]; exact le_self_add)
theorem os_lw {v} (h : Lw B v) : os v < pw (B.tp hB nl) := osl_lt _ fun x hx => (B.lt_iff _ _).2 (.inl (by rw [lv_tp]; have := h x hx; omega))
theorem om_lt {i j v} (h : Lw B v) (l : i < j) : pl (om B hB i) v < om B hB j := os_mono.lt_iff_lt.1 (by
  rw [os_pl]
  refine lt_of_lt_of_le ?_ (om_le B hB (Nat.succ_le_of_lt l))
  rw [Nat.succ_eq_add_one, om_succ]; exact (add_lt_add_iff_left _).2 (os_lw B hB h))
/-- What the contents of a point of kind k give: ω^v for k ≤ K, Ω^i · ω^v for k = K + i. -/
noncomputable def E (k : ℕ) (v : CNF X) : X := if k ≤ K then H B hB v else B.tp hB (pl (om B hB (k - K - 1)) v)
theorem E_mono {k v v'} (h : Lw B v) (h' : Lw B v') (l : v < v') : E B hB k v < E B hB k v' := by
  unfold E; split_ifs
  · exact H_mono B hB h h' l
  · exact (B.tp_lt hB).2 (pl_lt.2 l)
theorem E_lt {i j v v'} (h : Lw B v) (l : i < j) (hj : K < j) : E B hB i v < E B hB j v' := by
  unfold E
  rw [if_neg (by omega : ¬ j ≤ K)]
  split_ifs
  · exact (B.lt_iff _ _).2 (.inl (by rw [(H_spec B hB v).1, lv_tp]; omega))
  · exact (B.tp_lt hB).2 ((om_lt B hB h (by omega)).trans_le (le_pl' _ _))
theorem E_bd {k e v} (h : Lw B v) (hk : k ≤ K + e) : E B hB k v < B.tp hB (om B hB e) := by
  unfold E; split_ifs
  · exact (B.lt_iff _ _).2 (.inl (by rw [(H_spec B hB v).1, lv_tp]; omega))
  · exact (B.tp_lt hB).2 (om_lt B hB h (by omega))
theorem E_gi {k j v σ} (h : Lw B v) (hj : j ≤ K) (g : Gi B.lv B.arg j (sg (E B hB k v)) σ) :
    (∀ M, B.mx K v ≤ M → σ < pl M (sg (E B hB k v))) ∨ Gi B.lv B.arg j v σ := by
  have hE : (∀ M, B.mx K v ≤ M → B.arg (E B hB k v) < pl M (sg (E B hB k v))) ∧ ∀ σ, Gi B.lv B.arg j (B.arg (E B hB k v)) σ → σ = nl ∨ Gi B.lv B.arg j v σ := by
    unfold E; split_ifs
    · rw [(H_spec B hB v).2]
      refine ⟨fun M hM => (pl_mono hM).trans_lt (pl_lt.2 (lt_H B hB h)), fun σ g => .inr ?_⟩
      rcases gi_pl B g with g | g
      · rcases B.mx_or K v with e | h
        · rw [e] at g; exact absurd (gi_pos B g) (lt_irrefl _)
        · exact (h.anti hj).trans g
      · exact g
    · refine ⟨fun M _ => (B.arg_lt hB _ (lv_tp B hB _)).trans_le (le_pl _ _), fun σ g => ?_⟩
      rw [arg_tp] at g
      rcases gi_pl B g with g | g
      · left
        cases g with
        | mk a b => rw [List.eq_of_mem_replicate a, arg_tp]
        | go a b c => rw [List.eq_of_mem_replicate a, arg_tp] at c; exact absurd (gi_pos B c) (lt_irrefl _)
      · exact .inr g
  cases g with
  | mk a b => rw [List.mem_singleton.1 a]; exact .inl hE.1
  | go a b c =>
    rw [List.mem_singleton.1 a] at c
    rcases hE.2 _ c with rfl | c
    · exact .inl fun M _ => (nl_lt_sg _).trans_le (le_pl _ _)
    · exact .inr c

/-! ### The greatest argument in a list of parts -/
/-- The greatest argument of a term of level ≥ j in the list. -/
noncomputable def ma (j : ℕ) : List X → CNF X
  | [] => nl
  | y :: l => if j ≤ B.lv y then max (B.arg y) (ma j l) else ma j l
omit [WellFoundedLT X] in
theorem le_ma {j y} : ∀ {l : List X}, y ∈ l → j ≤ B.lv y → B.arg y ≤ ma B j l
  | z :: l, h, k => by
    unfold ma
    rcases List.mem_cons.1 h with rfl | h
    · rw [if_pos k]; exact le_max_left _ _
    · split_ifs
      · exact (le_ma h k).trans (le_max_right _ _)
      · exact le_ma h k
omit [WellFoundedLT X] in
theorem ma_or (j) : ∀ l : List X, ma B j l = nl ∨ ∃ y ∈ l, j ≤ B.lv y ∧ ma B j l = B.arg y
  | [] => .inl rfl
  | z :: l => by
    unfold ma
    split_ifs with h
    · rcases le_total (B.arg z) (ma B j l) with q | q
      · rw [max_eq_right q]
        exact (ma_or j l).imp_right fun ⟨y, h1, h2⟩ => ⟨y, List.mem_cons_of_mem _ h1, h2⟩
      · rw [max_eq_left q]; exact .inr ⟨z, List.mem_cons_self, h, rfl⟩
    · exact (ma_or j l).imp_right fun ⟨y, h1, h2⟩ => ⟨y, List.mem_cons_of_mem _ h1, h2⟩

/-! ### The map -/
/-- For kinds above K the parts of what stands before count as well. -/
def sd (K k : ℕ) (p : List X) : List X := if k ≤ K then [] else p
noncomputable def en (k : ℕ) (p : List X) (v : CNF X) (q : List X) : X := dn B hB (min k K) (pl (ma B (min k K) (sd K k p ++ q)) (sg (E B hB k v)))
noncomputable def cod : F → CNF X × List X
  | nil => (nl, [])
  | pt S k Y => (pl (cod S).1 (sg (en B hB k (cod S).2 (cod Y).1 (cod Y).2)),
      en B hB k (cod S).2 (cod Y).1 (cod Y).2 :: ((cod S).2 ++ (cod Y).2.filter fun y => B.lv y < min k K))
noncomputable def vv (W : F) : CNF X := (cod B hB W).1
noncomputable def pp (W : F) : List X := (cod B hB W).2
/-- The entry of a point of kind k with contents Y, behind S. -/
noncomputable def ent (S : F) (k : ℕ) (Y : F) : X := en B hB k (pp B hB S) (vv B hB Y) (pp B hB Y)
theorem vv_pt (S k Y) : vv B hB (pt S k Y) = pl (vv B hB S) (sg (ent B hB S k Y)) := rfl
theorem mem_pp {S k Y y} : y ∈ pp B hB (pt S k Y) ↔ y = ent B hB S k Y ∨ y ∈ pp B hB S ∨ y ∈ pp B hB Y ∧ B.lv y < min k K := by
  change y ∈ (_ :: (_ ++ _)) ↔ _
  rw [List.mem_cons, List.mem_append, List.mem_filter, decide_eq_true_iff]; rfl
/-- The parts that count for the entry. -/
def Cn (S : F) (k : ℕ) (Y : F) (y : X) : Prop := (K < k ∧ y ∈ pp B hB S) ∨ y ∈ pp B hB Y
theorem mem_cn {S k Y y} : y ∈ sd K k (pp B hB S) ++ pp B hB Y ↔ Cn B hB S k Y y := by
  unfold sd Cn
  split_ifs with h
  · simp [not_lt.2 h]
  · simp [not_le.1 h]

structure Inv (W : F) : Prop where
  lev : ∀ y ∈ pp B hB W, B.lv y ≤ K
  sub : ∀ y ∈ (vv B hB W).1, y ∈ pp B hB W
  nf : ∀ y ∈ pp B hB W, ∀ j ≤ B.lv y, ∀ σ, Gi B.lv B.arg j (B.arg y) σ → ∃ y' ∈ pp B hB W, j ≤ B.lv y' ∧ σ ≤ B.arg y'
variable {B hB}
theorem Inv.lw {W} (h : Inv B hB W) : Lw B (vv B hB W) := fun y hy => h.lev y (h.sub y hy)
theorem Inv.gi {W} (h : Inv B hB W) {j σ} (g : Gi B.lv B.arg j (vv B hB W) σ) : ∃ y' ∈ pp B hB W, j ≤ B.lv y' ∧ σ ≤ B.arg y' := by
  cases g with
  | mk a b => exact ⟨_, h.sub _ a, b, le_rfl⟩
  | go a b c => exact h.nf _ (h.sub _ a) _ b _ c
theorem ent_gi {S k Y} (hS : Inv B hB S) (hY : Inv B hB Y) {j σ} (hj : j ≤ min k K)
    (g : Gi B.lv B.arg j (pl (ma B (min k K) (sd K k (pp B hB S) ++ pp B hB Y)) (sg (E B hB k (vv B hB Y)))) σ) :
    σ < pl (ma B (min k K) (sd K k (pp B hB S) ++ pp B hB Y)) (sg (E B hB k (vv B hB Y))) ∨
      ∃ y, Cn B hB S k Y y ∧ B.lv y < min k K ∧ j ≤ B.lv y ∧ σ ≤ B.arg y := by
  have dich : (∃ y, Cn B hB S k Y y ∧ j ≤ B.lv y ∧ σ ≤ B.arg y) → σ < pl (ma B (min k K) (sd K k (pp B hB S) ++ pp B hB Y)) (sg (E B hB k (vv B hB Y))) ∨
      ∃ y, Cn B hB S k Y y ∧ B.lv y < min k K ∧ j ≤ B.lv y ∧ σ ≤ B.arg y := by
    rintro ⟨y, h1, h2, h3⟩
    rcases lt_or_ge (B.lv y) (min k K) with q | q
    · exact .inr ⟨y, h1, q, h2, h3⟩
    · exact .inl ((h3.trans (le_ma B ((mem_cn B hB).2 h1) q)).trans_lt (lt_pl _ _))
  rcases gi_pl B g with g | g
  · rcases ma_or B (min k K) (sd K k (pp B hB S) ++ pp B hB Y) with e | ⟨y, h1, h2, e⟩
    · rw [e] at g; exact absurd (gi_pos B g) (lt_irrefl _)
    · rw [e] at g
      rcases (mem_cn B hB).1 h1 with ⟨q, h1⟩ | h1
      · obtain ⟨y', a, b, c⟩ := hS.nf y h1 j (hj.trans h2) σ g
        exact dich ⟨y', .inl ⟨q, a⟩, b, c⟩
      · obtain ⟨y', a, b, c⟩ := hY.nf y h1 j (hj.trans h2) σ g
        exact dich ⟨y', .inr a, b, c⟩
  · rcases E_gi B hB hY.lw (hj.trans (min_le_right _ _)) g with g | g
    · refine .inl (g _ ?_)
      rcases B.mx_or K (vv B hB Y) with e | g
      · rw [e]; exact nl_le _
      · obtain ⟨y', a, b, c⟩ := hY.gi g
        exact c.trans (le_ma B ((mem_cn B hB).2 (.inr a)) ((min_le_right _ _).trans b))
    · obtain ⟨y', a, b, c⟩ := hY.gi g
      exact dich ⟨y', .inr a, b, c⟩
theorem ent_spec' {S k Y} (hS : Inv B hB S) (hY : Inv B hB Y) : B.lv (ent B hB S k Y) = min k K ∧
    B.arg (ent B hB S k Y) = pl (ma B (min k K) (sd K k (pp B hB S) ++ pp B hB Y)) (sg (E B hB k (vv B hB Y))) :=
  dn_spec B hB (B.ex _ ((min_le_right _ _).trans (Nat.le_succ K)) _ fun σ g => (ent_gi hS hY le_rfl g).resolve_right fun ⟨y, _, h1, h2, _⟩ => absurd h1 (not_lt.2 h2))
variable (B hB) in
theorem inv : ∀ W, Inv B hB W
  | nil => ⟨fun y h => (nomatch h), fun y h => (nomatch h), fun y h => (nomatch h)⟩
  | pt S k Y => by
    have hS := inv S; have hY := inv Y
    obtain ⟨h1, h2⟩ := ent_spec' (k := k) hS hY
    refine ⟨fun y h => ?_, fun y h => ?_, fun y h j hj σ g => ?_⟩
    · rcases (mem_pp B hB).1 h with rfl | h | h
      · rw [h1]; exact min_le_right _ _
      · exact hS.lev y h
      · exact hY.lev y h.1
    · rcases mem_pl _ h with h | h
      · exact (mem_pp B hB).2 (.inr (.inl (hS.sub y h)))
      · rw [List.mem_singleton.1 h]; exact (mem_pp B hB).2 (.inl rfl)
    · rcases (mem_pp B hB).1 h with rfl | h | h
      · rw [h1] at hj; rw [h2] at g
        rcases ent_gi hS hY hj g with l | ⟨y, ⟨q, a⟩ | a, b, c, d⟩
        · exact ⟨_, (mem_pp B hB).2 (.inl rfl), h1 ▸ hj, by rw [h2]; exact l.le⟩
        · exact ⟨y, (mem_pp B hB).2 (.inr (.inl a)), c, d⟩
        · exact ⟨y, (mem_pp B hB).2 (.inr (.inr ⟨a, b⟩)), c, d⟩
      · obtain ⟨y', a, b⟩ := hS.nf y h j hj σ g
        exact ⟨y', (mem_pp B hB).2 (.inr (.inl a)), b⟩
      · obtain ⟨y', a, b, c⟩ := hY.nf y h.1 j hj σ g
        rcases lt_or_ge (B.lv y') (min k K) with q | q
        · exact ⟨y', (mem_pp B hB).2 (.inr (.inr ⟨a, q⟩)), b, c⟩
        · refine ⟨_, (mem_pp B hB).2 (.inl rfl), by rw [h1]; exact hj.trans h.2.le, ?_⟩
          rw [h2]
          exact (c.trans (le_ma B ((mem_cn B hB).2 (.inr a)) q)).trans (lt_pl _ _).le
theorem lv_ent (S k Y) : B.lv (ent B hB S k Y) = min k K := (ent_spec' (inv B hB S) (inv B hB Y)).1
theorem arg_ent (S k Y) : B.arg (ent B hB S k Y) = pl (ma B (min k K) (sd K k (pp B hB S) ++ pp B hB Y)) (sg (E B hB k (vv B hB Y))) :=
  (ent_spec' (inv B hB S) (inv B hB Y)).2

/-- The parts that count lie below. -/
theorem cn_lt {S k Y y} (h : Cn B hB S k Y y) (hy : min k K ≤ B.lv y) : B.arg y < B.arg (ent B hB S k Y) := by
  rw [arg_ent]; exact (le_ma B ((mem_cn B hB).2 h) hy).trans_lt (lt_pl _ _)
omit [WellFoundedLT X] in
theorem lt_of_arg {x y : X} (h : B.lv x = B.lv y) (l : B.arg x < B.arg y) : x < y := (B.lt_iff _ _).2 (.inr ⟨h, l⟩)
omit [WellFoundedLT X] in
theorem arg_of_lt {x y : X} (h : B.lv x = B.lv y) (l : x < y) : B.arg x < B.arg y := (((B.lt_iff _ _).1 l).resolve_left (by omega)).2
/-- How entries are compared. -/
theorem ent_lt {S S' k k' Y Y'} (hk : min k' K = min k K) (l : E B hB k' (vv B hB Y') < E B hB k (vv B hB Y))
    (h : ∀ y, Cn B hB S' k' Y' y → min k K ≤ B.lv y → B.arg y < B.arg (ent B hB S k Y)) : ent B hB S' k' Y' < ent B hB S k Y := by
  refine lt_of_arg (by rw [lv_ent, lv_ent, hk]) ?_
  rw [arg_ent] at h ⊢
  rw [arg_ent, hk]
  refine pl_sg_lt ?_ l
  rcases ma_or B (min k K) (sd K k' (pp B hB S') ++ pp B hB Y') with e | ⟨y, h1, h2, e⟩
  · rw [e]; exact (nl_le _).trans_lt (lt_pl _ _)
  · rw [e]; exact h y ((mem_cn B hB).1 h1) h2
theorem lt_pt (P k Y) : vv B hB P < vv B hB (pt P k Y) := lt_pl _ _
theorem pt_mono {S P k k' Y Y'} (h : ent B hB S k Y < ent B hB P k' Y') (l : vv B hB S < vv B hB (pt P k' Y')) : vv B hB (pt S k Y) < vv B hB (pt P k' Y') := pl_sg_lt l h

/-! ### Along a call -/
variable (B hB) in
/-- `Y'` lies below `Y`, and so do the parts, but for those in `Q`. -/
def Rl (Q : X → Prop) (Y' Y : F) : Prop :=
  vv B hB Y' < vv B hB Y ∧ ∀ y ∈ pp B hB Y', (∃ y' ∈ pp B hB Y, B.lv y = B.lv y' ∧ y ≤ y') ∨ Q y
omit [WellFoundedLT X] in
theorem arg_le {x y : X} (h : B.lv x = B.lv y) (l : x ≤ y) : B.arg x ≤ B.arg y := by
  rcases l.lt_or_eq with l | rfl
  · exact (arg_of_lt h l).le
  · exact le_rfl
theorem Rl.fall {Q Y' Y S k} (h : Rl B hB Q Y' Y) (hQ : ∀ y, Q y → min k K ≤ B.lv y → B.arg y < B.arg (ent B hB S k Y)) : ent B hB S k Y' < ent B hB S k Y := by
  refine ent_lt rfl (E_mono B hB (inv B hB _).lw (inv B hB _).lw h.1) fun y hy hl => ?_
  rcases hy with hy | hy
  · exact cn_lt (.inl hy) hl
  · rcases h.2 y hy with ⟨y', h1, h2, h3⟩ | q
    · exact (arg_le h2 h3).trans_lt (cn_lt (.inr h1) (h2 ▸ hl))
    · exact hQ y q hl
theorem Rl.pt {Q Y' Y S k} (h : Rl B hB Q Y' Y) (hQ : ∀ y, Q y → min k K ≤ B.lv y → B.arg y < B.arg (ent B hB S k Y)) :
    Rl B hB (fun y => Q y ∧ B.lv y < min k K) (pt S k Y') (pt S k Y) := by
  have f := h.fall hQ
  refine ⟨pt_mono f (lt_pt _ _ _), fun y hy => ?_⟩
  rcases (mem_pp B hB).1 hy with rfl | hy | ⟨hy, hl⟩
  · exact .inl ⟨_, (mem_pp B hB).2 (.inl rfl), by rw [lv_ent, lv_ent], f.le⟩
  · exact .inl ⟨y, (mem_pp B hB).2 (.inr (.inl hy)), rfl, le_rfl⟩
  · rcases h.2 y hy with ⟨y', h1, h2, h3⟩ | q
    · exact .inl ⟨y', (mem_pp B hB).2 (.inr (.inr ⟨h1, h2 ▸ hl⟩)), h2, h3⟩
    · exact .inr ⟨q, hl⟩
theorem Rl.mono {Q Q' Y' Y} (h : Rl B hB Q Y' Y) (hQ : ∀ y, Q y → (∃ y' ∈ pp B hB Y, B.lv y = B.lv y' ∧ y ≤ y') ∨ Q' y) : Rl B hB Q' Y' Y :=
  ⟨h.1, fun y hy => (h.2 y hy).elim .inl (hQ y)⟩
variable (B hB) in
abbrev Lo (Y' Y : F) : Prop := Rl B hB (fun _ => False) Y' Y
theorem lo_plug : ∀ (C : Ctx) {Y' Y}, Lo B hB Y' Y → Lo B hB (plug C Y') (plug C Y)
  | [], _, _, h => h
  | (P, k) :: C, _, _, h => lo_plug C ((h.pt (S := P) (k := k) fun _ h => h.elim).mono fun _ h => h.1.elim)
theorem lo_leaf (S k) : Lo B hB S (pt S k nil) := ⟨lt_pt _ _ _, fun y hy => .inl ⟨y, (mem_pp B hB).2 (.inr (.inl hy)), rfl, le_rfl⟩⟩

theorem lo_rep (P j S n) : Lo B hB (rep P j S n) (pt P j (pt S 0 nil)) := by
  have hl : ∀ S', (∀ y ∈ pp B hB S', min j K ≤ B.lv y → B.arg y < B.arg (ent B hB P j (pt S 0 nil))) → ent B hB S' j S < ent B hB P j (pt S 0 nil) := fun S' h =>
    ent_lt rfl (E_mono B hB (inv B hB _).lw (inv B hB _).lw (lt_pt _ _ _)) fun y hy hl => by
      rcases hy with hy | hy
      · exact h y hy.2 hl
      · exact cn_lt (.inr ((mem_pp B hB).2 (.inr (.inl hy)))) hl
  have P0 : ∀ y ∈ pp B hB P, y ∈ pp B hB (pt P j (pt S 0 nil)) := fun y hy => (mem_pp B hB).2 (.inr (.inl hy))
  have S0 : ∀ y ∈ pp B hB S, B.lv y < min j K → y ∈ pp B hB (pt P j (pt S 0 nil)) := fun y hy l => (mem_pp B hB).2 (.inr (.inr ⟨(mem_pp B hB).2 (.inr (.inl hy)), l⟩))
  by_cases hj : j ≤ K
  · have hl : ∀ S', ent B hB S' j S < ent B hB P j (pt S 0 nil) := fun S' => by
      refine ent_lt rfl (E_mono B hB (inv B hB _).lw (inv B hB _).lw (lt_pt _ _ _)) fun y hy hl => ?_
      rcases hy with hy | hy
      · exact absurd hy.1 (by omega)
      · exact cn_lt (.inr ((mem_pp B hB).2 (.inr (.inl hy)))) hl
    have one : ∀ S', Lo B hB S' (pt P j (pt S 0 nil)) → Lo B hB (pt S' j S) (pt P j (pt S 0 nil)) := fun S' h => by
      refine ⟨pt_mono (hl _) h.1, fun y hy => ?_⟩
      rcases (mem_pp B hB).1 hy with rfl | hy | hy
      · exact .inl ⟨_, (mem_pp B hB).2 (.inl rfl), by rw [lv_ent, lv_ent], (hl _).le⟩
      · exact h.2 y hy
      · exact .inl ⟨y, S0 y hy.1 hy.2, rfl, le_rfl⟩
    have h0 : Lo B hB P (pt P j (pt S 0 nil)) := ⟨lt_pt _ _ _, fun y hy => .inl ⟨y, P0 y hy, rfl, le_rfl⟩⟩
    induction n with
    | zero => exact one P h0
    | succ n ih => exact one _ ih
  · -- a kind above K: what stands before counts, so the parts must lie strictly below
    have hj : K < j := not_le.1 hj
    let C : F → Prop := fun S' => vv B hB S' < vv B hB (pt P j (pt S 0 nil)) ∧ ∀ y ∈ pp B hB S', (min j K ≤ B.lv y → B.arg y < B.arg (ent B hB P j (pt S 0 nil))) ∧
      ∃ y' ∈ pp B hB (pt P j (pt S 0 nil)), B.lv y = B.lv y' ∧ y ≤ y'
    have one : ∀ S', C S' → C (pt S' j S) := fun S' h => by
      have l := hl S' fun y hy => (h.2 y hy).1
      refine ⟨pt_mono l h.1, fun y hy => ?_⟩
      rcases (mem_pp B hB).1 hy with rfl | hy | hy
      · exact ⟨fun _ => arg_of_lt (by rw [lv_ent, lv_ent]) l, _, (mem_pp B hB).2 (.inl rfl), by rw [lv_ent, lv_ent], l.le⟩
      · exact h.2 y hy
      · exact ⟨fun q => absurd hy.2 (not_lt.2 q), y, S0 y hy.1 hy.2, rfl, le_rfl⟩
    have h0 : C P := ⟨lt_pt _ _ _, fun y hy => ⟨cn_lt (.inl ⟨hj, hy⟩), y, P0 y hy, rfl, le_rfl⟩⟩
    have : C (rep P j S n) := by
      induction n with
      | zero => exact one P h0
      | succ n ih => exact one _ ih
    exact ⟨this.1, fun y hy => .inl (this.2 y hy).2⟩

/-- A leaf of kind above K stops at its parent. -/
theorem lo_it (S i n) (hi : K ≤ i) : Lo B hB (it S i [] n) (pt S (i + 1) nil) := by
  let C : F → Prop := fun S' => vv B hB S' < vv B hB (pt S (i + 1) nil) ∧ ∀ y ∈ pp B hB S', (K ≤ B.lv y → B.arg y < B.arg (ent B hB S (i + 1) nil)) ∧
    (B.lv y < K → y ∈ pp B hB S)
  have m1 : min (i + 1) K = K := by omega
  have h0 : C S := ⟨lt_pt _ _ _, fun y hy => ⟨fun q => cn_lt (.inl ⟨by omega, hy⟩) (by omega), fun _ => hy⟩⟩
  have one : ∀ Z, C Z → C (pt S i Z) := fun Z h => by
    have l : ent B hB S i Z < ent B hB S (i + 1) nil := ent_lt (by omega) (E_lt B hB (inv B hB _).lw (Nat.lt_succ_self i) (by omega)) fun y hy hl => by
      rcases hy with hy | hy
      · exact cn_lt (.inl ⟨by omega, hy.2⟩) hl
      · exact (h.2 y hy).1 (by omega)
    have e : B.lv (ent B hB S i Z) = K := by rw [lv_ent]; omega
    refine ⟨pt_mono l (lt_pt _ _ _), fun y hy => ?_⟩
    rcases (mem_pp B hB).1 hy with rfl | hy | hy
    · exact ⟨fun _ => arg_of_lt (by rw [e, lv_ent, m1]) l, fun q => by omega⟩
    · exact h0.2 y hy
    · exact ⟨fun q => by have := hy.2; omega, (h.2 y hy.1).2⟩
  have : C (it S i [] n) := by
    induction n with
    | zero => exact h0
    | succ n ih => exact one _ ih
  refine ⟨this.1, fun y hy => .inl ?_⟩
  have hy' := this.2 y hy
  rcases ((inv B hB _).lev y hy).lt_or_eq with q | q
  · exact ⟨y, (mem_pp B hB).2 (.inr (.inl (hy'.2 q))), rfl, le_rfl⟩
  · have e : B.lv y = B.lv (ent B hB S (i + 1) nil) := by rw [lv_ent, m1, q]
    exact ⟨_, (mem_pp B hB).2 (.inl rfl), e, (lt_of_arg e (hy'.1 q.ge)).le⟩

/-- A lower collapse has the greater argument. -/
theorem arg_anti {k i P S Y} (h : k ≤ i) (hi : i ≤ K) : B.arg (ent B hB S i Y) ≤ B.arg (ent B hB P k Y) := by
  rw [arg_ent, arg_ent]
  have e : E B hB i (vv B hB Y) = E B hB k (vv B hB Y) := by unfold E; rw [if_pos hi, if_pos (h.trans hi)]
  rw [e]
  refine pl_mono ?_
  rcases ma_or B (min i K) (sd K i (pp B hB S) ++ pp B hB Y) with e | ⟨y, h1, h2, e⟩
  · rw [e]; exact nl_le _
  · rw [e]
    refine le_ma B ((mem_cn B hB).2 ?_) (by omega)
    rcases (mem_cn B hB).1 h1 with h1 | h1
    · exact absurd h1.1 (by omega)
    · exact .inr h1

/-- **Along each call the entry falls.** -/
theorem code_lt {w v} (h : Step (Max (Iic K)) w v) : ent B hB nil 0 v < ent B hB nil 0 w := by
  cases h with
  | top => exact (lo_leaf v 0).fall fun _ h => h.elim
  | zero P j C S k => exact (lo_plug C (lo_rep P j S k)).fall fun _ h => h.elim
  | go A C S i k h =>
    by_cases hi : i + 1 ∈ Iic K
    · obtain ⟨hA, hC⟩ := h.2 hi
      have hi : i + 1 ≤ K := hi
      set Y := plug A (pt S (i + 1) nil) with hY
      let Q : X → Prop := fun y => (B.lv y < i ∧ ∃ y' ∈ pp B hB Y, B.lv y = B.lv y' ∧ y ≤ y') ∨ B.lv y = i ∧ y < ent B hB nil i Y
      let Q' : X → Prop := fun y => B.lv y = i ∧ y < ent B hB nil i Y
      have up : ∀ A : Ctx, (∀ f ∈ A, i + 1 ≤ f.2) → ∀ Z' Z, Rl B hB Q Z' Z → Rl B hB Q (plug A Z') (plug A Z) := fun A => by
        induction A with
        | nil => exact fun _ _ _ h => h
        | cons f A ih =>
          intro h1 Z' Z h
          refine ih (fun g hg => h1 g (List.mem_cons_of_mem _ hg)) _ _ ((h.pt (S := f.1) (k := f.2) fun y hy hl => ?_).mono fun _ h => .inr h.1)
          have := h1 f List.mem_cons_self
          exfalso
          rcases hy with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have fin : ∀ {Z}, Rl B hB Q Z Y → Rl B hB Q' Z Y := fun h => h.mono fun y hy => hy.imp (fun h => h.2) fun h => h
      have un : ∀ {P k}, k ≤ i → ∀ y, Q' y → B.arg y < B.arg (ent B hB P k Y) := fun hk y hy =>
        (arg_of_lt (by rw [lv_ent]; have := hy.1; omega) hy.2).trans_le (arg_anti hk (by omega))
      have key : ∀ k, Rl B hB Q (it S i A k) (pt S (i + 1) nil) := fun k => by
        induction k with
        | zero => exact (lo_leaf S (i + 1)).mono fun _ h => h.elim
        | succ k ih =>
          have r := up A hA _ _ ih
          have u : ent B hB nil i (plug A (it S i A k)) < ent B hB nil i Y := (fin r).fall fun y hy _ => un le_rfl y hy
          have u' : ent B hB S i (plug A (it S i A k)) = ent B hB nil i (plug A (it S i A k)) := by
            unfold ent en sd; rw [if_pos (by omega), if_pos (by omega)]
          refine ⟨pt_mono ((B.lt_iff _ _).2 (.inl (by rw [lv_ent, lv_ent]; omega))) (lt_pt _ _ _), fun y hy => ?_⟩
          rcases (mem_pp B hB).1 hy with rfl | hy | ⟨hy, hl⟩
          · exact .inr (.inr ⟨by rw [lv_ent]; omega, u' ▸ u⟩)
          · exact .inl ⟨y, (mem_pp B hB).2 (.inr (.inl hy)), rfl, le_rfl⟩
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
    · obtain rfl := h.1 hi
      exact (lo_plug C (lo_it S i k (by have : ¬ i + 1 ≤ K := hi; omega))).fall fun _ h => h.elim

/-- All arguments are below Ω^(1+e). -/
theorem arg_bd {e} : ∀ W, Kd (K + e) W → ∀ y ∈ pp B hB W, B.arg y < sg (B.tp hB (om B hB e))
  | nil, _, y, h => (nomatch h)
  | pt S k Y, ⟨h1, h2, h3⟩, y, h => by
    rcases (mem_pp B hB).1 h with rfl | h | h
    · exact ent_bd S Y (arg_bd S h1) (arg_bd Y h3) h2
    · exact arg_bd S h1 y h
    · exact arg_bd Y h3 y h.1
where
  ent_bd {e k} (S Y) (hS : ∀ y ∈ pp B hB S, B.arg y < sg (B.tp hB (om B hB e))) (hY : ∀ y ∈ pp B hB Y, B.arg y < sg (B.tp hB (om B hB e))) (hk : k ≤ K + e) :
      B.arg (ent B hB S k Y) < sg (B.tp hB (om B hB e)) := by
    rw [arg_ent, ← os_mono.lt_iff_lt, os_pl, os_sg, os_sg]
    refine pw_add ?_ (pw_lt (E_bd B hB (inv B hB _).lw hk))
    rw [← os_sg]
    refine os_mono ?_
    rcases ma_or B (min k K) (sd K k (pp B hB S) ++ pp B hB Y) with e | ⟨y, h1, h2, e⟩
    · rw [e]; exact nl_lt_sg _
    · rw [e]
      rcases (mem_cn B hB).1 h1 with h1 | h1
      · exact hS y h1.2
      · exact hY y h1

variable (B hB) in
/-- The terms D_0 τ with τ < Ω^(1+e). -/
abbrev Ze (e : ℕ) : Type := {x : X // B.lv x = 0 ∧ B.arg x < sg (B.tp hB (om B hB e))}
theorem kd_step' {b w v} (h : Step (Max (Iic K)) w v) (hw : Kd b w) : Kd b v := by
  cases h with
  | top => exact kd_step (.top _) hw
  | zero P j C S k => exact kd_step (.zero P j C S k) hw
  | go A C S i k h =>
    obtain ⟨h1, h2, h3, _⟩ := kd_plug.1 hw
    refine kd_plug.2 ⟨h1, ?_⟩
    induction k with
    | zero => exact h2
    | succ k ih => exact ⟨h2, by omega, kd_plug.2 ⟨fun f hf => h1 f (List.mem_append_left _ hf), ih⟩⟩
theorem rank_le {e w} (a : Acc (Dn (Max (Iic K))) w) (hw : Kd (K + e) w) :
    a.rank ≤ typein (α := Ze B hB e) (· < ·) ⟨ent B hB nil 0 w, by rw [lv_ent]; omega, arg_bd.ent_bd nil w (fun y h => (nomatch h)) (arg_bd w hw) (Nat.zero_le _)⟩ := by
  induction a with
  | intro w a ih =>
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ((ih v s (kd_step' s hw)).trans_lt ((typein_lt_typein _).2 (show ent B hB nil 0 v < ent B hB nil 0 w from code_lt s)))

variable (B hB) in
/-- **Any bounds for the kinds 1, …, K, the bound 0 above: the word 0 (K + e + 2) has at most the size of the terms D_0 τ, τ < Ω^(1+e).** -/
theorem start_le (e : ℕ) {m : ℕ → ℕ∞} (hm : ∀ i, K < i → m i = 0) : (ends_bd m (start (K + e))).rank ≤ typeLT (Ze B hB e) := by
  let m' : ℕ → ℕ∞ := fun i => if i ≤ K then ⊤ else 0
  refine (less_reach_all (m' := m') (fun i => ?_) (fun i => ?_) _).trans ?_
  · by_cases h : i ≤ K
    · simp [m', h]
    · rw [hm i (by omega)]; exact zero_le
  · by_cases h : i ≤ K <;> simp [m', h]
  have e' : ∀ i A C, Bd m' i A C ↔ Max (Iic K) i A C := bd_max (fun i h => if_neg h) (fun i h => if_pos h)
  have ac : Acc (Dn (Max (Iic K))) (start (K + e)) := by
    have : Bd m' = RoadFootReachMono.Max (Iic K) := by funext i A C; exact propext (e' i A C)
    rw [← this]; exact ends_bd m' _
  have : (ends_bd m' (start (K + e))).rank = ac.rank := by
    have : Bd m' = RoadFootReachMono.Max (Iic K) := by funext i A C; exact propext (e' i A C)
    congr 1
    rw [this]
  rw [this, Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨v, s⟩ => ?_
  obtain ⟨k, rfl⟩ := start_step s rfl
  have hk : ∀ k, Kd (K + e) (it nil (K + e) [] k) := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨trivial, le_rfl, ih⟩
  exact Order.succ_le_of_lt ((rank_le (B := B) (hB := hB) (w := pt nil 0 (it nil (K + e) [] k)) _ ⟨trivial, Nat.zero_le _, hk k⟩).trans_lt (typein_lt_type _ _))
end LogicUnity.CrossRepo.RoadFootZerosUp
