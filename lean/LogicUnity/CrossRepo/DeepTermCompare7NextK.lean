import LogicUnity.CrossRepo.DeepTermCompare7Next

/-! # The next value of a transfinite Klammersymbol above a code (`nextK`)

For a Klammersymbol `K` of codes (`KOK`: entries in normal form, nonempty, nonzero
coefficients, decreasing positions) let `A K = V (ω^·) K`. `nextK K s` is a normal form of the
least value of `A K` above `s` (`nextK_spec`). This is item (ii) of A-R1026's blocking lemma
(transfinite `nextK`/`iotaK`/`normA`), on the pattern of the finitary
`DeepTermCompare4Next`.

* **General law (`floor_sem`):** over any normal base `G` with `0 < G 0`, if
  `V G K ρ ≤ V G L x < V G K (ρ+1)` (both Klammersymbole decreasing with nonzero
  coefficients) then `ρ = 0`, `ρ = x`, `ρ = V G L x`, or some coefficient of `L` or `x`
  itself is at least `V G K ρ`. The proof follows the first difference of `K` and `L`
  (`absorb` on the smaller side, a fixed point on the larger side).
* `floor_code`: for a normal form `s`, the floor index `ρ` is `0` or the value of a subterm
  (`subsT`) of `s`.
* `iotaK`: the least candidate `0, 1, t+1` (`t` a subterm) whose value under `A K` exceeds
  `s`, found with the executable `less`; `normA`: the atom when it is a normal form, else its
  largest component. -/
namespace LogicUnity.CrossRepo.DeepTermCompare7

open Ordinal Order
open LogicUnity.CrossRepo.DeepTermCompare6 (TC compMax compMax_spec compMax_cases)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec FixAll V Entry Dec sec_zero_coef
  sec_normal sec_pos mem_range_sec sec_fix diag_eq_self_iff V_cons V_nil absorb coef_le arg_le
  mem_range_head V_normal V_pos)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (Code F F_normal F_pos good_atom good_zero
  good_node eval_atom eval_zero eval_node power power_spec plus plus_spec one one_spec
  less less_spec eq_spec eps_atom pre_of_good view valid valid_iff eval_pos_of_pre
  eval_eq_zero_iff main sz_mem_snd)

local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval
local notation "tev2" => LogicUnity.CrossRepo.TransfiniteVeblenCode.ev

/-! ## 1. The floor law over any base -/

/-- A Klammersymbol with a nonzero head coefficient has values fixed by the base. -/
theorem V_fix_base {G : O → O} (hn : IsNormal G) (hp : 0 < G 0) {e : Entry} (he : e.2 ≠ 0)
    (K : List Entry) (x : O) : G (V G (e :: K) x) = V G (e :: K) x := by
  rcases e with ⟨p, c⟩
  exact TransfiniteVeblenCodeSem.base_fix_of_sec p hn hp (pos_iff_ne_zero.2 he)
    (mem_range_head hn hp p c K x)

/-- **The floor law.** -/
theorem floor_sem : ∀ (L K : List Entry) {G : O → O} {ρ x : O}, IsNormal G → 0 < G 0 →
    Dec K → Dec L → (∀ e ∈ K, e.2 ≠ 0) → (∀ e ∈ L, e.2 ≠ 0) →
    V G K ρ ≤ V G L x → V G L x < V G K (ρ+1) →
    ρ = 0 ∨ ρ = x ∨ ρ = V G L x ∨ (∃ e ∈ L, V G K ρ ≤ e.2) ∨ V G K ρ ≤ x := by
  intro L
  induction L with
  | nil =>
    intro K G ρ x hn hp dK dL nK nL h1 h2
    cases K with
    | nil =>
      change G ρ ≤ G x at h1; change G x < G (ρ+1) at h2
      have a := hn.strictMono.le_iff_le.1 h1
      have b := Order.lt_add_one_iff.1 (hn.strictMono.lt_iff_lt.1 h2)
      exact Or.inr (Or.inl (le_antisymm a b))
    | cons e K' =>
      have fx := V_fix_base hn hp (nK e (by simp)) K' ρ
      change V G (e :: K') ρ ≤ G x at h1
      rw [← fx] at h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (hn.strictMono.le_iff_le.1 h1))))
  | cons d L' ih =>
    intro K G ρ x hn hp dK dL nK nL h1 h2
    have fs := V_fix_base hn hp (nL d (by simp)) L' x
    set s := V G (d :: L') x with hs
    cases K with
    | nil =>
      change G ρ ≤ s at h1; change s < G (ρ+1) at h2
      rw [← fs] at h1 h2
      have a := hn.strictMono.le_iff_le.1 h1
      have b := Order.lt_add_one_iff.1 (hn.strictMono.lt_iff_lt.1 h2)
      exact Or.inr (Or.inr (Or.inl (le_antisymm a b)))
    | cons e K' =>
      obtain ⟨q, dd⟩ := d
      obtain ⟨p, c⟩ := e
      set w := V G ((p, c) :: K') ρ with hw
      have AN := V_normal hn hp ((p, c) :: K')
      have dK' := List.pairwise_cons.1 dK
      have dL' := List.pairwise_cons.1 dL
      have c0 : c ≠ 0 := nK (p, c) (by simp)
      have d0 : dd ≠ 0 := nL (q, dd) (by simp)
      have spos : 0 < s := V_pos hn hp _ _
      -- the larger side: `s` is a fixed point of `A`
      have big : FixAll p (Sec p G c) s → ρ = 0 ∨ ρ = s := by
        intro fx
        by_cases small : ∀ e ∈ K', e.2 < s
        · have ab := absorb K' (sec_normal p hn hp c) (sec_pos p hn hp c) dK'.2
            (fun e he => dK'.1 e he) small fx
          have As : V G ((p, c) :: K') s = s := by rw [V_cons]; exact ab
          rw [← As] at h1 h2
          exact Or.inr (le_antisymm (AN.strictMono.le_iff_le.1 h1)
            (Order.lt_add_one_iff.1 (AN.strictMono.lt_iff_lt.1 h2)))
        · push Not at small
          obtain ⟨e, he, le⟩ := small
          have ce : e.2 ≤ V G ((p, c) :: K') 0 := coef_le hn hp 0 (List.mem_cons_of_mem _ he)
          left
          have := (h1.trans le).trans ce
          exact le_zero_iff.1 (AN.strictMono.le_iff_le.1 this)
      -- coefficients of `K` against `s`
      have cs : c ≤ s := (coef_le hn hp ρ (e := (p, c)) (by simp)).trans h1
      have c_or : c < s ∨ ρ = 0 := by
        rcases cs.lt_or_eq with lt | eq
        · exact Or.inl lt
        · right
          have ce : c ≤ V G ((p, c) :: K') 0 := coef_le hn hp 0 (e := (p, c)) (by simp)
          exact le_zero_iff.1 (AN.strictMono.le_iff_le.1 ((h1.trans eq.symm.le).trans ce))
      -- the smaller side: some component of `s` reaches `w`
      have smallSide : ∀ (g0 : O → O), IsNormal g0 → 0 < g0 0 → ∀ (L0 : List Entry), Dec L0 →
          (∀ e ∈ L0, e.1 < p) → s = V g0 L0 x → FixAll p g0 w → (∀ e ∈ L0, e ∈ (q, dd) :: L') →
          (∃ e ∈ (q, dd) :: L', w ≤ e.2) ∨ w ≤ x := by
        intro g0 gn gp L0 dL0 posL0 eq fx sub
        by_contra hno
        push Not at hno
        have ab := absorb L0 gn gp dL0 posL0 (fun e he => hno.1 e (sub e he)) fx
        have : s < w := by rw [eq, ← ab]; exact (V_normal gn gp L0).strictMono hno.2
        exact absurd h1 (not_le.2 this)
      have wfix : FixAll p G w := by
        have mem : w ∈ Set.range (Sec p G c) := mem_range_head hn hp p c K' ρ
        have := TransfiniteVeblenCodeSem.range_sec_mono p hn hp
          (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 c0)) mem
        exact (fixAll_iff_range hn hp).2 this
      rcases lt_trichotomy q p with qp | rfl | pq
      · -- smaller head position
        rcases smallSide G hn hp ((q, dd) :: L') dL (fun e he => by
            rcases List.mem_cons.1 he with rfl | he
            · exact qp
            · exact (dL'.1 e he).trans qp) rfl wfix (fun e he => he) with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rcases lt_trichotomy dd c with dc | rfl | cd
        · -- same position, smaller coefficient
          have fx := sec_fix q hn hp dc (mem_range_head hn hp q c K' ρ)
          rcases smallSide (Sec q G dd) (sec_normal q hn hp dd) (sec_pos q hn hp dd) L' dL'.2
            (fun e he => dL'.1 e he) (by rw [hs, V_cons]) fx
            (fun e he => List.mem_cons_of_mem _ he) with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · -- same head: recurse
          have r := ih K' (sec_normal q hn hp dd) (sec_pos q hn hp dd) dK'.2 dL'.2
            (fun e he => nK e (List.mem_cons_of_mem _ he))
            (fun e he => nL e (List.mem_cons_of_mem _ he)) h1 h2
          rcases r with r | r | r | ⟨e, he, le⟩ | r
          · exact Or.inl r
          · exact Or.inr (Or.inl r)
          · exact Or.inr (Or.inr (Or.inl r))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, List.mem_cons_of_mem _ he, le⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr r)))
        · -- same position, larger coefficient on `s`
          rcases c_or with lt | r
          · have fx := sec_fix q hn hp cd (mem_range_head hn hp q dd L' x)
            rcases big fx with r | r
            · exact Or.inl r
            · exact Or.inr (Or.inr (Or.inl r))
          · exact Or.inl r
      · -- larger head position on `s`
        rcases c_or with lt | r
        · have fq := sec_fix q hn hp (pos_iff_ne_zero.2 d0) (mem_range_head hn hp q dd L' x)
          rw [sec_zero_coef] at fq
          have dz := fq.2 p pq
          have mem := (diag_eq_self_iff p hn hp spos).1 dz
          rcases big (sec_fix p hn hp lt mem) with r | r
          · exact Or.inl r
          · exact Or.inr (Or.inr (Or.inl r))
        · exact Or.inl r

/-! ## 2. Codes -/

/-- Klammersymbole of codes. -/
def KOK (K : List (TC × TC)) : Prop :=
  (∀ e ∈ K, e.1.Good ∧ e.2.Good) ∧ K ≠ [] ∧ (∀ e ∈ K, e.2 ≠ .zero) ∧ Dec (K.map tev2)

noncomputable def AK (K : List (TC × TC)) : O → O := V F (K.map tev2)

theorem AK_atom (K : List (TC × TC)) (x : TC) : tev (.atom K x) = AK K (tev x) := eval_atom K x

theorem KOK.nz {K : List (TC × TC)} (hK : KOK K) : ∀ e ∈ K.map tev2, e.2 ≠ 0 := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  exact (eval_pos_of_pre (pre_of_good (hK.1 d hd).2) (hK.2.2.1 d hd)).ne'

theorem KOK.pre {K : List (TC × TC)} (hK : KOK K) {x : TC} (hx : x.Good) : (Code.atom K x).Pre :=
  ⟨hK.1, hx, hK.2.1, hK.2.2.1, hK.2.2.2⟩

theorem AK_normal (K : List (TC × TC)) : IsNormal (AK K) := V_normal F_normal F_pos _

theorem AK_fix {K : List (TC × TC)} (hK : KOK K) (x : O) : F (AK K x) = AK K x := by
  obtain ⟨d, K', rfl⟩ := List.exists_cons_of_ne_nil hK.2.1
  unfold AK
  rw [List.map_cons]
  exact V_fix_base F_normal F_pos (hK.nz _ (by simp)) _ x

/-- The normal form of `A K x`. -/
def normA (K : List (TC × TC)) (x : TC) : TC :=
  if valid (.atom K x) then .atom K x else compMax K x

theorem normA_spec {K : List (TC × TC)} (hK : KOK K) {x : TC} (hx : x.Good) :
    (normA K x).Good ∧ tev (normA K x) = AK K (tev x) := by
  unfold normA
  split_ifs with hv
  · exact ⟨(valid_iff _).1 hv, AK_atom K x⟩
  · obtain ⟨cg, lx, lK⟩ := compMax_spec K x (fun e he => (hK.1 e he).2) hx
    refine ⟨cg, le_antisymm ?_ ?_⟩
    · rcases compMax_cases K x with h | ⟨d, hd, h⟩
      · rw [h]; exact arg_le F_normal F_pos _ _
      · rw [h]
        exact coef_le F_normal F_pos _ (List.mem_map.2 ⟨d, hd, rfl⟩)
    · by_contra lt
      push Not at lt
      apply hv
      rw [valid_iff, good_atom]
      refine ⟨hK.1, hx, hK.2.1, hK.2.2.1, hK.2.2.2, fun e he => ?_, ?_⟩
      · rw [AK_atom]; exact (lK e he).trans_lt lt
      · rw [AK_atom]; exact lx.trans_lt lt

/-! ### Subterms -/

def subsT : TC → List TC
  | .zero => [.zero]
  | .atom L y => .atom L y :: ((L.attach.flatMap fun e => subsT e.1.2) ++ subsT y)
  | .node e n r => .node e n r :: subsT e
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sz_mem_snd (Subtype.property ‹{x // x ∈ _}›); omega)

theorem self_mem_subsT (t : TC) : t ∈ subsT t := by
  cases t <;> rw [subsT] <;> simp

theorem subsT_atom_y {L : List (TC × TC)} {y t : TC} (h : t ∈ subsT y) :
    t ∈ subsT (.atom L y) := by
  rw [subsT]; simp [h]

theorem subsT_atom_c {L : List (TC × TC)} {y t : TC} {d : TC × TC} (hd : d ∈ L)
    (h : t ∈ subsT d.2) : t ∈ subsT (.atom L y) := by
  rw [subsT]
  refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
  exact List.mem_flatMap.2 ⟨⟨d, hd⟩, List.mem_attach _ _, h⟩

theorem subsT_node {e r t : TC} {n : ℕ} (h : t ∈ subsT e) : t ∈ subsT (.node e n r) := by
  rw [subsT]; exact List.mem_cons_of_mem _ h

theorem good_of_mem_subsT : ∀ (N : ℕ) (t : TC), sizeOf t < N → t.Good → ∀ u ∈ subsT t, u.Good
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N+1, t, hs, ht, u, hu => by
    cases t with
    | zero =>
      rw [subsT] at hu; obtain rfl := List.mem_singleton.1 hu; exact good_zero
    | atom L y =>
      obtain ⟨gL, gy, -⟩ := good_atom.1 ht
      rw [subsT] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ht
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨⟨d, hd⟩, -, hu⟩ := List.mem_flatMap.1 hu
        have := sz_mem_snd hd
        simp only [Code.atom.sizeOf_spec] at hs
        exact good_of_mem_subsT N d.2 (by omega) (gL d hd).2 u hu
      · simp only [Code.atom.sizeOf_spec] at hs
        exact good_of_mem_subsT N y (by omega) gy u hu
    | node e n r =>
      rw [subsT] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ht
      · simp only [Code.node.sizeOf_spec] at hs
        exact good_of_mem_subsT N e (by omega) (good_node.1 ht).1 u hu

/-! ### The floor index is a subterm -/

theorem floor_code {K : List (TC × TC)} (hK : KOK K) :
    ∀ (N : ℕ) (s : TC), sizeOf s < N → s.Good → ∀ ρ : O, AK K ρ ≤ tev s → tev s < AK K (ρ+1) →
      ρ = 0 ∨ ∃ t ∈ subsT s, tev t = ρ := by
  have An := AK_normal K
  have Apos : ∀ x, 0 < AK K x := fun x => V_pos F_normal F_pos _ _
  intro N
  induction N with
  | zero => intro s h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro s hs gs ρ h1 h2
    cases s with
    | zero => rw [eval_zero] at h1; exact absurd h1 (not_le.2 (Apos ρ))
    | node e n r =>
      have V := view gs (by simp)
      have ge : e.Good := (good_node.1 gs).1
      simp only [Code.node.sizeOf_spec] at hs
      have ew : (ω : O) ^ AK K ρ = AK K ρ := AK_fix hK ρ
      have e1 : AK K ρ ≤ tev e := by
        by_contra lt
        push Not at lt
        have := V.lt_pow lt
        rw [ew] at this
        exact absurd h1 (not_le.2 this)
      have e2 : tev e < AK K (ρ+1) :=
        ((right_le_opow _ one_lt_omega0).trans V.pow_le).trans_lt h2
      rcases ih e (by omega) ge ρ e1 e2 with r | ⟨t, ht, r⟩
      · exact Or.inl r
      · exact Or.inr ⟨t, subsT_node ht, r⟩
    | atom L x =>
      obtain ⟨gL, gx, hne, hc0, hdec, hcl, hxl⟩ := good_atom.1 gs
      simp only [Code.atom.sizeOf_spec] at hs
      have nL : ∀ e ∈ L.map tev2, e.2 ≠ 0 := by
        intro e he
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
        exact (eval_pos_of_pre (pre_of_good (gL d hd).2) (hc0 d hd)).ne'
      rw [AK_atom] at h1 h2 hcl hxl
      have F := floor_sem (L.map tev2) (K.map tev2) F_normal F_pos hK.2.2.2 hdec hK.nz nL h1 h2
      rcases F with r | r | r | ⟨e, he, le⟩ | le
      · exact Or.inl r
      · exact Or.inr ⟨x, subsT_atom_y (self_mem_subsT x), r.symm⟩
      · exact Or.inr ⟨.atom L x, self_mem_subsT _, by rw [AK_atom]; exact r.symm⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
        have := sz_mem_snd hd
        rcases ih d.2 (by omega) (gL d hd).2 ρ le ((hcl d hd).trans h2) with r | ⟨t, ht, r⟩
        · exact Or.inl r
        · exact Or.inr ⟨t, subsT_atom_c hd ht, r⟩
      · rcases ih x (by omega) gx ρ le (hxl.trans h2) with r | ⟨t, ht, r⟩
        · exact Or.inl r
        · exact Or.inr ⟨t, subsT_atom_y ht, r⟩

/-! ### The least index -/

def cands (s : TC) : List TC := .zero :: one :: (subsT s).map (fun t => plus t one)

theorem cands_good {s : TC} (hs : s.Good) : ∀ t ∈ cands s, t.Good := by
  intro t ht
  rcases List.mem_cons.1 ht with rfl | ht
  · exact good_zero
  rcases List.mem_cons.1 ht with rfl | ht
  · exact one_spec.1
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact (plus_spec u one (good_of_mem_subsT _ s (Nat.lt_succ_self _) hs u hu) one_spec.1).1

/-- The least ordinal index whose value exceeds `s` is the value of a candidate. -/
theorem iota_exists {K : List (TC × TC)} (hK : KOK K) {s : TC} (hs : s.Good) :
    ∃ t ∈ cands s, tev s < AK K (tev t) ∧ ∀ x, tev s < AK K x → tev t ≤ x := by
  have An := AK_normal K
  set S := {x : O | tev s < AK K x}
  have ne : S.Nonempty := ⟨tev s + 1, (Order.lt_add_one_iff.2 le_rfl).trans_le An.strictMono.le_apply⟩
  set ι := sInf S
  have mem : ι ∈ S := csInf_mem ne
  have least : ∀ x ∈ S, ι ≤ x := fun x hx => csInf_le' hx
  have below : ∀ x < ι, AK K x ≤ tev s := fun x hx => not_lt.1 fun h => absurd (least x h) (not_le.2 hx)
  suffices ∃ t ∈ cands s, tev t = ι by
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, e ▸ mem, fun x hx => e ▸ least x hx⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit ι with h0 | ⟨ρ, hρ⟩ | lι
  · exact ⟨.zero, by simp [cands], by rw [eval_zero, h0]⟩
  · rw [Order.succ_eq_add_one] at hρ
    have h1 : AK K ρ ≤ tev s := below ρ (hρ ▸ lt_add_one ρ)
    have h2 : tev s < AK K (ρ+1) := hρ ▸ mem
    rcases floor_code hK _ s (Nat.lt_succ_self _) hs ρ h1 h2 with r | ⟨t, ht, r⟩
    · refine ⟨one, by simp [cands], ?_⟩
      rw [one_spec.2, ← hρ, r, zero_add]
    · obtain ⟨pg, pv⟩ := plus_spec t one (good_of_mem_subsT _ s (Nat.lt_succ_self _) hs t ht)
        one_spec.1
      refine ⟨plus t one, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨t, ht, rfl⟩)), ?_⟩
      rw [pv, one_spec.2, r, hρ]
  · exfalso
    have : AK K ι ≤ tev s := (An.le_iff_forall_le lι).2 fun x hx => below x hx
    exact absurd mem (not_lt.2 this)

/-- The least candidate. -/
def iotaK (K : List (TC × TC)) (s : TC) : TC :=
  (cands s).foldl (fun best c => if less s (.atom K c) && less c best then c else best) (plus s one)

theorem iotaK_spec {K : List (TC × TC)} (hK : KOK K) {s : TC} (hs : s.Good) :
    (iotaK K s).Good ∧ tev s < AK K (tev (iotaK K s)) ∧
      ∀ x, tev s < AK K x → tev (iotaK K s) ≤ x := by
  have An := AK_normal K
  have acc : ∀ t, t.Good → (less s (.atom K t) = true ↔ tev s < AK K (tev t)) := by
    intro t ht
    rw [(main s (.atom K t)).1 hs (hK.pre ht), AK_atom]
  have gc := cands_good hs
  -- the fold keeps a satisfying candidate of least value
  have inv : ∀ (l : List TC), (∀ t ∈ l, t.Good) → ∀ b : TC, b.Good → tev s < AK K (tev b) →
      let r := l.foldl (fun best c => if less s (.atom K c) && less c best then c else best) b
      r.Good ∧ tev s < AK K (tev r) ∧ tev r ≤ tev b ∧
        ∀ c ∈ l, tev s < AK K (tev c) → tev r ≤ tev c := by
    intro l
    induction l with
    | nil => intro _ b gb hb; exact ⟨gb, hb, le_rfl, fun c hc => by simp at hc⟩
    | cons c l ih =>
      intro gl b gb hb
      simp only [List.foldl_cons]
      have gcc := gl c (by simp)
      set m := if less s (.atom K c) && less c b then c else b
      have hm : m.Good ∧ tev s < AK K (tev m) ∧ tev m ≤ tev b ∧
          (tev s < AK K (tev c) → tev m ≤ tev c) := by
        simp only [m]
        split
        next h =>
          simp only [Bool.and_eq_true] at h
          exact ⟨gcc, (acc c gcc).1 h.1, ((less_spec gcc gb).1 h.2).le, fun _ => le_rfl⟩
        next h =>
          simp only [Bool.and_eq_true, not_and] at h
          refine ⟨gb, hb, le_rfl, fun hc => ?_⟩
          exact not_lt.1 fun lt => h ((acc c gcc).2 hc) ((less_spec gcc gb).2 lt)
      obtain ⟨g, sat, le, least⟩ := ih (fun t ht => gl t (by simp [ht])) m hm.1 hm.2.1
      refine ⟨g, sat, le.trans hm.2.2.1, fun d hd hsat => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact le.trans (hm.2.2.2 hsat)
      · exact least d hd hsat
  obtain ⟨pg, pv⟩ := plus_spec s one hs one_spec.1
  have psat : tev s < AK K (tev (plus s one)) := by
    rw [pv, one_spec.2]
    exact (Order.lt_add_one_iff.2 le_rfl).trans_le An.strictMono.le_apply
  obtain ⟨g, sat, -, least⟩ := inv (cands s) gc _ pg psat
  obtain ⟨t, ht, tsat, tleast⟩ := iota_exists hK hs
  refine ⟨g, sat, fun x hx => (least t ht tsat).trans (tleast x hx)⟩

/-- **The next value of a Klammersymbol above a code.** -/
def nextK (K : List (TC × TC)) (s : TC) : TC := normA K (iotaK K s)

theorem nextK_spec {K : List (TC × TC)} (hK : KOK K) {s : TC} (hs : s.Good) :
    (nextK K s).Good ∧ IsLeast {z : O | tev s < z ∧ z ∈ Set.range (AK K)} (tev (nextK K s)) := by
  obtain ⟨ig, isat, ileast⟩ := iotaK_spec hK hs
  obtain ⟨ng, nv⟩ := normA_spec hK ig
  unfold nextK
  refine ⟨ng, ⟨by rw [nv]; exact isat, ⟨_, nv.symm⟩⟩, ?_⟩
  rintro z ⟨sz, ⟨y, rfl⟩⟩
  rw [nv]
  exact (AK_normal K).monotone (ileast y sz)

end LogicUnity.CrossRepo.DeepTermCompare7

#print axioms LogicUnity.CrossRepo.DeepTermCompare7.floor_sem
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.floor_code
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.normA_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.iotaK_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.nextK_spec
