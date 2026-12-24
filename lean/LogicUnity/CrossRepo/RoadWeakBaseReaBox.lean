import LogicUnity.CrossRepo.RoadWeakBaseResUp
import LogicUnity.CrossRepo.RoadWeakBaseClrOrd

/-!
# WEAK BASE: the argument with boxes, for any measure

**`box_no`**: let E be a linear order of the model such that the names over E are a well-order, that is WO(ω^E). A sequence v lies in a box a; each box has a measure in E; and if a box contains v_n and a later v_k, then v_k lies in one of finitely many boxes with smaller measures that are computed from the box and v_n. This is impossible.
The proof keeps a finite list of boxes, those with larger measures first. When v_n is read, one box that contains it is replaced by the boxes with smaller measures (`step_box`); then the list of the measures descends as a name over E. That every later v_k lies in a box of the list is a Π⁰₁ statement, and is proved by induction. `dickson` is a case of this argument.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rea
open LogicUnity.CrossRepo.WeakBase Res
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Boxes with a measure -/

section
variable {E M : Set 𝔐.N} (lE : Lin E M) {B : 𝔐.N → Prop} (hB : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => B (v 0)) {In : 𝔐.N → 𝔐.N → Prop} (hIn : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => In (v 0) (v 1))
  {μ : 𝔐.N → 𝔐.N} (hμ : Fn fun v : Fin 1 → 𝔐.N => μ (v 0)) (μE : ∀ b, B b → μ b ∈ E) {J : 𝔐.N → 𝔐.N} (hJ : Fn fun v : Fin 1 → 𝔐.N => J (v 0))
  {Ok : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hOk : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Ok (v 0) (v 1) (v 2)) {ch : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hch : Fn fun v : Fin 3 → 𝔐.N => ch (v 0) (v 1) (v 2))
  (step : ∀ b x j, B b → Ok b x j → B (ch b x j) ∧ Less M (μ (ch b x j)) (μ b))
include lE

/-- A list of boxes, those with larger measures first. -/
def Lst (M : Set 𝔐.N) (B : 𝔐.N → Prop) (μ : 𝔐.N → 𝔐.N) (l : 𝔐.N) : Prop := (∀ i, i < len l → B (ent l i)) ∧ ∀ i, i < len l → ∀ j, j < i → ¬ Less M (μ (ent l j)) (μ (ent l i))
/-- Each box of l is in l′, or it contains x and the boxes made from it and x are in l′. -/
def Cvr (In : 𝔐.N → 𝔐.N → Prop) (J : 𝔐.N → 𝔐.N) (Ok : 𝔐.N → 𝔐.N → 𝔐.N → Prop) (ch : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) (l x l' : 𝔐.N) : Prop := ∀ i, i < len l → (∃ i', i' < len l' ∧ ent l' i' = ent l i) ∨
  (In (ent l i) x ∧ ∀ j, j < J x → Ok (ent l i) x j → ∃ i', i' < len l' ∧ ent l' i' = ch (ent l i) x j)
/-- The list of the measures descends. -/
def Dsc (M : Set 𝔐.N) (μ : 𝔐.N → 𝔐.N) (l l' : 𝔐.N) : Prop := ∃ q, q < len l ∧ (q ≤ len l' ∧ (∀ i, i < q → μ (ent l' i) = μ (ent l i)) ∧ (q = len l' ∨ (q < len l' ∧ Less M (μ (ent l' q)) (μ (ent l q)))))

include hB hIn hμ μE hJ hOk hch step

theorem step_box {l x p : 𝔐.N} (hl : Lst M B μ l) (hp : p < len l) (hx : In (ent l p) x) : ∃ l', Lst M B μ l' ∧ Cvr In J Ok ch l x l' ∧ Dsc M μ l l' := by
  obtain ⟨good, srt⟩ := hl
  have gE {i : 𝔐.N} (hi : i < len l) := μE _ (good i hi)
  have hM : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Less M (v 0) (v 1) := Fn0.less lE.graph (.var 0) (.var 1)
  obtain ⟨b, hb⟩ : ∃ b, b = ent l p := ⟨_, rfl⟩
  have gb : B b := hb ▸ good p hp
  have srt' {i j : 𝔐.N} (hi : i < len l) (h : j ≤ i) : ¬ Less M (μ (ent l j)) (μ (ent l i)) := by
    rcases h.eq_or_lt with rfl | h
    exacts [lE.irr _ (gE hi), srt i hi j h]
  -- the first place after the boxes with the measure of b
  obtain ⟨q1, h1, m1⟩ := sig_least (P := fun q => q = len l ∨ (q < len l ∧ Less M (μ (ent l q)) (μ b))) (Sig0.sig1 (by rdd [hM.ap2, hμ.app1])) (.inl rfl)
  have ql : q1 ≤ len l := h1.elim le_of_eq fun h => h.1.le
  have pq : p < q1 := by
    by_contra c
    have c := not_lt.mp c
    rcases h1 with h | ⟨-, h⟩
    · exact absurd (c.trans_lt hp) (h ▸ RCA0.irrefl _)
    · exact srt' hp c (hb ▸ h)
  obtain ⟨q, rfl⟩ := (zero_or_succ q1).resolve_left fun h => not_lt_zero p (h ▸ pq)
  have pq := (lt_succ_le _ _).mp pq
  have q0 : q < len l := (succ_le _ _).mp ql
  have eq0 {i : 𝔐.N} (h : p ≤ i) (hi : i ≤ q) : μ (ent l i) = μ b := by
    have il := hi.trans_lt q0
    rcases lE.tot _ _ (gE il) (hb ▸ gE hp : μ b ∈ E) with c | c | c
    · exact absurd (.inr ⟨il, c⟩) (m1 i ((lt_succ_le _ _).mpr hi))
    · exact c
    · exact absurd (hb ▸ c) (srt' il h)
  have tl {i : 𝔐.N} (h : q < i) (hi : i < len l) : Less M (μ (ent l i)) (μ b) := by
    have h := (succ_le _ _).mpr h
    rcases h1 with e | ⟨h2, h3⟩
    · exact absurd (h.trans_lt hi) (e ▸ RCA0.irrefl _)
    · rcases lE.tot _ _ (gE hi) (gE h2) with c | c | c
      · exact lE.tr _ _ _ (gE hi) (gE h2) (hb ▸ gE hp) c h3
      · exact c ▸ h3
      · exact absurd c (srt' hi h)
  -- the new boxes and the boxes after q
  obtain ⟨-, C2, C3⟩ := mkS_spec (g := fun j => ch b x j) (by rdd [hch.app3]) (J x)
  generalize mkS (J x) (fun j => ch b x j) = C at C2 C3
  let P (z : 𝔐.N) : Prop := (∃ j, j < J x ∧ (Ok b x j ∧ z = ch b x j)) ∨ ∃ i, i < len l ∧ (q < i ∧ z = ent l i)
  have hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0) := by simp only [P]; rdd [hOk.ap3, hch.app3, hJ.app1]
  have PB {z : 𝔐.N} (h : P z) : B z ∧ Less M (μ z) (μ b) := by
    rcases h with ⟨j, -, h, rfl⟩ | ⟨i, hi, h, rfl⟩
    exacts [step b x j gb h, ⟨good i hi, tl h hi⟩]
  have Pb {z : 𝔐.N} (h : P z) : z < C + l + 1 := by
    rcases h with ⟨j, hj, -, rfl⟩ | ⟨i, -, -, rfl⟩
    · rw [← C3 j hj]; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans le_self_add)
    · exact (lt_succ_le _ _).mpr ((ent_le _ _).trans le_add_self)
  let R (z w : 𝔐.N) : Prop := Less M (μ w) (μ z) ∨ (μ w = μ z ∧ z < w)
  have lR : Lin {z | B z} (relSet R) := by
    refine ⟨set0 hB, relSet_mem (by simp only [R]; rdd [hM.ap2, hμ.app1]), fun z hz h => ?_, fun x y z hx hy hz h k => mem_relSet.mpr ?_, fun x y hx hy => ?_⟩
    · rcases mem_relSet.mp h with h | h
      exacts [lE.irr _ (μE z hz) h, RCA0.irrefl _ h.2]
    · rcases mem_relSet.mp h with h | ⟨h, h'⟩ <;> rcases mem_relSet.mp k with k | ⟨k, k'⟩
      · exact .inl (lE.tr _ _ _ (μE z hz) (μE y hy) (μE x hx) k h)
      · exact .inl (k ▸ h)
      · exact .inl (h ▸ k)
      · exact .inr ⟨k.trans h, h'.trans k'⟩
    · rcases lE.tot _ _ (μE x hx) (μE y hy) with c | c | c
      · exact .inr (.inr (mem_relSet.mpr (.inl c)))
      · rcases lt_trichotomy x y with d | d | d
        · exact .inl (mem_relSet.mpr (.inr ⟨c.symm, d⟩))
        · exact .inr (.inl d)
        · exact .inr (.inr (mem_relSet.mpr (.inr ⟨c, d⟩)))
      · exact .inl (mem_relSet.mpr (.inl c))
  obtain ⟨N, hN1, hN⟩ := sort_ex lR hP (fun z h => (PB h).1) (C + l + 1)
  have Ne {j : 𝔐.N} (hj : j < len N) : P (ent N j) := ((hN _).mp ⟨j, hj, rfl⟩).2
  have toN {z : 𝔐.N} (h : P z) : ∃ j, j < len N ∧ ent N j = z := (hN z).mpr ⟨Pb h, h⟩
  have idx {i : 𝔐.N} (hi : i < q + len N) : i < p ∨ (p ≤ i ∧ i < q) ∨ ∃ j, j < len N ∧ i = q + j := by
    rcases lt_or_ge i p with h | h
    · exact .inl h
    rcases lt_or_ge i q with h' | h'
    · exact .inr (.inl ⟨h, h'⟩)
    obtain ⟨j, rfl⟩ := le_iff_exists_add.mp h'
    exact .inr (.inr ⟨j, (add_lt_add_iff_left q).mp hi, rfl⟩)
  have no {j : 𝔐.N} : ¬ q + j < q := not_lt.mpr le_self_add
  obtain ⟨l', -, l1, l2⟩ := exists_seq (R := fun i z => (i < p ∧ z = ent l i) ∨ ((p ≤ i ∧ i < q) ∧ z = ent l (i + 1)) ∨ ∃ j, j < len N ∧ (i = q + j ∧ z = ent N j)) (by bdd [Fn0.len, Fn0.ent]) (q + len N) fun i hi => by
      rcases idx hi with h | h | ⟨j, h, e⟩
      exacts [⟨_, .inl ⟨h, rfl⟩⟩, ⟨_, .inr (.inl ⟨h, rfl⟩)⟩, ⟨_, .inr (.inr ⟨j, h, e, rfl⟩)⟩]
  have qT : q ≤ q + len N := le_self_add
  have a1 {i : 𝔐.N} (h : i < p) : ent l' i = ent l i := by
    rcases l2 i ((h.trans_le pq).trans_le qT) with ⟨-, e⟩ | ⟨k, -⟩ | ⟨j, -, e, -⟩
    · exact e
    · exact absurd h (not_lt.mpr k.1)
    · exact absurd (e ▸ h.trans_le pq) no
  have a2 {i : 𝔐.N} (h : p ≤ i) (h' : i < q) : ent l' i = ent l (i + 1) := by
    rcases l2 i (h'.trans_le qT) with ⟨k, -⟩ | ⟨-, e⟩ | ⟨j, -, e, -⟩
    · exact absurd k (not_lt.mpr h)
    · exact e
    · exact absurd (e ▸ h') no
  have a3 {j : 𝔐.N} (h : j < len N) : ent l' (q + j) = ent N j := by
    rcases l2 (q + j) (add_lt_add_right h q) with ⟨k, -⟩ | ⟨k, -⟩ | ⟨j', -, e, e'⟩
    · exact absurd (k.trans_le pq) no
    · exact absurd k.2 no
    · rw [e', add_left_cancel e]
  have pre {i : 𝔐.N} (h : i < q) : μ (ent l' i) = μ (ent l i) := by
    rcases lt_or_ge i p with k | k
    · rw [a1 k]
    · rw [a2 k h, eq0 k h.le, eq0 (k.trans (lt_succ_self i).le) ((succ_le _ _).mpr h)]
  refine ⟨l', ⟨fun i h => ?_, fun i h j ji => ?_⟩, fun i h => ?_, q, q0, l1 ▸ qT, fun i h => pre h, ?_⟩
  · rcases idx (l1 ▸ h) with k | ⟨k, k'⟩ | ⟨j, k, rfl⟩
    · rw [a1 k]; exact good i (k.trans hp)
    · rw [a2 k k']; exact good _ (((succ_le _ _).mpr k').trans_lt q0)
    · rw [a3 k]; exact (PB (Ne k)).1
  · rw [l1] at h
    rcases lt_or_ge i q with k | k
    · rw [pre k, pre (ji.trans k)]; exact srt i (k.trans q0) j ji
    obtain ⟨a, rfl⟩ := le_iff_exists_add.mp k
    have ha := (add_lt_add_iff_left q).mp h
    obtain ⟨n1, n2⟩ := PB (Ne ha)
    rw [a3 ha]
    rcases lt_or_ge j q with k' | k'
    · rw [pre k']
      intro c
      have jl := k'.trans q0
      have := lE.tr _ _ _ (gE jl) (μE _ n1) (μE _ gb) c n2
      rcases lt_or_ge j p with d | d
      · exact srt p hp j d (hb ▸ this)
      · rw [eq0 d k'.le] at this; exact lE.irr _ (μE _ gb) this
    · obtain ⟨a', rfl⟩ := le_iff_exists_add.mp k'
      have aa := (add_lt_add_iff_left q).mp ji
      rw [a3 (aa.trans ha)]
      intro c
      rcases mem_relSet.mp (hN1.inc a ha a' aa) with d | ⟨d, -⟩
      · exact lE.asymm (μE _ (PB (Ne (aa.trans ha))).1) (μE _ n1) c d
      · exact lE.irr _ (μE _ n1) (d ▸ c)
  · have inN {z : 𝔐.N} (h : P z) : ∃ i', i' < len l' ∧ ent l' i' = z := by
      obtain ⟨j, hj, e⟩ := toN h
      exact ⟨q + j, l1 ▸ add_lt_add_right hj q, (a3 hj).trans e⟩
    rcases lt_trichotomy i p with k | rfl | k
    · exact .inl ⟨i, l1 ▸ (k.trans_le pq).trans_le qT, a1 k⟩
    · rw [← hb] at hx ⊢
      exact .inr ⟨hx, fun j hj ok => inN (.inl ⟨j, hj, ok, rfl⟩)⟩
    · refine .inl ?_
      rcases lt_or_ge q i with k' | k'
      · exact inN (.inr ⟨i, h, k', rfl⟩)
      · obtain ⟨i, rfl⟩ := (zero_or_succ i).resolve_left fun h => not_lt_zero p (h ▸ k)
        have k' := (succ_le _ _).mp k'
        exact ⟨i, l1 ▸ k'.trans_le qT, a2 ((lt_succ_le _ _).mp k) k'⟩
  · rw [l1]
    rcases (_root_.zero_le (a := len N)).eq_or_lt with h | h
    · left; rw [← h, _root_.add_zero]
    · refine .inr ⟨by have := add_lt_add_right h q; rwa [_root_.add_zero] at this, ?_⟩
      have := a3 h
      rw [_root_.add_zero] at this
      rw [this, eq0 pq le_rfl]; exact (PB (Ne h)).2

/-- **No sequence survives in the boxes.** -/
theorem box_no (W : WO (Pw E M) (LexL M)) {v : 𝔐.N → 𝔐.N} (hv : Fn fun w : Fin 1 → 𝔐.N => v (w 0)) {a : 𝔐.N} (Ba : B a) (ia : ∀ n, In a (v n))
    (ref : ∀ n k b, n < k → B b → In b (v n) → In b (v k) → ∃ j, j < J (v n) ∧ (Ok b (v n) j ∧ In (ch b (v n) j) (v k))) : False := by
  have hM : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Less M (v 0) (v 1) := Fn0.less lE.graph (.var 0) (.var 1)
  have hSt : Sig0 𝔐 fun w : Fin 1 → 𝔐.N => Lst M B μ (w 0) := by simp only [Lst]; rdd [hB.ap1, hM.ap2, hμ.app1]
  obtain ⟨s, -, a1, a2⟩ := one_term a
  have sta : Lst M B μ s := by
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩ <;> obtain rfl := lt_one (a1 ▸ hi)
    · rw [a2]; exact Ba
    · exact absurd hj (not_lt_zero j)
  obtain ⟨g, hg, g0, gs⟩ := rec_fn (R := fun n l l' => (∃ p, p < len l ∧ In (ent l p) (v n)) → Cvr In J Ok ch l (v n) l' ∧ Dsc M μ l l')
    (by simp only [Cvr, Dsc]; rdd [hv.app1, hIn.ap2, hM.ap2, hOk.ap3, hμ.app1, hJ.app1, hch.app3]) hSt sta fun n l hl => by
    by_cases h : ∃ p, p < len l ∧ In (ent l p) (v n)
    · obtain ⟨p, hp, hx⟩ := id h
      obtain ⟨l', h1, h2⟩ := step_box lE hB hIn hμ μE hJ hOk hch step hl hp hx
      exact ⟨l', h1, fun _ => h2⟩
    · exact ⟨l, hl, fun k => absurd k h⟩
  have inv : ∀ n, ∀ k, n ≤ k → ∃ p, p < len (g n) ∧ In (ent (g n) p) (v k) := by
    refine pi_induction (Pi1.mk (R := fun w k => w 0 ≤ k → ∃ p, p < len (g (w 0)) ∧ In (ent (g (w 0)) p) (v k)) (by rdd [hIn.ap2, hv.app1, hg.app1])) (fun k _ => ?_) fun n ih k hk => ?_
    · rw [g0]; exact ⟨0, a1.symm ▸ zero_lt_one', by rw [a2]; exact ia k⟩
    · have nk := (succ_le _ _).mp hk
      obtain ⟨cv, -⟩ := (gs n).2 (ih n le_rfl)
      obtain ⟨p, hp, hx⟩ := ih k nk.le
      rcases cv p hp with ⟨i', h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i', h1, by rw [h2]; exact hx⟩
      · obtain ⟨j, j1, j2, j3⟩ := ref n k _ nk ((gs n).1.1 p hp) h1 hx
        obtain ⟨i', h3, h4⟩ := h2 j j1 j2
        exact ⟨i', h3, by rw [h4]; exact j3⟩
  -- the lists of the measures
  let A (n : 𝔐.N) : 𝔐.N := mkS (len (g n)) fun i => μ (ent (g n) i)
  have hA : Fn fun w : Fin 1 → 𝔐.N => A (w 0) := Fn.mkS (B := fun w : Fin 1 → 𝔐.N => len (g (w 0))) (g := fun w i => μ (ent (g (w 0)) i)) (by rdd [hg.app1]) (by rdd [hμ.app1, hg.app1])
  have As (n : 𝔐.N) := mkS_spec (g := fun i => μ (ent (g n) i)) (by rdd [hμ.app1]) (len (g n))
  refine wo_no W hA (fun n => ⟨(As n).1, fun i hi => ?_, fun i hi j hj => ?_⟩) fun n => lexL.mpr ?_
  · have hi := (As n).2.1 ▸ hi
    rw [(As n).2.2 i hi]; exact μE _ ((gs n).1.1 i hi)
  · have hi := (As n).2.1 ▸ hi
    rw [(As n).2.2 i hi, (As n).2.2 j (hj.trans hi)]; exact (gs n).1.2 i hi j hj
  · obtain ⟨-, q, q1, q2, q3, q4⟩ := (gs n).2 (inv n n le_rfl)
    have e : len (A n) = len (g n) := (As n).2.1
    have e' : len (A (n + 1)) = len (g (n + 1)) := (As (n + 1)).2.1
    refine ⟨q, e ▸ q1, e' ▸ q2, fun i hi => ?_, ?_⟩
    · exact ((As (n + 1)).2.2 i (hi.trans_le q2)).trans ((q3 i hi).trans ((As n).2.2 i (hi.trans q1)).symm)
    · rw [e']
      refine q4.imp id fun ⟨h, k⟩ => ⟨h, ?_⟩
      have x1 : ent (A (n + 1)) q = _ := (As (n + 1)).2.2 q h
      have x2 : ent (A n) q = _ := (As n).2.2 q q1
      rw [x1, x2]; exact k
end

end LogicUnity.CrossRepo.WeakBase.Rea
