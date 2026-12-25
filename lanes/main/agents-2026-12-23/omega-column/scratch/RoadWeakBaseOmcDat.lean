import LogicUnity.CrossRepo.RoadWeakBaseResMulUp

/-!
# WEAK BASE: copies for the map ω·ξ over ω + Y, and one function for the canonical tuple of each datum

Notions of `RoadWeakBaseResMul`: the exponents over ω + Y are the codes (0, n) and (1, u), u in Y; `ClosedM`, `DatM`.

* `CopM D L y c`: c is a copy of y, that is `CopB` without a map, and the same facts on ω·ξ at the same places. `datM_iff`: for a closed tuple y with the datum P these are the increasing tuples with the datum P. `copM_closed`: they are closed.
* `CanP P r κ`: κ is the canonical closed tuple of the datum P: its exponents are finite ones and the first r elements of a second copy of ω. `canP_uniq`; `form_ex`: each closed tuple y is the image of the canonical tuple of its datum under an increasing r-tuple e of Y.
* **`cop_iff`**: over every Y the closed tuples with the datum P are the images of the one tuple κ under the increasing r-tuples of Y.
* `fin_lt`: a finite exponent of a closed tuple is less than its number of members. So κ is below a bound that is computed from P, and **`can_fn`: one set of the model decides which data have a canonical tuple, and one function of the model gives r and κ.** Y does not occur in this.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Omc
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- x is a value of ω·ξ. -/
def ValM (D L : Set 𝔐.N) (x : 𝔐.N) : Prop := ∃ z, z ∈ Pw (FD D) (FL L) ∧ ShR z x
/-- **c is a copy of the pattern of y**, for the level with ω·ξ over ω + Y. -/
structure CopM (D L : Set 𝔐.N) (y c : 𝔐.N) : Prop where
  cop : CopB (FD D) (FL L) 0 y c
  sh : ∀ p, p < len y → ∀ q, q < len y → (ShR (ent y p) (ent y q) ↔ ShR (ent c p) (ent c q))
  val : ∀ q, q < len y → (ValM D L (ent y q) ↔ ValM D L (ent c q))

/-! ### The facts on ω·ξ -/

section
variable {D L : Set 𝔐.N} {y c P : 𝔐.N}
theorem fctS_sh {p q : 𝔐.N} (hp : p < len y) (hq : q < len y) : FctS D L y (pair 0 (pair p q)) ↔ ShR (ent y p) (ent y q) := by
  refine ⟨?_, fun h => .inl ⟨p, hp, q, hq, rfl, h⟩⟩
  rintro (⟨p', -, q', -, e, h⟩ | ⟨q', -, e, -⟩)
  · obtain ⟨rfl, rfl⟩ := pair_inj (pair_inj e).2; exact h
  · exact absurd e ne_pair
theorem fctS_val {q : 𝔐.N} (hq : q < len y) : FctS D L y (pair 1 q) ↔ ValM D L (ent y q) := by
  refine ⟨?_, fun h => .inr ⟨q, hq, rfl, h⟩⟩
  rintro (⟨p', -, q', -, e, h⟩ | ⟨q', -, e, h⟩)
  · exact absurd e.symm ne_pair
  · rw [(pair_inj e).2]; exact h

/-- **The increasing tuples with the datum of y are the copies of y.** -/
theorem datM_iff (h : DatM D L P y) (hc : Tup (Pw (FD D) (FL L)) (LexL (FL L)) (len c) c) : DatM D L P c ↔ CopM D L y c := by
  constructor
  · intro k
    have C := (dat_iff h.2.1 hc).mp k.2.1
    have e : len c = len y := C.tup.len
    have F (f : 𝔐.N) : FctS D L y f ↔ FctS D L c f := (h.2.2.2 f).symm.trans (k.2.2.2 f)
    exact ⟨C, fun p hp q hq => (fctS_sh hp hq).symm.trans ((F _).trans (fctS_sh (e.symm ▸ hp) (e.symm ▸ hq))), fun q hq => (fctS_val hq).symm.trans ((F _).trans (fctS_val (e.symm ▸ hq)))⟩
  · intro k
    have e : len c = len y := k.cop.tup.len
    refine ⟨h.1, (dat_iff h.2.1 hc).mpr k.cop, h.2.2.1, fun f => (h.2.2.2 f).trans ?_⟩
    unfold FctS; rw [e]
    exact or_congr (exists_congr fun p => and_congr_right fun hp => exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => k.sh p hp q hq)
      (exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => k.val q hq)
end

/-- ω·z determines z. -/
theorem sh_inj {z z' x : 𝔐.N} (h : ShR z x) (h' : ShR z' x) : z = z' := (sf_PI (NLt 𝔐) 1).symm.eq h.symm h'.symm rfl

section
variable {D L : Set 𝔐.N} (l : Lin D L) {y c P : 𝔐.N}
include l
/-- **Copies of closed tuples are closed.** -/
theorem copM_closed (hy : ClosedM D L y) (h : CopM D L y c) : ClosedM D L c := by
  refine ⟨copB_closed (sum_lin l) pw_nil hy.1 h.cop, fun z hz q hq S => ?_⟩
  have e : len c = len y := h.cop.tup.len
  have hq := e ▸ hq
  obtain ⟨z', hz', S'⟩ := (h.val q hq).mpr ⟨z, hz, S⟩
  obtain ⟨r, hr, rfl⟩ := hy.2 z' hz' q hq S'
  exact ⟨r, e.symm ▸ hr, sh_inj ((h.sh r hr q hq).mp S') S⟩
theorem occ_copM (hy : ClosedM D L y) (h : DatM D L P y) : (ClosedM D L c ∧ DatM D L P c) ↔ CopM D L y c :=
  ⟨fun k => (datM_iff h k.1.1.tup).mp k.2, fun k => ⟨copM_closed l hy k, (datM_iff h (k.cop.tup.len.symm ▸ k.cop.tup)).mpr k⟩⟩
end

/-! ### Images -/

/-- Closedness and the datum are the same for a tuple and its image. -/
theorem img_two {D L : Set 𝔐.N} (l : Lin D L) {m e κ c : 𝔐.N} (he : Tup D L (len e) e) (hκ : Pts (FD Set.univ) (FL (NLt 𝔐)) m κ) (hc : Pts (FD D) (FL L) m c) (h : ImgM m e κ c) :
    (ClosedM D L c ↔ ClosedM Set.univ (NLt 𝔐) κ) ∧ ∀ P, DatM D L P c ↔ DatM Set.univ (NLt 𝔐) P κ := by
  obtain ⟨k1, rfl, k3⟩ := hκ
  obtain ⟨c1, c2, c3⟩ := hc
  have Q := at_PI l he
  have hR := at_sig e
  have hR' : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => At e (v 1) (v 0) := hR.app2 (.var 1) (.var 0)
  exact ⟨⟨clsM_two Q.symm l nlt_lin hR' k1 c2.symm (fun p hp => seq_flip (h p (c2 ▸ hp))) fun p hp => k3 p (c2 ▸ hp), clsM_two Q nlt_lin l hR c1 c2 h c3⟩, fun P => (datM_two Q hR c2 h k3 c3).symm⟩

theorem idn_ex (n : 𝔐.N) : ∃ σ, IsSeq σ ∧ len σ = n ∧ ∀ i, i < n → ent σ i = i := seq_fn (g := fun i => i) (.var 0) n

/-- **κ is the canonical closed tuple of the datum P**, with r elements of Y. -/
def CanP (P r κ : 𝔐.N) : Prop := CanM (fst (fst P)) r κ ∧ ClosedM Set.univ (NLt 𝔐) κ ∧ DatM Set.univ (NLt 𝔐) P κ

theorem DatM.len {D L : Set 𝔐.N} {P y : 𝔐.N} (h : DatM D L P y) : fst (fst P) = WeakBase.len y := by rw [h.2.1.1, fst_pair]

/-- A closed tuple is its own hull. -/
theorem self_typ {D L : Set 𝔐.N} {P κ : 𝔐.N} (h : ClosedM D L κ) (d : DatM D L P κ) {σ : 𝔐.N} (hσ : IsSeq σ ∧ len σ = len κ ∧ ∀ i, i < len κ → ent σ i = i) : TypM D L κ (pair P σ) :=
  ⟨κ, ⟨⟨h, fun i hi => ⟨i, hi, rfl⟩⟩, fun _ _ k p hp => k p hp⟩, by rw [fst_pair, snd_pair], by rw [fst_pair]; exact d, by
    rw [snd_pair]; exact ⟨hσ.1, hσ.2.1, fun i hi => by rw [hσ.2.2 i hi]; exact ⟨hi, rfl⟩⟩⟩

/-- **There is only one.** -/
theorem canP_uniq {P r r' κ κ' : 𝔐.N} (h : CanP P r κ) (h' : CanP P r' κ') : r = r' ∧ κ = κ' := by
  obtain ⟨σ, hσ⟩ := idn_ex (𝔐 := 𝔐) (fst (fst P))
  have e : κ = κ' := canM_uniq h.1 h'.1 (self_typ h.2.1 h.2.2 (h.1.1.2.1.symm ▸ hσ)) (self_typ h'.2.1 h'.2.2 (h'.1.1.2.1.symm ▸ hσ))
  subst e
  exact ⟨le_antisymm (h.1.lt h'.1) (h'.1.lt h.1), rfl⟩

section
variable {D L : Set 𝔐.N} (l : Lin D L) {y c P : 𝔐.N}
include l
/-- **Each closed tuple is the image of the canonical tuple of its datum.** -/
theorem form_ex (hy : ClosedM D L y) (d : DatM D L P y) : ∃ e κ, Tup D L (len e) e ∧ CanP P (len e) κ ∧ ImgM (len y) e κ y := by
  have hs : Pts (FD D) (FL L) (len y) y := ⟨hy.1.tup.seq, rfl, hy.1.tup.dom⟩
  obtain ⟨e, κ, e1, k1, k2⟩ := canM_ex l hs
  obtain ⟨a, b⟩ := img_two l e1 k1.1 hs k2
  exact ⟨e, κ, e1, ⟨by rw [DatM.len d]; exact k1, a.mp hy, (b P).mp d⟩, k2⟩

/-- **Over every Y the closed tuples with the datum P are the images of one tuple** under the increasing r-tuples of Y. -/
theorem cop_iff {r κ : 𝔐.N} (C : CanP P r κ) : (ClosedM D L c ∧ DatM D L P c) ↔ ∃ e, Tup D L r e ∧ Pts (FD D) (FL L) (len κ) c ∧ ImgM (len κ) e κ c := by
  have n : fst (fst P) = len κ := C.1.1.2.1.symm
  constructor
  · rintro ⟨h, d⟩
    obtain ⟨e, κ', e1, C', i⟩ := form_ex l h d
    obtain ⟨rfl, rfl⟩ := canP_uniq C C'
    have m : len c = len κ := (DatM.len d).symm.trans n
    exact ⟨e, e1, ⟨h.1.tup.seq, m, fun i hi => h.1.tup.dom i (m ▸ hi)⟩, m ▸ i⟩
  · rintro ⟨e, e1, hc, i⟩
    obtain ⟨a, b⟩ := img_two l (e1.len.symm ▸ e1) (n ▸ C.1.1) hc i
    exact ⟨a.mpr C.2.1, (b P).mpr C.2.2⟩
/-- There is an image for each increasing r-tuple. -/
theorem img_ex' {r κ e : 𝔐.N} (C : CanP P r κ) (he : Tup D L r e) : ∃ c, Pts (FD D) (FL L) (len κ) c ∧ ImgM (len κ) e κ c := by
  have n : fst (fst P) = len κ := C.1.1.2.1.symm
  have k := C.1; rw [n] at k
  exact ptsM_img l (he.len.symm ▸ he) k.1 fun i hi j hj q => he.len.symm ▸ k.2.1 i hi j hj q
end

/-! ### A bound -/

/-- **A finite exponent of a closed tuple is less than the number of its members**: the names with a smaller last exponent are members. -/
theorem fin_lt {D L : Set 𝔐.N} {y p i n : 𝔐.N} (hy : ClosedM D L y) (hp : p < len y) (hi : i < len (ent y p)) (e : ent (ent y p) i = pair 0 n) : n < len y := by
  have key : ∀ n, ∀ p, p < len y → ∀ i, i < len (ent y p) → ent (ent y p) i = pair 0 n → ∀ j, j < n + 1 → ∃ q, q < len y ∧ (len (ent y q) = i + 1 ∧ ent (ent y q) i = pair 0 j) := by
    have pre {p i : 𝔐.N} (hp : p < len y) (hi : i < len (ent y p)) : ∃ q, q < len y ∧ (len (ent y q) = i + 1 ∧ ent (ent y q) i = ent (ent y p) i) := by
      obtain ⟨q, hq, q1, q2⟩ := hy.1.prefixes hp _ ((succ_le _ _).mpr hi)
      exact ⟨q, hq, q1, q2 i (lt_succ_self i)⟩
    refine induction _ (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (fun p hp i hi e j hj => ?_) fun n ih p hp i hi e j hj => ?_
    · obtain ⟨q, hq, q1, q2⟩ := pre hp hi
      obtain rfl : j = 0 := lt_one (by rwa [_root_.zero_add] at hj)
      exact ⟨q, hq, q1, q2.trans e⟩
    · obtain ⟨q, hq, q1, q2⟩ := pre hp hi
      rcases (lt_succ _ _).mp hj with hj | rfl
      · obtain ⟨z, hz, S⟩ := (val_last (hy.1.tup.dom q hq) q1).mpr fun h => succ_ne_zero n (pair_inj ((q2.trans e).symm.trans h)).2
        obtain ⟨r, hr, rfl⟩ := hy.2 z hz q hq S
        have ri : i < len (ent y r) := by rw [S.2.2.1, q1]; exact lt_succ_self i
        have a := S.2.2.2 i ri
        rw [q2, e] at a
        refine ih r hr i ri ?_ j hj
        rcases a.cases with ⟨k, b, c⟩ | ⟨u, _, c⟩
        · rw [b, add_right_cancel (pair_inj c).2]
        · exact absurd c ne_pair
      · exact ⟨q, hq, q1, q2.trans e⟩
  obtain ⟨r, -, -, hr⟩ := exists_seq (R := fun j q => q < len y ∧ (len (ent y q) = i + 1 ∧ ent (ent y q) i = pair 0 j)) (by bdd [Fn0.len, Fn0.ent]) (n + 1) (key n p hp i hi e)
  exact (succ_le _ _).mp (inj_le (fun j hj => (hr j hj).1) fun j hj j' hj' q => (pair_inj ((hr j hj).2.2.symm.trans (by rw [q]; exact (hr j' hj').2.2))).2)

/-- There are at most as many elements of Y in it. -/
theorem CanP.few {P r κ : 𝔐.N} (h : CanP P r κ) : r ≤ len κ := by
  have o := sum_lin (nlt_lin (𝔐 := 𝔐))
  obtain ⟨t, t1, t2, t3⟩ := seq_fn (g := fun i : 𝔐.N => pair 1 i) (by bdd) r
  have T : Tup (FD Set.univ) (FL (NLt 𝔐)) (len t) t := ⟨t1, rfl, fun i hi => by rw [t3 i (t2 ▸ hi)]; exact fd1 (Set.mem_univ _), fun i hi j hj => by rw [t3 i (t2 ▸ hi), t3 j (t2 ▸ hj.trans hi), fl11]; exact nlt.mpr hj⟩
  rw [← t2]
  refine few_exp o h.2.1.1 T fun i hi => ?_
  obtain ⟨p, hp, j, hj, e⟩ := h.1.2.2 i (t2 ▸ hi)
  exact ⟨p, h.1.1.2.1.symm ▸ hp, j, hj, by rw [e, t3 i (t2 ▸ hi)]⟩

/-- The exponents of the canonical tuple are bounded. -/
theorem CanP.exp {P r κ p i : 𝔐.N} (h : CanP P r κ) (hp : p < len κ) (hi : i < len (ent κ p)) : ent (ent κ p) i < pair 1 (len κ) + 1 := by
  refine (lt_succ_le _ _).mpr ?_
  rcases fd_cases ((h.2.1.1.tup.dom p hp).2.1 i hi) with ⟨n, e⟩ | ⟨u, -, e⟩ <;> rw [e]
  · exact pair_mono _root_.zero_le (fin_lt h.2.1 hp hi e).le
  · have := h.1.2.1 p (h.1.1.2.1 ▸ hp) i hi
    rw [e, fst_pair, snd_pair] at this
    exact pair_mono le_rfl ((this rfl).le.trans h.few)

/-- z = (w, w') bounds the canonical tuples with n members. -/
def BdP (n z : 𝔐.N) : Prop := Cert n (pair 1 n + 1) (fst z) ∧ Cert n (fst z) (snd z)
theorem bdP_ex (n : 𝔐.N) : ∃ z, BdP n z := by
  obtain ⟨w, h⟩ := cert_ex (pair 1 n + 1) n
  obtain ⟨w', h'⟩ := cert_ex w n
  exact ⟨pair w w', by unfold BdP; rw [fst_pair, snd_pair]; exact ⟨h, h'⟩⟩
theorem CanP.bd {P r κ z : 𝔐.N} (h : CanP P r κ) (hz : BdP (len κ) z) : κ < snd z :=
  hz.2.bd h.1.1.1 le_rfl fun p hp => hz.1.bd (h.2.1.1.tup.dom p hp).1 (mem_len (sum_lin nlt_lin) h.2.1.1 hp).le fun _ hi => h.exp hp hi

/-! ### One set and one function -/

/-- Closedness for ω·ξ, as a bounded condition. -/
theorem closedM_iff {D L : Set 𝔐.N} (l : Lin D L) {y : 𝔐.N} : ClosedM D L y ↔ ClsF (FD D) (FL L) 0 y ∧ ∀ q, q < len y → (∀ k, k < len (ent y q) → ¬ ent (ent y q) k = pair 0 0) → ∃ r, r < len y ∧ ShR (ent y r) (ent y q) := by
  refine (and_congr_left' (closed_iff (sum_lin l) pw_nil)).trans (and_congr_right fun hc => ⟨fun h' q hq v => ?_, fun h z hz q hq S => ?_⟩)
  · obtain ⟨z, hz, S⟩ := (val_no (hc.1.dom q hq)).mpr v
    obtain ⟨r, hr, rfl⟩ := h' z hz q hq S
    exact ⟨r, hr, S⟩
  · obtain ⟨r, hr, S'⟩ := h q hq ((val_no (hc.1.dom q hq)).mp ⟨z, hz, S⟩)
    exact ⟨r, hr, sh_inj S' S⟩

theorem canP_sig : ∃ K : 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 3 → 𝔐.N => K (v 0) (v 1) (v 2)) ∧ ∀ P r κ, CanP P r κ ↔ K P r κ := by
  have l := nlt_lin (𝔐 := 𝔐)
  have o := sum_lin l
  have hD := (pw_lin o).dom
  obtain ⟨T, hT, e⟩ := datM_sig l
  refine ⟨fun P r κ => CanM (fst (fst P)) r κ ∧ ((ClsF (FD Set.univ) (FL (NLt 𝔐)) 0 κ ∧ ∀ q, q < len κ → (∀ k, k < len (ent κ q) → ¬ ent (ent κ q) k = pair 0 0) → ∃ r, r < len κ ∧ ShR (ent κ r) (ent κ q)) ∧ T P κ), ?_, fun P r κ => ?_⟩
  · unfold CanM Pts; bdd [Fn0.memF hD, clsF_sig o 0, hT.app2, sh_sig, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]
  · refine and_congr_right fun _ => ?_
    rw [← closedM_iff l]
    exact and_congr_right fun h => e κ h.1.tup.dom P

/-- **One set decides which data have a canonical tuple, and one function gives it.** The order Y does not occur. -/
theorem can_fn : ∃ O : Set 𝔐.N, O ∈ 𝔐.sets ∧ ∃ ρ k : 𝔐.N → 𝔐.N, (Fn (fun v : Fin 1 → 𝔐.N => ρ (v 0)) ∧ Fn fun v : Fin 1 → 𝔐.N => k (v 0)) ∧
    (∀ P, P ∈ O ↔ ∃ r κ, CanP P r κ) ∧ ∀ P, P ∈ O → CanP P (ρ P) (k P) := by
  obtain ⟨K, hK, e⟩ := canP_sig (𝔐 := 𝔐)
  obtain ⟨g, hg, hs⟩ := fn_ch (R := fun P z => (fst z = 0 ∧ K P (fst (snd z)) (snd (snd z))) ∨ (fst z = 1 ∧ (BdP (fst (fst P)) (snd z) ∧ ∀ r, r < fst (fst P) + 1 → ∀ κ, κ < snd (snd z) → ¬ K P r κ)))
    (by unfold BdP; bdd [hK.app3, Cert.sig, Fn0.fst, Fn0.snd]) fun P => by
    by_cases h : ∃ r κ, K P r κ
    · obtain ⟨r, κ, h⟩ := h
      exact ⟨pair 0 (pair r κ), .inl (by simp only [fst_pair, snd_pair]; exact ⟨trivial, h⟩)⟩
    · obtain ⟨z, hz⟩ := bdP_ex (fst (fst P))
      exact ⟨pair 1 z, .inr (by simp only [fst_pair, snd_pair]; exact ⟨trivial, hz, fun r _ κ _ k => h ⟨r, κ, k⟩⟩)⟩
  have yes {P : 𝔐.N} (h : fst (g P) = 0) : CanP P (fst (snd (g P))) (snd (snd (g P))) := (e _ _ _).mpr ((hs P).resolve_right fun k => ne01 (h.symm.trans k.1)).2
  refine ⟨{P | fst (g P) = 0}, set0 (by rdd [hg.app1]), fun P => fst (snd (g P)), fun P => snd (snd (g P)), ⟨by rdd [hg.app1], by rdd [hg.app1]⟩, fun P => ⟨fun h => ⟨_, _, yes h⟩, ?_⟩, fun P h => yes h⟩
  rintro ⟨r, κ, C⟩
  rcases hs P with h | ⟨-, h1, h2⟩
  · exact h.1
  · have n : fst (fst P) = len κ := C.1.1.2.1.symm
    rw [n] at h1 h2
    exact absurd ((e _ _ _).mp C) (h2 r ((lt_succ_le _ _).mpr C.few) κ (C.bd h1))

end LogicUnity.CrossRepo.WeakBase.Omc
#print axioms LogicUnity.CrossRepo.WeakBase.Omc.can_fn
