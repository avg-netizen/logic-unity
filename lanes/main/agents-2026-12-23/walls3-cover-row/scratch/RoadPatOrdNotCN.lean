import LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN

/-!
# The rules D, W, R, T, T⁺ as derivations, and "C_N is false for every N ≥ 3"

`pattern-order/NOTE.md`, sections 1, 4 and 6.2 (a). `GeminiPatOrdRefuteAllCN` speaks of stages by R and T⁺ and one covering
at the end. Here `Derives P Q` is any finite sequence of the rules, in any order, with the new points and relations as the
table of section 1 has them and then closed under the laws of patterns (`IsClosure`).

* `isClosure_step`: the closure of the relations that T⁺ (or R, for `d = a`) writes down is `stepRel`.
* `derives_iff_covered`: D and W can be done last. `derives_plus_iff`: the same for a covering below the last point.
* `not_CN`: C_N fails for every N ≥ 3; the pair is `QPat N`, `BPat N`, with equal values (`canonicalValue_QN_eq_BN`).
-/

namespace LogicUnity.CrossRepo.RoadPatOrdNotCN

open GeminiPatOrdRefuteAllCN GeminiPatOrdRefuteAllCN.Pat

variable {N : ℕ}

/-- The relations `raw p r m` ("p ≤ₘ r"), closed under the laws of patterns: `Q` is the least pattern that has them. -/
def IsClosure (Q : Pat N) (raw : Fin Q.size → Fin Q.size → ℕ → Prop) : Prop :=
  (∀ p r m, p < r → raw p r m → m ≤ Q.rel p r) ∧
  ∀ rel' : Fin Q.size → Fin Q.size → ℕ, (∀ i j, rel' i j ≤ N) → (∀ i, rel' i i = N) →
    (∀ i j k, i ≤ j → j ≤ k → min (rel' i j) (rel' j k) ≤ rel' i k) →
    (∀ i j k, i ≤ j → j ≤ k → min (rel' i k) (rel' j k + 1) ≤ rel' i j) →
    (∀ p r m, p < r → m ≤ N → raw p r m → m ≤ rel' p r) → ∀ p r, p < r → Q.rel p r ≤ rel' p r

section Raw
variable {S : Pat N} (sd : StepData S)

/-- What R, T, T⁺ have in common: old relations; `Y` is copied with the relations inside and those from the points `x < a`. -/
inductive RawCopy : Fin (S.size + sd.q) → Fin (S.size + sd.q) → ℕ → Prop
  | old (x y : Fin S.size) (m : ℕ) (h : m ≤ S.rel x y) : RawCopy (sd.emb x) (sd.emb y) m
  | inside (i j : Fin sd.q) (m : ℕ) (h : m ≤ S.rel (sd.Y i) (sd.Y j)) : RawCopy (sd.ins i) (sd.ins j) m
  | below (x : Fin S.size) (i : Fin sd.q) (m : ℕ) (hx : x < sd.a) (h : m ≤ S.rel x (sd.Y i)) :
      RawCopy (sd.emb x) (sd.ins i) m

/-- Rule R (`d = a`): `y′ ≤ₘ a` if `y ≤ₘ c` and `m < k`, `k` the row of `a ≤ₖ c`. -/
inductive RawR : Fin (S.size + sd.q) → Fin (S.size + sd.q) → ℕ → Prop
  | copy {p r m} (h : RawCopy sd p r m) : RawR p r m
  | up (i : Fin sd.q) (m : ℕ) (h : m ≤ S.rel (sd.Y i) sd.c) (hk : m < S.rel sd.a sd.c) :
      RawR (sd.ins i) (sd.emb sd.a) m

/-- Rule T: `y″ ≤ₘ d` if `y ≤ₘ c`, `m < k`, `m ≤ h - 2`, where `a ≤ₕ d`, `h ≥ 2`. -/
inductive RawT : Fin (S.size + sd.q) → Fin (S.size + sd.q) → ℕ → Prop
  | copy {p r m} (h : RawCopy sd p r m) : RawT p r m
  | up (i : Fin sd.q) (m : ℕ) (h : m ≤ S.rel (sd.Y i) sd.c) (hk : m < S.rel sd.a sd.c)
      (hh : m + 2 ≤ S.rel sd.a sd.d) : RawT (sd.ins i) (sd.emb sd.d) m

/-- Rule T⁺: as T, and `z ≤ₘ y″` for each `z < d` with `z ≤ₘ d`, `m ≤ h - 1`, `a ≤ₘ y`. -/
inductive RawTPlus : Fin (S.size + sd.q) → Fin (S.size + sd.q) → ℕ → Prop
  | t {p r m} (h : RawT sd p r m) : RawTPlus p r m
  | side (z : Fin S.size) (i : Fin sd.q) (m : ℕ) (hz : z < sd.d) (hzd : m ≤ S.rel z sd.d)
      (hh : m + 1 ≤ S.rel sd.a sd.d) (hay : m ≤ S.rel sd.a (sd.Y i)) : RawTPlus (sd.emb z) (sd.ins i) m

lemma rawCopy_le {p r m} (h : RawCopy sd p r m) : m ≤ sd.stepRel p r := by
  cases h with
  | old x y m h => rwa [sd.stepRel_emb_emb]
  | inside i j m h => rwa [sd.stepRel_ins_ins]
  | below x i m hx h => rwa [sd.stepRel_emb_ins_lt hx]

lemma rawR_le (hd : sd.d = sd.a) {p r m} (h : RawR sd p r m) : m ≤ sd.stepRel p r := by
  cases h with
  | copy h => exact rawCopy_le sd h
  | up i m h hk =>
    rw [sd.stepRel_ins_emb hd.le, hd, S.refl]
    have := S.le_N sd.a sd.c
    simp only [StepData.topVal, hd, if_true]
    omega

lemma rawT_le (hd : sd.a < sd.d) {p r m} (h : RawT sd p r m) : m ≤ sd.stepRel p r := by
  cases h with
  | copy h => exact rawCopy_le sd h
  | up i m h hk hh =>
    rw [sd.stepRel_ins_emb le_rfl, S.refl]
    have := S.le_N sd.a sd.c
    simp only [StepData.topVal, ne_of_gt hd, if_false]
    omega

lemma rawTPlus_le (hd : sd.a < sd.d) {p r m} (h : RawTPlus sd p r m) : m ≤ sd.stepRel p r := by
  cases h with
  | t h => exact rawT_le sd hd h
  | side z i m hz hzd hh hay =>
    rcases lt_or_ge z sd.a with hza | hza
    · rw [sd.stepRel_emb_ins_lt hza]
      have h1 := S.respect hza.le sd.had
      have h2 := S.trans hza.le (sd.hY_lo i)
      omega
    · rw [sd.stepRel_emb_ins_ge hza hz]
      omega

/-- The closure of the relations of R (for `d = a`) is `stepRel`. -/
theorem isClosure_R (hd : sd.d = sd.a) : IsClosure sd.apply (RawR sd) := by
  refine ⟨fun p r m _ h => rawR_le sd hd h, fun rel' hN hr ht _ hraw p r hpr => ?_⟩
  have hle : sd.stepRel p r ≤ N := sd.stepRel_le_N p r
  change sd.stepRel p r ≤ rel' p r
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · exact hraw _ _ _ hpr hle (.copy (.old x y _ (by rw [sd.stepRel_emb_emb])))
  · have hx : x < sd.a := hd ▸ sd.emb_lt_ins_iff.mp hpr
    exact hraw _ _ _ hpr hle (.copy (.below x j _ hx (by rw [sd.stepRel_emb_ins_lt hx])))
  · have hy : sd.d ≤ y := sd.ins_lt_emb_iff.mp hpr
    have hk := sd.hk
    have e := sd.stepRel_ins_emb (i := i) hy
    have ht1 := sd.topVal_le_k_sub
    have h1 : sd.stepRel (sd.ins i) (sd.emb y) ≤ rel' (sd.ins i) (sd.emb sd.a) :=
      hraw _ _ _ (sd.ins_lt_emb_iff.mpr hd.le) hle (.up i _ (by omega) (by omega))
    rcases (hd ▸ hy : sd.a ≤ y).eq_or_lt with rfl | hay
    · exact h1
    · have h2 : sd.stepRel (sd.ins i) (sd.emb y) ≤ rel' (sd.emb sd.a) (sd.emb y) :=
        hraw _ _ _ (sd.emb_strictMono hay) hle (.copy (.old _ _ _ (by rw [e, hd]; omega)))
      exact (le_min h1 h2).trans (ht _ _ _ (sd.ins_lt_emb_iff.mpr hd.le).le (sd.emb_mono hay.le))
  · exact hraw _ _ _ hpr hle (.copy (.inside i j _ (by rw [sd.stepRel_ins_ins])))

/-- The closure of the relations of T⁺ (for `a < d`) is `stepRel`. -/
theorem isClosure_TPlus (hd : sd.a < sd.d) : IsClosure sd.apply (RawTPlus sd) := by
  refine ⟨fun p r m _ h => rawTPlus_le sd hd h, fun rel' hN hr ht _ hraw p r hpr => ?_⟩
  have hle : sd.stepRel p r ≤ N := sd.stepRel_le_N p r
  have hh := sd.hh hd
  have hk := sd.hk
  change sd.stepRel p r ≤ rel' p r
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · exact hraw _ _ _ hpr hle (.t (.copy (.old x y _ (by rw [sd.stepRel_emb_emb]))))
  · have hx : x < sd.d := sd.emb_lt_ins_iff.mp hpr
    rcases lt_or_ge x sd.a with hxa | hxa
    · exact hraw _ _ _ hpr hle (.t (.copy (.below x j _ hxa (by rw [sd.stepRel_emb_ins_lt hxa]))))
    · have e := sd.stepRel_emb_ins_ge (i := j) hxa hx
      exact hraw _ _ _ hpr hle (.side x j _ hx (by omega) (by omega) (by omega))
  · have hy : sd.d ≤ y := sd.ins_lt_emb_iff.mp hpr
    have e := sd.stepRel_ins_emb (i := i) hy
    have ht1 := sd.topVal_le_k_sub
    have ht2 := sd.topVal_le_h_sub hd
    have h1 : sd.stepRel (sd.ins i) (sd.emb y) ≤ rel' (sd.ins i) (sd.emb sd.d) :=
      hraw _ _ _ (sd.ins_lt_emb_iff.mpr le_rfl) hle (.t (.up i _ (by omega) (by omega) (by omega)))
    rcases hy.eq_or_lt with rfl | hay
    · exact h1
    · have h2 : sd.stepRel (sd.ins i) (sd.emb y) ≤ rel' (sd.emb sd.d) (sd.emb y) :=
        hraw _ _ _ (sd.emb_strictMono hay) hle (.t (.copy (.old _ _ _ (by rw [e]; omega))))
      exact (le_min h1 h2).trans (ht _ _ _ (sd.ins_lt_emb_iff.mpr le_rfl).le (sd.emb_mono hay.le))
  · exact hraw _ _ _ hpr hle (.t (.copy (.inside i j _ (by rw [sd.stepRel_ins_ins]))))

end Raw

/-- One application of a rule of section 1 of the note. `Q.size` is given by an equation, so that the closure may be any
pattern of the right size (relations count for `i < j` only). -/
inductive Rule : Pat N → Pat N → Prop
  /-- D: leave out one point. -/
  | D {S Q : Pat N} (e : Fin Q.size → Fin S.size) (he : StrictMono e) (hsize : Q.size + 1 = S.size)
      (h : ∀ i j, i < j → Q.rel i j = S.rel (e i) (e j)) : Rule S Q
  /-- W: drop relations. -/
  | W {S Q : Pat N} (hsize : Q.size = S.size)
      (h : ∀ i j, i < j → Q.rel i j ≤ S.rel (Fin.cast hsize i) (Fin.cast hsize j)) : Rule S Q
  /-- R: a copy directly below `a`. -/
  | R {S Q : Pat N} (sd : StepData S) (hd : sd.d = sd.a) (hsize : Q.size = S.size + sd.q)
      (h : IsClosure Q fun p r => RawR sd (Fin.cast hsize p) (Fin.cast hsize r)) : Rule S Q
  /-- T: a copy directly below `d`, `a ≤ₕ d`, `h ≥ 2`. -/
  | T {S Q : Pat N} (sd : StepData S) (hd : sd.a < sd.d) (hsize : Q.size = S.size + sd.q)
      (h : IsClosure Q fun p r => RawT sd (Fin.cast hsize p) (Fin.cast hsize r)) : Rule S Q
  /-- T⁺: as T, with the relations from the points below `d`. -/
  | TPlus {S Q : Pat N} (sd : StepData S) (hd : sd.a < sd.d) (hsize : Q.size = S.size + sd.q)
      (h : IsClosure Q fun p r => RawTPlus sd (Fin.cast hsize p) (Fin.cast hsize r)) : Rule S Q

/-- `P ⊢ Q`: a finite sequence of rules, in any order. -/
def Derives (P Q : Pat N) : Prop := Relation.ReflTransGen Rule P Q

lemma covered_refl (S : Pat N) : Covered S S := ⟨id, fun h => h, fun _ => le_rfl⟩

lemma covered_trans {Q R S : Pat N} (h1 : Covered Q R) (h2 : Covered R S) : Covered Q S := by
  obtain ⟨f, hf, hf'⟩ := h1
  obtain ⟨g, hg, hg'⟩ := h2
  exact ⟨g ∘ f, fun h => hg (hf h), fun h => (hf' h).trans (hg' (hf h))⟩

/-- A step in a covered pattern can be done in the covering one. -/
lemma covered_apply {Q S : Pat N} (hc : Covered Q S) (sd : StepData Q) :
    ∃ sd' : StepData S, Covered sd.apply sd'.apply := by
  obtain ⟨f, hf, hrel⟩ := hc
  have hm : StrictMono f := fun _ _ h => hf h
  have hrel' : ∀ {i j}, i ≤ j → Q.rel i j ≤ S.rel (f i) (f j) := by
    intro i j h
    rcases h.eq_or_lt with rfl | h
    · rw [Q.refl, S.refl]
    · exact hrel h
  let sd' : StepData S :=
    { a := f sd.a, c := f sd.c, d := f sd.d, q := sd.q, Y := fun i => f (sd.Y i)
      hac := hf sd.hac, had := hm.monotone sd.had, hq := sd.hq
      hY_mono := fun h => hf (sd.hY_mono h), hY_lo := fun i => hm.monotone (sd.hY_lo i)
      hY_hi := fun i => hf (sd.hY_hi i), hk := sd.hk.trans (hrel sd.hac)
      hh := fun h => (sd.hh (hm.lt_iff_lt.mp h)).trans (hrel (hm.lt_iff_lt.mp h)) }
  have htop : sd.topVal ≤ sd'.topVal := by
    have h1 := hrel sd.hac
    have h2 := hrel' sd.had
    unfold StepData.topVal
    by_cases h : sd.d = sd.a
    · have h' : sd'.d = sd'.a := congrArg f h
      rw [if_pos h, if_pos h']
      change _ ≤ S.rel (f sd.a) (f sd.c) - 1
      omega
    · have h' : ¬ sd'.d = sd'.a := fun e => h (hm.injective e)
      rw [if_neg h, if_neg h']
      change _ ≤ min (S.rel (f sd.a) (f sd.c) - 1) (S.rel (f sd.a) (f sd.d) - 2)
      omega
  let g : Fin (Q.size + sd.q) → Fin (S.size + sd.q) := fun p =>
    match sd.classify p with
    | Sum.inl x => sd'.emb (f x)
    | Sum.inr i => sd'.ins i
  have ge : ∀ x, g (sd.emb x) = sd'.emb (f x) := fun x => by simp only [g, sd.classify_emb]
  have gi : ∀ i, g (sd.ins i) = sd'.ins i := fun i => by simp only [g, sd.classify_ins]
  refine ⟨sd', g, ?_, ?_⟩
  · intro p r hpr
    change g p < g r
    rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · rw [ge, ge]; exact sd'.emb_strictMono (hf (sd.emb_lt_emb_iff.mp hpr))
    · rw [ge, gi]; exact sd'.emb_lt_ins_iff.mpr (hf (sd.emb_lt_ins_iff.mp hpr))
    · rw [ge, gi]; exact sd'.ins_lt_emb_iff.mpr (hm.monotone (sd.ins_lt_emb_iff.mp hpr))
    · rw [gi, gi]; exact sd'.ins_lt_ins_iff.mpr (sd.ins_lt_ins_iff.mp hpr)
  · intro p r hpr
    change sd.stepRel p r ≤ sd'.stepRel (g p) (g r)
    rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;> rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · rw [ge, ge, sd.stepRel_emb_emb, sd'.stepRel_emb_emb]
      exact hrel (sd.emb_lt_emb_iff.mp hpr)
    · have hx : x < sd.d := sd.emb_lt_ins_iff.mp hpr
      rw [ge, gi]
      rcases lt_or_ge x sd.a with hxa | hxa
      · rw [sd.stepRel_emb_ins_lt hxa, sd'.stepRel_emb_ins_lt (hf hxa)]
        exact hrel (lt_of_lt_of_le hxa (sd.hY_lo j))
      · rw [sd.stepRel_emb_ins_ge hxa hx, sd'.stepRel_emb_ins_ge (hm.monotone hxa) (hf hx)]
        have h1 := hrel' sd.had
        have h2 := hrel' (sd.hY_lo j)
        have h3 := hrel hx
        change _ ≤ min (S.rel (f sd.a) (f sd.d) - 1) (min (S.rel (f sd.a) (f (sd.Y j))) (S.rel (f x) (f sd.d)))
        omega
    · have hy : sd.d ≤ y := sd.ins_lt_emb_iff.mp hpr
      rw [ge, gi, sd.stepRel_ins_emb hy, sd'.stepRel_ins_emb (hm.monotone hy)]
      have h1 := hrel (sd.hY_hi i)
      have h2 := hrel' hy
      change _ ≤ min sd'.topVal (min (S.rel (f (sd.Y i)) (f sd.c)) (S.rel (f sd.d) (f y)))
      omega
    · rw [gi, gi, sd.stepRel_ins_ins, sd'.stepRel_ins_ins]
      exact hrel (sd.hY_mono (sd.ins_lt_ins_iff.mp hpr))

/-- The closure of relations that hold in the step is covered by the step. -/
lemma covered_of_closure {S Q : Pat N} (sd : StepData S) (hsize : Q.size = S.size + sd.q)
    {raw : Fin (S.size + sd.q) → Fin (S.size + sd.q) → ℕ → Prop}
    (hraw : ∀ p r m, raw p r m → m ≤ sd.stepRel p r)
    (h : IsClosure Q fun p r => raw (Fin.cast hsize p) (Fin.cast hsize r)) : Covered Q sd.apply := by
  refine ⟨Fin.cast hsize, fun h => h, fun {i j} hij => ?_⟩
  refine h.2 (fun p r => sd.stepRel (Fin.cast hsize p) (Fin.cast hsize r)) (fun _ _ => sd.stepRel_le_N _ _)
    (fun _ => sd.stepRel_refl _) (fun i j k h1 h2 => ?_) (fun i j k h1 h2 => ?_)
    (fun p r m _ _ hm => hraw _ _ _ hm) i j hij
  · exact sd.stepRel_trans (p := Fin.cast hsize i) (r := Fin.cast hsize j) (s := Fin.cast hsize k) h1 h2
  · exact sd.stepRel_respect (p := Fin.cast hsize i) (r := Fin.cast hsize j) (s := Fin.cast hsize k) h1 h2

/-- Each rule leads to a pattern covered by a stage with at most one step more. -/
lemma rule_covered {S Q : Pat N} (h : Rule S Q) : Covered Q S ∨ ∃ sd : StepData S, Covered Q sd.apply := by
  cases h with
  | D e he _ h => exact .inl ⟨e, fun h => he h, fun hij => (h _ _ hij).le⟩
  | W hs h => exact .inl ⟨Fin.cast hs, fun h => h, fun hij => h _ _ hij⟩
  | R sd hd hs h => exact .inr ⟨sd, covered_of_closure sd hs (fun _ _ _ h => rawR_le sd hd h) h⟩
  | T sd hd hs h => exact .inr ⟨sd, covered_of_closure sd hs (fun _ _ _ h => rawT_le sd hd h) h⟩
  | TPlus sd hd hs h => exact .inr ⟨sd, covered_of_closure sd hs (fun _ _ _ h => rawTPlus_le sd hd h) h⟩

/-- A covering is a sequence of D and then W. -/
lemma derives_of_covered : ∀ (n : ℕ) {S Q : Pat N}, S.size = Q.size + n → Covered Q S → Derives S Q
  | 0, S, Q, hn, ⟨f, hf, hrel⟩ => by
    have hs : Q.size = S.size := by omega
    have hfe : f = Fin.cast hs := by
      have hm : StrictMono f := fun _ _ h => hf h
      have hm' : StrictMono (Fin.cast hs) := fun _ _ h => h
      have hb : Set.range f = Set.range (Fin.cast hs) := by
        have h1 : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr ⟨hm.injective, by simp [hs]⟩
        rw [h1.surjective.range_eq, (Fin.rightInverse_cast hs).surjective.range_eq]
      exact (StrictMono.range_inj hm hm').mp hb
    subst hfe
    exact .single (.W hs fun i j hij => hrel hij)
  | n + 1, S, Q, hn, ⟨f, hf, hrel⟩ => by
    have hm : StrictMono f := fun _ _ h => hf h
    obtain ⟨p, hp⟩ : ∃ p, ∀ i, f i ≠ p := by
      by_contra hcon
      push Not at hcon
      have := Fintype.card_le_of_surjective f hcon
      simp at this; omega
    have hs : S.size = (Q.size + n) + 1 := by omega
    let p' : Fin (Q.size + n + 1) := Fin.cast hs p
    let e : Fin (Q.size + n) → Fin S.size := fun i => Fin.cast hs.symm (p'.succAbove i)
    have he : StrictMono e := fun i j h => Fin.strictMono_succAbove p' h
    let S' : Pat N :=
      { size := Q.size + n
        pos := by have := Q.pos; omega
        rel := fun i j => S.rel (e i) (e j)
        le_N := fun _ _ => S.le_N _ _
        refl := fun _ => S.refl _
        trans := fun h1 h2 => S.trans (he.monotone h1) (he.monotone h2)
        respect := fun h1 h2 => S.respect (he.monotone h1) (he.monotone h2) }
    have hD : Rule S S' := .D e he hs.symm fun _ _ _ => rfl
    have hex : ∀ i, ∃ j, e j = f i := by
      intro i
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := Fin.cast hs (f i)) (y := p')
        (fun h => hp i (Fin.cast_injective hs h))
      exact ⟨j, by simp only [e, hj]; rfl⟩
    choose g hg using hex
    refine .head hD (derives_of_covered n (S := S') rfl ⟨g, fun {i j} hij => ?_, fun {i j} hij => ?_⟩)
    · exact he.lt_iff_lt.mp (by rw [hg, hg]; exact hf hij)
    · change _ ≤ S.rel (e (g i)) (e (g j))
      rw [hg, hg]; exact hrel hij

lemma rule_apply {S : Pat N} (sd : StepData S) : Rule S sd.apply := by
  rcases sd.had.eq_or_lt with h | h
  · exact .R sd h.symm rfl (isClosure_R sd h.symm)
  · exact .TPlus sd h rfl (isClosure_TPlus sd h)

lemma derives_of_stage {P S : Pat N} (h : Stage P S) : Derives P S := by
  induction h with
  | refl => exact .refl
  | step _ sd ih => exact ih.tail (rule_apply sd)

lemma size_le {Q S : Pat N} (h : Covered Q S) : Q.size ≤ S.size := by
  obtain ⟨f, hf, -⟩ := h
  have hm : StrictMono f := fun _ _ h => hf h
  simpa using Fintype.card_le_of_injective f hm.injective

/-- **D and W can be done last** (6.2 (a) of the note), for derivations by D, W, R, T, T⁺ in any order. -/
theorem derives_iff_covered {P Q : Pat N} : Derives P Q ↔ ∃ S, Stage P S ∧ Covered Q S := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨P, .refl P, covered_refl P⟩
    | tail _ hr ih =>
      obtain ⟨S, hS, hc⟩ := ih
      rcases rule_covered hr with h | ⟨sd, h⟩
      · exact ⟨S, hS, covered_trans h hc⟩
      · obtain ⟨sd', h'⟩ := covered_apply hc sd
        exact ⟨sd'.apply, hS.step sd', covered_trans h h'⟩
  · rintro ⟨S, hS, hc⟩
    exact (derives_of_stage hS).trans (derives_of_covered (S.size - Q.size) (by have := size_le hc; omega) hc)

/-- `P⊕•`: `P` with an isolated point on top. -/
def plus (P : Pat N) : Pat N where
  size := P.size + 1
  pos := Nat.succ_pos _
  rel i j := if h : i.val < P.size ∧ j.val < P.size then P.rel ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then N else 0
  le_N i j := by split_ifs <;> first | exact P.le_N _ _ | omega
  refl i := by
    split_ifs with h h'
    · exact P.refl _
    · rfl
    · exact absurd rfl h'
  trans {i j k} hij hjk := by
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    have hij' : i.val ≤ j.val := hij
    have hjk' : j.val ≤ k.val := hjk
    by_cases h3 : k.val < P.size
    · have h2 : j.val < P.size := by omega
      have h1 : i.val < P.size := by omega
      simp only [h1, h2, h3, and_self, dif_pos]
      exact P.trans (i := ⟨i, h1⟩) (j := ⟨j, h2⟩) (k := ⟨k, h3⟩) hij hjk
    · rcases hjk.eq_or_lt with rfl | hlt
      · exact min_le_left _ _
      · have : (j : Fin _) ≠ k := ne_of_lt hlt
        simp [h3, this]
  respect {i j k} hij hjk := by
    have hij' : i.val ≤ j.val := hij
    have hjk' : j.val ≤ k.val := hjk
    by_cases h3 : k.val < P.size
    · have h2 : j.val < P.size := by omega
      have h1 : i.val < P.size := by omega
      simp only [h1, h2, h3, and_self, dif_pos]
      exact P.respect (i := ⟨i, h1⟩) (j := ⟨j, h2⟩) (k := ⟨k, h3⟩) hij hjk
    · rcases (hij.trans hjk).eq_or_lt with h | hlt
      · have h2 : i = j := le_antisymm hij (h ▸ hjk)
        subst h2; subst h
        simp [h3]
      · have : (i : Fin _) ≠ k := ne_of_lt hlt
        simp [h3, this]

lemma covered_plus {Q S : Pat N} : Covered (plus Q) S ↔ StrictCovered Q S := by
  constructor
  · rintro ⟨f, hf, hrel⟩
    refine ⟨fun i => f i.castSucc, fun h => hf h, fun i => ?_, fun {i j} hij => ?_⟩
    · exact lt_of_lt_of_le (hf (Fin.castSucc_lt_last i)) (S.le_top _)
    · refine le_trans ?_ (hrel (i := i.castSucc) (j := j.castSucc) hij)
      simp [plus]
  · rintro ⟨f, hf, ht, hrel⟩
    refine ⟨fun i => if h : i.val < Q.size then f ⟨i, h⟩ else S.top, fun {i j} hij => ?_, fun {i j} hij => ?_⟩
    · have hij' : i.val < j.val := hij
      have hj : j.val < Q.size + 1 := j.isLt
      have hi : i.val < Q.size := by omega
      by_cases h : j.val < Q.size
      · simp only [hi, h, dif_pos]; exact hf hij
      · simp only [hi, h, dif_pos, dif_neg, not_false_eq_true]; exact ht _
    · have hij' : i.val < j.val := hij
      have hj : j.val < Q.size + 1 := j.isLt
      have hi : i.val < Q.size := by omega
      by_cases h : j.val < Q.size
      · simp only [plus, hi, h, and_self, dif_pos]; exact hrel hij
      · have hne : i ≠ j := ne_of_lt hij
        have h0 : (plus Q).rel i j = 0 := by
          simp only [plus, h, and_false, dif_neg, not_false_eq_true]
          exact if_neg hne
        rw [h0]; exact Nat.zero_le _

theorem derives_plus_iff {P Q : Pat N} : Derives P (plus Q) ↔ ∃ S, Stage P S ∧ StrictCovered Q S := by
  simp only [derives_iff_covered, covered_plus]

lemma derives_of_plus {P Q : Pat N} (h : Derives P (plus Q)) : Derives P Q := by
  rw [derives_plus_iff] at h
  obtain ⟨S, hS, f, hf, -, hrel⟩ := h
  exact derives_iff_covered.mpr ⟨S, hS, f, hf, hrel⟩

/-- The part "at least one" of `C_N`. -/
def Decides (N : ℕ) : Prop :=
  ∀ P Q : Pat N, Derives P (plus Q) ∨ Derives Q (plus P) ∨ (Derives P Q ∧ Derives Q P)

/-- **C_N** as in section 4 of the note: for all `P`, `Q` exactly one of the three holds. -/
def CN (N : ℕ) : Prop :=
  ∀ P Q : Pat N,
    (Derives P (plus Q) ∧ ¬ Derives Q (plus P) ∧ ¬ (Derives P Q ∧ Derives Q P)) ∨
    (¬ Derives P (plus Q) ∧ Derives Q (plus P) ∧ ¬ (Derives P Q ∧ Derives Q P)) ∨
    (¬ Derives P (plus Q) ∧ ¬ Derives Q (plus P) ∧ (Derives P Q ∧ Derives Q P))

/-- `Q_N ⊢ B_N`, and neither `Q_N ⊢ B_N⊕•` nor `B_N ⊢ Q_N`. -/
theorem QN_BN (hN : 3 ≤ N) : Derives (QPat N hN) (BPat N hN) ∧ ¬ Derives (QPat N hN) (plus (BPat N hN)) ∧
    ¬ Derives (BPat N hN) (QPat N hN) := by
  refine ⟨derives_iff_covered.mpr ⟨_, .refl _, QN_covers_BN hN⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, hS, hc⟩ := derives_plus_iff.mp h
    exact QN_not_strict_BN hN hS hc
  · obtain ⟨S, hS, hc⟩ := derives_iff_covered.mp h
    exact BN_not_covers_QN hN hS hc

/-- For `N ≥ 3` the rules D, W, R, T, T⁺ leave a pair undecided. -/
theorem not_decides (hN : 3 ≤ N) : ¬ Decides N := by
  intro h
  obtain ⟨-, h2, h3⟩ := QN_BN hN
  rcases h (QPat N hN) (BPat N hN) with h | h | h
  · exact h2 h
  · exact h3 (derives_of_plus h)
  · exact h3 h.2

/-- **C_N is false for every N ≥ 3.** -/
theorem not_CN (hN : 3 ≤ N) : ¬ CN N := fun h => not_decides hN fun P Q => by
  rcases h P Q with h | h | h
  · exact .inl h.1
  · exact .inr (.inl h.2.1)
  · exact .inr (.inr h.2.2)

#print axioms isClosure_R
#print axioms isClosure_TPlus
#print axioms derives_iff_covered
#print axioms derives_plus_iff
#print axioms QN_BN
#print axioms not_decides
#print axioms not_CN

end LogicUnity.CrossRepo.RoadPatOrdNotCN
