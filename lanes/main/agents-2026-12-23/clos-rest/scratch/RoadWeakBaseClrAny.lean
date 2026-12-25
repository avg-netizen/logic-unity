import RoadWeakBaseClrMin

/-!
# WEAK BASE: patterns that are not closed: what needs ACA₀, in every model of RCA₀

* **`any_iff`**: "every nonempty set of copies of a pattern has a minimal element", for all patterns, closed or not ⇔ ACA₀. For closed patterns the same statement is BΣ⁰₂ (`min_iff`).
* **`one_iff`**: one pattern with one place is enough: "x is not 0 and not indecomposable" (`dec_ex`). Its copies are the names with at least two terms, and x ↦ x + 1 embeds all names other than 0 in them.
* **`minFun_iff`**: "along every well-order one function gives a minimal copy of every pattern that has a copy" ⇔ ACA₀. This is `ca_iff_closD` again: for closed patterns the minimal copy is the least one.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Clr
open LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Descending sequences and sets without a least element -/

/-- **If every nonempty set of the model has a least element, there is no descending sequence.** -/
theorem wo_of_min {D L : Set 𝔐.N} (l : Lin D L) (H : ∀ S : Set 𝔐.N, S ∈ 𝔐.sets → (∃ x, x ∈ S) → (∀ x, x ∈ S → x ∈ D) → ∃ x, x ∈ S ∧ ∀ y, y ∈ S → ¬ Less L y x) : WO D L := by
  refine { toLin := l, nd := ?_ }
  rintro ⟨F, f, hd, hl⟩
  let Rec (n : 𝔐.N) : Prop := ∀ m, m < n → f.val m < f.val n
  have big (n B : 𝔐.N) : ∃ k, n ≤ k ∧ B ≤ f.val k := by
    by_contra c
    exact desc_unbd l hd hl n B fun k hk => not_le.mp fun q => c ⟨k, hk, q⟩
  have sR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ∀ m, m < v 0 → ∀ a, a < v 1 + 1 → f.val m = a → a < v 1 := by bdd [f.graph]
  have rec_iff (n : 𝔐.N) : Rec n ↔ ∀ m, m < n → ¬ f.val n < f.val m ∧ ¬ f.val m = f.val n := by
    refine forall_congr' fun m => imp_congr_right fun _ => ⟨fun h => ⟨h.not_gt, h.ne⟩, fun h => (not_lt.mp h.1).lt_of_ne h.2⟩
  -- the values that are larger than all earlier ones form a set
  let S : Set 𝔐.N := {x | ∃ n, f.val n = x ∧ Rec n}
  have eR (x n : 𝔐.N) (h : f.val n = x) : Rec n ↔ ∀ m, m < n → ∃ a, a < x ∧ f.val m = a := by
    refine forall_congr' fun m => imp_congr_right fun _ => ?_
    rw [h]; exact ⟨fun q => ⟨_, q, rfl⟩, fun ⟨a, q, e⟩ => e ▸ q⟩
  have hS : S ∈ 𝔐.sets := by
    refine comprehension (fun x => ∃ n, f.val n = x ∧ Rec n) ((Sig1.mk (R := fun v n => f.val n = v 0 ∧ ∀ m, m < n → ∃ a, a < v 0 ∧ f.val m = a) (by bdd [f.graph])).of_iff fun v => exists_congr fun n => and_congr_right fun h => eR _ _ h)
      ((Pi1.mk (R := fun v w => f.val (fst w) = snd w → v 0 < snd w → ∃ m, m < fst w + 1 ∧ (f.val m = v 0 ∧ ∀ m', m' < m → ∃ a, a < v 0 ∧ f.val m' = a)) (by bdd [f.graph, Fn0.fst, Fn0.snd])).of_iff fun v => ?_)
    constructor
    · rintro ⟨m, h1, h2⟩ w e lt
      refine ⟨m, (lt_succ_le _ _).mpr (not_lt.mp fun c => ?_), h1, (eR _ _ h1).mp h2⟩
      have := h2 _ c; rw [h1, e] at this; exact RCA0.irrefl _ (this.trans lt)
    · intro h
      obtain ⟨k, -, hk⟩ := big 0 (v 0 + 1)
      obtain ⟨m, -, h1, h2⟩ := h (pair k (f.val k)) (by rw [fst_pair, snd_pair]) (by rw [snd_pair]; exact (succ_le _ _).mp hk)
      exact ⟨m, h1, (eR _ _ h1).mpr h2⟩
  obtain ⟨x, ⟨n, rfl, hn⟩, mx⟩ := H S hS ⟨_, 0, rfl, fun m hm => absurd hm (not_lt_zero m)⟩ (by rintro _ ⟨n, rfl, -⟩; exact hd n)
  -- the next such value
  obtain ⟨k0, k1, k2⟩ := big (n + 1) (f.val n + 1)
  obtain ⟨k, ⟨c1, z, e, c2⟩, least⟩ := sig_least (P := fun k => n < k ∧ ∃ z, f.val k = z ∧ f.val n < z) ((Sig1.mk (R := fun v z => n < v 0 ∧ (f.val (v 0) = z ∧ f.val n < z)) (by bdd [f.graph])).of_iff fun v => ⟨fun ⟨a, z, h⟩ => ⟨z, a, h⟩, fun ⟨z, a, h⟩ => ⟨a, z, h⟩⟩)
    (a := k0) ⟨(succ_le _ _).mp k1, _, rfl, (succ_le _ _).mp k2⟩
  subst e
  refine mx (f.val k) ⟨k, rfl, fun m hm => ?_⟩ (desc_of_lt l hd hl c1)
  rcases lt_trichotomy m n with q | rfl | q
  · exact (hn m q).trans c2
  · exact c2
  · exact (not_lt.mp fun c => least m hm ⟨q, _, rfl, c⟩).trans_lt c2

/-! ### Minimal elements in sets of copies -/

variable (𝔐) in
/-- **Every nonempty set of copies of a pattern has a minimal element**, for all tables D, closed or not. For tables with `AxD` this is `MinCop`. -/
def AnyMin : Prop := ∀ D' L : Set 𝔐.N, WO D' L → ∀ D, ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopD D' L D c) →
  ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < fst D → ¬ Less (NmL L) (ent c p) (ent c' p)) → c' = c
variable (𝔐) in
/-- The same for one pattern P. -/
def OneMin (P : 𝔐.N) : Prop := ∀ D' L : Set 𝔐.N, WO D' L → ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopD D' L P c) →
  ∃ c, c ∈ C ∧ ∀ c', c' ∈ C → (∀ p, p < fst P → ¬ Less (NmL L) (ent c p) (ent c' p)) → c' = c

/-- With ACA₀ sets of increasing tuples over a well-order have minimal elements: read from the last place, such a tuple is a decreasing sequence, and these are well-ordered. -/
theorem any_of_ca (A : SigmaCA 𝔐) : AnyMin 𝔐 := by
  intro D' L w D C hC ⟨c0, h0⟩ sub
  have wN := names_wo A w
  have wP := pw_wo A wN
  have o := wN.toLin
  set n := fst D
  let Rev (c r : 𝔐.N) : Prop := ∀ p, p < n → ∀ q, q < n → p + q + 1 = n → ent r q = ent c p
  have flip {p : 𝔐.N} (hp : p < n) : ∃ q, q < n ∧ p + q + 1 = n := by
    obtain ⟨q, e⟩ := (RCA0.lt_iff _ _).mp hp
    exact ⟨q, e ▸ (lt_succ_le _ _).mpr le_add_self, e.symm⟩
  have rev_ex (c : 𝔐.N) : ∃ r, IsSeq r ∧ len r = n ∧ Rev c r := by
    obtain ⟨r, r1, r2, r3⟩ := exists_seq (R := fun q y => ∃ p, p < n ∧ (p + q + 1 = n ∧ y = ent c p)) (by bdd [Fn0.ent]) n fun q hq => by
      obtain ⟨p, hp, e⟩ := flip hq; exact ⟨_, p, hp, by rw [← e]; ring, rfl⟩
    refine ⟨r, r1, r2, fun p _ q hq e => ?_⟩
    obtain ⟨p', -, e', h⟩ := r3 q hq
    have : p' = p := RCA0.cancel (q + 1) _ _ (by rw [show q + 1 + p' = p' + q + 1 by ring, show q + 1 + p = p + q + 1 by ring, e, e'])
    rw [h, this]
  have mem {c r : 𝔐.N} (hc : c ∈ C) (r1 : IsSeq r) (r2 : len r = n) (h : Rev c r) : r ∈ Pw (NmD D' L) (NmL L) := by
    have T := (sub c hc).1
    refine ⟨r1, fun q hq => ?_, fun q hq q' hq' => ?_⟩
    · obtain ⟨p, hp, e⟩ := flip (r2 ▸ hq : q < n)
      rw [h p hp q (r2 ▸ hq) (by rw [← e]; ring)]; exact T.dom p hp
    · have hq := r2 ▸ hq
      obtain ⟨p, hp, e⟩ := flip hq
      obtain ⟨p', hp', e'⟩ := flip (hq'.trans hq)
      rw [h p hp q hq (by rw [← e]; ring), h p' hp' q' (hq'.trans hq) (by rw [← e']; ring)]
      have pp : p < p' := by
        have k : q' + (p + 1) < q' + (p' + 1) := by
          calc q' + (p + 1) < q + (p + 1) := add_lt_add_left hq' _
            _ = q' + (p' + 1) := by rw [← add_assoc, ← add_assoc, e, e']
        exact lt_of_add_lt_add_right (lt_of_add_lt_add_left k)
      exact o.asymm (T.dom p hp) (T.dom p' hp') (T.inc p' hp' p pp)
  obtain ⟨r, ⟨r1, r2, c, hc, hr⟩, least⟩ := wP.min (S := fun r => IsSeq r ∧ len r = n ∧ ∃ c, c ∈ C ∧ Rev c r)
    (Sig0.and (by bdd [Fn0.isSeq]) (Sig0.and (by bdd [Fn0.len]) (ex_sig0 A (R := fun v c => c ∈ C ∧ Rev c (v 0)) (by bdd [Fn0.ent])))) (fun r ⟨r1, r2, c, hc, h⟩ => mem hc r1 r2 h)
    (a := (rev_ex c0).choose) (by obtain ⟨h1, h2, h3⟩ := (rev_ex c0).choose_spec; exact ⟨h1, h2, c0, h0, h3⟩)
  refine ⟨c, hc, fun c' hc' le => ?_⟩
  obtain ⟨r', r1', r2', hr'⟩ := rev_ex c'
  have T := (sub c hc).1; have T' := (sub c' hc').1
  have up : ¬ Less (LexL (NmL L)) r r' := by
    refine seq_le (R := fun x y => x = y) (R' := fun x v => ¬ Less (NmL L) v x) (fun x u v e h => e ▸ h) (s := r') ⟨r1', r1', rfl, fun _ _ => rfl⟩ ⟨r1', r1, r2'.trans r2.symm, fun q hq => ?_⟩
    have hq := r2' ▸ hq
    obtain ⟨p, hp, e⟩ := flip hq
    have e : p + q + 1 = n := by rw [← e]; ring
    rw [hr' p hp q hq e, hr p hp q hq e]; exact le p hp
  have er : r = r' := nlt_antisymm (pw_lin o) (mem hc r1 r2 hr) (mem hc' r1' r2' hr') (least r' ⟨r1', r2', c', hc', hr'⟩) up
  refine seq_ext T'.seq T.seq (T'.len.trans T.len.symm) fun p hp => ?_
  have hp := T'.len ▸ hp
  obtain ⟨q, hq, e⟩ := flip hp
  rw [← hr' p hp q hq e, ← hr p hp q hq e, er]

/-- **The pattern "x is not 0 and not indecomposable"**, with one place: its copies are the names with at least two terms, along every order. -/
theorem dec_ex : ∃ P : 𝔐.N, Fm P ∧ fst P = 1 ∧ ∀ D' L : Set 𝔐.N, Lin D' L → ∀ c, CopD D' L P c ↔ IsSeq c ∧ len c = 1 ∧ ent c 0 ∈ NmD D' L ∧ 1 < len (ent c 0) := by
  let R : RS 𝔐 := ⟨fun _ _ _ => (0 : 𝔐.N) = 1, fun _ => (0 : 𝔐.N) = 1, fun _ => (0 : 𝔐.N) = 1, fun _ => (0 : 𝔐.N) = 1, fun _ _ _ => (0 : 𝔐.N) = 1, fun _ => (0 : 𝔐.N) = 1, fun _ _ => (0 : 𝔐.N) = 1⟩
  have no : ¬ (0 : 𝔐.N) = 1 := zero_lt_one'.ne
  obtain ⟨P, h1, h2, h3⟩ := dat_ex (R := R) (by constructor <;> bdd) (n := (1 : 𝔐.N)) zero_lt_one'
  refine ⟨P, h1, h2, fun D' L l c => ?_⟩
  unfold CopD; rw [h2]
  constructor
  · rintro ⟨T, a⟩
    refine ⟨T.seq, T.len, T.dom 0 zero_lt_one', ?_⟩
    have a := h3.trans a
    have n1 : ¬ len (ent c 0) = 1 := fun e => no ((a.ind 0 zero_lt_one').mpr e)
    have n0 : ¬ len (ent c 0) = 0 := fun e => no ((a.closed 0 zero_lt_one').mpr (.inl e))
    have := (succ_le _ _).mpr (pos_iff_ne_zero.mpr n0); rw [zero_add] at this
    exact this.lt_of_ne (Ne.symm n1)
  · rintro ⟨c1, c2, c3, c4⟩
    have n1 : ¬ len (ent c 0) = 1 := c4.ne'
    have n0 : ¬ len (ent c 0) = 0 := (zero_le.trans_lt c4).ne'
    refine ⟨⟨c1, c2, fun i hi => by obtain rfl := lt_one hi; exact c3, fun i hi j hj => by obtain rfl := lt_one hi; exact absurd hj (not_lt_zero j)⟩, h3.symm.trans ⟨fun a ha b hb d hd => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha b hb d hd => ?_, fun a ha => ?_, fun a ha b hb => ?_⟩⟩
    all_goals obtain rfl := lt_one ha
    all_goals refine iff_of_false no fun h => ?_
    · obtain rfl := lt_one hb; obtain rfl := lt_one hd
      rcases h with ⟨h, -⟩ | ⟨-, k, -, h, e, -⟩
      · exact n0 h
      · have : k = 0 := (RCA0.cancel (len (ent c 0)) _ _ (by rw [RCA0.add_zero, add_comm]; exact e)).symm
        subst this
        exact (td_lin l).irr _ (c3.2.1 0 (pos_iff_ne_zero.mpr n0)) (h.2.2 0 (pos_iff_ne_zero.mpr n0) le_rfl)
    · exact h.elim n0 fun h => n1 h.1
    · exact n1 h.1
    · exact n1 h
    · obtain rfl := lt_one hb; obtain ⟨j, -, h, -⟩ := h; exact n1 h.1
    · obtain ⟨j, -, h⟩ := h; exact n1 h.1
    · obtain rfl := lt_one hb; rcases h with ⟨h, -⟩ | ⟨j, -, h, -⟩ <;> exact n1 h.1

/-- The term 1, the least of all terms. -/
theorem one_le_term {L : Set 𝔐.N} (t : 𝔐.N) : ¬ Less (TL L) t (pair 0 0) := fun h => by
  rcases tl.mp h with h | ⟨-, h⟩
  · rw [fst_pair] at h; exact olt_zero _ h
  · rw [snd_pair] at h; exact lexS_nil len_zero (lexL.mp h)

/-- **Minimal elements for the one pattern give the well-order of the names.** -/
theorem wo_of_one {P : 𝔐.N} (hP : ∀ D' L : Set 𝔐.N, Lin D' L → ∀ c, CopD D' L P c ↔ IsSeq c ∧ len c = 1 ∧ ent c 0 ∈ NmD D' L ∧ 1 < len (ent c 0)) (P1 : fst P = 1) (H : OneMin 𝔐 P) (D L : Set 𝔐.N) (w : WO D L) : WO (NmD D L) (NmL L) := by
  have l := w.toLin
  have o := names_lin l
  refine wo_of_min o fun S hS ⟨x0, h0⟩ sub => ?_
  by_cases z : (0 : 𝔐.N) ∈ S
  · exact ⟨0, z, fun y _ h => lexS_nil len_zero (lexL.mp h)⟩
  have ne {x} (hx : x ∈ S) : 0 < len x := pos_iff_ne_zero.mpr fun e => z (eq_nil (sub x hx).1 e ▸ hx)
  -- c = ⟨x + 1⟩
  let Q (x c : 𝔐.N) : Prop := IsSeq c ∧ (len c = 1 ∧ (IsSeq (ent c 0) ∧ (len (ent c 0) = len x + 1 ∧ (∀ i, i < len x → ent (ent c 0) i = ent x i) ∧ ent (ent c 0) (len x) = pair 0 0)))
  have sQ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1) := by bdd [Fn0.isSeq, Fn0.len, Fn0.ent]
  have q_ex (x : 𝔐.N) : ∃ c, Q x c := by
    obtain ⟨y, h1, h2, h3⟩ := exists_seq (R := fun i y => (i < len x ∧ y = ent x i) ∨ (i = len x ∧ y = pair 0 0)) (by bdd [Fn0.len, Fn0.ent]) (len x + 1) fun i hi => by
      rcases (lt_succ _ _).mp hi with q | q
      exacts [⟨_, .inl ⟨q, rfl⟩⟩, ⟨_, .inr ⟨q, rfl⟩⟩]
    obtain ⟨c, c1, c2, c3⟩ := one_term y
    exact ⟨c, c1, c2, c3 ▸ h1, c3 ▸ h2, fun i hi => by rw [c3]; exact ((h3 i (hi.trans (lt_succ_self _))).resolve_right fun q => hi.ne q.1).2, by rw [c3]; exact ((h3 _ (lt_succ_self _)).resolve_left fun q => RCA0.irrefl _ q.1).2⟩
  have q_inj {x x' c : 𝔐.N} (hx : IsSeq x) (hx' : IsSeq x') (h : Q x c) (h' : Q x' c) : x = x' := by
    have e : len x = len x' := succ_inj _ _ (h.2.2.2.1.symm.trans h'.2.2.2.1)
    exact seq_ext hx hx' e fun i hi => (h.2.2.2.2.1 i hi).symm.trans (h'.2.2.2.2.1 i (e ▸ hi))
  have q_mem {x c : 𝔐.N} (hx : x ∈ NmD D L) (h : Q x c) : ent c 0 ∈ NmD D L := by
    obtain ⟨-, -, h1, h2, h3, h4⟩ := h
    have t1 : pair 0 0 ∈ TD D := ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact .inl rfl, by rw [snd_pair]; exact pw_nil⟩
    refine ⟨h1, fun i hi => ?_, fun i hi j hj => ?_⟩ <;> rcases (lt_succ _ _).mp (h2 ▸ hi) with q | rfl
    · rw [h3 i q]; exact hx.2.1 i q
    · rw [h4]; exact t1
    · rw [h3 i q, h3 j (hj.trans q)]; exact hx.2.2 i q j hj
    · rw [h4, h3 j hj]; exact one_le_term _
  have q_lt {x x' c c' : 𝔐.N} (h : Q x c) (h' : Q x' c') (hx' : x' ∈ NmD D L) (hx : x ∈ NmD D L) (k : Less (NmL L) x x') : Less (NmL L) (ent c 0) (ent c' 0) := by
    have hm := q_mem hx h
    obtain ⟨-, -, -, h2, h3, h4⟩ := h
    obtain ⟨-, -, -, h2', h3', h4'⟩ := h'
    obtain ⟨k, k1, k2, k3, k4⟩ := lexL.mp k
    rcases k4 with rfl | ⟨k4, k5⟩
    · -- x is a beginning of x'
      have t := hx'.2.1 _ k1
      rcases (td_lin l).tot _ _ (hm.2.1 (len x) (h2 ▸ lt_succ_self _)) t with r | r | r
      · refine lexL.mpr ⟨len x, h2' ▸ k1.trans (lt_succ_self _), h2 ▸ (lt_succ_self _).le, fun i hi => by rw [h3 i hi, h3' i (hi.trans k1)]; exact k3 i hi, .inr ⟨h2 ▸ lt_succ_self _, by rw [h3' _ k1]; exact r⟩⟩
      · refine lexL.mpr ⟨len x + 1, h2' ▸ add_lt_add_left k1 1, h2 ▸ le_rfl, fun i hi => ?_, .inl h2.symm⟩
        rcases (lt_succ _ _).mp hi with q | rfl
        · rw [h3 i q, h3' i (q.trans k1)]; exact k3 i q
        · rw [h3' _ k1]; exact r
      · rw [h4] at r; exact absurd r (one_le_term _)
    · exact lexL.mpr ⟨k, h2' ▸ k1.trans (lt_succ_self _), h2 ▸ k2.trans (lt_succ_self _).le, fun i hi => by rw [h3 i (hi.trans k4), h3' i (hi.trans k1)]; exact k3 i hi, .inr ⟨h2 ▸ k4.trans (lt_succ_self _), by rw [h3 _ k4, h3' _ k1]; exact k5⟩⟩
  let C : Set 𝔐.N := {c | ∃ x, x ∈ S ∧ Q x c}
  have hC : C ∈ 𝔐.sets := by
    refine comprehension (fun c => ∃ x, x ∈ S ∧ Q x c) (Sig1.mk (R := fun v x => x ∈ S ∧ Q x (v 0)) (by bdd [Fn0.memF hS, sQ.app2]))
      ((Pi1.mk (R := fun v x => (∃ m, m < len (ent (v 0) 0) ∧ len (ent (v 0) 0) = m + 1) ∧ (IsSeq x → Q x (v 0) → x ∈ S) ∧ (IsSeq x → (len x + 1 = len (ent (v 0) 0) ∧ ∀ i, i < len x → ent x i = ent (ent (v 0) 0) i) → Q x (v 0))) (by bdd [Fn0.memF hS, sQ.app2, Fn0.isSeq, Fn0.len, Fn0.ent])).of_iff fun v => ?_)
    constructor
    · rintro ⟨x, hx, h⟩ x'
      refine ⟨⟨len x, h.2.2.2.1 ▸ lt_succ_self _, h.2.2.2.1⟩, fun s h' => q_inj (sub x hx).1 s h h' ▸ hx, fun s ⟨h1, h2⟩ => ?_⟩
      have e : x = x' := seq_ext (sub x hx).1 s (succ_inj _ _ (h.2.2.2.1.symm.trans h1.symm)) fun i hi => by
        rw [h2 i (succ_inj _ _ (h.2.2.2.1.symm.trans h1.symm) ▸ hi)]; exact (h.2.2.2.2.1 i hi).symm
      exact e ▸ h
    · intro h
      obtain ⟨m, -, hm⟩ := (h 0).1
      obtain ⟨x, h1, h2, h3⟩ := pre_ex (ent (v 0) 0) m
      have q := (h x).2.2 h1 ⟨by rw [h2, hm], fun i hi => h3 i (h2 ▸ hi)⟩
      exact ⟨x, (h x).2.1 h1 q, q⟩
  obtain ⟨c0, q0⟩ := q_ex x0
  obtain ⟨c, ⟨x, hx, q⟩, m⟩ := H D L w C hC ⟨c0, x0, h0, q0⟩ fun c ⟨x, hx, q⟩ => (hP D L l c).mpr ⟨q.1, q.2.1, q_mem (sub x hx) q, by
    rw [q.2.2.2.1]; have := add_lt_add_left (ne hx) 1; rwa [zero_add] at this⟩
  refine ⟨x, hx, fun y hy k => ?_⟩
  obtain ⟨d, qd⟩ := q_ex y
  have lt := q_lt qd q (sub x hx) (sub y hy) k
  have e := m d ⟨y, hy, qd⟩ fun p hp => by
    rw [P1] at hp; obtain rfl := lt_one hp
    exact o.asymm (q_mem (sub y hy) qd) (q_mem (sub x hx) q) lt
  exact o.irr _ (q_mem (sub x hx) q) (e ▸ lt)

/-- **"Every nonempty set of copies of a pattern has a minimal element", for patterns that need not be closed, is equivalent to ACA₀**, in every model of RCA₀. -/
theorem any_iff : AnyMin 𝔐 ↔ SigmaCA 𝔐 := by
  refine ⟨fun H => ?_, any_of_ca⟩
  obtain ⟨P, -, h1, h2⟩ := dec_ex (𝔐 := 𝔐)
  exact wo_iff.mp fun D L w => wo_of_one h2 h1 (fun D' L w => H D' L w P) D L w
/-- **One pattern with one place is enough.** -/
theorem one_iff : ∃ P : 𝔐.N, (Fm P ∧ fst P = 1 ∧ ∀ D' L : Set 𝔐.N, Lin D' L → ∀ c, CopD D' L P c ↔ IsSeq c ∧ len c = 1 ∧ ent c 0 ∈ NmD D' L ∧ 1 < len (ent c 0)) ∧ (OneMin 𝔐 P ↔ SigmaCA 𝔐) := by
  obtain ⟨P, h0, h1, h2⟩ := dec_ex (𝔐 := 𝔐)
  exact ⟨P, ⟨h0, h1, h2⟩, fun H => wo_iff.mp fun D L w => wo_of_one h2 h1 H D L w, fun A D' L w => any_of_ca A D' L w P⟩

variable (𝔐) in
/-- Along every well-order one function gives a minimal copy of every pattern that has a copy. -/
def MinFun : Prop := ∀ D' L : Set 𝔐.N, WO D' L → ∃ F, ∃ f : IsFun F, ∀ D, 0 < fst D → (∃ c, CopD D' L D c) → MinD D' L D (f.val D)

/-- For a closed pattern a minimal copy is the least copy. -/
theorem min_lea {D' L : Set 𝔐.N} (w : WO D' L) {D c : 𝔐.N} (A : AxD D) (h : MinD D' L D c) : LeaD D' L D c := by
  obtain ⟨d, hd⟩ := leaD_ex w A h.1
  exact h.2 d hd.1 (hd.2 c h.1) ▸ hd

/-- **One function to minimal copies along every well-order is equivalent to ACA₀**, in every model of RCA₀. -/
theorem minFun_iff : MinFun 𝔐 ↔ SigmaCA 𝔐 := by
  constructor
  · refine fun H => More.ca_iff_closD.mpr fun D' L w => ?_
    obtain ⟨F, f, hf⟩ := H D' L w
    exact ⟨F, f, fun D A h => min_lea w A (hf D A.1.1 h)⟩
  · intro A D' L w
    have l := w.toLin
    have hL := (names_lin l).graph
    have sC := all_sig0 A (R := fun (v : Fin 2 → 𝔐.N) c' => CopD D' L (v 0) c' → (∀ p, p < fst (v 0) → ¬ Less (NmL L) (ent (v 1) p) (ent c' p)) → c' = v 1) (by bdd [sig_copD l, Fn0.less hL, Fn0.ent, Fn0.fst])
    have sE := ex_sig0 A (R := fun (v : Fin 2 → 𝔐.N) c => CopD D' L (v 0) c) (sig_copD l (.var 1) (.var 0))
    obtain ⟨F, f, hf⟩ := uniformize (𝔐 := 𝔐) (R := fun D y => MinD D' L D y ∨ (¬ (0 < fst D ∧ ∃ c, CopD D' L D c) ∧ y = 0)) (Sig0.sig1 (.or (.and (sig_copD l (.var 0) (.var 1)) sC) (.and (.not (.and (Fn0.ltF (.const 0) (.fst (.var 0))) sE)) (by bdd)))) fun D => by
      by_cases h : 0 < fst D ∧ ∃ c, CopD D' L D c
      · obtain ⟨n0, c, hc⟩ := h
        obtain ⟨d, hd, -⟩ := min_ex w n0 hc; exact ⟨d, .inl hd⟩
      · exact ⟨0, .inr ⟨h, rfl⟩⟩
    exact ⟨F, f, fun D n0 h => (hf D).resolve_right fun q => q.1 ⟨n0, h⟩⟩

end LogicUnity.CrossRepo.WeakBase.Clr

#print axioms LogicUnity.CrossRepo.WeakBase.Clr.any_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Clr.one_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Clr.minFun_iff
