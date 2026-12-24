import LogicUnity.CrossRepo.RoadWeakBaseReaUp
import LogicUnity.CrossRepo.RoadWeakBaseResLow

/-!
# WEAK BASE: the restriction theorem for all numbers of points gives WO(ω^(ω²)), in every model of RCA₀

* `Blk d u y`: y lists the numbers s with ω·u + s among the exponents of the name d below ω^(ω²): the part of d with first place u. If d′ < d, then the first difference is in one part, and there d′ is below d (`blk_lt`).
* A name d whose first places are below m goes to m + 1 points: its m parts, and the point ω^d + … + ω + 1, where d is the code of the name. This last point uses all exponents of the others, so the tuple is canonical, and it is the least one of its type (`self_least`). The last point depends on d, so it does not matter that the numbers s have no common bound.
* **`rea_low`**: if `ResB 𝔐 m` holds for every m of the model, then WO(ω^(ω²)).
* **`reaM_low`**: the same for the level with ω·ξ. There the numbers s are fixed exponents of the world, different tuples have different types (`canM_uniq`), and the last point is not needed.
* **`rea_iff`**, **`reaM_iff`**: for the level without named maps and for the level with ω·ξ the restriction theorem for all m is equivalent to WO(ω^(ω²)).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rea
open LogicUnity.CrossRepo.WeakBase Res
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The parts of a name below ω^(ω²) -/

def Blk (d u y : 𝔐.N) : Prop := IsSeq y ∧ ∃ a, a < len d + 1 ∧ ((∀ i, i < a → u < fst (ent d i)) ∧ a + len y ≤ len d ∧ (∀ i, i < len y → ent d (a + i) = pair u (ent y i)) ∧ (a + len y = len d ∨ fst (ent d (a + len y)) < u))
theorem blk_sig : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Blk (v 0) (v 1) (v 2) := by unfold Blk; rdd

/-- In a name the first places do not increase. -/
theorem fst_anti {d i j : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (hi : i < len d) (h : j ≤ i) : fst (ent d i) ≤ fst (ent d j) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact not_lt.mp fun q => hd.2.2 i hi j h (l2.mpr (.inl q))

theorem blk_ex {d : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (u : 𝔐.N) : ∃ y, Blk d u y := by
  obtain ⟨a, a1, a2⟩ := sig_least (P := fun a => a = len d ∨ (a < len d ∧ fst (ent d a) ≤ u)) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent, Fn0.fst])) (.inl rfl)
  obtain ⟨b, b1, b2⟩ := sig_least (P := fun a => a = len d ∨ (a < len d ∧ fst (ent d a) < u)) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent, Fn0.fst])) (.inl rfl)
  have al : a ≤ len d := a1.elim le_of_eq fun h => h.1.le
  have bl : b ≤ len d := b1.elim le_of_eq fun h => h.1.le
  have ab : a ≤ b := not_lt.mp fun c => a2 b c (b1.imp id fun h => ⟨h.1, h.2.le⟩)
  obtain ⟨n, rfl⟩ := le_iff_exists_add.mp ab
  obtain ⟨y, y1, y2, y3⟩ := seq_fn (g := fun i => snd (ent d (a + i))) (by bdd [Fn0.ent, Fn0.snd]) n
  refine ⟨y, y1, a, (lt_succ_le _ _).mpr al, fun i hi => not_le.mp fun c => a2 i hi (.inr ⟨hi.trans_le al, c⟩), y2.symm ▸ bl, fun i hi => ?_, by rw [y2]; exact b1.imp id fun h => h.2⟩
  have hi := y2 ▸ hi
  have h := add_lt_add_right hi a
  have hl := h.trans_le bl
  have e1 : fst (ent d (a + i)) ≤ u := by
    rcases a1 with e | ⟨h1, h2⟩
    · exact absurd (le_self_add.trans_lt hl) (e ▸ RCA0.irrefl _)
    · exact (fst_anti hd hl le_self_add).trans h2
  have e2' : u ≤ fst (ent d (a + i)) := not_lt.mp fun c => b2 _ h (.inr ⟨hl, c⟩)
  rw [y3 i hi]
  exact (e2 (hd.2.1 _ hl)).trans (by rw [le_antisymm e1 e2'])

theorem Blk.pw {d u y : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (h : Blk d u y) : y ∈ Pw Set.univ (NLt 𝔐) := by
  obtain ⟨h1, a, -, -, h3, h4, -⟩ := h
  refine ⟨h1, fun _ _ => Set.mem_univ _, fun i hi j hj q => ?_⟩
  refine hd.2.2 (a + i) ((add_lt_add_right hi a).trans_le h3) (a + j) (add_lt_add_right hj a) ?_
  rw [h4 i hi, h4 j (hj.trans hi)]; exact l2_pair.mpr (.inr ⟨rfl, nlt.mp q⟩)

/-- **The first difference of two names lies in one part**, and there the smaller name has the smaller part. -/
theorem blk_lt {d d' : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (q : LexS (L2 𝔐) d' d) : ∃ k, k < len d ∧ ∀ y y', Blk d (fst (ent d k)) y → Blk d' (fst (ent d k)) y' → LexS (NLt 𝔐) y' y := by
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  refine ⟨k, k1, ?_⟩
  rintro y y' ⟨-, a, -, h1, h2, h3, h4⟩ ⟨-, a', a0', h1', h2', h3', h4'⟩
  generalize hu : fst (ent d k) = u at *
  have a0' := (lt_succ_le _ _).mp a0'
  have ak : a ≤ k := not_lt.mp fun c => RCA0.irrefl _ (hu ▸ h1 k c)
  obtain ⟨i, rfl⟩ := le_iff_exists_add.mp ak
  have hi : i < len y := not_le.mp fun c => by
    have c := add_le_add_right c a
    rcases h4 with e | e
    · exact absurd (c.trans_lt k1) (e ▸ RCA0.irrefl _)
    · exact absurd (hu ▸ fst_anti hd k1 c) (not_le.mpr e)
  have at' {j : 𝔐.N} (h : a ≤ j) (h' : j ≤ a + i) : fst (ent d j) = u := by
    obtain ⟨j, rfl⟩ := le_iff_exists_add.mp h
    rw [h3 j (((add_le_add_iff_left a).mp h').trans_lt hi), fst_pair]
  have le4 (h : a + i < len d') : fst (ent d' (a + i)) ≤ u := by
    rcases k4 with e | ⟨-, e⟩
    · exact absurd h (e ▸ RCA0.irrefl _)
    · rcases l2.mp e with e | e
      exacts [hu ▸ e.le, (e.1.trans hu).le]
  -- the parts begin at the same place
  obtain rfl : a' = a := by
    rcases lt_trichotomy a' a with c | c | c
    · exfalso
      have ck := c.trans_le ak
      have big := h1 a' c
      rw [← k3 a' ck] at big
      rcases (_root_.zero_le (a := len y')).eq_or_lt with z | z
      · rw [← z, _root_.add_zero] at h4'
        rcases h4' with e | e
        · exact absurd (ck.trans_le k2) (e ▸ RCA0.irrefl _)
        · exact RCA0.irrefl _ (big.trans e)
      · have := h3' 0 z
        rw [_root_.add_zero] at this
        rw [this, fst_pair] at big; exact RCA0.irrefl _ big
    · exact c
    · exfalso
      have big := h1' a c
      rcases ak.eq_or_lt with e | e
      · have := le4 (e ▸ c.trans_le a0')
        rw [← e] at this; exact absurd big (not_lt.mpr this)
      · rw [k3 a e, at' le_rfl ak] at big; exact RCA0.irrefl _ big
  have iy : i ≤ len y' := not_lt.mp fun c => by
    have c := add_lt_add_right c a'
    rcases h4' with e | e
    · exact absurd (c.trans_le k2) (e ▸ RCA0.irrefl _)
    · rw [k3 _ c, at' le_self_add c.le] at e; exact RCA0.irrefl _ e
  refine ⟨i, hi, iy, fun j hj => ?_, ?_⟩
  · have := k3 (a' + j) (add_lt_add_right hj a')
    rw [h3 j (hj.trans hi), h3' j (hj.trans_le iy)] at this; exact (pair_inj this).2
  · rcases iy.eq_or_lt with e | e
    · exact .inl e
    · refine .inr ⟨e, nlt.mpr ?_⟩
      have h := (k4.resolve_left ((add_lt_add_right e a').trans_le h2').ne).2
      rw [h3 i hi, h3' i e] at h
      exact ((l2_pair.mp h).resolve_left (RCA0.irrefl _)).2

/-! ### The points -/

/-- κ consists of the m parts of d and of the point ω^d + … + ω + 1. -/
def Tpl (m d κ : 𝔐.N) : Prop := IsSeq κ ∧ len κ = m + 1 ∧ (∀ u, u < m → Blk d u (ent κ u)) ∧ (IsSeq (ent κ m) ∧ len (ent κ m) = d + 1 ∧ ∀ i, i < d + 1 → ent (ent κ m) i + i = d)
theorem tpl_sig (m : 𝔐.N) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Tpl m (v 0) (v 1) := by unfold Tpl; rdd [blk_sig.ap3]
theorem tpl_ex (m : 𝔐.N) {d : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) : ∃ κ, Tpl m d κ := by
  obtain ⟨z, z1, z2, z3⟩ := exists_seq (R := fun i x => x + i = d) (by bdd) (d + 1) fun i hi => by
    obtain ⟨x, h⟩ := le_iff_exists_add.mp ((lt_succ_le _ _).mp hi); exact ⟨x, by rw [h, add_comm]⟩
  obtain ⟨κ, h1, h2, h3⟩ := exists_seq (R := fun u y => (u < m ∧ Blk d u y) ∨ (u = m ∧ y = z)) (by rdd [blk_sig.ap3]) (m + 1) fun u hu => by
    rcases (lt_succ _ _).mp hu with q | q
    · obtain ⟨y, h⟩ := blk_ex hd u; exact ⟨y, .inl ⟨q, h⟩⟩
    · exact ⟨z, .inr ⟨q, rfl⟩⟩
  have e : ent κ m = z := ((h3 m (lt_succ_self m)).resolve_left fun h => RCA0.irrefl _ h.1).2
  exact ⟨κ, h1, h2, fun u hu => ((h3 u (hu.trans (lt_succ_self m))).resolve_right fun h => hu.ne h.1).2, by rw [e]; exact ⟨z1, z2, z3⟩⟩

theorem Tpl.can {m d κ : 𝔐.N} (hd : d ∈ Pw (E2 𝔐) (L2 𝔐)) (h : Tpl m d κ) : Res.Can (m + 1) (d + 1) κ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have last {i : 𝔐.N} (hi : i < m + 1) : i < m ∨ i = m := (lt_succ _ _).mp hi
  refine ⟨⟨h1, h2, fun i hi => ?_⟩, fun i hi j hj => ?_, fun v hv => ⟨m, lt_succ_self m, ?_⟩⟩
  · rcases last hi with q | rfl
    · exact (h3 i q).pw hd
    · refine ⟨h4, fun _ _ => Set.mem_univ _, fun i hi j hj q => ?_⟩
      have a := h6 i (h5 ▸ hi)
      have b := h6 j (hj.trans (h5 ▸ hi))
      have := add_lt_add_of_lt_of_le (nlt.mp q) hj.le
      rw [b] at this
      have := this.trans_le (le_refl _)
      rw [a] at this; exact RCA0.irrefl _ this
  · rcases last hi with q | rfl
    · obtain ⟨-, a, -, -, -, k, -⟩ := h3 i q
      have := k j hj
      refine (lt_succ_le _ _).mpr (le_trans ?_ (ent_le d (a + j)))
      rw [this]; exact snd_le_pair _ _
    · exact (lt_succ_le _ _).mpr (by rw [← h6 j (h5 ▸ hj)]; exact le_self_add)
  · have hv := (lt_succ_le _ _).mp hv
    obtain ⟨j, hj⟩ := le_iff_exists_add.mp hv
    have jd : j < d + 1 := (lt_succ_le _ _).mpr (hj ▸ le_add_self)
    exact ⟨j, h5.symm ▸ jd, add_right_cancel ((h6 j jd).trans hj)⟩

/-! ### The lower bound -/

/-- From a descending sequence below ω^(ω²): all first places are below one m, and a later term has a smaller part at some place u < m. -/
theorem parts {F : Set 𝔐.N} (f : IsFun F) (fd : ∀ n, f.val n ∈ Pw (E2 𝔐) (L2 𝔐)) (fs : ∀ n, Less (LexL (L2 𝔐)) (f.val (n + 1)) (f.val n)) :
    ∃ m, ∀ i j, i < j → ∃ u, u < m ∧ ∀ y y', Blk (f.val i) u y → Blk (f.val j) u y' → LexS (NLt 𝔐) y' y := by
  have L := pw_lin (e2_lin (𝔐 := 𝔐))
  have hf := val_fn f
  have hl : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => LexS (L2 𝔐) (w 0) (w 1) := Fn0.lexS (e2_lin (𝔐 := 𝔐)).graph (.var 0) (.var 1)
  have fm : ∀ j i, i < j → LexS (L2 𝔐) (f.val j) (f.val i) := by
    refine indF (P := fun j => ∀ i, i < j → LexS (L2 𝔐) (f.val j) (f.val i)) (by rdd [hl.ap2, hf.app1]) (fun i hi => absurd hi (not_lt_zero i)) fun j ih i hi => ?_
    rcases (lt_succ _ _).mp hi with q | rfl
    · exact lexL.mp (L.tr _ _ _ (fd _) (fd _) (fd _) (fs j) (lexL.mpr (ih i q)))
    · exact lexL.mp (fs i)
  obtain ⟨m, hm⟩ : ∃ m, m = fst (ent (f.val 0) 0) + 1 := ⟨_, rfl⟩
  have fb (n i : 𝔐.N) (hi : i < len (f.val n)) : fst (ent (f.val n) i) < m := by
    have p : 0 < len (f.val n) := _root_.zero_le.trans_lt hi
    refine hm ▸ (lt_succ_le _ _).mpr ((fst_anti (fd n) hi _root_.zero_le).trans ?_)
    rcases (_root_.zero_le (a := n)).eq_or_lt with rfl | n0
    · exact le_rfl
    · obtain ⟨k, k1, k2, k3, k4⟩ := fm n 0 n0
      rcases (_root_.zero_le (a := k)).eq_or_lt with rfl | k0
      · rcases k4 with e | ⟨-, e⟩
        · exact absurd p (e ▸ RCA0.irrefl _)
        · rcases l2.mp e with e | e
          exacts [e.le, e.1.le]
      · rw [k3 0 k0]
  refine ⟨m, fun i j q => ?_⟩
  obtain ⟨k, k1, k2⟩ := blk_lt (fd i) (fm j i q)
  exact ⟨_, fb i k k1, k2⟩

/-- **The restriction theorem for all numbers of points gives WO(ω^(ω²)).** -/
theorem rea_low (R : ∀ m : 𝔐.N, ResB 𝔐 m) : WOq 𝔐 := by
  have l := nlt_lin (𝔐 := 𝔐)
  refine ⟨pw_lin e2_lin, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  obtain ⟨m, hm⟩ := parts f fd fs
  obtain ⟨κ, hκ, ks⟩ := fn_ch (R := fun n y => Tpl m (f.val n) y) (by rdd [(tpl_sig m).ap2, (val_fn f).app1]) fun n => tpl_ex m (fd n)
  have κc (n : 𝔐.N) := (ks n).can (fd n)
  have drop {i j : 𝔐.N} (q : i < j) : ∃ u, u < m + 1 ∧ LexS (NLt 𝔐) (ent (κ j) u) (ent (κ i) u) := by
    obtain ⟨u, um, k⟩ := hm i j q
    exact ⟨u, um.trans (lt_succ_self m), k _ _ ((ks i).2.2.1 _ um) ((ks j).2.2.1 _ um)⟩
  -- their types are different
  obtain ⟨τ, hτ, τs⟩ := tau_ex (m + 1)
  have ts (n : 𝔐.N) := τs (κ n) (κc n).cn
  have inj {i j : 𝔐.N} (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => by
    have := Res.can_uniq (κc j) (κc i) (ts j) (e ▸ ts i)
    obtain ⟨u, hu, k⟩ := drop q
    rw [this] at k
    exact (pw_lin l).irr _ ((κc i).1.2.2 u hu) (lexL.mpr k)
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  obtain ⟨h, hhm, big, hΘ⟩ := thin hσ fun _ _ => inj
  obtain ⟨T, T1, T2⟩ := R (m + 1) _ hΘ
  obtain ⟨-, T3⟩ := T2 Set.univ (NLt 𝔐) nat_wo
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 (κ (h (T + 1))) (κc _).1 ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  have low := self_least (κc (h x)) (ts _) r1.1.1 (e ▸ r1.1.2)
  obtain ⟨u, hu, k⟩ := drop (hhm _ _ xT)
  exact abv_tr l (κc _).1 r1.1.1 (κc _).1 low r2 u hu k

/-- **The restriction theorem for the level with ω·ξ, for all numbers of points, gives WO(ω^(ω²)).** Here the exponents s are fixed exponents of the world ω^(ω + Y), and no further point is needed. -/
theorem reaM_low (R : ∀ m : 𝔐.N, ResM 𝔐 m) : WOq 𝔐 := by
  have l := nlt_lin (𝔐 := 𝔐)
  have o := sum_lin l
  refine ⟨pw_lin e2_lin, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  obtain ⟨m, hm⟩ := parts f fd fs
  let E (e f : 𝔐.N) : Prop := f = pair 0 e
  have hE : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => E (v 0) (v 1) := by simp only [E]; bdd
  have PE : PI (NLt 𝔐) (FL (NLt 𝔐)) E := by
    rintro e _ e' _ rfl rfl
    exact ⟨nlt.trans fl00.symm, fun h => by rw [h], fun h => (pair_inj h).2⟩
  have hS : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => SeqR E (v 0) (v 1) := Fn0.seqR hE (.var 0) (.var 1)
  obtain ⟨κ₀, hκ₀, ks⟩ := fn_ch (R := fun n y => Tpl m (f.val n) y) (by rdd [(tpl_sig m).ap2, (val_fn f).app1]) fun n => tpl_ex m (fd n)
  obtain ⟨κ, hκ, κs⟩ := fn_ch (R := fun n z => IsSeq z ∧ len z = m ∧ ∀ u, u < m → SeqR E (ent (κ₀ n) u) (ent z u)) (by rdd [hS.ap2, hκ₀.app1]) fun n => by
    obtain ⟨z, h1, h2, h3⟩ := exists_seq (R := fun u y => SeqR E (ent (κ₀ n) u) y) (by bdd [hS.app2, Fn0.ent]) m fun u hu => by
      obtain ⟨y, h1, h2, h3⟩ := seq_fn (g := fun i => pair 0 (ent (ent (κ₀ n) u) i)) (by bdd [Fn0.ent]) (len (ent (κ₀ n) u))
      exact ⟨y, ((ks n).2.2.1 u hu).1, h1, h2.symm, h3⟩
    exact ⟨z, h1, h2, h3⟩
  have g0 (n u i : 𝔐.N) (hu : u < m) (hi : i < len (ent (κ n) u)) : ∃ k, ent (ent (κ n) u) i = pair 0 k := ⟨_, ((κs n).2.2 u hu).2.2.2 i (((κs n).2.2 u hu).2.2.1 ▸ hi)⟩
  have κc (n : 𝔐.N) : CanM m 0 (κ n) := by
    refine ⟨⟨(κs n).1, (κs n).2.1, fun u hu => ?_⟩, fun u hu j hj q => ?_, fun v hv => absurd hv (not_lt_zero v)⟩
    · refine PI.pw PE ((κs n).2.2 u hu) (((ks n).2.2.1 u hu).pw (fd n)) fun i hi => ?_
      obtain ⟨k, e⟩ := g0 n u i hu hi
      rw [e]; exact fd0 _
    · obtain ⟨k, e⟩ := g0 n u j hu hj
      rw [e, fst_pair] at q; exact absurd q ne01
  have drop {i j : 𝔐.N} (q : i < j) : ∃ u, u < m ∧ LexS (FL (NLt 𝔐)) (ent (κ j) u) (ent (κ i) u) := by
    obtain ⟨u, um, k⟩ := hm i j q
    exact ⟨u, um, PE.lex ((κs j).2.2 u um) ((κs i).2.2 u um) (k _ _ ((ks i).2.2.1 _ um) ((ks j).2.2.1 _ um))⟩
  obtain ⟨τ, hτ, τs⟩ := tauM_ex m
  have ts (n : 𝔐.N) := τs (κ n) (κc n).cn
  have inj (i j : 𝔐.N) (q : i < j) : ¬ τ (κ j) = τ (κ i) := fun e => by
    have := canM_uniq (κc j) (κc i) (ts j) (e ▸ ts i)
    obtain ⟨u, hu, k⟩ := drop q
    rw [this] at k
    exact (pw_lin o).irr _ ((κc i).1.2.2 u hu) (lexL.mpr k)
  have hσ : Fn fun w : Fin 1 → 𝔐.N => τ (κ (w 0)) := hτ.app1 hκ
  obtain ⟨h, hhm, big, hΘ⟩ := thin hσ inj
  obtain ⟨T, T1, T2⟩ := R m _ hΘ
  obtain ⟨-, T3⟩ := T2 Set.univ (NLt 𝔐) nat_wo
  obtain ⟨a, ha, ρ, r1, r2⟩ := T3 (κ (h (T + 1))) (κc _).1 ⟨_, ⟨T + 1, (lt_succ_le _ _).mpr (big _), rfl⟩, ts _⟩
  obtain ⟨x, hx, e⟩ := T1 a ha
  have xT : x < T + 1 := hx.trans_le ((succ_le _ _).mpr ((lt_succ_le _ _).mpr (ent_le _ _)))
  -- the least tuple of the type is the tuple itself
  obtain ⟨w, κ', e1, e2, e3⟩ := canM_ex l r1.1.1
  obtain rfl := canM_uniq e2 (κc (h x)) ((canM_typ l r1.1.1 e1 e2.1 e3).mp r1.1.2) (e ▸ ts _)
  obtain ⟨u, hu, k⟩ := drop (hhm _ _ xT)
  have eq : ent ρ u = ent (κ (h x)) u := by
    have b := e3 u hu
    refine seq_ext b.2.1 b.1 b.2.2.1.symm fun i hi => ?_
    have hi := b.2.2.1.symm ▸ hi
    obtain ⟨k, c⟩ := g0 _ u i hu hi
    rcases (b.2.2.2 i hi).cases with ⟨n, c1, c2⟩ | ⟨_, _, c1, -⟩
    · rw [c1, c2]
    · exact absurd (c.symm.trans c1) ne_pair
  exact r2 u hu (eq ▸ k)

/-- **The restriction theorem without named maps, for all numbers of points of the model, is WO(ω^(ω²))**, in every model of RCA₀. -/
theorem rea_iff : (∀ m : 𝔐.N, ResB 𝔐 m) ↔ WOq 𝔐 := ⟨rea_low, rea_up⟩
/-- **The same for the level with ω·ξ.** -/
theorem reaM_iff : (∀ m : 𝔐.N, ResM 𝔐 m) ↔ WOq 𝔐 := ⟨reaM_low, reaM_up⟩

end LogicUnity.CrossRepo.WeakBase.Rea
