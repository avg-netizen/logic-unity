import LogicUnity.CrossRepo.RoadWeakBaseRefFix

/-!
# WEAK BASE: well-orders of names over sums of orders

In every model of RCA₀:

* `wo_emb`: an increasing function of the model from E to E′ carries "the names over E′ are a well-order" back to E.
* **`sum_wo`**: if E is a part E0 followed by a part E1, and the names over E0 and those over E1 are well-orders, so are the names over E. `top_wo`: E1 is one point.
* `EM m`: the pairs (u, s) with u < m, that is, the exponents ω·u + s below ω·m. **`WOm m`**: the names over them are a well-order. This is WO(ω^(ω·m)), for one number m of the model.
* `wom_add`: `WOm m` and `WOm k` give `WOm (m + k)`. `wom_mul`: `WOm m` gives `WOm (m * k)` for standard k. **`wom_std`**: for standard m ≠ 0 it is WO(ω^ω). **`wom_all`**: `WOm m` for all m is WO(ω^(ω²)).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea Reb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Increasing functions -/

/-- **An increasing function carries well-orders of names back.** -/
theorem wo_emb {E E' M M' : Set 𝔐.N} (l : Lin E M) (l' : Lin E' M') {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (gd : ∀ x, x ∈ E → g x ∈ E') (gm : ∀ x y, x ∈ E → y ∈ E → Less M x y → Less M' (g x) (g y))
    (W : WO (Pw E' M') (LexL M')) : WO (Pw E M) (LexL M) := by
  refine ⟨pw_lin l, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  have gl {x y : 𝔐.N} (hx : x ∈ E) (hy : y ∈ E) (h : Less M' (g x) (g y)) : Less M x y := by
    rcases l.tot x y hx hy with q | q | q
    · exact q
    · exact absurd h (q ▸ l'.irr _ (gd x hx))
    · exact absurd (l'.tr _ _ _ (gd x hx) (gd y hy) (gd x hx) h (gm _ _ hy hx q)) (l'.irr _ (gd x hx))
  let h (n : 𝔐.N) : 𝔐.N := mkS (len (f.val n)) fun i => g (ent (f.val n) i)
  have hh : Fn fun v : Fin 1 → 𝔐.N => h (v 0) := Fn.mkS (B := fun v : Fin 1 → 𝔐.N => len (f.val (v 0))) (g := fun v i => g (ent (f.val (v 0)) i)) (by rdd [hf.app1]) (by rdd [hf.app1, hg.app1])
  have hs (n : 𝔐.N) := mkS_spec (g := fun i => g (ent (f.val n) i)) (by rdd [hg.app1]) (len (f.val n))
  have he (n i : 𝔐.N) (hi : i < len (f.val n)) : ent (h n) i = g (ent (f.val n) i) := (hs n).2.2 i hi
  have hl (n : 𝔐.N) : len (h n) = len (f.val n) := (hs n).2.1
  refine wo_no W hh (fun n => ⟨(hs n).1, fun i hi => ?_, fun i hi j hj q => ?_⟩) fun n => lexL.mpr ?_
  · have hi := hl n ▸ hi
    rw [he n i hi]; exact gd _ ((fd n).2.1 i hi)
  · have hi := hl n ▸ hi
    rw [he n i hi, he n j (hj.trans hi)] at q
    exact (fd n).2.2 i hi j hj (gl ((fd n).2.1 j (hj.trans hi)) ((fd n).2.1 i hi) q)
  · obtain ⟨k, k1, k2, k3, k4⟩ := lexL.mp (fs n)
    refine ⟨k, hl n ▸ k1, hl (n + 1) ▸ k2, fun i hi => ?_, ?_⟩
    · rw [he _ i (hi.trans_le k2), he _ i (hi.trans k1), k3 i hi]
    · rcases k4 with e | ⟨a, b⟩
      · exact .inl (e.trans (hl _).symm)
      · refine .inr ⟨hl (n + 1) ▸ a, ?_⟩
        rw [he _ k a, he _ k k1]; exact gm _ _ ((fd _).2.1 k a) ((fd _).2.1 k k1) b

/-! ### Sums -/

section
variable {E E0 E1 M : Set 𝔐.N}
/-- The sequence x is first z, with entries in E1, and then snd z, with entries in E0. -/
def Ct (E0 E1 : Set 𝔐.N) (x z : 𝔐.N) : Prop := (IsSeq (fst z) ∧ IsSeq (snd z)) ∧ (len x = len (fst z) + len (snd z) ∧
  ((∀ i, i < len (fst z) → ent x i = ent (fst z) i ∧ ent (fst z) i ∈ E1) ∧ ∀ i, i < len (snd z) → ent x (len (fst z) + i) = ent (snd z) i ∧ ent (snd z) i ∈ E0))
theorem ct_sig (h0 : E0 ∈ 𝔐.sets) (h1 : E1 ∈ 𝔐.sets) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Ct E0 E1 (v 0) (v 1) := by
  unfold Ct; bdd [Fn0.memF h0, Fn0.memF h1, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]

variable (l : Lin E M) (h0 : E0 ∈ 𝔐.sets) (h1 : E1 ∈ 𝔐.sets) (s0 : ∀ x, x ∈ E0 → x ∈ E) (s1 : ∀ x, x ∈ E1 → x ∈ E) (cs : ∀ x, x ∈ E → x ∈ E0 ∨ x ∈ E1) (lt : ∀ x y, x ∈ E0 → y ∈ E1 → Less M x y)
include l s0 lt
theorem no01 {x : 𝔐.N} (h : x ∈ E0) (k : x ∈ E1) : False := l.irr x (s0 x h) (lt x x h k)
include h0 cs
theorem ct_ex {x : 𝔐.N} (hx : x ∈ Pw E M) : ∃ z, Ct E0 E1 x z := by
  obtain ⟨a, a1, a2⟩ := sig_least (P := fun a => a = len x ∨ (a < len x ∧ ent x a ∈ E0)) (Sig0.sig1 (by bdd [Fn0.memF h0, Fn0.len, Fn0.ent])) (.inl rfl)
  have al : a ≤ len x := a1.elim le_of_eq fun h => h.1.le
  obtain ⟨b, hb⟩ := le_iff_exists_add.mp al
  obtain ⟨y, y1, y2, y3⟩ := seq_fn (g := fun i => ent x i) (by bdd [Fn0.ent]) a
  obtain ⟨z, z1, z2, z3⟩ := seq_fn (g := fun i => ent x (a + i)) (by bdd [Fn0.ent]) b
  refine ⟨pair y z, ?_⟩
  unfold Ct; rw [fst_pair, snd_pair]
  refine ⟨⟨y1, z1⟩, by rw [y2, z2, hb], fun i hi => ?_, fun i hi => ?_⟩
  · have hi := y2 ▸ hi
    have hl := hi.trans_le al
    rw [y3 i hi]; exact ⟨rfl, (cs _ (hx.2.1 i hl)).resolve_left fun q => a2 i hi (.inr ⟨hl, q⟩)⟩
  · have hi := z2 ▸ hi
    have hl : a + i < len x := hb ▸ add_lt_add_right hi a
    rw [y2, z3 i hi]; refine ⟨rfl, (cs _ (hx.2.1 _ hl)).resolve_right fun q => ?_⟩
    rcases a1 with e | ⟨-, e⟩
    · exact absurd (le_self_add.trans_lt hl) (e ▸ RCA0.irrefl _)
    · rcases (_root_.zero_le (a := i)).eq_or_lt with c | c
      · rw [← c, _root_.add_zero] at q; exact no01 l s0 lt e q
      · exact hx.2.2 _ hl a (lt_add_of_pos_right a c) (lt _ _ e q)
omit h0 cs s0 lt
theorem Ct.pw {x z : 𝔐.N} (h : Ct E0 E1 x z) (hx : x ∈ Pw E M) : fst z ∈ Pw E1 M ∧ snd z ∈ Pw E0 M := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨⟨h1, fun i hi => (h4 i hi).2, fun i hi j hj q => ?_⟩, ⟨h2, fun i hi => (h5 i hi).2, fun i hi j hj q => ?_⟩⟩
  · rw [← (h4 i hi).1, ← (h4 j (hj.trans hi)).1] at q
    exact hx.2.2 i (h3 ▸ hi.trans_le le_self_add) j hj q
  · rw [← (h5 i hi).1, ← (h5 j (hj.trans hi)).1] at q
    exact hx.2.2 _ (h3 ▸ add_lt_add_right hi _) _ (add_lt_add_right hj _) q
include s0 s1 lt
/-- **The smaller name has the smaller first part, or the same first part and the smaller second part.** -/
theorem ct_lt {x x' z z' : 𝔐.N} (h : Ct E0 E1 x z) (h' : Ct E0 E1 x' z') (q : LexS M x' x) : LexS M (fst z') (fst z) ∨ (fst z' = fst z ∧ LexS M (snd z') (snd z)) := by
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := h; obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := h'
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  have dj {x : 𝔐.N} := @no01 _ _ _ _ _ _ l s0 lt x
  -- at the end of the first part of x' there is an element of E0
  have b0 (c : len (fst z') < len x') : ent x' (len (fst z')) ∈ E0 := by
    have p : 0 < len (snd z') := pos_iff_ne_zero.mpr fun e => by rw [b3, e, _root_.add_zero] at c; exact RCA0.irrefl _ c
    have := b5 0 p
    rw [_root_.add_zero] at this; rw [this.1]; exact this.2
  have no {i : 𝔐.N} (e : i = len (fst z')) (ik : i < k) (hi : i < len (fst z)) : False := by
    have := b0 (e ▸ ik.trans_le k2)
    rw [← e, k3 i ik, (a4 i hi).1] at this
    exact dj this (a4 i hi).2
  rcases lt_or_ge k (len (fst z)) with c | c
  · refine .inl ⟨k, c, not_lt.mp fun d => no rfl d (d.trans c), fun i hi => ?_, ?_⟩
    · have : i < len (fst z') := not_le.mp fun d => no rfl (d.trans_lt hi) ((d.trans_lt hi).trans c)
      rw [← (b4 i this).1, ← (a4 i (hi.trans c)).1, k3 i hi]
    · have kl : k ≤ len (fst z') := not_lt.mp fun d => no rfl d (d.trans c)
      rcases kl.eq_or_lt with e | d
      · exact .inl e
      · refine .inr ⟨d, ?_⟩
        rcases k4 with e | ⟨-, e⟩
        · exact absurd (d.trans_le (le_self_add.trans b3.ge)) (e ▸ RCA0.irrefl _)
        · rwa [(b4 k d).1, (a4 k c).1] at e
  · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp c
    have hj : j < len (snd z) := by rw [a3] at k1; exact (add_lt_add_iff_left _).mp k1
    have ll : len (fst z') = len (fst z) := by
      rcases lt_trichotomy (len (fst z')) (len (fst z)) with d | d | d
      · exact (no rfl (d.trans_le le_self_add) d).elim
      · exact d
      · exfalso
        have d' := d.trans_le (le_self_add.trans b3.ge)
        have x0 := (b4 _ d)
        rw [← x0.1] at x0
        have p : 0 < len (snd z) := _root_.zero_le.trans_lt hj
        have y0 := a5 0 p
        rw [_root_.add_zero] at y0; rw [← y0.1] at y0
        rcases (_root_.zero_le (a := j)).eq_or_lt with e | e
        · rw [← e, _root_.add_zero] at k4
          rcases k4 with f | ⟨-, f⟩
          · exact d'.ne f
          · exact l.irr _ (s0 _ y0.2) (l.tr _ _ _ (s0 _ y0.2) (s1 _ x0.2) (s0 _ y0.2) (lt _ _ y0.2 x0.2) f)
        · have := k3 _ (lt_add_of_pos_right _ e)
          rw [this] at x0; exact dj y0.2 x0.2
    refine .inr ⟨seq_ext b1 a1 ll fun i hi => ?_, j, hj, ?_, fun i hi => ?_, ?_⟩
    · have hi' := ll ▸ hi
      rw [← (b4 i hi).1, ← (a4 i hi').1, k3 i (hi'.trans_le le_self_add)]
    · rw [b3, ll] at k2; exact (add_le_add_iff_left _).mp k2
    · have hi' : i < len (snd z') := by rw [b3, ll] at k2; exact hi.trans_le ((add_le_add_iff_left _).mp k2)
      have e := k3 _ (add_lt_add_right hi (len (fst z)))
      rw [(a5 i (hi.trans hj)).1, ← ll, (b5 i hi').1] at e; exact e
    · rw [b3, ll] at k4
      rcases k4 with e | ⟨d, e⟩
      · exact .inl (add_left_cancel e)
      · have d := (add_lt_add_iff_left _).mp d
        refine .inr ⟨d, ?_⟩
        rw [(a5 j hj).1, ← ll, (b5 j d).1] at e; exact e
include h0 h1 cs
/-- **Names over a sum of two orders**: if the names over both parts are well-orders, so are the names over the sum. -/
theorem sum_wo (W0 : WO (Pw E0 M) (LexL M)) (W1 : WO (Pw E1 M) (LexL M)) : WO (Pw E M) (LexL M) := by
  have L := pw_lin l
  have L1 := pw_lin (l.sub h1 s1)
  refine ⟨L, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  have hl : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => LexS M (w 0) (w 1) := Fn0.lexS l.graph (.var 0) (.var 1)
  have fm : ∀ j i, i < j → LexS M (f.val j) (f.val i) := by
    refine indF (P := fun j => ∀ i, i < j → LexS M (f.val j) (f.val i)) (by rdd [hl.ap2, hf.app1]) (fun i hi => absurd hi (not_lt_zero i)) fun j ih i hi => ?_
    rcases (lt_succ _ _).mp hi with q | rfl
    · exact lexL.mp (L.tr _ _ _ (fd _) (fd _) (fd _) (fs j) (lexL.mpr (ih i q)))
    · exact lexL.mp (fs i)
  obtain ⟨z, hz, zs⟩ := fn_ch (R := fun n y => Ct E0 E1 (f.val n) y) (by rdd [(ct_sig h0 h1).ap2, hf.app1]) fun n => ct_ex l h0 s0 cs lt (fd n)
  have zp (n : 𝔐.N) := (zs n).pw l (fd n)
  have dr {i j : 𝔐.N} (h : i < j) := ct_lt l s0 s1 lt (zs i) (zs j) (fm j i h)
  by_cases H : ∀ n, ∃ n', n < n' ∧ LexS M (fst (z n')) (fst (z n))
  · obtain ⟨g, hg, -, gs⟩ := rec_fn (R := fun _ n n' => LexS M (fst (z n')) (fst (z n))) (by rdd [hl.ap2, hz.app1]) (P := fun y => y = y) (by rdd) (a := 0) rfl fun _ n _ => by
      obtain ⟨n', -, h⟩ := H n; exact ⟨n', rfl, h⟩
    exact wo_no W1 (g := fun n => fst (z (g n))) (by rdd [hz.app1, hg.app1]) (fun n => (zp _).1) fun n => lexL.mpr (gs n).2
  · push Not at H
    obtain ⟨a, ha⟩ := H
    have same (n : 𝔐.N) : fst (z (a + 1 + n)) = fst (z a) := by
      have c := (lt_succ_self a).trans_le (le_self_add (b := n))
      exact ((dr c).resolve_left (ha _ c)).1
    refine wo_no W0 (g := fun n => snd (z (a + 1 + n))) (by rdd [hz.app1]) (fun n => (zp _).2) fun n => lexL.mpr ?_
    have := dr (i := a + 1 + n) (j := a + 1 + (n + 1)) (add_lt_add_right (lt_succ_self n) _)
    rw [same, same] at this
    exact (this.resolve_left fun q => L1.irr _ (zp a).1 (lexL.mpr q)).2
end

/-- **One more greatest point.** -/
theorem top_wo {E E0 M : Set 𝔐.N} {t : 𝔐.N} (l : Lin E M) (h0 : E0 ∈ 𝔐.sets) (s0 : ∀ x, x ∈ E0 → x ∈ E) (ht : t ∈ E) (cs : ∀ x, x ∈ E → x ∈ E0 ∨ x = t) (lt : ∀ x, x ∈ E0 → Less M x t) (W : WO (Pw E0 M) (LexL M)) : WO (Pw E M) (LexL M) := by
  have h1 : {x : 𝔐.N | x = t} ∈ 𝔐.sets := set0 (by bdd)
  refine sum_wo l h0 h1 s0 (fun x h => h ▸ ht) cs (fun x y hx hy => hy ▸ lt x hx) W ⟨pw_lin (l.sub h1 fun x h => h ▸ ht), ?_⟩
  rintro ⟨F, f, fd, fs⟩
  refine nat_wo.nd (𝔐 := 𝔐) ?_
  obtain ⟨H, h, e⟩ := fn_fun (g := fun n => len (f.val n)) (by rdd [(val_fn f).app1])
  refine ⟨H, h, fun _ => trivial, fun n => ?_⟩
  rw [e, e]
  obtain ⟨k, k1, k2, k3, k4⟩ := lexL.mp (fs n)
  rcases k4 with q | ⟨q, r⟩
  · exact nlt.mpr (q ▸ k1)
  · have a : ent (f.val (n + 1)) k = t := (fd (n + 1)).2.1 k q
    have b : ent (f.val n) k = t := (fd n).2.1 k k1
    rw [a, b] at r; exact absurd r (l.irr t ht)

/-! ### ω^(ω·m) for one number m of the model -/

variable (𝔐) in
/-- The exponents ω·u + s with u < m. -/
def EM (m : 𝔐.N) : Set 𝔐.N := {p | p = pair (fst p) (snd p) ∧ fst p < m}
theorem em_mem (m : 𝔐.N) : EM 𝔐 m ∈ 𝔐.sets := set0 (by bdd [Fn0.fst, Fn0.snd])
theorem em_e2 {m x : 𝔐.N} (h : x ∈ EM 𝔐 m) : x ∈ E2 𝔐 := by rw [h.1]; exact e2_pair _ _
theorem em_pair {m a b : 𝔐.N} (h : a < m) : pair a b ∈ EM 𝔐 m := ⟨by rw [fst_pair, snd_pair], by rwa [fst_pair]⟩
theorem em_lin (m : 𝔐.N) : Lin (EM 𝔐 m) (L2 𝔐) := e2_lin.sub (em_mem m) fun _ h => em_e2 h
variable (𝔐) in
/-- **WO(ω^(ω·m)) in the model**, for one number m of the model. -/
def WOm (m : 𝔐.N) : Prop := WO (Pw (EM 𝔐 m) (L2 𝔐)) (LexL (L2 𝔐))

theorem wom_mono {m k : 𝔐.N} (h : m ≤ k) (W : WOm 𝔐 k) : WOm 𝔐 m :=
  wo_emb (em_lin m) (em_lin k) (g := fun x => x) (by rdd) (fun _ hx => ⟨hx.1, hx.2.trans_le h⟩) (fun _ _ _ _ q => q) W

/-- **Sums of the exponents.** -/
theorem wom_add {m k : 𝔐.N} (Wm : WOm 𝔐 m) (Wk : WOm 𝔐 k) : WOm 𝔐 (m + k) := by
  have l := em_lin (𝔐 := 𝔐) (m + k)
  have h1 : {p : 𝔐.N | p = pair (fst p) (snd p) ∧ (fst p < m + k ∧ m ≤ fst p)} ∈ 𝔐.sets := set0 (by bdd [Fn0.fst, Fn0.snd])
  refine sum_wo l (em_mem m) h1 (fun x h => ⟨h.1, h.2.trans_le le_self_add⟩) (fun x h => ⟨h.1, h.2.1⟩) (fun x h => ?_) (fun x y hx hy => l2.mpr (.inl (hx.2.trans_le hy.2.2))) Wm ?_
  · rcases lt_or_ge (fst x) m with q | q
    exacts [.inl ⟨h.1, q⟩, .inr ⟨h.1, h.2, q⟩]
  · refine wo_emb (l.sub h1 fun x h => ⟨h.1, h.2.1⟩) (em_lin k) (g := fun x => pair (sb (fst x) m) (snd x)) (by rdd [fn_sb.app2]) (fun x h => em_pair ?_) (fun x y hx hy q => ?_) Wk
    · obtain ⟨-, a, b⟩ := h
      obtain ⟨c, hc⟩ := le_iff_exists_add.mp b
      rw [hc] at a ⊢; rw [sb_left]; exact (add_lt_add_iff_left _).mp a
    · obtain ⟨c, hc⟩ := le_iff_exists_add.mp hx.2.2; obtain ⟨d, hd⟩ := le_iff_exists_add.mp hy.2.2
      have q := l2.mp q
      rw [hc, hd] at q ⊢; rw [sb_left, sb_left]
      exact l2_pair.mpr (q.imp (add_lt_add_iff_left _).mp fun h => ⟨add_left_cancel h.1, h.2⟩)

theorem wom_zero : WOm 𝔐 0 := by
  refine ⟨pw_lin (em_lin 0), ?_⟩
  rintro ⟨F, f, fd, fs⟩
  obtain ⟨k, k1, -⟩ := lexL.mp (fs 0)
  exact not_lt_zero _ ((fd 0).2.1 k k1).2

theorem wom_mul {m : 𝔐.N} (W : WOm 𝔐 m) (k : ℕ) : WOm 𝔐 (m * (k : 𝔐.N)) := by
  induction k with
  | zero => rw [Nat.cast_zero, RCA0.mul_zero]; exact wom_zero
  | succ k ih => rw [Nat.cast_succ, mul_add, mul_one]; exact wom_add ih W

theorem wom_one : WOm 𝔐 1 ↔ WOo 𝔐 := by
  have l := nlt_lin (𝔐 := 𝔐)
  constructor
  · exact wo_emb l (em_lin 1) (g := fun x => pair 0 x) (by rdd) (fun _ _ => em_pair zero_lt_one') fun x y _ _ q => l2_pair.mpr (.inr ⟨rfl, nlt.mp q⟩)
  · refine wo_emb (em_lin 1) l (g := fun x => snd x) (by rdd) (fun _ _ => trivial) fun x y hx hy q => ?_
    rcases l2.mp q with h | h
    · rw [lt_one hx.2, lt_one hy.2] at h; exact absurd h (RCA0.irrefl _)
    · exact nlt.mpr h.2

/-- **For standard m ≠ 0 this is WO(ω^ω).** -/
theorem wom_std {m : ℕ} (hm : m ≠ 0) : WOm 𝔐 (m : 𝔐.N) ↔ WOo 𝔐 := by
  refine ⟨fun W => wom_one.mp (wom_mono ?_ W), fun W => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [Nat.cast_succ]; exact le_add_self
  · have := wom_mul (wom_one.mpr W) m
    rwa [one_mul] at this

/-- **For all m together it is WO(ω^(ω²)).** -/
theorem wom_all : (∀ m, WOm 𝔐 m) ↔ WOq 𝔐 := by
  constructor
  · refine fun W => ⟨pw_lin e2_lin, ?_⟩
    rintro ⟨F, f, fd, fs⟩
    have L := pw_lin (e2_lin (𝔐 := 𝔐))
    have hf := val_fn f
    have hl : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => LexS (L2 𝔐) (w 0) (w 1) := Fn0.lexS (e2_lin (𝔐 := 𝔐)).graph (.var 0) (.var 1)
    -- the first places are bounded by the first one
    have dn : ∀ n, n = 0 ∨ LexS (L2 𝔐) (f.val n) (f.val 0) := by
      refine induction _ (Sig0.sig1 (by rdd [hl.ap2, hf.app1])) (.inl rfl) fun n ih => .inr ?_
      rcases ih with rfl | ih
      · exact lexL.mp (fs 0)
      · exact lexL.mp (L.tr _ _ _ (fd _) (fd _) (fd _) (fs n) (lexL.mpr ih))
    refine (W (fst (ent (f.val 0) 0) + 1)).nd ⟨F, f, fun n => ⟨(fd n).1, fun i hi => ⟨e2 ((fd n).2.1 i hi), (lt_succ_le _ _).mpr ?_⟩, (fd n).2.2⟩, fs⟩
    have p : 0 < len (f.val n) := _root_.zero_le.trans_lt hi
    refine (fst_anti (fd n) hi _root_.zero_le).trans ?_
    rcases dn n with rfl | ⟨k, k1, k2, k3, k4⟩
    · exact le_rfl
    · rcases (_root_.zero_le (a := k)).eq_or_lt with rfl | k0
      · rcases k4 with e | ⟨-, e⟩
        · exact absurd p (e ▸ RCA0.irrefl _)
        · rcases l2.mp e with e | e
          exacts [e.le, e.1.le]
      · rw [k3 0 k0]
  · exact fun W m => wo_emb (em_lin m) e2_lin (g := fun x => x) (by rdd) (fun _ h => em_e2 h) (fun _ _ _ _ q => q) W

end LogicUnity.CrossRepo.WeakBase.Ret
