import LogicUnity.CrossRepo.RoadWeakBaseRetBox
import LogicUnity.CrossRepo.RoadWeakBaseRetLow

/-!
# WEAK BASE: the restriction theorem for the closed sets of names with sums and marks, for each number of points

In every model of RCA₀, for the level of the closed sets of names with order, sums and marks (`ResC`, module `RoadWeakBaseRetNam`):

* **`retC_iff`**: for each number m ≥ 1 of the model the restriction theorem for m points holds iff the names over the exponents ω·u + s, u < m, are a well-order (`WOc 𝔐 m`).
* **`retC_std`**: for standard m ≥ 1 it holds iff the names over ω are a well-order (`WOcs`).
* **`retC_all`**: for all m ≥ 1 together it holds iff the names over the exponents ω·u + s, u any number, are a well-order (`WOcq`).

"Well-order" means: linear, and no sequence of the model descends.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **The restriction theorem for m points gives WO(N(ω·m))**, m ≥ 1. -/
theorem resC_low {m : 𝔐.N} (m0 : 0 < m) (R : ResC 𝔐 m) : WOc 𝔐 m := by
  have lp := pm_lin (𝔐 := 𝔐) m
  refine wo_emb (td_lin (em_lin m)) lp fn_cv (fun _ h => cv_mem m0 h) (fun _ _ h h' q => cv_lt h h' q) ⟨pw_lin lp, ?_⟩
  rintro ⟨F, f, fd, fs⟩
  have hf := val_fn f
  have fm := Ref.desc lp hf fd fun n => lexL.mp (fs n)
  obtain ⟨z, hz, zs⟩ := fn_ch (R := fun n y => PrtC m (f.val n) y) (by rdd [(prtC_sig m).ap2, hf.app1]) fun n => prtC_ex m0 (fd n)
  exact lowC_core m0 R (κ := fun n => snd (z n)) (by rdd [hz.app1]) (fun n => prtC_can m0 (fd n) (zs n)) fun i j q => prtC_lt m0 (fd i) (fd j) (zs i) (zs j) (fm j i q)

/-- **The restriction theorem at the level of the closed sets, for one number m ≥ 1 of points of the model, is WO(N(ω·m))**, in every model of RCA₀. -/
theorem retC_iff {m : 𝔐.N} (m0 : 0 < m) : ResC 𝔐 m ↔ WOc 𝔐 m := ⟨resC_low m0, resC_up m0⟩

/-! ### Standard m, and all m -/

variable (𝔐) in
/-- **WO(N(ω)) in the model**: the names with sums and marks over the numbers are a well-order. -/
def WOcs : Prop := WO (NmD (Set.univ : Set 𝔐.N) (NLt 𝔐)) (NmL (NLt 𝔐))
variable (𝔐) in
/-- **WO(N(ω²)) in the model.** -/
def WOcq : Prop := WO (NmD (E2 𝔐) (L2 𝔐)) (NmL (L2 𝔐))

theorem td_sub {D D' : Set 𝔐.N} (s : ∀ x, x ∈ D → x ∈ D') {t : 𝔐.N} (h : t ∈ TD D) : t ∈ TD D' := ⟨h.1, h.2.1.imp id fun ⟨x, h1, h2, h3⟩ => ⟨x, h1, h2, s x h3⟩, h.2.2⟩
theorem woc_mono {m k : 𝔐.N} (h : m ≤ k) (W : WOc 𝔐 k) : WOc 𝔐 m :=
  wo_emb (td_lin (em_lin m)) (td_lin (em_lin k)) (g := fun x => x) (by rdd) (fun _ hx => td_sub (D' := EM 𝔐 k) (fun _ hx => ⟨hx.1, hx.2.trans_le h⟩) hx) (fun _ _ _ _ q => q) W

/-- A term with another seed. -/
theorem td_seed {D' : Set 𝔐.N} {t s : 𝔐.N} (hs : s ∈ D') (h : snd t ∈ Pw Set.univ (NLt 𝔐)) : pair (s + 1) (snd t) ∈ TD D' :=
  ⟨by rw [fst_pair, snd_pair], .inr ⟨s, by rw [fst_pair]; exact lt_succ_self _, fst_pair _ _, hs⟩, by rwa [snd_pair]⟩

/-- **An increasing change of the seeds gives an increasing change of the terms.** -/
theorem woc_emb {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (gd : ∀ x, x ∈ D → g x ∈ D') (gm : ∀ x y, x ∈ D → y ∈ D → Less L x y → Less L' (g x) (g y))
    (W : WO (NmD D' L') (NmL L')) : WO (NmD D L) (NmL L) := by
  classical
  let G (t : 𝔐.N) : 𝔐.N := if fst t = 0 then t else pair (g (sb (fst t) 1) + 1) (snd t)
  have G0 {t : 𝔐.N} (h : fst t = 0) : G t = t := if_pos h
  have G1 {t s : 𝔐.N} (h : fst t = s + 1) : G t = pair (g s + 1) (snd t) := by
    have e : sb (fst t) 1 = s := sb_of (h.trans (add_comm _ _))
    simp only [G]; rw [if_neg (h ▸ succ_ne_zero s), e]
  refine wo_emb (td_lin l) (td_lin l') (g := G) (by simp only [G]; rdd [hg.app1, fn_sb.app2]) (fun t h => ?_) (fun t t' h h' q => ?_) W
  · rcases h.2.1 with e | ⟨s, -, e, hs⟩
    · rw [G0 e]; exact ⟨h.1, .inl e, h.2.2⟩
    · rw [G1 e]; exact td_seed (gd s hs) h.2.2
  · rcases h.2.1 with e | ⟨s, -, e, hs⟩ <;> rcases h'.2.1 with e' | ⟨s', -, e', hs'⟩
    · rw [G0 e, G0 e']
      rcases tl_iff.mp q with q | q
      · rw [e'] at q; exact absurd q (olt_zero _)
      · exact tl_iff.mpr (.inr q)
    · rw [G0 e, G1 e']; exact tl_iff.mpr (.inl (by rw [e, fst_pair]; exact zero_olt _))
    · rcases tl_iff.mp q with q | q
      · rw [e'] at q; exact absurd q (olt_zero _)
      · exact absurd (e.symm.trans (q.1.trans e')) (succ_ne_zero _)
    · rw [G1 e, G1 e']
      rcases tl_iff.mp q with q | q
      · rw [e, e'] at q
        exact tl_iff.mpr (.inl (by rw [fst_pair, fst_pair]; exact olt_succ.mpr (gm s s' hs hs' (olt_succ.mp q))))
      · obtain rfl : s = s' := succ_inj _ _ (e.symm.trans (q.1.trans e'))
        exact tl_iff.mpr (.inr (by rw [fst_pair, fst_pair, snd_pair, snd_pair]; exact ⟨rfl, q.2⟩))

/-- **Sums of the exponents.** -/
theorem woc_add {m k : 𝔐.N} (Wm : WOc 𝔐 m) (Wk : WOc 𝔐 k) : WOc 𝔐 (m + k) := by
  have l := em_lin (𝔐 := 𝔐) (m + k)
  have lT := td_lin l
  have h1 : {p : 𝔐.N | p = pair (fst p) (snd p) ∧ (fst p < m + k ∧ m ≤ fst p)} ∈ 𝔐.sets := set0 (by bdd [Fn0.fst, Fn0.snd])
  have l1 : Lin {p : 𝔐.N | p = pair (fst p) (snd p) ∧ (fst p < m + k ∧ m ≤ fst p)} (L2 𝔐) := l.sub h1 fun x h => ⟨h.1, h.2.1⟩
  -- the terms with a seed from m on
  let E1 : Set 𝔐.N := {t | t ∈ TD {p : 𝔐.N | p = pair (fst p) (snd p) ∧ (fst p < m + k ∧ m ≤ fst p)} ∧ ¬ fst t = 0}
  have hE : E1 ∈ 𝔐.sets := set0 (by bdd [Fn0.memF (td_lin l1).dom, Fn0.fst])
  refine sum_wo lT (td_lin (em_lin m)).dom hE (fun x h => td_sub (D' := EM 𝔐 (m + k)) (fun _ h => ⟨h.1, h.2.trans_le le_self_add⟩) h) (fun x h => td_sub (D' := EM 𝔐 (m + k)) (fun _ h => ⟨h.1, h.2.1⟩) h.1) (fun x h => ?_) (fun x y hx hy => ?_) Wm ?_
  · rcases h.2.1 with e | ⟨s, s1, e, hs⟩
    · exact .inl ⟨h.1, .inl e, h.2.2⟩
    · rcases lt_or_ge (fst s) m with q | q
      · exact .inl ⟨h.1, .inr ⟨s, s1, e, hs.1, q⟩, h.2.2⟩
      · exact .inr ⟨⟨h.1, .inr ⟨s, s1, e, hs.1, hs.2, q⟩, h.2.2⟩, e ▸ succ_ne_zero s⟩
  · obtain ⟨y1, y2⟩ := hy
    obtain ⟨s, -, e, hs⟩ := y1.2.1.resolve_left y2
    refine tl_iff.mpr (.inl ?_)
    rw [e]
    rcases hx.2.1 with e' | ⟨s', -, e', hs'⟩ <;> rw [e']
    · exact zero_olt _
    · exact olt_succ.mpr (l2.mpr (.inl (hs'.2.trans_le hs.2.2)))
  · refine wo_emb (lT.sub hE fun x h => td_sub (D' := EM 𝔐 (m + k)) (fun _ h => ⟨h.1, h.2.1⟩) h.1) (td_lin l1) (g := fun x => x) (by rdd) (fun _ h => h.1) (fun _ _ _ _ q => q) ?_
    refine woc_emb l1 (em_lin k) (g := fun x => pair (sb (fst x) m) (snd x)) (by rdd [fn_sb.app2]) (fun x h => em_pair ?_) (fun x y hx hy q => ?_) Wk
    · obtain ⟨-, a, b⟩ := h
      obtain ⟨c, hc⟩ := le_iff_exists_add.mp b
      rw [hc] at a ⊢; rw [sb_left]; exact (add_lt_add_iff_left _).mp a
    · obtain ⟨c, hc⟩ := le_iff_exists_add.mp hx.2.2; obtain ⟨d, hd⟩ := le_iff_exists_add.mp hy.2.2
      have q := l2.mp q
      rw [hc, hd] at q ⊢; rw [sb_left, sb_left]
      exact l2_pair.mpr (q.imp (add_lt_add_iff_left _).mp fun h => ⟨add_left_cancel h.1, h.2⟩)

theorem woc_one : WOc 𝔐 1 ↔ WOcs 𝔐 := by
  have l := nlt_lin (𝔐 := 𝔐)
  constructor
  · exact woc_emb l (em_lin 1) (g := fun x => pair 0 x) (by rdd) (fun _ _ => em_pair zero_lt_one') fun x y _ _ q => l2_pair.mpr (.inr ⟨rfl, nlt.mp q⟩)
  · refine woc_emb (em_lin 1) l (g := fun x => snd x) (by rdd) (fun _ _ => trivial) fun x y hx hy q => ?_
    rcases l2.mp q with h | h
    · rw [lt_one hx.2, lt_one hy.2] at h; exact absurd h (RCA0.irrefl _)
    · exact nlt.mpr h.2

/-- **For standard m ≠ 0 this is WO(N(ω)).** -/
theorem woc_std {m : ℕ} (hm : m ≠ 0) : WOc 𝔐 (m : 𝔐.N) ↔ WOcs 𝔐 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  refine ⟨fun W => woc_one.mp (woc_mono ?_ W), fun W => ?_⟩
  · rw [Nat.cast_succ]; exact le_add_self
  · clear hm
    induction k with
    | zero => rw [Nat.cast_succ, Nat.cast_zero, _root_.zero_add]; exact woc_one.mpr W
    | succ k ih => rw [Nat.cast_succ]; exact woc_add ih (woc_one.mpr W)

/-- **For all m together it is WO(N(ω²)).** -/
theorem woc_all : (∀ m, 0 < m → WOc 𝔐 m) ↔ WOcq 𝔐 := by
  have L := td_lin (e2_lin (𝔐 := 𝔐))
  constructor
  · refine fun W => ⟨names_lin e2_lin, ?_⟩
    rintro ⟨F, f, fd, fs⟩
    have fm := Ref.desc L (val_fn f) fd fun n => lexL.mp (fs n)
    -- the seeds are bounded by the first one of the first name
    let t0 := ent (f.val 0) 0
    have p0 : 0 < len (f.val 0) := by obtain ⟨k, k1, -⟩ := lexL.mp (fs 0); exact _root_.zero_le.trans_lt k1
    have ht0 : t0 ∈ TD (E2 𝔐) := (fd 0).2.1 0 p0
    have le (n i : 𝔐.N) (hi : i < len (f.val n)) : ¬ Less (TL (L2 𝔐)) t0 (ent (f.val n) i) := by
      have p : 0 < len (f.val n) := _root_.zero_le.trans_lt hi
      have h0 : ¬ Less (TL (L2 𝔐)) t0 (ent (f.val n) 0) := by
        rcases (_root_.zero_le (a := n)).eq_or_lt with rfl | n0
        · exact L.irr _ ht0
        · obtain ⟨k, k1, k2, k3, k4⟩ := fm n 0 n0
          rcases (_root_.zero_le (a := k)).eq_or_lt with rfl | k0
          · have k4 := (k4.resolve_left p.ne).2
            exact fun q => L.irr _ ht0 (L.tr _ _ _ ht0 ((fd n).2.1 0 p) ht0 q k4)
          · rw [k3 0 k0]; exact L.irr _ ht0
      rcases (_root_.zero_le (a := i)).eq_or_lt with rfl | i0
      · exact h0
      · intro q
        have h2 := (fd n).2.2 i hi 0 i0
        have a := (fd n).2.1 i hi; have b := (fd n).2.1 0 p
        rcases L.tot _ _ a b with r | r | r
        · exact h0 (L.tr _ _ _ ht0 a b q r)
        · exact h0 (r ▸ q)
        · exact h2 r
    refine (W (fst (sb (fst t0) 1) + 1) (pos_iff_ne_zero.mpr (succ_ne_zero _))).nd ⟨F, f, fun n => ⟨(fd n).1, fun i hi => ?_, (fd n).2.2⟩, fs⟩
    have a := (fd n).2.1 i hi
    refine ⟨a.1, a.2.1.imp id fun ⟨s, s1, e, hs⟩ => ⟨s, s1, e, e2 hs, (lt_succ_le _ _).mpr (not_lt.mp fun q => le n i hi (tl_iff.mpr (.inl ?_)))⟩, a.2.2⟩
    rw [e]
    rcases ht0.2.1 with z | ⟨s', -, z, -⟩ <;> rw [z]
    · exact zero_olt _
    · rw [show sb (fst t0) 1 = s' from sb_of (z.trans (add_comm _ _))] at q
      exact olt_succ.mpr (l2.mpr (.inl q))
  · exact fun W m _ => wo_emb (td_lin (em_lin m)) L (g := fun x => x) (by rdd) (fun _ h => td_sub (fun _ h => em_e2 h) h) (fun _ _ _ _ q => q) W

/-- **For standard m ≥ 1 the restriction theorem at the level of the closed sets is WO(N(ω))**, in every model of RCA₀. -/
theorem retC_std {m : ℕ} (hm : m ≠ 0) : ResC 𝔐 (m : 𝔐.N) ↔ WOcs 𝔐 := by
  refine (retC_iff ?_).trans (woc_std hm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Nat.cast_succ]; exact pos_iff_ne_zero.mpr (succ_ne_zero _)

/-- **For all m ≥ 1 together it is WO(N(ω²))**, in every model of RCA₀. -/
theorem retC_all : (∀ m, 0 < m → ResC 𝔐 m) ↔ WOcq 𝔐 := (forall_congr' fun _ => imp_congr_right fun m0 => retC_iff m0).trans woc_all

end LogicUnity.CrossRepo.WeakBase.Ret
