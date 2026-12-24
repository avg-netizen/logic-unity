import LogicUnity.CrossRepo.RoadWeakBaseRetCse

/-!
# WEAK BASE: the names with sums and marks as an order ω^Y

In every model of RCA₀, for a linear order X = (D, L); no well-order is used.

* **`nm_eq`**: N(X) *is* ω^Y, for Y = the lexicographic product of 1 + X (`OD D`, `OL L`) and ω^ω, the first factor more important. So Y is ω^ω·(1 + X). This is an equality of sets of numbers.
* Isomorphisms as functions of the model: `iso_mk`, from an increasing function onto; `Iso.symm`; `Iso.wo`: well-orders are carried over; **`pw_iso`**: from X ≅ X′ to ω^X ≅ ω^X′; `prd_iso`: the first factor of a product.
* **`nm_shift`**: if 1 + X ≅ X, then N(X) ≅ ω^(ω^ω·X).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Nty
open LogicUnity.CrossRepo.WeakBase Res Rea Ret Clr
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Isomorphisms -/

theorem prl {L M : Set 𝔐.N} {p q : 𝔐.N} : Less (PrL L M) p q ↔ Less L (fst p) (fst q) ∨ fst p = fst q ∧ Less M (snd p) (snd q) := mem_relSet
theorem prl_pair {L M : Set 𝔐.N} {a b c d : 𝔐.N} : Less (PrL L M) (pair a b) (pair c d) ↔ Less L a c ∨ a = c ∧ Less M b d := by rw [prl, fst_pair, fst_pair, snd_pair, snd_pair]
theorem prd_pair {D E : Set 𝔐.N} {a b : 𝔐.N} (ha : a ∈ D) (hb : b ∈ E) : pair a b ∈ PrD D E := ⟨by rw [fst_pair, snd_pair], by rwa [fst_pair], by rwa [snd_pair]⟩
theorem prd_lin {D L E M : Set 𝔐.N} (l : Lin D L) (l' : Lin E M) : Lin (PrD D E) (PrL L M) where
  dom := set0 (by bdd [Fn0.fst, Fn0.snd, Fn0.memF l.dom, Fn0.memF l'.dom])
  graph := relSet_mem (by bdd [Fn0.less l.graph, Fn0.less l'.graph, Fn0.fst, Fn0.snd])
  irr x h := by rw [prl]; rintro (q | q); exacts [l.irr _ h.2.1 q, l'.irr _ h.2.2 q.2]
  tr x y z hx hy hz a b := by
    rw [prl] at a b ⊢
    rcases a with a | ⟨a, a'⟩ <;> rcases b with b | ⟨b, b'⟩
    · exact .inl (l.tr _ _ _ hx.2.1 hy.2.1 hz.2.1 a b)
    · exact .inl (b ▸ a)
    · exact .inl (a ▸ b)
    · exact .inr ⟨a.trans b, l'.tr _ _ _ hx.2.2 hy.2.2 hz.2.2 a' b'⟩
  tot x y hx hy := by
    rw [prl, prl]
    rcases l.tot _ _ hx.2.1 hy.2.1 with a | a | a
    · exact .inl (.inl a)
    · rcases l'.tot _ _ hx.2.2 hy.2.2 with b | b | b
      · exact .inl (.inr ⟨a, b⟩)
      · exact .inr (.inl (by rw [hx.1, hy.1, a, b]))
      · exact .inr (.inr (.inr ⟨a.symm, b⟩))
    · exact .inr (.inr (.inl a))

/-- An increasing function of the model onto E is an isomorphism. -/
theorem iso_mk {D L E M : Set 𝔐.N} (l : Lin D L) (l' : Lin E M) {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (gd : ∀ x, x ∈ D → g x ∈ E) (gs : ∀ y, y ∈ E → ∃ x, x ∈ D ∧ g x = y)
    (gm : ∀ x y, x ∈ D → y ∈ D → Less L x y → Less M (g x) (g y)) : ∃ F, Iso D L E M F := by
  obtain ⟨F, f, e⟩ := fn_fun hg
  refine ⟨F, f, fun x h => by rw [e]; exact gd x h, fun y h => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨x, a, b⟩ := gs y h; exact ⟨x, a, (e x).trans b⟩
  · rw [e, e]
    refine ⟨gm x y hx hy, fun q => ?_⟩
    rcases l.tot x y hx hy with a | a | a
    · exact a
    · exact absurd (a ▸ q) (l'.irr _ (gd y hy))
    · exact absurd (l'.tr _ _ _ (gd x hx) (gd y hy) (gd x hx) q (gm y x hy hx a)) (l'.irr _ (gd x hx))

/-- The function of an isomorphism, with its properties. -/
theorem iso_fn {D L E M F : Set 𝔐.N} (h : Iso D L E M F) : ∃ g : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => g (v 0)) ∧ (∀ x, x ∈ D → g x ∈ E) ∧ (∀ y, y ∈ E → ∃ x, x ∈ D ∧ g x = y) ∧ ∀ x, x ∈ D → ∀ y, y ∈ D → (Less L x y ↔ Less M (g x) (g y)) :=
  let ⟨f, h⟩ := h; ⟨f.val, val_fn f, h⟩

theorem Iso.trans {D L E M D' L' F G : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') (h : Iso D L E M F) (k : Iso E M D' L' G) : ∃ H, Iso D L D' L' H := by
  obtain ⟨g, hg, a, b, c⟩ := iso_fn h
  obtain ⟨g', hg', a', b', c'⟩ := iso_fn k
  refine iso_mk l l' (g := fun x => g' (g x)) (by rdd [hg'.app1, hg.app1]) (fun x h => a' _ (a x h)) (fun y h => ?_) fun x y hx hy q => (c' _ (a x hx) _ (a y hy)).mp ((c x hx y hy).mp q)
  obtain ⟨z, hz, rfl⟩ := b' y h
  obtain ⟨x, hx, rfl⟩ := b z hz
  exact ⟨x, hx, rfl⟩

/-- **The inverse is a function of the model, too.** -/
theorem Iso.symm {D L E M F : Set 𝔐.N} (l : Lin D L) (l' : Lin E M) (h : Iso D L E M F) : ∃ G, Iso E M D L G := by
  obtain ⟨f, a, b, c⟩ := h
  have hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ¬ v 0 ∈ E ∨ (v 1 ∈ D ∧ f.val (v 1) = v 0) := by bdd [Fn0.memF l.dom, Fn0.memF l'.dom, IsFun.graph f]
  obtain ⟨g, hg, e⟩ := fn_ch (R := fun y x => ¬ y ∈ E ∨ (x ∈ D ∧ f.val x = y)) hR fun y => by
    by_cases h : y ∈ E
    · obtain ⟨x, h⟩ := b y h; exact ⟨x, .inr h⟩
    · exact ⟨0, .inl h⟩
  have e {y} (h : y ∈ E) := (e y).resolve_left (not_not.mpr h)
  refine iso_mk l' l hg (fun y h => (e h).1) (fun x h => ⟨f.val x, a x h, ?_⟩) fun x y hx hy q => ?_
  · obtain ⟨p, q⟩ := e (a x h)
    rcases l.tot _ _ p h with r | r | r
    · have r := (c _ p _ h).mp r; rw [q] at r; exact absurd r (l'.irr _ (a x h))
    · exact r
    · have r := (c _ h _ p).mp r; rw [q] at r; exact absurd r (l'.irr _ (a x h))
  · exact (c _ (e hx).1 _ (e hy).1).mpr (by rw [(e hx).2, (e hy).2]; exact q)

/-- Well-orders are carried back along an isomorphism. -/
theorem Iso.wo {D L E M F : Set 𝔐.N} (l : Lin D L) (h : Iso D L E M F) (w : WO E M) : WO D L := by
  refine ⟨l, ?_⟩
  rintro ⟨S, s, d, k⟩
  obtain ⟨g, hg, a, -, c⟩ := iso_fn h
  have hs := val_fn s
  exact wo_no w (g := fun n => g (s.val n)) (by rdd [hg.app1, hs.app1]) (fun n => a _ (d n)) fun n => (c _ (d _) _ (d n)).mp (k n)
theorem wo_iso {D L E M F : Set 𝔐.N} (l : Lin D L) (l' : Lin E M) (h : Iso D L E M F) : WO D L ↔ WO E M :=
  ⟨fun w => let ⟨_, k⟩ := Iso.symm l l' h; Iso.wo l' k w, Iso.wo l h⟩

/-- **ω^X ≅ ω^X′ for X ≅ X′.** -/
theorem pw_iso {D L E M F : Set 𝔐.N} (l : Lin D L) (l' : Lin E M) (h : Iso D L E M F) : ∃ G, Iso (Pw D L) (LexL L) (Pw E M) (LexL M) G := by
  -- a function r in the opposite direction, with f (r y) = y
  obtain ⟨f, fa, fb, fc⟩ := h
  have hR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => ¬ v 0 ∈ E ∨ (v 1 ∈ D ∧ f.val (v 1) = v 0) := by bdd [Fn0.memF l.dom, Fn0.memF l'.dom, IsFun.graph f]
  obtain ⟨r, hr, e⟩ := fn_ch (R := fun y x => ¬ y ∈ E ∨ (x ∈ D ∧ f.val x = y)) hR fun y => by
    by_cases h : y ∈ E
    · obtain ⟨x, h⟩ := fb y h; exact ⟨x, .inr h⟩
    · exact ⟨0, .inl h⟩
  have e {y} (h : y ∈ E) := (e y).resolve_left (not_not.mpr h)
  have hf := val_fn f
  let h (x : 𝔐.N) : 𝔐.N := mkS (len x) fun i => f.val (ent x i)
  have hh : Fn fun v : Fin 1 → 𝔐.N => h (v 0) := Fn.mkS (B := fun v : Fin 1 → 𝔐.N => len (v 0)) (g := fun v i => f.val (ent (v 0) i)) (by rdd) (by rdd [hf.app1])
  have hs (x : 𝔐.N) := mkS_spec (g := fun i => f.val (ent x i)) (by rdd [hf.app1]) (len x)
  have he (x i : 𝔐.N) (hi : i < len x) : ent (h x) i = f.val (ent x i) := (hs x).2.2 i hi
  have hl (x : 𝔐.N) : len (h x) = len x := (hs x).2.1
  refine iso_mk (pw_lin l) (pw_lin l') hh (fun x hx => ⟨(hs x).1, fun i hi => ?_, fun i hi j hj q => ?_⟩) (fun y hy => ?_) fun x y hx hy q => lexL.mpr ?_
  · have hi := hl x ▸ hi
    rw [he x i hi]; exact fa _ (hx.2.1 i hi)
  · have hi := hl x ▸ hi
    rw [he x i hi, he x j (hj.trans hi)] at q
    exact hx.2.2 i hi j hj ((fc _ (hx.2.1 j (hj.trans hi)) _ (hx.2.1 i hi)).mpr q)
  · obtain ⟨x1, x2, x3⟩ := mkS_spec (g := fun i => r (ent y i)) (by rdd [hr.app1]) (len y)
    generalize mkS (len y) (fun i => r (ent y i)) = x at x1 x2 x3
    refine ⟨x, ⟨x1, fun i hi => ?_, fun i hi j hj q => ?_⟩, seq_ext (hs x).1 hy.1 ((hl x).trans x2) fun i hi => ?_⟩
    · have hi := x2 ▸ hi
      rw [x3 i hi]; exact (e (hy.2.1 i hi)).1
    · have hi := x2 ▸ hi
      have q1 := e (hy.2.1 i hi); have q2 := e (hy.2.1 j (hj.trans hi))
      rw [x3 i hi, x3 j (hj.trans hi), fc _ q2.1 _ q1.1, q1.2, q2.2] at q
      exact hy.2.2 i hi j hj q
    · have hi := hl x ▸ hi
      rw [he x i hi, x3 i (x2 ▸ hi)]; exact (e (hy.2.1 i (x2 ▸ hi))).2
  · obtain ⟨k, k1, k2, k3, k4⟩ := lexL.mp q
    refine ⟨k, (hl y).symm ▸ k1, (hl x).symm ▸ k2, fun i hi => ?_, ?_⟩
    · rw [he _ i (hi.trans_le k2), he _ i (hi.trans k1), k3 i hi]
    · rcases k4 with e | ⟨a, b⟩
      · exact .inl (e.trans (hl _).symm)
      · refine .inr ⟨(hl x).symm ▸ a, ?_⟩
        rw [he _ k a, he _ k k1]; exact (fc _ (hx.2.1 k a) _ (hy.2.1 k k1)).mp b

/-- The first factor of a product. -/
theorem prd_iso {D L D' L' E M F : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') (k : Lin E M) (h : Iso D L D' L' F) : ∃ G, Iso (PrD D E) (PrL L M) (PrD D' E) (PrL L' M) G := by
  obtain ⟨g, hg, a, b, c⟩ := iso_fn h
  refine iso_mk (prd_lin l k) (prd_lin l' k) (g := fun p => pair (g (fst p)) (snd p)) (by rdd [hg.app1]) (fun p h => prd_pair (a _ h.2.1) h.2.2) (fun q h => ?_) fun p q hp hq r => ?_
  · obtain ⟨x, hx, e⟩ := b _ h.2.1
    exact ⟨pair x (snd q), prd_pair hx h.2.2, by rw [fst_pair, snd_pair, e]; exact h.1.symm⟩
  · rw [prl_pair]
    exact (prl.mp r).imp (c _ hp.2.1 _ hq.2.1).mp fun r => ⟨by rw [r.1], r.2⟩

/-! ### The names -/

/-- 1 + X: 0, and x + 1 for x in X. -/
def OD (D : Set 𝔐.N) : Set 𝔐.N := {a | ODom D a}
def OL (L : Set 𝔐.N) : Set 𝔐.N := relSet (OLt L)
theorem ol {L : Set 𝔐.N} {a b : 𝔐.N} : Less (OL L) a b ↔ OLt L a b := mem_relSet
theorem od_succ {D : Set 𝔐.N} {x : 𝔐.N} (h : x ∈ D) : x + 1 ∈ OD D := .inr ⟨x, lt_succ_self x, rfl, h⟩
theorem od_lin {D L : Set 𝔐.N} (l : Lin D L) : Lin (OD D) (OL L) where
  dom := set0 (by unfold ODom; bdd [Fn0.memF l.dom])
  graph := relSet_mem (by unfold OLt; bdd [Fn0.less l.graph])
  irr x h := by
    rw [ol]
    rcases h with rfl | ⟨a, -, rfl, h⟩
    · exact olt_zero 0
    · rw [olt_succ]; exact l.irr a h
  tr x y z hx hy hz p q := by
    rw [ol] at p q ⊢
    rcases hz with rfl | ⟨c, -, rfl, hc⟩
    · exact absurd q (olt_zero _)
    rcases hy with rfl | ⟨b, -, rfl, hb⟩
    · exact absurd p (olt_zero _)
    rcases hx with rfl | ⟨a, -, rfl, ha⟩
    · exact zero_olt _
    · rw [olt_succ] at p q ⊢; exact l.tr _ _ _ ha hb hc p q
  tot x y hx hy := by
    rw [ol, ol]
    rcases hx with rfl | ⟨a, -, rfl, ha⟩ <;> rcases hy with rfl | ⟨b, -, rfl, hb⟩
    · exact .inr (.inl rfl)
    · exact .inl (zero_olt _)
    · exact .inr (.inr (zero_olt _))
    · rw [olt_succ, olt_succ]
      exact (l.tot a b ha hb).imp id (.imp (fun e => by rw [e]) id)

variable (𝔐) in
/-- ω^ω: the nonincreasing lists of numbers. -/
abbrev WD : Set 𝔐.N := Pw Set.univ (NLt 𝔐)
variable (𝔐) in
abbrev WL : Set 𝔐.N := LexL (NLt 𝔐)
theorem w_lin : Lin (WD 𝔐) (WL 𝔐) := pw_lin nlt_lin

/-- **The names are ω^(ω^ω·(1 + X))**, for every linear order X: the same numbers and the same relation. -/
theorem nm_eq (D L : Set 𝔐.N) : NmD D L = Pw (PrD (OD D) (WD 𝔐)) (PrL (OL L) (WL 𝔐)) ∧ NmL L = LexL (PrL (OL L) (WL 𝔐)) := by
  have e : TL L = PrL (OL L) (WL 𝔐) := by
    unfold TL PrL
    refine congrArg relSet (funext fun p => funext fun q => propext ?_)
    unfold TLt; rw [ol]
  exact ⟨by unfold NmD; rw [e]; rfl, by unfold NmL; rw [e]⟩

/-- **If 1 + X ≅ X, the names are ω^(ω^ω·X).** -/
theorem nm_shift {D L D' L' F : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') (h : Iso (OD D) (OL L) D' L' F) : ∃ G, Iso (NmD D L) (NmL L) (Pw (PrD D' (WD 𝔐)) (PrL L' (WL 𝔐))) (LexL (PrL L' (WL 𝔐))) G := by
  obtain ⟨G, k⟩ := prd_iso (od_lin l) l' w_lin h
  rw [(nm_eq D L).1, (nm_eq D L).2]
  exact pw_iso (prd_lin (od_lin l) w_lin) (prd_lin l' w_lin) k

end LogicUnity.CrossRepo.WeakBase.Nty
