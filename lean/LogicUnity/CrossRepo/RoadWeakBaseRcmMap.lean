import LogicUnity.CrossRepo.RoadWeakBaseRcmRel

/-!
# WEAK BASE, covering by the rows, part 10: map of row positions ⇔ embedding of the trees, in every model of RCA₀

* `Nod T q h t`: t is a node with the kind of q, and its branches are read along the pointers of q. `rd_cases`.
* `emb_of_map`: a covering map gives an embedding of the trees that are read from the roots.
* `find`: if a tree read from p embeds into one read from q, there is a row w at or below q with the same kind as p, branch by branch.
* **`map_of_emb`**: from an embedding, a map as a coded sequence. It is found from the root downwards along the parents, so `ptr_uq` is used.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {i j k l m n o p q r t e h h' x x' y z a b c d v w T T' M : 𝔐.N}

attribute [local irreducible] par

/-! ### Nodes and branches -/

/-- The branch for the pointer s, and its value if there is no such row. -/
noncomputable def cmp : Slot → 𝔐.N → 𝔐.N
  | .p1 | .k1 | .l1 => t1
  | .p2 | .k2 | .l2 => t2
  | .nx => t3
def dfl : Slot → 𝔐.N
  | .p1 | .p2 | .k1 => atom (1 + 1)
  | .nx | .k2 | .l1 | .l2 => atom 0
def Nod (T q h t : 𝔐.N) : Prop :=
  (Pc T q ∧ t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∨ Kd T q ∧ t = node 1 (t1 t) (t2 t) (t3 t) ∨ Ln T q ∧ t = node 0 (t1 t) (t2 t) (atom 0)) ∧ (Sh T q = 1 → Lv T q h) ∧ ∀ s, Own s T q → Br T (Pt s T q) h (dfl s) (cmp s t)
theorem sig_Nd : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Nd (v 0) (v 1) := by unfold Nd; rdd [sig_Pc.ap2, sig_Kd.ap2, sig_Ln.ap2]
theorem fn_cmp (s : Slot) : Fn fun v : Fin 1 → 𝔐.N => cmp s (v 0) := by cases s <;> simp only [cmp] <;> tdd
theorem sig_Nod : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => Nod (v 0) (v 1) (v 2) (v 3) := by
  unfold Nod
  refine .and ?_ (.and ?_ (sig_all fun s => ?_))
  · tdd [sig_Pc.ap2, sig_Kd.ap2, sig_Ln.ap2]
  · rdd [fn_Sh.app2, sig_Lv.ap3]
  · unfold Br Op; rdd [(sig_Own s).ap2, (sig_Pt s).ap3, sig_Rd.ap4, (fn_cmp s).app1, fn_slo.app1]
theorem cmp_lt (s : Slot) (h : t ≠ 0) : cmp s t < t := by cases s <;> [exact t1_lt h; exact t2_lt h; exact t3_lt h; exact t1_lt h; exact t2_lt h; exact t1_lt h; exact t2_lt h]
theorem Nod.ne (h : Nod T q r t) : t ≠ 0 := by rcases h.1 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact node_ne _ _ _ _
theorem Kd.sh (h : Kd T x) : Sh T x = 1 := h.1.1
theorem Pc.sh (h : Pc T x) : Sh T x = 1 := h.1.1
/-- A tree is read from a node row either one level up, or it is a node with the branches of the pointers. -/
theorem rd_cases (N : Nd T q) (k : Rd T q h t) : t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ Sh T q = 1 ∧ Rd T q (h + nu 6) (t3 t) ∨ Nod T q h t := by
  have K := kinds (T := T) (x := q)
  rcases Rd_iff.mp k with k | ⟨e, a, b, k1, k2, k3⟩ | ⟨e, a, b, k1, k2, k3⟩ | ⟨e, a, k1, k2⟩
  · exact .inl k
  · refine .inr ⟨.inl ⟨a, e⟩, fun _ => b, fun s o => ?_⟩
    cases s
    exacts [k1, k2, k3, absurd o (K.1 a).1, absurd o (K.1 a).1, absurd o (K.1 a).2, absurd o (K.1 a).2]
  · refine .inr ⟨.inr (.inl ⟨a, e⟩), fun _ => b, fun s o => ?_⟩
    cases s
    exacts [absurd a (K.1 o).1, absurd a (K.1 o).1, k3, k1, k2, absurd o (K.2 a), absurd o (K.2 a)]
  · have no : ¬ Sh T q = 1 := by rw [a]; exact fun e => one_ne e.symm
    have ln : Ln T q := by
      rcases N with N | N | N
      exacts [absurd N.sh no, absurd N.sh no, N]
    refine .inr ⟨.inr (.inr ⟨ln, e⟩), fun e => absurd e no, fun s o => ?_⟩
    cases s
    exacts [absurd o.sh no, absurd o.sh no, o.elim (fun o => absurd o.sh no) fun o => absurd o.sh no, absurd o.sh no, absurd o.sh no, k1, k2]
theorem rd_node (N : Nd T q) (k : Rd T q h t) : ∀ i, t ≠ atom i := fun i => by
  rcases rd_cases N k with ⟨e, -⟩ | ⟨⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩, -⟩ <;> rw [e] <;> exact node_ne_atom _ _ _ _ _
/-- An embedding into a node: into a branch, or the same kind and branch by branch. -/
theorem Nod.into (h' : Nod T' q h b) (na : ∀ i, a ≠ atom i) (E : Emb a b) : (∃ s, Own s T' q ∧ Emb a (cmp s b)) ∨
    ∃ x y z, (Pc T' q ∧ a = node (1 + 1) x y z ∨ Kd T' q ∧ a = node 1 x y z ∨ Ln T' q ∧ a = node 0 x y z) ∧ ∀ s, Own s T' q → Emb (cmp s a) (cmp s b) := by
  have K := kinds (T := T') (x := q)
  rcases h'.1 with ⟨o, e⟩ | ⟨o, e⟩ | ⟨o, e⟩ <;> rw [e] at E <;> rcases emb_node.mp E with E | E | E | ⟨x, y, z, e', E1, E2, E3⟩
  · exact .inl ⟨.p1, o, E⟩
  · exact .inl ⟨.p2, o, E⟩
  · exact .inl ⟨.nx, .inl o, E⟩
  · refine .inr ⟨x, y, z, .inl ⟨o, e'⟩, fun s os => ?_⟩
    rw [e']
    cases s <;> simp only [cmp, t1_node, t2_node, t3_node]
    exacts [E1, E2, E3, absurd os (K.1 o).1, absurd os (K.1 o).1, absurd os (K.1 o).2, absurd os (K.1 o).2]
  · exact .inl ⟨.k1, o, E⟩
  · exact .inl ⟨.k2, o, E⟩
  · exact .inl ⟨.nx, .inr o, E⟩
  · refine .inr ⟨x, y, z, .inr (.inl ⟨o, e'⟩), fun s os => ?_⟩
    rw [e']
    cases s <;> simp only [cmp, t1_node, t2_node, t3_node]
    exacts [absurd o (K.1 os).1, absurd o (K.1 os).1, E3, E1, E2, absurd os (K.2 o), absurd os (K.2 o)]
  · exact .inl ⟨.l1, o, E⟩
  · exact .inl ⟨.l2, o, E⟩
  · exact absurd (emb_atom.mp E) (na _)
  · refine .inr ⟨x, y, z, .inr (.inr ⟨o, e'⟩), fun s os => ?_⟩
    rw [e']
    cases s <;> simp only [cmp, t1_node, t2_node]
    exacts [absurd o (K.1 os).2, absurd o (K.1 os).2, os.elim (fun os => absurd o (K.1 os).2) fun os => absurd o (K.2 os), absurd o (K.2 os), absurd o (K.2 os), E1, E2]
theorem Nod.emb (g : Nod T i h a) (g' : Nod T' q h' b) (k : SK T i T' q) (E : ∀ s, Own s T i → Emb (cmp s a) (cmp s b)) : Emb a b := by
  have K := kinds (T := T) (x := i); have K' := kinds (T := T') (x := q)
  rcases k with ⟨o, o'⟩ | ⟨o, o'⟩ | ⟨o, o'⟩
  · have e := g.1.resolve_right (by rintro (⟨c, -⟩ | ⟨c, -⟩); exacts [(K.1 o).1 c, (K.1 o).2 c])
    have e' := g'.1.resolve_right (by rintro (⟨c, -⟩ | ⟨c, -⟩); exacts [(K'.1 o').1 c, (K'.1 o').2 c])
    rw [e.2, e'.2]; exact emb_c (E .p1 o) (E .p2 o) (E .nx (.inl o))
  · have e := (g.1.resolve_left fun c => (K.1 c.1).1 o).resolve_right fun c => K.2 o c.1
    have e' := (g'.1.resolve_left fun c => (K'.1 c.1).1 o').resolve_right fun c => K'.2 o' c.1
    rw [e.2, e'.2]; exact emb_c (E .k1 o) (E .k2 o) (E .nx (.inr o))
  · have e := (g.1.resolve_left fun c => (K.1 c.1).2 o).resolve_left fun c => K.2 c.1 o
    have e' := (g'.1.resolve_left fun c => (K'.1 c.1).2 o').resolve_left fun c => K'.2 c.1 o'
    rw [e.2, e'.2]; exact emb_c (E .l1 o) (E .l2 o) (emb_a 0)
theorem Lv.uq (a : Lv T x l) (b : Lv T x m) : l = m := add_left_cancel (Lst.uq a.2 b.2 a.1 b.1)
theorem Lv.lt (a : Lv T x l) : l < slo T := le_add_self.trans_lt a.1
theorem SK.sh (k : SK T i T' x) : Sh T i = Sh T' x := by
  rcases k with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  exacts [a.sh.trans b.sh.symm, a.sh.trans b.sh.symm, a.1.trans b.1.symm]
theorem SK.own {s : Slot} (k : SK T i T' x) (o : Own s T i) : Own s T' x := by
  have K := kinds (T := T) (x := i)
  rcases k with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> cases s
  exacts [b, b, .inl b, absurd o (K.1 a).1, absurd o (K.1 a).1, absurd o (K.1 a).2, absurd o (K.1 a).2, absurd a (K.1 o).1, absurd a (K.1 o).1, .inr b, b, b, absurd o (K.2 a), absurd o (K.2 a),
    absurd a (K.1 o).2, absurd a (K.1 o).2, o.elim (fun o => absurd a (K.1 o).2) fun o => absurd a (K.2 o), absurd a (K.2 o), absurd a (K.2 o), b, b]
/-- The row above a piece or a kid row is a piece or a kid row. -/
theorem Ptr.sh {s : Slot} (h : Ptr s T x p) (e : Sh T p = 1) : Sh T x = 1 := by
  have t := h.tg
  cases s
  · exact h.1.sh
  · exact h.1.sh
  · exact h.1.elim (fun o => o.sh) fun o => o.sh
  · exact h.1.sh
  all_goals exact absurd (e.symm.trans t.1) one_ne

/-- The constant of a slot is in each tree that is read from there. -/
theorem has (t q h : 𝔐.N) (k : Rd T q h t) : (Pc T q → Emb (atom (1 + 1)) t) ∧ (Kd T q ∨ Ln T q → Emb (atom 0) t) := by
  refine strong3 (R := fun t q h => Rd T q h t → (Pc T q → Emb (atom (1 + 1)) t) ∧ (Kd T q ∨ Ln T q → Emb (atom 0) t)) (by rdd [sig_Rd.ap4, sig_Pc.ap2, sig_Kd.ap2, sig_Ln.ap2, sig_emb.ap2]) (fun t ih q h k => ?_) t q h k
  have key (N : Nd T q) : (Pc T q → Emb (atom (1 + 1)) t) ∧ (Kd T q ∨ Ln T q → Emb (atom 0) t) := by
    rcases rd_cases N k with ⟨e, -, k⟩ | g
    · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
      obtain ⟨a, b⟩ := ih _ (t3_lt t0) _ _ k
      rw [e]; exact ⟨fun o => emb_l (.inr (.inr (a o))), fun o => emb_l (.inr (.inr (b o)))⟩
    · refine ⟨fun o => ?_, fun o => ?_⟩
      · have e := g.1.resolve_right (by rintro (⟨c, -⟩ | ⟨c, -⟩); exacts [(kinds.1 o).1 c, (kinds.1 o).2 c])
        have : Emb (atom (1 + 1)) (t1 t) := by
          rcases g.2.2 .p1 o with ⟨p, -, c, r⟩ | ⟨-, c⟩
          · exact (ih _ (t1_lt g.ne) p h r).1 (Ptr.tg (s := .p1) ⟨o, c⟩)
          · rw [show t1 t = _ from c]; exact emb_a _
        rw [e.2]; exact emb_l (.inl this)
      · rcases o with o | o
        · have e := (g.1.resolve_left fun c => (kinds.1 c.1).1 o).resolve_right fun c => kinds.2 o c.1
          have : Emb (atom 0) (t2 t) := by
            rcases g.2.2 .k2 o with ⟨p, -, c, r⟩ | ⟨-, c⟩
            · exact (ih _ (t2_lt g.ne) p h r).2 (.inr (Ptr.tg (s := .k2) ⟨o, c⟩))
            · rw [show t2 t = _ from c]; exact emb_a _
          rw [e.2]; exact emb_l (.inr (.inl this))
        · have e := (g.1.resolve_left fun c => (kinds.1 c.1).2 o).resolve_left fun c => kinds.2 c.1 o
          rw [e.2]; exact emb_l (.inr (.inr (emb_a _)))
  exact ⟨fun o => (key (.inl o)).1 o, fun o => (key (.inr o)).2 o⟩
theorem has_dfl {s : Slot} (o : Own s T q) (k : Br T (Pt s T q) h (dfl s) a) : Emb (dfl s) a := by
  rcases k with ⟨p, -, c, r⟩ | ⟨-, c⟩
  · have t := Ptr.tg ⟨o, c⟩
    have H := has _ _ _ r
    cases s
    exacts [H.1 t, H.1 t, H.2 (.inl t), H.1 t, H.2 (.inr t), H.2 (.inr t), H.2 (.inr t)]
  · rw [c]; cases s <;> exact emb_a _

/-- The number of steps is at most the tree above, and the levels do not go down. -/
theorem dpth (b y h n w : 𝔐.N) (k : Rd T y h b) (N : Nd T y) (e : itp T w n = y) : n ≤ b ∧ (Sh T w = 1 → ∀ l, l < slo T → Lv T w l → h ≤ l) := by
  refine Skl.strong4 (R := fun b y h n => Rd T y h b → Nd T y → itp T w n = y → n ≤ b ∧ (Sh T w = 1 → ∀ l, l < slo T → Lv T w l → h ≤ l))
    (by rdd [sig_Rd.ap4, sig_Nd.ap2, fn_itp.app3, fn_Sh.app2, sig_Lv.ap3, fn_slo.app1]) (fun b ih y h n k N e => ?_) b y h n k N e
  rcases rd_cases N k with ⟨e', -, k⟩ | g
  · have t0 : b ≠ 0 := by rw [e']; exact node_ne _ _ _ _
    obtain ⟨a, c⟩ := ih _ (t3_lt t0) _ _ _ k N e
    exact ⟨a.trans (t3_lt t0).le, fun s l l' v => le_self_add.trans (c s l l' v)⟩
  · rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [itp_zero] at e; subst e
      exact ⟨_root_.zero_le, fun s l _ v => ((g.2.1 s).uq v).le⟩
    · rw [itp_succ] at e
      obtain ⟨s, p⟩ := par_ptr (T := T) (p := itp T w n) (by rw [e]; exact N.lt.2)
      rw [e] at p
      rcases g.2.2 s p.1 with ⟨q, -, c, r⟩ | ⟨c, -⟩
      · have : q = itp T w n := ptr_fn ⟨p.1, c⟩ p
        rw [this] at r
        obtain ⟨a, c⟩ := ih _ (cmp_lt s g.ne) _ _ _ r p.nd rfl
        exact ⟨(succ_le _ _).mpr (a.trans_lt (cmp_lt s g.ne)), c⟩
      · exact absurd p.2 (c _ p.nd.lt.1)

/-- A tree that is read from a piece or a kid row is read at a level that is at most the level of the row. -/
theorem lvl (N : Nd T i) (s : Sh T i = 1) (ra : Rd T i h a) : ∃ l, l < slo T ∧ (Lv T i l ∧ h ≤ l) := by
  refine strong2 (R := fun a h => Rd T i h a → ∃ l, l < slo T ∧ (Lv T i l ∧ h ≤ l)) (by rdd [sig_Rd.ap4, sig_Lv.ap3, fn_slo.app1]) (fun a ih h ra => ?_) a h ra
  rcases rd_cases N ra with ⟨e, -, k⟩ | g
  · obtain ⟨l, a, b, c⟩ := ih _ (t3_lt (by rw [e]; exact node_ne _ _ _ _)) _ k
    exact ⟨l, a, b, le_self_add.trans c⟩
  · exact ⟨h, (g.2.1 s).lt, g.2.1 s, le_rfl⟩

/-! ### From a map to an embedding -/

theorem emb_of_map {f : 𝔐.N → 𝔐.N} (hf : Fn fun v : Fin 1 → 𝔐.N => f (v 0)) (C : CM T T' f) (rr : Rot T r) (b a i n k h y h' : 𝔐.N) (hk : itp T i k = r) (ra : Rd T i h a) (rb : Rd T' y h' b) (N : Nd T' y) (hn : itp T' (f i) n = y)
    (lv : Sh T i = 1 → ∀ l, l < slo T → ∀ l', l' < slo T' → Lv T i l → Lv T' (f i) l' → l + h' ≤ l' + h) : Emb a b := by
  have key := Skl.strong4 (R := fun b u v w => itp T (fst u) (snd u) = r → Rd T (fst u) (fst v) (snd v) → Rd T' (fst (fst w)) (snd (fst w)) b → Nd T' (fst (fst w)) → itp T' (f (fst u)) (snd w) = fst (fst w) →
      (Sh T (fst u) = 1 → ∀ l, l < slo T → ∀ l', l' < slo T' → Lv T (fst u) l → Lv T' (f (fst u)) l' → l + snd (fst w) ≤ l' + fst v) → Emb (snd v) b)
    (by rdd [sig_Rd.ap4, sig_Nd.ap2, fn_itp.app3, fn_Sh.app2, sig_Lv.ap3, fn_slo.app1, sig_emb.ap2, hf.app1]) (fun b ih u v w => ?_) b (pair i k) (pair h a) (pair (pair y h') n)
  · simp only [fst_pair, snd_pair] at key; exact key hk ra rb N hn lv
  have IH : ∀ b', b' < b → ∀ a i n k h y h', itp T i k = r → Rd T i h a → Rd T' y h' b' → Nd T' y → itp T' (f i) n = y →
      (Sh T i = 1 → ∀ l, l < slo T → ∀ l', l' < slo T' → Lv T i l → Lv T' (f i) l' → l + h' ≤ l' + h) → Emb a b' := fun b' l a i n k h y h' => by
    have := ih b' l (pair i k) (pair h a) (pair (pair y h') n)
    simpa only [fst_pair, snd_pair] using this
  generalize fst u = i; generalize snd u = k; generalize fst v = h; generalize snd v = a; generalize fst (fst w) = y; generalize snd (fst w) = h'; generalize snd w = n
  intro hk ra rb N hn lv
  have dn : Dn T i := ⟨r, rr, k, hk⟩
  have sk := C.kd i dn
  have Ni : Nd T i := by rcases sk with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩; exacts [.inl a, .inr (.inl a), .inr (.inr a)]
  rcases rd_cases N rb with ⟨e', sy, kb⟩ | gb
  · have b0 : b ≠ 0 := by rw [e']; exact node_ne _ _ _ _
    rcases rd_cases Ni ra with ⟨e, si, ka⟩ | ga
    · have := IH _ (t3_lt b0) _ i n k _ y _ hk ka kb N hn fun s l u l' u' a b => by
        have := lv s l u l' u' a b
        rw [← add_assoc, ← add_assoc]; exact add_le_add_left this _
      rw [e, e']; exact emb_c (emb_a 0) (emb_a 0) this
    · have := IH _ (t3_lt b0) a i n k h y _ hk ra kb N hn fun s l u l' u' x x' => by
        have e1 := (ga.2.1 s).uq x
        rw [← e1, add_comm]; exact add_le_add_left ((dpth _ _ _ _ _ kb N hn).2 (sk.sh.symm.trans s) l' u' x') _
      rw [e']; exact emb_l (.inr (.inr this))
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [itp_zero] at hn; subst hn
    rcases rd_cases Ni ra with ⟨e, si, ka⟩ | ga
    · exfalso
      obtain ⟨l, u, v, w⟩ := lvl Ni si ka
      have g := gb.2.1 (sk.sh.symm.trans si)
      have := lv si l u _ g.lt v g
      have six : (0 : 𝔐.N) < nu 6 := nu_lt (i := 0) (by decide)
      clear * - this w six; mo
    · refine ga.emb gb sk fun s o => ?_
      have o' := sk.own o
      have B := gb.2.2 s o'
      rcases ga.2.2 s o with ⟨p, -, c, rp⟩ | ⟨-, c⟩
      · have P : Ptr s T i p := ⟨o, c⟩
        obtain ⟨q, Q, ⟨m, hm⟩, L⟩ := C.st s i p dn P
        rcases B with ⟨q', -, c', rq⟩ | ⟨c', -⟩
        · have : q' = q := ptr_fn ⟨o', c'⟩ Q
          rw [this] at rq
          refine IH _ (cmp_lt s gb.ne) _ p m (k + 1) h q h' (by rw [itp_par, ptr_par P, hk]) rp rq Q.nd hm fun s1 l u l' u' x x' => ?_
          have s2 := P.sh s1
          have g1 := ga.2.1 s2; have g2 := gb.2.1 (sk.sh.symm.trans s2)
          exact L s1 _ g1.lt l u _ g2.lt l' u' g1 x g2 x'
        · exact absurd Q.2 (c' _ Q.nd.lt.1)
      · rw [c]; exact has_dfl o' B
  · rw [itp_succ] at hn
    obtain ⟨s, P⟩ := par_ptr (T := T') (p := itp T' (f i) n) (by rw [hn]; exact N.lt.2)
    rw [hn] at P
    have E : Emb a (cmp s b) := by
      rcases gb.2.2 s P.1 with ⟨q, -, c, rq⟩ | ⟨c, -⟩
      · have : q = itp T' (f i) n := ptr_fn ⟨P.1, c⟩ P
        rw [this] at rq
        exact IH _ (cmp_lt s gb.ne) a i n k h _ h' hk ra rq P.nd rfl lv
      · exact absurd P.2 (c _ P.nd.lt.1)
    have K := kinds (T := T') (x := y)
    rcases gb.1 with ⟨o, e⟩ | ⟨o, e⟩ | ⟨o, e⟩ <;> rw [e] <;> refine emb_l ?_ <;> cases s
    exacts [.inl E, .inr (.inl E), .inr (.inr E), .inl E, .inr (.inl E), .inl E, .inr (.inl E), .inl E, .inr (.inl E), .inr (.inr E), .inl E, .inr (.inl E), .inl E, .inr (.inl E),
      .inl E, .inr (.inl E), P.1.elim (fun o' => absurd o (K.1 o').2) fun o' => absurd o (K.2 o'), .inl E, .inr (.inl E), .inl E, .inr (.inl E)]

/-! ### From an embedding to a map -/

/-- p and w have the same kind, and trees read from their pointers embed branch by branch; the trees and the levels are at most M. -/
def J (T T' M p w : 𝔐.N) : Prop := SK T p T' w ∧ ∃ a, a < M ∧ ∃ b, b < M ∧ ∃ h, h < M ∧ ∃ h', h' < M ∧ (Nod T p h a ∧ Nod T' w h' b ∧ ∀ s, Own s T p → Emb (cmp s a) (cmp s b))
theorem _root_.LogicUnity.CrossRepo.WeakBase.Sig0.ap5 {l : ℕ} {P : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 5 → 𝔐.N => P (v 0) (v 1) (v 2) (v 3) (v 4)) {a b c d e : (Fin l → 𝔐.N) → 𝔐.N}
    (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) (he : Fn e) : Sig0 𝔐 fun v => P (a v) (b v) (c v) (d v) (e v) := k.fn (σ := ![a, b, c, d, e]) (by intro i; fin_cases i; exacts [ha, hb, hc, hd, he])
theorem _root_.LogicUnity.CrossRepo.WeakBase.Sig0.ap6 {l : ℕ} {P : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 6 → 𝔐.N => P (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) {a b c d e f : (Fin l → 𝔐.N) → 𝔐.N}
    (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) (he : Fn e) (hf : Fn f) : Sig0 𝔐 fun v => P (a v) (b v) (c v) (d v) (e v) (f v) := k.fn (σ := ![a, b, c, d, e, f]) (by intro i; fin_cases i; exacts [ha, hb, hc, hd, he, hf])
theorem sig_J : Sig0 𝔐 fun v : Fin 5 → 𝔐.N => J (v 0) (v 1) (v 2) (v 3) (v 4) := by
  unfold J
  refine .and (sig_SK.ap4 (.var 0) (.var 3) (.var 1) (.var 4)) ?_
  refine Fn.exF (.var 2) (R := fun v a => ∃ b, b < v 2 ∧ ∃ h, h < v 2 ∧ ∃ h', h' < v 2 ∧ (Nod (v 0) (v 3) h a ∧ Nod (v 1) (v 4) h' b ∧ ∀ s, Own s (v 0) (v 3) → Emb (cmp s a) (cmp s b))) ?_
  refine Fn.exF (.var 3) (R := fun v b => ∃ h, h < v 3 ∧ ∃ h', h' < v 3 ∧ (Nod (v 1) (v 4) h (v 0) ∧ Nod (v 2) (v 5) h' b ∧ ∀ s, Own s (v 1) (v 4) → Emb (cmp s (v 0)) (cmp s b))) ?_
  refine Fn.exF (.var 4) (R := fun v h => ∃ h', h' < v 4 ∧ (Nod (v 2) (v 5) h (v 1) ∧ Nod (v 3) (v 6) h' (v 0) ∧ ∀ s, Own s (v 2) (v 5) → Emb (cmp s (v 1)) (cmp s (v 0)))) ?_
  refine Fn.exF (.var 5) (R := fun v h' => Nod (v 3) (v 6) (v 0) (v 2) ∧ Nod (v 4) (v 7) h' (v 1) ∧ ∀ s, Own s (v 3) (v 6) → Emb (cmp s (v 2)) (cmp s (v 1))) ?_
  exact .and (sig_Nod.ap4 (.var 4) (.var 7) (.var 1) (.var 3)) (.and (sig_Nod.ap4 (.var 5) (.var 8) (.var 0) (.var 2)) (sig_all fun s => .imp ((sig_Own s).ap2 (.var 4) (.var 7)) (sig_emb.ap2 ((fn_cmp s).app1 (.var 3)) ((fn_cmp s).app1 (.var 2)))))

theorem find (hM : slo T ≤ M) (hM' : slo T' ≤ M) (b a p h q h' : 𝔐.N) (bM : b < M) (aM : a < M) (hh : h < M) (hh' : h' < M) (ra : Rd T p h a) (N : Nd T p) (rb : Rd T' q h' b) (N' : Nd T' q) (E : Emb a b) :
    ∃ w, w < slo T' ∧ ((∃ n, n < M ∧ (n ≤ b ∧ itp T' w n = q)) ∧ J T T' M p w ∧ (Sh T p = 1 → ∀ l, l < slo T → ∀ l', l' < slo T' → Lv T p l → Lv T' w l' → l + h' ≤ l' + h)) := by
  have key := strong3 (R := fun b u v => b < M → fst u < M → snd u < M → snd v < M → Rd T p (snd u) (fst u) → Rd T' (fst v) (snd v) b → Nd T' (fst v) → Emb (fst u) b →
      ∃ w, w < slo T' ∧ ((∃ n, n < M ∧ (n ≤ b ∧ itp T' w n = fst v)) ∧ J T T' M p w ∧ (Sh T p = 1 → ∀ l, l < slo T → ∀ l', l' < slo T' → Lv T p l → Lv T' w l' → l + snd v ≤ l' + snd u)))
    (by rdd [sig_Rd.ap4, sig_Nd.ap2, sig_J.ap5, fn_itp.app3, fn_Sh.app2, sig_Lv.ap3, fn_slo.app1, sig_emb.ap2]) (fun b ih u v => ?_) b (pair a h) (pair q h')
  · simp only [fst_pair, snd_pair] at key; exact key bM aM hh hh' ra rb N' E
  have IH : ∀ b', b' < b → ∀ a h q h', b' < M → a < M → h < M → h' < M → Rd T p h a → Rd T' q h' b' → Nd T' q → Emb a b' →
      ∃ w, w < slo T' ∧ ((∃ n, n < M ∧ (n ≤ b' ∧ itp T' w n = q)) ∧ J T T' M p w ∧ (Sh T p = 1 → ∀ l, l < slo T → ∀ l', l' < slo T' → Lv T p l → Lv T' w l' → l + h' ≤ l' + h)) := fun b' l a h q h' => by
    have := ih b' l (pair a h) (pair q h')
    simpa only [fst_pair, snd_pair] using this
  generalize fst u = a; generalize snd u = h; generalize fst v = q; generalize snd v = h'
  intro bM aM hh hh' ra rb N' E
  have na := rd_node N ra
  rcases rd_cases N' rb with ⟨e', sq, kb⟩ | gb
  · have b0 : b ≠ 0 := by rw [e']; exact node_ne _ _ _ _
    have l3 := t3_lt b0
    have h6 : h' + nu 6 < M := by
      obtain ⟨l, x, -, y⟩ := lvl N' sq kb
      exact y.trans_lt (x.trans_le hM')
    rw [e'] at E
    rcases emb_node.mp E with E | E | E | ⟨x, y, z, e, -, -, E⟩
    · exact absurd (emb_atom.mp E) (na _)
    · exact absurd (emb_atom.mp E) (na _)
    · obtain ⟨w, w1, ⟨n, n0, n1, n2⟩, w2, w3⟩ := IH _ l3 a h q _ (l3.trans bM) aM hh h6 ra kb N' E
      exact ⟨w, w1, ⟨n, n0, n1.trans l3.le, n2⟩, w2, fun s l u l' u' x y => (add_le_add_right le_self_add l).trans (w3 s l u l' u' x y)⟩
    · rcases rd_cases N ra with ⟨e1, sp, ka⟩ | ga
      · have a0 : a ≠ 0 := by rw [e]; exact node_ne _ _ _ _
        have ez : t3 a = z := by rw [e, t3_node]
        have h6' : h + nu 6 < M := by obtain ⟨l, x, -, y⟩ := lvl N sp ka; exact y.trans_lt (x.trans_le hM)
        obtain ⟨w, w1, ⟨n, n0, n1, n2⟩, w2, w3⟩ := IH _ l3 (t3 a) (h + nu 6) q _ (l3.trans bM) ((t3_lt a0).trans aM) h6' h6 ka kb N' (by rw [ez]; exact E)
        exact ⟨w, w1, ⟨n, n0, n1.trans l3.le, n2⟩, w2, fun s l u l' u' x y => by have := w3 s l u l' u' x y; rw [← add_assoc, ← add_assoc] at this; exact le_of_add_le_add_right this⟩
      · exfalso
        rcases ga.1 with ⟨-, g⟩ | ⟨-, g⟩ | ⟨-, g⟩ <;> rw [e] at g <;> have := (node_inj.mp g).1
        · clear * - this; mo
        · clear * - this; mo
        · clear * - this; mo
  · rcases gb.into na E with ⟨s, o, E⟩ | ⟨x, y, z, e, E⟩
    · rcases gb.2.2 s o with ⟨q', -, c, rq⟩ | ⟨-, c⟩
      · have P : Ptr s T' q q' := ⟨o, c⟩
        have lc := cmp_lt s gb.ne
        obtain ⟨w, w1, ⟨n, n0, n1, n2⟩, w2, w3⟩ := IH _ lc a h q' h' (lc.trans bM) aM hh hh' ra rq P.nd E
        have := (succ_le _ _).mpr (n1.trans_lt lc)
        exact ⟨w, w1, ⟨n + 1, this.trans_lt bM, this, by rw [itp_succ, n2, ptr_par P]⟩, w2, w3⟩
      · rw [c] at E; cases s <;> exact absurd (emb_atom.mp E) (na _)
    · have sk : SK T p T' q ∧ Nod T p h a := by
        rcases rd_cases N ra with ⟨e1, -⟩ | ga
        · exfalso
          rcases e with ⟨-, g⟩ | ⟨-, g⟩ | ⟨-, g⟩ <;> rw [e1] at g <;> have := (node_inj.mp g).1
          · clear * - this; mo
          · clear * - this; mo
          · clear * - this; mo
        · refine ⟨?_, ga⟩
          rcases ga.1 with ⟨o, g⟩ | ⟨o, g⟩ | ⟨o, g⟩ <;> rcases e with ⟨o', g'⟩ | ⟨o', g'⟩ | ⟨o', g'⟩ <;> have := (node_inj.mp (g.symm.trans g')).1
          · exact .inl ⟨o, o'⟩
          · exfalso; clear * - this; mo
          · exfalso; clear * - this; mo
          · exfalso; clear * - this; mo
          · exact .inr (.inl ⟨o, o'⟩)
          · exfalso; clear * - this; mo
          · exfalso; clear * - this; mo
          · exfalso; clear * - this; mo
          · exact .inr (.inr ⟨o, o'⟩)
      obtain ⟨sk, ga⟩ := sk
      refine ⟨q, N'.lt.1, ⟨0, _root_.zero_le.trans_lt bM, _root_.zero_le, itp_zero _ _⟩, ⟨sk, a, aM, b, bM, h, hh, h', hh', ga, gb, fun s o => E s (sk.own o)⟩, fun s l u l' u' x y => ?_⟩
      rw [(ga.2.1 s).uq x, (gb.2.1 (sk.sh.symm.trans s)).uq y, add_comm]

/-- w can be the image of p, if x is the image of i, the row above p. -/
def Ch (T T' M i x p w : 𝔐.N) : Prop := J T T' M p w ∧ Lvc T i p T' x w ∧ ∃ s, Ptr s T i p ∧ ∃ q, q < slo T' ∧ (Ptr s T' x q ∧ ∃ n, n < M ∧ itp T' w n = q)
theorem ch_ex {s : Slot} (hM : slo T ≤ M) (hM' : slo T' ≤ M) (g : J T T' M i x) (P : Ptr s T i p) : ∃ w, w < slo T' ∧ Ch T T' M i x p w := by
  obtain ⟨sk, a, aM, b, bM, h, hh, h', hh', ga, gb, E⟩ := g
  have E := E s P.1
  rcases ga.2.2 s P.1 with ⟨p', -, c, rp⟩ | ⟨c, -⟩
  swap
  · exact absurd P.2 (c _ P.nd.lt.1)
  have : p' = p := ptr_fn ⟨P.1, c⟩ P
  rw [this] at rp
  have na := rd_node P.nd rp
  rcases gb.2.2 s (sk.own P.1) with ⟨q, ql, c, rq⟩ | ⟨-, c⟩
  · have Q : Ptr s T' x q := ⟨sk.own P.1, c⟩
    obtain ⟨w, w1, ⟨n, n0, -, n2⟩, w2, w3⟩ := find hM hM' _ _ p h q h' ((cmp_lt s gb.ne).trans bM) ((cmp_lt s ga.ne).trans aM) hh hh' rp P.nd rq Q.nd E
    refine ⟨w, w1, w2, fun s1 l u m v l' u' m' v' x1 x2 x3 x4 => ?_, s, P, q, ql, Q, n, n0, n2⟩
    have s2 := P.sh s1
    rw [← (ga.2.1 s2).uq x1, ← (gb.2.1 (sk.sh.symm.trans s2)).uq x3]
    exact w3 s1 m v m' v' x2 x4
  · rw [c] at E; cases s <;> exact absurd (emb_atom.mp E) (na _)
theorem sig_Ch : Sig0 𝔐 fun v : Fin 7 → 𝔐.N => Ch (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  unfold Ch
  refine .and (sig_J.ap5 (.var 0) (.var 1) (.var 2) (.var 5) (.var 6)) (.and (sig_Lvc.ap6 (.var 0) (.var 3) (.var 5) (.var 1) (.var 4) (.var 6)) (sig_exs fun s => ?_))
  rdd [(sig_Ptr s).ap3, fn_slo.app1, fn_itp.app3]

/-- The root has no parent. -/
theorem rot_par (z : Nm T (nu 4) < nu 4) (h : Rot T r) : par T r = 0 := by
  by_contra c
  obtain ⟨s, P⟩ := par_ptr c
  have o := P.1; have k := P.2; have t := P.tg
  have pr := h.2.1.1; have e := h.2.1.2
  have K := kinds (T := T) (x := r)
  have lo := low_row (T := T) z
  generalize par T r = x at *
  cases s
  · exact absurd (h.2.2 x o.1.lt ⟨o, by rw [← k.1.2.2, e]⟩) (not_le.mpr k.1.1)
  · have := k.1.2.1; rw [e, lo.2.2] at this; exact nu4_ne.2.2.1 this
  · exact (K.1 pr).1 t
  · have := k.1.2.1; rw [e] at this
    have o1 := o.sh; rw [← this, lo.2.2] at o1; exact nu4_ne.2.1 o1
  all_goals exact (K.1 pr).2 t

/-- **From an embedding of the trees at the roots, a covering map, as a coded sequence.** -/
theorem map_of_emb {r r' : 𝔐.N} (z : Nm T (nu 4) < nu 4) (rr : Rot T r) (rr' : Rot T' r') (ra : Rd T r h a) (rb : Rd T' r' h b) (E : Emb a b) : ∃ f, CM T T' (ent f) := by
  classical
  set M := slo T + slo T' + a + b + h + 1 with hMe
  have hM : slo T ≤ M := by rw [hMe]; clear * -; mo
  have hM' : slo T' ≤ M := by rw [hMe]; clear * -; mo
  have aM : a < M := by rw [hMe]; clear * -; mo
  have bM : b < M := by rw [hMe]; clear * -; mo
  have hh : h < M := by rw [hMe]; clear * -; mo
  have Nr : Nd T r := .inl rr.2.1.1
  have r0 := Nr.lt.2
  obtain ⟨w0, w1, ⟨n0, -, -, n2⟩, w2, w3⟩ := find hM hM' b a r h r' h bM aM hh hh ra Nr rb (.inl rr'.2.1.1) E
  -- the images, by the number of steps below the root
  have hC : Sig0 𝔐 fun w : Fin 3 → 𝔐.N => Ch T T' M (par T (fst (w 1))) (w 2) (fst (w 1)) (w 0) :=
    sig_Ch.fn (σ := ![fun _ => T, fun _ => T', fun _ => M, fun w => par T (fst (w 1)), fun w => w 2, fun w => fst (w 1), fun w => w 0]) (by intro i; fin_cases i <;> simp <;> rdd [fn_par.app2])
  obtain ⟨F, hF, e⟩ := rec_call (𝔐 := 𝔐) (μ := fun x => snd x) (s := fun x => pair (par T (fst x)) (pd (snd x))) (h := fun x y => if snd x = 0 then w0 else fsn (slo T') fun w => Ch T T' M (par T (fst x)) y (fst x) w)
    (by rdd) (by tdd [fn_par.app2]) (.ite (by rdd) (.const _) (Fn.fsn (P := fun v w => Ch T T' M (par T (fst (v 0))) (v 1) (fst (v 0)) w) (.const _) hC))
  have F0 (p : 𝔐.N) : F (pair p 0) = w0 := by obtain ⟨y, h, -⟩ := e (pair p 0); rw [h, snd_pair, if_pos rfl]
  have FS (p n : 𝔐.N) : F (pair p (n + 1)) = fsn (slo T') fun w => Ch T T' M (par T p) (F (pair (par T p) n)) p w := by
    obtain ⟨y, h, v⟩ := e (pair p (n + 1))
    simp only [fst_pair, snd_pair, pd_succ] at h v
    rw [h, if_neg (succ_ne_zero _), v (lt_succ_self _)]
  have sC (i x p : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ch T T' M i x p (v 0) :=
    sig_Ch.fn (σ := ![fun _ => T, fun _ => T', fun _ => M, fun _ => i, fun _ => x, fun _ => p, fun v => v 0]) (by intro i; fin_cases i <;> simp <;> rdd)
  have step (p n : 𝔐.N) (hp : itp T p (n + 1) = r) (g : J T T' M (par T p) (F (pair (par T p) n))) : F (pair p (n + 1)) < slo T' ∧ Ch T T' M (par T p) (F (pair (par T p) n)) p (F (pair p (n + 1))) := by
    have : par T p ≠ 0 := fun c => by rw [itp_par, c, itp_null] at hp; exact r0 hp.symm
    obtain ⟨s, P⟩ := par_ptr this
    rw [FS]
    exact fsn_spec (P := fun w => Ch T T' M (par T p) (F (pair (par T p) n)) p w) (sC _ _ _) (ch_ex hM hM' g P)
  have inv (n p : 𝔐.N) (hp : itp T p n = r) : J T T' M p (F (pair p n)) := by
    refine strong2 (R := fun n p => itp T p n = r → J T T' M p (F (pair p n))) (by rdd [fn_itp.app3, sig_J.ap5, hF.app1]) (fun n ih p hp => ?_) n p hp
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [itp_zero] at hp; rw [F0, hp]; exact w2
    · exact (step p n hp (ih n (lt_succ_self n) _ (by rw [← itp_par]; exact hp))).2.1
  -- the number of steps
  have up0 (m : 𝔐.N) : itp T r (m + 1) = 0 := by rw [itp_par, rot_par z rr, itp_null]
  have uq (p n m : 𝔐.N) (hn : itp T p n = r) (hm : itp T p m = r) : ¬ n < m := fun l => by
    have ad (n k : 𝔐.N) : itp T p (n + k) = itp T (itp T p n) k := by
      refine strong1 (R := fun k => itp T p (n + k) = itp T (itp T p n) k) (by rdd [fn_itp.app3]) (fun k ih => ?_) k
      rcases zero_or_succ k with rfl | ⟨k, rfl⟩
      · rw [RCA0.add_zero, itp_zero]
      · rw [← add_assoc, itp_succ, ih k (lt_succ_self k), itp_succ]
    obtain ⟨k, rfl⟩ := exists_add_of_le ((succ_le _ _).mpr l)
    rw [show n + 1 + k = n + (k + 1) by ring, ad, hn, up0] at hm
    exact r0 hm.symm
  let dp (p : 𝔐.N) : 𝔐.N := fsn M fun n => itp T p n = r
  have hd : Fn fun v : Fin 1 → 𝔐.N => dp (v 0) := Fn.fsn (P := fun v n => itp T (v 0) n = r) (.const _) (by rdd [fn_itp.app3])
  have dpe {p n : 𝔐.N} (hn : itp T p n = r) : dp p = n := by
    obtain ⟨-, b⟩ := fsn_spec (𝔐 := 𝔐) (B := M) (P := fun n => itp T p n = r) (by rdd [fn_itp.app3]) ⟨n, (dpth _ _ _ _ _ ra Nr hn).1.trans_lt aM, hn⟩
    exact le_antisymm (not_lt.mp (uq p _ _ hn b)) (not_lt.mp (uq p _ _ b hn))
  have hf : Fn fun v : Fin 1 → 𝔐.N => F (pair (v 0) (dp (v 0))) := by rdd [hF.app1, hd.app1]
  have val {p n : 𝔐.N} (hn : itp T p n = r) (N : Nd T p) : ent (mkS (slo T) fun p => F (pair p (dp p))) p = F (pair p n) := by
    rw [(mkS_spec (g := fun p => F (pair p (dp p))) hf (slo T)).2.2 p N.lt.1]; rw [dpe hn]
  have rq {r1 : 𝔐.N} (h : Rot T r1) : r1 = r := Lst.uq h.2 rr.2 h.1 rr.1
  have ndj {p w : 𝔐.N} (g : J T T' M p w) : Nd T p := by rcases g.1 with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩; exacts [.inl a, .inr (.inl a), .inr (.inr a)]
  refine ⟨mkS (slo T) fun p => F (pair p (dp p)), fun r1 h1 => ⟨r', rr', ?_⟩, fun i ⟨r1, h1, n, hn⟩ => ?_, fun s i p ⟨r1, h1, n, hn⟩ P => ?_⟩
  · rw [rq h1, val (itp_zero _ _) Nr, F0]
    exact ⟨⟨n0, n2⟩, fun l m x y => le_of_add_le_add_right (w3 rr.2.1.1.sh l x.lt m y.lt x y)⟩
  · rw [rq h1] at hn
    have g := inv n i hn
    rw [val hn (ndj g)]; exact g.1
  · rw [rq h1] at hn
    have g := inv n i hn
    have hp : itp T p (n + 1) = r := by rw [itp_par, ptr_par P, hn]
    have c := step p n hp (by rw [ptr_par P]; exact g)
    rw [ptr_par P] at c
    obtain ⟨-, -, L, s', P', q, -, Q, m, -, hm⟩ := c
    rw [val hn (ndj g), val hp P.nd]
    rw [(ptr_uq P P').1]
    exact ⟨q, Q, ⟨m, hm⟩, L⟩
end

end LogicUnity.CrossRepo.WeakBase.Rcm
