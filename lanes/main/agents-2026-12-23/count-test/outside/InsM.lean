import PatternM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**From parts to the whole.** N is a structure given by sets of a model M of ACA₀ with all true arithmetic. Main theorem: `ins_M`: if N satisfies the laws and
allows Q, then `Ins N Q` satisfies the laws; and `Ins N Q` is again given by sets (`DnS.ins`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M]

/-! ### 1. Small facts on numbers and lists, from ℕ -/

theorem lt_tr : ∀ x y z : Num M, below x y → below y z → below x z :=
  trG (fun α o => ∀ x y z : α, o.lt x y → o.lt y z → o.lt x z) (by tp) fun _ _ _ h g => lt_trans (α := ℕ) h g
theorem mx_ex : ∀ x y : Num M, ∃ z, below x z ∧ below y z :=
  trG (fun α o => ∀ x y : α, ∃ z, o.lt x z ∧ o.lt y z) (by tp) fun x y => ⟨x + y + 1, show x < x + y + 1 by omega, show y < x + y + 1 by omega⟩
theorem up_ex : ∀ x : Num M, ∃ z, below x z := fun x => (mx_ex x x).imp fun _ => And.left
theorem lt_sg : ∀ x : Num M, below x (Ops.sg x) :=
  trG (fun α o => ∀ x : α, o.lt x (o.sg x)) (by tp) fun x => by
    show x < Encodable.encode [x]
    rw [Encodable.encode_list_cons]
    exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
theorem gt_sg : ∀ x i : Num M, below i (Ops.ln (Ops.sg x)) → Ops.gt (Ops.sg x) i = x :=
  trG (fun α o => ∀ x i : α, o.lt i (o.ln (o.sg x)) → o.gt (o.sg x) i = x) (by tp) fun x i h => by
    change i < ln (sgl x) at h
    show QiOutside.gt (sgl x) i = x
    unfold ln QiOutside.gt at *; rw [L_sg] at *
    have : i = 0 := by simpa using h
    subst this; rfl
theorem ln_sg : ∀ x y : Num M, ∃ i, (∀ j, ¬ below j i) ∧ below i (Ops.ln (Ops.sg x)) ∧ ∀ j, below i j → ¬ below j (Ops.ln (Ops.sg y)) :=
  trG (fun α o => ∀ x y : α, ∃ i, (∀ j, ¬ o.lt j i) ∧ o.lt i (o.ln (o.sg x)) ∧ ∀ j, o.lt i j → ¬ o.lt j (o.ln (o.sg y))) (by tp) fun x y => by
    refine ⟨0, Nat.not_lt_zero, ?_, fun j h => ?_⟩
    · show 0 < ln (sgl x); unfold ln; rw [L_sg]; simp
    · show ¬ j < ln (sgl y); unfold ln; rw [L_sg]; have : 0 < j := h; simp; omega
theorem bd_l : ∀ l : Num M, ∃ b, ∀ i, below i (Ops.ln l) → below (Ops.sg (Ops.gt l i)) b :=
  trG (fun α o => ∀ l : α, ∃ b, ∀ i, o.lt i (o.ln l) → o.lt (o.sg (o.gt l i)) b) (by tp) fun l => by
    refine ⟨((L l).map sgl).sum + 1, fun i hi => Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ?_))⟩
    exact me_iff.2 ⟨i, hi, rfl⟩
/-- All points named in a task are below one bound. -/
theorem bd_x : ∀ V : Num M, ∃ b, ∀ x y, px V x y → below (Ops.sg x) b :=
  trG (fun α o => ∀ V : α, ∃ b, ∀ x y, px V x y → o.lt (o.sg x) b) (by tp) fun V => by
    refine ⟨((L (QiOutside.gt V 4)).map fun z => sgl z.unpair.1).sum + 1, fun x y h => Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.2 ⟨_, h, ?_⟩))⟩
    show sgl (Nat.unpair (Nat.pair x y)).1 = _
    rw [Nat.unpair_pair]; rfl
theorem bd_n : ∀ V : Num M, ∃ b, ∀ x, nw V x → below (Ops.sg x) b :=
  trG (fun α o => ∀ V : α, ∃ b, ∀ x, nw V x → o.lt (o.sg x) b) (by tp) fun V =>
    ⟨((L (QiOutside.gt V 1)).map sgl).sum + 1, fun x h => Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h))⟩
theorem bd_1 : ∀ V : Num M, ∃ b, ∀ x t, p1 V x t → ∀ i, below i (Ops.ln t) → below (Ops.sg (Ops.gt t i)) b :=
  trG (fun α o => ∀ V : α, ∃ b, ∀ x t, p1 V x t → ∀ i, o.lt i (o.ln t) → o.lt (o.sg (o.gt t i)) b) (by tp) fun V => by
    refine ⟨((L (QiOutside.gt V 2)).map fun z => ((L z.unpair.2).map sgl).sum).sum + 1, fun x t h i hi => Nat.lt_succ_of_le ?_⟩
    refine (List.single_le_sum (l := (L t).map sgl) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (me_iff.2 ⟨i, hi, rfl⟩))).trans
      (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨_, h, ?_⟩))
    show ((L (Nat.unpair (Nat.pair x t)).2).map sgl).sum = _
    rw [Nat.unpair_pair]
theorem pr_inj : ∀ x y x' y' : Num M, Ops.pr x y = Ops.pr x' y' → x = x' ∧ y = y' :=
  trG (fun α o => ∀ x y x' y' : α, o.pr x y = o.pr x' y' → x = x' ∧ y = y') (by tp) fun x y x' y' h => Nat.pair_eq_pair.1 h
theorem pr_bd : ∀ b : Num M, ∃ c, ∀ x y, below x b → below y b → below (Ops.pr x y) c :=
  trG (fun α o => ∀ b : α, ∃ c, ∀ x y, o.lt x b → o.lt y b → o.lt (o.pr x y) c) (by tp) fun b =>
    ⟨Nat.pair b b, fun x y h g => (Nat.pair_lt_pair_left _ h).trans (Nat.pair_lt_pair_right _ g)⟩
theorem mem_ex : (∃ c : Num M, ∀ x, ¬ Ops.mem x c) ∧ ∀ c y : Num M, ∃ d, ∀ x, Ops.mem x d ↔ Ops.mem x c ∨ x = y := by
  have k : (∃ c : Num M, ∀ x, ¬ Ops.mem x c) ∧ ∀ c y : Num M, ∃ d, ∀ x, (Ops.mem x d → Ops.mem x c ∨ x = y) ∧ (Ops.mem x c ∨ x = y → Ops.mem x d) :=
    trG (fun α o => (∃ c : α, ∀ x, ¬ o.mem x c) ∧ ∀ c y : α, ∃ d, ∀ x, (o.mem x d → o.mem x c ∨ x = y) ∧ (o.mem x c ∨ x = y → o.mem x d))
      (by tp) ⟨⟨Encodable.encode ([] : List ℕ), fun x h => by change x ∈ L _ at h; rw [L_encode] at h; simp at h⟩, fun c y => ⟨QiOutside.sn c y, fun x => by
        have : me x (QiOutside.sn c y) ↔ me x c ∨ x = y := by unfold me QiOutside.sn; rw [L_encode]; simp
        exact ⟨this.1, this.2⟩⟩⟩
  exact ⟨k.1, fun c y => (k.2 c y).imp fun d h x => ⟨(h x).1, (h x).2⟩⟩
theorem mk5 : ∀ a b c d e : Num M, ∃ D, Ops.cp 0 D = a ∧ Ops.cp 1 D = b ∧ Ops.cp 2 D = c ∧ Ops.cp 3 D = d ∧ Ops.cp 4 D = e :=
  trG (fun α o => ∀ a b c d e : α, ∃ D, o.cp 0 D = a ∧ o.cp 1 D = b ∧ o.cp 2 D = c ∧ o.cp 3 D = d ∧ o.cp 4 D = e) (by tp) fun a b c d e => by
    refine ⟨Encodable.encode [a, b, c, d, e], ?_⟩
    show QiOutside.gt _ 0 = a ∧ QiOutside.gt _ 1 = b ∧ QiOutside.gt _ 2 = c ∧ QiOutside.gt _ 3 = d ∧ QiOutside.gt _ 4 = e
    unfold QiOutside.gt; rw [L_encode]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. For all large numbers -/

/-- p holds for all large b. -/
def Ev (p : Num M → Prop) : Prop := ∃ b₀, ∀ b, below b₀ b → p b
theorem Ev.and {p q : Num M → Prop} (h : Ev p) (g : Ev q) : Ev fun b => p b ∧ q b := by
  obtain ⟨a, h⟩ := h; obtain ⟨c, g⟩ := g; obtain ⟨z, h1, h2⟩ := mx_ex a c
  exact ⟨z, fun b hb => ⟨h b (lt_tr _ _ _ h1 hb), g b (lt_tr _ _ _ h2 hb)⟩⟩
theorem Ev.mono {p q : Num M → Prop} (h : Ev p) (g : ∀ b, p b → q b) : Ev q := h.imp fun _ h b hb => g b (h b hb)
theorem Ev.ex {p : Num M → Prop} (h : Ev p) : ∃ b, p b := by obtain ⟨a, h⟩ := h; obtain ⟨z, hz⟩ := up_ex a; exact ⟨z, h z hz⟩
theorem Ev.of {p : Num M → Prop} (h : ∀ b, p b) : Ev p := ⟨zero M, fun b _ => h b⟩
theorem ev_lt (x : Num M) : Ev fun b => below x b := ⟨x, fun _ h => h⟩
theorem Ev.bd {ι : Sort*} {f : ι → Num M} {R : ι → Prop} (h : ∃ b, ∀ i, R i → below (f i) b) : Ev fun b => ∀ i, R i → below (f i) b := by
  obtain ⟨b, h⟩ := h; exact ⟨b, fun c hc i hi => lt_tr _ _ _ (h i hi) hc⟩

/-- The entries of l are small for b. -/
def Sm (b l : Num M) : Prop := ∀ i, below i (Ops.ln l) → below (Ops.sg (Ops.gt l i)) b
theorem ev_sm (l : Num M) : Ev fun b => Sm b l := Ev.bd (bd_l l)
theorem sm_sg {b x : Num M} (h : below (Ops.sg x) b) : Sm b (Ops.sg x) := fun i hi => by rwa [gt_sg _ _ hi]

/-! ### 3. Parts and limits -/

structure Sub (S S' : Sr (Num M)) : Prop where
  E : ∀ x, S.E x → S'.E x
  lt : ∀ x y, S.lt x y → S'.lt x y
  R1 : ∀ x y, S.R1 x y → S'.R1 x y
  R2 : ∀ x y, S.R2 x y → S'.R2 x y

/-- S' contains all relations of S between small points. -/
structure Full (b : Num M) (S S' : Sr (Num M)) : Prop where
  E : ∀ x, S'.E x → below (Ops.sg x) b → S.E x
  lt : ∀ x y, S'.lt x y → below (Ops.sg x) b → below (Ops.sg y) b → S.lt x y
  R2 : ∀ x y, S'.R2 x y → below (Ops.sg x) b → below (Ops.sg y) b → S.R2 x y

section
variable {S S' : Sr (Num M)} {b c c' : Num M}
theorem Sub.LL (h : Sub S S') (g : LL S.lt c c') : LL S'.lt c c' := LL_mono (fun _ _ _ => h.lt _ _) g
theorem Sub.LE (h : Sub S S') (g : LE S.lt c c') : LE S'.lt c c' := LE_mono (fun _ _ _ => h.lt _ _) g
theorem Sub.PT (h : Sub S S') (g : PT S c) : PT S' c := ⟨fun i hi => h.E _ (g.1 i hi), fun i j hj hij => (g.2 i j hj hij).imp_right (h.lt _ _)⟩
theorem Full.LL (h : Full b S S') (u : Sm b c) (v : Sm b c') (g : LL S'.lt c c') : LL S.lt c c' := LL_mono (fun i hi hj k => h.lt _ _ k (u i hi) (v i hj)) g
theorem Full.LE (h : Full b S S') (u : Sm b c) (v : Sm b c') (g : LE S'.lt c c') : LE S.lt c c' := LE_mono (fun i hi hj k => h.lt _ _ k (u i hi) (v i hj)) g
theorem Full.PT (h : Full b S S') (u : Sm b c) (g : PT S' c) : PT S c :=
  ⟨fun i hi => h.E _ (g.1 i hi) (u i hi), fun i j hj hij => (g.2 i j hj hij).imp_right fun k => h.lt _ _ k (u j hj) (u i (lt_tr _ _ _ hij hj))⟩
end

/-- S is the limit of the parts F b. -/
structure Lim (F : Num M → Sr (Num M)) (S : Sr (Num M)) : Prop where
  sub : ∀ b, Sub (F b) S
  full : Ev fun b => Full b (F b) S
  R1 : ∀ x l, S.R1 x l → Ev fun b => (F b).R1 x l

section
variable {F : Num M → Sr (Num M)} {S : Sr (Num M)} (h : Lim F S)
include h
theorem Lim.evE {x} (g : S.E x) : Ev fun b => (F b).E x := (h.full.and (ev_lt _)).mono fun b k => k.1.E x g k.2
theorem Lim.evL {x y} (g : S.lt x y) : Ev fun b => (F b).lt x y := (h.full.and ((ev_lt _).and (ev_lt _))).mono fun b k => k.1.lt x y g k.2.1 k.2.2
theorem Lim.ev2 {x y} (g : S.R2 x y) : Ev fun b => (F b).R2 x y := (h.full.and ((ev_lt _).and (ev_lt _))).mono fun b k => k.1.R2 x y g k.2.1 k.2.2
theorem Lim.evLL {c c'} (g : LL S.lt c c') : Ev fun b => LL (F b).lt c c' := (h.full.and ((ev_sm _).and (ev_sm _))).mono fun b k => k.1.LL k.2.1 k.2.2 g
theorem Lim.evLE {c c'} (g : LE S.lt c c') : Ev fun b => LE (F b).lt c c' := (h.full.and ((ev_sm _).and (ev_sm _))).mono fun b k => k.1.LE k.2.1 k.2.2 g
theorem Lim.evP {c} (g : PT S c) : Ev fun b => PT (F b) c := (h.full.and (ev_sm _)).mono fun b k => k.1.PT k.2 g

/-- **The laws pass to a limit.** -/
theorem Lim.laws (g : Ev fun b => LinS (F b) ∧ Lw (F b)) : LinS S ∧ Lw S := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y a
    obtain ⟨b, k, a⟩ := (g.and (h.evL a)).ex
    exact (k.1.s _ _ a).imp ((h.sub b).E _) ((h.sub b).E _)
  · intro x a
    obtain ⟨b, k, a⟩ := (g.and (h.evL a)).ex
    exact k.1.irr _ a
  · intro x y z a a'
    obtain ⟨b, k, a, a'⟩ := (g.and ((h.evL a).and (h.evL a'))).ex
    exact (h.sub b).lt _ _ (k.1.tr _ _ _ a a')
  · intro x y a a'
    obtain ⟨b, k, a, a'⟩ := (g.and ((h.evE a).and (h.evE a'))).ex
    exact (k.1.tot _ _ a a').imp_right (Or.imp ((h.sub b).lt _ _) ((h.sub b).lt _ _))
  · intro x l a
    obtain ⟨b, k, a⟩ := (g.and (h.R1 _ _ a)).ex
    obtain ⟨h1, h2, h3⟩ := k.2.s1 _ _ a
    exact ⟨(h.sub b).E _ h1, (h.sub b).PT h2, (h.sub b).LL h3⟩
  · intro x y a
    obtain ⟨b, k, a⟩ := (g.and (h.ev2 a)).ex
    obtain ⟨h1, h2, h3⟩ := k.2.s2 _ _ a
    exact ⟨(h.sub b).E _ h1, (h.sub b).E _ h2, (h.sub b).lt _ _ h3⟩
  · intro x l t a a1 a2 a3
    obtain ⟨b, k, a, a1, a2, a3⟩ := (g.and ((h.R1 _ _ a).and ((h.evP a1).and ((h.evLL a2).and (h.evLE a3))))).ex
    exact (h.sub b).R1 _ _ (k.2.btw _ _ _ a a1 a2 a3)
  · intro x y a
    obtain ⟨b, k, a⟩ := (g.and (h.ev2 a)).ex
    exact (h.sub b).R1 _ _ (k.2.sub _ _ a)
  · intro x y l a a'
    obtain ⟨b, k, a, a'⟩ := (g.and ((h.R1 _ _ a).and (h.R1 _ _ a'))).ex
    exact (h.sub b).R1 _ _ (k.2.tr1 _ _ _ a a')
  · intro x y z a a'
    obtain ⟨b, k, a, a'⟩ := (g.and ((h.ev2 a).and (h.ev2 a'))).ex
    exact (h.sub b).R2 _ _ (k.2.tr2 _ _ _ a a')
  · intro x y z a a' a2
    obtain ⟨b, k, a, a', a2⟩ := (g.and ((h.ev2 a).and ((h.R1 _ _ a').and (h.evL a2)))).ex
    exact (h.sub b).R2 _ _ (k.2.mix _ _ _ a a' a2)
end

/-! ### 4. The part of N below b -/

def cut (N : Sr (Num M)) (b : Num M) : Sr (Num M) where
  E x := below (Ops.sg x) b ∧ N.E x
  lt x y := (below (Ops.sg x) b ∧ below (Ops.sg y) b) ∧ N.lt x y
  R1 x l := (below (Ops.sg x) b ∧ below l b ∧ Sm b l) ∧ N.R1 x l
  R2 x y := (below (Ops.sg x) b ∧ below (Ops.sg y) b) ∧ N.R2 x y
  G x := below (Ops.sg x) b ∧ N.G x

variable {N : Sr (Num M)} {V : Num M}

theorem cut_sub (N : Sr (Num M)) (b) : Sub (cut N b) N := ⟨fun _ h => h.2, fun _ _ h => h.2, fun _ _ h => h.2, fun _ _ h => h.2⟩
theorem cut_full (N : Sr (Num M)) (b) : Full b (cut N b) N := ⟨fun _ h g => ⟨g, h⟩, fun _ _ h g g' => ⟨⟨g, g'⟩, h⟩, fun _ _ h g g' => ⟨⟨g, g'⟩, h⟩⟩
theorem cut_lim (N : Sr (Num M)) : Lim (cut N) N := ⟨cut_sub N, .of (cut_full N), fun x l h =>
  ((ev_lt _).and ((ev_lt _).and (ev_sm _))).mono fun b k => ⟨k, h⟩⟩

theorem cut_lin (h : LinS N) (b) : LinS (cut N b) :=
  ⟨fun x y g => ⟨⟨g.1.1, (h.s _ _ g.2).1⟩, g.1.2, (h.s _ _ g.2).2⟩, fun x g => h.irr _ g.2, fun x y z g g' => ⟨⟨g.1.1, g'.1.2⟩, h.tr _ _ _ g.2 g'.2⟩,
    fun x y g g' => (h.tot _ _ g.2 g'.2).imp_right (Or.imp (fun k => ⟨⟨g.1, g'.1⟩, k⟩) fun k => ⟨⟨g'.1, g.1⟩, k⟩)⟩

theorem cut_lwf (h : LwF N) (b) : LwF (cut N b) := by
  have F := cut_full N b
  have G := cut_sub N b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨⟨a, a', a2⟩, g⟩
    obtain ⟨h1, h2, h3⟩ := h.s1 _ _ g
    exact ⟨⟨a, h1⟩, F.PT a2 h2, F.LL (sm_sg a) a2 h3⟩
  · rintro x y ⟨⟨a, a'⟩, g⟩
    obtain ⟨h1, h2, h3⟩ := h.s2 _ _ g
    exact ⟨⟨a, h1⟩, ⟨a', h2⟩, ⟨a, a'⟩, h3⟩
  · rintro x y ⟨⟨a, a'⟩, g⟩
    exact ⟨⟨a, a', sm_sg a'⟩, h.sub _ _ g⟩
  · rintro x y t l ⟨a, g⟩ g1 g2 ⟨a', g3⟩
    exact ⟨⟨a.1, a'.2⟩, h.tr1 _ _ _ _ g g1.2 (G.LE g2) g3⟩
  · rintro x y z ⟨a, g⟩ ⟨a', g'⟩
    exact ⟨⟨a.1, a'.2⟩, h.tr2 _ _ _ g g'⟩
  · rintro x y z t ⟨a, g⟩ ⟨a', g1⟩ g2 g3 g4
    exact ⟨⟨a.1, a'.1⟩, h.mix _ _ _ _ g g1 (G.LE g2) g3.2 g4.2⟩

/-! ### 5. The insertion is a limit -/

theorem Sub.ins {S S' : Sr (Num M)} (h : Sub S S') (V) : Sub (Ins S V) (Ins S' V) := by
  have E : ∀ x, InsE S V x → InsE S' V x := fun x => Or.imp_left (h.E x)
  have L : ∀ x y, InsL S V x y → InsL S' V x y := fun x y => Or.imp (h.lt _ _) (Or.imp (And.imp_right (h.lt _ _)) (Or.imp_left (And.imp_right (Or.imp_right (h.lt _ _)))))
  have le : ∀ {c c'}, Pat.LE (InsL S V) c c' → Pat.LE (InsL S' V) c c' := LE_mono fun _ _ _ => L _ _
  refine ⟨E, L, ?_, ?_⟩
  · rintro x l ⟨h1, h2, h3⟩
    refine ⟨⟨fun i hi => E _ (h1.1 i hi), fun i j hj hij => (h1.2 i j hj hij).imp_right (L _ _)⟩, LL_mono (fun _ _ _ => L _ _) h2, h3.imp ?_ ?_⟩
    · exact And.imp (h.E _) fun ⟨t, a, b⟩ => ⟨t, h.R1 _ _ a, le b⟩
    · exact And.imp_right (Or.imp (fun ⟨t, a, b⟩ => ⟨t, a, le b⟩) (And.imp_right (Or.imp le fun ⟨t, a, b⟩ => ⟨t, h.R1 _ _ a, le b⟩)))
  · exact fun x y => Or.imp (h.R2 _ _) (Or.imp_left (And.imp_right fun ⟨z, a, b⟩ => ⟨z, a.imp_right (h.R2 _ _), b⟩))

/-- The names in V are small. -/
structure SmV (b V : Num M) : Prop where
  d : below (Ops.sg (Ops.cp 0 V)) b
  x : ∀ x y, px V x y → below (Ops.sg x) b
  n : ∀ x, nw V x → below (Ops.sg x) b
  t : ∀ x t, p1 V x t → Sm b t
theorem ev_smV (V : Num M) : Ev fun b => SmV b V := by
  obtain ⟨b1, h1⟩ := bd_x V
  obtain ⟨b2, h2⟩ := bd_n V
  obtain ⟨b3, h3⟩ := bd_1 V
  refine ((ev_lt (Ops.sg (Ops.cp 0 V))).and ((ev_lt b1).and ((ev_lt b2).and (ev_lt b3)))).mono fun b k => ⟨k.1, ?_, ?_, ?_⟩
  · exact fun x y h => lt_tr _ _ _ (h1 x y h) k.2.1
  · exact fun x h => lt_tr _ _ _ (h2 x h) k.2.2.1
  · exact fun x t h i hi => lt_tr _ _ _ (h3 x t h i hi) k.2.2.2

theorem ins_full (N : Sr (Num M)) {b} (h : SmV b V) : Full b (Ins (cut N b) V) (Ins N V) := by
  refine ⟨fun x g k => g.imp_left fun g => ⟨k, g⟩, ?_, ?_⟩
  · rintro x y (g | ⟨g, g'⟩ | ⟨g, g'⟩ | g) k k'
    · exact .inl ⟨⟨k, k'⟩, g⟩
    · exact .inr (.inl ⟨g, ⟨k, h.d⟩, g'⟩)
    · exact .inr (.inr (.inl ⟨g, g'.imp_right fun g' => ⟨⟨h.d, k'⟩, g'⟩⟩))
    · exact .inr (.inr (.inr g))
  · rintro x y (g | ⟨g, z, g', g2⟩ | g) k k'
    · exact .inl ⟨⟨k, k'⟩, g⟩
    · exact .inr (.inl ⟨g, z, g'.imp_right fun g' => ⟨⟨k, h.x _ _ g2⟩, g'⟩, g2⟩)
    · exact .inr (.inr g)

theorem ins_lim (N : Sr (Num M)) (V) : Lim (fun b => Ins (cut N b) V) (Ins N V) := by
  have F : Ev fun b => Full b (Ins (cut N b) V) (Ins N V) := (ev_smV V).mono fun b => ins_full N
  refine ⟨fun b => (cut_sub N b).ins V, F, ?_⟩
  rintro x l ⟨h1, h2, h3⟩
  have base := (F.and ((ev_sm l).and (ev_lt (Ops.sg x)))).mono fun b k =>
    (⟨k.1.PT k.2.1 h1, k.1.LL (sm_sg k.2.2) k.2.1 h2⟩ : PT (Ins (cut N b) V) l ∧ LL (Ins (cut N b) V).lt (Ops.sg x) l)
  have le : ∀ {t}, LE (Ins N V).lt l t → Ev fun b => LE (Ins (cut N b) V).lt l t := fun {t} g =>
    (F.and ((ev_sm l).and (ev_sm t))).mono fun b k => k.1.LE k.2.1 k.2.2 g
  rcases h3 with ⟨h3, t, h4, h5⟩ | ⟨h3, ⟨t, h4, h5⟩ | ⟨h4, h5 | ⟨t, h5, h6⟩⟩⟩
  · exact (base.and ((ev_lt (Ops.sg x)).and (((cut_lim N).R1 _ _ h4).and (le h5)))).mono fun b k => ⟨k.1.1, k.1.2, .inl ⟨⟨k.2.1, h3⟩, t, k.2.2⟩⟩
  · exact (base.and (le h5)).mono fun b k => ⟨k.1.1, k.1.2, .inr ⟨h3, .inl ⟨t, h4, k.2⟩⟩⟩
  · exact (base.and (le h5)).mono fun b k => ⟨k.1.1, k.1.2, .inr ⟨h3, .inr ⟨h4, .inl k.2⟩⟩⟩
  · exact (base.and (((cut_lim N).R1 _ _ h5).and (le h6))).mono fun b k => ⟨k.1.1, k.1.2, .inr ⟨h3, .inr ⟨h4, .inr ⟨t, k.2⟩⟩⟩⟩

/-- **A task that is allowed over N is allowed over each large part.** -/
theorem ok_cut (h : Ok N V) {b} (k : SmV b V) : Ok (cut N b) V := by
  have F := ins_full N k
  have G := (cut_sub N b).ins V
  have qn : ∀ {x y}, ql V x y → below (Ops.sg y) b := fun {x y} ⟨i, j, h1, h2, h3, h4⟩ => by
    have key : ∀ V i : Num M, below i (Ops.ln (Ops.cp 1 V)) → nw V (Ops.gt (Ops.cp 1 V) i) :=
      trG (fun α o => ∀ V i : α, o.lt i (o.ln (o.cp 1 V)) → nw V (o.gt (o.cp 1 V) i)) (by tp) fun V i hi => me_iff.2 ⟨i, hi, rfl⟩
    exact h4 ▸ k.n _ (key V j h2)
  have vi1 : ∀ {x y}, below (Ops.sg x) b → vi N V x y → vi (cut N b) V x y := fun hx ⟨z, a, c⟩ => ⟨z, a.imp_right fun a => ⟨⟨hx, k.x _ _ c⟩, a⟩, c⟩
  refine ⟨⟨k.d, h.hd⟩, fun x a c => h.new x a c.2, h.inj, ?_, ?_, ?_, ?_, h.sm, ?_, h.c4, ?_, ?_, ?_, ?_, ?_, h.f5⟩
  · intro x t a
    obtain ⟨h1, h2, h3⟩ := h.s1 _ _ a
    exact ⟨h1, F.PT (k.t _ _ a) h2, F.LL (sm_sg (k.n _ h1)) (k.t _ _ a) h3⟩
  · exact fun x t i a hi => (h.par _ _ _ a hi).imp_right fun c => ⟨⟨k.t _ _ a i hi, k.d⟩, c⟩
  · intro x y a
    obtain ⟨h1, t, h2, h3⟩ := h.s2 _ _ a
    exact ⟨h1, t, h2, F.LE (sm_sg (qn h1)) (k.t _ _ h2) h3⟩
  · intro x y a
    obtain ⟨h1, h2⟩ := h.sx _ _ a
    exact ⟨h1, ⟨k.x _ _ a, k.d⟩, h2⟩
  · intro x y t t' a a' c c'
    obtain ⟨u, h1, h2⟩ := h.c2 _ _ _ _ a a' c (G.LE c')
    exact ⟨u, h1, F.LE (k.t _ _ a') (k.t _ _ h1) h2⟩
  · exact fun x y z t a c c' e e' => h.c5 _ _ _ _ a c c' e (G.LE e')
  · exact fun x y z a c => vi1 (k.x _ _ a) (h.c7 _ _ _ a c)
  · exact fun x y z t a c e e' => vi1 (k.x _ _ a) (h.c8 _ _ _ _ a c e (G.LE e'))
  · exact fun x y t a c e e' => h.f9 _ _ _ a c e (G.LE e')
  · exact fun x y a c => vi1 c.1.1 (h.f10 _ _ a c.2)

/-! ### 6. Parts are numbers -/

variable [Th0 M]

/-- N is given by sets of M. -/
structure DnS (N : Sr (Num M)) : Prop where
  E : Dn₁ N.E
  lt : Dn₂ N.lt
  R1 : Dn₂ N.R1
  R2 : Dn₂ N.R2
  G : Dn₁ N.G

theorem dn_mem : Dn₂ (M := M) Ops.mem := dn_sr₂ me
theorem dt_pr : Dt₂ (M := M) Ops.pr := dt_sf₂ Nat.pair
theorem dt_sg : Dt₁ (M := M) Ops.sg := dt_sf₁ sgl
theorem dt_ln : Dt₁ (M := M) Ops.ln := dt_sf₁ ln
theorem dt_gt : Dt₂ (M := M) Ops.gt := dt_sf₂ QiOutside.gt
theorem dt_cp (i : ℕ) : Dt₁ (M := M) (Ops.cp i) := dt_sf₁ fun c => QiOutside.gt c i

/-- **A bounded part of a set is a number.** -/
theorem fin_ex {R : Num M → Prop} (h : Dn₁ R) (b : Num M) : ∃ c, ∀ x, Ops.mem x c ↔ below x b ∧ R x := by
  have m := dn_mem (M := M)
  refine Dn₁.ind (R := fun b => ∃ c, ∀ x, Ops.mem x c ↔ below x b ∧ R x) (by dn) ?_ ?_ b
  · obtain ⟨c, hc⟩ := (mem_ex (M := M)).1
    exact ⟨c, fun x => ⟨fun h => (hc x h).elim, fun h => (not_below_zero x h.1).elim⟩⟩
  · rintro b ⟨c, hc⟩
    by_cases hb : R b
    · obtain ⟨d, hd⟩ := mem_ex.2 c b
      refine ⟨d, fun x => ?_⟩
      rw [hd, hc, below_succ]
      exact ⟨fun h => h.elim (fun h => ⟨.inl h.1, h.2⟩) fun h => ⟨.inr h, h ▸ hb⟩, fun h => h.1.imp (fun g => ⟨g, h.2⟩) id⟩
    · refine ⟨c, fun x => ?_⟩
      rw [hc, below_succ]
      exact ⟨fun h => ⟨.inl h.1, h.2⟩, fun h => ⟨h.1.resolve_right fun e => hb (e ▸ h.2), h.2⟩⟩

theorem fin2_ex {R : Num M → Num M → Prop} (h : Dn₂ R) (b : Num M) (hb : ∀ x y, R x y → below x b ∧ below y b) :
    ∃ c, ∀ x y, Ops.mem (Ops.pr x y) c ↔ R x y := by
  have m := dt_pr (M := M)
  obtain ⟨b', h'⟩ := pr_bd b
  obtain ⟨c, hc⟩ := fin_ex (R := fun z => ∃ x y, z = Ops.pr x y ∧ R x y) (by dn) b'
  refine ⟨c, fun x y => (hc _).trans ⟨?_, fun h => ⟨h' _ _ (hb _ _ h).1 (hb _ _ h).2, x, y, rfl, h⟩⟩⟩
  rintro ⟨-, x', y', e, h⟩
  obtain ⟨rfl, rfl⟩ := pr_inj _ _ _ _ e
  exact h

theorem DnS.cut (h : DnS N) (b) : DnS (cut N b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have a := dt_sg (M := M); have a' := dt_ln (M := M); have a2 := dt_gt (M := M)
  unfold QiOutside.cut Sm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> dn

theorem cut_code (h : DnS N) (b) : ∃ D, ofc D = cut N b := by
  have g := h.cut b
  have l : ∀ {x}, below (Ops.sg x) b → below x b := fun h => lt_tr _ _ _ (lt_sg _) h
  obtain ⟨c0, h0⟩ := fin_ex g.E b
  obtain ⟨c1, h1⟩ := fin2_ex g.lt b fun x y h => ⟨l h.1.1, l h.1.2⟩
  obtain ⟨c2, h2⟩ := fin2_ex g.R1 b fun x y h => ⟨l h.1.1, h.1.2.1⟩
  obtain ⟨c3, h3⟩ := fin2_ex g.R2 b fun x y h => ⟨l h.1.1, l h.1.2⟩
  obtain ⟨c4, h4⟩ := fin_ex g.G b
  obtain ⟨D, e0, e1, e2, e3, e4⟩ := mk5 c0 c1 c2 c3 c4
  refine ⟨D, ?_⟩
  unfold ofc
  rw [e0, e1, e2, e3, e4, Sr.mk.injEq]
  exact ⟨funext fun x => propext ((h0 x).trans (and_iff_right_of_imp fun h => l h.1)), funext₂ fun x y => propext (h1 x y),
    funext₂ fun x y => propext (h2 x y), funext₂ fun x y => propext (h3 x y), funext fun x => propext ((h4 x).trans (and_iff_right_of_imp fun h => l h.1))⟩

/-! ### 7. The theorem -/

omit [Th0 M] in
theorem Pat.Lw.weak (h : Lw N) (hL : LinS N) : LwF N := by
  have P : ∀ {y}, N.E y → PT N (Ops.sg y) := fun {y} hy => ⟨fun i hi => by rwa [gt_sg _ _ hi], fun i j hj hij => .inl (by
    rw [gt_sg _ _ hj, gt_sg _ _ (lt_tr _ _ _ hij hj)])⟩
  have K : ∀ {x y}, N.lt x y → LL N.lt (Ops.sg x) (Ops.sg y) := fun {x y} g => by
    obtain ⟨i, h1, h2, -⟩ := ln_sg x y
    obtain ⟨i', h1', h2', h3'⟩ := ln_sg y x
    have e : below i (Ops.ln (Ops.sg y)) := by
      have key : ∀ i i' : Num M, (∀ j, ¬ below j i) → (∀ j, ¬ below j i') → i = i' :=
        trG (fun α o => ∀ i i' : α, (∀ j, ¬ o.lt j i) → (∀ j, ¬ o.lt j i') → i = i') (by tp) fun i i' h h' => by
          have a : ¬ i' < i := h i'
          have b : ¬ i < i' := h' i
          omega
      rw [key i i' h1 h1']; exact h2'
    exact ⟨i, fun j hj => (h1 j hj).elim, e, .inr ⟨h2, by rw [gt_sg _ _ h2, gt_sg _ _ e]; exact g⟩⟩
  refine ⟨h.s1, h.s2, h.sub, ?_, h.tr2, ?_⟩
  · exact fun x y t l h1 h2 h3 h4 => h.tr1 _ _ _ (h.btw _ _ _ h1 (P (hL.s _ _ h2).2) (K h2) h3) h4
  · exact fun x y z t h1 h2 h3 h4 h5 => h.mix _ _ _ h1 (h.btw _ _ _ h2 (P (hL.s _ _ h5).2) (K h5) h3) h4

/-- **An insertion keeps the laws, for structures given by sets of a model of ACA₀.** -/
theorem ins_M (hN : DnS N) (h : Lw N) (hL : LinS N) (hO : Ok N V) : LinS (Ins N V) ∧ Lw (Ins N V) :=
  (ins_lim N V).laws ((ev_smV V).mono fun b k => by
    obtain ⟨D, e⟩ := cut_code hN b
    have := ins_code D V (e ▸ cut_lwf (h.weak hL) b) (e ▸ cut_lin hL b) (e ▸ ok_cut hO k)
    rwa [e] at this)

/-- The insertion is given by sets again. -/
theorem DnS.ins (h : DnS N) (V) : DnS (Ins N V) := by
  have g : Dn₂ fun D b => ofc D = QiOutside.cut N b := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have a := dt_sg (M := M); have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 := dn_mem (M := M); have a4 := dt_pr (M := M)
    have c0 := dt_cp (M := M) 0; have c1 := dt_cp (M := M) 1; have c2 := dt_cp (M := M) 2; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4
    unfold ofc QiOutside.cut Sm
    simp only [Sr.mk.injEq, funext_iff, eq_iff_iff]
    dn
  have L := ins_lim N V
  -- a relation of `Ins N V` holds if and only if it holds in the insertion for some part
  have par : ∀ {q : Sr (Num M) → Prop}, (Ev fun b => q (Ins (QiOutside.cut N b) V)) → ∃ D b W, ofc D = QiOutside.cut N b ∧ W = V ∧ q (Ins (ofc D) W) := by
    intro q a
    obtain ⟨b, a⟩ := a.ex
    obtain ⟨D, e⟩ := cut_code h b
    exact ⟨D, b, V, e, rfl, by rw [e]; exact a⟩
  have x1 := Dt.last (Cx.nil M)
  have d := (Qt.last (Cx.nil M).more).wk.wk
  have d2 := (Qt.last (Cx.nil M).more.more).wk.wk
  have g1 := Dn.rel₂ g (Dt.last (Cx.nil M).more).wk.wk (Dt.last _).wk
  have g2 := Dn.rel₂ g (Dt.last (Cx.nil M).more.more).wk.wk (Dt.last _).wk
  have s1 := (QS.ofc d).ins (Qt.last _)
  have s2 := (QS.ofc d2).ins (Qt.last _)
  have x := (Qt.last (Cx.nil M)).wk.wk.wk
  have y := (Qt.last (Cx.nil M)).wk.wk.wk.wk
  have z := (Qt.last (Cx.nil M).more).wk.wk.wk
  have v1 := Dn.eq (Dt.last (Cx.nil M).more.more.more) (.const _ V)
  have v2 := Dn.eq (Dt.last (Cx.nil M).more.more.more.more) (.const _ V)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Dn.congr (.ex (.ex (.ex (.and g1 (.and v1 (s1.aE x).dn))))) fun u => ⟨?_, fun a => par (q := fun S => S.E u.2) (L.evE a)⟩
    rintro ⟨D, b, W, e, rfl, a⟩; exact (L.sub b).E _ (by rw [← e]; exact a)
  · refine Dn.congr (.ex (.ex (.ex (.and g2 (.and v2 (s2.al y z).dn))))) fun u => ⟨?_, fun a => par (q := fun S => S.lt u.1.2 u.2) (L.evL a)⟩
    rintro ⟨D, b, W, e, rfl, a⟩; exact (L.sub b).lt _ _ (by rw [← e]; exact a)
  · refine Dn.congr (.ex (.ex (.ex (.and g2 (.and v2 (s2.a1 y z).dn))))) fun u => ⟨?_, fun a => par (q := fun S => S.R1 u.1.2 u.2) (L.R1 _ _ a)⟩
    rintro ⟨D, b, W, e, rfl, a⟩; exact (L.sub b).R1 _ _ (by rw [← e]; exact a)
  · refine Dn.congr (.ex (.ex (.ex (.and g2 (.and v2 (s2.a2 y z).dn))))) fun u => ⟨?_, fun a => par (q := fun S => S.R2 u.1.2 u.2) (L.ev2 a)⟩
    rintro ⟨D, b, W, e, rfl, a⟩; exact (L.sub b).R2 _ _ (by rw [← e]; exact a)
  · exact h.G

#print axioms DnS.ins
#print axioms ins_M
end QiOutside
