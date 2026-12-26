import StartM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Templates, copies, and what one step gives.**

* `Rl S V f`: f realizes the template V in S; `Ref1`, `Ref2`, `Up`: reflection (compare `RoadFree.Rea`, `Ref1`, `Ref2`, `Up`);
* `step`: if V is realized in K and the data of its image are allowed at d, there is an allowed task after which a copy of V stands directly below d;
* `rule_d1`, `rule_d2`, `rule_up`: this for the rules of the free extension;
* `ref2_trans_M`: relation 2 reflects along compositions (compare `ref2_trans`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M]

/-! ### 1. Finite sets in order -/

/-- A finite set with a linear order, given as a finite set of pairs, can be listed in its order. -/
theorem srt_c : ∀ c r : Num M, (∀ x, Ops.mem x c → ¬ Ops.mem (Ops.pr x x) r) →
    (∀ x y z, Ops.mem x c → Ops.mem y c → Ops.mem z c → Ops.mem (Ops.pr x y) r → Ops.mem (Ops.pr y z) r → Ops.mem (Ops.pr x z) r) →
    (∀ x y, Ops.mem x c → Ops.mem y c → x = y ∨ Ops.mem (Ops.pr x y) r ∨ Ops.mem (Ops.pr y x) r) →
    ∃ G, (∀ x, (Ops.mem x G → Ops.mem x c) ∧ (Ops.mem x c → Ops.mem x G)) ∧ ∀ i j, below i j → below j (Ops.ln G) → Ops.mem (Ops.pr (Ops.gt G i) (Ops.gt G j)) r :=
  trG (fun α o => ∀ c r : α, (∀ x, o.mem x c → ¬ o.mem (o.pr x x) r) →
    (∀ x y z, o.mem x c → o.mem y c → o.mem z c → o.mem (o.pr x y) r → o.mem (o.pr y z) r → o.mem (o.pr x z) r) →
    (∀ x y, o.mem x c → o.mem y c → x = y ∨ o.mem (o.pr x y) r ∨ o.mem (o.pr y x) r) →
    ∃ G, (∀ x, (o.mem x G → o.mem x c) ∧ (o.mem x c → o.mem x G)) ∧ ∀ i j, o.lt i j → o.lt j (o.ln G) → o.mem (o.pr (o.gt G i) (o.gt G j)) r) (by tp) fun c r h1 h2 h3 => by
    classical
    let R : ℕ → ℕ → Prop := fun x y => me (Nat.pair x y) r
    let s : Finset ℕ := (L c).toFinset
    have ms : ∀ x, x ∈ s ↔ me x c := fun x => List.mem_toFinset
    let k : ℕ → ℕ := fun x => (s.filter fun y => R y x).card
    have mono : ∀ x y, x ∈ s → y ∈ s → R x y → k x < k y := fun x y hx hy h => by
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun g => ?_⟩
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 hz
        exact Finset.mem_filter.2 ⟨a, h2 z x y ((ms _).1 a) ((ms _).1 hx) ((ms _).1 hy) b h⟩
      · exact h1 x ((ms _).1 hx) (Finset.mem_filter.1 (g (Finset.mem_filter.2 ⟨hx, h⟩))).2
    let l := s.toList.insertionSort fun x y => k x ≤ k y
    have : Std.Total fun x y => k x ≤ k y := ⟨fun x y => le_total _ _⟩
    have : IsTrans ℕ fun x y => k x ≤ k y := ⟨fun x y z => le_trans⟩
    have p := List.pairwise_insertionSort (fun x y => k x ≤ k y) s.toList
    have q := List.perm_insertionSort (fun x y => k x ≤ k y) s.toList
    have nd : l.Nodup := q.nodup_iff.2 s.nodup_toList
    have ml : ∀ x, x ∈ l ↔ me x c := fun x => (q.mem_iff.trans Finset.mem_toList).trans (ms x)
    refine ⟨Encodable.encode l, fun x => ?_, fun i j hij hj => ?_⟩
    · have e : me x (Encodable.encode l) ↔ me x c := by unfold me; rw [L_encode]; exact ml x
      exact ⟨e.1, e.2⟩
    · change j < ln (Encodable.encode l) at hj
      change i < j at hij
      show R (QiOutside.gt _ i) (QiOutside.gt _ j)
      unfold ln at hj; unfold QiOutside.gt
      rw [L_encode] at *
      have hi : i < l.length := hij.trans hj
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      have a := (ml _).1 (List.getElem_mem hi)
      have b := (ml _).1 (List.getElem_mem hj)
      rcases h3 _ _ a b with e | e | e
      · exact absurd ((List.Nodup.getElem_inj_iff nd).1 e) hij.ne
      · exact e
      · exact absurd (List.pairwise_iff_getElem.1 p i j hi hj hij) (not_le.2 (mono _ _ ((ms _).2 b) ((ms _).2 a) e))

variable [Th0 M] {S S' K : Sr (Num M)} {V d a b h F G U : Num M} {f θ : Num M → Num M} {m : Num M → Prop}

theorem srt (hD : DnS S) (hL : LinS S) (c : Num M) (hc : ∀ x, Ops.mem x c → S.E x) :
    ∃ G, (∀ x, Ops.mem x G ↔ Ops.mem x c) ∧ ∀ i j, below i j → below j (Ops.ln G) → S.lt (Ops.gt G i) (Ops.gt G j) := by
  obtain ⟨b, hb⟩ := bd_m c
  have k2 := hD.lt; have k3 := dn_mem (M := M)
  obtain ⟨r, hr⟩ := fin2_ex (R := fun x y => (Ops.mem x c ∧ Ops.mem y c) ∧ S.lt x y) (by dn) b fun x y g => ⟨hb _ g.1.1, hb _ g.1.2⟩
  obtain ⟨G, h1, h2⟩ := srt_c c r (fun x _ g => hL.irr _ ((hr _ _).1 g).2)
    (fun x y z hx hy hz g g' => (hr _ _).2 ⟨⟨hx, hz⟩, hL.tr _ _ _ ((hr _ _).1 g).2 ((hr _ _).1 g').2⟩)
    (fun x y hx hy => (hL.tot _ _ (hc _ hx) (hc _ hy)).imp_right (Or.imp (fun g => (hr _ _).2 ⟨⟨hx, hy⟩, g⟩) fun g => (hr _ _).2 ⟨⟨hy, hx⟩, g⟩))
  exact ⟨G, fun x => ⟨(h1 x).1, (h1 x).2⟩, fun i j hij hj => ((hr _ _).1 (h2 i j hij hj)).2⟩

/-- Free numbers. -/
def Fre (K : Sr (Num M)) : Prop := ∀ b, ∃ x, below b x ∧ ¬ K.E x
theorem new_ex (hK : Dn₁ K.E) (h : Fre K) (n : Num M) :
    ∃ w, Ops.ln w = n ∧ (∀ x, Ops.mem x w → ¬ K.E x) ∧ ∀ i j, below i j → below j (Ops.ln w) → ¬ Ops.gt w i = Ops.gt w j := by
  have lt := dn_below (M := M)
  have ex : ∀ a, ∃ x, (below a x ∧ ¬ K.E x) ∧ ∀ y, below y x → ¬ (below a y ∧ ¬ K.E y) := fun a =>
    Dn₁.least (R := fun x => below a x ∧ ¬ K.E x) (by have c := Dt.const (Cx.nil M).more a; exact .and (Dn.rel₂ lt c (.last _)) (Dn.rel₁ hK (.last _)).not) (h a)
  choose g g1 g2 using ex
  have dg : Dt₁ g := by
    have k : Dn₂ fun a x => (below a x ∧ ¬ K.E x) ∧ ∀ y, below y x → ¬ (below a y ∧ ¬ K.E y) := by dn
    refine Dn.congr k fun u => ⟨fun e => ?_, fun e => ?_⟩
    · rcases num_tri u.2 (g u.1.2) with k | k | k
      · exact absurd e.1 (g2 _ _ k)
      · exact k
      · exact absurd (g1 _) (e.2 _ k)
    · have e : u.2 = g u.1.2 := e
      rw [e]; exact ⟨g1 _, g2 _⟩
  have dg2 : Dt₂ fun (n a : Num M) => g a := Dt.fn₁ dg (.last _)
  obtain ⟨s, s1, s2, s3⟩ := rec_ex dg2 (g (zero M))
  have nE : ∀ i, ¬ K.E (s i) := Dn₁.ind (R := fun i => ¬ K.E (s i)) (by dn) (s2 ▸ (g1 _).2) fun i _ => by rw [s3]; exact (g1 _).2
  have mono : ∀ i j, below i j → below (s i) (s j) := fun i => Dn₁.ind (R := fun j => below i j → below (s i) (s j))
    (by have c := Dt.const (Cx.nil M).more i; exact .imp (Dn.rel₂ lt c (.last _)) (Dn.rel₂ lt (.fn₁ s1 c) (.fn₁ s1 (.last _))))
    (fun k => absurd k (not_below_zero _)) fun j ih k => by
      rw [s3]
      rcases below_succ.1 k with k | rfl
      · exact lt_tr _ _ _ (ih k) (g1 _).1
      · exact (g1 _).1
  obtain ⟨w, w1, w2⟩ := seq_ex s1 n
  have w1 : Ops.ln w = n := w1
  have w2 : ∀ i, below i n → Ops.gt w i = s i := w2
  refine ⟨w, w1, fun x hx => ?_, fun i j hij hj e => ?_⟩
  · obtain ⟨i, h1, rfl⟩ := (mem_pl _ _).1 hx
    rw [w2 _ (w1 ▸ h1)]; exact nE i
  · rw [w2 j (w1 ▸ hj), w2 i (w1 ▸ lt_tr _ _ _ hij hj)] at e
    exact num_irr _ (e ▸ mono _ _ hij)

/-! ### 2. Templates and realizations -/

/-- V is a template: the relations are asked for its new points only. -/
structure Tw (V : Num M) : Prop where
  w1 : ∀ x t, p1 V x t → nw V x
  w2 : ∀ x y, p2 V x y → nw V x ∧ nw V y
  wx : ∀ x y, px V x y → ¬ nw V x ∧ nw V y
/-- The parameters. -/
def Pm (V x : Num M) : Prop := ¬ nw V x ∧ ((∃ y, px V x y) ∨ ∃ y t i, p1 V y t ∧ below i (Ops.ln t) ∧ Ops.gt t i = x)
/-- f realizes V in S. -/
structure Rl (S : Sr (Num M)) (V : Num M) (f : Num M → Num M) : Prop where
  E : ∀ x, nw V x → S.E (f x)
  lt : ∀ x y, ql V x y → S.lt (f x) (f y)
  r1 : ∀ x t, p1 V x t → S.R1 (f x) (mp f t)
  r2 : ∀ x y, p2 V x y → S.R2 (f x) (f y)
  rx : ∀ x y, px V x y → S.R2 (f x) (f y)
  fx : ∀ x, Pm V x → f x = x
/-- f is a copy of V below a and above H. -/
def Cp (S : Sr (Num M)) (V a H : Num M) (f : Num M → Num M) : Prop :=
  Dt₁ f ∧ Rl S V f ∧ ∀ x, nw V x → S.lt (f x) a ∧ ∀ h, Ops.mem h H → S.lt h (f x)
/-- V has copies cofinally below a. -/
def Cof (S : Sr (Num M)) (V a : Num M) : Prop := ∀ H, (∀ h, Ops.mem h H → S.lt h a) → ∃ f, Cp S V a H f
def Ref1 (S : Sr (Num M)) (a b : Num M) : Prop :=
  ∀ V f, Tw V → (∀ x, Pm V x → S.lt x a) → Dt₁ f → Rl S V f → (∀ x, nw V x → le' S a (f x) ∧ LL S.lt (Ops.sg (f x)) b) →
    (∀ x t, p1 V x t → LL S.lt (mp f t) b) → Cof S V a
def Ref2 (S : Sr (Num M)) (a b : Num M) : Prop :=
  ∀ V f, Tw V → (∀ x, Pm V x → S.lt x a) → Dt₁ f → Rl S V f → (∀ x, nw V x → le' S a (f x) ∧ S.lt (f x) b) →
    ∀ H, (∀ h, Ops.mem h H → S.lt h a) → ∃ f', Cp S V a H f' ∧ ∀ x, nw V x → S.R1 (f x) (Ops.sg b) → S.R1 (f' x) (Ops.sg a)
def Up (S : Sr (Num M)) (a b : Num M) : Prop := ∀ V, Tw V → (∀ x, Pm V x → S.lt x a) → Cof S V a → Cof S V b

theorem dt_comp (hθ : Dt₁ θ) (hf : Dt₁ f) : Dt₁ fun x => θ (f x) := show Dt (Cx.nil M).more fun d => θ (f d.2) from .fn₁ hθ (.fn₁ hf (.last _))
theorem dn_pm (V : Num M) : Dn₁ (Pm V) := by
  have a := dn_mem (M := M); have a1 := dt_pr (M := M); have a2 := dt_ln (M := M); have a3 := dt_gt (M := M)
  have c1 := dt_cp (M := M) 1; have c2 := dt_cp (M := M) 2; have c4 := dt_cp (M := M) 4
  unfold Pm nw px p1; dn
theorem pm_ex (V : Num M) : ∃ F, ∀ x, Ops.mem x F ↔ Pm V x := by
  obtain ⟨b, hb⟩ := bd_x V
  obtain ⟨b', hb'⟩ := bd_1 V
  obtain ⟨c, c1, c2⟩ := mx_ex b b'
  obtain ⟨F, hF⟩ := fin_ex (dn_pm V) c
  refine ⟨F, fun x => (hF x).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨-, ⟨y, g⟩ | ⟨y, t, i, g1, g2, rfl⟩⟩
  · exact lt_tr _ _ _ (lt_tr _ _ _ (lt_sg _) (hb _ _ g)) c1
  · exact lt_tr _ _ _ (lt_tr _ _ _ (lt_sg _) (hb' _ _ g1 _ g2)) c2
theorem bd_t : ∀ V : Num M, ∃ b, ∀ x t, p1 V x t → below t b := trG (fun α o => ∀ V : α, ∃ b, ∀ x t, p1 V x t → o.lt t b) (by tp) fun V =>
  ⟨(L (QiOutside.gt V 2)).sum + 1, fun x t h => Nat.lt_succ_of_le ((Nat.right_le_pair x t).trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ h))⟩
theorem tg_ex (V : Num M) : ∃ U, ∀ t, Ops.mem t U ↔ ∃ x, p1 V x t := by
  obtain ⟨b, hb⟩ := bd_t V
  have a := dn_mem (M := M); have a1 := dt_pr (M := M); have c2 := dt_cp (M := M) 2
  obtain ⟨U, hU⟩ := fin_ex (R := fun t => ∃ x, p1 V x t) (by unfold p1; dn) b
  exact ⟨U, fun t => (hU t).trans (and_iff_right_of_imp fun ⟨x, h⟩ => hb x t h)⟩
theorem im_iff (hf : Dt₁ f) (c x : Num M) : Ops.mem x (mp f c) ↔ ∃ y, Ops.mem y c ∧ f y = x := by
  refine ⟨fun h => ?_, fun ⟨y, h, e⟩ => e ▸ mem_im hf _ _ h⟩
  obtain ⟨i, h1, h2⟩ := (mem_pl _ _).1 h
  rw [mp_ln hf] at h1; rw [mp_gt hf _ h1] at h2
  exact ⟨_, (mem_pl _ _).2 ⟨i, h1, rfl⟩, h2⟩

/-- **A copy of the image of a realization is a realization.** -/
theorem full_copy (hV : Tw V) (r : Rl S V f) (hf : Dt₁ f) (hθ : Dt₁ θ) (hF : ∀ x, Pm V x → Ops.mem x F) (hG : ∀ x, nw V x → Ops.mem (f x) G)
    (hU : ∀ x t, p1 V x t → Ops.mem (mp f t) U) (k : Kp S S' F G U θ) : Rl S' V fun x => θ (f x) := by
  refine ⟨fun x hx => k.E _ (hG x hx), fun x y h => ?_, fun x t h => ?_, fun x y h => ?_, fun x y h => ?_, fun x h => ?_⟩
  · obtain ⟨i, j, h1, h2, h3, h4⟩ := id h
    exact k.lt _ _ (.inr (hG _ ((mem_pl _ _).2 ⟨i, lt_tr _ _ _ h1 h2, h3⟩))) (hG _ ((mem_pl _ _).2 ⟨j, h2, h4⟩)) (r.lt _ _ h)
  · rw [← mp_mp hθ hf (dt_comp hθ hf)]
    refine k.r1 _ _ (hG _ (hV.w1 _ _ h)) (.inl (hU _ _ h)) (fun i hi => ?_) (r.r1 _ _ h)
    rw [mp_ln hf] at hi; rw [mp_gt hf _ hi]
    by_cases n : nw V (Ops.gt t i)
    · exact .inr (hG _ n)
    · have p : Pm V (Ops.gt t i) := ⟨n, .inr ⟨x, t, i, h, hi, rfl⟩⟩
      rw [r.fx _ p]; exact .inl (hF _ p)
  · exact k.r2 _ _ (.inr (hG _ (hV.w2 _ _ h).1)) (hG _ (hV.w2 _ _ h).2) (r.r2 _ _ h)
  · have p : Pm V x := ⟨(hV.wx _ _ h).1, .inl ⟨y, h⟩⟩
    refine k.r2 _ _ (.inl ?_) (hG _ (hV.wx _ _ h).2) (r.rx _ _ h)
    rw [r.fx _ p]; exact hF _ p
  · show θ (f x) = x
    rw [r.fx _ h, k.fx _ (hF _ h)]

/-! ### 3. One step -/

/-- After the task the new points are a copy of G, directly below d, with the marks. -/
theorem ins_copy (hL : LinS K) {w : Num M} (h : Dat K d G w F m) (hV : Tsk K d G w F U m V) (hO : Ok K V) :
    Kp K (Ins K V) F G U (rn G w) ∧ ∀ g, Ops.mem g G → (Ins K V).lt (rn G w g) d ∧ (∀ y, K.lt y d → (Ins K V).lt y (rn G w g)) ∧
      (m g → (Ins K V).R1 (rn G w g) (Ops.sg d)) := by
  have R := ins_rea_M (K := K) (V := V) hO
  refine ⟨⟨fun x => rn_F hL h, fun g hg => .inr (nwG hL h hV hg), fun x g hx hg => (rn_lt hL h hV hx (.inr hg)).2, ?_, ?_⟩, ?_⟩
  · exact fun g s hg hs h1 h2 => (R _).1 _ ((hV.t1 _ _).2 ⟨g, s, ⟨hg, hs, h1, h2⟩, rfl, rfl⟩)
  · rintro x g (hx | hx) hg k
    · rw [rn_F hL h hx]; exact (R _).2.2.1 _ ((hV.tx _ _).2 ⟨g, ⟨hx, hg, k⟩, rfl⟩)
    · exact (R _).2.1 _ ((hV.t2 _ _).2 ⟨x, g, ⟨hx, hg, k⟩, rfl, rfl⟩)
  · intro g hg
    have n := nwG hL h hV hg
    have c := hV.c0
    refine ⟨.inr (.inr (.inl ⟨n, .inl c.symm⟩)), fun y hy => .inr (.inl ⟨n, by rw [c]; exact hy⟩), fun hm => ?_⟩
    have := (R _).2.2.2 ((hV.tm _).2 ⟨g, ⟨hg, hm⟩, rfl⟩)
    rwa [c] at this

/-- What a successful step gives: an allowed task Q at d, of the form `Tsk`, and after it a copy of V directly below d. -/
def Got (K : Sr (Num M)) (V d F : Num M) (f : Num M → Num M) (m : Num M → Prop) : Prop :=
  ∃ Q G w U, (∀ x, Ops.mem x G ↔ ∃ y, nw V y ∧ f y = x) ∧ (∀ s, Ops.mem s U ↔ ∃ t, (∃ x, p1 V x t) ∧ mp f t = s) ∧ Dat K d G w F m ∧ Tsk K d G w F U m Q ∧ Ok K Q ∧
    ∃ f', Dt₁ f' ∧ Rl (Ins K Q) V f' ∧ ∀ x, nw V x → (Ins K Q).lt (f' x) d ∧ (∀ y, K.lt y d → (Ins K Q).lt y (f' x)) ∧ (m (f x) → (Ins K Q).R1 (f' x) (Ops.sg d))

theorem step (hD : DnS K) (hW : Lw K) (hL : LinS K) (fr : Fre K) (hV : Tw V) (hf : Dt₁ f) (r : Rl K V f) (hm : Dn₁ m) (hF : ∀ x, Pm V x → Ops.mem x F) (F1 : ∀ x, Ops.mem x F → K.lt x d)
    (dat : ∀ G w, Geo K d G w F → (∀ g, Ops.mem g G → ∃ y, nw V y ∧ f y = g) → Dat K d G w F m) : Got K V d F f m := by
  have im := fun x => im_iff hf (Ops.cp 1 V) x
  obtain ⟨G, g1, g2⟩ := srt hD hL (mp f (Ops.cp 1 V)) fun x hx => by obtain ⟨y, h1, rfl⟩ := (im x).1 hx; exact r.E _ h1
  have hG : ∀ x, Ops.mem x G ↔ ∃ y, nw V y ∧ f y = x := fun x => (g1 x).trans (im x)
  obtain ⟨w, w1, w2, w3⟩ := new_ex hD.E fr (Ops.ln G)
  obtain ⟨U₀, hU₀⟩ := tg_ex V
  have geo : Geo K d G w F := ⟨g2, fun g hg => by obtain ⟨y, h1, rfl⟩ := (hG g).1 hg; exact r.E _ h1, w1, w2, w3, F1⟩
  have h := dat G w geo fun g hg => (hG g).1 hg
  obtain ⟨Q, hQ⟩ := task_ex (w := w) hD hm (h.gi hL) d F (mp (mp f) U₀)
  have hO := task_ok hW hL h hQ
  obtain ⟨c1, c2⟩ := ins_copy hL h hQ hO
  have hU : ∀ s, Ops.mem s (mp (mp f) U₀) ↔ ∃ t, (∃ x, p1 V x t) ∧ mp f t = s := fun s => (im_iff (dt_mp hf) _ _).trans (exists_congr fun t => and_congr_left fun _ => hU₀ t)
  have dr := dt_rn (w := w) (h.gi hL)
  have gG : ∀ x, nw V x → Ops.mem (f x) G := fun x hx => (hG _).2 ⟨x, hx, rfl⟩
  exact ⟨Q, G, w, _, hG, hU, h, hQ, hO, _, dt_comp dr hf, full_copy hV r hf dr hF gG (fun x t p => (hU _).2 ⟨t, ⟨x, p⟩, rfl⟩) c1, fun x hx => c2 _ (gG x hx)⟩

section rules
variable (hD : DnS K) (hW : Lw K) (hL : LinS K) (fr : Fre K) (hV : Tw V) (hf : Dt₁ f) (r : Rl K V f)
include hD hW hL fr hV hf r

/-- **Downward reflection, relation 1.** -/
theorem rule_d1 (hab : K.R1 a b) (hP : ∀ x, Pm V x → K.lt x a) (hfb : ∀ x, nw V x → le' K a (f x) ∧ LL K.lt (Ops.sg (f x)) b) : ∃ F, Got K V a F f fun _ => False := by
  obtain ⟨F, hF⟩ := pm_ex V
  exact ⟨F, step hD hW hL fr hV hf r (Dn.const _ _) (fun x => (hF x).2) (fun x hx => hP x ((hF x).1 hx)) fun G w geo hG => dat_d1 hW hL geo hab fun g hg => by
    obtain ⟨y, h1, rfl⟩ := hG g hg; exact hfb y h1⟩

/-- **Downward reflection, relation 2.** B is a finite set of points through which all relations 2 to a and to the points of the copy go. -/
theorem rule_d2 (hab : K.R2 a b) (hP : ∀ x, Pm V x → K.lt x a) (hfb : ∀ x, nw V x → le' K a (f x) ∧ K.lt (f x) b) {B : Num M} (hB1 : ∀ y, Ops.mem y B → K.lt y a)
    (hB : ∀ x y, nw V y → K.R2 x a → K.R2 x (f y) → ∃ z, Ops.mem z B ∧ (z = x ∨ K.R2 x z) ∧ K.R2 z (f y)) : ∃ F, Got K V a F f fun g => K.R1 g (Ops.sg b) := by
  obtain ⟨F₀, hF₀⟩ := pm_ex V
  obtain ⟨b1, hb1⟩ := bd_m F₀
  obtain ⟨b2, hb2⟩ := bd_m B
  obtain ⟨c, c1, c2⟩ := mx_ex b1 b2
  have q := dn_mem (M := M)
  obtain ⟨F, hF⟩ := fin_ex (R := fun x => Ops.mem x F₀ ∨ Ops.mem x B) (by dn) c
  have hF : ∀ x, Ops.mem x F ↔ Ops.mem x F₀ ∨ Ops.mem x B := fun x => (hF x).trans (and_iff_right_of_imp fun h => h.elim (fun h => lt_tr _ _ _ (hb1 _ h) c1) fun h => lt_tr _ _ _ (hb2 _ h) c2)
  have h1 := hD.R1; have h2 := dt_sg (M := M)
  refine ⟨F, step hD hW hL fr hV hf r (by dn) (fun x hx => (hF x).2 (.inl ((hF₀ x).2 hx))) (fun x hx => ((hF x).1 hx).elim (fun hx => hP x ((hF₀ x).1 hx)) (hB1 x)) fun G w geo hG => ?_⟩
  refine dat_d2 hW hL geo hab (fun g hg => by obtain ⟨y, h1, rfl⟩ := hG g hg; exact hfb y h1) fun x g hg k1 k2 => ?_
  obtain ⟨y, h1, rfl⟩ := hG g hg
  obtain ⟨z, z1, z2, z3⟩ := hB x y h1 k1 k2
  exact ⟨z, (hF z).2 (.inr z1), z2, z3⟩

/-- **A copy put below b**, if its relations 2 from the parameters hold for b, too. -/
theorem rule_up (hb : K.E b) (hP : ∀ x, Pm V x → K.lt x b) (hPf : ∀ x y, Pm V x → nw V y → K.lt x (f y)) (h6 : ∀ x y, Pm V x → nw V y → K.R2 x (f y) → K.R2 x b) :
    ∃ F, Got K V b F f fun _ => False := by
  obtain ⟨F, hF⟩ := pm_ex V
  exact ⟨F, step hD hW hL fr hV hf r (Dn.const _ _) (fun x => (hF x).2) (fun x hx => hP x ((hF x).1 hx)) fun G w geo hG => dat_up hb geo
    (fun x g hx hg => by obtain ⟨y, h1, rfl⟩ := hG g hg; exact hPf x y ((hF x).1 hx) h1)
    (fun x g hx hg => by obtain ⟨y, h1, rfl⟩ := hG g hg; exact h6 x y ((hF x).1 hx) h1)⟩

/-- **Upward reflection.** P are the points of an earlier stage; a copy of V came later, directly below the point a of P; a ⊏₂ b. -/
theorem rule_u {P : Num M → Prop} (hP : HisM K P) (ha : P a) (hab : K.R2 a b) (hpa : ∀ x, Pm V x → P x ∧ K.lt x a) (hfa : ∀ y, nw V y → K.lt (f y) a ∧ ∀ z, P z → K.lt z a → K.lt z (f y)) :
    ∃ F, Got K V b F f fun _ => False := by
  obtain ⟨-, bE, lt⟩ := hW.s2 _ _ hab
  refine rule_up hD hW hL fr hV hf r bE (fun x hx => hL.tr _ _ _ (hpa x hx).2 lt) (fun x y hx hy => (hfa y hy).2 _ (hpa x hx).1 (hpa x hx).2) fun x y hx hy k => ?_
  exact hW.tr2 _ _ _ ((hP.2 a (f y) x ha (r.E _ hy) (hfa y hy).1 (hfa y hy).2 (hpa x hx).1).2 k) hab
end rules

/-- The finite set B for `rule_d2`, if K is N with finitely many new points. -/
theorem bas_ex {N : Sr (Num M)} (hD : DnS K) (hN : DnS N) (h : InvM N K) {Z : Num M} (hZ : ∀ x, K.E x → N.E x ∨ Ops.mem x Z) (ha : K.E a) (na : ¬ N.E a) :
    ∃ B, (∀ y, Ops.mem y B → K.lt y a) ∧ ∀ x y, ¬ N.E y → K.R2 x a → K.R2 x y → ∃ z, Ops.mem z B ∧ (z = x ∨ K.R2 x z) ∧ K.R2 z y := by
  obtain ⟨b, hb⟩ := h.bas
  obtain ⟨b', hb'⟩ := bd_m Z
  obtain ⟨c, c1, c2⟩ := mx_ex b b'
  have k := hD.lt
  obtain ⟨B, hB⟩ := fin_ex (R := fun x => K.lt x a) (by exact Dn.rel₂ k (.last _) (.const _ a)) c
  refine ⟨B, fun y hy => ((hB y).1 hy).2, fun x y ny h1 h2 => ?_⟩
  obtain ⟨xE, -, xa⟩ := h.laws.s2 _ _ h1
  rcases hZ x xE with hx | hx
  · obtain ⟨z, z1, z2, z3, z4⟩ := hb x y hx ny h2
    exact ⟨z, (hB z).2 ⟨lt_tr _ _ _ z1 c1, h.up _ _ z2 ha na⟩, z3.imp_right (h.a2 _ _ z2).2, z4⟩
  · exact ⟨x, (hB x).2 ⟨lt_tr _ _ _ (hb' _ hx) c2, xa⟩, .inl rfl, h2⟩

/-! ### 4. Relation 2 reflects along compositions -/

theorem LL_low {r : Num M → Num M → Prop} {l h : Num M} (g : ∀ i, below i (Ops.ln l) → r (Ops.gt l i) h) : LL r l (Ops.sg h) := by
  obtain ⟨z, h1, h2, -⟩ := sg_pl h
  refine ⟨z, fun j hj => absurd hj (h1 j), h2, ?_⟩
  rcases num_tri z (Ops.ln l) with k | k | k
  · exact .inr ⟨k, by rw [gt_sg _ _ h2]; exact g z k⟩
  · exact .inl k
  · exact absurd k (h1 _)

theorem ref2_trans_M (hD : DnS S) (hW : Lw S) (hL : LinS S) (hah : S.R2 a h) (hhb : S.R2 h b) (h1 : Ref2 S a h) (h2 : Ref2 S h b) : Ref2 S a b := by
  classical
  intro V f hV hP hf r hfb H hH
  obtain ⟨aE, hE, ah⟩ := hW.s2 _ _ hah
  obtain ⟨-, bE, hb⟩ := hW.s2 _ _ hhb
  obtain ⟨F₀, hF₀⟩ := pm_ex V
  obtain ⟨U₀, hU₀⟩ := tg_ex V
  have im := fun x => im_iff hf (Ops.cp 1 V) x
  have q := dn_mem (M := M); have k2 := hD.lt
  -- the points below h, and those from h on
  obtain ⟨b1, hb1⟩ := bd_m F₀
  obtain ⟨b2, hb2⟩ := bd_m (mp f (Ops.cp 1 V))
  obtain ⟨c, c1, c2⟩ := mx_ex b1 b2
  have dl : Dn₁ fun x => S.lt x h := Dn.rel₂ k2 (.last _) (.const _ h)
  obtain ⟨F, hF⟩ := fin_ex (R := fun x => Ops.mem x F₀ ∨ (Ops.mem x (mp f (Ops.cp 1 V)) ∧ S.lt x h)) (.or (Dn.rel₂ q (.last _) (.const _ _)) (.and (Dn.rel₂ q (.last _) (.const _ _)) dl)) c
  have hF : ∀ x, Ops.mem x F ↔ Pm V x ∨ ((∃ y, nw V y ∧ f y = x) ∧ S.lt x h) := fun x => ((hF x).trans (and_iff_right_of_imp fun h =>
    h.elim (fun h => lt_tr _ _ _ (hb1 _ h) c1) fun h => lt_tr _ _ _ (hb2 _ h.1) c2)).trans (or_congr (hF₀ x) (and_congr_left fun _ => im x))
  obtain ⟨G₀, hG₀⟩ := fin_ex (R := fun x => Ops.mem x (mp f (Ops.cp 1 V)) ∧ ¬ S.lt x h) (.and (Dn.rel₂ q (.last _) (.const _ _)) dl.not) b2
  have hG₀ : ∀ x, Ops.mem x G₀ ↔ (∃ y, nw V y ∧ f y = x) ∧ ¬ S.lt x h := fun x => ((hG₀ x).trans (and_iff_right_of_imp fun h => hb2 _ h.1)).trans (and_congr_left fun _ => im x)
  obtain ⟨G, g1, g2⟩ := srt hD hL G₀ fun x hx => by obtain ⟨⟨y, k1, rfl⟩, -⟩ := (hG₀ x).1 hx; exact r.E _ k1
  have hG : ∀ x, Ops.mem x G ↔ (∃ y, nw V y ∧ f y = x) ∧ ¬ S.lt x h := fun x => (g1 x).trans (hG₀ x)
  have hFl : ∀ x, Ops.mem x F → S.lt x h := fun x hx => ((hF x).1 hx).elim (fun hx => hL.tr _ _ _ (hP x hx) ah) fun hx => hx.2
  have hGl : ∀ x, Ops.mem x G → le' S h x := fun x hx => by
    obtain ⟨⟨y, k1, rfl⟩, k2⟩ := (hG x).1 hx
    rcases hL.tot _ _ hE (r.E _ k1) with e | e | e
    · exact .inl e.symm
    · exact .inr e
    · exact absurd e k2
  have FG : ∀ x, Ops.mem x F → ¬ Ops.mem x G := fun x hx hx' => ((hG x).1 hx').2 (hFl x hx)
  -- the template of the upper points; its names are the points
  let U := mp (mp f) U₀
  have hU : ∀ s, Ops.mem s U ↔ ∃ t, (∃ x, p1 V x t) ∧ mp f t = s := fun s => (im_iff (dt_mp hf) _ _).trans (exists_congr fun t => and_congr_left fun _ => hU₀ t)
  have gi : ∀ i j, below i j → below j (Ops.ln G) → ¬ Ops.gt G i = Ops.gt G j := fun i j hij hj e => hL.irr _ (e ▸ g2 i j hij hj)
  obtain ⟨W, w0, w1, t1, t2, tx, tm⟩ := task_ex (w := G) (m := fun _ => False) hD (Dn.const _ _) gi h F U
  have rI : rn G G = fun x => x := funext fun x => by
    by_cases k : Ops.mem x G
    · obtain ⟨i, k1, rfl⟩ := (mem_pl _ _).1 k; exact rn_new gi k1
    · exact rn_old k
  have dI : Dt₁ fun x : Num M => x := Dt.last _
  have mI : ∀ l : Num M, mp (fun x => x) l = l := fun l => mp_id dI fun _ _ => rfl
  rw [rI] at t1 t2 tx
  have nW : ∀ x, nw W x ↔ Ops.mem x G := fun x => by unfold nw; rw [w1]
  have wW : Tw W := by
    refine ⟨fun x t k => ?_, fun x y k => ?_, fun x y k => ?_⟩
    · obtain ⟨g, s, ⟨k1, -⟩, rfl, -⟩ := (t1 _ _).1 k; exact (nW _).2 k1
    · obtain ⟨g, g', ⟨k1, k2, -⟩, rfl, rfl⟩ := (t2 _ _).1 k; exact ⟨(nW _).2 k1, (nW _).2 k2⟩
    · obtain ⟨g, ⟨k1, k2, -⟩, rfl⟩ := (tx _ _).1 k; exact ⟨fun k => FG _ k1 ((nW _).1 k), (nW _).2 k2⟩
  have pW : ∀ x, Pm W x → Ops.mem x F := by
    rintro x ⟨k, ⟨y, k'⟩ | ⟨y, t, i, k1, k2, rfl⟩⟩
    · obtain ⟨g, ⟨k1, -⟩, -⟩ := (tx _ _).1 k'; exact k1
    · obtain ⟨g, s, ⟨-, -, k3, -⟩, rfl, rfl⟩ := (t1 _ _).1 k1
      rw [mI] at k2 k ⊢
      exact (k3 i k2).resolve_right fun e => k ((nW _).2 e)
  have rW : Rl S W fun x => x := by
    refine ⟨fun x k => ?_, fun x y k => ?_, fun x t k => ?_, fun x y k => ?_, fun x y k => ?_, fun _ _ => rfl⟩
    · obtain ⟨⟨y, k1, rfl⟩, -⟩ := (hG x).1 ((nW _).1 k); exact r.E _ k1
    · obtain ⟨i, j, k1, k2, rfl, rfl⟩ := k; rw [w1] at k2 ⊢; exact g2 _ _ k1 k2
    · obtain ⟨g, s, ⟨-, -, -, k1⟩, rfl, rfl⟩ := (t1 _ _).1 k; rw [mI, mI]; exact k1
    · obtain ⟨g, g', ⟨-, -, k1⟩, rfl, rfl⟩ := (t2 _ _).1 k; exact k1
    · obtain ⟨g, ⟨-, -, k1⟩, rfl⟩ := (tx _ _).1 k; exact k1
  obtain ⟨H', hH'⟩ := mem_ex.2 F a
  obtain ⟨θ₀, ⟨d0, r0, l0⟩, m0⟩ := h2 W _ wW (fun x hx => hFl _ (pW x hx)) dI rW (fun x hx => by
      have hx := (nW x).1 hx
      obtain ⟨⟨y, k1, rfl⟩, -⟩ := (hG x).1 hx
      exact ⟨hGl _ hx, (hfb y k1).2⟩) H' fun x hx => ((hH' x).1 hx).elim (hFl x) fun e => e ▸ ah
  -- the map that moves the upper points
  let θ : Num M → Num M := fun x => if Ops.mem x G then θ₀ x else x
  have θG : ∀ x, Ops.mem x G → θ x = θ₀ x := fun x hx => if_pos hx
  have θF : ∀ x, Ops.mem x F → θ x = x := fun x hx => if_neg (FG x hx)
  have dθ : Dt₁ θ := by
    have k : Dn₂ fun x y => (Ops.mem x G ∧ y = θ₀ x) ∨ (¬ Ops.mem x G ∧ y = x) := by dn
    refine Dn.congr k fun u => ?_
    show _ ↔ u.2 = θ u.1.2
    by_cases e : Ops.mem u.1.2 G
    · rw [θG _ e]; exact ⟨fun k => k.elim (fun k => k.2) fun k => absurd e k.1, fun k => .inl ⟨e, k⟩⟩
    · rw [show θ u.1.2 = u.1.2 from if_neg e]; exact ⟨fun k => k.elim (fun k => absurd k.1 e) fun k => k.2, fun k => .inr ⟨e, k⟩⟩
  have cl : ∀ y, nw V y → Ops.mem (f y) F ∨ Ops.mem (f y) G := fun y hy => by
    by_cases k : S.lt (f y) h
    · exact .inl ((hF _).2 (.inr ⟨⟨y, hy, rfl⟩, k⟩))
    · exact .inr ((hG _).2 ⟨⟨y, hy, rfl⟩, k⟩)
  let A := fun x => Ops.mem x F ∨ Ops.mem x G
  have θh : ∀ x, A x → S.lt (θ x) h := fun x hx => hx.elim (fun hx => by rw [θF x hx]; exact hFl x hx) fun hx => by rw [θG x hx]; exact (l0 x ((nW x).2 hx)).1
  have mono : ∀ x y, A x → A y → S.lt x y → S.lt (θ x) (θ y) := by
    rintro x y (hx | hx) (hy | hy) k
    · rwa [θF x hx, θF y hy]
    · rw [θF x hx, θG y hy]; exact (l0 y ((nW y).2 hy)).2 x ((hH' x).2 (.inl hx))
    · exact absurd (hL.tr _ _ _ k (hFl y hy)) ((hG x).1 hx).2
    · rw [θG x hx, θG y hy]
      obtain ⟨i, i1, rfl⟩ := (mem_pl _ _).1 hx
      obtain ⟨j, j1, rfl⟩ := (mem_pl _ _).1 hy
      refine r0.lt _ _ ⟨i, j, ?_, by rwa [w1], by rw [w1], by rw [w1]⟩
      rcases num_tri i j with e | rfl | e
      · exact e
      · exact absurd k (hL.irr _)
      · exact absurd (hL.tr _ _ _ k (g2 _ _ e i1)) (hL.irr _)
  have θE : ∀ x, A x → S.E (θ x) := fun x hx => (hL.s _ _ (θh x hx)).1
  have mG : ∀ x, Ops.mem x (mp f (Ops.cp 1 V)) → A x := fun x hx => by obtain ⟨y, k1, rfl⟩ := (im x).1 hx; exact cl y k1
  have mF : ∀ x, Ops.mem x F₀ → Ops.mem x F := fun x hx => (hF x).2 (.inl ((hF₀ x).1 hx))
  have mA : ∀ x, Ops.mem x F₀ ∨ Ops.mem x (mp f (Ops.cp 1 V)) → A x := fun x hx => hx.elim (fun hx => .inl (mF x hx)) (mG x)
  have kp : Kp S S F₀ (mp f (Ops.cp 1 V)) U θ := by
    refine ⟨fun x hx => θF x (mF x hx), fun g hg => θE g (mG g hg), fun x g hx hg => mono x g (mA x hx) (mG g hg), ?_, ?_⟩
    · intro g s hg hs he hR
      obtain ⟨-, s2, s3⟩ := hW.s1 _ _ hR
      have he := fun i hi => mA _ (he i hi)
      rcases mG g hg with k | k
      · rw [θF g k]
        by_cases e : ∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F
        · rwa [mp_id dθ fun i hi => θF _ (e i hi)]
        · push Not at e
          obtain ⟨i, i1, i2⟩ := e
          have i3 := hGl _ ((he i i1).resolve_left i2)
          -- so [h] ≤ s
          have le : LE S.lt (Ops.sg h) s := by
            obtain ⟨z, z1, -, -⟩ := sg_pl h
            have zl : below z (Ops.ln s) := by rcases num_tri z i with k | rfl | k; exacts [lt_tr _ _ _ k i1, i1, absurd k (z1 _)]
            refine LE_sg z1 zl ?_
            have m := hd_max s2 ⟨z, z1, zl, rfl⟩ i1
            rcases m with m | m
            · rwa [m] at i3
            · exact .inr (i3.elim (fun e => e ▸ m) fun i3 => hL.tr _ _ _ i3 m)
          have k3 : S.R1 g (Ops.sg h) := hW.cutR hL hR (hFl _ k) le
          refine hW.btw _ _ _ k3 ⟨fun i hi => ?_, fun i j hj hij => ?_⟩ ?_ (.inr (LL_low fun i hi => ?_))
          · rw [mp_ln dθ] at hi; rw [mp_gt dθ _ hi]; exact θE _ (he i hi)
          · rw [mp_ln dθ] at hj
            rw [mp_gt dθ _ hj, mp_gt dθ _ (lt_tr _ _ _ hij hj)]
            exact (s2.2 i j hj hij).imp (congrArg θ) (mono _ _ (he j hj) (he i (lt_tr _ _ _ hij hj)))
          · have := mp_LL (r' := S.lt) dθ (fun i hi hj => mono _ _ (by rw [gt_sg _ _ hi]; exact .inl k) (he i hj)) s3
            rwa [mp_sg dθ, θF g k] at this
          · rw [mp_ln dθ] at hi; rw [mp_gt dθ _ hi]; exact θh _ (he i hi)
      · rw [θG g k]
        have hs' : Ops.mem s U ∨ ∃ g', Ops.mem g' G ∧ s = Ops.sg g' := by
          refine hs.imp_right ?_
          rintro ⟨g', a1, rfl⟩
          -- g' is not below g, so it is an upper point
          exact ⟨g', (mG g' a1).resolve_left fun e => ((hG g).1 k).2 (hL.tr _ _ _ (LL_sg.1 s3) (hFl _ e)), rfl⟩
        have k' : p1 W g s := (t1 _ _).2 ⟨g, s, ⟨k, hs', he, hR⟩, rfl, (mI s).symm⟩
        have e : mp θ₀ s = mp θ s := mp_congr d0 dθ fun i hi => by
          rcases he i hi with e | e
          · exact (r0.fx _ ⟨fun n => FG _ e ((nW _).1 n), .inr ⟨g, s, i, k', hi, rfl⟩⟩).trans (θF _ e).symm
          · exact (θG _ e).symm
        rw [← e]; exact r0.r1 _ _ k'
    · intro x g hx hg hR
      have lt := (hW.s2 _ _ hR).2.2
      rcases mG g hg with k | k
      · have : Ops.mem x F := (mA x hx).resolve_right fun e => ((hG x).1 e).2 (hL.tr _ _ _ lt (hFl _ k))
        rwa [θF g k, θF x this]
      · rw [θG g k]
        rcases mA x hx with e | e
        · have k' : px W x g := (tx _ _).2 ⟨g, ⟨e, k, hR⟩, rfl⟩
          have := r0.rx _ _ k'
          rwa [r0.fx x ⟨(wW.wx _ _ k').1, .inl ⟨g, k'⟩⟩, ← θF x e] at this
        · rw [θG x e]; exact r0.r2 _ _ ((t2 _ _).2 ⟨x, g, ⟨e, k, hR⟩, rfl, rfl⟩)
  have r1 : Rl S V fun x => θ (f x) := full_copy hV r hf dθ (fun x => (hF₀ x).2) (fun x hx => (im _).2 ⟨x, hx, rfl⟩) (fun x t k => (hU _).2 ⟨t, ⟨x, k⟩, rfl⟩) kp
  have lo : ∀ x, nw V x → le' S a (θ (f x)) := fun x hx => by
    rcases cl x hx with e | e
    · rw [θF _ e]; exact (hfb x hx).1
    · rw [θG _ e]; exact .inr ((l0 _ ((nW _).2 e)).2 a ((hH' a).2 (.inr rfl)))
  obtain ⟨f', k1, k3⟩ := h1 V _ hV hP (dt_comp dθ hf) r1 (fun x hx => ⟨lo x hx, θh _ (cl x hx)⟩) H hH
  refine ⟨f', k1, fun x hx k => k3 x hx ?_⟩
  show S.R1 (θ (f x)) _
  rcases cl x hx with e | e
  · rw [θF _ e]; exact hW.cutR hL k (hFl _ e) (.inr (LL_sg.2 hb))
  · rw [θG _ e]; exact m0 _ ((nW _).2 e) k

#print axioms rule_d1
#print axioms rule_d2
#print axioms rule_u
#print axioms bas_ex
#print axioms ref2_trans_M
end QiOutside
