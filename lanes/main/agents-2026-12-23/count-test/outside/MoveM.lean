import UpM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**A covering extends over one step** (compare `move_val`, `act_val`). f maps the stage into a target S whose relations reflect; κ gives the values at the new points. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {V f g κ : Num M → Num M} {V₀ W Q F G U B d x y l t w τ n m j a b c H H₀ : Num M} {D : Num M → Prop}

/-! ### 1. Templates for the images -/

theorem dt_ite {P : Num M → Prop} (hP : Dn₁ P) (hf : Dt₁ f) (hg : Dt₁ g) : ∃ h, Dt₁ h ∧ (∀ x, P x → h x = f x) ∧ ∀ x, ¬ P x → h x = g x := by
  classical
  refine ⟨fun x => if P x then f x else g x, ?_, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  have k : Dn₂ fun x y => (P x ∧ y = f x) ∨ (¬ P x ∧ y = g x) := by dn
  refine Dn.congr k fun u => ?_
  show _ ↔ u.2 = if P u.1.2 then f u.1.2 else g u.1.2
  by_cases h : P u.1.2
  · rw [if_pos h]; exact ⟨fun e => e.elim And.right fun e => absurd h e.1, fun e => .inl ⟨h, e⟩⟩
  · rw [if_neg h]; exact ⟨fun e => e.elim (fun e => absurd e.1 h) And.right, fun e => .inr ⟨h, e⟩⟩

/-- The facts of relation 1 on G with lists in U or [g']. -/
def A1 (K : Sr (Num M)) (G F U g s : Num M) : Prop := Ops.mem g G ∧ (Ops.mem s U ∨ ∃ g', Ops.mem g' G ∧ s = Ops.sg g') ∧
  (∀ i, Ops.lt i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G) ∧ K.R1 g s

/-- The template of the facts of K on G and F, with the points renamed by ν. -/
theorem tmp_ex (hK : DnS K) {ν : Num M → Num M} (r : Dt₁ ν) (G F U w : Num M) : ∃ W, Ops.cp 1 W = w ∧ (∀ x t, p1 W x t ↔ ∃ g s, A1 K G F U g s ∧ x = ν g ∧ t = mp ν s) ∧
    (∀ x y, p2 W x y ↔ ∃ g h, (Ops.mem g G ∧ Ops.mem h G ∧ K.R2 g h) ∧ x = ν g ∧ y = ν h) ∧ ∀ x y, px W x y ↔ ∃ z g, (Ops.mem z F ∧ Ops.mem g G ∧ K.R2 z g) ∧ x = ν z ∧ y = ν g := by
  have r' := dt_mp r
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK
  have a := dt_sg (M := M); have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 := dn_mem (M := M); have a4 : Dn₂ (M := M) Ops.lt := dn_below
  obtain ⟨b1, hb1⟩ := bd_m (mp ν G)
  obtain ⟨b2, hb2⟩ := bd_m (mp (mp ν) U)
  obtain ⟨b3, hb3⟩ := bd_m (mp (mp ν) (mp Ops.sg G))
  obtain ⟨b4, hb4⟩ := bd_m (mp ν F)
  obtain ⟨b, k1, k2, k3, k4⟩ := bd4 b1 b2 b3 b4
  have e1 : ∀ g, Ops.mem g G → below (ν g) b := fun g hg => lt_tr _ _ _ (hb1 _ (mem_im r _ _ hg)) k1
  have e4 : ∀ g, Ops.mem g F → below (ν g) b := fun g hg => lt_tr _ _ _ (hb4 _ (mem_im r _ _ hg)) k4
  obtain ⟨c2, q2⟩ := fin2_ex (R := fun x t => ∃ g s, (Ops.mem g G ∧ (Ops.mem s U ∨ ∃ g', Ops.mem g' G ∧ s = Ops.sg g') ∧
    (∀ i, Ops.lt i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G) ∧ K.R1 g s) ∧ x = ν g ∧ t = mp ν s) (by dn) b (by
      rintro x t ⟨g, s, ⟨hg, hs, -, -⟩, rfl, rfl⟩
      refine ⟨e1 g hg, ?_⟩
      rcases hs with hs | ⟨g', hg', rfl⟩
      · exact lt_tr _ _ _ (hb2 _ (mem_im r' _ _ hs)) k2
      · exact lt_tr _ _ _ (hb3 _ (mem_im r' _ _ (mem_im a _ _ hg'))) k3)
  obtain ⟨c3, q3⟩ := fin2_ex (R := fun x y => ∃ g h, (Ops.mem g G ∧ Ops.mem h G ∧ K.R2 g h) ∧ x = ν g ∧ y = ν h) (by dn) b (by
    rintro x y ⟨g, h, ⟨hg, hh, -⟩, rfl, rfl⟩; exact ⟨e1 g hg, e1 h hh⟩)
  obtain ⟨c4, q4⟩ := fin2_ex (R := fun x y => ∃ z g, (Ops.mem z F ∧ Ops.mem g G ∧ K.R2 z g) ∧ x = ν z ∧ y = ν g) (by dn) b (by
    rintro x y ⟨z, g, ⟨hx, hg, -⟩, rfl, rfl⟩; exact ⟨e4 z hx, e1 g hg⟩)
  obtain ⟨W, v0, v1, v2, v3, v4, v5⟩ := mk6 w w c2 c3 c4 w
  refine ⟨W, v1, ?_, ?_, ?_⟩
  · intro x t; unfold p1; rw [v2]; exact q2 x t
  · intro x y; unfold p2; rw [v3]; exact q3 x y
  · intro x y; unfold px; rw [v4]; exact q4 x y

/-- κ gives a copy in S of the facts of K on G; the parameters go where f sends them. -/
structure CpG (K S : Sr (Num M)) (G F U : Num M) (f κ : Num M → Num M) : Prop where
  dt : Dt₁ κ
  fF : ∀ x, Ops.mem x F → κ x = f x
  E : ∀ g, Ops.mem g G → S.E (κ g)
  lt : ∀ i j, below i j → below j (Ops.ln G) → S.lt (κ (Ops.gt G i)) (κ (Ops.gt G j))
  r1 : ∀ g s, A1 K G F U g s → S.R1 (κ g) (mp κ s)
  r2 : ∀ g h, Ops.mem g G → Ops.mem h G → K.R2 g h → S.R2 (κ g) (κ h)
  rx : ∀ z g, Ops.mem z F → Ops.mem g G → K.R2 z g → S.R2 (κ z) (κ g)

theorem fresh (l n : Num M) : ∃ w, Ops.ln w = n ∧ (∀ x, Ops.mem x w → ¬ Ops.mem x l) ∧ Inj w := by
  obtain ⟨b, hb⟩ := bd_m l
  refine new_ex (K := ⟨fun x => Ops.mem x l, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ => False⟩) (Dn.rel₂ dn_mem (.last _) (.const _ _)) (fun c => ?_) n
  obtain ⟨z, h1, h2⟩ := mx_ex b c
  exact ⟨z, h2, fun h => num_irr _ (lt_tr _ _ _ h1 (hb _ h))⟩

/-- **Copies κ and realizations of one template of S are the same thing.** -/
theorem tmp (hK : DnS K) (hf : Dt₁ f) (gi : Inj G) (hd : ∀ x, Ops.mem x F → ¬ Ops.mem x G) (S : Sr (Num M)) (U : Num M) :
    ∃ (W : Num M) (ν : Num M → Num M), Tw W ∧ (∀ x, Pm W x → ∃ z, Ops.mem z F ∧ x = f z) ∧ (∀ y, nw W y ↔ ∃ g, Ops.mem g G ∧ y = ν g) ∧
      (∀ κ, CpG K S G F U f κ → ∃ k, Dt₁ k ∧ Rl S W k ∧ (∀ g, Ops.mem g G → k (ν g) = κ g) ∧ ∀ x u, p1 W x u → ∃ g s, A1 K G F U g s ∧ mp k u = mp κ s) ∧
      ∀ k, Dt₁ k → Rl S W k → ∃ κ, CpG K S G F U f κ ∧ ∀ g, Ops.mem g G → κ g = k (ν g) := by
  have dm := dn_mem (M := M)
  obtain ⟨w, w1, w2, w3⟩ := fresh (mp f F) (Ops.ln G)
  obtain ⟨ν, dν, ν1, ν2⟩ := dt_ite (P := fun x => Ops.mem x G) (Dn.rel₂ dm (.last _) (.const _ _)) (dt_rn (w := w) gi) hf
  obtain ⟨W, c1, t1, t2, t3⟩ := tmp_ex hK dν G F U w
  have νi : ∀ i, below i (Ops.ln G) → ν (Ops.gt G i) = Ops.gt w i := fun i hi => by rw [ν1 _ ((mem_pl _ _).2 ⟨i, hi, rfl⟩), rn_new gi hi]
  have nW : ∀ y, nw W y ↔ ∃ g, Ops.mem g G ∧ y = ν g := fun y => by
    unfold nw; rw [c1]
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 h
      exact ⟨Ops.gt G i, (mem_pl _ _).2 ⟨i, by rwa [← w1], rfl⟩, (νi i (by rwa [← w1])).symm⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg
      rw [νi i hi]; exact (mem_pl _ _).2 ⟨i, by rwa [w1], rfl⟩
  have nF : ∀ z, Ops.mem z F → ν z = f z ∧ ¬ nw W (ν z) := fun z hz => by
    have e := ν2 z (hd z hz)
    refine ⟨e, fun h => ?_⟩
    unfold nw at h
    rw [c1, e] at h
    exact w2 _ h (mem_im hf _ _ hz)
  have hT : Tw W := by
    refine ⟨fun x t h => ?_, fun x y h => ?_, fun x y h => ?_⟩
    · obtain ⟨g, s, q, rfl, -⟩ := (t1 _ _).1 h; exact (nW _).2 ⟨g, q.1, rfl⟩
    · obtain ⟨g, g', ⟨h1, h2, -⟩, rfl, rfl⟩ := (t2 _ _).1 h; exact ⟨(nW _).2 ⟨g, h1, rfl⟩, (nW _).2 ⟨g', h2, rfl⟩⟩
    · obtain ⟨z, g, ⟨h1, h2, -⟩, rfl, rfl⟩ := (t3 _ _).1 h; exact ⟨(nF z h1).2, (nW _).2 ⟨g, h2, rfl⟩⟩
  refine ⟨W, ν, hT, ?_, nW, ?_, ?_⟩
  · rintro x ⟨nx, ⟨y, h⟩ | ⟨y, u, i, h, hi, rfl⟩⟩
    · obtain ⟨z, g, ⟨h1, h2, -⟩, rfl, rfl⟩ := (t3 _ _).1 h; exact ⟨z, h1, (nF z h1).1⟩
    · obtain ⟨g, s, q, rfl, rfl⟩ := (t1 _ _).1 h
      rw [mp_ln dν] at hi
      rw [mp_gt dν _ hi] at nx ⊢
      rcases q.2.2.1 i hi with h1 | h1
      · exact ⟨_, h1, (nF _ h1).1⟩
      · exact absurd ((nW _).2 ⟨_, h1, rfl⟩) nx
  · intro κ hκ
    obtain ⟨k, dk, k1, k2⟩ := dt_ite (P := fun x => Ops.mem x w) (Dn.rel₂ dm (.last _) (.const _ _)) (dt_rn (w := mp κ G) w3) (g := fun x => x) (show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M))
    have kg : ∀ g, Ops.mem g G → k (ν g) = κ g := fun g hg => by
      obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg
      rw [νi i hi, k1 _ ((mem_pl _ _).2 ⟨i, by rwa [w1], rfl⟩), rn_new w3 (by rwa [w1]), mp_gt hκ.dt _ hi]
    have kF : ∀ z, Ops.mem z F → k (ν z) = κ z := fun z hz => by
      rw [k2 _ (fun h => (nF z hz).2 (by unfold nw; rwa [c1])), (nF z hz).1, hκ.fF z hz]
    have kl : ∀ s, (∀ i, Ops.lt i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G) → mp k (mp ν s) = mp κ s := fun s hs => by
      rw [mp_mp dk dν (dt_comp dk dν)]
      exact mp_cong (dt_comp dk dν) hκ.dt fun i hi => (hs i hi).elim (kF _) (kg _)
    refine ⟨k, dk, ⟨fun x hx => ?_, fun x y h => ?_, fun x t h => ?_, fun x y h => ?_, fun x y h => ?_, fun x h => k2 x fun g => h.1 (by unfold nw; rwa [c1])⟩, kg, fun x u h => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := (nW _).1 hx; rw [kg g hg]; exact hκ.E g hg
    · obtain ⟨i, j, hij, hj, rfl, rfl⟩ := h
      rw [c1, w1] at hj
      have hi := lt_tr _ _ _ hij hj
      rw [c1, ← νi i hi, ← νi j hj, kg _ ((mem_pl _ _).2 ⟨i, hi, rfl⟩), kg _ ((mem_pl _ _).2 ⟨j, hj, rfl⟩)]
      exact hκ.lt i j hij hj
    · obtain ⟨g, s, q, rfl, rfl⟩ := (t1 _ _).1 h; rw [kg g q.1, kl s q.2.2.1]; exact hκ.r1 g s q
    · obtain ⟨g, g', ⟨h1, h2, h3⟩, rfl, rfl⟩ := (t2 _ _).1 h; rw [kg g h1, kg g' h2]; exact hκ.r2 g g' h1 h2 h3
    · obtain ⟨z, g, ⟨h1, h2, h3⟩, rfl, rfl⟩ := (t3 _ _).1 h; rw [kF z h1, kg g h2]; exact hκ.rx z g h1 h2 h3
    · obtain ⟨g, s, q, rfl, rfl⟩ := (t1 _ _).1 h; exact ⟨g, s, q, kl s q.2.2.1⟩
  · intro k dk hk
    obtain ⟨κ, dκ, κ1, κ2⟩ := dt_ite (P := fun x => Ops.mem x G) (Dn.rel₂ dm (.last _) (.const _ _)) (dt_comp dk dν) hf
    refine ⟨κ, ⟨dκ, fun x hx => κ2 x (hd x hx), fun g hg => ?_, fun i j hij hj => ?_, fun g s h => ?_, fun g h h1 h2 h3 => ?_, fun z g h1 h2 h3 => ?_⟩, κ1⟩
    · rw [κ1 g hg]; exact hk.E _ ((nW _).2 ⟨g, hg, rfl⟩)
    · have hi := lt_tr _ _ _ hij hj
      rw [κ1 _ ((mem_pl _ _).2 ⟨i, hi, rfl⟩), κ1 _ ((mem_pl _ _).2 ⟨j, hj, rfl⟩)]
      exact hk.lt _ _ ⟨i, j, hij, by rw [c1, w1]; exact hj, by rw [c1]; exact (νi i hi).symm, by rw [c1]; exact (νi j hj).symm⟩
    · have p := (t1 _ _).2 ⟨g, s, h, rfl, rfl⟩
      have e : mp k (mp ν s) = mp κ s := by
        rw [mp_mp dk dν (dt_comp dk dν)]
        refine mp_cong (dt_comp dk dν) dκ fun i hi => ?_
        rcases h.2.2.1 i hi with g1 | g1
        · have n1 := (nF _ g1).2
          show k (ν _) = _
          rw [κ2 _ (hd _ g1), hk.fx _ ⟨n1, .inr ⟨_, _, i, p, by rw [mp_ln dν]; exact hi, mp_gt dν _ hi⟩⟩, (nF _ g1).1]
        · exact (κ1 _ g1).symm
      rw [κ1 g h.1, ← e]; exact hk.r1 _ _ p
    · rw [κ1 g h1, κ1 h h2]; exact hk.r2 _ _ ((t2 _ _).2 ⟨g, h, ⟨h1, h2, h3⟩, rfl, rfl⟩)
    · have p := (t3 _ _).2 ⟨z, g, ⟨h1, h2, h3⟩, rfl, rfl⟩
      have := hk.rx _ _ p
      rw [hk.fx _ ⟨(nF z h1).2, .inl ⟨_, p⟩⟩, (nF z h1).1] at this
      rw [κ1 g h2, κ2 z (hd z h1)]; exact this

/-! ### 2. Targets and coverings -/

/-- S contains N as an initial part; H₀ separates N from the points above it; relations of S with targets in the initial part D of the lists reflect (compare `Tgt`). -/
structure TgM (N S : Sr (Num M)) (H₀ : Num M) (D : Num M → Prop) : Prop where
  dS : DnS S
  dD : Dn₁ D
  laws : Lw S
  lin : LinS S
  low : ∀ l l', D l → PT S l' → Pat.LE S.lt l' l → D l'
  sub : ∀ x, N.E x → S.E x
  lt : ∀ x y, N.E y → (S.lt x y ↔ N.lt x y)
  r1 : ∀ x l, N.R1 x l → S.R1 x l
  r2 : ∀ x y, N.R2 x y → S.R2 x y
  hE : ∀ h, Ops.mem h H₀ → S.E h
  fl : ∀ y, S.E y → (∀ h, Ops.mem h H₀ → S.lt h y) → ∀ x, N.E x → S.lt x y
  ref1 : ∀ a b, ¬ N.E a → D b → S.R1 a b → Ref1 S a b
  ref2 : ∀ a b, D (Ops.sg b) → S.R2 a b → Ref2 S a b ∧ Up S a b

/-- f covers K in S over N, above H₀ and with targets in D (compare `Cv`). -/
structure CvM (N S : Sr (Num M)) (H₀ : Num M) (D : Num M → Prop) (K : Sr (Num M)) (f : Num M → Num M) : Prop where
  cov : CovM K S f
  id : ∀ x, N.E x → f x = x
  fl : ∀ q, K.E q → ¬ N.E q → ∀ h, Ops.mem h H₀ → S.lt h (f q)
  tz : ∀ q, K.E q → ¬ N.E q → D (Ops.sg (f q))
  t1 : ∀ q l, ¬ N.E q → K.R1 q l → D (mp f l)

theorem CvM.nmem (hS : TgM N S H₀ D) (hf : CvM N S H₀ D K f) (hq : K.E x) (hn : ¬ N.E x) : ¬ N.E (f x) := fun h =>
  hS.lin.irr _ (hS.fl _ (hf.cov.E _ hq) (hf.fl x hq hn) _ h)

/-- The hypothesis on earlier stages: the points directly below a may be put above any finite set below f a. -/
def HsV (N S : Sr (Num M)) (H₀ : Num M) (D : Num M → Prop) (P K : Sr (Num M)) (f : Num M → Num M) : Prop :=
  ∀ a, P.E a → ¬ N.E a → ∀ H, (∀ h, Ops.mem h H → S.lt h (f a)) → ∃ f', Dt₁ f' ∧ CvM N S H₀ D K f' ∧ (∀ x, P.E x → f' x = f x) ∧
    ∀ q, K.E q → ¬ N.E q → K.lt q a → (∀ z, P.E z → K.lt z a → K.lt z q) → ∀ h, Ops.mem h H → S.lt h (f' q)

section
variable (h : Run N V₀ V) (hS : TgM N S H₀ D)
include h hS

/-- **The images of the points to be inserted.** -/
theorem move_val (hf : Dt₁ f) (hc : CvM N S H₀ D (stS N (V n)) f) (hH : ∀ j, Le j n → HsV N S H₀ D (stS N (V j)) (stS N (V n)) f)
    (hm : Mv N (fun j => stS N (V j)) n t) (hB : ∀ h, Ops.mem h H → S.lt h (f (Ops.cp 0 t))) :
    ∃ κ, CpG (stS N (V n)) S (Ops.cp 1 t) (Ops.cp 2 t) (Ops.cp 3 t) f κ ∧ ∀ g, Ops.mem g (Ops.cp 1 t) → S.lt (κ g) (f (Ops.cp 0 t)) ∧ (∀ h, Ops.mem h H → S.lt h (κ g)) ∧
      (Ops.mem g (Ops.cp 4 t) → S.R1 (κ g) (Ops.sg (f (Ops.cp 0 t)))) := by
  have I := h.inv n
  have dK := h.dN.st (V n)
  have LS := hS.lin
  obtain ⟨⟨m1, m2, m3, m4, m5⟩, hm⟩ := hm
  have gi : Inj (Ops.cp 1 t) := fun i j hij hj e => I.lin.irr _ (e ▸ m3 i j hij hj)
  -- f itself gives a copy
  have cf : CpG (stS N (V n)) S (Ops.cp 1 t) (Ops.cp 2 t) (Ops.cp 3 t) f f := ⟨hf, fun _ _ => rfl, fun g hg => hc.cov.E _ (m4 g hg), fun i j hij hj => hc.cov.lt _ _ (m3 i j hij hj),
    fun g s k => hc.cov.r1 _ _ k.2.2.2, fun g h _ _ k => hc.cov.r2 _ _ k, fun z g _ _ k => hc.cov.r2 _ _ k⟩
  have up' : ∀ {x y}, le' (stS N (V n)) x y → le' S (f x) (f y) := fun k => k.imp (congrArg f) (hc.cov.lt _ _)
  rcases hm with ⟨b, k1, k2, k3, k4⟩ | ⟨b, k1, k2, k3, k4⟩ | ⟨j, hj, a, k1, k2, k3, k4, k5, k6⟩ | ⟨c, k1, k2, k3, k4, k5, k6⟩
  · have nG : ∀ x, Ops.mem x (Ops.cp 2 t) → ¬ Ops.mem x (Ops.cp 1 t) := fun x hx hg => I.lin.irr _ (lt_le' I.lin (m5 x hx) (k2 x hg).1)
    obtain ⟨W, ν, hT, hP, hW, e1, e2⟩ := tmp dK hf gi nG S (Ops.cp 3 t)
    obtain ⟨k, dk, rk, kν, k1'⟩ := e1 f cf
    have ltb : ∀ {s}, LL (stS N (V n)).lt s b → LL S.lt (mp f s) (mp f b) := fun q => mp_LL hf (fun _ _ _ => hc.cov.lt _ _) q
    obtain ⟨k', dk', rk', hk'⟩ := hS.ref1 _ _ (hc.nmem hS m1 m2) (hc.t1 _ _ m2 k1) (hc.cov.r1 _ _ k1) W k hT (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hP x hx; exact hc.cov.lt _ _ (m5 z hz)) dk rk (fun x hx => by
        obtain ⟨g, hg, rfl⟩ := (hW x).1 hx
        rw [kν g hg]
        exact ⟨up' (k2 g hg).1, by rw [← mp_sg hf]; exact ltb (k2 g hg).2⟩) (fun x u hu => by
        obtain ⟨g, s, hs, e⟩ := k1' x u hu
        rw [e]
        rcases hs.2.1 with q | ⟨g', q, rfl⟩
        · exact ltb (k3 s q)
        · exact ltb (k2 g' q).2) H hB
    obtain ⟨κ, c1, c2⟩ := e2 k' dk' rk'
    exact ⟨κ, c1, fun g hg => by rw [c2 g hg]; exact ⟨(hk' _ ((hW _).2 ⟨g, hg, rfl⟩)).1, (hk' _ ((hW _).2 ⟨g, hg, rfl⟩)).2, fun q => absurd q (k4 g)⟩⟩
  · have nG : ∀ x, Ops.mem x (Ops.cp 2 t) → ¬ Ops.mem x (Ops.cp 1 t) := fun x hx hg => I.lin.irr _ (lt_le' I.lin (m5 x hx) (k2 x hg).1)
    obtain ⟨W, ν, hT, hP, hW, e1, e2⟩ := tmp dK hf gi nG S (Ops.cp 3 t)
    obtain ⟨k, dk, rk, kν, -⟩ := e1 f cf
    obtain ⟨-, bE, ab⟩ := I.laws.s2 _ _ k1
    have nb : ¬ N.E b := fun q => m2 (h.gd.lin.s _ _ ((I.lt _ _ q).1 ab)).1
    obtain ⟨k', ⟨dk', rk', hk'⟩, mk⟩ := (hS.ref2 _ _ (hc.tz _ bE nb) (hc.cov.r2 _ _ k1)).1 W k hT (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hP x hx; exact hc.cov.lt _ _ (m5 z hz)) dk rk (fun x hx => by
        obtain ⟨g, hg, rfl⟩ := (hW x).1 hx
        rw [kν g hg]
        exact ⟨up' (k2 g hg).1, hc.cov.lt _ _ (k2 g hg).2⟩) H hB
    obtain ⟨κ, c1, c2⟩ := e2 k' dk' rk'
    refine ⟨κ, c1, fun g hg => ?_⟩
    have q := (hW _).2 ⟨g, hg, rfl⟩
    rw [c2 g hg]
    refine ⟨(hk' _ q).1, (hk' _ q).2, fun p => mk _ q ?_⟩
    rw [kν g hg, ← mp_sg hf]; exact hc.cov.r1 _ _ ((k4 g hg).1 p)
  · have aE := h.mE hj k1
    have nG : ∀ x, Ops.mem x (Ops.cp 2 t) → ¬ Ops.mem x (Ops.cp 1 t) := fun x hx hg => I.lin.irr _ ((k4 x hg).2.2 x (k5 x hx).1 (k5 x hx).2)
    obtain ⟨W, ν, hT, hP, hW, e1, e2⟩ := tmp dK hf gi nG S (Ops.cp 3 t)
    obtain ⟨k', dk', rk', hk'⟩ := (hS.ref2 _ _ (hc.tz _ m1 m2) (hc.cov.r2 _ _ k3)).2 W hT (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hP x hx; exact hc.cov.lt _ _ (k5 z hz).2) (fun H' hH' => by
        obtain ⟨f', q0, q1, q2, q3⟩ := hH j hj a k1 k2 H' hH'
        obtain ⟨k, dk, rk, kν, -⟩ := e1 f' ⟨q0, fun x hx => q2 x (k5 x hx).1, fun g hg => q1.cov.E _ (m4 g hg), fun i j hij hj => q1.cov.lt _ _ (m3 i j hij hj),
          fun g s k => q1.cov.r1 _ _ k.2.2.2, fun g h _ _ k => q1.cov.r2 _ _ k, fun z g _ _ k => q1.cov.r2 _ _ k⟩
        refine ⟨k, dk, rk, fun x hx => ?_⟩
        obtain ⟨g, hg, rfl⟩ := (hW x).1 hx
        rw [kν g hg]
        exact ⟨by rw [← q2 a k1]; exact q1.cov.lt _ _ (k4 g hg).2.1, q3 g (m4 g hg) (k4 g hg).1 (k4 g hg).2.1 (k4 g hg).2.2⟩) H hB
    obtain ⟨κ, c1, c2⟩ := e2 k' dk' rk'
    exact ⟨κ, c1, fun g hg => by rw [c2 g hg]; exact ⟨(hk' _ ((hW _).2 ⟨g, hg, rfl⟩)).1, (hk' _ ((hW _).2 ⟨g, hg, rfl⟩)).2, fun q => absurd q (k6 g)⟩⟩
  · have LN := h.gd.lin
    have cE := h.gd.gE c k1
    have nG : ∀ x, Ops.mem x (Ops.cp 2 t) → ¬ Ops.mem x (Ops.cp 1 t) := fun x hx hg => LN.irr _ ((k4 x hx).2 x hg).1
    obtain ⟨W, ν, hT, hP, hW, e1, e2⟩ := tmp dK hf gi nG S (Ops.cp 3 t)
    have FN : ∀ x, Ops.mem x (Ops.cp 2 t) → N.E x := fun x hx => (LN.s _ _ (k4 x hx).1).1
    have r0 := hc.cov.r2 _ _ k2
    rw [hc.id c cE] at r0
    obtain ⟨k', dk', rk', hk'⟩ := (hS.ref2 _ _ (hc.tz _ m1 m2) r0).2 W hT (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hP x hx; rw [hc.id z (FN z hz)]; exact (hS.lt _ _ cE).2 (k4 z hz).1) (fun H' hH' => by
        obtain ⟨σ, ⟨-, s1, s2, s3, -⟩, ⟨p1', p2', p3', p4', p5'⟩, p6⟩ := k5 H' fun x hx => (hS.lt _ _ cE).1 (hH' x hx)
        have giσ : Inj (Ops.cp 1 σ) := by rw [s1]; exact gi
        obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rn (Ops.cp 1 t) (Ops.cp 5 σ) := ⟨_, rfl⟩
        have dρ : Dt₁ ρ := by rw [hρ]; exact dt_rn gi
        have ρi : ∀ i, below i (Ops.ln (Ops.cp 1 t)) → ρ (Ops.gt (Ops.cp 1 t) i) = Ops.gt (Ops.cp 5 σ) i := fun i hi => by rw [hρ, rn_new gi hi]
        have im : ∀ s, Img σ s (mp ρ s) := fun s => (Img_iff giσ).2 (by rw [s1, hρ])
        rw [s1] at p1' p2' p3' p4' p5' p6
        rw [s2, s3] at p3'
        rw [s2] at p5'
        have ρc : ∀ g, Ops.mem g (Ops.cp 1 t) → N.lt (ρ g) c ∧ ∀ h, Ops.mem h H' → N.lt h (ρ g) := fun g hg => by
          obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg; rw [ρi i hi]; exact p6 i hi
        have ρE : ∀ g, Ops.mem g (Ops.cp 1 t) → N.E (ρ g) := fun g hg => (LN.s _ _ (ρc g hg).1).1
        have ρF : ∀ x, Ops.mem x (Ops.cp 2 t) → ρ x = x := fun x hx => by rw [hρ]; exact rn_old (nG x hx)
        obtain ⟨k, dk, rk, kν, -⟩ := e1 ρ (by
          refine ⟨dρ, fun x hx => (ρF x hx).trans (hc.id x (FN x hx)).symm, fun g hg => hS.sub _ (ρE g hg), fun i j hij hj => ?_, fun g s q => ?_, fun g g' hg hg' q => ?_, fun z g hz hg q => ?_⟩
          · rw [ρi i (lt_tr _ _ _ hij hj), ρi j hj]
            have := p2' i j hij hj
            exact (hS.lt _ _ (LN.s _ _ this).2).2 this
          · obtain ⟨hg, q1, q2, q3⟩ := q
            have sE : ∀ i, below i (Ops.ln s) → N.E (Ops.gt s i) := fun i hi => (q2 i hi).elim (FN _) fun q => (k3 _ q).1
            have pt := (I.laws.s1 _ _ q3).2.1
            have q3 := (I.a1 _ _ (k3 g hg).1 ⟨sE, fun i j hj hij => (pt.2 i j hj hij).imp_right (I.lt _ _ (sE i (lt_tr _ _ _ hij hj))).1⟩).1 q3
            obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg
            rw [ρi i hi]
            exact hS.r1 _ _ (p3' i s _ hi q1 q2 q3 (im s))
          · have q := (I.a2 _ _ (k3 g' hg').1).1 q
            obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hg
            obtain ⟨j, hj, rfl⟩ := (mem_pl _ _).1 hg'
            rw [ρi i hi, ρi j hj]; exact hS.r2 _ _ (p4' i j hi hj q)
          · have q := (I.a2 _ _ (k3 g hg).1).1 q
            obtain ⟨j, hj, rfl⟩ := (mem_pl _ _).1 hg
            rw [ρF z hz, ρi j hj]; exact hS.r2 _ _ (p5' z j hz hj q))
        refine ⟨k, dk, rk, fun x hx => ?_⟩
        obtain ⟨g, hg, rfl⟩ := (hW x).1 hx
        rw [kν g hg]
        exact ⟨(hS.lt _ _ cE).2 (ρc g hg).1, fun h hh => (hS.lt _ _ (ρE g hg)).2 ((ρc g hg).2 h hh)⟩) H hB
    obtain ⟨κ, c1, c2⟩ := e2 k' dk' rk'
    exact ⟨κ, c1, fun g hg => by rw [c2 g hg]; exact ⟨(hk' _ ((hW _).2 ⟨g, hg, rfl⟩)).1, (hk' _ ((hW _).2 ⟨g, hg, rfl⟩)).2, fun q => absurd q (k6 g)⟩⟩
end

#print axioms tmp
#print axioms move_val
end QiOutside
