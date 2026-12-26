import CopyM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The rules of the free extension, one step.**

* `dat_d1`, `dat_d2`, `dat_up`: for downward reflection of relation 1, of relation 2, and for copies put below a later point, the data of the copy satisfy `Dat`, so the
  task is allowed (compare `RoadFree.move_ok`);
* `old_R1`, `old_R2`, `new_R1`, `new_R2`, `HisM.ins`: what the insertion does to old points (compare `ins_r1_old`, `ins_his`);
* `copy_cov`: a covering f of K in S extends over the insertion if S has a copy of the images f(G) at the right place (compare `move_val`, `act_val`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {K S : Sr (Num M)} {d G w F U V a b : Num M} {m : Num M → Prop}

/-! ### 1. The rules -/

/-- What all rules have in common: an increasing list G of points, new names w, parameters F below d and below G. -/
structure Geo (K : Sr (Num M)) (d G w F : Num M) : Prop where
  Gi : ∀ i j, below i j → below j (Ops.ln G) → K.lt (Ops.gt G i) (Ops.gt G j)
  GE : ∀ g, Ops.mem g G → K.E g
  wl : Ops.ln w = Ops.ln G
  wn : ∀ x, Ops.mem x w → ¬ K.E x
  wi : ∀ i j, below i j → below j (Ops.ln w) → ¬ Ops.gt w i = Ops.gt w j
  F1 : ∀ x, Ops.mem x F → K.lt x d

/-- a ≤ g -/
def le' (K : Sr (Num M)) (a g : Num M) : Prop := g = a ∨ K.lt a g
theorem lt_le' (hL : LinS K) {x a g : Num M} (h : K.lt x a) (h' : le' K a g) : K.lt x g := h'.elim (fun e => e ▸ h) fun h' => hL.tr _ _ _ h h'

/-- Relation 1 from a to the list b; G in [a, b). -/
theorem dat_d1 (hW : Lw K) (hL : LinS K) (h : Geo K a G w F) (hab : K.R1 a b) (hG : ∀ g, Ops.mem g G → le' K a g ∧ LL K.lt (Ops.sg g) b) :
    Dat K a G w F fun _ => False := by
  have F2 : ∀ x g, Ops.mem x F → Ops.mem g G → K.lt x g := fun x g hx hg => lt_le' hL (h.F1 _ hx) (hG _ hg).1
  refine ⟨(hW.s1 _ _ hab).1, h.Gi, h.GE, h.wl, h.wn, h.wi, h.F1, F2, ?_, fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim⟩
  intro x g hx hg hR
  rcases (hG _ hg).1 with rfl | k
  · exact hR
  · exact hW.mix _ _ _ hR (hW.cutR hL hab k (.inr (hG _ hg).2)) (h.F1 _ hx)

/-- Relation 2 from a to b; G in [a, b); the points of G that are related to b become related to a. -/
theorem dat_d2 (hW : Lw K) (hL : LinS K) (h : Geo K a G w F) (hab : K.R2 a b) (hG : ∀ g, Ops.mem g G → le' K a g ∧ K.lt g b)
    (hB : ∀ x g, Ops.mem g G → K.R2 x a → K.R2 x g → ∃ y, Ops.mem y F ∧ (y = x ∨ K.R2 x y) ∧ K.R2 y g) :
    Dat K a G w F fun g => K.R1 g (Ops.sg b) := by
  have F2 : ∀ x g, Ops.mem x F → Ops.mem g G → K.lt x g := fun x g hx hg => lt_le' hL (h.F1 _ hx) (hG _ hg).1
  refine ⟨(hW.s2 _ _ hab).1, h.Gi, h.GE, h.wl, h.wn, h.wi, h.F1, F2, ?_, fun g g' _ _ h1 _ h2 => hW.tr1 _ _ _ h2 h1, ?_, ?_⟩
  · intro x g hx hg hR
    rcases (hG _ hg).1 with rfl | k
    · exact hR
    · exact hW.mix _ _ _ hR (hW.cutR hL (hW.sub _ _ hab) k (.inr (LL_sg.2 (hG _ hg).2))) (h.F1 _ hx)
  · intro g x hg h1 h2
    exact hB x g hg h2 (hW.mix _ _ _ (hW.tr2 _ _ _ h2 hab) h1 (lt_le' hL (hW.s2 _ _ h2).2.2 (hG _ hg).1))
  · intro g g' k hg hg' hk h1 h2 h3 h4
    exact hW.mix _ _ _ h1 (hW.cutR hL h4 h3 (.inr (LL_sg.2 (hG _ hk).2))) h2

/-- A copy that is put below b, whose relations 2 from F also hold for b. (Upward reflection, both forms.) -/
theorem dat_up (hb : K.E b) (h : Geo K b G w F) (F2 : ∀ x g, Ops.mem x F → Ops.mem g G → K.lt x g) (h6 : ∀ x g, Ops.mem x F → Ops.mem g G → K.R2 x g → K.R2 x b) :
    Dat K b G w F fun _ => False :=
  ⟨hb, h.Gi, h.GE, h.wl, h.wn, h.wi, h.F1, F2, h6, fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim⟩

/-! ### 2. Old points -/

section old
variable (hW : Lw K) (hL : LinS K) (hO : Ok K V)
include hL hO
theorem old_lt {x y} (hx : K.E x) (hy : K.E y) : InsL K V x y ↔ K.lt x y := by
  refine ⟨?_, .inl⟩
  rintro (h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨i, j, h1, h2, h3, h4⟩)
  · exact h
  · exact absurd hy (hO.new _ h)
  · exact absurd hx (hO.new _ h)
  · exact absurd hx (hO.new _ ((mem_pl _ _).2 ⟨i, lt_tr _ _ _ h1 h2, h3⟩))
theorem old_LE {l t : Num M} (hl : PT K l) (ht : PT K t) (h : LE (InsL K V) l t) : LE K.lt l t :=
  LE_mono (fun i hi hj => (old_lt hL hO (hl.1 i hi) (ht.1 i hj)).1) h
omit hL in
theorem old_PT {l : Num M} (hl : PT K l) : PT (Ins K V) l := ⟨fun i hi => .inl (hl.1 i hi), fun i j hj hij => (hl.2 i j hj hij).imp_right .inl⟩
include hW

theorem old_R1 {x l} (hx : K.E x) (hl : PT K l) : (Ins K V).R1 x l ↔ K.R1 x l := by
  constructor
  · rintro ⟨-, h2, ⟨-, t, h3, h4⟩ | ⟨h, -⟩⟩
    · refine hW.btw _ _ _ h3 hl (LL_mono (fun i hi hj => (old_lt hL hO ?_ (hl.1 i hj)).1) h2) (old_LE hL hO hl (hW.s1 _ _ h3).2.1 h4)
      rwa [gt_sg _ _ hi]
    · exact absurd hx (hO.new _ h)
  · intro h
    exact ⟨old_PT hO hl, LL_mono (fun _ _ _ => .inl) (hW.s1 _ _ h).2.2, .inl ⟨hx, l, h, .inl rfl⟩⟩
theorem p2_new {x y} (h : p2 V x y) : nw V x ∧ nw V y := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := (hO.s2 _ _ h).1
  exact ⟨(mem_pl _ _).2 ⟨i, lt_tr _ _ _ h1 h2, h3⟩, (mem_pl _ _).2 ⟨j, h2, h4⟩⟩
theorem old_R2 {x y} (hy : K.E y) : (Ins K V).R2 x y ↔ K.R2 x y := by
  refine ⟨?_, .inl⟩
  rintro (h | ⟨h, -⟩ | h)
  · exact h
  · exact absurd hy (hO.new _ h)
  · exact absurd hy (hO.new _ (p2_new hW hL hO h).2)
/-- Relation 1 from an old point to a new one goes through d. -/
theorem new_R1 {x y} (hx : K.E x) (hy : nw V y) (h : (Ins K V).R1 x (Ops.sg y)) : K.lt x (Ops.cp 0 V) ∧ K.R1 x (Ops.sg (Ops.cp 0 V)) := by
  obtain ⟨-, h2, h3⟩ := h
  have k : K.lt x (Ops.cp 0 V) := by
    rcases LL_sg.1 h2 with g | ⟨-, g⟩ | ⟨g, -⟩ | ⟨i, j, h1, h2, h3, h4⟩
    · exact absurd (hL.s _ _ g).2 (hO.new _ hy)
    · exact g
    · exact absurd hx (hO.new _ g)
    · exact absurd hx (hO.new _ ((mem_pl _ _).2 ⟨i, lt_tr _ _ _ h1 h2, h3⟩))
  refine ⟨k, ?_⟩
  rcases h3 with ⟨-, t, h3, h4⟩ | ⟨h, -⟩
  · obtain ⟨z, z1, z2, z3⟩ := sg_LE _ _ h4
    have tE := (hW.s1 _ _ h3).2.1.1 z z2
    refine hW.cutR hL h3 k ?_
    -- the first entry of t is d or later
    have g : Ops.gt t z = Ops.cp 0 V ∨ K.lt (Ops.cp 0 V) (Ops.gt t z) := by
      rcases z3 with z3 | z3
      · exact absurd (z3 ▸ tE) (hO.new _ hy)
      · rcases z3 with g | ⟨g, -⟩ | ⟨-, g⟩ | ⟨i, j, h1, h2, h3, h4⟩
        · exact absurd (hL.s _ _ g).1 (hO.new _ hy)
        · exact absurd tE (hO.new _ g)
        · exact g
        · exact absurd tE (hO.new _ ((mem_pl _ _).2 ⟨j, h2, h4⟩))
    exact LE_sg z1 z2 g
  · exact absurd hx (hO.new _ h)
theorem new_R2 {x y} (hx : K.E x) (hy : nw V y) (h : (Ins K V).R2 x y) : K.R2 x (Ops.cp 0 V) := by
  rcases h with h | ⟨-, z, h, g⟩ | h
  · exact absurd (hW.s2 _ _ h).2.1 (hO.new _ hy)
  · have g := (hO.sx _ _ g).2
    exact h.elim (fun e => e ▸ g) fun h => hW.tr2 _ _ _ h g
  · exact absurd hx (hO.new _ (p2_new hW hL hO h).1)
end old

/-- P is the set of points of an earlier stage: a point q that came later, directly below a point c of P, has its relations from P through c. -/
def HisM (K : Sr (Num M)) (P : Num M → Prop) : Prop := (∀ x, P x → K.E x) ∧ ∀ c q x, P c → K.E q → K.lt q c → (∀ z, P z → K.lt z c → K.lt z q) → P x →
  (K.R1 x (Ops.sg q) → K.R1 x (Ops.sg c)) ∧ (K.R2 x q → K.R2 x c)

theorem HisM.self (hL : LinS K) : HisM K K.E := ⟨fun _ h => h, fun c q x _ hq h g => absurd (g q hq h) (hL.irr _)⟩

theorem HisM.ins (hW : Lw K) (hL : LinS K) (hO : Ok K V) {P : Num M → Prop} (h : HisM K P) : HisM (Ins K V) P := by
  refine ⟨fun x hx => .inl (h.1 x hx), ?_⟩
  intro c q x hc hq hqc hz hx
  have cE := h.1 _ hc
  have xE := h.1 _ hx
  have hz' : ∀ z, P z → K.lt z c → InsL K V z q := fun z hz1 hz2 => hz z hz1 (.inl hz2)
  rw [old_R1 hW hL hO xE (PT_sg cE), old_R2 hW hL hO cE]
  rcases hq with hq | hq
  · rw [old_R1 hW hL hO xE (PT_sg hq), old_R2 hW hL hO hq]
    exact h.2 c q x hc hq ((old_lt hL hO hq cE).1 hqc) (fun z h1 h2 => (old_lt hL hO (h.1 _ h1) hq).1 (hz' z h1 h2)) hx
  · -- q is new, so directly below d, and d ≤ c
    have k : (K.R1 x (Ops.sg (Ops.cp 0 V)) → K.R1 x (Ops.sg c)) ∧ (K.R2 x (Ops.cp 0 V) → K.R2 x c) := by
      have dc : c = Ops.cp 0 V ∨ K.lt (Ops.cp 0 V) c := by
        rcases hqc with g | ⟨g, -⟩ | ⟨-, g⟩ | ⟨i, j, h1, h2, h3, h4⟩
        · exact absurd (hL.s _ _ g).1 (hO.new _ hq)
        · exact absurd cE (hO.new _ g)
        · exact g
        · exact absurd cE (hO.new _ ((mem_pl _ _).2 ⟨j, h2, h4⟩))
      rcases dc with e | dc
      · rw [e]; exact ⟨id, id⟩
      · refine h.2 c _ x hc hO.hd dc (fun z h1 h2 => ?_) hx
        rcases hz' z h1 h2 with g | ⟨-, g⟩ | ⟨g, -⟩ | ⟨i, j, k1, k2, k3, k4⟩
        · exact absurd (hL.s _ _ g).2 (hO.new _ hq)
        · exact g
        · exact absurd (h.1 _ h1) (hO.new _ g)
        · exact absurd (h.1 _ h1) (hO.new _ ((mem_pl _ _).2 ⟨i, lt_tr _ _ _ k1 k2, k3⟩))
    exact ⟨fun g => k.1 (new_R1 hW hL hO xE hq g).2, fun g => k.2 (new_R2 hW hL hO xE hq g)⟩

/-! ### 3. A copy in S gives a covering of the next stage -/

/-- θ carries G, with its relations over F in S and the targets in U, into S'. -/
structure Kp (S S' : Sr (Num M)) (F G U : Num M) (θ : Num M → Num M) : Prop where
  fx : ∀ x, Ops.mem x F → θ x = x
  E : ∀ g, Ops.mem g G → S'.E (θ g)
  lt : ∀ x g, Ops.mem x F ∨ Ops.mem x G → Ops.mem g G → S.lt x g → S'.lt (θ x) (θ g)
  r1 : ∀ g s, Ops.mem g G → (Ops.mem s U ∨ ∃ g', Ops.mem g' G ∧ s = Ops.sg g') → (∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G) →
    S.R1 g s → S'.R1 (θ g) (mp θ s)
  r2 : ∀ x g, Ops.mem x F ∨ Ops.mem x G → Ops.mem g G → S.R2 x g → S'.R2 (θ x) (θ g)

open Classical in
/-- f, and on the new points θ after f after the old name. -/
noncomputable def nxt (G w : Num M) (f θ : Num M → Num M) (x : Num M) : Num M := if Ops.mem x w then θ (f (rn w G x)) else f x

theorem dt_nxt {f θ : Num M → Num M} (hf : Dt₁ f) (hθ : Dt₁ θ) (wi : ∀ i j, below i j → below j (Ops.ln w) → ¬ Ops.gt w i = Ops.gt w j) : Dt₁ (nxt G w f θ) := by
  have a := dn_mem (M := M)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rn w G := ⟨_, rfl⟩
  have r := dt_rn (w := G) wi
  rw [← hρ] at r
  have k : Dn₂ fun x y => (Ops.mem x w ∧ y = θ (f (ρ x))) ∨ (¬ Ops.mem x w ∧ y = f x) := by dn
  refine Dn.congr k fun u => ?_
  subst hρ
  show _ ↔ u.2 = nxt G w f θ u.1.2
  unfold nxt
  by_cases h : Ops.mem u.1.2 w
  · rw [if_pos h]; exact ⟨fun k => k.elim (fun k => k.2) fun k => absurd h k.1, fun k => .inl ⟨h, k⟩⟩
  · rw [if_neg h]; exact ⟨fun k => k.elim (fun k => absurd k.1 h) fun k => k.2, fun k => .inr ⟨h, k⟩⟩

/-- **One step of Lemma 1.** f covers K in S; S has a copy θ of f(G) over f(F) below f(d) and above all f(y), y < d. Then f extends over the insertion. -/
theorem copy_cov (hW : Lw K) (hL : LinS K) (h : Dat K d G w F m) (hV : Tsk K d G w F U m V) (hS : Lw S) (hLS : LinS S) {f θ : Num M → Num M}
    (hf : Dt₁ f) (hθ : Dt₁ θ) (c : CovM K S f) (k : Kp S S (mp f F) (mp f G) (mp (mp f) U) θ)
    (up : ∀ g, Ops.mem g G → S.lt (θ (f g)) (f d)) (lo : ∀ y g, K.lt y d → Ops.mem g G → S.lt (f y) (θ (f g)))
    (hm : ∀ g, Ops.mem g G → m g → S.R1 (θ (f g)) (Ops.sg (f d))) :
    CovM (Ins K V) S (nxt G w f θ) ∧ (∀ x, K.E x → nxt G w f θ x = f x) ∧ ∀ g, Ops.mem g G → nxt G w f θ (rn G w g) = θ (f g) := by
  have e1 : ∀ x, K.E x → nxt G w f θ x = f x := fun x hx => if_neg fun g => h.wn _ g hx
  have e2 : ∀ g, Ops.mem g G → nxt G w f θ (rn G w g) = θ (f g) := fun g hg => by
    have q := rn_G hL h hg
    unfold nxt; rw [if_pos q]
    obtain ⟨i, h1, rfl⟩ := (mem_pl _ _).1 hg
    rw [rn_new (h.gi hL) h1, rn_new h.wi (by rwa [h.wl])]
  have D := dt_nxt (G := G) hf hθ h.wi
  have r := dt_rn (w := w) (h.gi hL)
  have mf := fun x c => mem_im hf (M := M) c x
  have eF : ∀ x, Ops.mem x F → nxt G w f θ x = θ (f x) := fun x hx => (e1 x (hL.s _ _ (h.F1 _ hx)).1).trans (k.fx _ (mf _ _ hx)).symm
  have or' : ∀ {x}, Ops.mem x F ∨ Ops.mem x G → Ops.mem (f x) (mp f F) ∨ Ops.mem (f x) (mp f G) := fun hx => hx.imp (mf _ _) (mf _ _)
  -- images of the lists of the task
  have im : ∀ s, (∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G) → mp (nxt G w f θ) (mp (rn G w) s) = mp θ (mp f s) := by
    intro s hs
    refine mp_eq D _ _ (by rw [mp_ln hθ, mp_ln hf, mp_ln r]) fun i hi => ?_
    rw [mp_ln r] at hi
    rw [mp_gt hθ _ (by rwa [mp_ln hf]), mp_gt hf _ hi, mp_gt r _ hi]
    rcases hs i hi with q | q
    · rw [rn_F hL h q, eF _ q]
    · rw [e2 _ q]
  have nG : ∀ {x}, nw V x → ∃ g, Ops.mem g G ∧ x = rn G w g := fun {x} hx => by
    unfold nw at hx; rw [hV.c1] at hx
    obtain ⟨i, h1, rfl⟩ := (mem_pl _ _).1 hx
    rw [h.wl] at h1
    exact ⟨_, (mem_pl _ _).2 ⟨i, h1, rfl⟩, (rn_new (h.gi hL) h1).symm⟩
  refine ⟨ins_cov_M hS hLS D ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e1, e2⟩
  · intro x y q
    rw [e1 _ (hL.s _ _ q).1, e1 _ (hL.s _ _ q).2]; exact c.lt _ _ q
  · intro x q; rw [e1 _ q]; exact c.E _ q
  · intro x l q
    obtain ⟨h1, h2, -⟩ := hW.s1 _ _ q
    rw [e1 _ h1, mp_congr D hf fun i hi => e1 _ (h2.1 i hi)]; exact c.r1 _ _ q
  · intro x y q
    rw [e1 _ (hW.s2 _ _ q).1, e1 _ (hW.s2 _ _ q).2.1]; exact c.r2 _ _ q
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := nG hx
    rw [e2 _ hg]; exact k.E _ (mf _ _ hg)
  · intro x y q
    obtain ⟨hx, hy⟩ := ql_mem hL h hV q
    obtain ⟨g, hg, rfl⟩ := nG hx
    obtain ⟨g', hg', rfl⟩ := nG hy
    rw [e2 _ hg, e2 _ hg']
    exact k.lt _ _ (.inr (mf _ _ hg)) (mf _ _ hg') (c.lt _ _ ((ql_G hL h hV hg hg').1 q))
  · intro x t q
    obtain ⟨g, s, ⟨hg, hU, hs, hR⟩, rfl, rfl⟩ := (hV.t1 _ _).1 q
    rw [e2 _ hg, im s hs]
    refine k.r1 _ _ (mf _ _ hg) (hU.imp (mem_im (dt_mp hf) _ _) ?_) (fun i hi => ?_) (c.r1 _ _ hR)
    · rintro ⟨g', hg', rfl⟩; exact ⟨_, mf _ _ hg', mp_sg hf _⟩
    · rw [mp_ln hf] at hi; rw [mp_gt hf _ hi]; exact or' (hs i hi)
  · intro x y q
    obtain ⟨g, g', ⟨hg, hg', hR⟩, rfl, rfl⟩ := (hV.t2 _ _).1 q
    rw [e2 _ hg, e2 _ hg']; exact k.r2 _ _ (.inr (mf _ _ hg)) (mf _ _ hg') (c.r2 _ _ hR)
  · intro x y q
    obtain ⟨g, ⟨hx, hg, hR⟩, rfl⟩ := (hV.tx _ _).1 q
    rw [e2 _ hg, eF _ hx]; exact k.r2 _ _ (.inl (mf _ _ hx)) (mf _ _ hg) (c.r2 _ _ hR)
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := nG hx
    rw [e2 _ hg, hV.c0, e1 _ h.hd]; exact up g hg
  · intro x y hx hy
    obtain ⟨g, hg, rfl⟩ := nG hx
    rw [hV.c0] at hy
    rw [e2 _ hg, e1 _ (hL.s _ _ hy).1]; exact lo y g hy hg
  · intro x hx
    obtain ⟨g, ⟨hg, q⟩, rfl⟩ := (hV.tm _).1 hx
    rw [e2 _ hg, hV.c0, e1 _ h.hd]; exact hm g hg q

#print axioms HisM.ins
#print axioms copy_cov
end QiOutside
