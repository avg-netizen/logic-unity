import GoodM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Models, and the extension of a model by a legal task, in a model of ACA₀** (compare `Mod`, `ref1_sub` to `up_sub`, `cert_sub`, `Mod.extend`). The free extension itself is the larger
model: its points are numbers and N is a part of it, so no collapse and no isomorphism is needed. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {V f g k : Num M → Num M} {V₀ W Q F G U B d v x y l t w τ n m j a b c H H₀ : Num M} {D P : Num M → Prop}

/-! ### 1. A reserve of names -/

/-- The numbers outside N can be divided into two infinite parts. -/
theorem split (hD : DnS N) (fr : Fre N) : ∃ Rs : Num M → Prop, Dn₁ Rs ∧ Room N Rs ∧ ∀ b, ∃ x, below b x ∧ ¬ N.E x ∧ Rs x := by
  have n1 := hD.E
  have a3 : Dn₂ (M := M) below := dn_below
  have ds : Dt₁ (M := M) succ := dt_succ
  have de := dt_en (M := M)
  obtain ⟨u, du, hu⟩ := skol (R := fun a _ y => below a y ∧ ¬ N.E y) (by dn)
  have hu : ∀ a, below a (u a a) ∧ ¬ N.E (u a a) := fun a => hu a a (fr a)
  have dF : Dt₂ fun _ x : Num M => u x x := by dn
  obtain ⟨s, dt, -, s1⟩ := rec_ex dF (zero M)
  have up : ∀ n, below (s n) (s (succ n)) := fun n => by rw [s1]; exact (hu _).1
  have nN : ∀ n, ¬ N.E (s (succ n)) := fun n => by rw [s1]; exact (hu _).2
  have mono : ∀ n m, below m n → below (s m) (s n) := Dn₁.ind (R := fun n => ∀ m, below m n → below (s m) (s n)) (by dn) (fun m hm => absurd hm (not_below_zero _)) fun n ih m hm =>
    (below_succ.1 hm).elim (fun k => lt_tr _ _ _ (ih m k) (up n)) fun k => k ▸ up n
  have big : ∀ n, n = s n ∨ below n (s n) := Dn₁.ind (R := fun n => n = s n ∨ below n (s n)) (by dn) ((num_tri (zero M) (s (zero M))).elim .inr fun k => k.elim .inl fun k => absurd k (not_below_zero _)) fun n ih => by
    rcases num_tri (succ n) (s (succ n)) with k | k | k
    · exact .inr k
    · exact .inl k
    · exfalso
      have k1 : below (s n) n := by
        rcases below_succ.1 k with q | q
        · exact lt_tr _ _ _ (up n) q
        · have := up n; rwa [q] at this
      exact ih.elim (fun e => num_irr n (by rwa [← e] at k1)) fun q => num_irr _ (lt_tr _ _ _ q k1)
  have inj : ∀ n m, s n = s m → n = m := fun n m e => by
    rcases num_tri n m with k | k | k
    · exact absurd (e ▸ mono _ _ k) (num_irr _)
    · exact k
    · exact absurd (e ▸ mono _ _ k) (num_irr _)
  have si : ∀ n m : Num M, succ n = succ m → n = m := fun n m e => by
    rcases num_tri n m with k | k | k
    · rcases below_succ.1 (e ▸ below_succ.2 (.inl k) : below n (succ n)) with q | q
      · exact absurd q (num_irr _)
      · have : below (succ n) (succ m) := by
          rcases num_tri (succ n) m with r | r | r
          · exact below_succ.2 (.inl r)
          · exact below_succ.2 (.inr r)
          · rcases below_succ.1 r with r | r
            · exact absurd (lt_tr _ _ _ k r) (num_irr _)
            · exact absurd (r ▸ k) (num_irr _)
        exact absurd (e ▸ this) (num_irr _)
    · exact k
    · have : below (succ m) (succ n) := by
        rcases num_tri (succ m) n with r | r | r
        · exact below_succ.2 (.inl r)
        · exact below_succ.2 (.inr r)
        · rcases below_succ.1 r with r | r
          · exact absurd (lt_tr _ _ _ k r) (num_irr _)
          · exact absurd (r ▸ k) (num_irr _)
      exact absurd (e ▸ this) (num_irr _)
  have beyond : ∀ t b : Num M, ∃ n, en n = t ∧ below b (s (succ n)) := fun t b => by
    obtain ⟨n, h1, h2⟩ := en_fair t b
    exact ⟨n, h2, (big n).elim (fun e => lt_tr _ _ _ h1 (by have := up n; rwa [← e] at this)) fun k => lt_tr _ _ _ (lt_tr _ _ _ h1 k) (up n)⟩
  refine ⟨fun x => ∃ n, x = s (succ n) ∧ en n = zero M, by dn, fun b => ?_, fun b => ?_⟩
  · obtain ⟨n, h1, h2⟩ := beyond (succ (zero M)) b
    refine ⟨_, h2, nN n, ?_⟩
    rintro ⟨m, h3, h4⟩
    rw [← si _ _ (inj _ _ h3), h1] at h4
    exact not_below_zero (zero M) (by have : below (zero M) (succ (zero M)) := below_succ.2 (.inr rfl); rwa [h4] at this)
  · obtain ⟨n, h1, h2⟩ := beyond (zero M) b
    exact ⟨_, h2, nN n, n, rfl, h1⟩

/-! ### 2. From a part to the whole -/

section part
variable (h : SubM N S) (hS : GdM S) (hN : GdM N)
include h hS hN

theorem cof_part (hT : Tw W) (ha : N.E a) (hP : ∀ x, Pm W x → S.lt x a) : Cof S W a ↔ Cof N W a := by
  have PN : ∀ x, Pm W x → N.E x := fun x hx => (hN.lin.s _ _ ((h.lt _ _ ha).1 (hP x hx))).1
  constructor
  · intro k H hH
    obtain ⟨f, df, r, q⟩ := k H fun x hx => (h.lt _ _ ha).2 (hH x hx)
    have fN : ∀ x, nw W x → N.E (f x) := fun x hx => (hN.lin.s _ _ ((h.lt _ _ ha).1 (q x hx).1)).1
    exact ⟨f, df, h.rl hS.laws hT df r fN PN, fun x hx => ⟨(h.lt _ _ ha).1 (q x hx).1, fun y hy => (h.lt _ _ (fN x hx)).1 ((q x hx).2 y hy)⟩⟩
  · intro k H hH
    obtain ⟨f, df, r, q⟩ := k H fun x hx => (h.lt _ _ ha).1 (hH x hx)
    exact ⟨f, df, h.rl' hN.laws hT r, fun x hx => ⟨(h.lt _ _ ha).2 (q x hx).1, fun y hy => (h.lt _ _ (r.E x hx)).2 ((q x hx).2 y hy)⟩⟩

/-- A list of S below a list of N lies in N. -/
theorem pt_lt (hl : PT S l) (ht : PT N t) (k : LL S.lt l t) : ∀ i, below i (Ops.ln l) → N.E (Ops.gt l i) := by
  intro i hi
  -- the first entry of l
  obtain ⟨z₀, z1, z2, -⟩ := sg_pl (Ops.gt l i)
  have z0l : below z₀ (Ops.ln l) := by
    rcases num_tri z₀ i with q | q | q
    · exact lt_tr _ _ _ q hi
    · exact q ▸ hi
    · exact absurd q (z1 _)
  have hd0 : hd l (Ops.gt l z₀) := ⟨z₀, z1, z0l, rfl⟩
  obtain ⟨e', ⟨y, y1, y2, rfl⟩, he⟩ := hd_mono (r := S.lt) (.inr k) hd0
  have eN := ht.1 y y2
  have e0N : N.E (Ops.gt l z₀) := he.elim (fun e => e ▸ eN) fun k => (hN.lin.s _ _ ((h.lt _ _ eN).1 k)).1
  exact (hd_max hl hd0 hi).elim (fun e => e ▸ e0N) fun k => (hN.lin.s _ _ ((h.lt _ _ e0N).1 k)).1

theorem ref1_part (ha : N.E a) (hb : PT N b) (r1 : Ref1 N a b) : Ref1 S a b := by
  intro W f hT hP df r hfb ht
  have PN : ∀ x, Pm W x → N.E x := fun x hx => (hN.lin.s _ _ ((h.lt _ _ ha).1 (hP x hx))).1
  have fN : ∀ x, nw W x → N.E (f x) := fun x hx => by
    obtain ⟨z, h1, h2, h3⟩ := hd_sg (f x)
    have := pt_lt h hS hN (PT_sg (r.E x hx)) hb (hfb x hx).2 z h2
    rwa [h3] at this
  have LN : ∀ {l}, LL S.lt l b → LL N.lt l b := fun k => LL_mono (fun i _ hi q => (h.lt _ _ (hb.1 i hi)).1 q) k
  exact (cof_part h hS hN hT ha hP).2 (r1 W f hT (fun x hx => (h.lt _ _ ha).1 (hP x hx)) df (h.rl hS.laws hT df r fN PN) (fun x hx =>
    ⟨(hfb x hx).1.imp_right (h.lt _ _ (fN x hx)).1, LN (hfb x hx).2⟩) fun x t k => LN (ht x t k))

theorem ref2_part (ha : N.E a) (hb : N.E b) (r2 : Ref2 N a b) : Ref2 S a b := by
  intro W f hT hP df r hfb H hH
  have PN : ∀ x, Pm W x → N.E x := fun x hx => (hN.lin.s _ _ ((h.lt _ _ ha).1 (hP x hx))).1
  have fN : ∀ x, nw W x → N.E (f x) := fun x hx => (hN.lin.s _ _ ((h.lt _ _ hb).1 (hfb x hx).2)).1
  obtain ⟨f', ⟨df', r', q⟩, mk⟩ := r2 W f hT (fun x hx => (h.lt _ _ ha).1 (hP x hx)) df (h.rl hS.laws hT df r fN PN) (fun x hx =>
    ⟨(hfb x hx).1.imp_right (h.lt _ _ (fN x hx)).1, (h.lt _ _ hb).1 (hfb x hx).2⟩) H fun x hx => (h.lt _ _ ha).1 (hH x hx)
  exact ⟨f', ⟨df', h.rl' hN.laws hT r', fun x hx => ⟨(h.lt _ _ ha).2 (q x hx).1, fun y hy => (h.lt _ _ (r'.E x hx)).2 ((q x hx).2 y hy)⟩⟩, fun x hx k =>
    (h.r1 _ _ (r'.E x hx) (PT_sg ha)).2 (mk x hx ((h.r1 _ _ (fN x hx) (PT_sg hb)).1 k))⟩

theorem up_part (ha : N.E a) (hb : N.E b) (hab : S.lt a b) (u : Up N a b) : Up S a b := fun W hT hP hco =>
  (cof_part h hS hN hT hb fun x hx => hS.lin.tr _ _ _ (hP x hx) hab).2 (u W hT (fun x hx => (h.lt _ _ ha).1 (hP x hx)) ((cof_part h hS hN hT ha hP).1 hco))

/-- The parts below a point of N are the same in N and in S. -/
theorem rs_part (hv : N.E v) : rs N v = rs S v := by
  have e : ∀ {x}, S.lt x v → N.E x := fun k => (hN.lin.s _ _ ((h.lt _ _ hv).1 k)).1
  refine sr_ext (fun x => ?_) (fun x y => ?_) (fun x l => ?_) (fun x y => ?_) fun x => ?_
  · exact ⟨fun k => ⟨h.sub _ k.1, (h.lt _ _ hv).2 k.2⟩, fun k => ⟨e k.2, (h.lt _ _ hv).1 k.2⟩⟩
  · exact ⟨fun k => ⟨(h.lt _ _ (hN.lin.s _ _ k.1).2).2 k.1, (h.lt _ _ hv).2 k.2⟩, fun k => ⟨(h.lt _ _ (e k.2)).1 k.1, (h.lt _ _ hv).1 k.2⟩⟩
  · constructor
    · rintro ⟨k1, k2, k3⟩
      obtain ⟨a, b, -⟩ := hN.laws.s1 _ _ k1
      exact ⟨(h.r1 _ _ a b).2 k1, (h.lt _ _ hv).2 k2, fun i hi => (h.lt _ _ hv).2 (k3 i hi)⟩
    · rintro ⟨k1, k2, k3⟩
      exact ⟨(h.r1 _ _ (e k2) (h.pt (hS.laws.s1 _ _ k1).2.1 fun i hi => e (k3 i hi))).1 k1, (h.lt _ _ hv).1 k2, fun i hi => (h.lt _ _ hv).1 (k3 i hi)⟩
  · exact ⟨fun k => ⟨(h.r2 _ _ (hN.laws.s2 _ _ k.1).2.1).2 k.1, (h.lt _ _ hv).2 k.2⟩, fun k => ⟨(h.r2 _ _ (e k.2)).1 k.1, (h.lt _ _ hv).1 k.2⟩⟩
  · exact ⟨fun k => ⟨(h.g _ (hN.gE _ k.1)).2 k.1, (h.lt _ _ hv).2 k.2⟩, fun k => ⟨(h.g _ (e k.2)).1 k.1, (h.lt _ _ hv).1 k.2⟩⟩

omit hN hS in
theorem SubM.trans {R : Sr (Num M)} (h' : SubM S R) : SubM N R :=
  ⟨fun x hx => h'.sub _ (h.sub x hx), fun x y hy => (h'.lt _ _ (h.sub y hy)).trans (h.lt _ _ hy), fun x l hx hl =>
    (h'.r1 _ _ (h.sub x hx) ⟨fun i hi => h.sub _ (hl.1 i hi), fun i j hj hij => (hl.2 i j hj hij).imp_right (h.lt _ _ (hl.1 i (lt_tr _ _ _ hij hj))).2⟩).trans (h.r1 _ _ hx hl),
    fun x y hy => (h'.r2 _ _ (h.sub y hy)).trans (h.r2 _ _ hy), fun x hx => (h'.g _ (h.sub x hx)).trans (h.g x hx), fun x l hx hg k =>
    h.out x l hx hg ((h'.r1 _ _ (h.sub x hx) (h'.out x l (h.sub x hx) (fun q => hg ((h.g x hx).1 q)) k)).1 k)⟩

/-- A certificate in N is one in S. -/
theorem cert_part {J : Num M → Num M → Sr (Num M) → Prop} {α : Num M → Num M} (hv : N.E v) (C : CrtJ J N v α) : CrtJ J S v α := by
  have αE : ∀ l, N.E (α l) := fun l => (hN.lin.s _ _ (C.lt l)).1
  have e : ∀ l, rs N (α l) = rs S (α l) := fun l => rs_part h hS hN (αE l)
  refine ⟨C.dt, fun l => (h.lt _ _ hv).2 (C.lt l), fun l l' q => (C.mo l l' q).imp_right (h.lt _ _ (αE l')).2, fun x q => ?_, fun l => e l ▸ (C.sub l).trans h, fun l V₀ hd hn st => ?_⟩
  · obtain ⟨l, hl⟩ := C.cof x ((h.lt _ _ hv).1 q)
    exact ⟨l, (h.lt _ _ (αE l)).2 hl⟩
  · obtain ⟨l', hl', q⟩ := C.ex l V₀ (fun q => hd ((h.lt _ _ hv).2 q)) (fun x hx q => hn x hx ((h.lt _ _ hv).2 q)) (by rw [e l]; exact st)
    refine ⟨l', hl', q.imp ?_ fun q => by rw [← e l']; exact q⟩
    rintro ⟨g, dg, rg, hg⟩
    refine ⟨g, dg, by rw [← e]; exact rg, fun x hx y hy => ?_⟩
    have gE := (rg.E x hx).1
    exact (h.lt _ _ gE).2 (hg x hx y ((h.lt _ _ (αE l)).1 hy))
end part

/-! ### 3. Models -/

/-- **Models** (compare `Mod`). -/
structure ModM (N : Sr (Num M)) : Prop where
  dN : DnS N
  gd : GdM N
  g3 : G3 N
  wf : WfM N
  fre : Fre N
  cert : ∃ a b e, CtW N a b e
  r1 : ∀ a b, N.R1 a b → Ref1 N a b
  r2 : ∀ a b, N.R2 a b → Ref2 N a b ∧ Up N a b

/-- **A legal task over a model is realized in a larger model**, with no new good points. -/
theorem ModM.extend (hN : ModM N) (hL : LegM N V₀) : ∃ V, Run N V₀ V ∧ ModM (frS N V) ∧ SubM N (frS N V) := by
  obtain ⟨Rs, dR, room, res⟩ := split hN.dN hN.fre
  obtain ⟨V, dV, v0, ok, nr⟩ := run_ex dR hN.dN hN.gd room hL.1
  have h : Run N V₀ V := ⟨hN.dN, hN.gd, dV, v0, fun n => (ok n).1, _, dt_en, fun t m => (en_fair t m).imp fun n q => ⟨q.1, by rw [q.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, fun n => (ok n).2⟩
  have hs := fr_sub h
  have I := h.invF
  obtain ⟨wf, lr⟩ := hL.2 V h
  have gd : GdM (frS N V) := ⟨I.laws, I.lin, fun c hc => I.E _ (I.gE _ hc), I.gd, fun c g hg k => by
    have gE := I.gE _ hg
    have cE := (hN.gd.lin.s _ _ ((I.lt _ _ gE).1 (LL_sg.1 (I.laws.s1 _ _ k).2.2))).1
    exact hN.gd.g2 _ _ hg ((I.a1 _ _ cE (PT_sg gE)).1 k)⟩
  have g3 : G3 (frS N V) := fun c x hc k => by
    have cE := I.gE _ hc
    refine (I.a2 _ _ cE).2 (hN.g3 c x hc fun H hH => ?_)
    obtain ⟨y, k1, k2, k3⟩ := k H fun z hz => (I.lt _ _ cE).2 (hH z hz)
    have k2 := (I.lt _ _ cE).1 k2
    have yE := (hN.gd.lin.s _ _ k2).1
    exact ⟨y, (I.a2 _ _ yE).1 k1, k2, fun z hz => (I.lt _ _ yE).1 (k3 z hz)⟩
  have fre : Fre (frS N V) := fun b => by
    obtain ⟨b', hb'⟩ := bd_m (Ops.cp 1 V₀)
    obtain ⟨c, c1, c2⟩ := mx_ex b b'
    obtain ⟨x, x1, x2, x3⟩ := res c
    refine ⟨x, lt_tr _ _ _ c1 x1, fun ⟨n, q⟩ => ?_⟩
    have q := (((st_inv hN.dN hN.gd (h.ok n).1).2 x).1 q).resolve_left x2
    exact num_irr _ (lt_tr _ _ _ x1 (lt_tr _ _ _ (hb' _ (nr n x q x3)) c2))
  obtain ⟨a, b, e, C⟩ := hN.cert
  have cert : CtW (frS N V) a b e := ⟨C.da, C.db, C.de, fun v hv => cert_part hs gd hN.gd (hN.gd.gE _ hv) (C.k v hv)⟩
  have r2 : ∀ a b, (frS N V).R2 a b → Ref2 (frS N V) a b ∧ Up (frS N V) a b := fun a b hab => by
    obtain ⟨aE, bE, lt⟩ := I.laws.s2 _ _ hab
    by_cases hb : N.E b
    · have ha := (hN.gd.lin.s _ _ ((I.lt _ _ hb).1 lt)).1
      obtain ⟨q1, q2⟩ := hN.r2 _ _ ((I.a2 _ _ hb).1 hab)
      exact ⟨ref2_part hs gd hN.gd ha hb q1, up_part hs gd hN.gd ha hb lt q2⟩
    · by_cases ha : N.E a
      · exact ⟨lr a b ha hb hab, fr_up_old h hN.g3 ha hb hab⟩
      · exact ⟨fr_ref2 h ha hab, fr_up h ha hab⟩
  have r1 : ∀ a b, ¬ (frS N V).G a → (frS N V).R1 a b → Ref1 (frS N V) a b := fun a b hg hab => by
    by_cases ha : N.E a
    · have hb := hs.out a b ha hg hab
      exact ref1_part hs gd hN.gd ha hb (hN.r1 _ _ ((I.a1 _ _ ha hb).1 hab))
    · exact fr_ref1 h ha hab
  exact ⟨V, h, ⟨h.dnF, gd, g3, wf, fre, ⟨a, b, e, cert⟩, good_ref h.dnF gd wf fre (fun v hv => cert.cert hv) r1 r2, r2⟩, hs⟩

#print axioms split
#print axioms ModM.extend
end QiOutside
