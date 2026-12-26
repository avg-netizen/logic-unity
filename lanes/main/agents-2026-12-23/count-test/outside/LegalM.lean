import RealM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Lemma 1 in a model of ACA₀**, second part: a template realized above N in S is legal over N. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {V f g k : Num M → Num M} {V₀ W Q F G U B d x y l t w τ n m j a b c H H₀ : Num M} {D : Num M → Prop}

/-- Well-ordered in the sense of the model: each nonempty set has a least element. -/
def WfM (S : Sr (Num M)) : Prop := ∀ P : Num M → Prop, Dn₁ P → (∃ x, S.E x ∧ P x) → ∃ x, S.E x ∧ P x ∧ ∀ y, S.E y → P y → ¬ S.lt y x

/-- g gives a copy of V₀ in S above H₀, and is the identity on N; its lists lie in D. -/
structure RlN (N S : Sr (Num M)) (H₀ : Num M) (D : Num M → Prop) (V₀ : Num M) (g : Num M → Num M) : Prop where
  dt : Dt₁ g
  id : ∀ x, N.E x → g x = x
  E : ∀ x, nw V₀ x → S.E (g x) ∧ ∀ h, Ops.mem h H₀ → S.lt h (g x)
  lt : ∀ x y, ql V₀ x y → S.lt (g x) (g y)
  r1 : ∀ x t, p1 V₀ x t → S.R1 (g x) (mp g t)
  r2 : ∀ x y, p2 V₀ x y → S.R2 (g x) (g y)
  rx : ∀ x y, px V₀ x y → S.R2 (g x) (g y)
  d1 : ∀ x, nw V₀ x → D (Ops.sg (g x))
  d2 : ∀ x t, p1 V₀ x t → D (mp g t)

/-- The copy gives a covering of the first stage. -/
theorem cv_start (hN : GdM N) (hS : TgM N S H₀ D) (h1 : ∀ c l, N.G c → PT S l → LL S.lt (Ops.sg c) l → S.R1 c l) (hV : StaM N V₀) (hD : DnS N) (r : RlN N S H₀ D V₀ g) :
    CvM N S H₀ D (stS N V₀) g := by
  obtain ⟨I, E0⟩ := st_inv hD hN hV
  have nd := hV.nE
  have nN : ∀ {x}, nw V₀ x → ¬ N.E x := fun hx k => hV.ok.new _ hx (.inl k)
  have ab : ∀ x y, N.E x → nw V₀ y → S.lt x (g y) := fun x y hx hy => hS.fl _ (r.E y hy).1 (r.E y hy).2 x hx
  have lt : ∀ x y, (stS N V₀).lt x y → S.lt (g x) (g y) := by
    rintro x y ⟨(k | k) | ⟨hy, k | ⟨hx, -⟩⟩ | ⟨hx, k | k | ⟨k, -⟩⟩ | k, n1, n2⟩
    · obtain ⟨xE, yE⟩ := hN.lin.s _ _ k
      rw [r.id x xE, r.id y yE]; exact (hS.lt _ _ yE).2 k
    · exact absurd k.2 n2
    · exact absurd (hN.lin.s _ _ k).2 nd
    · rw [r.id x hx]; exact ab x y hx hy
    · exact absurd k n2
    · exact absurd (hN.lin.s _ _ k).1 nd
    · exact absurd k nd
    · exact r.lt _ _ k
  have E : ∀ x, (stS N V₀).E x → S.E (g x) := fun x hx => ((E0 x).1 hx).elim (fun k => by rw [r.id x k]; exact hS.sub _ k) fun k => (r.E x k).1
  have idl : ∀ {l}, PT N l → mp g l = l := fun {l} hl => mp_eq r.dt _ _ rfl fun i hi => (r.id _ (hl.1 i hi)).symm
  -- order in the insertion and in the stage
  have il : ∀ {l l'}, (∀ i, below i (Ops.ln l) → (stS N V₀).E (Ops.gt l i)) → (∀ i, below i (Ops.ln l') → (stS N V₀).E (Ops.gt l' i)) →
      Pat.LE (InsL (topS N (Hi N) (Ops.cp 0 V₀)) V₀) l l' → Pat.LE S.lt (mp g l) (mp g l') := fun p q k => mp_LE r.dt (fun i hi hi' k => lt _ _ ⟨k, (p i hi).2, (q i hi').2⟩) k
  have q1 : ∀ x l, (stS N V₀).R1 x l → S.R1 (g x) (mp g l) ∧ (¬ N.E x → D (mp g l)) := by
    intro x l k
    obtain ⟨xE, p, ll⟩ := I.laws.s1 _ _ k
    have pS : PT S (mp g l) := by
      refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
      · rw [mp_ln r.dt] at hi; rw [mp_gt r.dt _ hi]; exact E _ (p.1 i hi)
      · rw [mp_ln r.dt] at hj; rw [mp_gt r.dt _ hj, mp_gt r.dt _ (lt_tr _ _ _ hij hj)]
        exact (p.2 i j hj hij).imp (congrArg g) (lt _ _)
    have lS : LL S.lt (Ops.sg (g x)) (mp g l) := by rw [← mp_sg r.dt]; exact mp_LL r.dt (fun _ _ _ => lt _ _) ll
    obtain ⟨⟨-, -, ⟨k1, t, k2, k3⟩ | ⟨k1, ⟨t, k2, k3⟩ | ⟨k2, -⟩⟩⟩, n1, n2⟩ := k
    · have xN := k1.resolve_right n1
      refine ⟨?_, fun q => absurd xN q⟩
      rcases k2 with k2 | ⟨k2, -⟩
      · obtain ⟨-, tN, -⟩ := hN.laws.s1 _ _ k2
        have := hS.r1 _ _ k2
        rw [← idl tN] at this
        rw [r.id x xN] at lS ⊢
        exact hS.laws.btw _ _ _ this pS lS (il p.1 (fun i hi => I.E _ (tN.1 i hi)) k3)
      · rw [r.id x xN] at lS ⊢; exact h1 _ _ (k2.resolve_right n1) pS lS
    · have tE : ∀ i, below i (Ops.ln t) → (stS N V₀).E (Ops.gt t i) := fun i hi => (E0 _).2 ((hV.ok.par _ _ i k2 hi).symm.imp_left fun q =>
        q.elim (fun q => absurd (hN.lin.s _ _ q).2 nd) fun q => q.1)
      have le := il p.1 tE k3
      exact ⟨hS.laws.btw _ _ _ (r.r1 _ _ k2) pS lS le, fun _ => hS.low _ _ (r.d2 _ _ k2) pS le⟩
    · exact absurd k2 (hV.mu x)
  refine ⟨⟨lt, E, fun x l k => (q1 x l k).1, ?_⟩, r.id, fun q hq hn => (r.E q (((E0 q).1 hq).resolve_left hn)).2, fun q hq hn => r.d1 q (((E0 q).1 hq).resolve_left hn), fun q l hn k => (q1 q l k).2 hn⟩
  rintro x y ⟨(k | k) | ⟨hy, z, hz, k⟩ | k, n1, n2⟩
  · obtain ⟨xE, yE, -⟩ := hN.laws.s2 _ _ k
    rw [r.id x xE, r.id y yE]; exact hS.r2 _ _ k
  · exact absurd k.1 n2
  · rcases hz with rfl | hz
    · exact r.rx _ _ k
    · have zN : N.E z := (hV.ok.sx _ _ k).2.elim (fun q => (hN.laws.s2 _ _ q).1) fun q => hN.gE _ q.2.1
      have hz := hz.elim id fun q => absurd (q.1 ▸ zN) nd
      have := r.rx _ _ k
      rw [r.id z zN] at this
      rw [r.id x (hN.laws.s2 _ _ hz).1]
      exact hS.laws.tr2 _ _ _ (hS.r2 _ _ hz) this
  · exact r.r2 _ _ k

/-- **V₀ is legal over N**: it may stand above N, and each free extension is well-ordered and reflects from N downwards. -/
def LegM (N : Sr (Num M)) (V₀ : Num M) : Prop :=
  StaM N V₀ ∧ ∀ V, Run N V₀ V → WfM (frS N V) ∧ ∀ c u, N.E c → ¬ N.E u → (frS N V).R2 c u → Ref2 (frS N V) c u

/-- **Lemma 1.** -/
theorem legal (hN : GdM N) (hD : DnS N) (hS : TgM N S H₀ D) (hW : WfM S) (hs : SubM N S) (h1 : ∀ c l, N.G c → PT S l → LL S.lt (Ops.sg c) l → S.R1 c l) (hV : StaM N V₀)
    (r : RlN N S H₀ D V₀ g) : LegM N V₀ := by
  refine ⟨hV, fun V h => ?_⟩
  obtain ⟨f, df, cf, cv, -⟩ := fr_cov h hS r.dt (cv_start hN hS h1 hV hD r)
  have I := h.invF
  have id := (cv (zero M)).id
  refine ⟨fun P dP ⟨x, hx, px⟩ => ?_, fun c u hc hu hcu => ?_⟩
  · have dE := h.dnF.E
    obtain ⟨-, -, ⟨x', hx', px', rfl⟩, hm⟩ := hW (fun y => ∃ x, (frS N V).E x ∧ P x ∧ y = f x) (by
      generalize (frS N V).E = e at dE; dn) ⟨f x, cf.E x hx, x, hx, px, rfl⟩
    exact ⟨x', hx', px', fun y hy py k => hm (f y) (cf.E y hy) ⟨y, hy, py, rfl⟩ (cf.lt _ _ k)⟩
  · intro W k hT hP dk rk hb H hH
    obtain ⟨-, ⟨n, un⟩, -⟩ := I.laws.s2 _ _ hcu
    have r0 := cf.r2 _ _ hcu
    rw [id c hc] at r0
    have PN : ∀ x, Pm W x → N.E x := fun x hx => (h.gd.lin.s _ _ ((I.lt _ _ hc).1 (hP x hx))).1
    have dfk := dt_comp df dk
    have rS : Rl S W fun x => f (k x) := ⟨fun x hx => cf.E _ (rk.E x hx), fun x y q => cf.lt _ _ (rk.lt _ _ q), fun x t q => by rw [← mp_mp df dk dfk]; exact cf.r1 _ _ (rk.r1 _ _ q),
      fun x y q => cf.r2 _ _ (rk.r2 _ _ q), fun x y q => cf.r2 _ _ (rk.rx _ _ q), fun x hx => by rw [rk.fx x hx]; exact id x (PN x hx)⟩
    obtain ⟨k', ⟨dk', rk', hk'⟩, mk⟩ := (hS.ref2 _ _ ((cv n).tz u un hu) r0).1 W _ hT (fun x hx => (hS.lt _ _ hc).2 ((I.lt _ _ hc).1 (hP x hx))) dfk rS (fun x hx =>
      ⟨(hb x hx).1.elim (fun q => .inl (by rw [q]; exact id c hc)) fun q => .inr (by rw [← id c hc]; exact cf.lt _ _ q), cf.lt _ _ (hb x hx).2⟩) H fun y hy => (hS.lt _ _ hc).2 ((I.lt _ _ hc).1 (hH y hy))
    have kN : ∀ x, nw W x → N.E (k' x) := fun x hx => (h.gd.lin.s _ _ ((hS.lt _ _ hc).1 (hk' x hx).1)).1
    have rN := hs.rl hS.laws hT dk' rk' kN PN
    refine ⟨k', ⟨dk', (fr_sub h).rl' h.gd.laws hT rN, fun x hx => ⟨(I.lt _ _ hc).2 ((hS.lt _ _ hc).1 (hk' x hx).1), fun y hy => (I.lt _ _ (kN x hx)).2 ((hS.lt _ _ (kN x hx)).1 ((hk' x hx).2 y hy))⟩⟩, fun x hx q => ?_⟩
    have q := cf.r1 _ _ q
    rw [mp_sg df] at q
    exact (I.a1 _ _ (kN x hx) (PT_sg hc)).2 ((hs.r1 _ _ (kN x hx) (PT_sg hc)).1 (mk x hx q))

#print axioms cv_start
#print axioms legal
end QiOutside
