import ExtM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Unions of chains of models, in a model of ACA₀** (compare `lim`, `lim_mod`). The chain is one family of sets, given by an arithmetical formula with the index as a number. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {S S' : Sr (Num M)} {c : Num M → Sr (Num M)} {x y l t n m v : Num M}

/-- The union of a chain. -/
def limS (c : Num M → Sr (Num M)) : Sr (Num M) where
  E x := ∃ n, (c n).E x
  lt x y := ∃ n, (c n).lt x y
  R1 x l := ∃ n, (c n).R1 x l
  R2 x y := ∃ n, (c n).R2 x y
  G x := ∃ n, (c n).G x

/-- A family of sets, given at once. -/
structure DnF (c : Num M → Sr (Num M)) : Prop where
  E : Dn₂ fun n x => (c n).E x
  lt : Dn₃ fun n x y => (c n).lt x y
  R1 : Dn₃ fun n x y => (c n).R1 x y
  R2 : Dn₃ fun n x y => (c n).R2 x y
  G : Dn₂ fun n x => (c n).G x

theorem DnF.lim (h : DnF c) : DnS (limS c) := by
  have k1 : ∀ {E : Num M → Num M → Prop}, Dn₂ E → Dn₁ fun x => ∃ n, E n x := by intro E h; dn
  have k2 : ∀ {E : Num M → Num M → Num M → Prop}, Dn₃ E → Dn₂ fun x y => ∃ n, E n x y := by intro E h; dn
  exact ⟨k1 h.E, k2 h.lt, k2 h.R1, k2 h.R2, k1 h.G⟩

theorem SubM.LL {l'} (h : SubM S S') (hl : ∀ i, below i (Ops.ln l') → S.E (Ops.gt l' i)) : LL S'.lt l l' ↔ LL S.lt l l' :=
  ⟨LL_mono fun i _ hi q => (h.lt _ _ (hl i hi)).1 q, LL_mono fun i _ hi q => (h.lt _ _ (hl i hi)).2 q⟩
theorem SubM.PT (h : SubM S S') (hl : PT S l) : PT S' l :=
  ⟨fun i hi => h.sub _ (hl.1 i hi), fun i j hj hij => (hl.2 i j hj hij).imp_right (h.lt _ _ (hl.1 i (lt_tr _ _ _ hij hj))).2⟩
theorem SubM.self (h : Lw S) : SubM S S := ⟨fun _ h => h, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ _ k => (h.s1 _ _ k).2.1⟩
theorem SubM.upR1 (h : SubM S S') (hS : Lw S) (k : S.R1 x l) : S'.R1 x l := (h.r1 _ _ (hS.s1 _ _ k).1 (hS.s1 _ _ k).2.1).2 k
theorem SubM.upR2 (h : SubM S S') (hS : Lw S) (k : S.R2 x l) : S'.R2 x l := (h.r2 _ _ (hS.s2 _ _ k).2.1).2 k
theorem SubM.upL (h : SubM S S') (hS : LinS S) (k : S.lt x l) : S'.lt x l := (h.lt _ _ (hS.s _ _ k).2).2 k

theorem join (m n : Num M) : ∃ k, Le m k ∧ Le n k := (num_tri m n).elim (fun k => ⟨n, .inr k, .inl rfl⟩) fun k => k.elim (fun k => ⟨n, .inl k, .inl rfl⟩) fun k => ⟨m, .inl rfl, .inr k⟩

section lim
variable (dc : DnF c) (hc : ∀ n, GdM (c n)) (hs : ∀ n, SubM (c n) (c (succ n)))
include dc hc hs

theorem chain_sub (h : Le m n) : SubM (c m) (c n) := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  obtain ⟨h1, h2, h3, h4, h5⟩ := dc
  have key : ∀ {E : Num M → Num M → Prop} {L R1 R2 : Num M → Num M → Num M → Prop} {G : Num M → Num M → Prop}, Dn₂ E → Dn₃ L → Dn₃ R1 → Dn₃ R2 → Dn₂ G →
      Dn₁ fun n => Le m n → (∀ x, E m x → E n x) ∧ (∀ x y, E m y → (L n x y ↔ L m x y)) ∧
        (∀ x l, E m x → ((∀ i, Ops.lt i (Ops.ln l) → E m (Ops.gt l i)) ∧ ∀ i j, Ops.lt j (Ops.ln l) → Ops.lt i j → Ops.gt l j = Ops.gt l i ∨ L m (Ops.gt l j) (Ops.gt l i)) → (R1 n x l ↔ R1 m x l)) ∧
        (∀ x y, E m y → (R2 n x y ↔ R2 m x y)) ∧ (∀ x, E m x → (G n x ↔ G m x)) ∧
        ∀ x l, E m x → ¬ G m x → R1 n x l → ((∀ i, Ops.lt i (Ops.ln l) → E m (Ops.gt l i)) ∧ ∀ i j, Ops.lt j (Ops.ln l) → Ops.lt i j → Ops.gt l j = Ops.gt l i ∨ L m (Ops.gt l j) (Ops.gt l i)) := by
    intro E L R1 R2 G q1 q2 q3 q4 q5
    have dl : Dn₂ (Le (M := M)) := by show Dn₂ fun j n : Num M => Le j n; unfold Le; dn
    dn
  have d : Dn₁ fun n => Le m n → SubM (c m) (c n) := Dn.congr (key h1 h2 h3 h4 h5) fun d => forall_congr' fun _ =>
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  refine Dn₁.ind d (fun g => ?_) (fun n ih g => ?_) n h
  · rw [le_zero g]; exact SubM.self (hc _).laws
  · rcases le_succ.1 g with g | g
    · exact (ih g).trans (hs n)
    · rw [← g]; exact SubM.self (hc _).laws

/-- Each list over the union belongs to one stage. -/
theorem lim_pt (h : ∀ i, below i (Ops.ln l) → ∃ n, (c n).E (Ops.gt l i)) : ∃ n, ∀ i, below i (Ops.ln l) → (c n).E (Ops.gt l i) := by
  have a2 := dt_gt (M := M); have h1 := dc.E
  obtain ⟨e, e1, e2⟩ := choose_ex (R := fun i n => (c n).E (Ops.gt l i)) (by
    have k : ∀ {E : Num M → Num M → Prop}, Dn₂ E → Dn₂ fun i n => E n (Ops.gt l i) := by intro E h; dn
    exact k h1) (Ops.ln l) h
  have e1 : Ops.ln e = Ops.ln l := e1
  obtain ⟨b, hb⟩ := bd_l e
  exact ⟨b, fun i hi => (chain_sub dc hc hs (.inr (lt_tr _ _ _ (lt_sg _) (hb i (by rw [e1]; exact hi))))).sub _ (e2 i hi)⟩

theorem lim_sub (n : Num M) : SubM (c n) (limS c) := by
  have hS := fun {m n} (h : Le m n) => chain_sub dc hc hs h
  have two : ∀ {R : Num M → Prop} {A : Prop}, (∀ m k, Le m k → Le n k → R m → R k) → (∀ k, Le n k → (R k ↔ A)) → ((∃ m, R m) ↔ A) := fun {R A} h1 h2 =>
    ⟨fun ⟨m, k⟩ => by obtain ⟨j, j1, j2⟩ := join m n; exact (h2 j j2).1 (h1 m j j1 j2 k), fun k => ⟨n, (h2 n (.inl rfl)).2 k⟩⟩
  exact ⟨fun x hx => ⟨n, hx⟩, fun x y hy => two (fun m k h _ q => (hS h).upL (hc m).lin q) fun k h => (hS h).lt _ _ hy,
    fun x l hx hl => two (fun m k h _ q => (hS h).upR1 (hc m).laws q) fun k h => (hS h).r1 _ _ hx hl,
    fun x y hy => two (fun m k h _ q => (hS h).upR2 (hc m).laws q) fun k h => (hS h).r2 _ _ hy,
    fun x hx => two (fun m k h _ q => ((hS h).g _ ((hc m).gE _ q)).2 q) fun k h => (hS h).g _ hx,
    fun x l hx hg ⟨m, k⟩ => by obtain ⟨j, j1, j2⟩ := join m n; exact (hS j2).out _ _ hx hg ((hS j1).upR1 (hc m).laws k)⟩

theorem lim_PT (h : PT (limS c) l) : ∃ n, PT (c n) l := by
  obtain ⟨n, hn⟩ := lim_pt dc hc hs h.1
  exact ⟨n, (lim_sub dc hc hs n).pt h hn⟩

/-- **The union has the laws.** -/
theorem lim_gd : GdM (limS c) := by
  have hS := fun {m n} (h : Le m n) => chain_sub dc hc hs h
  have hU := lim_sub dc hc hs
  have hL := fun n => (hc n).laws
  have hP : ∀ {l}, PT (limS c) l → ∀ n, ∃ k, Le n k ∧ PT (c k) l := fun h n => by
    obtain ⟨m, hm⟩ := lim_PT dc hc hs h
    obtain ⟨k, k1, k2⟩ := join m n
    exact ⟨k, k2, (hS k1).PT hm⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun x ⟨n, h⟩ => ⟨n, (hc n).gE _ h⟩, ?_, ?_⟩
  · rintro x l ⟨n, h⟩
    obtain ⟨a, b, c⟩ := (hL n).s1 _ _ h
    exact ⟨⟨n, a⟩, (hU n).PT b, ((hU n).LL b.1).2 c⟩
  · rintro x l ⟨n, h⟩
    obtain ⟨a, b, c⟩ := (hL n).s2 _ _ h
    exact ⟨⟨n, a⟩, ⟨n, b⟩, ⟨n, c⟩⟩
  · rintro x l t ⟨n, h⟩ hl hx hlt
    obtain ⟨k, k1, k2⟩ := hP hl n
    have h := (hS k1).upR1 (hL n) h
    exact ⟨k, (hL k).btw _ _ _ h k2 (((hU k).LL k2.1).1 hx) (hlt.imp_right ((hU k).LL ((hL k).s1 _ _ h).2.1.1).1)⟩
  · rintro x y ⟨n, h⟩; exact ⟨n, (hL n).sub _ _ h⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩
    obtain ⟨k, k1, k2⟩ := join m n
    exact ⟨k, (hL k).tr1 _ _ _ ((hS k1).upR1 (hL m) h) ((hS k2).upR1 (hL n) h')⟩
  · rintro x y l ⟨m, h⟩ ⟨n, h'⟩
    obtain ⟨k, k1, k2⟩ := join m n
    exact ⟨k, (hL k).tr2 _ _ _ ((hS k1).upR2 (hL m) h) ((hS k2).upR2 (hL n) h')⟩
  · rintro x y z ⟨m, h⟩ ⟨n, h'⟩ hxy
    obtain ⟨k, k1, k2⟩ := join m n
    have h' := (hS k2).upR1 (hL n) h'
    exact ⟨k, (hL k).mix _ _ _ ((hS k1).upR2 (hL m) h) h' (((hU k).lt _ _ ((hL k).s1 _ _ h').1).1 hxy)⟩
  · rintro x y ⟨n, h⟩; exact ⟨⟨n, ((hc n).lin.s _ _ h).1⟩, ⟨n, ((hc n).lin.s _ _ h).2⟩⟩
  · rintro x ⟨n, h⟩; exact (hc n).lin.irr _ h
  · rintro x y z ⟨m, h⟩ ⟨n, h'⟩
    obtain ⟨k, k1, k2⟩ := join m n
    exact ⟨k, (hc k).lin.tr _ _ _ ((hS k1).upL (hc m).lin h) ((hS k2).upL (hc n).lin h')⟩
  · rintro x y ⟨m, h⟩ ⟨n, h'⟩
    obtain ⟨k, k1, k2⟩ := join m n
    exact ((hc k).lin.tot _ _ ((hS k1).sub _ h) ((hS k2).sub _ h')).imp_right (Or.imp (fun q => ⟨k, q⟩) fun q => ⟨k, q⟩)
  · rintro x l ⟨n, h⟩ hl hx
    obtain ⟨k, k1, k2⟩ := hP hl n
    exact ⟨k, (hc k).g1 _ _ (((hS k1).g _ ((hc n).gE _ h)).2 h) k2 (((hU k).LL k2.1).1 hx)⟩
  · rintro x g ⟨n, hg⟩ ⟨m, h⟩
    obtain ⟨k, k1, k2⟩ := join m n
    exact ⟨k, (hc k).g2 _ _ (((hS k2).g _ ((hc n).gE _ hg)).2 hg) ((hS k1).upR1 (hL m) h)⟩
end lim

/-- The two parts of a pair. -/
theorem prj : ∃ π σ : Num M → Num M, Dt₁ π ∧ Dt₁ σ ∧ ∀ x y, π (Ops.pr x y) = x ∧ σ (Ops.pr x y) = y := by
  have a5 := dt_pr (M := M)
  obtain ⟨π, d1, h1⟩ := skol (M := M) (R := fun _ q x => ∃ y, q = Ops.pr x y) (by dn)
  obtain ⟨σ, d2, h2⟩ := skol (M := M) (R := fun _ q y => ∃ x, q = Ops.pr x y) (by dn)
  refine ⟨π (zero M), σ (zero M), show Dt (Cx.nil M).more fun d => π (zero M) d.2 from .fn₂ d1 (.const _ _) (.last _), show Dt (Cx.nil M).more fun d => σ (zero M) d.2 from .fn₂ d2 (.const _ _) (.last _), fun x y => ?_⟩
  obtain ⟨y', e⟩ := h1 (zero M) (Ops.pr x y) ⟨x, y, rfl⟩
  obtain ⟨x', e'⟩ := h2 (zero M) (Ops.pr x y) ⟨y, x, rfl⟩
  exact ⟨(pr_inj _ _ _ _ e).1.symm, (pr_inj _ _ _ _ e').2.symm⟩

/-- Certificates with witnesses for all members of a chain at once. -/
def CtF (c : Num M → Sr (Num M)) : Prop := ∃ (a b : Num M → Num M → Num M) (e : Num M → Num M → Prop), Dt₂ a ∧ Dt₂ b ∧ Dn₂ e ∧ ∀ n, CtW (c n) (a n) (b n) (e n)

/-- **The union of a chain of models is a model**, if infinitely many numbers are left over. -/
theorem lim_mod (dc : DnF c) (hw : CtF c) (hc : ∀ n, ModM (c n)) (hs : ∀ n, SubM (c n) (c (succ n))) (fr : Fre (limS c)) : ModM (limS c) := by
  have hg := fun n => (hc n).gd
  have hU := lim_sub dc hg hs
  have gd := lim_gd dc hg hs
  have cert : ∃ a b e, CtW (limS c) a b e := by
    obtain ⟨a, b, e, da, db, de, C⟩ := hw
    obtain ⟨π, σ, dπ, -, hπ⟩ := prj (M := M)
    obtain ⟨ν', dν', hν'⟩ := skol (R := fun _ v n => (c n).G v) (by
      have k : ∀ {E : Num M → Num M → Prop}, Dn₂ E → Dn₃ fun _ v n : Num M => E n v := by intro E h; dn
      exact k dc.G)
    obtain ⟨ν, hν⟩ : ∃ ν, ν = ν' (zero M) := ⟨_, rfl⟩
    have dν : Dt₁ ν := by rw [hν]; exact show Dt (Cx.nil M).more fun d => ν' (zero M) d.2 from .fn₂ dν' (.const _ _) (.last _)
    have dq : Dt₁ fun q => ν (π (π (π q))) := show Dt (Cx.nil M).more fun d => ν (π (π (π d.2))) from .fn₁ dν (.fn₁ dπ (.fn₁ dπ (.fn₁ dπ (.last _))))
    refine ⟨fun q => a (ν (π q)) q, fun q => b (ν (π (π (π q)))) q, fun q => e (ν (π (π (π q)))) q, show Dt (Cx.nil M).more fun d => a (ν (π d.2)) d.2 from .fn₂ da (.fn₁ dν (.fn₁ dπ (.last _))) (.last _),
      show Dt (Cx.nil M).more fun d => b (ν (π (π (π d.2)))) d.2 from .fn₂ db dq (.last _), Dn.rel₂ de dq (.last _), fun v hv => ?_⟩
    have vG : (c (ν v)).G v := by rw [hν]; exact hν' _ v hv
    have k := cert_part (hU _) gd (hg _) ((hg _).gE _ vG) ((C (ν v)).k v vG)
    simp only [(hπ _ _).1]
    refine k.mono fun l V₀ K q => ?_
    simp only [JW, (hπ _ _).1]; exact q
  refine ⟨dc.lim, gd, fun v x ⟨n, hv⟩ k => ?_, fun P dP ⟨x, ⟨n, hx⟩, px⟩ => ?_, fr, cert, ?_, ?_⟩
  · have vE := (hg n).gE _ hv
    refine ⟨n, (hc n).g3 v x hv fun H hH => ?_⟩
    obtain ⟨y, k1, k2, k3⟩ := k H fun z hz => ((hU n).lt _ _ vE).2 (hH z hz)
    have k2 := ((hU n).lt _ _ vE).1 k2
    have yE := ((hg n).lin.s _ _ k2).1
    exact ⟨y, ((hU n).r2 _ _ yE).1 k1, k2, fun z hz => ((hU n).lt _ _ yE).1 (k3 z hz)⟩
  · obtain ⟨y, y1, y2, y3⟩ := (hc n).wf P dP ⟨x, hx, px⟩
    refine ⟨y, ⟨n, y1⟩, y2, fun z hz pz h => ?_⟩
    have h := ((hU n).lt _ _ y1).1 h
    exact y3 z ((hg n).lin.s _ _ h).1 pz h
  · rintro a b ⟨n, h⟩
    obtain ⟨a1, b1, -⟩ := (hg n).laws.s1 _ _ h
    exact ref1_part (hU n) gd (hg n) a1 b1 ((hc n).r1 _ _ h)
  · rintro a b ⟨n, h⟩
    obtain ⟨a1, b1, lt⟩ := (hg n).laws.s2 _ _ h
    obtain ⟨q1, q2⟩ := (hc n).r2 _ _ h
    exact ⟨ref2_part (hU n) gd (hg n) a1 b1 q1, up_part (hU n) gd (hg n) a1 b1 (((hU n).lt _ _ b1).2 lt) q2⟩

#print axioms lim_mod
end QiOutside
