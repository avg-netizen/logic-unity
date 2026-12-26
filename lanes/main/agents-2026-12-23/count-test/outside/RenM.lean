import PointM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Change of names.** σ is an involution of the numbers, given by a set. `trS σ S` is the structure S with the names changed by σ. Everything that is defined in the layer
is invariant: laws, tasks, stages of the free extension. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {σ f : Num M → Num M} {V V' Q Q' V₀ x y l l' t t' τ τ' a b c d n H : Num M}

/-! ### 1. Structures -/

structure Ivl (σ : Num M → Num M) : Prop where
  dt : Dt₁ σ
  i : ∀ x, σ (σ x) = x

def trS (σ : Num M → Num M) (S : Sr (Num M)) : Sr (Num M) where
  E x := S.E (σ x)
  lt x y := S.lt (σ x) (σ y)
  R1 x l := S.R1 (σ x) (mp σ l)
  R2 x y := S.R2 (σ x) (σ y)
  G x := S.G (σ x)

variable (hs : Ivl σ)
include hs

theorem Ivl.mm (l : Num M) : mp σ (mp σ l) = l := (mp_mp hs.dt hs.dt (dt_comp hs.dt hs.dt) l).trans (mp_id (dt_comp hs.dt hs.dt) fun i _ => hs.i _)
theorem Ivl.tt (S : Sr (Num M)) : trS σ (trS σ S) = S := by
  refine sr_ext ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp only [trS, hs.i, hs.mm]
theorem Ivl.inj (e : σ x = σ y) : x = y := by rw [← hs.i x, e, hs.i]
theorem Ivl.eq : σ x = y ↔ x = σ y := ⟨fun e => by rw [← e, hs.i], fun e => by rw [e, hs.i]⟩
theorem Ivl.mem : Ops.mem x (mp σ l) ↔ Ops.mem (σ x) l :=
  (im_iff hs.dt _ _).trans ⟨fun ⟨y, h, e⟩ => by rw [← e, hs.i]; exact h, fun h => ⟨_, h, hs.i _⟩⟩
theorem Ivl.mem2 : Ops.mem x (mp (mp σ) l) ↔ Ops.mem (mp σ x) l :=
  (im_iff (dt_mp hs.dt) _ _).trans ⟨fun ⟨y, h, e⟩ => by rw [← e, hs.mm]; exact h, fun h => ⟨_, h, hs.mm _⟩⟩
theorem Ivl.LL {r r' : Num M → Num M → Prop} (e : ∀ x y, r x y ↔ r' (σ x) (σ y)) : LL r l l' ↔ LL r' (mp σ l) (mp σ l') :=
  ⟨mp_LL hs.dt fun _ _ _ => (e _ _).1, LL_mp hs.dt (fun _ _ _ => (e _ _).2) fun _ _ _ => hs.inj⟩
theorem Ivl.LE {r r' : Num M → Num M → Prop} (e : ∀ x y, r x y ↔ r' (σ x) (σ y)) : Pat.LE r l l' ↔ Pat.LE r' (mp σ l) (mp σ l') :=
  or_congr ⟨fun e => by rw [e], fun e => by rw [← hs.mm l, e, hs.mm]⟩ (hs.LL e)
theorem Ivl.LLs : Pat.LL (trS σ S).lt l l' ↔ Pat.LL S.lt (mp σ l) (mp σ l') := hs.LL fun _ _ => Iff.rfl
theorem Ivl.LEs : Pat.LE (trS σ S).lt l l' ↔ Pat.LE S.lt (mp σ l) (mp σ l') := hs.LE fun _ _ => Iff.rfl
theorem Ivl.sg : mp σ (Ops.sg x) = Ops.sg (σ x) := mp_sg hs.dt x
theorem Ivl.all {P P' : Num M → Prop} (e : ∀ x, P x ↔ P' (σ x)) : (∀ i, below i (Ops.ln l) → P (Ops.gt l i)) ↔ ∀ i, below i (Ops.ln (mp σ l)) → P' (Ops.gt (mp σ l) i) := by
  rw [mp_ln hs.dt]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [mp_gt hs.dt _ hi]; exact e _
theorem Ivl.all2 {P P' : Num M → Num M → Prop} (e : ∀ x y, P x y ↔ P' (σ x) (σ y)) :
    (∀ i j, below j (Ops.ln l) → below i j → P (Ops.gt l i) (Ops.gt l j)) ↔ ∀ i j, below j (Ops.ln (mp σ l)) → below i j → P' (Ops.gt (mp σ l) i) (Ops.gt (mp σ l) j) := by
  rw [mp_ln hs.dt]
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hi => by rw [mp_gt hs.dt _ hj, mp_gt hs.dt _ (lt_tr _ _ _ hi hj)]; exact e _ _
theorem Ivl.PT : Pat.PT (trS σ S) l ↔ Pat.PT S (mp σ l) :=
  and_congr (hs.all fun _ => Iff.rfl) (hs.all2 (P := fun a b => b = a ∨ S.lt (σ b) (σ a)) (P' := fun a b => b = a ∨ S.lt b a) fun x y => or_congr ⟨congrArg σ, hs.inj⟩ Iff.rfl)

theorem Ivl.dnS (hD : DnS S) : DnS (trS σ S) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD
  have d := hs.dt; have d' := dt_mp hs.dt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold trS <;> dsimp only <;> dn
theorem Ivl.lin (h : LinS S) : LinS (trS σ S) :=
  ⟨fun _ _ k => h.s _ _ k, fun _ => h.irr _, fun _ _ _ => h.tr _ _ _, fun _ _ hx hy => (h.tot _ _ hx hy).imp_left hs.inj⟩
theorem Ivl.laws (h : Lw S) : Lw (trS σ S) := by
  refine ⟨fun x l k => ?_, fun x y => h.s2 _ _, fun x l t h1 h2 h3 h4 => ?_, fun x y k => ?_, fun x y l h1 h2 => ?_, fun _ _ _ => h.tr2 _ _ _, fun x y z h1 h2 => ?_⟩
  · obtain ⟨a, b, c⟩ := h.s1 _ _ k; exact ⟨a, hs.PT.2 b, hs.LLs.2 (by rw [hs.sg]; exact c)⟩
  · exact h.btw _ _ _ h1 (hs.PT.1 h2) (by rw [← hs.sg]; exact hs.LLs.1 h3) (hs.LEs.1 h4)
  · show S.R1 _ _; rw [hs.sg]; exact h.sub _ _ k
  · exact h.tr1 _ _ _ (by rw [← hs.sg]; exact h1) h2
  · exact h.mix _ _ _ h1 (by rw [← hs.sg]; exact h2)
theorem Ivl.gd (h : GdM S) : GdM (trS σ S) :=
  ⟨hs.laws h.laws, hs.lin h.lin, fun c => h.gE _, fun c l k1 k2 k3 => h.g1 _ _ k1 (hs.PT.1 k2) (by rw [← hs.sg]; exact hs.LLs.1 k3), fun c g k1 k2 => h.g2 _ _ k1 (by rw [← hs.sg]; exact k2)⟩
theorem Ivl.g3 (h : G3 S) : G3 (trS σ S) := fun c x hc k => h _ _ hc fun H hH => by
  obtain ⟨y, k1, k2, k3⟩ := k (mp σ H) fun z hz => hH _ (hs.mem.1 hz)
  exact ⟨σ y, k1, k2, fun z hz => by have := k3 (σ z) (hs.mem.2 (by rw [hs.i]; exact hz)); rwa [show (trS σ S).lt (σ z) y = S.lt (σ (σ z)) (σ y) from rfl, hs.i] at this⟩
theorem Ivl.wf (h : WfM S) : WfM (trS σ S) := fun P dP ⟨x, hx, px⟩ => by
  have d := hs.dt
  obtain ⟨y, h1, h2, h3⟩ := h (fun x => P (σ x)) (by dn) ⟨σ x, hx, by rw [hs.i]; exact px⟩
  exact ⟨σ y, by show S.E _; rw [hs.i]; exact h1, h2, fun z hz pz k => h3 (σ z) hz (by rw [hs.i]; exact pz) (by have : S.lt (σ z) (σ (σ y)) := k; rwa [hs.i] at this)⟩
theorem Ivl.sub (h : SubM N S) : SubM (trS σ N) (trS σ S) :=
  ⟨fun x => h.sub _, fun x y => h.lt _ _, fun x l hx hl => h.r1 _ _ hx (hs.PT.1 hl), fun x y => h.r2 _ _, fun x => h.g _, fun x l hx hg k => hs.PT.2 (h.out _ _ hx hg k)⟩
theorem Ivl.rs : trS σ (rs S (σ a)) = rs (trS σ S) a := by
  refine sr_ext (fun x => Iff.rfl) (fun x y => Iff.rfl) (fun x l => ?_) (fun x y => Iff.rfl) fun x => Iff.rfl
  exact and_congr Iff.rfl (and_congr Iff.rfl (hs.all (P := fun x => S.lt (σ x) (σ a)) (P' := fun x => S.lt x (σ a)) fun _ => Iff.rfl).symm)

/-! ### 2. Tasks and stages -/

omit hs in
/-- V' is the task V with the names changed. -/
structure Rt (σ : Num M → Num M) (V V' : Num M) : Prop where
  c0 : Ops.cp 0 V' = σ (Ops.cp 0 V)
  c1 : Ops.cp 1 V' = mp σ (Ops.cp 1 V)
  p1 : ∀ x t, p1 V' x t ↔ p1 V (σ x) (mp σ t)
  p2 : ∀ x y, p2 V' x y ↔ p2 V (σ x) (σ y)
  px : ∀ x y, px V' x y ↔ px V (σ x) (σ y)
  mu : ∀ x, mu V' x ↔ mu V (σ x)

theorem Rt.symm (h : Rt σ V V') : Rt σ V' V :=
  ⟨by rw [h.c0, hs.i], by rw [h.c1, hs.mm], fun x t => by rw [h.p1, hs.i, hs.mm], fun x y => by rw [h.p2, hs.i, hs.i], fun x y => by rw [h.px, hs.i, hs.i], fun x => by rw [h.mu, hs.i]⟩
theorem pr_im {g : Num M → Num M} (hg : Dt₁ g) (gi : ∀ x, g (g x) = x) (c : Num M) : ∃ D, ∀ x t, Ops.mem (Ops.pr x t) D ↔ Ops.mem (Ops.pr (σ x) (g t)) c := by
  obtain ⟨π, ρ, dπ, dρ, hπ⟩ := prj (M := M)
  have d1 := hs.dt; have a4 := dn_mem (M := M); have a5 := dt_pr (M := M)
  have dh : Dt₁ fun q => Ops.pr (σ (π q)) (g (ρ q)) := by dn
  obtain ⟨D, hD⟩ := sep_ex (R := fun q => ∃ x t, q = Ops.pr x t ∧ Ops.mem (Ops.pr (σ x) (g t)) c) (by dn) (mp (fun q => Ops.pr (σ (π q)) (g (ρ q))) c)
  refine ⟨D, fun x t => (hD _).trans ⟨fun ⟨_, y, u, e, k⟩ => ?_, fun k => ⟨(im_iff dh _ _).2 ⟨_, k, ?_⟩, _, _, rfl, k⟩⟩⟩
  · obtain ⟨rfl, rfl⟩ := pr_inj _ _ _ _ e; exact k
  · show Ops.pr _ _ = _; rw [(hπ _ _).1, (hπ _ _).2, hs.i, gi]
theorem rt_ex (V : Num M) : ∃ V', Rt σ V V' := by
  obtain ⟨A, hA⟩ := pr_im hs (dt_mp hs.dt) hs.mm (Ops.cp 2 V)
  obtain ⟨B, hB⟩ := pr_im hs hs.dt hs.i (Ops.cp 3 V)
  obtain ⟨C, hC⟩ := pr_im hs hs.dt hs.i (Ops.cp 4 V)
  obtain ⟨V', e0, e1, e2, e3, e4, e5⟩ := mk6 (σ (Ops.cp 0 V)) (mp σ (Ops.cp 1 V)) A B C (mp σ (Ops.cp 5 V))
  exact ⟨V', e0, e1, fun x t => by unfold Pat.p1; rw [e2]; exact hA _ _, fun x t => by unfold Pat.p2; rw [e3]; exact hB _ _, fun x t => by unfold Pat.px; rw [e4]; exact hC _ _,
    fun x => by unfold Pat.mu; rw [e5]; exact hs.mem⟩

section task
variable (h : Rt σ V V')
include h
theorem Rt.nw : nw V' x ↔ nw V (σ x) := by unfold Pat.nw; rw [h.c1]; exact hs.mem
theorem Rt.ql : ql V' x y ↔ ql V (σ x) (σ y) := by
  unfold Pat.ql; rw [h.c1, mp_ln hs.dt]
  refine exists_congr fun i => exists_congr fun j => and_congr_right fun hij => and_congr_right fun hj => ?_
  rw [mp_gt hs.dt _ hj, mp_gt hs.dt _ (lt_tr _ _ _ hij hj), hs.eq, hs.eq]
theorem Rt.InsL (x y : Num M) : InsL (trS σ S) V' x y ↔ InsL S V (σ x) (σ y) := by
  unfold Pat.InsL; simp only [h.nw hs, h.ql hs, h.c0, trS, hs.i, hs.eq]
theorem Rt.InsE : InsE (trS σ S) V' x ↔ InsE S V (σ x) := or_congr Iff.rfl (h.nw hs)
theorem Rt.InsP : InsP (trS σ S) V' l ↔ InsP S V (mp σ l) :=
  and_congr (hs.all fun _ => h.InsE hs) (hs.all2 (P := fun a b => b = a ∨ Pat.InsL (trS σ S) V' b a) (P' := fun a b => b = a ∨ Pat.InsL S V b a) fun x y => or_congr ⟨congrArg σ, hs.inj⟩ (h.InsL hs _ _))
theorem Rt.vi : vi (trS σ S) V' x y ↔ vi S V (σ x) (σ y) := by
  unfold Pat.vi
  exact ⟨fun ⟨z, h1, h2⟩ => ⟨σ z, h1.imp_left (congrArg σ), (h.px _ _).1 h2⟩, fun ⟨z, h1, h2⟩ => ⟨σ z, by rw [hs.eq]; refine h1.imp_right fun k => ?_; show S.R2 _ _; rwa [hs.i], (h.px _ _).2 (by rwa [hs.i])⟩⟩
theorem Rt.LLi : LL (Pat.InsL (trS σ S) V') l l' ↔ LL (Pat.InsL S V) (mp σ l) (mp σ l') := hs.LL (h.InsL hs)
theorem Rt.LEi : Pat.LE (Pat.InsL (trS σ S) V') l l' ↔ Pat.LE (Pat.InsL S V) (mp σ l) (mp σ l') := hs.LE (h.InsL hs)

theorem Rt.ins : trS σ (Ins S V) = Ins (trS σ S) V' := by
  refine sr_ext (fun x => (h.InsE hs).symm) (fun x y => (h.InsL hs _ _).symm) (fun x l => ?_) (fun x y => ?_) fun x => Iff.rfl
  · have k : ∀ {P : Num M → Prop} {l : Num M}, (∃ t, P t ∧ Pat.LE (Pat.InsL S V) (mp σ l) t) ↔ ∃ t, P (mp σ t) ∧ Pat.LE (Pat.InsL (trS σ S) V') l t := fun {P l} =>
      ⟨fun ⟨t, h1, h2⟩ => ⟨mp σ t, by rwa [hs.mm], (h.LEi hs).2 (by rwa [hs.mm])⟩, fun ⟨t, h1, h2⟩ => ⟨_, h1, (h.LEi hs).1 h2⟩⟩
    show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    refine and_congr (h.InsP hs).symm (and_congr (by rw [h.LLi hs, hs.sg]) (or_congr (and_congr Iff.rfl k) (and_congr (h.nw hs).symm (or_congr (k.trans (by simp only [h.p1])) (and_congr (h.mu x).symm (or_congr ?_ ?_))))))
    · rw [h.LEi hs, hs.sg, h.c0, hs.i]
    · rw [k]; simp only [h.c0, trS, hs.i]
  · show (_ ∨ _ ∨ _) ↔ (_ ∨ _ ∨ _)
    exact or_congr Iff.rfl (or_congr (and_congr (h.nw hs).symm (h.vi hs).symm) (h.p2 _ _).symm)

theorem Rt.ok (o : Ok S V) : Ok (trS σ S) V' := by
  have N : ∀ {x}, Pat.nw V' x ↔ Pat.nw V (σ x) := h.nw hs
  have Q : ∀ {x y}, Pat.ql V' x y ↔ Pat.ql V (σ x) (σ y) := h.ql hs
  have E : ∀ {l l'}, Pat.LE (Pat.InsL (trS σ S) V') l l' ↔ Pat.LE (Pat.InsL S V) (mp σ l) (mp σ l') := h.LEi hs
  refine ⟨by show S.E _; rw [h.c0, hs.i]; exact o.hd, fun x hx => o.new _ (N.1 hx), fun i j hij hj e => ?_, fun x t k => ?_, fun x t i k hi => ?_, fun x y k => ?_, fun x y k => ?_, fun x k => N.2 (o.sm _ ((h.mu _).1 k)),
    fun x y t t' k1 k2 k3 k4 => ?_, fun x y z k1 k2 => (h.p2 _ _).2 (o.c4 _ _ _ ((h.p2 _ _).1 k1) ((h.p2 _ _).1 k2)), fun x y z t k1 k2 k3 k4 k5 => ?_, fun x y z k1 k2 => ?_, fun x y z t k1 k2 k3 k4 => ?_,
    fun x y t k1 k2 k3 k4 => ?_, fun x y k1 k2 => ?_, fun x y z k1 k2 k3 k4 => ?_⟩
  · rw [h.c1, mp_ln hs.dt] at hj
    rw [h.c1, mp_gt hs.dt _ hj, mp_gt hs.dt _ (lt_tr _ _ _ hij hj)] at e
    exact o.inj i j hij hj (hs.inj e)
  · obtain ⟨a, b, c⟩ := o.s1 _ _ ((h.p1 _ _).1 k)
    exact ⟨N.2 a, (h.InsP hs).2 b, (h.LLi hs).2 (by rw [hs.sg]; exact c)⟩
  · have := o.par _ _ i ((h.p1 _ _).1 k) (by rw [mp_ln hs.dt]; exact hi)
    rw [mp_gt hs.dt _ hi] at this
    exact this.imp N.2 fun q => by show S.lt _ _; rw [h.c0, hs.i]; exact q
  · obtain ⟨a, t, b, c⟩ := o.s2 _ _ ((h.p2 _ _).1 k)
    exact ⟨Q.2 a, mp σ t, (h.p1 _ _).2 (by rw [hs.mm]; exact b), E.2 (by rw [hs.sg, hs.mm]; exact c)⟩
  · obtain ⟨a, b⟩ := o.sx _ _ ((h.px _ _).1 k)
    exact ⟨N.2 a, by show S.R2 _ _; rw [h.c0, hs.i]; exact b⟩
  · obtain ⟨u, a, b⟩ := o.c2 _ _ _ _ ((h.p1 _ _).1 k1) ((h.p1 _ _).1 k2) (Q.1 k3) (by rw [← hs.sg]; exact E.1 k4)
    exact ⟨mp σ u, (h.p1 _ _).2 (by rw [hs.mm]; exact a), E.2 (by rw [hs.mm]; exact b)⟩
  · exact (h.p2 _ _).2 (o.c5 _ _ _ _ ((h.p2 _ _).1 k1) (Q.1 k2) (Q.1 k3) ((h.p1 _ _).1 k4) (by rw [← hs.sg]; exact E.1 k5))
  · exact (h.vi hs).2 (o.c7 _ _ _ ((h.px _ _).1 k1) ((h.p2 _ _).1 k2))
  · exact (h.vi hs).2 (o.c8 _ _ _ _ ((h.px _ _).1 k1) (Q.1 k2) ((h.p1 _ _).1 k3) (by rw [← hs.sg]; exact E.1 k4))
  · exact (h.mu _).2 (o.f9 _ _ _ ((h.mu _).1 k1) (Q.1 k2) ((h.p1 _ _).1 k3) (by rw [← hs.sg]; exact E.1 k4))
  · refine (h.vi hs).2 (o.f10 _ _ ((h.mu _).1 k1) ?_)
    have k2 : S.R2 _ _ := k2
    rwa [h.c0, hs.i] at k2
  · exact (h.p2 _ _).2 (o.f5 _ _ _ ((h.p2 _ _).1 k1) (Q.1 k2) (Q.1 k3) ((h.mu _).1 k4))
end task

theorem Ivl.hi : Hi (trS σ N) = fun x => Hi N (σ x) := funext fun x => propext (and_congr Iff.rfl
  ⟨fun h y hy k => by have := h (σ y) (by show N.G _; rwa [hs.i]) (by show N.lt _ _; rwa [hs.i]); rwa [show (trS σ N).R2 x (σ y) = N.R2 (σ x) (σ (σ y)) from rfl, hs.i] at this, fun h y hy k => h _ hy k⟩)
theorem Ivl.hd : hd l (σ d) ↔ hd (mp σ l) d := by
  unfold QiOutside.hd; rw [mp_ln hs.dt]
  exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun hz => by rw [mp_gt hs.dt _ hz, hs.eq]
theorem Ivl.top {X : Num M → Prop} : trS σ (topS N X d) = topS (trS σ N) (fun x => X (σ x)) (σ d) := by
  have e : ∀ {x}, σ x = d ↔ x = σ d := hs.eq
  refine sr_ext (fun x => or_congr Iff.rfl e) (fun x y => or_congr Iff.rfl (and_congr Iff.rfl e)) (fun x l => ?_) (fun x y => or_congr Iff.rfl (and_congr e Iff.rfl)) fun x => or_congr Iff.rfl e
  refine or_congr Iff.rfl (and_congr (or_congr Iff.rfl e) (and_congr hs.hd.symm (and_congr (and_congr (hs.all (P := fun x => N.E (σ x) ∨ x = σ d) (P' := fun x => N.E x ∨ x = d) fun _ => or_congr Iff.rfl e.symm).symm ?_) ?_)))
  · exact (hs.all2 (P := fun a b => b = a ∨ N.lt (σ b) (σ a) ∨ (N.E (σ b) ∧ a = σ d)) (P' := fun a b => b = a ∨ N.lt b a ∨ (N.E b ∧ a = d)) fun x y =>
      or_congr ⟨congrArg σ, hs.inj⟩ (or_congr Iff.rfl (and_congr Iff.rfl e.symm))).symm
  · rw [← hs.sg]; exact (hs.LL fun x y => or_congr Iff.rfl (and_congr Iff.rfl e.symm)).symm
theorem Ivl.del : trS σ (del S d) = QiOutside.del (trS σ S) (σ d) := by
  have e : ∀ {x}, ¬ σ x = d ↔ ¬ x = σ d := not_congr hs.eq
  exact sr_ext (fun x => and_congr Iff.rfl e) (fun x y => and_congr Iff.rfl (and_congr e e)) (fun x l => and_congr Iff.rfl (and_congr e (hs.all (P := fun x => ¬ x = σ d) (P' := fun x => ¬ x = d) fun _ => e.symm).symm))
    (fun x y => and_congr Iff.rfl (and_congr e e)) fun x => and_congr Iff.rfl e

theorem Rt.top (h : Rt σ V V') : trS σ (topS N (Hi N) (Ops.cp 0 V)) = topS (trS σ N) (Hi (trS σ N)) (Ops.cp 0 V') := by rw [hs.top, hs.hi, h.c0]
/-- **The stages are invariant.** -/
theorem Rt.st (h : Rt σ V V') : trS σ (stS N V) = stS (trS σ N) V' := by unfold stS; rw [hs.del, h.ins hs, h.top hs, h.c0]
theorem Rt.sta (h : Rt σ V V') (k : StaM N V) : StaM (trS σ N) V' :=
  ⟨by show ¬ N.E _; rw [h.c0, hs.i]; exact k.nE, by rw [← h.top hs]; exact h.ok hs k.ok, fun x q => k.mu _ ((h.mu _).1 q)⟩
theorem Rt.tw (h : Rt σ V V') (k : Tw V) : Tw V' := by
  have N : ∀ {x}, Pat.nw V' x ↔ Pat.nw V (σ x) := h.nw hs
  exact ⟨fun x t q => N.2 (k.w1 _ _ ((h.p1 _ _).1 q)), fun x y q => ⟨N.2 (k.w2 _ _ ((h.p2 _ _).1 q)).1, N.2 (k.w2 _ _ ((h.p2 _ _).1 q)).2⟩, fun x y q => ⟨fun g => (k.wx _ _ ((h.px _ _).1 q)).1 (N.1 g), N.2 (k.wx _ _ ((h.px _ _).1 q)).2⟩⟩

#print axioms Rt.st
#print axioms Rt.sta
end QiOutside
