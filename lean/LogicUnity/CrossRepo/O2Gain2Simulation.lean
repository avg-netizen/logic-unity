import LogicUnity.CrossRepo.O1Gain2PrefixAction

/-! Substitution under the actual absolute-level frame and request rules. -/
namespace LogicUnity.CrossRepo.O2Gain2Simulation
open Relation
open LogicUnity.Lanes.AstraA3 (Zone)
open LogicUnity.CrossRepo.DeepRequests (Term Items Roots Forest Body Cap Form Top)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0)
open LogicUnity.CrossRepo.Gain2KPrimeRetained
open LogicUnity.CrossRepo.Gain2KPrimePath (Lx P1)
open LogicUnity.CrossRepo.Gain2DepthWitness (U)
open LogicUnity.CrossRepo.Gain2KPrimeProduct
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq evq_subLawful)

def spine (d j : ℕ) : Items := Term.rep (fun i => .req d i .nil) j (U 1)
def Nx (d m : ℕ) : Forest := .mark .kf (.copy .nil (spine d (2^m)))

theorem lift_Nx {a d : ℕ} (h : a ≤ d) (δ m : ℕ) : (Nx d m).lift a δ = Nx (d+δ) m := by
  have e : ∀ j, (spine d j).lift a δ = spine (d+δ) j := by
    intro j
    unfold spine
    induction j with
    | zero => rfl
    | succ j ih => simp only [Term.rep_succ,Term.lift,if_neg (not_lt.mpr h),ih]
  simp [Nx, Term.lift,e]

/-- Expose the nest in whatever frame the original unit has been copied to. -/
theorem expose (c : ZCtx .items) (ho : c.own = none) (n m : ℕ) :
    ReflTransGen Step0 (c.plug (.unit (iterLx n) Lx))
      (c.plug (.unit (iterLx n) (Nx c.fs.length m))) := by
  let p := iterLx n
  let d := c.fs.length
  let cc := ((c.unit p).mark .kf).copy .nil
  have hc : cc.own = some d := by simp [cc,ZCtx.copy,ZCtx.mark,ZCtx.unit,d]
  have h1 : d < (cc.unit .nil).fs.length := by simp [cc,ZCtx.unit,ZCtx.copy,ZCtx.mark,d]
  have h2 : (cc.unit .nil).fs[d]'h1 = ⟨none,p⟩ := by
    simp [cc,ZCtx.unit,ZCtx.copy,ZCtx.mark,d,ho]
  have h3 : d < cc.fs.length := by simp [cc,ZCtx.unit,ZCtx.copy,ZCtx.mark,d]
  have h4 : cc.fs[d]'h3 = ⟨none,p⟩ := by simp [cc,ZCtx.unit,ZCtx.copy,ZCtx.mark,d,ho]
  have s1 : Step0 (cc.plug P1) (cc.plug (.unit .nil (.req d .nil .nil))) := by
    apply (cc.unit .nil).mv
    have h := Term.Move.mark0 (gs := cc.fs) (F := ⟨cc.own,.nil⟩) (own := cc.own) (l := .nil)
    simpa [ZCtx.unit,hc,Gain2KPrimePath.M,Term.X,Term.lift] using h
  have s2 : Step0 (cc.plug (.unit .nil (.req d .nil .nil)))
      (cc.plug (.unit .nil (.node .nil p))) := by
    apply (cc.unit .nil).mv
    have h := Term.Move.reqLeaf (own := cc.own) (i := (.nil : Forest)) h1
    rw [h2,show p.lift d ((cc.unit .nil).fs.length-d) = p from iterLx_lift n _ _] at h
    exact h
  have s3 := red_node_iter n rfl (cc.unit .nil) .nil
  have s4 : Step0 (cc.plug (.unit .nil (.node .nil .nil))) (cc.plug (U 2)) :=
    cc.lm 1 (Term.Lim.unitLeaf .nil .nil)
  have s5 : Step0 (cc.plug (U 2)) (cc.plug (.req d (U 1) (U 1))) := by
    apply cc.mv
    simpa [hc,Term.X,Gain2DepthWitness.U,Term.rep_succ] using (Term.Move.unit0 (fs := cc.fs) (own := cc.own) (i := U 1))
  let cr := cc.req d (U 1)
  have s6 : Step0 (cr.plug (U 1)) (cr.plug (.req d .nil .nil)) := cr.mv .unit0
  have s7 : Step0 (cr.plug (.req d .nil .nil)) (cr.plug (.node .nil p)) := by
    apply cr.mv
    have h := Term.Move.reqLeaf (own := cr.own) (i := (.nil : Items)) h3
    rw [h4,show p.lift d (cc.fs.length-d) = p from iterLx_lift n _ _] at h
    exact h
  have s8 := red_node_iter n rfl cr .nil
  have s9 := cc.lm m (Term.Lim.reqLeaf d (U 1) .nil)
  exact ((((((((ReflTransGen.single s1).tail s2).trans s3).tail s4).tail s5).tail s6).tail s7).trans s8).tail s9

/-- `d` is the absolute frame depth; `b` records whether the current owner is ordinary.
The only non-structural rule delays a nest exposure until its unit is active. -/
inductive Sim : {z : Zone} → ℕ → Bool → Term z → Term z → Prop
  | nil {z d b} : Sim (z := z) d b .nil .nil
  | node {z d b} {i j : Term z} {k l} : Sim d b i j → Sim d true k l → Sim d b (.node i k) (.node j l)
  | req {z d b c} {i j : Term z} {k l} : Sim d b i j → Sim d false k l → Sim d b (.req c i k) (.req c j l)
  | unit {d b i j k l} : Sim d b i j → Sim (d+1) b k l → Sim d b (.unit i k) (.unit j l)
  | mark {d b i j k l} : Sim d b i j → Sim d b k l → Sim d b (.mark i k) (.mark j l)
  | copy {d b i j k l} : Sim d b i j → Sim d false k l → Sim d b (.copy i k) (.copy j l)
  | om {d b i j} : Sim d b i j → Sim d b (.om i) (.om j)
  | kf {d b} : Sim d b .kf .kf
  | nest {d n j} (m : ℕ) : Sim d true (iterLx n) j →
      Sim d true (.unit (iterLx n) Lx) (.unit j (Nx d m))

variable {z : Zone} {d : ℕ} {b : Bool}

theorem Sim.refl (i : Term z) : Sim d b i i := by
  induction i generalizing d b with
  | nil => exact .nil
  | node _ _ h k => exact .node h k
  | req _ _ _ h k => exact .req h k
  | unit _ _ h k => exact .unit h k
  | mark _ _ h k => exact .mark h k
  | copy _ _ h k => exact .copy h k
  | om _ h => exact .om h
  | kf => exact .kf

theorem Sim.lift {i j : Term z} (h : Sim d b i j) {a : ℕ} (ha : a ≤ d) (δ : ℕ) :
    Sim (d+δ) b (i.lift a δ) (j.lift a δ) := by
  induction h with
  | nil => exact .nil
  | node _ _ hi hk => exact .node (hi ha) (hk ha)
  | req _ _ hi hk => exact .req (hi ha) (hk ha)
  | mark _ _ hi hk => exact .mark (hi ha) (hk ha)
  | copy _ _ hi hk => exact .copy (hi ha) (hk ha)
  | om _ hi => exact .om (hi ha)
  | kf => exact .kf
  | unit _ _ hi hk =>
    refine .unit (hi ha) ?_
    rw [Nat.add_right_comm]; exact hk (by omega)
  | nest m _ hi =>
    simp only [Term.lift,iterLx_lift,Lx_lift,lift_Nx ha]
    apply Sim.nest
    simpa only [iterLx_lift] using hi ha

theorem Sim.X {i j : Term z} {k l : Items} {o : Form} (h : Sim d b i j) (hk : Sim d o.isNone k l) :
    Sim d b (Term.X o i k) (Term.X o j l) := by
  cases o with
  | some c => exact .req h hk
  | none => cases z <;> first | exact h | exact .node h hk

theorem unpack {c : ZCtx .items} {x : Items} {j : Items} {l : Forest}
    (h : Sim c.fs.length c.own.isNone x (.unit j l)) :
    ∃ i k, ReflTransGen Step0 (c.plug x) (c.plug (.unit i k)) ∧
      Sim c.fs.length c.own.isNone i j ∧ Sim (c.fs.length+1) c.own.isNone k l := by
  generalize e : c.own.isNone = b at h ⊢
  cases h with
  | unit hi hk => exact ⟨_,_,.refl,hi,hk⟩
  | nest m hi => exact ⟨_,_,expose c (Option.isNone_iff_eq_none.mp e) _ m,hi,.refl _⟩

#print axioms expose
#print axioms Sim.lift
structure Aligned (fs gs : List Cap) : Prop where
  len : fs.length = gs.length
  get : ∀ i (hf : i < fs.length) (hg : i < gs.length),
    fs[i].form = gs[i].form ∧ Sim i fs[i].form.isNone fs[i].list gs[i].list

theorem Aligned.push {fs gs : List Cap} (h : Aligned fs gs) {o : Form} {i j : Items}
    (p : Sim fs.length o.isNone i j) : Aligned (fs ++ [⟨o,i⟩]) (gs ++ [⟨o,j⟩]) := by
  refine ⟨by simp [h.len],?_⟩
  intro a ha hb
  by_cases lt : a < fs.length
  · have lt' := lt.trans_eq h.len
    simpa [List.getElem_append_left lt,List.getElem_append_left lt'] using h.get a lt lt'
  · have he : a = fs.length := by simp at ha; omega
    subst a
    simp [List.getElem_append_right,h.len]
    simpa only [h.len] using p

theorem Aligned.last {fs gs : List Cap} {F : Cap} (h : Aligned fs (gs ++ [F])) :
    ∃ us G, fs = us ++ [G] ∧ us.length = gs.length ∧ G.form = F.form ∧
      Sim us.length G.form.isNone G.list F.list := by
  have len := h.len
  induction fs using List.reverseRecOn with
  | nil => simp at len
  | append_singleton us G _ =>
    simp at len
    refine ⟨us,G,rfl,len,?_⟩
    have p := h.get us.length (by simp) (by simp [len])
    simpa [len] using p

def Matches (c : ZCtx z) (x y : Term z) := Sim c.fs.length c.own.isNone x y

def Follows (c : ZCtx z) (x y : Term z) :=
  ∃ x', TransGen Step0 (c.plug x) (c.plug x') ∧ Matches c x' y

theorem Sim.node_inv {x j : Term z} {l} (p : Sim d b x (.node j l)) :
    ∃ i k, x = .node i k ∧ Sim d b i j ∧ Sim d true k l := by
  cases p with | node hi hk => exact ⟨_,_,rfl,hi,hk⟩

theorem Sim.req_inv {x j : Term z} {l r} (p : Sim d b x (.req r j l)) :
    ∃ i k, x = .req r i k ∧ Sim d b i j ∧ Sim d false k l := by
  cases p with | req hi hk => exact ⟨_,_,rfl,hi,hk⟩

theorem Sim.om_inv {x j : Items} (p : Sim d b x (.om j)) :
    ∃ i, x = .om i ∧ Sim d b i j := by
  cases p with | om hi => exact ⟨_,rfl,hi⟩


theorem move {fs : List Cap} {o : Form} {y y' : Term z} (s : Term.Move fs o y y') :
    ∀ (c : ZCtx z) {x}, Aligned c.fs fs → c.own = o → Matches c x y → Follows c x y' := by
  induction s with
  | node _ ih =>
    intro c x h ho p
    obtain ⟨i,k,rfl,hi,hk⟩ := Sim.node_inv p
    obtain ⟨l,d,q⟩ := ih (c.node i) h rfl (x := k) hk
    exact ⟨.node i l,d,Sim.node hi q⟩
  | @req _ _ _ a _ _ _ _ ih =>
    intro c x h ho p
    obtain ⟨i,k,rfl,hi,hk⟩ := Sim.req_inv p
    obtain ⟨l,d,q⟩ := ih (c.req a i) h rfl (x := k) hk
    exact ⟨.req a i l,d,Sim.req hi q⟩
  | unit _ ih =>
    intro c x h ho p
    obtain ⟨i,k,d,hi,hk⟩ := unpack p
    have e : (c.unit i).fs.length = c.fs.length + 1 := by simp [ZCtx.unit]
    have a := h.push hi
    rw [← ho] at ih
    rw [← e] at hk
    obtain ⟨l,t,q⟩ := ih (c.unit i) a rfl (x := k) hk
    unfold Matches at q
    rw [e] at q
    exact ⟨_,TransGen.trans_right d t,Sim.unit hi q⟩
  | mark _ ih =>
    intro c x h ho p
    cases p with
    | @mark _ _ i _ _ _ hi hk =>
      obtain ⟨_,d,q⟩ := ih (c.mark i) h ho hk
      exact ⟨_,d,Sim.mark hi q⟩
  | deep _ ih =>
    intro c x h ho p
    cases p with
    | @copy _ _ i _ _ _ hi hk =>
      obtain ⟨_,d,q⟩ := ih (c.copy i) h (by simp [ZCtx.copy,h.len]) hk
      exact ⟨_,d,Sim.copy hi q⟩
  | unit0 =>
    intro c x h ho p
    obtain ⟨i,k,d,hi,hk⟩ := unpack p
    cases hk
    rw [← ho]
    exact ⟨_,TransGen.trans_right d (.single (c.mv .unit0)),Sim.X hi hi⟩
  | @mark0 gs F own l =>
    intro c x h ho p
    obtain ⟨us,G,e,len,form,hg⟩ := h.last
    cases p with
    | @mark _ _ i _ _ _ hi hk =>
      cases hk
      have m := Term.Move.mark0 (gs := us) (F := G) (l := i) (own := c.own)
      rw [← e] at m
      refine ⟨_,.single (c.mv m),?_⟩
      rw [← form,← len]
      apply Sim.X hi
      rw [e,List.length_append,List.length_singleton]
      exact hg.lift le_rfl 1
  | @copy gs F own l =>
    intro c x h ho p
    obtain ⟨us,G,e,len,form,hg⟩ := h.last
    cases p with
    | @copy _ _ i _ _ _ hi hk =>
      cases hk
      have m := Term.Move.copy (gs := us) (F := G) (b := i) (own := c.own)
      rw [← e] at m
      refine ⟨_,.single (c.mv m),?_⟩
      rw [← form,← len]
      apply Sim.X hi
      rw [e,List.length_append,List.length_singleton]
      exact hg.lift le_rfl 1
  | @reqLeaf _ fs own r i hr =>
    intro c x h ho p
    have lt := hr.trans_eq h.len.symm
    obtain ⟨form,hg⟩ := h.get r lt hr
    obtain ⟨a,k,rfl,hi,hk⟩ := Sim.req_inv p
    cases hk
    refine ⟨_,.single (c.mv (Term.Move.reqLeaf (i := a) lt)),?_⟩
    rw [← form,← h.len]
    apply Sim.X hi
    simpa only [Nat.add_sub_of_le lt.le] using hg.lift le_rfl (c.fs.length-r)
  | om =>
    intro c x h ho p
    obtain ⟨i,rfl,hi⟩ := Sim.om_inv p
    refine ⟨_,.single (c.mv (Term.Move.om (i := i))),?_⟩
    rw [← ho,← h.len]
    exact Sim.unit hi (.mark .nil (.copy .nil (.X .nil (hi.lift le_rfl 1))))
  | @kf gs F _ =>
    intro c x h ho p
    obtain ⟨us,G,e,len,form,hg⟩ := h.last
    cases p
    have m := Term.Move.kf (gs := us) (F := G) (own := c.own)
    rw [← e] at m
    refine ⟨_,.single (c.mv m),?_⟩
    rw [← form,← len]
    refine Sim.mark .nil (.copy .nil (.X .nil ?_))
    rw [e,List.length_append,List.length_singleton]
    exact hg.lift le_rfl 1

#print axioms move

theorem Sim.rep {i j : Term z} (p : Sim d b i j) {f g : Term z → Term z}
    (s : ∀ {a a'}, Sim d b a a' → Sim d b (f a) (g a')) (n : ℕ) :
    Sim d b (Term.rep f n i) (Term.rep g n j) := by
  induction n with
  | zero => exact p
  | succ n ih => rw [Term.rep_succ,Term.rep_succ]; exact s ih

theorem Sim.leaf {x j : Term z} (p : Sim d b x (.node j .nil)) :
    ∃ i, x = .node i .nil ∧ Sim d b i j := by
  obtain ⟨i,k,rfl,h,hk⟩ := p.node_inv
  cases z <;> cases hk <;> exact ⟨i,rfl,h⟩

theorem lim {y : Term z} {f} (s : Term.Lim y f) (m : ℕ) :
    ∀ (c : ZCtx z) {x}, Matches c x y → Follows c x (f m) := by
  induction s with
  | node _ ih =>
    intro c x p
    obtain ⟨i,k,rfl,hi,hk⟩ := Sim.node_inv p
    obtain ⟨l,t,q⟩ := ih (c.node i) (x := k) hk
    exact ⟨.node i l,t,Sim.node hi q⟩
  | @req _ a _ _ _ _ ih =>
    intro c x p
    obtain ⟨i,k,rfl,hi,hk⟩ := Sim.req_inv p
    obtain ⟨l,t,q⟩ := ih (c.req a i) (x := k) hk
    exact ⟨.req a i l,t,Sim.req hi q⟩
  | unit _ ih =>
    intro c x p
    obtain ⟨i,k,d,hi,hk⟩ := unpack p
    have e : (c.unit i).fs.length = c.fs.length + 1 := by simp [ZCtx.unit]
    rw [← e] at hk
    obtain ⟨l,t,q⟩ := ih (c.unit i) (x := k) hk
    unfold Matches at q
    rw [e] at q
    exact ⟨.unit i l,TransGen.trans_right d t,Sim.unit hi q⟩
  | mark _ ih =>
    intro c x p
    cases p with
    | @mark _ _ i _ _ _ hi hk =>
      obtain ⟨l,t,q⟩ := ih (c.mark i) hk
      exact ⟨.mark i l,t,Sim.mark hi q⟩
  | deep _ ih =>
    intro c x p
    cases p with
    | @copy _ _ i _ _ _ hi hk =>
      obtain ⟨l,t,q⟩ := ih (c.copy i) hk
      exact ⟨.copy i l,t,Sim.copy hi q⟩
  | nodeLeaf =>
    intro c x p
    obtain ⟨i,k,rfl,hi,hk⟩ := Sim.node_inv p
    obtain ⟨l,rfl,q⟩ := hk.leaf
    exact ⟨_,.single (c.lm m (.nodeLeaf i l)),hi.rep (fun h => .node h q) _⟩
  | reqLeaf a =>
    intro c x p
    obtain ⟨i,k,rfl,hi,hk⟩ := Sim.req_inv p
    obtain ⟨l,rfl,q⟩ := hk.leaf
    exact ⟨_,.single (c.lm m (.reqLeaf a i l)),hi.rep (fun h => .req h q) _⟩
  | unitLeaf =>
    intro c x p
    obtain ⟨i,k,d,hi,hk⟩ := unpack p
    obtain ⟨l,rfl,q⟩ := hk.leaf
    exact ⟨_,TransGen.trans_right d (.single (c.lm m (.unitLeaf i l))),hi.rep (fun h => .unit h q) _⟩
  | markLeaf =>
    intro c x p
    cases p with
    | @mark _ _ i _ _ _ hi hk =>
      obtain ⟨l,rfl,q⟩ := hk.leaf
      exact ⟨_,.single (c.lm m (.markLeaf i l)),hi.rep (fun h => .mark h q) _⟩
  | copyLeaf =>
    intro c x p
    cases p with
    | @copy _ _ i _ _ _ hi hk =>
      obtain ⟨l,rfl,q⟩ := hk.leaf
      exact ⟨_,.single (c.lm m (.copyLeaf i l)),hi.rep (fun h => .copy h q) _⟩

theorem step {a b b' : Roots} (p : Sim 0 true a b) (s : Step0 b b') :
    ∃ a', TransGen Step0 a a' ∧ Sim 0 true a' b' := by
  cases s with
  | move h => exact move h ZCtx.root ⟨rfl, by simp [ZCtx.root]⟩ rfl p
  | lim m h => exact lim h m ZCtx.root p

theorem bound {P : Roots → Prop} {V : Roots → Ordinal.{0}} (law : DeepRequests.SubLawful P V)
    {a b : Roots} (g : Good a) (rel : Sim 0 true a b) (p : P b) (ok : b.Ok Top 0) : V b ≤ r a :=
  O1Gain2PrefixAction.simulate (R := Sim 0 true) Sim.leaf step law g rel p ok

#print axioms Sim.leaf
#print axioms lim
#print axioms step
#print axioms bound
end LogicUnity.CrossRepo.O2Gain2Simulation
