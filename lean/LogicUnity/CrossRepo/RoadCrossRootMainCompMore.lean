import LogicUnity.CrossRepo.RoadCrossRootMainCompTree
/-!
# Rules for the programs: iteration, searches in lists

Written by hand. `largeRows^[d] T` is an iteration on functions; `lft` is the same by recursion on `d`, and there a value asks only for values at `d-1`.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA LogicUnity.TrackA.Raw BOPath.Above BOPath.Above.Product
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

/-! ### `Walk.Step` -/
abbrev stV : Type := ℕ ⊕ ℕ
def stMk : stV → Walk.Step
  | .inl x0 => .call x0
  | .inr (x0) => .cut x0
def stView : Walk.Step → stV
  | .call x0 => .inl x0
  | .cut x0 => .inr (x0)
theorem st_mkview (t : Walk.Step) : stMk (stView t) = t := by cases t <;> rfl
theorem st_viewmk (v : stV) : stView (stMk v) = v := by
  rcases v with _ | _ <;> rfl
theorem st_view_comp : Computable (stView : Walk.Step → stV) := (Primrec.of_equiv (e:=Open.stepSum)).to_comp.of_eq fun t => by cases t <;> rfl
theorem st_mk_comp : Computable (stMk : stV → Walk.Step) := (Primrec.of_equiv_symm (e:=Open.stepSum)).to_comp.of_eq fun t => by cases t <;> rfl
@[rcomp] theorem st_call : Computable fun p : ℕ => (.call p : Walk.Step) := by
  have h : Computable fun p : ℕ => (.inl p : stV) := by comp
  exact st_mk_comp.comp h
@[rcomp] theorem st_cut : Computable fun p : ℕ => (.cut p : Walk.Step) := by
  have h : Computable fun p : ℕ => (.inr (p) : stV) := by comp
  exact st_mk_comp.comp h
def st_d0 : Walk.Step → Option (ℕ)
  | .call x0 => some x0
  | _ => none
theorem st_d0_comp : Computable (st_d0 : Walk.Step → Option (ℕ)) := by
  have h : Computable fun v : stV => (match v with | .inl x => some x | _ => none : Option (ℕ)) := by comp
  exact (h.comp st_view_comp).of_eq fun t => by cases t <;> rfl
def st_d1 : Walk.Step → Option (ℕ)
  | .cut x0 => some x0
  | _ => none
theorem st_d1_comp : Computable (st_d1 : Walk.Step → Option (ℕ)) := by
  have h : Computable fun v : stV => (match v with | .inr (x) => some x | _ => none : Option (ℕ)) := by comp
  exact (h.comp st_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.stCases {t : γ → Walk.Step} {f0 : γ → ℕ → σ} {f1 : γ → ℕ → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × (ℕ) => I p.1 ∧ t p.1 = .call p.2) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × (ℕ) => I p.1 ∧ t p.1 = .cut p.2) (fun p => R p.1) fun p => f1 p.1 p.2) :
    RC F I R fun c => Walk.Step.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) := by
  refine RC.step (o:=fun c => st_d0 (t c)) (f:=fun c p => f0 c p) ((h.app st_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [st_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [st_d0] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => st_d1 (t c)) (f:=fun c p => f1 c p) ((h.app st_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [st_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [st_d1] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [st_d0,st_d1]
/-! ### `PointerCover.Stack.Mixed.Parse.Event` -/
abbrev evtV : Type := PointerCover.Stack.Mixed ⊕ ℕ
def evtMk : evtV → PointerCover.Stack.Mixed.Parse.Event
  | .inl x0 => .kid x0
  | .inr (x0) => .link x0
def evtView : PointerCover.Stack.Mixed.Parse.Event → evtV
  | .kid x0 => .inl x0
  | .link x0 => .inr (x0)
theorem evt_mkview (t : PointerCover.Stack.Mixed.Parse.Event) : evtMk (evtView t) = t := by cases t <;> rfl
theorem evt_viewmk (v : evtV) : evtView (evtMk v) = v := by
  rcases v with _ | _ <;> rfl
def evtEquiv : PointerCover.Stack.Mixed.Parse.Event ≃ evtV := ⟨evtView,evtMk,evt_mkview,evt_viewmk⟩
noncomputable instance : Primcodable (PointerCover.Stack.Mixed.Parse.Event) := Primcodable.ofEquiv _ evtEquiv
theorem evt_view_comp : Computable (evtView : PointerCover.Stack.Mixed.Parse.Event → evtV) := (Primrec.of_equiv (e:=evtEquiv)).to_comp
theorem evt_mk_comp : Computable (evtMk : evtV → PointerCover.Stack.Mixed.Parse.Event) := (Primrec.of_equiv_symm (e:=evtEquiv)).to_comp
@[rcomp] theorem evt_kid : Computable fun p : PointerCover.Stack.Mixed => (.kid p : PointerCover.Stack.Mixed.Parse.Event) := by
  have h : Computable fun p : PointerCover.Stack.Mixed => (.inl p : evtV) := by comp
  exact evt_mk_comp.comp h
@[rcomp] theorem evt_link : Computable fun p : ℕ => (.link p : PointerCover.Stack.Mixed.Parse.Event) := by
  have h : Computable fun p : ℕ => (.inr (p) : evtV) := by comp
  exact evt_mk_comp.comp h
def evt_d0 : PointerCover.Stack.Mixed.Parse.Event → Option (PointerCover.Stack.Mixed)
  | .kid x0 => some x0
  | _ => none
theorem evt_d0_comp : Computable (evt_d0 : PointerCover.Stack.Mixed.Parse.Event → Option (PointerCover.Stack.Mixed)) := by
  have h : Computable fun v : evtV => (match v with | .inl x => some x | _ => none : Option (PointerCover.Stack.Mixed)) := by comp
  exact (h.comp evt_view_comp).of_eq fun t => by cases t <;> rfl
def evt_d1 : PointerCover.Stack.Mixed.Parse.Event → Option (ℕ)
  | .link x0 => some x0
  | _ => none
theorem evt_d1_comp : Computable (evt_d1 : PointerCover.Stack.Mixed.Parse.Event → Option (ℕ)) := by
  have h : Computable fun v : evtV => (match v with | .inr (x) => some x | _ => none : Option (ℕ)) := by comp
  exact (h.comp evt_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.evtCases {t : γ → PointerCover.Stack.Mixed.Parse.Event} {f0 : γ → PointerCover.Stack.Mixed → σ} {f1 : γ → ℕ → σ} (h : RC F I R t)
    (h0 : RC F (fun p : γ × (PointerCover.Stack.Mixed) => I p.1 ∧ t p.1 = .kid p.2) (fun p => R p.1) fun p => f0 p.1 p.2)
    (h1 : RC F (fun p : γ × (ℕ) => I p.1 ∧ t p.1 = .link p.2) (fun p => R p.1) fun p => f1 p.1 p.2) :
    RC F I R fun c => PointerCover.Stack.Mixed.Parse.Event.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) := by
  refine RC.step (o:=fun c => evt_d0 (t c)) (f:=fun c p => f0 c p) ((h.app evt_d0_comp).mono fun c h => h) (h0.mono fun p h => ⟨h.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [evt_d0] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [evt_d0] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => evt_d1 (t c)) (f:=fun c p => f1 c p) ((h.app evt_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [evt_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [evt_d1] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [evt_d0,evt_d1]
def ordIns (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::l => if a ≤ b then a::b::l else b::ordIns a l
theorem ordIns_eq (a : ℕ) : ∀ l, List.orderedInsert (· ≤ ·) a l = ordIns a l
  | [] => rfl
  | b::l => by rw [List.orderedInsert,ordIns,ordIns_eq a l]
@[rcomp] theorem c_ordIns : Computable fun p : ℕ × List ℕ => ordIns p.1 p.2 := by comp_rec fun p => p.2.length
@[rcomp] theorem c_orderedInsert : Computable fun p : ℕ × List ℕ => List.orderedInsert (· ≤ ·) p.1 p.2 := c_ordIns.of_eq fun p => (ordIns_eq _ _).symm
@[rcomp] theorem c_range' : Computable fun p : ℕ × ℕ => List.range' p.1 p.2 := by
  have h : Computable fun p : ℕ × ℕ => (List.range p.2).map fun i => p.1+i := by comp
  exact h.of_eq fun p => by rw [List.range'_eq_map_range]
@[rcomb] theorem RC.dec_prefix [DecidableEq σ] {a b : γ → List σ} {i : ∀ c, Decidable (a c <+: b c)} (ha : RC F I R a) (hb : RC F I R b) : RC F I R fun c => @decide (a c <+: b c) (i c) := by
  have h : Computable fun p : List σ × List σ => decide (p.2.take p.1.length = p.1) := by comp
  exact RC.of_iff ((ha.pair hb).app h) fun c _ => by rw [decide_eq_true_eq,List.prefix_iff_eq_take]; exact eq_comm
def pw (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => pw a n*a
theorem pw_eq (a : ℕ) : ∀ n, pw a n = a^n
  | 0 => rfl
  | n+1 => by rw [pw,pw_eq a n,Nat.pow_succ]
@[rcomp] theorem c_pw : Computable fun p : ℕ × ℕ => pw p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_npow : Computable fun p : ℕ × ℕ => Nat.pow p.1 p.2 := c_pw.of_eq fun p => pw_eq _ _
def lg : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => if n < 2 then 0 else lg k (n/2)+1
theorem lg_eq : ∀ k n, n ≤ k → lg k n = Nat.log2 n
  | 0,n,h => by obtain rfl := Nat.le_zero.mp h; rfl
  | k+1,n,h => by
    rw [lg,Nat.log2_def]
    by_cases l : n < 2
    · rw [if_pos l,if_neg (by omega)]
    · rw [if_neg l,if_pos (by omega),lg_eq k (n/2) (by omega)]
@[rcomp] theorem c_lg : Computable fun p : ℕ × ℕ => lg p.1 p.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_log2 : Computable fun n : ℕ => Nat.log2 n := (c_lg.comp (Computable.id.pair .id)).of_eq fun n => lg_eq n n le_rfl

/-! ### Searches with a budget -/
@[rcomb] theorem r_thenDo {p : γ → Calc.Trial σ} {q : γ → σ → Calc.Trial ρ} {n : γ → ℕ} (hp : RC F I R fun c => (p c).run (n c))
    (hq : RC F (fun x : γ × σ => I x.1) (fun x => R x.1) fun x => (q x.1 x.2).run (n x.1)) : RC F I R fun c => ((p c).thenDo (q c)).run (n c) :=
  RC.optBind hp (hq.mono fun _ h => h.1)
@[rcomb] theorem r_ret {p : γ → σ} {n : γ → ℕ} (hp : RC F I R p) : RC F I R fun c => (Calc.Trial.ret (p c)).run (n c) := hp.app Computable.option_some
@[rcomb] theorem r_fail {n : γ → ℕ} : RC F I R fun c => (Calc.Trial.fail σ).run (n c) := .const none
theorem r_cycleAt {q : γ → σ → Calc.Trial (ρ ⊕ σ)} {k : γ → ℕ} {v : γ → σ} {n : γ → ℕ} (hq : RC F (fun x : γ × σ × ℕ => I x.1) (fun x => R x.1) fun x => (q x.1 x.2.1).run x.2.2)
    (hk : RC F I R k) (hv : RC F I R v) (hn : RC F I R n) : RC F I R fun c => (Calc.Trial.cycleAt (q c) (k c) (v c)).run (n c) := by
  have k : RC F (fun p : γ × ℕ × σ × ℕ => I p.1) (fun p => R p.1) fun p => (Calc.Trial.cycleAt (q p.1) p.2.1 p.2.2.1).run p.2.2.2 := by
    let g : γ → ℕ → σ → ℕ → Option ρ := fun c k v n => k.rec (fun _ => none) (fun _ ih v => ((q c v).run n).bind fun z => Sum.elim some ih z) v
    have e : ∀ c k v n, (Calc.Trial.cycleAt (q c) k v).run n = g c k v n := by
      intro c k v n
      induction k generalizing v with
      | zero => rfl
      | succ k ih =>
        show ((q c v).run n).bind _ = ((q c v).run n).bind _
        congr 1; funext z; cases z with
        | inl z => rfl
        | inr z => exact ih z
    apply fix_relM (μ:=fun p => p.2.1)
    refine RC.congr (e':=fun p => Nat.casesOn (motive:=fun _ => Option ρ) p.2.1 none fun m => ((q p.1 p.2.2.1).run p.2.2.2).bind fun z =>
      Sum.casesOn (motive:=fun _ => Option ρ) z some fun w => (Calc.Trial.cycleAt (q p.1) m w).run p.2.2.2) ?_ ?_
    · rc <;> rc_side
    · rintro ⟨c,k,v,n⟩ _
      cases k with
      | zero => rfl
      | succ k => show ((q c v).run n).bind _ = ((q c v).run n).bind _; congr 1; funext z; cases z <;> rfl
  exact k.sub (RC.id.pair (hk.pair (hv.pair hn))) (fun _ h => h) fun _ _ _ h => h
attribute [rcomb] r_cycleAt
@[rcomb] theorem r_cycle {q : γ → σ → Calc.Trial (ρ ⊕ σ)} {v : γ → σ} {n : γ → ℕ} (hq : RC F (fun x : γ × σ × ℕ => I x.1) (fun x => R x.1) fun x => (q x.1 x.2.1).run x.2.2)
    (hv : RC F I R v) (hn : RC F I R n) : RC F I R fun c => (Calc.Trial.cycle (q c) (v c)).run (n c) := r_cycleAt hq hn hv hn

/-- `mapIdx` from a position on. -/
def mapFrom {α δ : Type} (f : ℕ → α → δ) : ℕ → List α → List δ
  | _,[] => []
  | n,a::l => f n a::mapFrom f (n+1) l
theorem mapFrom_eq {α δ : Type} (f : ℕ → α → δ) : ∀ n l, mapFrom f n l = l.mapIdx fun i => f (i+n)
  | _,[] => rfl
  | n,a::l => by rw [mapFrom,mapFrom_eq f (n+1) l,List.mapIdx_cons]; simp only [Nat.zero_add,Nat.add_assoc,Nat.add_comm 1]
theorem r_mapFrom {f : γ → ℕ → σ → ρ} {n : γ → ℕ} {l : γ → List σ} (h : RC F (fun p : γ × ℕ × σ => I p.1) (fun p => R p.1) fun p => f p.1 p.2.1 p.2.2) (hn : RC F I R n) (hl : RC F I R l) :
    RC F I R fun c => mapFrom (f c) (n c) (l c) := by
  have k : RC F (fun p : γ × (ℕ × List σ) => I p.1) (fun p => R p.1) fun p => mapFrom (f p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.2.length
  exact k.sub (RC.id.pair (hn.pair hl)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem RC.mapIdx {f : γ → ℕ → σ → ρ} {l : γ → List σ} (h : RC F (fun p : γ × ℕ × σ => I p.1) (fun p => R p.1) fun p => f p.1 p.2.1 p.2.2) (hl : RC F I R l) :
    RC F I R fun c => (l c).mapIdx (f c) := (r_mapFrom h (.const 0) hl).congr fun c _ => by rw [mapFrom_eq]; rfl
/-- The children of a move, given as a list. -/
@[rcomb] theorem RC.ofFn_get {l : γ → List σ} (h : RC F I R l) : RC F I R fun c => List.ofFn (l c).get := h.congr fun c _ => List.ofFn_get _
theorem fill_eq {α δ : Type} (c : δ) (f : α → δ) (l : List α) (i : ℕ) : PointerCover.Stack.Diagram.fill c (fun j : Fin l.length => f (l.get j)) i = (l[i]?).elim c f := by
  unfold PointerCover.Stack.Diagram.fill
  by_cases h : i < l.length
  · rw [dif_pos h,List.getElem?_eq_getElem h]; rfl
  · rw [dif_neg h,List.getElem?_eq_none (by omega)]; rfl

/-- `largeRows T k` uses the family `T` only at `k`. -/
def larK (U : Pat) (k : ℕ) : Pat := largeRows (fun _ => U) k
theorem larK_eq (T : ℕ → Pat) (k : ℕ) : largeRows T k = larK (T k) k := rfl
@[rcomp] theorem c_attK {V : ρ → ℕ → ℕ → Pat} (h : Computable fun p : ρ × ℕ × ℕ => V p.1 p.2.1 p.2.2) : Computable fun p : ρ × Pat × ℕ => attach (V p.1) (fun _ => p.2.1) p.2.2 := by comp
@[rcomp] theorem c_atBlock : Computable fun p : Pat × ℕ × ℕ => atBlock p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_pairAt : Computable fun p : ℕ × ℕ => pairAt p.1 p.2 := by comp
@[rcomp] theorem c_larK : Computable fun p : Pat × ℕ => larK p.1 p.2 := by comp
/-- `largeRows^[d] T` by recursion on `d`. -/
def lft (T : ℕ → Pat) : ℕ → ℕ → Pat
  | 0,k => T k
  | d+1,k => larK (lft T d k) k
theorem lft_eq (T : ℕ → Pat) : ∀ d, lft T d = largeRows^[d] T
  | 0 => by funext k; rw [lft]; rfl
  | d+1 => by funext k; rw [lft,Function.iterate_succ_apply',← lft_eq T d]; rfl
theorem r_lft {T : γ → ℕ → Pat} {d k : γ → ℕ} (h : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => T p.1 p.2) (hd : RC F I R d) (hk : RC F I R k) : RC F I R fun c => lft (T c) (d c) (k c) := by
  have k : RC F (fun p : γ × (ℕ × ℕ) => I p.1) (fun p => R p.1) fun p => lft (T p.1) p.2.1 p.2.2 := by rel_rec fun p => p.2.1
  exact k.sub (RC.id.pair (hd.pair hk)) (fun _ h => h) fun _ _ _ h => h
@[rcomb] theorem RC.iter {T : γ → ℕ → Pat} {d k : γ → ℕ} (hd : RC F I R d) (h : RC F (fun p : γ × ℕ => I p.1) (fun p => R p.1) fun p => T p.1 p.2) (hk : RC F I R k) :
    RC F I R fun c => Nat.iterate largeRows (d c) (T c) (k c) := (r_lft h hd hk).congr fun c _ => by rw [lft_eq]
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
