import PlainMoreRows
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide

/-! # The tapes with the least number of rows among those reached from the chain: agreement and proofs

`beginning_iff` (`Early` of the library), `leastRows`, `leastComputed` (by a search that compares ranks), `rowOrder`. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore

open PlainMain
open LogicUnity.TrackA.Raw (Pat HasRankRaw)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RawLiteralReach (Reaches)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape (LiftEmb)
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open PointerCover.Stack
open BOPath.Above.Product (epsStep)
open Alexander313.Carlson (coreBound)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {P Q A : Tape} {x y z : O} {u v : CNam}

theorem beginning_iff : Beginning P ↔ Early P := by
  unfold Beginning Early
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨W,c,p,n⟩
    obtain ⟨i,w⟩ := inChain_iff.mp c
    exact ⟨i,W,w,p,n⟩
  · rintro ⟨i,W,w,p,n⟩
    exact ⟨W,inChain_iff.mpr ⟨i,w⟩,p,n⟩
theorem beginning_chain (h : Beginning P) : InChain P := inChain_iff.mpr (beginning_iff.mp h).cone
theorem beginning_least (u : CNam) : Beginning (CNam.leastT u) ∧ PlainRank (CNam.leastT u) u.ord :=
  have b := beginning_iff.mpr (CNam.leastT_early u)
  ⟨b,(chain_rank (beginning_chain b)).mpr (CNam.leastT_rank u)⟩
theorem beginning_eq (h : Beginning P) (r : PlainRank P u.ord) : P = CNam.leastT u :=
  CNam.leastT_unique (beginning_iff.mp h) ((chain_rank (beginning_chain h)).mp r)
theorem name_of (l : x < H) : ∃ u : CNam, u.ord = x := CNam.ord_onto (by rwa [H_eq] at l)

theorem leastRows : LeastRows := by
  refine ⟨fun x l => ?_,fun P x h r => ⟨beginning_chain h,r,fun Q c s => ?_⟩⟩
  · obtain ⟨u,rfl⟩ := name_of l
    exact ⟨_,beginning_least u,fun Q q => beginning_eq q.1 q.2⟩
  · obtain ⟨i,w⟩ := inChain_iff.mp c
    exact (beginning_iff.mp h).least ((chain_rank (beginning_chain h)).mp r) w ((chain_rank c).mp s)

/-! ## The program -/

/-- Follow a list of calls. -/
def goes (P : Pat) (l : List ℕ) : Option Pat := l.foldl (fun q i => q.bind fun P => rawStep P i) (some P)
theorem goes_none (l : List ℕ) : l.foldl (fun q i => q.bind fun P => rawStep P i) (none : Option Pat) = none := by induction l <;> simp_all
theorem goes_reach : ∀ (l : List ℕ) {P Q : Pat}, goes P l = some Q → Reaches P Q
  | [],P,Q,h => by cases h; exact .refl _
  | i::l,P,Q,h => by
    rw [goes,List.foldl_cons,Option.bind_some] at h
    cases e : rawStep P i with
    | none => rw [e,goes_none] at h; cases h
    | some R => rw [e] at h; exact (Reaches.call ⟨i,e⟩).trans (goes_reach l h)
/-- The proper beginnings of the tapes reached from the chain, one for each number, or none. -/
def cand (c : ℕ × List ℕ × ℕ) : Option Pat :=
  (goes (family epsStep c.1) c.2.1).bind fun W => if 2 ≤ c.2.2 ∧ c.2.2 < W.length then some (W.take c.2.2) else none
theorem cand_early {c : ℕ × List ℕ × ℕ} (h : cand c = some A) : Early A := by
  obtain ⟨W,w,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next l =>
    cases h
    refine ⟨by rw [List.length_take]; omega,c.1,W,goes_reach _ w,List.take_prefix _ _,fun e => ?_⟩
    have := congrArg List.length e
    rw [List.length_take] at this; omega
  next => cases h
theorem reach_goes {P Q : Pat} (h : Reaches P Q) : ∃ l, goes P l = some Q := by
  change Relation.ReflTransGen _ _ _ at h
  induction h with
  | refl => exact ⟨[],rfl⟩
  | tail _ h ih =>
    obtain ⟨i,e⟩ := h
    obtain ⟨l,k⟩ := ih
    exact ⟨i::l,by rw [goes,List.foldl_cons,Option.bind_some,e]; exact k⟩
theorem early_cand (h : Early A) : ∃ c, cand c = some A := by
  obtain ⟨two,i,W,w,p,n⟩ := h
  obtain ⟨l,e⟩ := reach_goes w
  refine ⟨(i,l,A.length),?_⟩
  have lt : A.length < W.length := lt_of_le_of_ne p.length_le fun k => n (p.eq_of_length k)
  unfold cand
  rw [e,Option.bind_some,if_pos ⟨two,lt⟩,List.prefix_iff_eq_take.mp p]
  simp
theorem cand_computable : Computable cand := by
  have h : Computable fun c : ℕ × List ℕ × ℕ => cand c := by unfold cand goes; comp
  exact h
/-- The candidate number k. -/
noncomputable def candN (k : ℕ) : Option Pat := (Encodable.decode (α:=ℕ × List ℕ × ℕ) k).bind cand
theorem candN_computable : Computable candN := Computable.option_bind Computable.decode (cand_computable.comp .snd).to₂

theorem compared_valid {f : Tape →. Name} (hf : NamesWell f) (h : Compared f P Q) : Valid P := by
  have o : ∀ {P}, OrdW P → Valid P := fun k => (classRanked _ (classMap.2.2.2.2.1 _ k)).1
  have p : ∀ {P}, PlainMain.OrdP P → Valid P := fun k => o (classMap.1 _ k)
  have n : ∀ {P}, (f P).Dom → Valid P := fun d => (hf.2.2 _ _ (Part.get_mem d)).1
  rcases h with h|h|h|h
  exacts [o h.1,n h.1,p h.1,n h.2.1]

theorem chain_ordK (h : InChain P) : PlainMain.OrdK P := by unfold PlainMain.OrdK ClassK; exact .tape h

/-- **The least tape is computed by a search**: the candidates are compared with the given tape. -/
theorem leastComputed : LeastComputed := by
  obtain ⟨f,hf,g,hg,dom,ok⟩ := compareKnown
  let p : Tape → ℕ →. Bool := fun P k => Option.casesOn (candN k) (Part.some false) fun A => (g (P,A)).map fun a => decide (a = 1)
  have hp : Partrec₂ p := by
    have e1 : Computable fun a : Tape × ℕ => candN a.2 := candN_computable.comp .snd
    have e2 : Partrec₂ fun (a : Tape × ℕ) (A : Tape) => (g (a.1,A)).map fun a => decide (a = 1) := by
      have h : Partrec fun q : (Tape × ℕ) × Tape => g (q.1.1,q.2) := hg.comp ((Computable.fst.comp .fst).pair .snd)
      have d : Computable fun n : ℕ => decide (n = 1) := by comp
      exact (h.map (d.comp .snd).to₂)
    exact Partrec.optionCasesOn_right e1 (Computable.const false) e2
  have ran : ∀ {P A : Tape}, PlainMain.OrdK P → InChain A → (g (P,A)).Dom := fun k c => (dom _ _).mpr ((compared_known hf).1 k (chain_ordK c))
  refine ⟨fun P => (Nat.rfind (p P)).map fun k => (candN k).getD [],(Partrec.rfind hp).map ?_,fun P k => ?_,fun P Q m => ?_⟩
  · have h : Computable fun q : Tape × ℕ => (candN q.2).getD [] := Computable.option_getD (candN_computable.comp .snd) (Computable.const [])
    exact h.to₂
  · -- it halts
    change (Nat.rfind (p P)).Dom
    have tot : ∀ n, (p P n).Dom := fun n => by
      change (Option.casesOn (candN n) (Part.some false) fun A => (g (P,A)).map fun a => decide (a = 1) : Part Bool).Dom
      cases e : candN n with
      | none => trivial
      | some A =>
        obtain ⟨c,_,e⟩ := Option.bind_eq_some_iff.mp e
        exact ran k (inChain_iff.mpr (cand_early e).cone)
    obtain ⟨u,o,r⟩ : ∃ u : CNam, PlainMain.OrdK P ∧ PlainRank P u.ord := by
      have a : OrdA P := classMap.2.2.2.1 _ (classMap.2.2.1 _ k)
      obtain ⟨_,x,l,r⟩ := classRanked _ a
      obtain ⟨u,rfl⟩ := name_of l
      exact ⟨u,k,r⟩
    obtain ⟨c,e⟩ := early_cand (CNam.leastT_early u)
    refine Nat.rfind_dom.mpr ⟨Encodable.encode c,?_,fun _ => tot _⟩
    have e' : candN (Encodable.encode c) = some (CNam.leastT u) := by rw [candN,Encodable.encodek]; exact e
    change true ∈ (Option.casesOn (candN (Encodable.encode c)) (Part.some false) fun A => (g (P,A)).map fun a => decide (a = 1) : Part Bool)
    rw [e']
    obtain ⟨b1,b2⟩ := beginning_least u
    obtain ⟨a,m⟩ := Part.dom_iff_mem.mp (ran k (beginning_chain b1))
    refine (Part.mem_map_iff _).mpr ⟨a,m,?_⟩
    obtain ⟨x,y,rx,ry,h⟩ := ok _ _ a m
    have ex : x = y := by
      have c : ∀ {z : O}, PlainRank (CNam.leastT u) z → HasRankRaw (CNam.leastT u) z := (chain_rank (beginning_chain b1)).mp
      have v := compared_valid hf ((dom _ _).mp (Part.dom_iff_mem.mpr ⟨a,m⟩))
      have h1 := LogicUnity.TrackA.Raw.hasRankRaw_unique ((rank_iff (valid_iff.mp v)).mp rx) ((rank_iff (valid_iff.mp v)).mp r)
      have h2 := LogicUnity.TrackA.Raw.hasRankRaw_unique (c ry) (c b2)
      rw [h1,h2]
    rcases h with ⟨_,l⟩|⟨rfl,_⟩|⟨_,l⟩
    · exact absurd ex l.ne
    · rfl
    · exact absurd ex l.ne'
  · -- the answer is right
    obtain ⟨n,m1,rfl⟩ := (Part.mem_map_iff _).mp m
    have t := (Nat.mem_rfind.mp m1).1
    change true ∈ (Option.casesOn (candN n) (Part.some false) fun A => (g (P,A)).map fun a => decide (a = 1) : Part Bool) at t
    cases e : candN n with
    | none => rw [e] at t; exact absurd (Part.mem_some_iff.mp t) (by decide)
    | some A =>
      rw [e] at t
      obtain ⟨a,m,h⟩ := (Part.mem_map_iff _).mp t
      have ha : a = 1 := of_decide_eq_true h
      obtain ⟨c,_,e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨x,y,rx,ry,h⟩ := ok _ _ a m
      refine ⟨compared_valid hf ((dom _ _).mp (Part.dom_iff_mem.mpr ⟨a,m⟩)),x,rx,beginning_iff.mpr (cand_early e),?_⟩
      have : x = y := by rcases h with h|h|h <;> [exact absurd (ha.symm.trans h.1) (by decide); exact h.2; exact absurd (ha.symm.trans h.1) (by decide)]
      rw [this]; exact ry

/-! ## The order on ordinals -/

theorem rowLe_iff : RowLe u.ord v.ord ↔ liftC u v := by
  have e : Embeds (CNam.leastT u) (CNam.leastT v) ↔ liftC u v := embeds_iff (beginning_chain (beginning_least u).1) (beginning_chain (beginning_least v).1)
  constructor
  · rintro ⟨P,Q,p,rp,q,rq,h⟩
    rw [beginning_eq p rp,beginning_eq q rq] at h
    exact e.mp h
  · exact fun h => ⟨_,_,(beginning_least u).1,(beginning_least u).2,(beginning_least v).1,(beginning_least v).2,e.mpr h⟩
theorem below_C (l : x < C) : ∃ u : CNam, u.ord = x ∧ u.ord < coreBound := by
  rw [C_eq] at l
  obtain ⟨u,rfl⟩ := CNam.ord_onto (l.trans (height_least BOPath.Above.Product.epsilon_jump).1.1)
  exact ⟨u,rfl,l⟩
theorem rowOrder : RowOrder := by
  refine ⟨fun P x l b r => ?_,fun x l => ?_,fun x l y l' h h' => ?_,fun x l y l' z l'' h h' => ?_,fun x l y l' h => ?_,fun f => ?_⟩
  · obtain ⟨u,rfl,k⟩ := below_C l
    rw [beginning_eq b r]
    exact (noV_iff (beginning_chain (beginning_least u).1)).mpr (least_noV k)
  · obtain ⟨u,rfl,k⟩ := below_C l
    exact rowLe_iff.mpr (liftC_refl k)
  · obtain ⟨u,rfl,k⟩ := below_C l
    obtain ⟨v,rfl,k'⟩ := below_C l'
    rw [liftC_antisymm k k' (rowLe_iff.mp h) (rowLe_iff.mp h')]
  · obtain ⟨u,rfl,k⟩ := below_C l
    obtain ⟨v,rfl,k'⟩ := below_C l'
    obtain ⟨w,rfl,k''⟩ := below_C l''
    exact rowLe_iff.mpr (liftC_trans k k' k'' (rowLe_iff.mp h) (rowLe_iff.mp h'))
  · obtain ⟨u,rfl,k⟩ := below_C l
    obtain ⟨v,rfl,k'⟩ := below_C l'
    exact liftC_ord k k' (rowLe_iff.mp h)
  · choose u e k using fun i => below_C (f i).2
    obtain ⟨i,j,l,h⟩ := WqoGap.names_wqo fun i => ⟨u i,k i⟩
    refine ⟨i,j,l,?_⟩
    have := rowLe_iff.mpr h
    rwa [e i,e j] at this
end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.leastRows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.leastComputed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.rowOrder
