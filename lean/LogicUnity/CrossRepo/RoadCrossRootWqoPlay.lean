import LogicUnity.CrossRepo.RoadCrossRootBasesLeast

/-!
# Greatest last part first, on tapes

`greedy_least` is about the names of the ranks. `PlayTG`: the plays on tapes in which every step, also by rules 2 and 5, moves a tape whose rank has a greatest last part.
**`greedy_tapes`**: for finitely many tapes of the chain cones, one such play attains the least final counter of all plays.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open CNam
variable {u v w : CNam} {i j k m n : ℕ} {s t : Multiset CNam} {P Q : Pat} {us : List CNam}

/-- The last part of the rank of `P` is not smaller than that of any tape in `l`. -/
def LastMax (P : Pat) (l : List Pat) : Prop := ∀ u, HasRankRaw P u.ord → ∀ Q ∈ l, ∀ w : CNam, HasRankRaw Q w.ord → finalPart w ≤ finalPart u
/-- **A play that always moves a tape whose last part is greatest.** One counter, raised by rule 3 only. -/
inductive PlayTG : List Pat → ℕ → ℕ → Prop
  | done {l : List Pat} (k : ℕ) : (∀ P ∈ l, Raw.case P = .zero) → PlayTG l k k
  | step (l : List Pat) {P : Pat} (l' : List Pat) {k n : ℕ} : Raw.case P ≠ .zero → LastMax P (l++l') →
      PlayTG (l++(rstep 0 0 (P,k)).1::l') (rstep 0 0 (P,k)).2 n → PlayTG (l++P::l') k n
theorem PlayTG.play {l : List Pat} (p : PlayTG l k n) : PlayT 0 0 l k n := by
  induction p with
  | done k h => exact .done k h
  | step l l' c _ _ ih => exact .step l l' c ih

theorem lastMax_of {x y : List Pat} {vs vs' : List CNam} (hx : List.Forall₂ Cn x vs) (hP : Cn P u) (hy : List.Forall₂ Cn y vs')
    (g : ∀ w ∈ ((vs++vs' : List CNam) : Multiset CNam), finalPart w ≤ finalPart u) : LastMax P (x++y) := by
  intro u' r Q m w r'
  obtain rfl : u' = u := ord_inj (hasRankRaw_unique r hP.2)
  have key : ∀ {l : List Pat} {us : List CNam}, List.Forall₂ Cn l us → Q ∈ l → w ∈ us := by
    intro l us h m
    obtain ⟨a,b,rfl⟩ := List.append_of_mem m
    obtain ⟨c,v,d,rfl,-,hQ,-⟩ := forall_mid h
    obtain rfl : w = v := ord_inj (hasRankRaw_unique r' hQ.2)
    simp
  refine g w (Multiset.mem_coe.mpr (List.mem_append.mpr ?_))
  exact (List.mem_append.mp m).imp (key hx) (key hy)

/-- First the steps by rules 2 and 5 on the tape to be moved. -/
theorem clear_one {x y : List Pat} {vs vs' : List CNam} (hx : List.Forall₂ Cn x vs) (hy : List.Forall₂ Cn y vs')
    (g : ∀ w ∈ ((vs++vs' : List CNam) : Multiset CNam), finalPart w ≤ finalPart u) (k n : ℕ) (hP : Cn P u) :
    ∃ P', Cn P' u ∧ Raw.case P' ≠ .M ∧ Raw.case P' ≠ .del ∧ (PlayTG (x++P'::y) k n → PlayTG (x++P::y) k n) := by
  have acc := raw_calls_accessible hP.2
  induction acc with
  | intro P _ ih =>
    by_cases H : Raw.case P = .M ∨ Raw.case P = .del
    · have c : Raw.case P ≠ .zero := by rcases H with e|e <;> rw [e] <;> decide
      obtain ⟨v,cv,f⟩ := cn_step hP c k
      rcases f with ⟨rfl,f,-⟩|⟨-,-,e⟩|⟨-,-,-,e⟩
      · obtain ⟨P',a,b,d,q⟩ := ih _ (rstep_call ⟨_,hP.2⟩ c k) cv
        refine ⟨P',a,b,d,fun p => .step x y c (lastMax_of hx hP hy g) ?_⟩
        rw [f]; exact q p
      all_goals rw [e] at H; rcases H with e|e <;> cases e
    · push Not at H
      exact ⟨P,hP,H.1,H.2,id⟩

/-- Tapes of rank 0 come to their end without a change of the counter. -/
theorem clear_zero (k : ℕ) : ∀ {y : List Pat} {vs' : List CNam}, List.Forall₂ Cn y vs' → (∀ v ∈ vs', v = 0) → ∀ {x : List Pat} {vs : List CNam}, List.Forall₂ Cn x vs →
    (∀ v ∈ vs, v = 0) → (∀ P ∈ x, Raw.case P = .zero) → PlayTG (x++y) k k := by
  intro y vs' hy
  induction hy with
  | nil => intro _ x vs _ _ z; exact .done k (by simpa using z)
  | @cons P u y vs' hP hy ih =>
    intro z' x vs hx z c
    obtain rfl : u = 0 := z' u (by simp)
    have g : ∀ w ∈ ((vs++vs' : List CNam) : Multiset CNam), finalPart w ≤ finalPart 0 := by
      intro w m
      rcases List.mem_append.mp (Multiset.mem_coe.mp m) with m|m
      · rw [z w m]
      · rw [z' w (by simp [m])]
    obtain ⟨P',a,b,d,q⟩ := clear_one hx hy g k k hP
    refine q ?_
    have cz : Raw.case P' = .zero := by
      by_contra c
      obtain ⟨v,-,f⟩ := cn_step a c k
      rcases f with ⟨-,-,e⟩|⟨e,-⟩|⟨e,-⟩
      · rcases e with e|e
        exacts [b e,d e]
      · exact succ_ne v e.symm
      · exact (limit_iff.mp e).1 rfl
    have := ih (fun v m => z' v (by simp [m])) (x:=x++[P']) (vs:=vs++[0]) (List.rel_append hx (.cons a .nil))
      (fun v m => by rcases List.mem_append.mp m with m|m; exacts [z v m,by simpa using m])
      (fun Q m => by rcases List.mem_append.mp m with m|m; exacts [c Q m,by rw [List.mem_singleton.mp m]; exact cz])
    simpa using this

/-- **Every such play on names is one on tapes.** -/
theorem playG_tapes (p : PlayG s k n) : ∀ {l : List Pat} {us : List CNam}, List.Forall₂ Cn l us → (us : Multiset CNam) = s → PlayTG l k n := by
  have pick : ∀ {l : List Pat} {us : List CNam} {u : CNam} {s : Multiset CNam}, List.Forall₂ Cn l us → (us : Multiset CNam) = u ::ₘ s →
      ∃ x P y vs vs', l = x++P::y ∧ s = ((vs++vs' : List CNam) : Multiset CNam) ∧ List.Forall₂ Cn x vs ∧ Cn P u ∧ List.Forall₂ Cn y vs' := by
    intro l us u s h e
    have m : u ∈ us := Multiset.mem_coe.mp (e ▸ Multiset.mem_cons_self u s)
    obtain ⟨vs,vs',rfl⟩ := List.append_of_mem m
    obtain ⟨x,P,y,rfl,hx,hP,hy⟩ := forall_mid' h
    rw [coe_mid] at e
    exact ⟨x,P,y,vs,vs',rfl,((Multiset.cons_inj_right u).mp e).symm,hx,hP,hy⟩
  induction p with
  | done k z =>
    intro l us h e
    exact clear_zero k h (fun v m => z v (e ▸ Multiset.mem_coe.mpr m)) (x:=[]) (vs:=[]) .nil (by simp) (by simp)
  | @lim u s k n ku g p ih =>
    intro l us h e
    obtain ⟨x,P,y,vs,vs',rfl,rfl,hx,hP,hy⟩ := pick h e
    obtain ⟨P',a,b,d,q⟩ := clear_one hx hy g k n hP
    refine q ?_
    have c : Raw.case P' ≠ .zero := fun c => (limit_iff.mp ku).1 (cn_zero a c)
    obtain ⟨v,cv,f⟩ := cn_step a c k
    rcases f with ⟨-,-,e⟩|⟨e,-⟩|⟨-,e,f,-⟩
    · rcases e with e|e
      exacts [absurd e b,absurd e d]
    · rw [e,kind_add_one] at ku; cases ku
    · refine .step x y c (lastMax_of hx a hy g) ?_
      rw [f]; exact ih (forall_put hx cv hy) (by rw [coe_mid,e])
  | @succ u s k n g p ih =>
    intro l us h e
    obtain ⟨x,P,y,vs,vs',rfl,rfl,hx,hP,hy⟩ := pick h e
    obtain ⟨P',a,b,d,q⟩ := clear_one hx hy g k n hP
    refine q ?_
    have c : Raw.case P' ≠ .zero := fun c => succ_ne u (cn_zero a c)
    obtain ⟨v,cv,f⟩ := cn_step a c k
    rcases f with ⟨-,-,e⟩|⟨e,f,-⟩|⟨e,-⟩
    · rcases e with e|e
      exacts [absurd e b,absurd e d]
    · refine .step x y c (lastMax_of hx a hy g) ?_
      have vu : v = u := by have := congrArg (fun a => fs a 0) e; simpa only [fs_succ] using this.symm
      rw [f]; exact ih (forall_put hx cv hy) (by rw [coe_mid,vu])
    · rw [kind_add_one] at e; cases e

/-- **Greatest last part first, on tapes**: a play of this kind attains the least final counter over all plays. -/
theorem greedy_tapes {l : List Pat} (h : List.Forall₂ Cn l us) (k : ℕ) : ∃ n, PlayTG l k n ∧ IsLeast {n | PlayT 0 0 l k n} n :=
  ⟨leastC us k,playG_tapes (greedy_least us k) h rfl,play_least h k⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.playG_tapes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.greedy_tapes
