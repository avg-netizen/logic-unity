import LogicUnity.CrossRepo.RoadCrossRootIncJunk

/-!
# CROSS-ROOT: the pointer at the closing row of a closed step, for any advancing step

The limit lane's `inner_close` is for the epsilon step. Here: for any segment `T'` that adds 1
to the index of a normal function, the tape `U ++ T' j ++ [nodeRow j k, nodeRow k (k+1)]`
(a closing row over the step, then a row pointing at that closing row) has rank the value at
the index plus `ω^ω`.

* `capN_len`, `seq_gen`, `inner_gen`, `inner_jump`: the children and the rank.
* `proper_tail`, `innerW`, `innerW_law`: the clause for the inscribed step of two sources over
  every Mixed-recognized base; the class is a decidable condition on the tape.
* `allCode13`, `all_law13`, `limitLaw_of_rest13`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Order (IsNormal)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

local notation "εF" => (fun a : O => ε_ a)

variable {T' : ℕ → Pat} {F' : O → O} {U : Pat} {α z : O}

/-! ## The children and the rank -/

theorem capN_len (T' : ℕ → Pat) (j : ℕ) : ∀ n, (capN T' n j).length = (T' j).length + n
  | 0 => rfl
  | n+1 => by
    rw [capN_succ,capStep,List.length_append,capN_len T' j n]
    rfl

theorem capN_step (T' : ℕ → Pat) (j n : ℕ) :
    capN T' (n+1) j = capN T' n j ++ [nodeRow j (j + (T' j).length + n)] := by
  rw [capN_succ,capStep,capN_len,Nat.add_assoc]

/-- The children of the tape: the base followed by iterated closings of the step. -/
theorem seq_gen (sg : Segment T') (l : 0 < U.length) : ∀ n,
    Product.sequence (U ++ T' (slot U)) [nodeRow (slot U) (slot (U ++ T' (slot U)))] (n+1) =
      U ++ capN T' (n+1) (slot U) := by
  have j4 : 4 < slot U := slot_gt l
  have k : slot (U ++ T' (slot U)) = slot U + (T' (slot U)).length := slot_add _ _
  have lp : 0 < (T' (slot U)).length := sg.pos j4
  have lift : ∀ d, liftAt (slot (U ++ T' (slot U))) d
      [nodeRow (slot U) (slot (U ++ T' (slot U)))] =
      [nodeRow (slot U) (slot (U ++ T' (slot U)) + d)] := by
    intro d
    rw [lift_row (by omega) (by omega) le_rfl]
    congr 2
    unfold sh
    rw [if_pos (by omega)]
  intro n
  induction n with
  | zero =>
    rw [sequence_step,sequence_zero,lift,capN_step,k]
    simp [capN,List.append_assoc]
  | succ n ih =>
    rw [sequence_step,ih,lift,capN_step T' (slot U) (n+1),k,List.append_assoc]
    simp only [List.length_singleton,Nat.one_mul]

/-- **The rank.** For a segment adding 1 to the index of a normal `F'`, over a base of rank
`F' α`. -/
theorem inner_gen (sg : Segment T') (nF : IsNormal F') (act : Acts T' F' 1)
    (hU : Block U (F' α)) (l : 0 < U.length) :
    Block (closeAt (U ++ T' (slot U)) [nodeRow (slot U) (slot (U ++ T' (slot U)))])
      (F' (α + (ω:O)^(ω:O))) := by
  have rk : ∀ n : ℕ, Block (U ++ capN T' n (slot U)) (F' (α + (ω:O)^n)) := fun n =>
    (capN_acts sg nF act n).2 hU l
  have h1 : Block ((U ++ T' (slot U)) ++ [nodeRow (slot U) (slot (U ++ T' (slot U)))])
      (F' (α + (ω:O)^1)) := by
    have x := rk 1
    rw [capN_step,slot_add] at *
    simpa [capN,List.append_assoc] using x
  have c := Block.close h1 (by simp) (g:=fun m : ℕ => F' (α + (ω:O)^(2^(m+1)))) fun m => by
    have x := rk (2^(m+1))
    have e := seq_gen sg l (2^(m+1)-1)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at e
    rwa [← e] at x
  have mono : Monotone (fun n : ℕ => (ω:O)^n) := monotone_nat_of_le_succ fun n => by
    rw [pow_succ]
    exact Ordinal.le_mul_left _ omega0_pos
  have e2 : (⨆ m : ℕ, (ω:O)^(2^(m+1))) = (ω:O)^(ω:O) := by
    rw [← iSup_pow_natCast omega0_pos]
    exact sup_sub (g:=fun n : ℕ => (ω:O)^n) mono (fun m => 2^(m+1)) (fun m => by
      have := Nat.lt_two_pow_self (n:=m+1)
      omega)
  have nH : IsNormal (fun x : O => F' (α + x)) := nF.comp (isNormal_add_right α)
  have s := nH.map_iSup (g:=fun m : ℕ => (ω:O)^(2^(m+1))) bddAbove_of_small
  rw [e2] at s
  rwa [← s] at c

/-- For a jumping step of `G` over any epsilon base. -/
theorem inner_jump {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) :
    Block (closeAt (U ++ L (slot U)) [nodeRow (slot U) (slot (U ++ L (slot U)))])
      (G (offset G z + (ω:O)^(ω:O))) := by
  have adv := tail_advances j e (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have c := inner_gen adv.toSegment adv.normal adv.step hU0 l
  have ww : (ω:O) ≤ (ω:O)^(ω:O) := by
    have x : (ω:O)^(1:O) ≤ (ω:O)^(ω:O) := opow_le_opow_right omega0_pos one_lt_omega0.le
    rwa [opow_one] at x
  have ab : 1 + (ω:O)^(ω:O) = (ω:O)^(ω:O) := Ordinal.one_add_of_omega0_le ww
  rwa [zero_add,pre_absorb _ _ ab] at c
/-! ## The clause over Mixed-recognized bases -/

/-- An index sum with one more digit `ω^f` gives a proper head. -/
theorem proper_tail {up uq : Expr} {I : Cnf} (f : NONote) :
    Proper εF 0 up uq (I ++ [(none,f)]) := by
  have g := epsilon_jump
  have nS := section_normal g.normal g.eps (up.val εF) (uq.val εF)
  have pos : (0:O) < (ω:O)^f.repr := opow_pos _ omega0_pos
  have hv : headVal εF 0 up uq (I ++ [(none,f)]) =
      sectionAfter εF (up.val εF) (uq.val εF) (cnfVal εF I + (ω:O)^f.repr) := by
    change sectionAfter (stage εF 0) _ _ (cnfVal εF (I ++ [(none,f)])) = _
    rw [cnfVal_snoc]
    rfl
  constructor
  · rw [hv]
    have b0 : uq.val εF ≤ sectionAfter εF (up.val εF) (uq.val εF) 0 :=
      reach_coeff g.normal g.eps ((section_tail g.normal g.eps _ _ _).mp ⟨0,rfl⟩).2
    exact b0.trans_lt (nS.strictMono (pos.trans_le le_add_self))
  · rw [cnfVal_snoc]
    refine Expr.val_add_principal g (.move 0 up uq (I ++ [(none,f)])) ?_
      ((small_lt_core f).trans_le (Expr.val_ge_coreBound g _))
    change cnfVal εF I < headVal εF 0 up uq (I ++ [(none,f)])
    rw [hv]
    exact (le_section g _ _ _).trans_lt (nS.strictMono (lt_add_of_pos_right _ pos))

/-- The inscribed step of two sources over `U`, closed, with a last row pointing at the
closing row. -/
def innerTapeG (U : Pat) (p q : Src) : Pat :=
  stem ++ closeAt (U ++ gStep p q (slot U))
    [nodeRow (slot U) (slot (U ++ gStep p q (slot U)))]

theorem omega_le_opow : (ω:O) ≤ (ω:O)^(ω:O) := by
  have x : (ω:O)^(1:O) ≤ (ω:O)^(ω:O) := opow_le_opow_right omega0_pos one_lt_omega0.le
  rwa [opow_one] at x

theorem innerW_rank {p q : Src} {w : Expr} (lp : p.lv4.isSome = true)
    (lq : q.lv4.isSome = true) (k : describe (epsStep 5) (stem ++ U) = some w) :
    HasRankRaw (innerTapeG U p q)
      (headVal εF 0 (form p.term) (form q.term) (idxOf p q w ++ [(none,omegaNote)])) := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  have j := linked_level hV hW g
  obtain ⟨hU,eU,lU⟩ := base_of_described k
  have ok := idxOf_ok (p:=p) (q:=q) k
  have r := (inner_jump j hU eU lU).rank
  rw [rank_via_section g.normal g.eps (src_pos lq) _ omega_le_opow,
    absorb_one ok.lo ok.hi omega_le_opow] at r
  have cs := cnfVal_snoc εF omegaNote (idxOf p q w)
  rw [omegaNote_repr] at cs
  have tgt : headVal εF 0 (form p.term) (form q.term) (idxOf p q w ++ [(none,omegaNote)]) =
      sectionAfter εF (p.term.rank εF) (q.term.rank εF)
        (cnfVal εF (idxOf p q w) + (ω:O)^(ω:O)) := by
    rw [← (form_data g p.term).2.2,← (form_data g q.term).2.2,← cs]
    rfl
  rw [tgt]
  exact r

theorem innerW_named {p q : Src} {P : Pat} {w : Expr}
    (k : describe (epsStep 5) P = some w) :
    ∃ c, Hits (nameHead epsStep 0 (form p.term) (form q.term)
        (idxOf p q w ++ [(none,omegaNote)]) (rootF w p q)) c ∧
      denotes epsStep (rootF w p q,c)
        (headVal εF 0 (form p.term) (form q.term) (idxOf p q w ++ [(none,omegaNote)])) ∧
      headVal εF 0 (form p.term) (form q.term) (idxOf p q w ++ [(none,omegaNote)]) <
        height εF := by
  have g := epsilon_jump
  have ok := idxOf_ok (p:=p) (q:=q) k
  obtain ⟨cp,_,_⟩ := form_data g p.term
  obtain ⟨cq,_,_⟩ := form_data g q.term
  have pos : 0 < omegaNote.repr := by
    rw [omegaNote_repr]
    exact omega0_pos
  obtain ⟨c,h,_,d,lt⟩ := nameHead_hits (n:=rootF w p q) g (form_printable (Src.legal p)) cp
    (form_printable (Src.legal q)) cq (printSum_snoc pos _ ok.print)
    (cleanSum_snoc omegaNote _ ok.clean)
    ⟨allWF_snoc omegaNote _ ok.sorted.1,chain_snoc g omegaNote _ ok.print ok.sorted.2⟩
    (proper_tail omegaNote)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    (by rw [lastSum_snoc]; exact ok.stage.trans (le_max_left _ _)) (Nat.zero_le _)
  exact ⟨c,h,d,lt⟩

theorem inner_take (U : Pat) (p q : Src) : ((innerTapeG U p q).drop 3).take U.length = U := by
  unfold innerTapeG closeAt
  rw [List.drop_left' (show stem.length = 3 from rfl),List.append_assoc,List.append_assoc,
    List.take_left' rfl]

section program

def tryNW (P : Pat) (n : ℕ) (p q : Src) (c : ℕ) : Option Address :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ P = innerTapeG ((P.drop 3).take c) p q then
    (describe (epsStep 5) (stem ++ (P.drop 3).take c)).bind fun w =>
      ((nameHead epsStep 0 (form p.term) (form q.term) (idxOf p q w ++ [(none,omegaNote)])
        (rootF w p q)).run n).map fun x => (rootF w p q,x)
  else none

/-- **The program for the pointer at the closing row of a closed inscribed step, over a
Mixed-recognized base.** -/
def innerW : LimitCode := fun P n _ =>
  firstSome (fun c => tryNW P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1) c.unpair.2.unpair.2) n

end program

theorem tryNW_sound {p q : Src} {n c : ℕ} {P : Pat} {i : Address} {x : O}
    (tg : Target P x) (h : tryNW P n p q c = some i) : denotes epsStep i x := by
  unfold tryNW at h
  by_cases cd : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = innerTapeG ((P.drop 3).take c) p q
  swap
  · rw [if_neg cd] at h
    cases h
  rw [if_pos cd] at h
  obtain ⟨lp,lq,eP⟩ := cd
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c0,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c',hit,dn,_⟩ := innerW_named (p:=p) (q:=q) hw
  obtain rfl := trial_value hit hc
  have rP := innerW_rank lp lq hw
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact dn

theorem innerW_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : innerW P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryNW_sound tg hc

/-- **The class.** -/
def InnerW (P : Pat) : Prop :=
  ∃ (U : Pat) (p q : Src), p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
    P = innerTapeG U p q ∧ recognized epsStep (stem ++ U) = true

theorem innerW_solves {P : Pat} (K : InnerW P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (innerW P n s).isSome = true := by
  obtain ⟨U,p,q,lp,lq,rfl,rc⟩ := K
  obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp rc
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := innerW_named (p:=p) (q:=q) k
  let c := Nat.pair p.code (Nat.pair q.code U.length)
  refine ⟨max n₁ (c+1),fun n hn s' => ?_⟩
  have l1 : n₁ ≤ n := le_of_max_le_left hn
  refine firstSome_hits (c:=c) ?_ (by omega)
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl]
  unfold tryNW
  rw [inner_take,if_pos ⟨lp,lq,rfl⟩,k]
  change (((nameHead epsStep 0 (form p.term) (form q.term)
    (idxOf p q w ++ [(none,omegaNote)]) (rootF w p q)).run n).map
      fun x => (rootF w p q,x)).isSome = true
  rw [(nameHead epsStep 0 _ _ _ _).stays l1 hit]
  rfl

theorem innerW_law : LimitLawOn InnerW innerW :=
  ⟨fun _ _ tg _ _ _ _ _ h => innerW_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := innerW_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-! ## The combined program -/

def allCode13 : LimitCode := orCode allCode12 innerW

def Covered13 (P : Pat) : Prop := Covered12 P ∨ InnerW P

theorem all_law13 : LimitLawOn Covered13 allCode13 := all_law12.or innerW_law

theorem limitLaw_of_rest13 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered13 P) f) :
    LimitLaw (orCode allCode13 f) := by
  refine limitLaw_iff.mpr ((all_law13.or h).mono fun P n => ?_)
  by_cases c : Covered13 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.seq_gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inner_gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inner_jump
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.innerW_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.innerW_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law13
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest13
