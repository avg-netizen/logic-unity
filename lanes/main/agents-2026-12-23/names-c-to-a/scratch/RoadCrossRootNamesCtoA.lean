import LogicUnity.CrossRepo.RoadCrossRootEpsZetaNames
/-!
# CROSS-ROOT: from names for `OrdC` to names for `OrdA`

* **`namesC_iff_mul_pow`**: `NamesC` holds exactly if programs compute names of x·y and of x^y from names of x and y. The direction to the left is `GeminiCrossRootNamesBridge.namesC_of_mul_pow` (Gemini); the direction to the right is new (`mul_pow_of_namesC`).
* **`namesA_iff`**: `NamesA` holds exactly if `NamesC` holds and some program names the ranks of the tapes over a single wide block (`NamesWide`). So products and powers of wide blocks with other blocks need nothing more. One direction uses `namesA_of_mul_pow_and_wideT` (Gemini).

How `mul_pow_of_namesC` works. Every power ω^a below H is the rank of a block of `OrdC` (`power_block`). With a program for `NamesC` such a block is found from a name, by search (`block_program`). Then a product of two powers is the rank of a product block, and a power of two powers that of a power block, and the program names it. A name of any y is split into names of powers (`split_program`), and x·y, x^y are computed power by power.

`NamesC` and `NamesA` are open. Nothing here proves one of them. This file rests on three statements of Gemini (the two above and `block_in_cone_of_mul_omega_closed`), whose proofs are checked by Lean and use the usual three axioms.
-/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.CtoA
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith (total_search sum_program lead_program difference_program ord3 ord3_computable ord3_spec isN zero_name)
open LogicUnity.CrossRepo.GeminiCrossRootNamesBridge (HasNameMulPow namesC_of_mul_pow namesA_of_mul_pow_and_wideT)
open scoped Ordinal
set_option autoImplicit false
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
/-- `i` is a name of `x`. -/
local notation "Nm" => denotesE epsStep
variable {x y z d : O} {i j k : CutAddr} {U V : Pat}

/-! ## Small tools -/

theorem computable_foldl {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ] {f : α → List β} {g : α → σ} {h : α × σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable h) : Computable fun a => (f a).foldl (fun s b => h (a,s,b)) (g a) := by
  let st : α → ℕ × σ → σ := fun a q => (((f a)[q.1]?).map fun b => h (a,q.2,b)).getD q.2
  have cst : Computable₂ st := by
    have a1 : Computable fun q : α × (ℕ × σ) => (f q.1)[q.2.1]? := Computable.list_getElem?.comp (hf.comp .fst) (Computable.fst.comp .snd)
    have a2 : Computable₂ fun (q : α × (ℕ × σ)) (b : β) => h (q.1,q.2.2,b) :=
      hh.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp (Computable.snd.comp .fst)).pair .snd))
    exact Computable.option_getD (Computable.option_map a1 a2) (Computable.snd.comp .snd)
  have r : Computable fun a => Nat.rec (motive := fun _ => σ) (g a) (fun n s => st a (n,s)) (f a).length :=
    Computable.nat_rec (Computable.list_length.comp hf) hg cst
  refine r.of_eq fun a => ?_
  have key : ∀ n ≤ (f a).length, Nat.rec (motive := fun _ => σ) (g a) (fun n s => st a (n,s)) n = ((f a).take n).foldl (fun s b => h (a,s,b)) (g a) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro l
      have l' : n < (f a).length := l
      show st a (n,_) = _
      rw [ih (by omega),List.take_add_one,List.foldl_append]
      simp [st,List.getElem?_eq_getElem l']
  rw [key _ le_rfl,List.take_length]

theorem low (h : Nm i x) : x < height εF := (Compose.named_iff epsilon_jump).mp ⟨i,h⟩
theorem ex_name (h : x < height εF) : ∃ i, Nm i x := (Compose.named_iff epsilon_jump).mpr h
theorem eq_of (h : ord3 (i,j) = 1) (a : Nm i x) (b : Nm j y) : x = y := by
  rcases ord3_spec a b with ⟨e,_⟩|⟨_,e⟩|⟨e,_⟩
  · rw [h] at e; cases e
  · exact e
  · rw [h] at e; cases e
theorem eq_self (a : Nm i x) (b : Nm j x) : ord3 (i,j) = 1 := by
  rcases ord3_spec a b with ⟨_,e⟩|⟨e,_⟩|⟨_,e⟩
  exacts [absurd e (lt_irrefl _),e,absurd e (lt_irrefl _)]
theorem lt_of (h : ord3 (i,j) = 0) (a : Nm i x) (b : Nm j y) : x < y := by
  rcases ord3_spec a b with ⟨_,e⟩|⟨e,_⟩|⟨e,_⟩
  · exact e
  · rw [h] at e; cases e
  · rw [h] at e; cases e
theorem ord_lt (h : x < y) (a : Nm i x) (b : Nm j y) : ord3 (i,j) = 0 := by
  rcases ord3_spec a b with ⟨e,_⟩|⟨_,e⟩|⟨_,e⟩
  exacts [e,absurd h (e ▸ lt_irrefl _),absurd h e.not_gt]

theorem blkQ_computable : Computable fun U : Pat => blkQ U := by
  have h : Computable fun U : Pat => blkCB leafCB (U.length+1) U := by comp
  exact h

/-! ## Every power ω^a below H, a ≥ 1, is the rank of a block of `OrdC` -/

theorem om_block (n : ℕ) : ∃ U, BlkC U ∧ Block U ((ω:O)^(n:O)) := by
  have h := cutW_asm (ONote.ofNat n) (ONote.nf_ofNat n)
  rw [ONote.repr_ofNat] at h
  exact ⟨_,.leaf (.asm h),h.block⟩

/-- **Every power ω^a below H is the rank of a block of `OrdC`.** -/
theorem power_block {a : O} (l : (ω:O)^a < height εF) : ∃ U, BlkC U ∧ Block U ((ω:O)^a) := by
  obtain ⟨n,hn⟩ := lt_omega0.mp (mod_lt a omega0_ne_zero)
  have e : a = ω*(a/ω) + (n:O) := by rw [← hn]; exact (div_add_mod a ω).symm
  obtain ⟨V,hV,bV⟩ := om_block n
  rcases eq_or_ne (a/ω) 0 with q|q
  · rw [e,q,mul_zero,zero_add]; exact ⟨V,hV,bV⟩
  have lim : Order.IsSuccLimit (ω*(a/ω)) := isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.mpr q)
  have l' : (ω:O)^(ω*(a/ω)) < height εF := (opow_le_opow_right omega0_pos (by conv_rhs => rw [e]
                                                                              exact le_self_add)).trans_lt l
  obtain ⟨m,U,bU,_,r⟩ := GeminiCrossRootEpsBlocks.block_in_cone_of_mul_omega_closed epsilon_jump (e:=(ω:O)^(ω*(a/ω)))
    (one_lt_omega0.trans_le (by simpa using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr lim.ne_bot))))
    (fun c hc => by
      obtain ⟨b,hb,hc⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp hc
      calc c*ω ≤ ω^b*ω := mul_le_mul_left hc.le _
        _ = ω^(b+1) := by rw [opow_add,opow_one]
        _ < ω^(ω*(a/ω)) := (opow_lt_opow_iff_right one_lt_omega0).mpr (lim.add_one_lt hb)) l'
  exact ⟨_,.mul (.leaf (.cone ⟨bU.linked,m,r⟩)) hV,by rw [e,opow_add]; simpa [← e] using bU.mul bV⟩

/-! ## Programs, from a program for `OrdC` -/

theorem low_block (h : BlkC U) (b : Block U x) : x < height εF := by
  obtain ⟨y,c,l⟩ := h.block
  exact hasRankRaw_unique c.rank b.rank ▸ l

/-- Names of the ranks of the blocks of `OrdC`. -/
theorem tape_program (h : NamesC) : ∃ N : Pat → CutAddr, Computable N ∧ ∀ U x, BlkC U → Block U x → Nm (N U) x := by
  obtain ⟨p,cp,hp⟩ := names_iff.mp h
  have key : ∀ U x, BlkC U → Block U x → ∃ i ∈ run p (stem++U), Nm i x := fun U x h b =>
    hp _ _ h.ordC b.root.valid b.rank (low_block h b)
  obtain ⟨o,_⟩ := zero_name
  have pr : Partrec (run p) := run_partrec cp
  obtain ⟨g,cg,hg⟩ : ∃ g : Pat → CutAddr, Computable g ∧ ∀ U, blkQ U = true → g U ∈ run p (stem++U) := by
    classical
    have dom : ∀ U, (cond (blkQ U) (run p (stem++U)) (Part.some o)).Dom := fun U => by
      cases e : blkQ U with
      | false => trivial
      | true =>
        have h := blkQ_iff.mp e
        obtain ⟨x,b,_⟩ := h.block
        obtain ⟨i,m,_⟩ := key U x h b
        exact Part.dom_iff_mem.mpr ⟨i,m⟩
    refine ⟨fun U => (cond (blkQ U) (run p (stem++U)) (Part.some o)).get (dom U),?_,fun U e => ?_⟩
    · have a : Computable fun U : Pat => stem++U := by comp
      have c : Partrec fun U : Pat => cond (blkQ U) (run p (stem++U)) (Part.some o) :=
        Partrec.cond blkQ_computable (pr.comp a) (Computable.const o).partrec
      exact c.of_eq_tot fun U => Part.get_mem _
    · have s : ∀ w, w ∈ cond (blkQ U) (run p (stem++U)) (Part.some o) → w ∈ run p (stem++U) := by rw [e]; exact fun _ h => h
      exact s _ (Part.get_mem (dom U))
  refine ⟨g,cg,fun U x h b => ?_⟩
  obtain ⟨i,m,d⟩ := key U x h b
  rw [Part.mem_unique (hg U (blkQ_iff.mpr h)) m]; exact d

/-- The leading power. -/
noncomputable def top (x : O) : O := ω^Ordinal.log ω x
theorem top_pow (a : O) : top (ω^a) = ω^a := by rw [top,log_opow one_lt_omega0]
theorem top_le (h : x ≠ 0) : top x ≤ x := opow_log_le_self _ h
theorem top_low (h : x < height εF) (h0 : x ≠ 0) : top x < height εF := (top_le h0).trans_lt h

/-- A test for names of powers of ω. -/
theorem pow_test : ∃ t : CutAddr → Bool, Computable t ∧ ∀ i, t i = true ↔ ∃ a : O, Nm i (ω^a) := by
  obtain ⟨T,cT,hT⟩ := lead_program
  obtain ⟨o,ho⟩ := zero_name
  refine ⟨fun i => isName i && (ord3 (i,T i) == 1) && (ord3 (o,i) == 0),?_,fun i => ⟨fun e => ?_,fun ⟨a,d⟩ => ?_⟩⟩
  · have c0 : Computable fun i : CutAddr => isName i := by comp
    have c1 : Computable fun i : CutAddr => ord3 (i,T i) == 1 := (Primrec.beq.comp .id (.const 1)).to_comp.comp (ord3_computable.comp (Computable.id.pair cT))
    have c2 : Computable fun i : CutAddr => ord3 (o,i) == 0 := (Primrec.beq.comp .id (.const 0)).to_comp.comp (ord3_computable.comp ((Computable.const o).pair .id))
    exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp c0 c1) c2
  · simp only [Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨⟨a,b⟩,c⟩ := e
    obtain ⟨x,d⟩ := isName_iff.mp a
    have x0 : x ≠ 0 := (lt_of c ho d).ne'
    have ex : x = ω^Ordinal.log ω x := eq_of b d (hT i x d x0)
    exact ⟨_,ex ▸ d⟩
  · have t := hT i _ d (opow_pos a omega0_pos).ne'
    rw [log_opow one_lt_omega0] at t
    simp [isN d,eq_self d t,ord_lt (opow_pos a omega0_pos) ho d]

/-- A program finds a block for a name of a power. -/
theorem block_program (h : NamesC) : ∃ B : CutAddr → Pat, Computable B ∧ ∀ (i : CutAddr) (a : O), Nm i (ω^a) → BlkC (B i) ∧ Block (B i) (ω^a) := by
  obtain ⟨N,cN,hN⟩ := tape_program h
  obtain ⟨t,ct,ht⟩ := pow_test
  let q : CutAddr → ℕ → Option Pat := fun i n =>
    (Encodable.decode (α:=Pat) n).bind fun U => cond (blkQ U && (ord3 (i,N U) == 1)) (some U) none
  have cq : Computable fun w : CutAddr × ℕ => q w.1 w.2 := by
    refine Computable.option_bind (Computable.decode.comp .snd) ?_
    have c1 : Computable fun w : (CutAddr × ℕ) × Pat => ord3 (w.1.1,N w.2) == 1 :=
      (Primrec.beq.comp .id (.const 1)).to_comp.comp (ord3_computable.comp ((Computable.fst.comp .fst).pair (cN.comp .snd)))
    exact Computable.cond (Primrec.and.to_comp.comp (blkQ_computable.comp .snd) c1) (Computable.option_some.comp .snd) (Computable.const none)
  have yes : ∀ i, t i = true → ∃ n, (q i n).isSome = true := fun i e => by
    obtain ⟨a,d⟩ := (ht i).mp e
    obtain ⟨U,hU,bU⟩ := power_block (low d)
    exact ⟨Encodable.encode U,by simp [q,blkQ_iff.mpr hU,eq_self d (hN U _ hU bU)]⟩
  obtain ⟨B,cB,hB⟩ := total_search cq ct (Computable.const (default : Pat)) yes
  refine ⟨B,cB,fun i a d => ?_⟩
  obtain ⟨n,hn⟩ := hB i ((ht i).mpr ⟨a,d⟩)
  obtain ⟨U,_,e⟩ := Option.bind_eq_some_iff.mp hn
  cases g : blkQ U && (ord3 (i,N U) == 1) with
  | false => rw [g] at e; cases e
  | true =>
    rw [g] at e
    have e := Option.some.inj e
    rw [← e]
    simp only [Bool.and_eq_true,beq_iff_eq] at g
    have hU := blkQ_iff.mp g.1
    obtain ⟨y,b,_⟩ := hU.block
    rw [← eq_of g.2 d (hN U y hU b)] at b
    exact ⟨hU,b⟩

/-! ## Arithmetic, power by power -/

/-- Every y below H is a finite sum of powers of ω with names. -/
theorem sum_ex : ∀ y : O, y < height εF → ∃ l : List CutAddr, (∀ i ∈ l, ∃ a : O, Nm i (ω^a)) ∧ ∃ v : List O, List.Forall₂ (fun i x => Nm i x) l v ∧ v.sum = y := by
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro l
    rcases eq_or_ne y 0 with rfl|y0
    · exact ⟨[],by simp,[],.nil,rfl⟩
    have lt : y - top y < y := by
      refine (Ordinal.sub_le_self _ _).lt_of_ne fun e => ?_
      have h1 := Ordinal.add_sub_cancel_of_le (top_le y0)
      rw [e] at h1
      -- top y + y = y needs y ≥ top y * ω
      have h2 : top y * ω ≤ y := add_eq_right_iff_mul_omega0_le.mp h1
      have h3 : y < top y * ω := by
        have := lt_opow_succ_log_self one_lt_omega0 y
        rwa [Order.succ_eq_add_one,opow_add,opow_one] at this
      exact absurd h2 h3.not_ge
    obtain ⟨m,hm,v,fv,sv⟩ := ih _ lt (lt.trans l)
    obtain ⟨i,di⟩ := ex_name (top_low l y0)
    refine ⟨i::m,fun j hj => ?_,top y::v,.cons di fv,by rw [List.sum_cons,sv,Ordinal.add_sub_cancel_of_le (top_le y0)]⟩
    rcases List.mem_cons.mp hj with rfl|hj
    exacts [⟨_,di⟩,hm j hj]

/-- For a finite x ≥ 1 and an infinite power d. -/
theorem fin_mul {a : O} {n : ℕ} (hn : 0 < n) (ha : a ≠ 0) : (n:O)*ω^a = ω^a := by
  obtain ⟨b,rfl⟩ : ∃ b, a = 1+b := ⟨a-1,(Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ha))).symm⟩
  rw [opow_add,opow_one,← mul_assoc,natCast_mul_omega0 hn]
theorem lt_mult (_ : x ≠ 0) : ∃ n : ℕ, 0 < n ∧ x < top x*(n:O) := by
  have h := lt_opow_succ_log_self one_lt_omega0 x
  rw [Order.succ_eq_add_one,opow_add,opow_one] at h
  obtain ⟨c,hc,h⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp h
  obtain ⟨n,rfl⟩ := lt_omega0.mp hc
  exact ⟨n+1,by omega,h.trans_le (mul_le_mul_right (by exact_mod_cast Nat.le_succ n) _)⟩
/-- Only the leading power counts in a product with an infinite power. -/
theorem mul_top {a : O} (x0 : x ≠ 0) (ha : a ≠ 0) : x*ω^a = top x*ω^a := by
  obtain ⟨n,hn,h⟩ := lt_mult x0
  refine le_antisymm ?_ (mul_le_mul_left (top_le x0) _)
  calc x*ω^a ≤ top x*(n:O)*ω^a := mul_le_mul_left h.le _
    _ = top x*ω^a := by rw [mul_assoc,fin_mul hn ha]
theorem pow_top {a : O} (hx : ω ≤ x) (ha : a ≠ 0) : x^(ω^a : O) = (top x)^(ω^a : O) := by
  have x0 : x ≠ 0 := (omega0_pos.trans_le hx).ne'
  obtain ⟨n,hn,h⟩ := lt_mult x0
  have b0 : Ordinal.log ω x ≠ 0 := by
    have : (1:O) ≤ Ordinal.log ω x := (opow_le_iff_le_log one_lt_omega0 x0).mp (by rwa [opow_one])
    exact (zero_lt_one.trans_le this).ne'
  refine le_antisymm ?_ (opow_le_opow_left _ (top_le x0))
  -- x ≤ ω^(b+1), and (b+1)·ω^a = b·ω^a
  have e : (Ordinal.log ω x+1)*ω^a = Ordinal.log ω x*ω^a := by
    refine le_antisymm ?_ (mul_le_mul_left le_self_add _)
    calc (Ordinal.log ω x+1)*ω^a ≤ (Ordinal.log ω x*((2:ℕ):O))*ω^a := mul_le_mul_left (by
            rw [Nat.cast_ofNat,← one_add_one_eq_two,mul_add,mul_one]; exact add_le_add_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr b0)) _) _
      _ = Ordinal.log ω x*ω^a := by rw [mul_assoc,fin_mul (by omega) ha]
  calc x^(ω^a : O) ≤ (ω^(Ordinal.log ω x+1))^(ω^a : O) := opow_le_opow_left _ (by simpa using (lt_opow_succ_log_self one_lt_omega0 x).le)
    _ = (top x)^(ω^a : O) := by rw [← opow_mul,e,top,← opow_mul]
theorem fin_pow {n : ℕ} (hn : 1 < n) {a : O} (ha : a ≠ 0) : ∃ b : O, ω*ω^b = ω^a ∧ (n:O)^(ω^a : O) = ω^(ω^b : O) := by
  obtain ⟨b,rfl⟩ : ∃ b, a = 1+b := ⟨a-1,(Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ha))).symm⟩
  exact ⟨b,by rw [opow_add,opow_one],by rw [opow_add,opow_one,opow_mul,natCast_opow_omega0 hn]⟩

/-! ## Product and power on names -/

/-- `l` names the ordinals of `v`, all powers of ω. -/
def Lst (l : List CutAddr) (v : List O) : Prop := List.Forall₂ (fun i x => Nm i x ∧ ∃ a : O, x = ω^a) l v

theorem beq_comp {α : Type} [Primcodable α] {f : α → ℕ} (hf : Computable f) (n : ℕ) : Computable fun a => f a == n :=
  (Primrec.beq.comp .id (.const n)).to_comp.comp hf

/-- A program splits a name into names of powers. -/
theorem split_program : ∃ S : CutAddr → List CutAddr, Computable S ∧ ∀ i y, Nm i y → ∃ v, Lst (S i) v ∧ v.sum = y := by
  obtain ⟨t,ct,ht⟩ := pow_test
  obtain ⟨s,cs,hs⟩ := sum_program
  obtain ⟨o,ho⟩ := zero_name
  let al : List CutAddr → Bool := fun l => l.foldl (fun b i => b && t i) true
  let su : List CutAddr → CutAddr := fun l => l.foldl (fun b i => s (b,i)) o
  have cal : Computable al := computable_foldl (f:=fun l : List CutAddr => l) (g:=fun _ => true) (h:=fun q => q.2.1 && t q.2.2) .id (.const _)
    (Primrec.and.to_comp.comp (Computable.fst.comp .snd) (ct.comp (Computable.snd.comp .snd)))
  have csu : Computable su := computable_foldl (f:=fun l : List CutAddr => l) (g:=fun _ => o) (h:=fun q => s q.2) .id (.const _) (cs.comp .snd)
  have hal : ∀ l, al l = true ↔ ∀ i ∈ l, t i = true := by
    have g : ∀ (l : List CutAddr) b, l.foldl (fun b i => b && t i) b = true ↔ b = true ∧ ∀ i ∈ l, t i = true := by
      intro l
      induction l with
      | nil => intro b; simp
      | cons a l ih => intro b; rw [List.foldl_cons,ih]; simp [and_assoc]
    intro l; rw [g]; simp
  have hsu : ∀ {l : List CutAddr} {v : List O}, List.Forall₂ (fun i x => Nm i x) l v → Nm (su l) v.sum := by
    have g : ∀ {l : List CutAddr} {v : List O}, List.Forall₂ (fun i x => Nm i x) l v → ∀ (b : CutAddr) (z : O), Nm b z → Nm (l.foldl (fun b i => s (b,i)) b) (z+v.sum) := by
      intro l v h
      induction h with
      | nil => intro b z d; simpa using d
      | cons d _ ih => intro b z e; rw [List.foldl_cons,List.sum_cons,← add_assoc]; exact ih _ _ (hs _ _ _ _ e d)
    intro l v h; simpa using g h o 0 ho
  have cq : Computable fun w : CutAddr × ℕ => (Encodable.decode (α:=List CutAddr) w.2).bind fun l => cond (al l && (ord3 (w.1,su l) == 1)) (some l) none := by
    refine Computable.option_bind (Computable.decode.comp .snd) ?_
    exact Computable.cond (Primrec.and.to_comp.comp (cal.comp .snd) (beq_comp (ord3_computable.comp ((Computable.fst.comp .fst).pair (csu.comp .snd))) 1))
      (Computable.option_some.comp .snd) (Computable.const none)
  have cb : Computable fun i : CutAddr => isName i := by comp
  obtain ⟨S,cS,hS⟩ := total_search (p:=fun i n => (Encodable.decode (α:=List CutAddr) n).bind fun l => cond (al l && (ord3 (i,su l) == 1)) (some l) none)
    cq cb (Computable.const ([] : List CutAddr)) fun i e => by
      obtain ⟨y,d⟩ := isName_iff.mp e
      obtain ⟨l,hl,v,fv,sv⟩ := sum_ex y (low d)
      have e1 := (hal l).mpr fun i hi => (ht i).mpr (hl i hi)
      have e2 := eq_self d (sv ▸ hsu fv)
      exact ⟨Encodable.encode l,by simp only [Encodable.encodek,Option.bind_some,e1,e2]; rfl⟩
  refine ⟨S,cS,fun i y d => ?_⟩
  obtain ⟨n,hn⟩ := hS i (isN d)
  obtain ⟨l,_,e⟩ := Option.bind_eq_some_iff.mp hn
  cases g : al l && (ord3 (i,su l) == 1) with
  | false => rw [g] at e; cases e
  | true =>
    rw [g] at e
    have e := Option.some.inj e
    rw [← e]
    simp only [Bool.and_eq_true,beq_iff_eq] at g
    have a := fun i hi => (ht i).mp ((hal l).mp g.1 i hi)
    have mk : ∀ l : List CutAddr, (∀ i ∈ l, ∃ a : O, Nm i (ω^a)) → ∃ v, Lst l v := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[],.nil⟩
      | cons i l ih =>
        intro h
        obtain ⟨v,hv⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
        obtain ⟨b,hb⟩ := h i List.mem_cons_self
        exact ⟨ω^b::v,.cons ⟨hb,b,rfl⟩ hv⟩
    obtain ⟨v,hv⟩ := mk l a
    exact ⟨v,hv,(eq_of g.2 d (hsu (hv.imp fun _ _ h => h.1))).symm⟩

theorem ne_nil {a : O} (b : Block U (ω^a)) (a0 : a ≠ 0) : U ≠ [] := by
  rintro rfl
  have e := hasRankRaw_unique b.rank BOPath.Above.Product.unit.rank
  rw [← opow_zero ω] at e
  exact a0 ((opow_right_inj one_lt_omega0).mp e)

theorem om_low : (ω:O) < height εF := by
  obtain ⟨U,h,b⟩ := om_block 1
  rw [Nat.cast_one,opow_one] at b
  exact low_block h b

/-- **`NamesC` gives product and power on names.** -/
theorem mul_pow_of_namesC (h : NamesC) : HasNameMulPow := by
  obtain ⟨N,cN,hN⟩ := tape_program h
  obtain ⟨B,cB,hB⟩ := block_program h
  obtain ⟨T,cT,hT⟩ := lead_program
  obtain ⟨S,cS,hS⟩ := split_program
  obtain ⟨s,cs,hs⟩ := sum_program
  obtain ⟨t,ct,ht⟩ := pow_test
  obtain ⟨o,ho⟩ := zero_name
  obtain ⟨w,hw⟩ := ex_name om_low
  obtain ⟨u,hu⟩ := ex_name ((one_lt_omega0).trans om_low)
  have lead {i : CutAddr} {x : O} (d : Nm i x) (x0 : x ≠ 0) : BlkC (B (T i)) ∧ Block (B (T i)) (top x) := hB _ _ (hT i x d x0)
  -- x times a power
  let m1 : CutAddr × CutAddr → CutAddr := fun q => cond (ord3 (o,q.1) == 1) o (cond (ord3 (u,q.2) == 1) q.1 (cond (ord3 (q.1,w) == 0) q.2 (N (product (B (T q.1)) (B q.2)))))
  have cprod : Computable₂ fun U V : Pat => product U V := by comp
  have clay : Computable₂ fun U V : Pat => layer 1 U V := by comp
  have cm1 : Computable m1 :=
    Computable.cond (beq_comp (ord3_computable.comp ((Computable.const o).pair .fst)) 1) (.const o)
      (Computable.cond (beq_comp (ord3_computable.comp ((Computable.const u).pair .snd)) 1) .fst
        (Computable.cond (beq_comp (ord3_computable.comp (Computable.fst.pair (.const w))) 0) .snd
          (cN.comp (cprod.comp (cB.comp (cT.comp .fst)) (cB.comp .snd)))))
  have hm1 : ∀ (i j : CutAddr) (x a : O), Nm i x → Nm j (ω^a) → Nm (m1 (i,j)) (x*ω^a) := by
    intro i j x a di dj
    simp only [m1]
    cases e1 : ord3 (o,i) == 1 with
    | true => rw [cond_true,← eq_of (beq_iff_eq.mp e1) ho di,zero_mul]; exact ho
    | false =>
    have x0 : x ≠ 0 := by rintro rfl; rw [eq_self ho di] at e1; cases e1
    cases e2 : ord3 (u,j) == 1 with
    | true => rw [cond_false,cond_true,← eq_of (beq_iff_eq.mp e2) hu dj,mul_one]; exact di
    | false =>
    have a0 : a ≠ 0 := by rintro rfl; rw [opow_zero] at dj; rw [eq_self hu dj] at e2; cases e2
    cases e3 : ord3 (i,w) == 0 with
    | true =>
      obtain ⟨n,rfl⟩ := lt_omega0.mp (lt_of (beq_iff_eq.mp e3) di hw)
      rw [cond_false,cond_false,cond_true,fin_mul (Nat.pos_of_ne_zero fun h => x0 (by rw [h,Nat.cast_zero])) a0]; exact dj
    | false =>
      obtain ⟨u1,u2⟩ := lead di x0
      obtain ⟨v1,v2⟩ := hB _ _ dj
      rw [cond_false,cond_false,cond_false,mul_top x0 a0]
      exact hN _ _ (.mul u1 v1) (u2.mul v2)
  let mulN : CutAddr × CutAddr → CutAddr := fun q => (S q.2).foldl (fun b d => s (b,m1 (q.1,d))) o
  have cmul : Computable mulN := computable_foldl (f:=fun q : CutAddr × CutAddr => S q.2) (g:=fun _ => o) (h:=fun r => s (r.2.1,m1 (r.1.1,r.2.2)))
    (cS.comp .snd) (.const o) (cs.comp ((Computable.fst.comp .snd).pair (cm1.comp ((Computable.fst.comp .fst).pair (Computable.snd.comp .snd)))))
  have hmul : ∀ (i j : CutAddr) (x y : O), Nm i x → Nm j y → Nm (mulN (i,j)) (x*y) := by
    intro i j x y di dj
    have g : ∀ {l : List CutAddr} {v : List O}, Lst l v → ∀ (b : CutAddr) (z : O), Nm b z → Nm (l.foldl (fun b d => s (b,m1 (i,d))) b) (z+x*v.sum) := by
      intro l v h
      induction h with
      | nil => intro b z d; simpa using d
      | cons d _ ih =>
        obtain ⟨d,a,rfl⟩ := d
        intro b z e
        rw [List.foldl_cons,List.sum_cons,mul_add,← add_assoc]
        exact ih _ _ (hs _ _ _ _ e (hm1 _ _ _ _ di d))
    obtain ⟨v,hv,rfl⟩ := hS j y dj
    simpa using g hv o 0 ho
  -- the power with one factor ω less
  obtain ⟨D,cD,hD⟩ : ∃ D : CutAddr → CutAddr, Computable D ∧ ∀ (j : CutAddr) (a : O), Nm j (ω^a) → a ≠ 0 → ∃ b : O, Nm (D j) (ω^b) ∧ ω*ω^b = ω^a := by
    have cq : Computable fun r : CutAddr × ℕ => (Encodable.decode (α:=CutAddr) r.2).bind fun k => cond (t k && (ord3 (r.1,mulN (w,k)) == 1)) (some k) none := by
      refine Computable.option_bind (Computable.decode.comp .snd) ?_
      exact Computable.cond (Primrec.and.to_comp.comp (ct.comp .snd) (beq_comp (ord3_computable.comp ((Computable.fst.comp .fst).pair (cmul.comp ((Computable.const w).pair .snd)))) 1))
        (Computable.option_some.comp .snd) (Computable.const none)
    have cb : Computable fun j => t j && (ord3 (u,j) == 0) := Primrec.and.to_comp.comp ct (beq_comp (ord3_computable.comp ((Computable.const u).pair .id)) 0)
    have one {a : O} (a0 : a ≠ 0) : (1:O) < ω^a := by
      rw [← opow_zero ω]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr (pos_iff_ne_zero.mpr a0)
    obtain ⟨D,cD,hD⟩ := total_search (p:=fun j n => (Encodable.decode (α:=CutAddr) n).bind fun k => cond (t k && (ord3 (j,mulN (w,k)) == 1)) (some k) none)
      cq cb (Computable.const o) fun j e => by
        simp only [Bool.and_eq_true,beq_iff_eq] at e
        obtain ⟨a,d⟩ := (ht j).mp e.1
        have a0 : a ≠ 0 := by rintro rfl; have := lt_of e.2 hu d; rw [opow_zero] at this; exact lt_irrefl _ this
        obtain ⟨b,hb,_⟩ := fin_pow (n:=2) (by omega) a0
        obtain ⟨k,hk⟩ := ex_name (x:=(ω:O)^b) ((le_mul_right _ omega0_pos).trans_lt (hb ▸ low d))
        have q := hmul _ _ _ _ hw hk
        rw [hb] at q
        exact ⟨Encodable.encode k,by simp only [Encodable.encodek,Option.bind_some,(ht k).mpr ⟨b,hk⟩,eq_self d q]; rfl⟩
    refine ⟨D,cD,fun j a d a0 => ?_⟩
    obtain ⟨n,hn⟩ := hD j (by simp [(ht j).mpr ⟨a,d⟩,ord_lt (one a0) hu d])
    obtain ⟨k,_,e⟩ := Option.bind_eq_some_iff.mp hn
    cases g : t k && (ord3 (j,mulN (w,k)) == 1) with
    | false => rw [g] at e; cases e
    | true =>
      rw [g] at e
      have e := Option.some.inj e
      rw [← e]
      simp only [Bool.and_eq_true,beq_iff_eq] at g
      obtain ⟨b,hb⟩ := (ht k).mp g.1
      exact ⟨b,hb,(eq_of g.2 d (hmul _ _ _ _ hw hb)).symm⟩
  let p1 : CutAddr × CutAddr → CutAddr := fun q => cond (ord3 (o,q.1) == 1) o (cond (ord3 (u,q.1) == 1) u (cond (ord3 (u,q.2) == 1) q.1
    (cond (ord3 (q.1,w) == 0) (N (layer 1 (B w) (B (D q.2)))) (N (layer 1 (B (T q.1)) (B q.2))))))
  have cp1 : Computable p1 :=
    Computable.cond (beq_comp (ord3_computable.comp ((Computable.const o).pair .fst)) 1) (.const o)
      (Computable.cond (beq_comp (ord3_computable.comp ((Computable.const u).pair .fst)) 1) (.const u)
        (Computable.cond (beq_comp (ord3_computable.comp ((Computable.const u).pair .snd)) 1) .fst
          (Computable.cond (beq_comp (ord3_computable.comp (Computable.fst.pair (.const w))) 0)
            (cN.comp (clay.comp (.const (B w)) (cB.comp (cD.comp .snd))))
            (cN.comp (clay.comp (cB.comp (cT.comp .fst)) (cB.comp .snd))))))
  have hw' : Nm w ((ω:O)^(1:O)) := by rwa [opow_one]
  have hp1 : ∀ (i j : CutAddr) (x a : O), Nm i x → Nm j (ω^a) → Nm (p1 (i,j)) (x^(ω^a : O)) := by
    intro i j x a di dj
    simp only [p1]
    cases e1 : ord3 (o,i) == 1 with
    | true => rw [cond_true,← eq_of (beq_iff_eq.mp e1) ho di,zero_opow (opow_pos a omega0_pos).ne']; exact ho
    | false =>
    have x0 : x ≠ 0 := by rintro rfl; rw [eq_self ho di] at e1; cases e1
    cases e4 : ord3 (u,i) == 1 with
    | true => rw [cond_false,cond_true,← eq_of (beq_iff_eq.mp e4) hu di,one_opow]; exact hu
    | false =>
    have x1 : x ≠ 1 := by rintro rfl; rw [eq_self hu di] at e4; cases e4
    cases e2 : ord3 (u,j) == 1 with
    | true => rw [cond_false,cond_false,cond_true,← eq_of (beq_iff_eq.mp e2) hu dj,opow_one]; exact di
    | false =>
    have a0 : a ≠ 0 := by rintro rfl; rw [opow_zero] at dj; rw [eq_self hu dj] at e2; cases e2
    cases e3 : ord3 (i,w) == 0 with
    | true =>
      obtain ⟨n,rfl⟩ := lt_omega0.mp (lt_of (beq_iff_eq.mp e3) di hw)
      have n1 : 1 < n := by
        rcases Nat.lt_or_ge 1 n with h|h
        · exact h
        · interval_cases n
          · exact absurd Nat.cast_zero x0
          · exact absurd Nat.cast_one x1
      obtain ⟨b,hb,eb⟩ := hD j a dj a0
      obtain ⟨c,hc,ec⟩ := fin_pow n1 a0
      have bc : (ω:O)^b = ω^c := mul_left_cancel₀ omega0_ne_zero (eb.trans hc.symm)
      obtain ⟨u1,u2⟩ := hB _ _ hw'
      obtain ⟨v1,v2⟩ := hB _ _ hb
      have z := ne_nil u2 one_ne_zero
      rw [cond_false,cond_false,cond_false,cond_true,ec,← bc]
      have q := u2.opow v2 (List.length_pos_iff.mpr z)
      rw [opow_one] at q
      exact hN _ _ (.pow u1 v1 z) q
    | false =>
      have xw : ω ≤ x := not_lt.mp fun l => by rw [ord_lt l di hw] at e3; cases e3
      obtain ⟨u1,u2⟩ := lead di x0
      obtain ⟨v1,v2⟩ := hB _ _ dj
      have z : B (T i) ≠ [] := ne_nil u2 (by
        have : (1:O) ≤ Ordinal.log ω x := (opow_le_iff_le_log one_lt_omega0 x0).mp (by rwa [opow_one])
        exact (zero_lt_one.trans_le this).ne')
      rw [cond_false,cond_false,cond_false,cond_false,pow_top xw a0]
      exact hN _ _ (.pow u1 v1 z) (u2.opow v2 (List.length_pos_iff.mpr z))
  refine ⟨mulN,fun q => (S q.2).foldl (fun b d => mulN (b,p1 (q.1,d))) u,cmul,
    computable_foldl (f:=fun q : CutAddr × CutAddr => S q.2) (g:=fun _ => u) (h:=fun r => mulN (r.2.1,p1 (r.1.1,r.2.2)))
      (cS.comp .snd) (.const u) (cmul.comp ((Computable.fst.comp .snd).pair (cp1.comp ((Computable.fst.comp .fst).pair (Computable.snd.comp .snd))))),
    hmul,fun i j x y di dj => ?_⟩
  have g : ∀ {l : List CutAddr} {v : List O}, Lst l v → ∀ (b : CutAddr) (z : O), Nm b z → Nm (l.foldl (fun b d => mulN (b,p1 (i,d))) b) (z*x^v.sum) := by
    intro l v h
    induction h with
    | nil => intro b z d; simpa using d
    | cons d _ ih =>
      obtain ⟨d,a,rfl⟩ := d
      intro b z e
      rw [List.foldl_cons,List.sum_cons,opow_add,← mul_assoc]
      exact ih _ _ (hmul _ _ _ _ e (hp1 _ _ _ _ di d))
  obtain ⟨v,hv,rfl⟩ := hS j y dj
  simpa using g hv u 1 hu

/-- **`NamesC` holds exactly if product and power are computable on names.** -/
theorem namesC_iff_mul_pow : NamesC ↔ HasNameMulPow := ⟨mul_pow_of_namesC,namesC_of_mul_pow⟩

/-- Names of the ranks of the tapes over one wide block. -/
def NamesWide : Prop := Names fun P => ∃ U, P = stem ++ U ∧ Wide.WideT U
/-- **`NamesA` is `NamesC` and names for the wide blocks alone.** -/
theorem namesA_iff : NamesA ↔ NamesC ∧ NamesWide :=
  ⟨fun h => ⟨namesA_namesC h,h.mono fun _ ⟨_,e,w⟩ => e ▸ Wide.BlkA.ordA (.leaf (.inr w))⟩,fun h => namesA_of_mul_pow_and_wideT (mul_pow_of_namesC h.1) h.2⟩

end LogicUnity.CrossRepo.RoadCrossRoot.CtoA

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.CtoA.namesC_iff_mul_pow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.CtoA.namesA_iff
