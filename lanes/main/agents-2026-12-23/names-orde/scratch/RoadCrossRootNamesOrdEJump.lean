import LogicUnity.CrossRepo.RoadCrossRootNamesOrdE
import LogicUnity.CrossRepo.RoadCrossRootLimitEntries
import LogicUnity.CrossRepo.GeminiCrossRootEpsLevel
/-!
# CROSS-ROOT: the epsilon steps on names

* **`ordJ_iff`**: `Names OrdJ ↔ NamesC ∧ NextP`. `NextP`: a program computes a name of the next epsilon number above x from a name of x ≥ ω.
* `jump_of_eps`: `NamesC` and `EpsP` give `JumpP`, so `ordE_of_eps`: they give names for `OrdE`. `EpsP`: a program for c ↦ ε_c on names.
* **`next_table`**: from a computable table of blocks for epsilon numbers (`AtomsOk`), a program for the next epsilon number. An answer is right for every name; it answers if the last epsilon number up to x has an entry. No hypothesis on names.
* **`next_known`**: with the table `tabPhiOm`: it answers for all x ≥ ε_0 with no epsilon number in [φ(ω,0), C) as the last one up to x.

`next_known` rests on `GeminiCrossRootEpsLevel` (by Gemini; its statements were read by us, N:integrate-gemini-1); so do the imports of `RoadCrossRootNamesOrdE` where it says so.
* `next_of_table`, `ordJ_of_table`: with a table for the rest, which is a hypothesis, `NextP` and names for `OrdJ` follow.

Nothing is said about blocks for the epsilon numbers in [φ(ω,0), C). `NamesC`, `NextP`, `JumpP`, `EpsP` are open.
-/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.NOrdE
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open LogicUnity.CrossRepo.RoadCrossRoot.More
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith (total_search lead_program ord3 ord3_computable ord3_spec sum_program)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (AtomsOk)
open OutsideFour (lim sp lim_self)
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab (zipTab zipTab_comp zipTab_ok zipTab_left zipTab_right)
open LogicUnity.CrossRepo.RoadCrossRoot.CtoA (low ex_name eq_of eq_self lt_of ord_lt beq_comp mul_pow_of_namesC block_program om_low)
open Alexander313.Carlson (coreBound)
open scoped Ordinal
set_option autoImplicit false
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
local notation "Vph" => GeminiCrossRootFreeBaseVeblen.phiOmega
variable {U V W P : Pat} {x y e : O} {i j : CutAddr} {k n : ℕ}

/-- **The next epsilon number on names.** -/
def NextP : Prop := ∃ g : CutAddr → CutAddr, Computable g ∧ ∀ i x, ω ≤ x → Nm i x → Nm (g i) (ε_ (ix x))
/-- **The epsilon function on names.** -/
def EpsP : Prop := ∃ g : CutAddr → CutAddr, Computable g ∧ ∀ i c, Nm i c → Nm (g i) (ε_ c)

theorem JumpP.next (h : JumpP) : NextP := by
  obtain ⟨g,c,s⟩ := h
  exact ⟨fun i => g (i,0,0),c.comp (Computable.id.pair (Computable.const (0,0))),fun i x o d => by simpa [am_zero] using s i x 0 0 o d⟩
theorem end_ix (h : ω ≤ x) : endHeight x = ε_ (ix x) := by rw [← lim_self h,lim_sp h]

/-! ## The class `OrdJ` -/

def JumpU (U : Pat) (ps : List Pat) : Prop := ∃ V, ps = [V] ∧ decide (V ≠ []) = true ∧ U = Product.advance V
theorem op_jump (h : NextP) : OpOk BN JumpU := by
  obtain ⟨g,c,s⟩ := h
  have ct : Computable fun V : Pat => decide (V ≠ []) := by comp
  have ch : Computable fun V : Pat => Product.advance V := by comp
  refine ok_one (b0:=z0) ct ch c ?_
  rintro V i u ⟨x,b,d⟩
  have ne := of_decide_eq_true u
  have o := Compose.omega_le b (List.length_pos_iff.mpr ne)
  exact ⟨endHeight x,b.jump ne,end_ix o ▸ s i x o d⟩
theorem blkJ_with (h : Entry.BlkJ U) : BlkWith JumpU U := by
  induction h with
  | leaf h => exact .mk (ps:=[]) (.inl (.inl (.inl (.inl ⟨rfl,h⟩)))) fun _ m => by cases m
  | @mul V W _ _ u v => exact .mk (ps:=[V,W]) (.inl (.inl (.inl (.inr ⟨V,W,rfl,rfl⟩)))) (two_mem u v)
  | @pow V W _ _ l u v => exact .mk (ps:=[V,W]) (.inl (.inl (.inr (.inl ⟨V,W,rfl,l,rfl⟩)))) (two_mem u v)
  | @self V _ l u => exact .mk (ps:=[V]) (.inl (.inl (.inr (.inr ⟨V,rfl,l,rfl⟩)))) (one_mem u)
  | @jump V _ l u => exact .mk (ps:=[V]) (.inr ⟨V,rfl,by simpa using l,rfl⟩) (one_mem u)
  | @five U W p s _ w => exact .mk (ps:=[W]) (.inl (.inr ⟨W,rfl,p,s⟩)) (one_mem w)
theorem right_ordJ (h : NamesC) (g : NextP) : Right TN Entry.OrdJ :=
  (names_with h (op_jump g)).mono fun _ k => k.mono fun _ h => h.imp id fun ⟨U,e,b⟩ => ⟨U,e,blkJ_with b⟩

theorem lead_big (o : ω ≤ x) : ω ≤ (ω:O)^Ordinal.log ω x := by
  have := (opow_le_iff_le_log one_lt_omega0 (omega0_pos.trans_le o).ne').mp (show (ω:O)^(1:O) ≤ x by rwa [opow_one])
  simpa using opow_le_opow_right omega0_pos this
theorem ne_nil (b : Block U x) (o : ω ≤ x) : U ≠ [] := by
  rintro rfl
  have := hasRankRaw_unique b.rank BOPath.Above.Product.unit.rank
  exact absurd (one_lt_omega0.trans_le o) (by rw [this]; exact lt_irrefl _)

theorem next_of_names (h : Names Entry.OrdJ) : NextP := by
  have hC : NamesC := h.mono fun _ k => Entry.of_ordB (Wide.OrdA.toB (Wide.OrdC.toA k))
  obtain ⟨f,cf,hf⟩ := h
  obtain ⟨B,cB,hB⟩ := block_program hC
  obtain ⟨L,cL,hL⟩ := lead_program
  obtain ⟨w,hw⟩ := ex_name om_low
  have ctp : Computable fun i : CutAddr => stem++Product.advance (B (L i)) := by
    have h : Computable fun q : Pat => stem++Product.advance q := by comp
    exact h.comp (cB.comp cL)
  let t : CutAddr → Bool := fun q => isName q && !(ord3 (q,w) == 0)
  have ct : Computable t := by
    have a : Computable fun i : CutAddr => isName i := by comp
    exact Primrec.and.to_comp.comp a (Primrec.not.to_comp.comp (beq_comp (ord3_computable.comp (Computable.id.pair (Computable.const w))) 0))
  have key : ∀ i x, ω ≤ x → Nm i x → ∃ j ∈ f (stem++Product.advance (B (L i))), Nm j (ε_ (ix x)) := by
    intro i x o d
    have x0 : x ≠ 0 := (omega0_pos.trans_le o).ne'
    obtain ⟨mU,bU⟩ := hB _ _ (hL i x d x0)
    have o' := lead_big o
    have ne := ne_nil bU o'
    have iU : Entry.BlkJ (B (L i)) := .of (.of (Wide.BlkC.toA mU))
    have b := bU.jump ne
    rw [end_ix o',ix_top o] at b
    have l := Entry.end_low o (low d)
    rw [end_ix o] at l
    exact hf _ _ (Entry.BlkJ.ordJ (.jump iU ne)) b.root.valid b.rank l
  obtain ⟨g,cg,hg⟩ := total_of_partial (cf.comp ctp) ct w fun i e => by
    simp only [t,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at e
    obtain ⟨x,d⟩ := isName_iff.mp e.1
    obtain ⟨j,m,_⟩ := key i x (not_lt.mp fun l => e.2 (ord_lt l d hw)) d
    exact Part.dom_iff_mem.mpr ⟨j,m⟩
  refine ⟨g,cg,fun i x o d => ?_⟩
  obtain ⟨j,m,q⟩ := key i x o d
  have e : t i = true := by
    have : ord3 (i,w) ≠ 0 := fun h => absurd (lt_of h d hw) o.not_gt
    simp [t,isName_iff.mpr ⟨x,d⟩,this]
  rw [Part.mem_unique (hg _ e) m]; exact q
/-- **Names for `OrdJ` are names for `OrdC` and the next epsilon number on names.** -/
theorem ordJ_iff : Names Entry.OrdJ ↔ NamesC ∧ NextP :=
  ⟨fun h => ⟨h.mono fun _ k => Entry.of_ordB (Wide.OrdA.toB (Wide.OrdC.toA k)),next_of_names h⟩,fun h => (right_ordJ h.1 h.2).names⟩

/-! ## From the epsilon function -/

theorem ix_cases (x : O) : ix x = 0 ∨ ∃ c, ix x = c+1 ∧ ε_ c ≤ x := by
  rcases zero_or_succ_or_isSuccLimit (ix x) with h|⟨c,h⟩|h
  · exact .inl h
  · refine .inr ⟨c,h.symm,not_lt.mp fun l => ?_⟩
    exact absurd (lt_iff.mp l) (by rw [← h]; exact (Order.lt_succ c).not_ge)
  · exfalso
    have l := ix_lt x
    obtain ⟨c,q,r⟩ := (isNormal_veblen 1).lt_iff_exists_lt h |>.mp l
    exact absurd (lt_iff.mp r) q.not_ge
theorem ix_of (l : ε_ y ≤ x) (r : x < ε_ (y+1)) : ix x = y+1 :=
  le_antisymm (lt_iff.mp r) (Order.add_one_le_iff.mpr (lt_of_not_ge fun h => absurd (lt_iff.mpr h) l.not_gt))

/-- The index of the next epsilon number, on names. -/
theorem index_program (h : EpsP) : ∃ g : CutAddr → CutAddr, Computable g ∧ ∀ i x, Nm i x → Nm (g i) (ix x) := by
  obtain ⟨E,cE,hE⟩ := h
  obtain ⟨S,cS,hS⟩ := sum_program
  obtain ⟨z,hz⟩ := ex_name (omega0_pos.trans om_low)
  obtain ⟨u,hu⟩ := ex_name (one_lt_omega0.trans om_low)
  let p : CutAddr → ℕ → Option CutAddr := fun i n => cond (ord3 (i,E z) == 0) (some z) ((Encodable.decode (α:=CutAddr) n).bind fun j =>
    cond (isName j && (!(ord3 (i,E j) == 0) && ord3 (i,E (S (j,u))) == 0)) (some (S (j,u))) none)
  have cp : Computable fun q : CutAddr × ℕ => p q.1 q.2 := by
    have c1 : Computable fun q : (CutAddr × ℕ) × CutAddr => S (q.2,u) := cS.comp (Computable.snd.pair (Computable.const u))
    have a : Computable fun i : CutAddr => isName i := by comp
    have i1 : Computable fun q : (CutAddr × ℕ) × CutAddr => q.1.1 := Computable.fst.comp .fst
    exact Computable.cond (beq_comp (ord3_computable.comp (Computable.fst.pair (Computable.const _))) 0) (Computable.const _)
      (Computable.option_bind (Computable.decode.comp .snd) (Computable.cond (Primrec.and.to_comp.comp (a.comp .snd) (Primrec.and.to_comp.comp
        (Primrec.not.to_comp.comp (beq_comp (ord3_computable.comp (i1.pair (cE.comp .snd))) 0)) (beq_comp (ord3_computable.comp (i1.pair (cE.comp c1))) 0)))
        (Computable.option_some.comp c1) (Computable.const none)).to₂)
  have ci : Computable fun i : CutAddr => isName i := by comp
  have right : ∀ i x n r, Nm i x → p i n = some r → Nm r (ix x) := by
    intro i x n r d e
    dsimp only [p] at e
    cases q : ord3 (i,E z) == 0 with
    | true =>
      rw [q] at e; cases e
      have := lt_of (beq_iff_eq.mp q) d (hE _ _ hz)
      rwa [nonpos_iff_eq_zero.mp (lt_iff.mp this)]
    | false =>
      rw [q] at e
      obtain ⟨j,_,e⟩ := Option.bind_eq_some_iff.mp e
      cases v : isName j && (!(ord3 (i,E j) == 0) && ord3 (i,E (S (j,u))) == 0) with
      | false => rw [v] at e; cases e
      | true =>
        rw [v] at e; cases e
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at v
        obtain ⟨c,dc⟩ := isName_iff.mp v.1
        have ds := hS _ _ _ _ dc hu
        rw [ix_of (not_lt.mp fun l => v.2.1 (ord_lt l d (hE _ _ dc))) (lt_of v.2.2 d (hE _ _ ds))]
        exact ds
  obtain ⟨g,cg,hg⟩ := total_search cp ci (d:=fun i => i) .id fun i e => by
    obtain ⟨x,d⟩ := isName_iff.mp e
    dsimp only [p]
    cases q : ord3 (i,E z) == 0 with
    | true => exact ⟨0,rfl⟩
    | false =>
      rcases ix_cases x with h|⟨c,h,l⟩
      · have : x < ε_ 0 := lt_iff.mpr h.le
        rw [ord_lt this d (hE _ _ hz)] at q; cases q
      · obtain ⟨j,dj⟩ := ex_name (((isNormal_veblen 1).strictMono.le_apply.trans l).trans_lt (low d))
        have ds := hS _ _ _ _ dj hu
        refine ⟨Encodable.encode j,?_⟩
        have a : ord3 (i,E j) ≠ 0 := fun k => absurd (lt_of k d (hE _ _ dj)) l.not_gt
        have b : ord3 (i,E (S (j,u))) = 0 := ord_lt (h ▸ ix_lt x) d (hE _ _ ds)
        have v : (isName j && (!(ord3 (i,E j) == 0) && ord3 (i,E (S (j,u))) == 0)) = true := by
          rw [isName_iff.mpr ⟨c,dj⟩,beq_eq_false_iff_ne.mpr a,beq_iff_eq.mpr b]; rfl
        rw [Encodable.encodek]
        change (cond (isName j && (!(ord3 (i,E j) == 0) && ord3 (i,E (S (j,u))) == 0)) (some (S (j,u))) none).isSome = true
        rw [v]; rfl
  refine ⟨g,cg,fun i x d => ?_⟩
  obtain ⟨n,e⟩ := hg i (isName_iff.mpr ⟨x,d⟩)
  exact right i x n _ d e

/-- A name of `am k n`. -/
theorem am_program (h : NamesC) : ∃ g : ℕ × ℕ → CutAddr, Computable g ∧ ∀ k n, Nm (g (k,n)) (am k n) := by
  obtain ⟨m,p,cm,cp,hm,hp⟩ := mul_pow_of_namesC h
  obtain ⟨S,cS,hS⟩ := sum_program
  obtain ⟨z,hz⟩ := ex_name (omega0_pos.trans om_low)
  obtain ⟨u,hu⟩ := ex_name (one_lt_omega0.trans om_low)
  obtain ⟨w,hw⟩ := ex_name om_low
  have cn : Computable fun n : ℕ => (fun i => S (i,u))^[n] z :=
    (iterate_comp (cS.comp (Computable.id.pair (Computable.const u)))).comp ((Computable.const z).pair .id)
  have hn : ∀ n : ℕ, Nm ((fun i => S (i,u))^[n] z) (n:O) := fun n => by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [Function.iterate_succ_apply',Nat.cast_succ]; exact hS _ _ _ _ ih hu
  refine ⟨fun q => cond (q.1+q.2 == 0) z (p (w,S (m (w,(fun i => S (i,u))^[q.1] z),(fun i => S (i,u))^[q.2] z))),
    Computable.cond (beq_comp (Primrec.nat_add.to_comp.comp .fst .snd) 0) (Computable.const z)
      (cp.comp ((Computable.const w).pair (cS.comp ((cm.comp ((Computable.const w).pair (cn.comp .fst))).pair (cn.comp .snd))))),fun k n => ?_⟩
  unfold am
  dsimp only
  by_cases q : k = 0 ∧ n = 0
  · rw [if_pos q,q.1,q.2]; exact hz
  · rw [if_neg q,show (k+n == 0) = false from beq_eq_false_iff_ne.mpr (by omega)]
    exact hp _ _ _ _ hw (hS _ _ _ _ (hm _ _ _ _ hw (hn k)) (hn n))

/-- **The epsilon function on names gives all epsilon steps.** -/
theorem jump_of_eps (h : NamesC) (g : EpsP) : JumpP := by
  obtain ⟨I,cI,hI⟩ := index_program g
  obtain ⟨A,cA,hA⟩ := am_program h
  obtain ⟨S,cS,hS⟩ := sum_program
  obtain ⟨E,cE,hE⟩ := g
  exact ⟨fun q => E (S (I q.1,A q.2)),cE.comp (cS.comp ((cI.comp .fst).pair (cA.comp .snd))),fun i x k n _ d => hE _ _ (hS _ _ _ _ (hI i x d) (hA k n))⟩
theorem ordE_of_eps (h : NamesC) (g : EpsP) : Names OutsideFour.OrdE := ordE_iff.mpr ⟨h,jump_of_eps h g⟩

/-! ## From a table of blocks -/

/-- **The next epsilon number from a table.** An answer is always right; there is one if some entry has the last epsilon number up to x as its rank. -/
theorem next_table {A : ℕ → Pat} (c : Computable A) (ok : AtomsOk epsStep A) : ∃ g : CutAddr →. CutAddr, Partrec g ∧
    (∀ i x j, Nm i x → j ∈ g i → Nm j (ε_ (ix x))) ∧ ∀ i x n a, Nm i x → Block (A n) (ε_ a) → ε_ a ≤ x → x < ε_ (a+1) → (g i).Dom := by
  obtain ⟨N,cN,sN,tN⟩ : ∃ N : ℕ × Pat → Option CutAddr, Computable N ∧ (∀ m P x j, N (m,P) = some j → HasRankRaw P x → Nm j x) ∧
      ∀ P, OrdK P → ∃ M, ∀ m, M ≤ m → ∃ j, N (m,P) = some j :=
    ⟨fun q => nameCl tabS q.1 q.2,nameCl_computable,fun m P x j e r => by
      obtain ⟨_,y,s,d⟩ := nameCl_sound tabS_ok e
      exact hasRankRaw_unique s r ▸ d,fun P k => (nameCl_halts tabS_ok k.named).imp fun M h m l => Option.isSome_iff_exists.mp (h m l)⟩
  obtain ⟨G,cG,hG⟩ : ∃ G : ℕ → Option CutAddr, Computable G ∧ ∀ s, G s = N (s.unpair.2,stem++A s.unpair.1) := by
    have t1 : Computable fun U : Pat => stem++U := by comp
    have s1 : Computable fun s : ℕ => s.unpair.1 := (Primrec.fst.comp Primrec.unpair).to_comp
    have s2 : Computable fun s : ℕ => s.unpair.2 := (Primrec.snd.comp Primrec.unpair).to_comp
    have h : Computable fun s : ℕ => (s.unpair.2,stem++A s.unpair.1) := s2.pair (t1.comp (c.comp s1))
    exact ⟨_,cN.comp h,fun _ => rfl⟩
  obtain ⟨G',cG',hG'⟩ : ∃ G : ℕ → Option CutAddr, Computable G ∧ ∀ s, G s = N (s.unpair.2,stem++Product.advance (A s.unpair.1)) := by
    have t1 : Computable fun U : Pat => stem++Product.advance U := by comp
    have s1 : Computable fun s : ℕ => s.unpair.1 := (Primrec.fst.comp Primrec.unpair).to_comp
    have s2 : Computable fun s : ℕ => s.unpair.2 := (Primrec.snd.comp Primrec.unpair).to_comp
    have h : Computable fun s : ℕ => (s.unpair.2,stem++Product.advance (A s.unpair.1)) := s2.pair (t1.comp (c.comp s1))
    exact ⟨_,cN.comp h,fun _ => rfl⟩
  let p : ℕ → CutAddr → Option CutAddr := fun s i => (G s).bind fun u => (G' s).bind fun v => cond (!(ord3 (i,u) == 0) && ord3 (i,v) == 0) (some v) none
  have cp : Computable₂ p := by
    have i1 : Computable fun q : ((ℕ × CutAddr) × CutAddr) × CutAddr => q.1.1.2 := Computable.snd.comp (Computable.fst.comp .fst)
    have i2 : Computable fun q : ((ℕ × CutAddr) × CutAddr) × CutAddr => q.1.2 := Computable.snd.comp .fst
    have g' : Computable fun q : (ℕ × CutAddr) × CutAddr => G' q.1.1 := cG'.comp (Computable.fst.comp .fst)
    have last : Computable fun q : ((ℕ × CutAddr) × CutAddr) × CutAddr => cond (!(ord3 (q.1.1.2,q.1.2) == 0) && ord3 (q.1.1.2,q.2) == 0) (some q.2) none :=
      Computable.cond (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp (beq_comp (ord3_computable.comp (i1.pair i2)) 0))
        (beq_comp (ord3_computable.comp (i1.pair .snd)) 0)) (Computable.option_some.comp .snd) (Computable.const none)
    have mid : Computable fun q : (ℕ × CutAddr) × CutAddr => (G' q.1.1).bind fun v => cond (!(ord3 (q.1.2,q.2) == 0) && ord3 (q.1.2,v) == 0) (some v) none :=
      Computable.option_bind g' last.to₂
    exact Computable.option_bind (cG.comp .fst) mid.to₂
  have facts : ∀ n, ∃ a, Block (A n) (ε_ a) ∧ Block (Product.advance (A n)) (ε_ (a+1)) ∧ OrdK (stem++Product.advance (A n)) ∧ OrdK (stem++A n) := fun n => by
    obtain ⟨a,t,b,r⟩ := ok n
    have b' := b.next
    obtain ⟨_,b1,r1⟩ := Block.prefix (D:=A n++[stub (slot (A n))]) b'
    obtain ⟨_,_,r2⟩ := Block.prefix (D:=A n) b1
    exact ⟨a,b,b',.path r,.path ((r.trans r1).trans r2)⟩
  refine ⟨Open.run p,run_partrec cp,fun i x j d m => ?_,fun i x n a d b l r => ?_⟩
  · obtain ⟨s,e⟩ := Nat.rfindOpt_spec m
    obtain ⟨a,b,b',_,_⟩ := facts s.unpair.1
    obtain ⟨u,hu,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨v,hv,e⟩ := Option.bind_eq_some_iff.mp e
    rw [hG] at hu; rw [hG'] at hv
    cases w : !(ord3 (i,u) == 0) && ord3 (i,v) == 0 with
    | false => rw [w] at e; cases e
    | true =>
      rw [w] at e; cases e
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at w
      have du := sN _ _ _ _ hu b.rank
      have dv := sN _ _ _ _ hv b'.rank
      rw [ix_of (not_lt.mp fun l => w.1 (ord_lt l d du)) (lt_of w.2 d dv)]; exact dv
  · obtain ⟨a',b1,b2,k2,k1⟩ := facts n
    have q : a' = a := (isNormal_veblen 1).strictMono.injective (hasRankRaw_unique b1.rank b.rank)
    subst q
    obtain ⟨N1,h1⟩ := tN _ k1
    obtain ⟨N2,h2⟩ := tN _ k2
    obtain ⟨u,hu⟩ := h1 (max N1 N2) (le_max_left _ _)
    obtain ⟨v,hv⟩ := h2 (max N1 N2) (le_max_right _ _)
    have du := sN (max N1 N2) _ _ _ hu b1.rank
    have dv := sN (max N1 N2) _ _ _ hv b2.rank
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair n (max N1 N2),v,?_⟩
    have e1 : ord3 (i,u) ≠ 0 := fun k => absurd (lt_of k d du) l.not_gt
    have e2 : ord3 (i,v) = 0 := ord_lt r d dv
    change p (Nat.pair n (max N1 N2)) i = some v
    dsimp only [p]
    rw [hG,hG',Nat.unpair_pair]
    dsimp only
    rw [hu,Option.bind_some,hv,Option.bind_some]
    have w : (!(ord3 (i,u) == 0) && ord3 (i,v) == 0) = true := by rw [beq_eq_false_iff_ne.mpr e1,beq_iff_eq.mpr e2]; rfl
    rw [w]; rfl

/-- **The next epsilon number on names, known part**: no hypothesis; no answer is wrong; it answers for all x whose last epsilon number up to x is below φ(ω,0) or from C on. -/
theorem next_known : ∃ g : CutAddr →. CutAddr, Partrec g ∧ (∀ i x j, Nm i x → j ∈ g i → Nm j (ε_ (ix x))) ∧
    ∀ i x a, Nm i x → ε_ a ≤ x → x < ε_ (a+1) → (ε_ a < Vph ∨ coreBound ≤ ε_ a) → (g i).Dom := by
  obtain ⟨c,ok,all⟩ := GeminiCrossRootEpsLevel.tabPhiOm_spec
  obtain ⟨g,cg,s,t⟩ := next_table c ok
  refine ⟨g,cg,s,fun i x a d l r h => ?_⟩
  obtain ⟨n,b⟩ := all a (l.trans_lt (low d)) h
  exact t i x n a d b l r

/-- **One table is enough for all three**: a computable table for the epsilon numbers in [φ(ω,0), C) would give `NextP`, and with it `NamesC` and names for `OrdJ`. This is a hypothesis; no such table is known here. -/
theorem next_of_table (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧ ∀ a, Vph ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : NextP := by
  obtain ⟨B,cB,okB,allB⟩ := h
  obtain ⟨cT,okT,allT⟩ := GeminiCrossRootEpsLevel.tabPhiOm_spec
  obtain ⟨g1,c1,s1,t1⟩ := next_table (zipTab_comp cT cB) (zipTab_ok okT okB)
  obtain ⟨z,hz⟩ := ex_name (Wide.height_index (omega0_pos.trans om_low))
  have ci : Computable fun i : CutAddr => isName i := by comp
  have ce : Computable fun i : CutAddr => ord3 (i,z) == 0 := beq_comp (ord3_computable.comp (Computable.id.pair (Computable.const z))) 0
  obtain ⟨g,cg,hg⟩ := total_of_partial (t:=fun i => isName i && !(ord3 (i,z) == 0)) c1 (Primrec.and.to_comp.comp ci (Primrec.not.to_comp.comp ce)) z fun i e => by
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at e
    obtain ⟨x,d⟩ := isName_iff.mp e.1
    rcases ix_cases x with h|⟨c,h,l⟩
    · exact absurd (ord_lt (lt_iff.mpr h.le) d hz) e.2
    · have all : ∃ n, Block (zipTab GeminiCrossRootEpsLevel.tabPhiOm B n) (ε_ c) := by
        by_cases q : ε_ c < Vph ∨ coreBound ≤ ε_ c
        · obtain ⟨n,b⟩ := allT c (l.trans_lt (low d)) q
          exact ⟨2*n,by rw [zipTab_left]; exact b⟩
        · rw [not_or,not_lt,not_le] at q
          obtain ⟨n,b⟩ := allB c q.1 q.2
          exact ⟨2*n+1,by rw [zipTab_right]; exact b⟩
      obtain ⟨n,b⟩ := all
      exact t1 i x n c d b l (h ▸ ix_lt x)
  refine ⟨fun i => cond (ord3 (i,z) == 0) z (g i),Computable.cond ce (Computable.const z) cg,fun i x _ d => ?_⟩
  dsimp only
  cases q : ord3 (i,z) == 0 with
  | true =>
    have := lt_iff.mp (lt_of (beq_iff_eq.mp q) d hz)
    rw [nonpos_iff_eq_zero.mp this]; exact hz
  | false => exact s1 i x _ d (hg i (by simp [isName_iff.mpr ⟨x,d⟩,q]))
theorem ordJ_of_table (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧ ∀ a, Vph ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : Names Entry.OrdJ :=
  ordJ_iff.mpr ⟨GeminiCrossRootEpsLevel.namesC_of_phiOm_gap h,next_of_table h⟩
end LogicUnity.CrossRepo.RoadCrossRoot.NOrdE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.ordJ_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.ordE_of_eps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.next_known
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.NOrdE.ordJ_of_table
