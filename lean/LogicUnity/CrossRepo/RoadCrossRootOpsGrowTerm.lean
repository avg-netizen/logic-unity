import LogicUnity.CrossRepo.RoadCrossRootOpsGrowMulti
import LogicUnity.CrossRepo.RoadCrossRootOpsGrowFast

/-!
# CROSS-ROOT: normal terms as multisets of exponents, and the cells of the exponents

* `expL t`: the exponents of `t` in decreasing order. **`terms_bag`**: the terms below `ω^c` are the multisets of exponents below `c`; so a count by a sum over the exponents is `bagN`.
* `aT t`: the rows of the literal block of `ω^t`; `LT e`: the rows of the block of `ω^(ω^e)`. `aT_cons`, `rowsT_cons`: `aT (ω^e+r) = LT e+aT r`, `rowsT (ω^e+r) = 1+aT e+rowsT r`.
* A cell `c = (g,n)` has the least exponent `pos c` and the end `pos c+ω^(pos c)`. `cell_ex`, `cell_uniq`: every exponent lies in one cell. **`LT_cell`**: `LT (pos c+s) = cW c+aT s`.
* **`cell_count`**: in the cell `c` there are as many exponents with `LT e = j` as there are terms `s < ω^(pos c)` with `cW c+aT s = j`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Tm Bags
variable {c x y : O} {t e r s : Tm} {n k j d K : ℕ} {v : Tm → ℕ}

/-! ## The exponents -/

/-- The exponents, largest first. -/
def expL : Tm → List Tm
  | .z => []
  | .pw e r => e::expL r
  | .ep f r => .ep f .z::expL r
theorem expL_cons (e r : Tm) : expL (Tm.cons e r) = e::expL r := by unfold Tm.cons; split <;> rfl
/-- The normal terms below `x`. -/
def BelowT (x : O) : Set Tm := {t | Nf t ∧ val t < x}

theorem cons_form (h : Nf t) : t = .z ∨ ∃ e r, t = Tm.cons e r ∧ Nf e ∧ Nf r ∧ val r < ω^(val e+1) := by
  cases t with
  | z => exact .inl rfl
  | pw e r =>
    refine .inr ⟨e,r,?_,h.1,h.2.1,h.2.2.1⟩
    unfold Tm.cons; split
    · exact absurd (by simp [val]) h.2.2.2
    · rfl
  | ep f r => exact .inr ⟨.ep f .z,r,rfl,nf_atom f,h.1,by rw [show val (.ep f .z) = ε_ f.repr from add_zero _]; exact h.2⟩

/-- Induction over normal terms. -/
theorem term_ind {p : ∀ t, Nf t → Prop} (z : p .z trivial) (c : ∀ e r (_ : Nf e) (nr : Nf r) (_ : val r < ω^(val e+1)) (h : Nf (Tm.cons e r)), p r nr → p (Tm.cons e r) h) : ∀ t (h : Nf t), p t h
  | .z, _ => z
  | .pw e r, h => by
    rcases cons_form h with q|⟨e',r',q,a,b,l⟩
    · cases q
    have := congrArg expL q
    rw [expL_cons] at this
    have : e' = e := (List.cons.inj this).1.symm
    subst this
    have : r' = r := by
      unfold Tm.cons at q; split at q
      · cases q
        try rfl
      · cases q
        try rfl
    subst this
    have u : ∀ t (k : Nf t), t = Tm.cons e' r' → p t k := by rintro t k rfl; exact c _ _ a b l k (term_ind z c r' b)
    exact u _ h q
  | .ep f r, h => c (.ep f .z) r (nf_atom f) h.1 (by rw [show val (.ep f .z) = ε_ f.repr from add_zero _]; exact h.2) h (term_ind z c r h.1)

theorem expL_lt (h : Nf t) : val t < ω^c ↔ ∀ e ∈ expL t, val e < c := by
  induction t, h using term_ind with
  | z => simpa [expL,val] using opow_pos _ omega0_pos
  | c e r ne nr l _ ih =>
    rw [expL_cons]
    simp only [List.mem_cons,forall_eq_or_imp]
    constructor
    · intro q
      exact ⟨(opow_lt_opow_iff_right one_lt_omega0).mp ((head_le r).trans_lt q),ih.mp (lt_of_le_of_lt (by rw [val_cons]; exact le_add_self) q)⟩
    · rintro ⟨a,_⟩
      exact (head_lt l).trans_le (opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr a))
theorem expL_nf (h : Nf t) : ∀ e ∈ expL t, Nf e := by
  induction t, h using term_ind with
  | z => simp [expL]
  | c e r ne nr l _ ih => rw [expL_cons]; simpa using ⟨ne,ih⟩
theorem expL_sorted (h : Nf t) : (expL t).Pairwise fun a b => val b ≤ val a := by
  induction t, h using term_ind with
  | z => exact List.Pairwise.nil
  | c e r ne nr l _ ih =>
    rw [expL_cons,List.pairwise_cons]
    exact ⟨fun b m => Order.lt_add_one_iff.mp ((expL_lt nr).mp l b m),ih⟩
theorem expL_inj (h : Nf t) : ∀ {s}, Nf s → expL t = expL s → t = s := by
  induction t, h using term_ind with
  | z =>
    intro s hs e
    rcases cons_form hs with rfl|⟨_,_,rfl,_⟩
    · rfl
    · rw [expL_cons] at e; cases e
  | c e r ne nr l _ ih =>
    intro s hs q
    rcases cons_form hs with rfl|⟨e',r',rfl,_,b,_⟩
    · rw [expL_cons] at q; cases q
    · rw [expL_cons,expL_cons] at q
      have q2 := (List.cons.inj q).2
      obtain rfl := (List.cons.inj q).1
      rw [ih b q2]
theorem expL_onto : ∀ {l : List Tm}, (∀ e ∈ l, Nf e) → l.Pairwise (fun a b => val b ≤ val a) → ∃ t, Nf t ∧ expL t = l
  | [], _, _ => ⟨.z,trivial,rfl⟩
  | e::l, a, b => by
    obtain ⟨p,q⟩ := List.pairwise_cons.mp b
    obtain ⟨t,n,x⟩ := expL_onto (fun e m => a e (List.mem_cons_of_mem _ m)) q
    exact ⟨Tm.cons e t,nf_cons (a e List.mem_cons_self) n ((expL_lt n).mpr fun b m => Order.lt_add_one_iff.mpr (p b (x ▸ m))),by rw [expL_cons,x]⟩

/-- **Terms below `ω^c` and multisets of exponents below `c`.** -/
theorem terms_bag (v : Tm → ℕ) (c : O) (n : ℕ) : {t | t ∈ BelowT (ω^c) ∧ ((expL t).map v).sum = n}.ncard = bagN (BelowT c) v n := by
  classical
  refine Set.ncard_congr (fun t _ => (expL t : Multiset Tm)) ?_ ?_ ?_
  · rintro t ⟨⟨h,l⟩,e⟩
    exact ⟨fun x m => ⟨expL_nf h x m,(expL_lt h).mp l x m⟩,by simpa using e⟩
  · rintro t s ⟨⟨h,_⟩,_⟩ ⟨⟨k,_⟩,_⟩ q
    refine expL_inj h k ((Multiset.coe_eq_coe.mp q).eq_of_pairwise (fun a b m n p q => ?_) (expL_sorted h) (expL_sorted k))
    exact val_inj (expL_nf h a m) (expL_nf k b n) (le_antisymm q p)
  · rintro m ⟨a,b⟩
    haveI : Std.Total (fun a b : Tm => val b ≤ val a) := ⟨fun a b => le_total _ _⟩
    haveI : IsTrans Tm (fun a b : Tm => val b ≤ val a) := ⟨fun a b c x y => y.trans x⟩
    have P := List.perm_insertionSort (fun a b : Tm => val b ≤ val a) m.toList
    have q : ((List.insertionSort (fun a b : Tm => val b ≤ val a) m.toList : List Tm) : Multiset Tm) = m := by
      rw [Multiset.coe_eq_coe.mpr P,Multiset.coe_toList]
    obtain ⟨t,h,e⟩ := expL_onto (l:=List.insertionSort (fun a b : Tm => val b ≤ val a) m.toList) (fun e he => (a e (by rw [← q]; exact he)).1) (List.pairwise_insertionSort _ _)
    refine ⟨t,⟨⟨h,(expL_lt h).mpr fun x hx => (a x (by rw [← q,← e]; exact hx)).2⟩,?_⟩,by rw [e,q]⟩
    rw [← b,← q,← e]; simp

/-! ## Rows -/

/-- The rows of the literal block of `ω^t`. -/
def aT (t : Tm) : ℕ := (pTape t).length
/-- The rows of the literal block of `ω^(ω^e)`. -/
def LT (e : Tm) : ℕ := (sT e).length

theorem aT_cons (h : Nf (Tm.cons e r)) (he : Nf e) : aT (Tm.cons e r) = LT e+aT r := by
  rw [aT,pTape_cons h he]; simp only [product,liftAt,List.length_append,List.length_map]; rfl
theorem aT_sum (h : Nf t) : ((expL t).map LT).sum = aT t := by
  induction t, h using term_ind with
  | z => rfl
  | c e r ne nr l h ih => rw [expL_cons,List.map_cons,List.sum_cons,ih,aT_cons h ne]
theorem rowsT_sum (h : Nf t) : 2+((expL t).map fun e => 1+aT e).sum = rowsT t := by
  induction t, h using term_ind with
  | z => rfl
  | c e r ne nr l h ih => rw [expL_cons,List.map_cons,List.sum_cons,rowsT_cons,← ih,aT]; omega

/-- Finitely many terms below the limit have a block with `n` rows. -/
theorem aT_fin (n : ℕ) : {t | t ∈ BelowT powerLimit ∧ aT t = n}.Finite := by
  have key : ∀ t : {t // t ∈ BelowT powerLimit ∧ aT t = n}, ∃ u : CNam, u.ord = ω^val t.1 ∧ CNam.rowsC u = n+3 := by
    rintro ⟨t,⟨h,l⟩,e⟩
    have l' : (ω:O)^val t < powerLimit := ((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans_eq (eps_fix _)
    obtain ⟨a,b⟩ := pow_spec h
    have low : (ω:O)^val t < height εF := by
      obtain ⟨P,r,p,_⟩ := sumT_room epsilon_jump 0 a (by rw [b]; exact l')
      have w := r.trans (reach_pre ((rootAt epsilon_jump 0).1.reached r) p (by simp [sumT,base]))
      obtain ⟨u,hu⟩ := name_of_cone w
      rw [← b,← hasRankRaw_unique hu (sumT_rank a (by rw [b]; exact l'))]; exact u.ord_lt
    obtain ⟨u,q⟩ := CNam.ord_onto low
    refine ⟨u,q,?_⟩
    rw [CNam.rowsC_term a (by rw [b]; exact l') (q.trans b.symm),Tm.pow,rowsT_cons,← aT,e]
    show 2+1+n = n+3; omega
  choose f h1 h2 using key
  have inj : Function.Injective f := fun a b q => by
    have := congrArg CNam.ord q
    rw [h1,h1] at this
    exact Subtype.ext (val_inj a.2.1.1 b.2.1.1 ((opow_right_inj one_lt_omega0).mp this))
  haveI : Finite {u : CNam | CNam.rowsC u = n+3} := (CNam.names_eq_fin (n+3)).to_subtype
  haveI := Finite.of_injective (fun a => (⟨f a,h2 a⟩ : {u : CNam | CNam.rowsC u = n+3})) fun a b q => inj (congrArg Subtype.val q)
  exact Set.finite_coe_iff.mp this

theorem LT_pow (h : Nf e) : aT (Tm.pow e) = LT e := by rw [Tm.pow,aT_cons (pow_spec h).1 h]; rfl
theorem LT_pos (e : Tm) : 1 ≤ LT e := by
  have := tow_pos (top e) (findN (top e) e (sz e) 0)
  unfold LT sT
  simp only [Product.layer,List.length_append]; omega
theorem LT_fine (l : c ≤ powerLimit) : Bags.Fine (BelowT c) LT := by
  refine ⟨fun e _ => LT_pos e,fun d => ?_⟩
  refine Set.Finite.of_finite_image (f:=Tm.pow) ((aT_fin d).subset ?_) ?_
  · rintro _ ⟨e,⟨⟨h,q⟩,rfl⟩,rfl⟩
    refine ⟨⟨(pow_spec h).1,?_⟩,LT_pow h⟩
    rw [(pow_spec h).2]; exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (q.trans_le l)).trans_eq (eps_fix _)
  · rintro a ⟨⟨h,_⟩,_⟩ b ⟨⟨k,_⟩,_⟩ q
    have := congrArg val q
    rw [(pow_spec h).2,(pow_spec k).2] at this
    exact val_inj h k ((opow_right_inj one_lt_omega0).mp this)
theorem aT_fine (l : c ≤ powerLimit) : Bags.Fine (BelowT c) fun e => 1+aT e :=
  ⟨fun e _ => by omega,fun d => (aT_fin (d-1)).subset fun e h => ⟨⟨h.1.1,h.1.2.trans_le l⟩,by have := h.2; omega⟩⟩

/-! ## Cells -/

/-- An epsilon number or none, and a height above it. -/
abbrev Cell := Option NONote × ℕ
noncomputable def pos (c : Cell) : O := val (eT c.1 c.2)
/-- The rows of the block of the cell. -/
def cW (c : Cell) : ℕ := (tow c.1 c.2).length
theorem cW_eq (g : Option NONote) : ∀ n, cW (g,n) = (bot g).length+n
  | 0 => rfl
  | n+1 => by
    have := cW_eq g n
    unfold cW at *
    rw [tow,Calc.ready,List.length_append]; dsimp only at *; rw [this]; rfl
theorem pos_next (c : Cell) : val (eT c.1 (c.2+1)) = pos c+ω^pos c := by rw [eT_next,← (eT_spec _ _).2]; rfl
/-- The exponent lies in the cell. -/
def InCell (c : Cell) (e : Tm) : Prop := pos c ≤ val e ∧ val e < pos c+ω^pos c
theorem inCell_iff (c : Cell) : InCell c e ↔ Loc c.1 c.2 e := by rw [InCell,← pos_next]; rfl
theorem cell_ex (h : Nf e) : ∃ c, InCell c e := ⟨(top e,findN (top e) e (sz e) 0),(inCell_iff _).mpr (loc_find h)⟩
theorem cell_uniq (h : Nf e) {a b : Cell} (p : InCell a e) (q : InCell b e) : a = b := by
  have p := (inCell_iff a).mp p
  have q := (inCell_iff b).mp q
  obtain ⟨g,n⟩ := a
  obtain ⟨g',m⟩ := b
  obtain rfl : g = g' := p.zone.unique q.zone
  obtain rfl : n = m := p.unique q
  rfl
theorem cell_self (c : Cell) : InCell c (eT c.1 c.2) := ⟨le_rfl,lt_add_of_pos_right _ (opow_pos _ omega0_pos)⟩
theorem cW_pos (c : Cell) : 1 ≤ cW c := tow_pos _ _

/-- **The rows of an exponent in a cell.** -/
theorem LT_cell {c : Cell} (h : Nf e) (k : Nf s) (v : val e = pos c+val s) (l : val s < ω^pos c) : LT e = cW c+aT s := by
  have : Loc c.1 c.2 e := (inCell_iff c).mp ⟨v ▸ le_self_add,by rw [v]; exact (add_lt_add_iff_left _).mpr l⟩
  rw [LT,sT_eq h k this v]
  simp only [Product.layer,List.length_append,relabel_len]; rfl
theorem LT_ge {c : Cell} (h : Nf e) (i : InCell c e) : cW c ≤ LT e := by
  obtain ⟨a,b⟩ := sub_spec h (eT_spec c.1 c.2).1 i.1
  have b' : val e = pos c+val (sub e (eT c.1 c.2)) := b.symm
  rw [LT_cell h a b' ((add_lt_add_iff_left _).mp (b' ▸ i.2))]; exact Nat.le_add_right _ _

/-- **Counting in a cell.** -/
theorem cell_count (c : Cell) (j : ℕ) : {e | Nf e ∧ InCell c e ∧ LT e = j}.ncard = {s | s ∈ BelowT (ω^pos c) ∧ cW c+aT s = j}.ncard := by
  refine Set.ncard_congr (fun e _ => sub e (eT c.1 c.2)) ?_ ?_ ?_
  · rintro e ⟨h,i,l⟩
    obtain ⟨a,b⟩ := sub_spec h (eT_spec c.1 c.2).1 i.1
    have b' : val e = pos c+val (sub e (eT c.1 c.2)) := b.symm
    have q := (add_lt_add_iff_left _).mp (b' ▸ i.2)
    exact ⟨⟨a,q⟩,by rw [← LT_cell h a b' q,l]⟩
  · rintro e e' ⟨h,i,_⟩ ⟨h',i',_⟩ q
    have b := (sub_spec h (eT_spec c.1 c.2).1 i.1).2
    have b' := (sub_spec h' (eT_spec c.1 c.2).1 i'.1).2
    rw [show sub e (eT c.1 c.2) = sub e' (eT c.1 c.2) from q] at b
    exact val_inj h h' (b.symm.trans b')
  · rintro s ⟨⟨k,l⟩,e⟩
    obtain ⟨a,b⟩ := add_spec (eT_spec c.1 c.2).1 k
    have i : InCell c (Tm.add (eT c.1 c.2) s) := ⟨by rw [b]; exact le_self_add,by rw [b]; exact (add_lt_add_iff_left _).mpr l⟩
    refine ⟨_,⟨a,i,by rw [LT_cell a k b l,e]⟩,?_⟩
    obtain ⟨p,q⟩ := sub_spec a (eT_spec c.1 c.2).1 i.1
    exact val_inj p k (add_left_cancel (q.trans b))
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cell_count
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.terms_bag
