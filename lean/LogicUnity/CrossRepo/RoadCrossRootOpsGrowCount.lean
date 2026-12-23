import LogicUnity.CrossRepo.RoadCrossRootOpsGrowTerm

/-!
# CROSS-ROOT: the number of names with `k` rows below `ε₀` and below `ε_(ω^ω)`, by recursion

For `x ≤ ε_(ω^ω)`: `lN x j` is the number of exponents `e < x` with `LT e = j`, `aN x n` the number of terms `t < ω^x` with `aT t = n`, and `numU θ k` the number of names below `θ` with `k` rows.
* `aN_bag`: `aN x` counts the multisets over the exponents below `x`; `numU_bag`: `numU θ (n+2)` counts the multisets over the exponents below `θ` with weights `1+aT e`; `kind_a`: there are `aN θ (d-1)` such exponents of weight `d`.
* **`lN_step`**: `lN (pos c+ω^(pos c)) j = lN (pos c) j + aN (pos c) (j-cW c)`, the last term only for `cW c ≤ j`.
* `cellL`, `cellsL`: the program: go through the cells of weight at most `K` in increasing order. **`cellsL_spec`**: the result is `lN θ`. `countL_spec`: the numbers `numU θ k` for `k ≤ K+2`.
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
variable {c x y θ : O} {t e r s : Tm} {n k j d K : ℕ} {l : List ℕ}

/-- Exponents below `x` with `LT e = j`. -/
noncomputable def lN (x : O) (j : ℕ) : ℕ := kindN (BelowT x) LT j
/-- Terms below `ω^x` with `aT t = n`. -/
noncomputable def aN (x : O) (n : ℕ) : ℕ := {t | t ∈ BelowT (ω^x) ∧ aT t = n}.ncard
/-- Names below `θ` with `k` rows. -/
noncomputable def numU (θ : O) (k : ℕ) : ℕ := {u : CNam | u.ord < θ ∧ CNam.rowsC u = k}.ncard

theorem aN_bag (x : O) (n : ℕ) : aN x n = bagN (BelowT x) LT n := by
  rw [← terms_bag,aN]; congr 1; ext t
  exact and_congr_right fun h => by rw [aT_sum h.1]

/-- Names below the limit and terms. -/
theorem numU_term (l : θ ≤ powerLimit) (k : ℕ) : numU θ k = {t | t ∈ BelowT θ ∧ rowsT t = k}.ncard := by
  have low : ∀ {t}, Nf t → val t < θ → ∃ u : CNam, u.ord = val t := by
    intro t h q
    obtain ⟨P,r,p,_⟩ := sumT_room epsilon_jump 0 h (q.trans_le l)
    have w := r.trans (reach_pre ((rootAt epsilon_jump 0).1.reached r) p (by simp [sumT,base]))
    obtain ⟨u,hu⟩ := name_of_cone w
    exact ⟨u,hasRankRaw_unique hu (sumT_rank h (q.trans_le l))⟩
  refine (Set.ncard_congr' ?_).symm
  refine Equiv.ofBijective (fun t => ⟨(low t.2.1.1 t.2.1.2).choose,?_,?_⟩) ⟨?_,?_⟩
  · rw [(low t.2.1.1 t.2.1.2).choose_spec]; exact t.2.1.2
  · rw [CNam.rowsC_term t.2.1.1 (t.2.1.2.trans_le l) (low t.2.1.1 t.2.1.2).choose_spec]; exact t.2.2
  · intro a b q
    have := congrArg (fun u : {u : CNam | u.ord < θ ∧ CNam.rowsC u = k} => u.1.ord) q
    dsimp only at this
    rw [(low a.2.1.1 a.2.1.2).choose_spec,(low b.2.1.1 b.2.1.2).choose_spec] at this
    exact Subtype.ext (val_inj a.2.1.1 b.2.1.1 this)
  · rintro ⟨u,q,r⟩
    obtain ⟨t,h,e⟩ := term_exists (q.trans_le l)
    refine ⟨⟨t,⟨h,e ▸ q⟩,by rw [← CNam.rowsC_term h (e ▸ q.trans_le l) e.symm,r]⟩,Subtype.ext (CNam.ord_inj ?_)⟩
    exact (low h (e ▸ q)).choose_spec.trans e

theorem numU_bag (l : θ ≤ powerLimit) (f : (ω:O)^θ = θ) (n : ℕ) : numU θ (n+2) = bagN (BelowT θ) (fun e => 1+aT e) n := by
  rw [← terms_bag,numU_term l,f]; congr 1; ext t
  exact and_congr_right fun h => by rw [← rowsT_sum h.1]; omega
theorem kind_a (f : (ω:O)^θ = θ) (d : ℕ) : kindN (BelowT θ) (fun e => 1+aT e) (d+1) = aN θ d := by
  rw [kindN,aN,f]; congr 1; ext t
  exact and_congr_right fun _ => by omega

/-! ## One cell more -/

theorem cell_low (c : Cell) (l : pos c < powerLimit) : pos c+ω^pos c < powerLimit := by
  have p := isPrincipal_add_omega0_opow powerLimit
  have f : (ω:O)^powerLimit = powerLimit := eps_fix _
  rw [f] at p
  exact p l (((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans_eq f)
theorem lN_fin (l : x ≤ powerLimit) (j : ℕ) : {e | e ∈ BelowT x ∧ LT e = j}.Finite := (LT_fine l).fin j

theorem lN_step (c : Cell) (l : pos c < powerLimit) (j : ℕ) : lN (pos c+ω^pos c) j = lN (pos c) j + if cW c ≤ j then aN (pos c) (j-cW c) else 0 := by
  have q := cell_low c l
  have fin : {e | Nf e ∧ InCell c e ∧ LT e = j}.Finite := (lN_fin q.le j).subset fun e h => ⟨⟨h.1,h.2.1.2⟩,h.2.2⟩
  have e : {e | e ∈ BelowT (pos c+ω^pos c) ∧ LT e = j} = {e | e ∈ BelowT (pos c) ∧ LT e = j} ∪ {e | Nf e ∧ InCell c e ∧ LT e = j} := by
    ext e
    simp only [Set.mem_union,Set.mem_setOf_eq,BelowT,InCell]
    have := opow_pos (pos c) omega0_pos
    constructor
    · rintro ⟨⟨a,b⟩,d⟩
      rcases lt_or_ge (val e) (pos c) with h|h
      · exact .inl ⟨⟨a,h⟩,d⟩
      · exact .inr ⟨a,⟨h,b⟩,d⟩
    · rintro (⟨⟨a,b⟩,d⟩|⟨a,⟨h,b⟩,d⟩)
      · exact ⟨⟨a,b.trans_le le_self_add⟩,d⟩
      · exact ⟨⟨a,b⟩,d⟩
  rw [lN,kindN,e,Set.ncard_union_eq ?_ (lN_fin l.le j) fin,cell_count,lN,kindN]
  · congr 1
    split
    · rw [aN]; congr 1; ext t; exact and_congr_right fun _ => by omega
    · rw [Set.ncard_eq_zero ((aT_fin 0).subset fun t h => absurd h.2 (by omega))]
      ext t; simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]; rintro ⟨_,h⟩; omega
  · rw [Set.disjoint_left]
    rintro e ⟨⟨_,a⟩,_⟩ ⟨_,⟨b,_⟩,_⟩
    exact absurd a (not_lt.mpr b)

/-! ## The program -/

/-- One cell of weight `b`: `l(j) += A(j-b)`, where `A` counts the multisets for `l`. Lists `[l(1), …, l(K)]`. -/
def cellL (K : ℕ) (l : List ℕ) (b : ℕ) : List ℕ :=
  let A := (bagL (sigs l K) K).reverse
  (List.range K).map fun i => l.getD i 0 + if b ≤ i+1 then A.getD (i+1-b) 0 else 0
def cellsL (K : ℕ) (bs : List ℕ) : List ℕ := bs.foldl (cellL K) (List.replicate K 0)
/-- `[numU 2, …, numU (K+1)]`, from the list of the weights of the cells. -/
def countL (K : ℕ) (bs : List ℕ) : List ℕ :=
  let A := (bagL (sigs (cellsL K bs) K) K).reverse
  (bagL (sigs A K) K).reverse

theorem bagL_rev {E : Set Tm} {w : Tm → ℕ} (H : Bags.Fine E w) {l : List ℕ} (h : ∀ d < K, l.getD d 0 = kindN E w (d+1)) (n : ℕ) (q : n ≤ K) : (bagL (sigs l K) K).reverse.getD n 0 = bagN E w n := by
  have len : (bagL (sigs l K) K).length = K+1 := by rw [bagL_spec H h K le_rfl]; simp
  rw [List.getD_eq_getElem?_getD,List.getElem?_reverse (by omega),len,show K+1-1-n = K-n by omega,← List.getD_eq_getElem?_getD]
  exact bagL_head H h n q

/-- `l` is the list of the numbers `lN x 1, …, lN x K`. -/
def IsL (K : ℕ) (x : O) (l : List ℕ) : Prop := ∀ d < K, l.getD d 0 = lN x (d+1)

theorem IsL.step {c : Cell} (h : IsL K (pos c) l) (q : pos c < powerLimit) : IsL K (pos c+ω^pos c) (cellL K l (cW c)) := by
  intro d hd
  rw [cellL,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hd]
  show l.getD d 0+_ = _
  rw [h d hd,lN_step c q]
  congr 1
  split
  · rw [bagL_rev (LT_fine q.le) h _ (by omega),aN_bag]
  · rfl

/-- No cell starts before `x` and ends after it. -/
def Sharp (x : O) : Prop := ∀ c : Cell, pos c < x → pos c+ω^pos c ≤ x
theorem sharp_zero : Sharp 0 := fun c l => absurd l not_lt_zero
theorem sharp_next (c : Cell) : Sharp (pos c+ω^pos c) := by
  intro d l
  rcases lt_or_ge (pos c) (pos d) with q|q
  · have : c = d := cell_uniq (e:=eT d.1 d.2) (eT_spec _ _).1 ⟨q.le,l⟩ (cell_self d)
    subst this; exact absurd q (lt_irrefl _)
  · exact add_le_add q (opow_le_opow_right omega0_pos q)

/-- Without cells of weight at most `K` between `x` and `y`, nothing changes. -/
theorem IsL.gap (h : IsL K x l) (sx : Sharp x) (xy : x ≤ y) (no : ∀ c : Cell, cW c ≤ K → x ≤ pos c → y ≤ pos c) : IsL K y l := by
  intro d hd
  rw [h d hd,lN,lN,kindN,kindN]
  congr 1; ext e
  refine and_congr_left fun q => ⟨fun a => ⟨a.1,a.2.trans_le xy⟩,fun a => ⟨a.1,?_⟩⟩
  by_contra! w
  obtain ⟨c,i⟩ := cell_ex a.1
  have g := LT_ge a.1 i
  have lc : x ≤ pos c := by
    by_contra! u
    exact absurd (i.2.trans_le (sx c u)) (not_lt.mpr w)
  exact absurd (i.1.trans_lt a.2) (not_lt.mpr (no c (by omega) lc))

/-- **The program goes through the cells of weight at most `K` in increasing order.** -/
theorem cellsL_spec (hθ : θ ≤ powerLimit) : ∀ (cs : List Cell) {x : O} {l : List ℕ}, IsL K x l → Sharp x → x ≤ θ → cs.Pairwise (fun a b => pos a < pos b) →
    (∀ c ∈ cs, x ≤ pos c ∧ pos c < θ) → (∀ c : Cell, cW c ≤ K → x ≤ pos c → pos c < θ → c ∈ cs) → Sharp θ → IsL K θ ((cs.map cW).foldl (cellL K) l)
  | [], x, l, h, sx, xt, _, _, all, _ => h.gap sx xt fun c w q => by
      by_contra! u; exact absurd (all c w q u) (List.not_mem_nil)
  | c::cs, x, l, h, sx, xt, so, inn, all, st => by
    obtain ⟨p,q⟩ := List.pairwise_cons.mp so
    obtain ⟨a,b⟩ := inn c List.mem_cons_self
    have h1 : IsL K (pos c) l := h.gap sx a fun d w u => by
      by_contra! v
      rcases List.mem_cons.mp (all d w u (v.trans b)) with rfl|m
      · exact lt_irrefl _ v
      · exact lt_asymm v (p d m)
    have up : ∀ d : Cell, pos c < pos d → pos c+ω^pos c ≤ pos d := fun d l => by
      by_contra! u
      have := cell_uniq (e:=eT d.1 d.2) (eT_spec _ _).1 ⟨l.le,u⟩ (cell_self d)
      subst this; exact lt_irrefl _ l
    refine cellsL_spec hθ cs (h1.step (b.trans_le hθ)) (sharp_next c) (st c b) q (fun d m => ⟨up d (p d m),(inn d (List.mem_cons_of_mem _ m)).2⟩) (fun d w u v => ?_) st
    have lt : pos c < pos d := (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_le u
    rcases List.mem_cons.mp (all d w (a.trans lt.le) v) with rfl|m
    · exact absurd lt (lt_irrefl _)
    · exact m

theorem isL_zero : IsL K 0 (List.replicate K 0) := by
  intro d hd
  rw [List.getD_replicate _ hd,lN,kindN]
  have : {e | e ∈ BelowT 0 ∧ LT e = d+1} = ∅ := Set.eq_empty_of_forall_notMem fun e h => absurd h.1.2 not_lt_zero
  rw [this,Set.ncard_empty]

/-- **The numbers of names with at most `K+2` rows below `θ`.** -/
theorem countL_spec (hθ : θ ≤ powerLimit) (f : (ω:O)^θ = θ) {cs : List Cell} (so : cs.Pairwise fun a b => pos a < pos b) (inn : ∀ c ∈ cs, pos c < θ)
    (all : ∀ c : Cell, cW c ≤ K → pos c < θ → c ∈ cs) (n : ℕ) (q : n ≤ K) : (countL K (cs.map cW)).getD n 0 = numU θ (n+2) := by
  have sh : Sharp θ := fun c l => by
    have p := isPrincipal_add_omega0_opow θ
    rw [f] at p
    exact (p l (((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans_eq f)).le
  have h := cellsL_spec hθ cs isL_zero sharp_zero zero_le so (fun c m => ⟨zero_le,inn c m⟩) (fun c w _ u => all c w u) sh
  rw [numU_bag hθ f,countL]
  refine bagL_rev (aT_fine hθ) (fun d hd => ?_) n q
  rw [kind_a f,aN_bag]
  exact bagL_rev (LT_fine hθ) h d hd.le
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.countL_spec
