import LogicUnity.CrossRepo.RoadCrossRootWqoEGen
import LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
import LogicUnity.CrossRepo.RoadCrossRootOrdETest
/-!
# CROSS-ROOT: a decidable well-quasi-order on `OrdE` (and `OrdB`), monotone for the rank

A reader `prsE` turns a tape into a term: leaves are the trees of Gemini's reader for `OrdA`; words of steps with closing rows are read as words;
going back over a call by rule 5 leaves no mark, for the rank stays the same. The order `covE` is `WqoE.tl` on these terms.

* `mon`: the operations of `OrdE` satisfy the condition `WqoE.Mon`.
* `prsE_sound` (on every tape), `prsE_all` (on `OrdE` the reader ends).
* **`covE_wqo`**, `covE_refl`, `covE_trans`, **`covE_rank`**; `covEF_sound`, `covEF_halts`: the test with a budget.
* `free_fails`, `free_tapes`: why a step may not go down into the argument of another step: two tapes with 6 and 7 rows.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoE
open LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone (ATree parseA parseA_sound parseA_complete)
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open Back (preB preB_iff next5 next5_iff)
open OutsideFour (Law In BlkE OrdE lim Lim Law.stub)
open OutsideFour.Obj
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## Leaves and values -/

/-- A tree of Gemini's reader that has a value. -/
def Lf : Type := {t : ATree // ∃ x, ATree.Eval t x}
noncomputable def Lf.val (a : Lf) : O := a.2.choose
theorem Lf.eval (a : Lf) : ATree.Eval a.1 a.val := a.2.choose_spec
def Lf.le (a b : Lf) : Bool := ATree.le a.1 b.1
theorem Lf.good (a : Lf) : a.1.Good := a.eval.good
theorem Lf.val_eq (a : Lf) {x : O} (h : ATree.Eval a.1 x) : a.val = x :=
  le_antisymm (ATree.le_eval a.eval h (ATree.le_refl a.good)) (ATree.le_eval h a.eval (ATree.le_refl a.good))
theorem Lf.le_refl (a : Lf) : Lf.le a a = true := ATree.le_refl a.good
theorem Lf.le_trans (a b c : Lf) (h : Lf.le a b = true) (k : Lf.le b c = true) : Lf.le a c = true := ATree.le_trans a.good b.good c.good h k
theorem Lf.le_wqo : WellQuasiOrdered fun a b => Lf.le a b = true := fun f => ATree.le_wqo (fun n => (f n).1) fun n => (f n).good

/-- Terms: `un true` is the ω-pointer, `un false` one call more; `bin` the sum; steps: `con` the self-power, `ar false` a product, `ar true` a power, `cl false` a closing row, `cl true` two. -/
abbrev Tr := T Lf Bool Unit Unit Bool Bool
abbrev Sr := S Lf Bool Unit Unit Bool Bool
abbrev Wr := W Lf Bool Unit Unit Bool Bool

noncomputable def sem : Sem Lf Bool Unit Unit Bool Bool where
  v := Lf.val
  u i x := if i = true then x*ω else x+1
  b _ x y := x+y
  c _ x := x^x
  r i y x := if i = true then x^y else x*y
  k i F := if i = true then Lim F else lim F

/-! ## The condition holds -/

theorem Nice.iter {F : O → O} (h : Nice F) {x : O} (l : 1 < x) : ∀ n : ℕ, x ≤ F^[n] x
  | 0 => le_rfl
  | n+1 => by rw [Function.iterate_succ_apply']; exact (h.iter l n).trans (h.infl _ (l.trans_le (h.iter l n)))
theorem Nice.iter_mono {F : O → O} (h : Nice F) {x y : O} (l : 1 < x) (e : x ≤ y) : ∀ n : ℕ, F^[n] x ≤ F^[n] y
  | 0 => e
  | n+1 => by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h.mono _ _ (l.trans_le (h.iter l n)) (h.iter_mono l e n)
theorem iter_le {F G : O → O} (h : Nice F) (k : Nice G) (le : ∀ x, 1 < x → F x ≤ G x) {x : O} (l : 1 < x) : ∀ n : ℕ, F^[n] x ≤ G^[n] x
  | 0 => le_rfl
  | n+1 => by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have a := l.trans_le (h.iter l n)
    exact (le _ a).trans (k.mono _ _ a (iter_le h k le l n))
theorem sup_mono {f g : ℕ → O} (h : ∀ n, f n ≤ g n) : (⨆ n, f n) ≤ ⨆ n, g n :=
  Ordinal.iSup_le fun n => (h n).trans (Ordinal.le_iSup g n)

theorem Nice.lim {F : O → O} (h : Nice F) : Nice (lim F) :=
  ⟨fun x _ => Ordinal.le_iSup (fun n : ℕ => F^[n] x) 0,fun _ _ l e => sup_mono (h.iter_mono l e)⟩
theorem lim_le {F G : O → O} (h : Nice F) (k : Nice G) (le : ∀ x, 1 < x → F x ≤ G x) (x : O) (l : 1 < x) : OutsideFour.lim F x ≤ OutsideFour.lim G x :=
  sup_mono (iter_le h k le l)
theorem Nice.lims {F : O → O} (h : Nice F) : ∀ n : ℕ, Nice (OutsideFour.lim^[n] F)
  | 0 => h
  | n+1 => by rw [Function.iterate_succ_apply']; exact (h.lims n).lim
theorem lims_le {F G : O → O} (h : Nice F) (k : Nice G) (le : ∀ x, 1 < x → F x ≤ G x) : ∀ (n : ℕ) (x : O), 1 < x → (OutsideFour.lim^[n] F) x ≤ (OutsideFour.lim^[n] G) x
  | 0 => le
  | n+1 => by rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact lim_le (h.lims n) (k.lims n) (lims_le h k le n)
theorem Nice.Lim {F : O → O} (h : Nice F) : Nice (Lim F) :=
  ⟨fun x l => (h.infl x l).trans (Ordinal.le_iSup (fun n : ℕ => (OutsideFour.lim^[n] F) x) 0),fun x y l e => sup_mono fun n => (h.lims n).mono x y l e⟩

/-- **All operations of `OrdE` satisfy the condition.** -/
theorem mon : Mon Lf.le sem where
  leaf a b h := ATree.le_eval a.eval b.eval h
  u_mono i x y h := by
    simp only [sem]; split
    · exact mul_le_mul_left h ω
    · exact add_le_add h le_rfl
  u_infl i x := by
    simp only [sem]; split
    · exact le_mul_left x omega0_pos
    · exact le_self_add
  b_mono _ _ _ _ _ h k := add_le_add h k
  b_left _ _ _ := le_self_add
  b_right _ _ _ := le_add_self
  c_nice _ := ⟨fun x l => right_le_opow _ l,fun x y l e => (opow_le_opow_left _ e).trans (opow_le_opow_right (zero_lt_one.trans (l.trans_le e)) e)⟩
  r_nice i y hy := by
    simp only [sem]; split
    · exact ⟨fun x _ => left_le_opow x (zero_lt_one.trans_le hy),fun x z _ e => opow_le_opow_left _ e⟩
    · exact ⟨fun x _ => le_mul_left x (zero_lt_one.trans_le hy),fun x z _ e => mul_le_mul_left e y⟩
  r_mono i y y' x _ e l := by
    simp only [sem]; split
    · exact opow_le_opow_right (zero_lt_one.trans l) e
    · exact mul_le_mul_right e x
  r_arg i y x _ l := by
    simp only [sem]; split
    · exact right_le_opow _ l
    · exact le_mul_right y (zero_lt_one.trans l)
  k_nice i F h := by
    simp only [sem]; split
    · exact h.Lim
    · exact h.lim
  k_infl i F h x l := by
    simp only [sem]; split
    · exact Ordinal.le_iSup (fun n : ℕ => (OutsideFour.lim^[n] F) x) 0
    · exact OutsideFour.le_lim F x
  k_mono i F G h k le x l := by
    simp only [sem]; split
    · exact sup_mono fun n => lims_le h k le n x l
    · exact lim_le h k le x l

/-! ## The reader -/

def W.add : Wr → Wr → Wr
  | .nil, w => w
  | .cons a v, w => .cons a (W.add v w)
theorem val_add : ∀ (v w : Wr) (x : O), valW sem (W.add v w) x = valW sem w (valW sem v x)
  | .nil, _, _ => rfl
  | .cons a v, w, x => by simp only [W.add,valW]; exact val_add v w _
theorem ok_add : ∀ (v w : Wr), okW sem v → okW sem w → okW sem (W.add v w)
  | .nil, _, _, h => h
  | .cons a v, w, h, k => by simp only [W.add,okW] at h ⊢; exact ⟨h.1,ok_add v w h.2 k⟩

/-- Gemini's reader, with the proof that the tree has a value. -/
def rdA (k : ℕ) (P : Pat) : Option Lf :=
  match h : parseA k P with
  | none => none
  | some t => some ⟨t,let ⟨_,x,_,e⟩ := parseA_sound k h; ⟨x,e⟩⟩
theorem rdA_some {k : ℕ} {P : Pat} {a : Lf} (h : rdA k P = some a) : parseA k P = some a.1 := by
  unfold rdA at h
  split at h
  · cases h
  · next e => cases h; exact e
theorem rdA_done {k : ℕ} {P : Pat} (h : (parseA k P).isSome = true) : (rdA k P).isSome = true := by
  unfold rdA
  split
  · next e => rw [e] at h; cases h
  · rfl
theorem rdA_rank {k : ℕ} {P : Pat} {a : Lf} (h : rdA k P = some a) : Valid P ∧ HasRankRaw P a.val := by
  obtain ⟨v,x,r,e⟩ := parseA_sound k (rdA_some h)
  exact ⟨v,a.val_eq e ▸ r⟩

section steps
variable (rb : Pat → Option Tr) (rw' : ℕ → Pat → Option Wr) (lf : Pat → Option Lf)
def rdPart (p : Bool) (j : ℕ) (V : Pat) : Option Wr :=
  let q := if p = true then 1 else 0
  if V ≠ [] ∧ V = relabel q (j-4) (unlayer q (j-4) V) then (rb (unlayer q (j-4) V)).map fun t => .cons (.ar p t) .nil else none
def rdCat (j : ℕ) (V : Pat) (i : ℕ) : Option Wr := (rw' j (V.take i)).bind fun v => (rw' (j+i) (V.drop i)).map fun w => W.add v w
def rdW (j : ℕ) (V : Pat) : Option Wr :=
  ((((if V = [BOGainMultiplication.stub j] then some (.cons (.con ()) .nil) else none : Option Wr).orElse fun _ => rdPart rb false j V).orElse fun _ => rdPart rb true j V).orElse fun _ =>
    (if V = V.dropLast ++ [nodeRow j (j + V.dropLast.length)] then (rw' j V.dropLast).map fun w => .cons (.cl false w) .nil else none).orElse fun _ =>
    if V = V.dropLast.dropLast ++ [nodeRow j (j + V.dropLast.dropLast.length)] ++ [nodeRow (j + V.dropLast.dropLast.length) (j + V.dropLast.dropLast.length + 1)] then
      (rw' j V.dropLast.dropLast).map fun w => .cons (.cl true w) .nil else none).orElse fun _ => firstSome (rdCat rw' j V) V.length
def rdCut (U : Pat) (i : ℕ) : Option Tr := if i = 0 ∨ U = [] then none else (rb (U.take i)).bind fun t => (rw' (slot (U.take i)) (U.drop i)).map fun w => .app t w
def rdB (U : Pat) : Option Tr := if preB U = true then
    ((if Wide.blkAQ U = true then (lf (stem++U)).map .leaf else none).orElse fun _ => firstSome (rdCut rb rw' U) U.length).orElse fun _ => (next5 U).bind rb
  else none
end steps
/-- The reader for blocks and for words that stand in slot `j`, with a budget. -/
def rd : ℕ → (Pat → Option Tr) × (ℕ → Pat → Option Wr)
  | 0 => (fun _ => none,fun _ _ => none)
  | k+1 => (rdB (rd k).1 (rd k).2 (rdA k),rdW (rd k).1 (rd k).2)

theorem law_congr {T' : ℕ → Pat} {F G : O → O} {m k : O} (h : Law T' F m k) (e : F = G) : Law T' G m k := e ▸ h

theorem rd_sound : ∀ k, (∀ {U t}, (rd k).1 U = some t → Block U (valT sem t) ∧ okT sem t) ∧
    ∀ {j V w}, 4 < j → (rd k).2 j V = some w → ∃ T' m c, Law T' (valW sem w) m c ∧ T' j = V ∧ okW sem w
  | 0 => ⟨fun h => by simp [rd] at h,fun _ h => by simp [rd] at h⟩
  | k+1 => by
    obtain ⟨hb,hw⟩ := rd_sound k
    constructor
    · intro U t h
      change rdB (rd k).1 (rd k).2 (rdA k) U = some t at h
      unfold rdB at h
      split at h
      swap; · cases h
      next p =>
      have p := preB_iff.mp p
      rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · split at h
          swap; · cases h
          next c =>
          obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨x,b,_⟩ := (Wide.blkA_iff.mp c).block
          have := hasRankRaw_unique b.rank (rdA_rank e).2
          subst this
          exact ⟨b,trivial⟩
        · obtain ⟨i,h⟩ := firstSome_some h
          unfold rdCut at h
          split at h
          · cases h
          next i0 =>
          obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨w,hv,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨b,o⟩ := hb ht
          have g : 0 < (U.take i).length := by
            rw [List.length_take]
            have := List.length_pos_iff.mpr (not_or.mp i0).2
            have := (not_or.mp i0).1
            omega
          obtain ⟨T',m,c,l,e,ow⟩ := hw (slot_gt g) hv
          have := l.act b g
          rw [e,List.take_append_drop] at this
          exact ⟨by simpa only [valT] using this,by simp only [okT]; exact ⟨o,b.large g,ow⟩⟩
      · obtain ⟨W',e,h⟩ := Option.bind_eq_some_iff.mp h
        have f := next5_iff.mp e
        obtain ⟨b,o⟩ := hb h
        exact ⟨Count.block_back p.linked p.valid p.stable f.1 f.2 b,o⟩
    · intro j V w g h
      change rdW (rd k).1 (rd k).2 j V = some w at h
      unfold rdW at h
      have part : ∀ p, rdPart (rd k).1 p j V = some w → ∃ T' m c, Law T' (valW sem w) m c ∧ T' j = V ∧ okW sem w := by
        intro p h
        unfold rdPart at h
        rcases p with _|_
        · simp only [Bool.false_eq_true,if_false] at h
          split at h
          swap; · cases h
          next c =>
          obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨b,o⟩ := hb ht
          have l := List.length_pos_iff.mpr c.1
          refine ⟨_,_,_,law_congr (Law.mul b (by simpa [unlayer] using l)) ?_,c.2.symm,?_⟩
          · funext x; simp [valW,valS,sem]
          · simp only [okW,okS]; exact ⟨⟨o,Order.one_le_iff_pos.mpr b.positive⟩,trivial⟩
        · simp only [if_true] at h
          split at h
          swap; · cases h
          next c =>
          obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨b,o⟩ := hb ht
          have l := List.length_pos_iff.mpr c.1
          refine ⟨_,_,_,law_congr (Law.pow b (by simpa [unlayer] using l)) ?_,c.2.symm,?_⟩
          · funext x; simp [valW,valS,sem]
          · simp only [okW,okS]; exact ⟨⟨o,Order.one_le_iff_pos.mpr b.positive⟩,trivial⟩
      rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · rcases orElse_split h with h|h
          · rcases orElse_split h with h|h
            · split at h
              swap; · cases h
              next c => cases h; exact ⟨_,_,_,law_congr Law.stub (by funext x; simp [valW,valS,sem]),c.symm,by simp [okW,okS]⟩
            · exact part _ h
          · exact part _ h
        · rcases orElse_split h with h|h
          · split at h
            swap; · cases h
            next c =>
            obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨T',m,c',l,e,o⟩ := hw g hv
            exact ⟨_,_,_,law_congr l.cap (by funext x; simp [valW,valS,sem]),by unfold OutsideFour.cap; rw [e]; exact c.symm,by simp only [okW,okS]; exact ⟨o,trivial⟩⟩
          · split at h
            swap; · cases h
            next c =>
            obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨T',m,c',l,e,o⟩ := hw g hv
            exact ⟨_,_,_,law_congr l.lap (by funext x; simp [valW,valS,sem]),by unfold OutsideFour.lap; rw [e]; exact c.symm,by simp only [okW,okS]; exact ⟨o,trivial⟩⟩
      · obtain ⟨i,h⟩ := firstSome_some h
        unfold rdCat at h
        obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v',hv',rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨T1,m,c,l,e,o⟩ := hw g hv
        obtain ⟨T2,m',c',l',e',o'⟩ := hw (j:=j+i) (by omega) hv'
        have il : (V.take i).length = i := by
          have := l'.pos (j+i) (by omega)
          rw [e',List.length_drop] at this
          rw [List.length_take]; omega
        refine ⟨_,_,_,law_congr (l.cat l') ?_,?_,ok_add _ _ o o'⟩
        · funext x; exact (val_add v v' x).symm
        · unfold OutsideFour.cat; rw [e,il,e',List.take_append_drop]

/-- **The reader ends on every block and every word of the class.** -/
theorem rd_all {o : OutsideFour.Obj} (h : In Wide.BlkA o) : match o with
    | bl U => ∃ N, ∀ k, N ≤ k → ((rd k).1 U).isSome = true
    | wo T' => ∀ j, 4 < j → ∃ N, ∀ k, N ≤ k → ((rd k).2 j (T' j)).isSome = true := by
  have ok := OrdETest.blkE_ok
  have pB : ∀ {U}, In Wide.BlkA (bl U) → preB U = true := fun h => by
    obtain ⟨x,b,_⟩ := h.low ok
    exact preB_iff.mpr (.of b)
  have up : ∀ {p : ℕ → Bool}, (∃ N, ∀ k, N ≤ k → p (k+1) = true) → ∃ N, ∀ k, N ≤ k → p k = true := by
    rintro p ⟨N,h⟩
    refine ⟨N+1,fun k l => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    exact h k (by omega)
  have part : ∀ {V : Pat} {j : ℕ} (p : Bool), 0 < V.length → (∃ N, ∀ k, N ≤ k → ((rd k).1 V).isSome = true) →
      ∃ N, ∀ k, N ≤ k → (rdPart (rd k).1 p j (relabel (if p = true then 1 else 0) (j-4) V)).isSome = true := by
    rintro V j p l ⟨N,h⟩
    refine ⟨N,fun k e => ?_⟩
    unfold rdPart
    dsimp only
    rw [Compose.Tm.unlayer_relabel,if_pos ⟨by rw [← List.length_pos_iff]; simpa [relabel] using l,rfl⟩,Option.isSome_map]
    exact h k e
  induction h with
  | @leaf U h =>
    obtain ⟨N,a⟩ := parseA_complete (P:=stem++U) (.extra h.block.choose_spec.1.root.valid (.inr ⟨U,rfl,h⟩))
    refine up ⟨N,fun k l => ?_⟩
    change (rdB _ _ _ _).isSome = true
    unfold rdB
    rw [if_pos (pB (.leaf h)),if_pos (Wide.blkA_iff.mpr h)]
    exact orElse_some' (orElse_some' (by rw [Option.isSome_map]; exact rdA_done (a k l)))
  | @app U T' u t l iu iw =>
    obtain ⟨N,a⟩ := iu
    obtain ⟨M,b⟩ := iw (slot U) (slot_gt l)
    have p := OrdETest.word_pos ok t (slot_gt l)
    refine up ⟨max N M,fun k e => ?_⟩
    change (rdB _ _ _ _).isSome = true
    unfold rdB
    rw [if_pos (pB (.app u t l))]
    refine orElse_some' (orElse_some (firstSome_hits (c:=U.length) ?_ (by rw [List.length_append]; omega)))
    unfold rdCut
    rw [if_neg (by rw [not_or]; exact ⟨by omega,List.length_pos_iff.mp (by rw [List.length_append]; omega)⟩),List.take_left,List.drop_left]
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (a k (by omega))
    rw [ht,Option.bind_some,Option.isSome_map]
    exact b k (by omega)
  | back s w iw =>
    obtain ⟨N,a⟩ := iw
    refine up ⟨N,fun k e => ?_⟩
    change (rdB _ _ _ _).isSome = true
    unfold rdB
    rw [if_pos (pB (.back s w)),next5_iff.mpr ⟨s.isM,s.step⟩]
    exact orElse_some (a k e)
  | self =>
    refine fun j _ => up ⟨0,fun k _ => ?_⟩
    change (rdW _ _ _ _).isSome = true
    unfold rdW
    rw [if_pos rfl]; rfl
  | mul v l iv =>
    intro j _
    obtain ⟨N,a⟩ := part (j:=j) false l iv
    refine up ⟨N,fun k e => ?_⟩
    change (rdW _ _ _ _).isSome = true
    unfold rdW
    exact orElse_some' (orElse_some' (orElse_some' (orElse_some (a k e))))
  | pow v l iv =>
    intro j _
    obtain ⟨N,a⟩ := part (j:=j) true l iv
    refine up ⟨N,fun k e => ?_⟩
    change (rdW _ _ _ _).isSome = true
    unfold rdW
    exact orElse_some' (orElse_some' (orElse_some (a k e)))
  | @cat T1 T2 t t' i1 i2 =>
    intro j g
    obtain ⟨N,a⟩ := i1 j g
    obtain ⟨M,b⟩ := i2 (j+(T1 j).length) (by omega)
    have p' := OrdETest.word_pos ok t' (j:=j+(T1 j).length) (by omega)
    refine up ⟨max N M,fun k e => ?_⟩
    change (rdW _ _ _ _).isSome = true
    unfold rdW
    refine orElse_some (firstSome_hits (c:=(T1 j).length) ?_ (by unfold OutsideFour.cat; rw [List.length_append]; omega))
    unfold rdCat OutsideFour.cat
    rw [List.take_left,List.drop_left]
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (a k (by omega))
    rw [ht,Option.bind_some,Option.isSome_map]
    exact b k (by omega)
  | @cap T1 t it =>
    intro j g
    obtain ⟨N,a⟩ := it j g
    have q : (OutsideFour.cap T1 j).dropLast = T1 j := by simp [OutsideFour.cap]
    refine up ⟨N,fun k e => ?_⟩
    change (rdW _ _ _ _).isSome = true
    unfold rdW
    refine orElse_some' (orElse_some (orElse_some' ?_))
    have c : OutsideFour.cap T1 j = T1 j ++ [nodeRow j (j + (T1 j).length)] := rfl
    rw [q,if_pos c,Option.isSome_map]
    exact a k e
  | @lap T1 t it =>
    intro j g
    obtain ⟨N,a⟩ := it j g
    have q : (OutsideFour.lap T1 j).dropLast.dropLast = T1 j := by simp [OutsideFour.lap]
    refine up ⟨N,fun k e => ?_⟩
    change (rdW _ _ _ _).isSome = true
    unfold rdW
    refine orElse_some' (orElse_some (orElse_some ?_))
    have c : OutsideFour.lap T1 j = T1 j ++ [nodeRow j (j + (T1 j).length)] ++ [nodeRow (j + (T1 j).length) (j + (T1 j).length + 1)] := rfl
    rw [q,if_pos c,Option.isSome_map]
    exact a k e

/-! ## Tapes -/

def omegaE (rec : Pat → Option Tr) (P : Pat) : Option Tr :=
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base ++ D) = true ∧ isolatedOK D = true ∧ 0 < D.length then (rec (base ++ D)).map fun u => .un true u else none
def sumE (rec : Pat → Option Tr) (P : Pat) (c : ℕ) : Option Tr :=
  let U := P.take c
  let D := unLift (c - 2) (P.drop c)
  if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
    (rec U).bind fun u => (rec (base ++ D)).map fun v => .bin () u v
  else none
def backE (rec : Pat → Option Tr) (P : Pat) : Option Tr :=
  (childOf P).bind fun Q => (rec Q).map fun u => if Raw.case P = .successor then .un false u else u
def overE (rec : Pat → Option Tr) (P : Pat) : Option Tr := if P = stem ++ P.drop 3 then rec (P.drop 3) else none
/-- **The reader for tapes**, with a budget. -/
def prsE : ℕ → Pat → Option Tr
  | 0, _ => none
  | k+1, P => if OmegaLinedSeeds.patternSyntax P = true then
      ((((rdA k P).map T.leaf).orElse fun _ => overE (rd k).1 P).orElse fun _ => omegaE (prsE k) P).orElse fun _ =>
        (firstSome (sumE (prsE k) P) P.length).orElse fun _ => backE (prsE k) P
    else none

/-- **Every term read is right**, on every tape: its value is the rank. -/
theorem prsE_sound : ∀ (k : ℕ) {P : Pat} {t : Tr}, prsE k P = some t → Valid P ∧ HasRankRaw P (valT sem t) ∧ okT sem t
  | 0, _, _, h => by cases h
  | k+1, P, t, h => by
    unfold prsE at h
    split at h
    swap; · cases h
    next hv =>
    have hv := valid_iff_syntax.mpr hv
    refine ⟨hv,?_⟩
    rcases orElse_split h with h|h
    · rcases orElse_split h with h|h
      · rcases orElse_split h with h|h
        · obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨(rdA_rank e).2,trivial⟩
        · unfold overE at h
          split at h
          swap; · cases h
          next e =>
          obtain ⟨b,o⟩ := (rd_sound k).1 h
          exact ⟨by rw [e]; exact b.rank,o⟩
      · unfold omegaE at h
        dsimp only at h
        split at h
        swap; · cases h
        next c =>
        obtain ⟨e,s,d,l⟩ := c
        obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v,r,o⟩ := prsE_sound k hu
        refine ⟨?_,o⟩
        rw [e]
        simpa only [valT,sem,if_true] using omega_pointer_rank l v ((stableOK_iff v).mp s) (isolatedOK_iff.mp d) r
    · rcases orElse_split h with h|h
      · obtain ⟨c,h⟩ := firstSome_some h
        unfold sumE at h
        dsimp only at h
        split at h
        swap; · cases h
        next c =>
        obtain ⟨_,e,s,d⟩ := c
        obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨v,r,o⟩ := prsE_sound k hu
        obtain ⟨v',r',o'⟩ := prsE_sound k hw
        refine ⟨?_,o,o'⟩
        rw [e]
        exact add_isolated v ((stableOK_iff v).mp s) v' (isolatedOK_iff.mp d) r r'
      · unfold backE at h
        obtain ⟨Q,hQ,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨_,r,o⟩ := prsE_sound k hu
        have ur := unary_rank (childOf_iff.mp hQ) r
        split
        next c =>
          rw [if_pos c] at ur
          exact ⟨by simpa only [valT,sem,Bool.false_eq_true,if_false] using ur,o⟩
        next c =>
          rw [if_neg c] at ur
          exact ⟨ur,o⟩

/-- **The reader ends on `OrdE`.** -/
theorem prsE_all {P : Pat} (h : OrdE P) : ∃ N, ∀ k, N ≤ k → (prsE k P).isSome = true := by
  have up : ∀ {P : Pat} {N : ℕ}, Valid P → (∀ k, N ≤ k → (((((rdA k P).map T.leaf).orElse fun _ => overE (rd k).1 P).orElse fun _ => omegaE (prsE k) P).orElse fun _ =>
        (firstSome (sumE (prsE k) P) P.length).orElse fun _ => backE (prsE k) P).isSome = true) → ∃ N, ∀ k, N ≤ k → (prsE k P).isSome = true := by
    intro P N v h
    refine ⟨N+1,fun k l => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    rw [prsE,if_pos (valid_iff_syntax.mp v)]
    exact h k (by omega)
  have old : ∀ {P : Pat}, Wide.OrdA P → ∃ N, ∀ k, N ≤ k → (prsE k P).isSome = true := by
    intro P h
    obtain ⟨N,a⟩ := parseA_complete h
    exact up h.valid (N:=N) fun k l => orElse_some' (orElse_some' (orElse_some' (by rw [Option.isSome_map]; exact rdA_done (a k l))))
  induction h with
  | mixed r => exact old (.mixed r)
  | path r => exact old (.path r)
  | pure v q => exact old (.pure v q)
  | block p => exact old (.block p)
  | extra v k =>
    rcases k with k|⟨U,rfl,h⟩
    · exact old (.extra v (.inl k))
    · obtain ⟨N,a⟩ := rd_all h
      refine up v (N:=N) fun k l => orElse_some' (orElse_some' (orElse_some ?_))
      unfold overE
      have hdrop : (stem ++ U).drop 3 = U := rfl
      rw [hdrop,if_pos rfl]
      exact a k l
  | @add U D hu hv hs hd ihu ihv =>
    rcases eq_or_ne D [] with rfl | dn
    · simpa [inflate, Lift] using ihu
    rcases hu.valid.base_len.lt_or_eq with two | two
    swap
    · obtain ⟨E, e⟩ := hu.valid.starts
      have hE : E = [] := by
        have := congrArg List.length e
        rw [List.length_append, show base.length = 2 from rfl] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst hE
      rw [List.append_nil] at e
      subst e
      have e : inflate base D = base ++ D := by
        change base ++ Lift 0 D = base ++ D
        rw [Walk.lift_zero]
      rwa [e]
    have dp := List.length_pos_iff.mpr dn
    obtain ⟨N, hN⟩ := ihu
    obtain ⟨M, hM⟩ := ihv
    refine up (inflate_valid hu.valid hv.valid) (N := max N M) fun k hk => orElse_some (orElse_some' ?_)
    have ln : (inflate U D).length = U.length + D.length := by simp [inflate, Lift]
    refine firstSome_hits (c := U.length) ?_ (by omega)
    have ht : (inflate U D).take U.length = U := by simp [inflate]
    have hr : unLift (U.length - 2) ((inflate U D).drop U.length) = D := by
      rw [inflate, List.drop_left]; exact unLift_lift _ _
    unfold sumE
    dsimp only
    rw [ht, hr, if_pos ⟨⟨two, by omega⟩, rfl, (stableOK_iff hu.valid).mpr hs, isolatedOK_iff.mpr hd⟩]
    obtain ⟨u, eu⟩ := Option.isSome_iff_exists.mp (hN k (le_trans (le_max_left _ _) hk))
    rw [eu, Option.bind_some, Option.isSome_map]
    exact hM k (le_trans (le_max_right _ _) hk)
  | @times D hu hs hd hlen ihu =>
    obtain ⟨N, hN⟩ := ihu
    refine up (omega_valid hu.valid hlen) (N := N) fun k hk => orElse_some' (orElse_some ?_)
    have hdrop : (omegaPointer D).dropLast.drop 2 = D := by simp [omegaPointer, base, List.dropLast_cons_of_ne_nil]
    unfold omegaE
    dsimp only
    rw [hdrop, if_pos ⟨rfl, (stableOK_iff hu.valid).mpr hs, isolatedOK_iff.mpr hd, hlen⟩, Option.isSome_map]
    exact hN k hk
  | @back P Q _ v w ihq =>
    obtain ⟨N, hN⟩ := ihq
    refine up v (N := N) fun k hk => orElse_some (orElse_some ?_)
    unfold backE
    rw [childOf_iff.mpr w, Option.bind_some, Option.isSome_map]
    exact hN k hk

/-! ## The order on `OrdE` -/

theorem prsE_ex {P : Pat} (h : OrdE P) : ∃ k, (prsE k P).isSome = true := let ⟨N,a⟩ := prsE_all h; ⟨N,a N le_rfl⟩
/-- The term of a tape: what the reader finds with the least sufficient budget. -/
def treeE (P : Pat) (h : OrdE P) : Tr := (prsE (Nat.find (prsE_ex h)) P).get (Nat.find_spec (prsE_ex h))
theorem treeE_spec {P : Pat} (h : OrdE P) : Valid P ∧ HasRankRaw P (valT sem (treeE P h)) ∧ okT sem (treeE P h) :=
  prsE_sound _ (Option.some_get _).symm

/-- **The order on `OrdE`.** -/
def covE (P Q : Pat) (p : OrdE P) (q : OrdE Q) : Bool := tl Lf.le (treeE P p) (treeE Q q)
theorem covE_refl {P : Pat} (p : OrdE P) : covE P P p p = true := tl_refl Lf.le Lf.le_refl _
theorem covE_trans {P Q R : Pat} {p : OrdE P} {q : OrdE Q} {r : OrdE R} (h : covE P Q p q = true) (k : covE Q R q r = true) : covE P R p r = true :=
  tl_trans Lf.le_trans _ _ _ h k
/-- **A well-quasi-order on `OrdE`.** -/
theorem covE_wqo (f : ℕ → Pat) (h : ∀ n, OrdE (f n)) : ∃ i j, i < j ∧ covE (f i) (f j) (h i) (h j) = true :=
  tl_wqo Lf.le Lf.le_refl Lf.le_trans Lf.le_wqo fun n => treeE (f n) (h n)
/-- **Monotone for the rank.** -/
theorem covE_rank {P Q : Pat} {p : OrdE P} {q : OrdE Q} {x y : O} (h : covE P Q p q = true) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : x ≤ y := by
  obtain ⟨_,r,o⟩ := treeE_spec p
  obtain ⟨_,r',o'⟩ := treeE_spec q
  rw [hasRankRaw_unique hx r,hasRankRaw_unique hy r']
  exact tl_val mon _ _ o o' h

/-- The test with a budget, on all pairs of tapes. -/
def covEF (k : ℕ) (P Q : Pat) : Option Bool := (prsE k P).bind fun s => (prsE k Q).map fun t => tl Lf.le s t
/-- **A yes is right for the rank, on all pairs of tapes.** -/
theorem covEF_sound {k : ℕ} {P Q : Pat} {x y : O} (h : covEF k P Q = some true) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : x ≤ y := by
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,r,o⟩ := prsE_sound k hs
  obtain ⟨_,r',o'⟩ := prsE_sound k ht
  rw [hasRankRaw_unique hx r,hasRankRaw_unique hy r']
  exact tl_val mon _ _ o o' h
/-- **It ends on `OrdE`.** -/
theorem covEF_halts {P Q : Pat} (p : OrdE P) (q : OrdE Q) : ∃ N, ∀ k, N ≤ k → (covEF k P Q).isSome = true := by
  obtain ⟨N,a⟩ := prsE_all p
  obtain ⟨M,b⟩ := prsE_all q
  refine ⟨max N M,fun k l => ?_⟩
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (a k (by omega))
  unfold covEF
  rw [hs,Option.bind_some,Option.isSome_map]
  exact b k (by omega)

/-- The same on `OrdB`, a part of `OrdE`. -/
theorem covE_wqoB (f : ℕ → Pat) (h : ∀ n, Back.OrdB (f n)) : ∃ i j, i < j ∧ covE (f i) (f j) (OrdETest.ordB_sub (h i)) (OrdETest.ordB_sub (h j)) = true :=
  covE_wqo f fun n => OrdETest.ordB_sub (h n)

/-! ## A failure under a freer rule -/

/-- Rank ω^ω: one row of rank ω, and the self-power. -/
def two : Pat := OutsideFour.oneRow ++ [BOGainMultiplication.stub 5]
theorem two_block : Block two ((ω:O)^(ω:O)) := Law.stub.act OutsideFour.one_block (by decide)
/-- 6 rows, the self-power twice. -/
def selfTwice : Pat := stem ++ (two ++ [BOGainMultiplication.stub 6])
/-- 7 rows, the self-power once, then a product with a block that has a self-power. -/
def selfTimes : Pat := stem ++ product two two

theorem less : (ω:O)^(ω:O) * ω^(ω:O) < ((ω:O)^(ω:O))^((ω:O)^(ω:O)) := by
  have e : (ω:O)+ω = ω*2 := by rw [← one_add_one_eq_two,mul_add,mul_one]
  rw [← opow_add,← opow_mul,opow_lt_opow_iff_right one_lt_omega0,e]
  refine (mul_lt_mul_iff_right₀ omega0_pos).mpr ?_
  exact (by simpa using natCast_lt_omega0 2 : (2:O) < ω).trans_le (left_le_opow _ omega0_pos)

theorem free_tapes : OrdE selfTwice ∧ OrdE selfTimes ∧ selfTwice.length = 6 ∧ selfTimes.length = 7 ∧
    HasRankRaw selfTwice (((ω:O)^(ω:O))^((ω:O)^(ω:O))) ∧ HasRankRaw selfTimes ((ω:O)^(ω:O) * ω^(ω:O)) := by
  have i2 : BlkE two := In.app OutsideFour.one_in .self (by decide)
  refine ⟨OutsideFour.BlkE.ordE (In.app i2 .self (by decide)),?_,rfl,rfl,(Law.stub.act two_block (by decide)).rank,(two_block.mul two_block).rank⟩
  have := In.app i2 (.mul i2 (by decide)) (by decide)
  rw [show two ++ relabel 0 (slot two-4) two = product two two by rw [← layer_mul,layer,slot_eq]; congr 2] at this
  exact OutsideFour.BlkE.ordE this

/-- Terms for the two tapes, as words over a leaf `a` of value ω. (The reader may choose others.) -/
def sTwice (a : Lf) : Tr := .app (.leaf a) (.cons (.con ()) (.cons (.con ()) .nil))
def sTimes (a : Lf) : Tr := .app (.leaf a) (.cons (.con ()) (.cons (.ar false (.app (.leaf a) (.cons (.con ()) .nil))) .nil))

/-- **If a step could also go down into the argument of another step, the order would not respect the ranks**, for any order with the other rules. -/
theorem free_fails (a : Lf) (ha : a.val = ω) (rT : Tr → Tr → Prop) (rS : Sr → Sr → Prop) (rW : Wr → Wr → Prop)
    (reflT : ∀ t, rT t t) (reflS : ∀ s, rS s s) (reflW : ∀ w, rW w w) (app : ∀ {s t v w}, rT s t → rW v w → rT (.app s v) (.app t w))
    (cons : ∀ {b c v w}, rS b c → rW v w → rW (.cons b v) (.cons c w))
    (free : ∀ {b c : Sr} {i t w}, rS b c → c ∈ w.list → rS b (.ar i (.app t w))) :
    rT (sTwice a) (sTimes a) ∧ valT sem (sTimes a) < valT sem (sTwice a) ∧ tl Lf.le (sTwice a) (sTimes a) = false := by
  refine ⟨app (reflT _) (cons (reflS _) (cons (free (reflS _) List.mem_cons_self) (reflW _))),?_,?_⟩
  · simpa [sTwice,sTimes,valT,valW,valS,sem,ha] using less
  · simp [sTwice,sTimes,tl,tw,ts,wl,sl]
/-- Such a leaf exists. -/
theorem leaf_omega : ∃ a : Lf, a.val = ω :=
  ⟨⟨.leaf (.gap (.pw .z .z)),_,.gap⟩,Lf.val_eq _ (by
    have h : ATree.Eval (.leaf (.gap (.pw .z .z))) ((ω:O)^(Compose.Tm.pw .z .z).val) := .gap
    simpa [Compose.Tm.val] using h)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.WqoE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.covE_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.covE_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.covEF_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.free_fails
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoE.free_tapes
