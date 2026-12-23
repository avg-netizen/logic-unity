import LogicUnity.CrossRepo.RoadCrossRootOpsEdgeStep
/-!
# CROSS-ROOT: the law with a bound allows only exponentially many tapes

A tame tape with `n` rows is written as a list of at most `2n` numbers below `W+7`: for every row the number of earlier rows that it closes for later references, as zeros, and then a symbol for its kind and its label.
* `CntL W g n`: what is used of `TameL W g n` (`TameL.cnt`). `codeL`: the list; `code_len`, `code_mem`, **`code_inj`**.
* `strs q N`: the lists of length at most `N` over the numbers below `q`; `strs_card`: at most `(q+1)^N`.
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
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open Kd
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b c d q r s t y z x l j p i W N' : ℕ}

theorem Bs.unique (H : Bs g z s) : ∀ {s'}, Bs g z s' → s = s' := by
  induction H with
  | here e => intro s' H'; cases H' with
    | here e' => rw [e] at e'; cases e'; rfl
    | head e' _ => rw [e] at e'; cases e'
    | node e' _ => rw [e] at e'; cases e'
    | side e' _ => rw [e] at e'; cases e'
  | head e f => intro s' H'; cases H' with
    | here e' => rw [e] at e'; cases e'
    | head e' f' => rw [e] at e'; cases e'; rw [f] at f'; cases f'; rfl
    | node e' _ => rw [e] at e'; cases e'
    | side e' _ => rw [e] at e'; cases e'
  | node e _ ih => intro s' H'; cases H' with
    | here e' => rw [e] at e'; cases e'
    | head e' f' => rw [e] at e'; cases e'
    | node e' w => rw [e] at e'; cases e'; exact ih w
    | side e' _ => rw [e] at e'; cases e'
  | side e _ ih => intro s' H'; cases H' with
    | here e' => rw [e] at e'; cases e'
    | head e' f' => rw [e] at e'; cases e'
    | node e' _ => rw [e] at e'; cases e'
    | side e' w => rw [e] at e'; cases e'; exact ih w
theorem AncL.unique (H : AncL g s j t) : ∀ {t'}, AncL g s j t' → t = t' := by
  induction H with
  | self => intro t' H'; cases H'; rfl
  | up e f _ ih => intro t' H'; cases H' with
    | up e' f' w => rw [e] at e'; cases e'; rw [f] at f'; cases f'; exact ih w
theorem AncL.lev (H : AncL g s j t) : ∀ {l}, Lev g s l → j < l := by
  induction H with
  | self => intro l L; cases L <;> omega
  | up e f _ ih => intro l L; cases L with
    | one e' f' => rw [e] at e'; cases e'; rw [f] at f'; cases f'
    | up e' f' w => rw [e] at e'; cases e'; rw [f] at f'; cases f'; have := ih w; omega
theorem Bs.key (H : Bs g z s) (G : Good g (n+1)) (a : 1 ≤ z) (b : z ≤ n) : Key g s := by
  induction H with
  | here e => exact ((law_F e).mp (G _ a (by omega))).2.2.1
  | head e f => have := ref_K G a b e; exact ((law_S f).mp (G _ (by omega) (by omega))).2.2.2.1
  | node e _ ih => have := ref_N G a b e; exact ih (by omega) (by omega)
  | side e _ ih => have := ref_S G a b e; exact ih (by omega) (by omega)

/-- What the count uses. -/
structure CntL (W : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop where
  good : Good g (n+1)
  refs : ∀ m z, 1 ≤ m → m ≤ n → link (g m) = some z → ∀ i, z < i → i < m → z ≤ pt g i
  lab : ∀ m t z, 1 ≤ m → m ≤ n → g m = S t z → ∃ j < W, ∃ s, Bs g z s ∧ AncL g s j t

theorem CoreL.cnt (C : CoreL W g n) : CntL W g n := by
  refine ⟨C.good,C.refs,fun m t z a b e => ?_⟩
  have := ref_S C.good a b e
  obtain ⟨s,j,w1,w2⟩ := C.lab m t z a b e
  have lt := w1.lt C.good (by omega) (by omega)
  obtain ⟨l,L⟩ := key_lev C.good s (by omega) (by omega) (w1.key C.good (by omega) (by omega))
  have := C.wt s 0 l lt.1 (by omega) L fun _ h => by omega
  have := w2.lev L
  exact ⟨j,by omega,s,w1,w2⟩
theorem TameL.cnt (T : TameL W g n) : CntL W g n := by
  rcases T with C|⟨m,_,_,_,rfl,C,G,_,_,v,_⟩
  · exact C.cnt
  · have c := C.cnt
    refine ⟨G,fun i z a b e => ?_,fun i t z a b e => ?_⟩
    · rcases Nat.lt_or_ge i (m+2) with l|l
      · exact c.refs i z a (by omega) e
      · obtain rfl : i = m+2 := by omega
        rw [v] at e; cases e
    · rcases Nat.lt_or_ge i (m+2) with l|l
      · exact c.lab i t z a (by omega) e
      · obtain rfl : i = m+2 := by omega
        rw [v] at e; cases e

/-! ## The list -/

/-- The rows that row `m` can refer to. -/
def avail (g : ℕ → Kd) (m : ℕ) : Finset ℕ := (Finset.range m).filter fun z => ∀ i < m, z < i → z ≤ pt g i
theorem avail_mem : z ∈ avail g m ↔ z < m ∧ ∀ i < m, z < i → z ≤ pt g i := by simp [avail]
theorem avail_congr (E : ∀ i, 1 ≤ i → i < m → h i = g i) : avail h m = avail g m := by
  ext z; rw [avail_mem,avail_mem]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => ?_
  rw [pt_congr (E i (by omega) a)]
/-- The number of rows that row `m` closes. -/
def pops (g : ℕ → Kd) (m : ℕ) : ℕ := match link (g m) with
  | some z => ((avail g m).filter (z < ·)).card
  | none => 0
/-- The symbol of a row. -/
noncomputable def sym (g : ℕ → Kd) (m : ℕ) : ℕ := match g m with
  | B => 1 | R => 2 | N _ => 3 | K _ => 4 | F _ => 5 | V => 6
  | S t z => 7+sInf {j | ∃ s, Bs g z s ∧ AncL g s j t}
/-- The list of a tape. -/
noncomputable def codeL (g : ℕ → Kd) : ℕ → List ℕ
  | 0 => []
  | n+1 => codeL g n ++ (List.replicate (pops g (n+1)) 0 ++ [sym g (n+1)])

theorem sym_pos : sym g m ≠ 0 := by unfold sym; cases g m <;> simp
theorem CntL.idx (C : CntL W g n) (a : 1 ≤ m) (b : m ≤ n) (e : g m = S t z) :
    sInf {j | ∃ s, Bs g z s ∧ AncL g s j t} < W ∧ ∃ s, Bs g z s ∧ AncL g s (sInf {j | ∃ s, Bs g z s ∧ AncL g s j t}) t := by
  obtain ⟨j,l,w⟩ := C.lab m t z a b e
  exact ⟨(Nat.sInf_le (show j ∈ {j | ∃ s, Bs g z s ∧ AncL g s j t} from w)).trans_lt l,Nat.sInf_mem (s:={j | ∃ s, Bs g z s ∧ AncL g s j t}) ⟨j,w⟩⟩
theorem CntL.pre (C : CntL W g n) (l : m ≤ n) : CntL W g m :=
  ⟨C.good.mono (by omega),fun i z a b => C.refs i z a (by omega),fun i t z a b => C.lab i t z a (by omega)⟩
theorem code_mem : ∀ {n}, CntL W g n → ∀ x ∈ codeL g n, x < W+7
  | 0, _, x, h => by cases h
  | n+1, C, x, h => by
    unfold codeL at h
    rcases List.mem_append.mp h with h|h
    · exact code_mem (C.pre (Nat.le_succ n)) x h
    rcases List.mem_append.mp h with h|h
    · have := List.eq_of_mem_replicate h; omega
    · rw [List.mem_singleton.mp h]
      unfold sym
      cases e : g (n+1) with
      | S t z => have := (C.idx (by omega) le_rfl e).1; dsimp only; omega
      | _ => dsimp only; omega

theorem avail_succ (_ : CntL W g (m+1)) : (avail g (m+2)).card+pops g (m+1) ≤ (avail g (m+1)).card+1 := by
  have sub : avail g (m+2) ⊆ insert (m+1) ((avail g (m+1)).filter (· ≤ pt g (m+1))) := fun z h => by
    obtain ⟨a,b⟩ := avail_mem.mp h
    rw [Finset.mem_insert,Finset.mem_filter,avail_mem]
    rcases Nat.lt_succ_iff_lt_or_eq.mp a with c|c
    · exact .inr ⟨⟨c,fun i l => b i (by omega)⟩,b (m+1) (by omega) c⟩
    · exact .inl c
  have c1 := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  unfold pops
  cases e : link (g (m+1)) with
  | none => dsimp only; have := Finset.card_filter_le (avail g (m+1)) (· ≤ pt g (m+1)); omega
  | some z =>
    dsimp only
    rw [pt_link e] at c1
    have := Finset.card_filter_add_card_filter_not (s:=avail g (m+1)) (· ≤ z)
    simp only [not_le] at this
    omega
theorem code_avail : ∀ {n}, CntL W g n → (codeL g n).length+(avail g (n+1)).card ≤ 2*n+1
  | 0, _ => by simp [codeL,avail]
  | n+1, C => by
    have := code_avail (C.pre (Nat.le_succ n))
    have := avail_succ C
    simp only [codeL,List.length_append,List.length_replicate,List.length_singleton]
    show _+(avail g (n+2)).card ≤ _
    omega
/-- **At most `2n` numbers.** -/
theorem code_len (C : CntL W g n) : (codeL g n).length ≤ 2*n := by
  have := code_avail C
  have : 0 < (avail g (n+1)).card := Finset.card_pos.mpr ⟨n,avail_mem.mpr ⟨by omega,fun i a b => by omega⟩⟩
  omega

theorem code_last : (codeL g n).getLast? ≠ some 0 := by
  cases n with
  | zero => simp [codeL]
  | succ n => rw [codeL,← List.append_assoc,List.getLast?_concat]; exact fun h => sym_pos (Option.some.inj h)
theorem zeros_inj {X Y : List ℕ} (hX : X.getLast? ≠ some 0) (hY : Y.getLast? ≠ some 0) : ∀ {r q}, X ++ List.replicate r 0 = Y ++ List.replicate q 0 → r = q ∧ X = Y
  | 0, 0, e => by simpa using e
  | 0, q+1, e => by rw [List.replicate_succ',← List.append_assoc] at e; simp only [List.replicate_zero,List.append_nil] at e; rw [e,List.getLast?_concat] at hX; exact absurd rfl hX
  | r+1, 0, e => by rw [List.replicate_succ',← List.append_assoc] at e; simp only [List.replicate_zero,List.append_nil] at e; rw [← e,List.getLast?_concat] at hY; exact absurd rfl hY
  | r+1, q+1, e => by
    rw [List.replicate_succ',List.replicate_succ',← List.append_assoc,← List.append_assoc] at e
    obtain ⟨a,b⟩ := zeros_inj hX hY (List.append_cancel_right e)
    exact ⟨by omega,b⟩

theorem filter_inj {A : Finset ℕ} (ha : a ∈ A) (hb : b ∈ A) (e : (A.filter (a < ·)).card = (A.filter (b < ·)).card) : a = b := by
  have key : ∀ {a b : ℕ}, b ∈ A → a < b → (A.filter (b < ·)).card < (A.filter (a < ·)).card := fun {a b} hb l => by
    refine Finset.card_lt_card ⟨fun x h => ?_,fun s => ?_⟩
    · rw [Finset.mem_filter] at h ⊢; exact ⟨h.1,by omega⟩
    · have := s (Finset.mem_filter.mpr ⟨hb,l⟩)
      exact absurd (Finset.mem_filter.mp this).2 (by omega)
  rcases Nat.lt_trichotomy a b with c|c|c
  · have := key hb c; omega
  · exact c
  · have := key ha c; omega

/-- **The list determines the tape.** -/
theorem code_inj (z0 : h 0 = g 0) : ∀ {n}, CntL W g n → CntL W h n → codeL g n = codeL h n → ∀ i ≤ n, h i = g i
  | 0, _, _, _, i, l => by obtain rfl : i = 0 := by omega
                           exact z0
  | n+1, C, D, e, i, l => by
    unfold codeL at e
    rw [← List.append_assoc,← List.append_assoc] at e
    obtain ⟨e1,e2⟩ := List.append_inj' e rfl
    have e2 : sym g (n+1) = sym h (n+1) := by simpa using e2
    obtain ⟨e3,e4⟩ := zeros_inj code_last code_last e1
    have E := code_inj z0 (C.pre (Nat.le_succ n)) (D.pre (Nat.le_succ n)) e4
    rcases l.eq_or_lt with rfl|l
    swap
    · exact E i (by omega)
    have av : avail h (n+1) = avail g (n+1) := avail_congr fun i _ l => E i (by omega)
    have ref : ∀ {a b}, link (g (n+1)) = some a → link (h (n+1)) = some b → a = b := fun {a b} p q => by
      have lg := pt_lt (C.good (n+1) (by omega) (by omega)) (by omega)
      have lh := pt_lt (D.good (n+1) (by omega) (by omega)) (by omega)
      rw [pt_link p] at lg; rw [pt_link q] at lh
      unfold pops at e3
      rw [p,q,av] at e3
      exact filter_inj (avail_mem.mpr ⟨lg,fun i l1 l2 => C.refs _ _ (by omega) le_rfl p i l2 l1⟩)
        (av ▸ avail_mem.mpr ⟨lh,fun i l1 l2 => D.refs _ _ (by omega) le_rfl q i l2 l1⟩) e3
    cases p : g (n+1) <;> cases q : h (n+1) <;> first
      | rfl
      | (exfalso; unfold sym at e2; rw [p,q] at e2; dsimp only at e2; omega)
      | (have := ref (by rw [p]; rfl) (by rw [q]; rfl); rw [this])
    rename_i t z t' z'
    obtain rfl : z = z' := ref (by rw [p]; rfl) (by rw [q]; rfl)
    have rg := ref_S C.good (by omega) le_rfl p
    obtain ⟨_,s,w1,w2⟩ := C.idx (by omega) le_rfl p
    obtain ⟨_,s',w1',w2'⟩ := D.idx (by omega) le_rfl q
    have ie : sInf {j | ∃ s, Bs g z s ∧ AncL g s j t} = sInf {j | ∃ s, Bs h z s ∧ AncL h s j t'} := by
      unfold sym at e2; rw [p,q] at e2; dsimp only at e2; omega
    rw [← ie] at w2'
    have G := C.good.mono (show n+1 ≤ n+1+1 by omega)
    have w3 := w1.old G E (by omega) (by omega)
    obtain rfl := w3.unique w1'
    have lt := w1.lt G (by omega) (by omega)
    have w4 := w2.old G E (by omega) (by omega)
    rw [w4.unique w2']

/-! ## The number of lists -/

/-- The lists with at most `o` entries, all below `q`. -/
def strs (q : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | o+1 => insert [] ((Finset.range q ×ˢ strs q o).image fun p => p.1::p.2)
theorem strs_mem : ∀ {o} {l : List ℕ}, l.length ≤ o → (∀ x ∈ l, x < q) → l ∈ strs q o
  | 0, l, a, _ => by obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp a); exact Finset.mem_singleton_self _
  | o+1, [], _, _ => Finset.mem_insert_self _ _
  | o+1, x::l, a, b => by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x,l),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (b x (by simp)),?_⟩,rfl⟩)
    exact strs_mem (by simpa using a) fun y h => b y (by simp [h])
theorem strs_card (q : ℕ) : ∀ o, (strs q o).card ≤ (q+1)^o
  | 0 => by simp [strs]
  | o+1 => by
    refine (Finset.card_insert_le _ _).trans ?_
    have := (Finset.card_image_le (s:=Finset.range q ×ˢ strs q o) (f:=fun p => p.1::p.2))
    rw [Finset.card_product,Finset.card_range] at this
    have := Nat.mul_le_mul_left q (strs_card q o)
    have := Nat.one_le_pow o (q+1) (by omega)
    rw [show (q+1)^(o+1) = q*(q+1)^o+(q+1)^o by ring]; omega

/-- **Exponential bound**: a family of different tame tapes with `n` rows has at most `(W+8)^(2n)` members. -/
theorem tame_count {α : Type*} {A : Set α} {f : α → ℕ → Kd} (T : ∀ u ∈ A, TameL W (f u) n) {k0 : Kd} (z0 : ∀ u ∈ A, f u 0 = k0)
    (I : ∀ u ∈ A, ∀ v ∈ A, (∀ i ≤ n, f u i = f v i) → u = v) : A.Finite ∧ A.ncard ≤ (W+8)^(2*n) := by
  have m : ∀ u ∈ A, codeL (f u) n ∈ (strs (W+7) (2*n) : Set (List ℕ)) := fun u h => strs_mem (code_len (T u h).cnt) (code_mem (T u h).cnt)
  have inj : Set.InjOn (fun u => codeL (f u) n) A := fun u hu v hv e =>
    I u hu v hv (code_inj ((z0 u hu).trans (z0 v hv).symm) (T v hv).cnt (T u hu).cnt e.symm)
  refine ⟨Set.Finite.of_injOn m inj (Finset.finite_toSet _),(Set.ncard_le_ncard_of_injOn _ m inj (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]; exact strs_card (W+7) (2*n)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.tame_count
