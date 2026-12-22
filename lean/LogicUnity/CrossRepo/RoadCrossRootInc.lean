import LogicUnity.CrossRepo.RoadCrossRootLimitMember

/-!
# CROSS-ROOT: the increment operation for the level functions, and the word clause with membership

The limit lane ended with rank laws `G (offset G z + δ)` that had no names. For
`G = level a F b` the operation already exists in Codex's reading window
(`window_exists`, `named_ready`, A-R2404); this module connects it.

* `omegaLetter_copies`, `omega_factor`, `omega_chain`: the letter `omegaLetter h` is Codex's
  `finitePowerBlocks (h+1)`, hence in place in `factorRows` and in every chain reading base.
  This decides the statement the limit lane left open.
* `offset_shift`, `offset_window`: the index of a base inside one class.
* `increment_named`: for chain data, every base rank between the position and a finite point
  and every increment `ω ≤ δ` below the rank of the reading base, the value
  `level a F b (offset (level a F b) z + δ)` has an accepted name of root 0.
* `omega_twin`, `omega_named`: the literal twin for `δ = ω^(h+1)`.
* `segCode`, `segCode_spec`: a code for the words in one step, inverted by `SegE.ofNat`.
* `exprG`, `expr_same`, `exprG_law`: the program clause for closing rows over a word in one
  inscribed step, with the twin over a chain reading base.
* `exprG_chain`, `exprG_led`, `exprG_names`, `expr_first`: membership.
* `allCode6`, `all_law6`, `limitLaw_of_rest6`: the combined program.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {U V W B : Pat} {a b z : O}

/-! ## The letters `omegaLetter h` are in place in every chain base -/

theorem omegaLetter_len (h : ℕ) : (omegaLetter h).length = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [omegaLetter,List.length_append,ih]; rfl

theorem omegaLetter_copies (h : ℕ) : omegaLetter h = finitePowerBlocks (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [omegaLetter,finitePowerBlocks,RawTransientClosure.copies,← finitePowerBlocks,← ih,slot_eq,
      omegaLetter_len]
    simp [atomRows,mapRow,sh,nodeRow]
    omega

theorem omega_factor (h : ℕ) : InPlace factorRows (omegaLetter h) := by
  rw [omegaLetter_copies]
  exact finitePowerBlocks_place _

theorem factor_seqB (T : ℕ → Pat) (V : Pat) (n k : ℕ) : factorRows <+: seqB T V n k :=
  (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem omega_chain (T : ℕ → Pat) (V : Pat) (n k h : ℕ) :
    InPlace (seqB T V n k) (omegaLetter h) :=
  .pre (factor_seqB T V n k) (omega_factor h)
/-! ## The index of a base inside one class -/

/-- Bases between `zB` and a finite point above it have the same index up to a finite
amount, which every infinite increment absorbs. -/
theorem offset_shift {G : O → O} (nG : IsNormal G) (t : ℕ) {zB zU δ : O} (lo : zB ≤ zU)
    (hi : zU < G (offset G zB + t)) (hδ : ω ≤ δ) : offset G zU + δ = offset G zB + δ := by
  have e := class_eq nG t lo hi
  rw [← Ordinal.add_sub_cancel_of_le hδ,← add_assoc,← add_assoc,e]

/-- Two bases below the same point have the same index. -/
theorem offset_window {G : O → O} (nG : IsNormal G) {a zB : O} (lo : a ≤ zB)
    (hi : zB < nextOf G a) : offset G zB = offset G a := by
  have pz := next_spec nG zB
  have pa := next_spec nG a
  have eq : nextOf G zB = nextOf G a :=
    le_antisymm (pz.2 ⟨hi,pa.1.2⟩) (pa.2 ⟨lo.trans_lt pz.1.1,pz.1.2⟩)
  rw [← offset_next nG zB,← offset_next nG a] at eq
  exact nG.strictMono.injective eq

/-! ## The operation for `level a F b`: existence of the name, from the reading window -/

/-- **The increment operation, in existence form.** For chain data (position block `V` with its
initial row in place below `pb T n`, coefficient block `W` with its initial row in place in the
reading base `seqB T V n j`, that base in the window), every base rank `z` between the
position and a finite point, and every increment `δ` with `ω ≤ δ` below the rank of the
reading base: the value `level a F b (offset (level a F b) z + δ)` is the rank of Codex's
`windowTape`, which is in place below `pb T (n+1)`, and it has an accepted name of root 0. -/
theorem increment_named (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (initial V)) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (initial W)) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) {t : ℕ} {z δ : O} (lo : a ≤ z)
    (hz : z < sectionAfter F a b t) (hδ : ω ≤ δ) (lt : δ < rB F a n j) :
    ∃ ds c, Block (windowTape T (seqB T V n j) V W ds)
        (level a F b (offset (level a F b) z + δ)) ∧
      InPlace (pb T (n+1)) (ready (windowTape T (seqB T V n j) V W ds)) ∧
      nameChild T (0,c) = some (stem ++ windowTape T (seqB T V n j) V W ds) ∧
      accepts T (0,c) = true ∧ denotes T (0,c) (level a F b (offset (level a F b) z + δ)) := by
  obtain ⟨ds,_,hb,d⟩ := window_exists g hV dV hW dW ha hi lt
  obtain ⟨c,k⟩ := named_ready g hb d
  have nG := (linked_level hV hW g).normal
  have e : level a F b (offset (level a F b) z + δ) = sectionAfter F a b δ := by
    rw [offset_shift nG t lo hz hδ]
    rfl
  rw [e]
  exact ⟨ds,c,hb,d,k⟩

/-! ## The literal twin for the increment `ω^(h+1)` -/

theorem one_add_wpow (h : ℕ) : 1 + (ω:O)^(h+1) = (ω:O)^(h+1) := by
  apply Ordinal.one_add_of_omega0_le
  have x := wpow_mono (show 1 ≤ h+1 by omega)
  simpa using x

theorem le_wpow (h : ℕ) : ω ≤ (ω:O)^(h+1) := by
  have x := wpow_mono (show 1 ≤ h+1 by omega)
  simpa using x

/-- **The twin over a chain reading base is in place.** The index step with the letter
`omegaLetter h` over a reading base in the window is in place below the next self-position
base, and its rank is the `ω^(h+1)`-th point. -/
theorem omega_twin (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) (h : ℕ) :
    InPlace (pb T (n+1)) (seqB T V n j ++
        Product.placed (inscribe (atBlock V) W T) (omegaLetter h) (slot (seqB T V n j))) ∧
      Block (seqB T V n j ++
        Product.placed (inscribe (atBlock V) W T) (omegaLetter h) (slot (seqB T V n j)))
        (sectionAfter F a b ((ω:O)^(h+1))) := by
  refine ⟨letter_inplace g hV dV hW dW ha hi (omega_chain T V n j h),?_⟩
  have hX : Block (omegaLetter h) (1 + (ω:O)^(h+1)) := by
    rw [one_add_wpow]
    exact omegaLetter_block h
  have s := index_free g hV hW (seqB_block g hV n j) (rB_eps g a n j) (seqB_len T V n j)
    (ha.le.trans (rB_ge g a n j)) hi hX
  rwa [place_at,← img]

/-- The same as an accepted name. -/
theorem omega_named (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)])) (ha : a < zr F (n+1))
    (hi : rB F a n j < nextOf (level a F b) a) (h : ℕ) :
    ∃ c, nameChild T (0,c) = some (stem ++ layer (slot (seqB T V n j) - 3)
        (img T (seqB T V n j) V W) (omegaLetter h)) ∧ accepts T (0,c) = true ∧
      denotes T (0,c) (sectionAfter F a b ((ω:O)^(h+1))) := by
  have hX : Block (omegaLetter h) (1 + (ω:O)^(h+1)) := by
    rw [one_add_wpow]
    exact omegaLetter_block h
  exact letter_named g hV dV hW dW ha hi hX (omega_chain T V n j (h+1))
/-! ## A code for the words in one step -/

/-- A code that the limit lane's decoder `SegE.ofNat` inverts. -/
def segCode : SegE Unit → ℕ
  | .atom _ => 0
  | .cat x y => 4 * Nat.pair (segCode x) (segCode y) + 1
  | .rep x m => 4 * Nat.pair (segCode x) m + 2
  | .cap x => 4 * segCode x + 3

theorem segCode_spec : ∀ (e : SegE Unit) (f : ℕ), segCode e ≤ f →
    SegE.ofNat (fun _ => ()) f (segCode e) = e
  | .atom u, f, _ => by
    cases f <;> rfl
  | .cat x y, f, h => by
    cases f with
    | zero => simp [segCode] at h
    | succ f =>
      have m : (4 * Nat.pair (segCode x) (segCode y) + 1) % 4 = 1 := by omega
      have d : (4 * Nat.pair (segCode x) (segCode y) + 1) / 4 =
          Nat.pair (segCode x) (segCode y) := by omega
      have l1 := Nat.left_le_pair (segCode x) (segCode y)
      have l2 := Nat.right_le_pair (segCode x) (segCode y)
      rw [segCode] at h
      rw [segCode,SegE.ofNat,m,d]
      simp only [Nat.unpair_pair]
      rw [segCode_spec x f (by omega),segCode_spec y f (by omega)]
  | .rep x k, f, h => by
    cases f with
    | zero => simp [segCode] at h
    | succ f =>
      have m : (4 * Nat.pair (segCode x) k + 2) % 4 = 2 := by omega
      have d : (4 * Nat.pair (segCode x) k + 2) / 4 = Nat.pair (segCode x) k := by omega
      have l1 := Nat.left_le_pair (segCode x) k
      rw [segCode] at h
      rw [segCode,SegE.ofNat,m,d]
      simp only [Nat.unpair_pair]
      rw [segCode_spec x f (by omega)]
  | .cap x, f, h => by
    cases f with
    | zero => simp [segCode] at h
    | succ f =>
      have m : (4 * segCode x + 3) % 4 = 3 := by omega
      have d : (4 * segCode x + 3) / 4 = segCode x := by omega
      rw [segCode] at h
      rw [segCode,SegE.ofNat,m,d]
      simp only
      rw [segCode_spec x f (by omega)]

/-! ## The program clause for words in one inscribed step -/

section program

/-- The twin: the index step with the letter `omegaLetter h` over a chain reading base. -/
def xTwin (p q : Src) (m k h : ℕ) : Pat :=
  stem ++ (gBase p m k ++ Product.placed (gStep p q) (omegaLetter h) (slot (gBase p m k)))

/-- One attempt: sources `p`, `q`, a reading base `gBase p m k`, a number `t` of steps and a
word `e`. -/
def tryX (P : Pat) (n : ℕ) (p q : Src) (m k t : ℕ) (e : SegE Unit) : Option Address :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) ∧
      goodBase (baseOf P) n = true then
    (transFirst n (stem ++ baseOf P)).bind fun iz =>
    (transFirst n (stem ++ Src.im4 epsStep p)).bind fun ia =>
    (transFirst n (stem ++ gBase p m k)).bind fun ib =>
    (transFirst n (gSeq p q m k t)).bind fun it =>
      if (ltName epsStep iz ib = false ∨ (lvOK p q m k = true ∧ ltName epsStep iz ia = false)) ∧
          ltName epsStep iz it = true then
        transFirst n (xTwin p q m k e.ht)
      else none
  else none

def bodyX (P : Pat) (n c : ℕ) : Option Address :=
  tryX P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1
    c.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
    (SegE.ofNat (fun _ => ()) c.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2
      c.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2)

/-- **The program for closing rows over a word in one inscribed step.** -/
def exprG : LimitCode := fun P n _ => firstSome (bodyX P n) n

end program

/-- **Equal ranks.** The closing row over any word in the inscribed step of two sources, over
an epsilon base `U`, has the rank of the twin over the reading base `gBase p m k`, as soon as
the rank of `U` lies below a finite sequence over the reading base and above the reading base
(or, in the position-led case, above the position). -/
theorem expr_same {p q : Src} {m k t : ℕ} {e : SegE Unit} {z y w : O}
    (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) (hU : Block U z)
    (eU : (ω:O)^z = z) (lU : 0 < U.length) (ry : HasRankRaw (gSeq p q m k t) y) (hy : z < y)
    (lo : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m k ≤ z ∨
      (lvOK p q m k = true ∧ p.term.rank (fun a => ε_ a) ≤ z))
    (rw' : HasRankRaw (xTwin p q m k e.ht) w) :
    HasRankRaw (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) w := by
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  have j := linked_level hV hW g
  have hB : Block (gBase p m k) _ := seqB_block g hV m k
  have eB := rB_eps g (p.term.rank (fun a => ε_ a)) m k
  have lB := seqB_len epsStep (Src.im4 epsStep p) m k
  obtain rfl := hasRankRaw_unique ry (jump_seq j hB eB lB t).rank
  have key : offset (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
        (q.term.rank (fun a => ε_ a))) z + (ω:O)^(e.ht+1) =
      offset (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
        (q.term.rank (fun a => ε_ a)))
        (rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m k) + (ω:O)^(e.ht+1) := by
    rcases lo with lo|⟨ok,lo⟩
    · exact offset_shift j.normal t lo hy (le_wpow _)
    · obtain ⟨rfl,hp,k',hq,km⟩ := lvOK_spec ok
      obtain ⟨_,_,_,_,ha,hi⟩ := led_data hp hq km
      have ow := offset_window j.normal (ha.le.trans (rB_ge g _ m 0)) hi
      rw [ow] at hy ⊢
      exact offset_shift j.normal t lo hy (le_wpow _)
  obtain ⟨c1,_⟩ := expr_twin j e hU eU lU
  obtain ⟨_,c2⟩ := expr_twin j e hB eB lB
  obtain rfl := hasRankRaw_unique rw' c2.rank
  rw [← key]
  exact c1.rank

/-- Soundness of one attempt, on every valid ranked input. -/
theorem tryX_sound {p q : Src} {m k t n : ℕ} {e : SegE Unit} {P : Pat} {i : Address} {x : O}
    (tg : Target P x) (h : tryX P n p q m k t e = some i) : denotes epsStep i x := by
  have g := epsilon_jump
  unfold tryX at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) ∧
      goodBase (baseOf P) n = true
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP,gb⟩ := c
  obtain ⟨iz,hz,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ia,hia,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ib,hib,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨it,hit,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases d : (ltName epsStep iz ib = false ∨
      (lvOK p q m k = true ∧ ltName epsStep iz ia = false)) ∧ ltName epsStep iz it = true
  swap
  · rw [if_neg d] at h
    cases h
  rw [if_pos d] at h
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨z,hU,eU,lU⟩ := goodBase_sound gb
  obtain ⟨_,_,z',rz,fz,_⟩ := transFirst_sound hz
  obtain ⟨_,_,a',ra,fa,_⟩ := transFirst_sound hia
  obtain ⟨_,_,zB,rb,fb,_⟩ := transFirst_sound hib
  obtain ⟨_,_,y,ry,fy,_⟩ := transFirst_sound hit
  obtain ⟨_,_,w,rw',fw,_⟩ := transFirst_sound h
  obtain rfl := hasRankRaw_unique hU.rank rz
  obtain rfl := hasRankRaw_unique hV.rank ra
  have hB : Block (gBase p m k) _ := seqB_block g hV m k
  obtain rfl := hasRankRaw_unique hB.rank rb
  have hy := (comparison g fz.1 fy.1).mp d.2
  have no : ∀ {j : Address} {u : O}, denotes epsStep j u → ltName epsStep iz j = false → u ≤ z := by
    intro j u dj f
    exact le_of_not_gt fun lt => by
      have x := (comparison g fz.1 dj).mpr lt
      rw [f] at x
      cases x
  have lo : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) m k ≤ z ∨
      (lvOK p q m k = true ∧ p.term.rank (fun a => ε_ a) ≤ z) := by
    rcases d.1 with d1|⟨ok,d1⟩
    · exact .inl (no fb.1 d1)
    · exact .inr ⟨ok,no fa.1 d1⟩
  have rP := expr_same (e:=e) lp lq hU eU lU ry hy lo rw'
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact fw.1

theorem exprG_safe {P : Pat} {x : O} (tg : Target P x) {n : ℕ} {s : Answers}
    {i : Address} (h : exprG P n s = some i) : denotes epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryX_sound tg hc

/-- **The class.** A closing row over a word in the inscribed step of two sources, over a base
that passes the base test and is a composite input, such that for some reading base of the
chain at the same position: the reading base, a finite sequence over it and the twin are
composite inputs, and the rank of the given base lies below the rank of that finite sequence
and above the rank of the reading base (or, position-led, above the rank of the position). -/
def ExprG (P : Pat) : Prop :=
  ∃ (U : Pat) (p q : Src) (m k t n₀ : ℕ) (e : SegE Unit) (z zB y : O),
    p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
    P = stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U)) ∧ goodBase U n₀ = true ∧
    CompositeInput (stem ++ U) ∧ CompositeInput (stem ++ gBase p m k) ∧
    CompositeInput (gSeq p q m k t) ∧ CompositeInput (xTwin p q m k e.ht) ∧
    HasRankRaw (stem ++ U) z ∧ HasRankRaw (stem ++ gBase p m k) zB ∧
    HasRankRaw (gSeq p q m k t) y ∧ z < y ∧
    (zB ≤ z ∨ (lvOK p q m k = true ∧ p.term.rank (fun a => ε_ a) ≤ z))

theorem exprG_solves {P : Pat} (K : ExprG P) :
    ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, (exprG P n s).isSome = true := by
  obtain ⟨U,p,q,m,k,t,n₀,e,z,zB,y,lp,lq,eP,gb,cU,cB,cS,cT,rz,rb,ry,hi,lo⟩ := K
  have g := epsilon_jump
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨n1,iz,h1⟩ := transFirst_domain.mpr cU
  obtain ⟨n2,ia,h2⟩ := transFirst_domain.mpr (goodBase_src lp).2
  obtain ⟨n3,ib,h3⟩ := transFirst_domain.mpr cB
  obtain ⟨n4,it,h4⟩ := transFirst_domain.mpr cS
  obtain ⟨n5,iw,h5⟩ := transFirst_domain.mpr cT
  obtain ⟨_,_,z',rz',fz,_⟩ := transFirst_sound h1
  obtain ⟨_,_,a',ra,fa,_⟩ := transFirst_sound h2
  obtain ⟨_,_,zB',rb',fb,_⟩ := transFirst_sound h3
  obtain ⟨_,_,y',ry',fy,_⟩ := transFirst_sound h4
  obtain rfl := hasRankRaw_unique rz rz'
  obtain rfl := hasRankRaw_unique hV.rank ra
  obtain rfl := hasRankRaw_unique rb rb'
  obtain rfl := hasRankRaw_unique ry ry'
  have no : ∀ {j : Address} {u : O}, denotes epsStep j u → u ≤ z → ltName epsStep iz j = false := by
    intro j u dj le
    cases e : ltName epsStep iz j with
    | false => rfl
    | true => exact absurd ((comparison g fz.1 dj).mp e) (not_lt.mpr le)
  have cmp1 : ltName epsStep iz ib = false ∨
      (lvOK p q m k = true ∧ ltName epsStep iz ia = false) := by
    rcases lo with lo|⟨ok,lo⟩
    · exact .inl (no fb.1 lo)
    · exact .inr ⟨ok,no fa.1 lo⟩
  have cmp2 : ltName epsStep iz it = true := (comparison g fz.1 fy.1).mpr hi
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  let c := Nat.pair p.code (Nat.pair q.code (Nat.pair m (Nat.pair k (Nat.pair t (segCode e)))))
  refine ⟨max (max (max n1 n2) (max n3 n4)) (max (max n5 n₀) (c+1)),fun n hn s => ?_⟩
  have l1 : n1 ≤ n := by omega
  have l2 : n2 ≤ n := by omega
  have l3 : n3 ≤ n := by omega
  have l4 : n4 ≤ n := by omega
  have l5 : n5 ≤ n := by omega
  have l0 : n₀ ≤ n := by omega
  refine firstSome_hits (c:=c) ?_ (by omega)
  unfold bodyX
  simp only [c,Nat.unpair_pair]
  rw [Src.ofNat_code p _ le_rfl,Src.ofNat_code q _ le_rfl,segCode_spec e _ le_rfl]
  unfold tryX
  rw [bU,if_pos ⟨lp,lq,eP,goodBase_mono l0 gb⟩,transFirst_mono l1 h1,transFirst_mono l2 h2,
    transFirst_mono l3 h3,transFirst_mono l4 h4]
  change (if (ltName epsStep iz ib = false ∨
      (lvOK p q m k = true ∧ ltName epsStep iz ia = false)) ∧ ltName epsStep iz it = true then
    transFirst n (xTwin p q m k e.ht) else none).isSome = true
  rw [if_pos ⟨cmp1,cmp2⟩,transFirst_mono l5 h5]
  rfl

/-- **The program is a limit law on its class.** -/
theorem exprG_law : LimitLawOn ExprG exprG :=
  ⟨fun _ _ tg _ _ _ _ _ h => exprG_safe tg h,
    fun _ _ _ _ K => by
      obtain ⟨k,h⟩ := exprG_solves K
      exact ⟨k,fun n hn s _ _ => h n hn s⟩⟩

/-! ## Membership -/

/-- **Membership from chain data.** Any word `e`; the twin over any reading base
`seqB (im4 p) n j` in the window with the coefficient in place in it; any tested composite
base whose rank lies between that reading base and a finite sequence over it. -/
theorem exprG_chain {p q : Src} {m n j t n₀ : ℕ} {z y : O} (e : SegE Unit)
    (hp : p.lv4 = some m) (mn : m ≤ n) (lq : q.lv4.isSome = true)
    (dW : InPlace (seqB epsStep (Src.im4 epsStep p) n j)
      (Src.im4 epsStep q ++ [nodeRow 3 (slot (Src.im4 epsStep q))]))
    (ha : p.term.rank (fun a => ε_ a) < zr (fun a => ε_ a) (n+1))
    (hi : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) n j <
      nextOf (level (p.term.rank (fun a => ε_ a)) (fun a => ε_ a)
        (q.term.rank (fun a => ε_ a))) (p.term.rank (fun a => ε_ a)))
    (gb : goodBase U n₀ = true) (cU : CompositeInput (stem ++ U))
    (rz : HasRankRaw (stem ++ U) z)
    (lo : rB (fun a => ε_ a) (p.term.rank (fun a => ε_ a)) n j ≤ z)
    (ry : HasRankRaw (gSeq p q n j t) y) (hy : z < y) :
    ExprG (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) := by
  have g := epsilon_jump
  obtain ⟨hV,_,_,d,_⟩ := Src.spec4 g p m hp
  have dV := pb_keep g mn d
  obtain ⟨hW,_⟩ := src_base lq
  have sI := (twinSeq g hV dV hW dW ha hi t).1
  have tI := (omega_twin g hV dV hW dW ha hi e.ht).1
  exact ⟨U,p,q,n,j,t,n₀,e,z,_,y,by rw [hp]; rfl,lq,rfl,gb,cU,(goodBase_seq hp n j mn).2,
    .old (Covered.path (reached_of_inplace g (n+1) sI)),
    .old (Covered.path (reached_of_inplace g (n+1) tI)),
    rz,(seqB_block g hV n j).rank,ry,hy,.inl lo⟩

/-- **Membership, explicit.** Position-led sources (`lv4 q ≤ lv4 p`), ANY word `e` in the
inscribed step and its closings, and any base that passes the base test, is a composite input
and has rank between the rank of the position and some finite point. -/
theorem exprG_led {p q : Src} {m k' t n₀ : ℕ} {z : O} (e : SegE Unit) (hp : p.lv4 = some m)
    (hq : q.lv4 = some k') (km : k' ≤ m) (gb : goodBase U n₀ = true)
    (cU : CompositeInput (stem ++ U)) (rz : HasRankRaw (stem ++ U) z)
    (lo : p.term.rank (fun a => ε_ a) ≤ z)
    (hi : z < sectionAfter (fun a => ε_ a) (p.term.rank (fun a => ε_ a))
      (q.term.rank (fun a => ε_ a)) t) :
    ExprG (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) := by
  have g := epsilon_jump
  obtain ⟨hV,dV,hW,dW,ha,hw⟩ := led_data hp hq km
  obtain ⟨sI,sB⟩ := twinSeq g hV dV hW dW ha hw t
  have tI := (omega_twin g hV dV hW dW ha hw e.ht).1
  have ok : lvOK p q m 0 = true := by
    unfold lvOK
    rw [hp,hq]
    simp [km]
  exact ⟨U,p,q,m,0,t,n₀,e,z,_,_,by rw [hp]; rfl,by rw [hq]; rfl,rfl,gb,cU,
    (goodBase_seq hp m 0 le_rfl).2,.old (Covered.path (reached_of_inplace g (m+1) sI)),
    .old (Covered.path (reached_of_inplace g (m+1) tI)),rz,
    (seqB_block g hV m 0).rank,sB.rank,hi,.inr ⟨ok,lo⟩⟩

/-- **The clause runs to a name on its explicit class.** For position-led sources, any word
and any tested composite base with rank between the position and a finite point: the parent
is a target, and from some fuel on the program returns a name of its rank. -/
theorem exprG_names {p q : Src} {m k' t n₀ : ℕ} {z : O} (e : SegE Unit) (hp : p.lv4 = some m)
    (hq : q.lv4 = some k') (km : k' ≤ m) (gb : goodBase U n₀ = true)
    (cU : CompositeInput (stem ++ U)) (rz : HasRankRaw (stem ++ U) z)
    (lo : p.term.rank (fun a => ε_ a) ≤ z)
    (hi : z < sectionAfter (fun a => ε_ a) (p.term.rank (fun a => ε_ a))
      (q.term.rank (fun a => ε_ a)) t) :
    ∃ x, Target (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) x ∧
      x = sectionAfter (fun a => ε_ a) (p.term.rank (fun a => ε_ a))
        (q.term.rank (fun a => ε_ a)) ((ω:O)^(e.ht+1)) ∧
      ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, ∃ i,
        exprG (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) n s = some i ∧
          denotes epsStep i x := by
  have g := epsilon_jump
  obtain ⟨hV,dV,hW,dW,ha,hw⟩ := led_data hp hq km
  obtain ⟨sI,sB⟩ := twinSeq g hV dV hW dW ha hw t
  obtain ⟨tI,tB⟩ := omega_twin g hV dV hW dW ha hw e.ht
  obtain ⟨zU,hU,eU,lU⟩ := goodBase_sound gb
  obtain rfl := hasRankRaw_unique hU.rank rz
  have ok : lvOK p q m 0 = true := by
    unfold lvOK
    rw [hp,hq]
    simp [km]
  have lp : p.lv4.isSome = true := by rw [hp]; rfl
  have lq : q.lv4.isSome = true := by rw [hq]; rfl
  have rP := expr_same (e:=e) (m:=m) (k:=0) (t:=t) lp lq hU eU lU sB.rank hi
    (.inr ⟨ok,lo⟩) tB.rank
  obtain ⟨nT,iT,hT⟩ := transFirst_domain.mpr
    (.old (Covered.path (reached_of_inplace g (m+1) tI)))
  obtain ⟨_,_,x',rx',_,ltx⟩ := transFirst_sound hT
  obtain rfl := hasRankRaw_unique rx' tB.rank
  have tg : Target (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))) _ :=
    ⟨(expr_twin (linked_level hV hW g) e hU eU lU).1.root.valid,rP,ltx⟩
  obtain ⟨k₀,h⟩ := exprG_solves (exprG_led e hp hq km gb cU hU.rank lo hi)
  refine ⟨_,tg,rfl,k₀,fun n hn s => ?_⟩
  obtain ⟨i,ei⟩ := Option.isSome_iff_exists.mp (h n hn s)
  exact ⟨i,ei,exprG_safe tg ei⟩

/-- **The smallest family.** Over the Mixed tape `move seed seed` (the base of the tape that
`transFirst` misses), the closing row over EVERY word in the first inscribed step and its
closings is named by the program from some fuel on; its rank is the `ω^(ht e + 1)`-th point of
`level C ε C` after `C`. For `e` the single step this is the missed tape itself. -/
theorem expr_first (e : SegE Unit) :
    ∃ x, Target (stem ++ closeAt (mRows epsStep)
        (e.den (fun _ => gStep .seed .seed) (slot (mRows epsStep)))) x ∧
      x = sectionAfter (fun a => ε_ a) coreBound coreBound ((ω:O)^(e.ht+1)) ∧
      ∃ k₀, ∀ n ≥ k₀, ∀ s : Answers, ∃ i,
        exprG (stem ++ closeAt (mRows epsStep)
          (e.den (fun _ => gStep .seed .seed) (slot (mRows epsStep)))) n s = some i ∧
          denotes epsStep i x := by
  have g := epsilon_jump
  have j := linked_level factor_block factor_block g
  have sr : Src.seed.term.rank (fun a => ε_ a) = coreBound := seed_rank g
  have rcg : recognized epsStep (stem ++ mRows epsStep) = true := by
    rw [mRows_tape]
    exact Option.isSome_iff_exists.mpr ⟨_,Mixed.Normal.describe_out g first_legal⟩
  have rz : HasRankRaw (stem ++ mRows epsStep) (first.rank (fun a => ε_ a)) := by
    rw [mRows_tape]
    exact (Mixed.literal g first first_legal).2
  have lo : Src.seed.term.rank (fun a => ε_ a) ≤ first.rank (fun a => ε_ a) := by
    rw [sr,first_rank g]
    exact (next_spec j.normal coreBound).1.1.le
  have hi : first.rank (fun a => ε_ a) < sectionAfter (fun a => ε_ a)
      (Src.seed.term.rank (fun a => ε_ a)) (Src.seed.term.rank (fun a => ε_ a)) (1:ℕ) := by
    rw [sr,first_rank g,← offset_next j.normal coreBound]
    have h := (section_normal g.normal g.eps coreBound coreBound).strictMono
      (show (0:O) < ((1:ℕ):O) by norm_num)
    change level coreBound _ coreBound (offset (level coreBound _ coreBound) coreBound + 0) < _ at h
    rwa [add_zero] at h
  have r := exprG_names (U:=mRows epsStep) (p:=.seed) (q:=.seed) (m:=0) (k':=0) (t:=1) e rfl rfl
    le_rfl (goodBase_mixed rcg 0) (.old (Covered.mixed rcg)) rz lo hi
  rwa [sr] at r

/-! ## The combined program -/

def allCode6 : LimitCode := orCode allCode5 exprG

def Covered6 (P : Pat) : Prop := Covered5 P ∨ ExprG P

theorem all_law6 : LimitLawOn Covered6 allCode6 := all_law5.or exprG_law

theorem limitLaw_of_rest6 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered6 P) f) :
    LimitLaw (orCode allCode6 f) := by
  refine limitLaw_iff.mpr ((all_law6.or h).mono fun P n => ?_)
  by_cases c : Covered6 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.offset_shift
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.increment_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_twin
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omega_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.segCode_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.expr_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exprG_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exprG_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exprG_led
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exprG_names
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.expr_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law6
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest6
