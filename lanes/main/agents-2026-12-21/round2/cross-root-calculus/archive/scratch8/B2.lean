import LogicUnity.CrossRepo.RoadCrossRootCalcChain

/-!
# CROSS-ROOT: the closed class on sources built from the seed by `move`
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U V W Y D B X : Pat} {a b z : O} {i m : ℕ}

/-! ## Ordinal lemmas -/

theorem mul_omega_lt {x : O} (e : (ω:O)^x = x) (h : b < x) : b * ω < x := by
  have h' : b < (ω:O)^x := by rwa [e]
  obtain ⟨c,cx,hc⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt (eps_limit e)).mp h'
  have s : (ω:O)^(c+1) < (ω:O)^x :=
    (isNormal_opow one_lt_omega0).strictMono ((eps_limit e).add_one_lt cx)
  rw [e] at s
  refine lt_of_le_of_lt ?_ s
  rw [opow_add,opow_one]
  exact mul_le_mul_left hc.le ω

/-- Below a point of the first level at a higher position. -/
theorem under_fixed (v : IsNormal F) (e : EpsilonRange F) {c d x ζ : O} (hc : c < x)
    (hζ : ζ ∈ Set.range (firstLevel F x)) (hd : d < ζ) (cz : c < ζ) :
    nextOf (level c F d) c < ζ := by
  obtain ⟨u,hu⟩ := hζ
  have eps : (ω:O)^ζ = ζ := by
    rw [← hu]
    exact (e.atLevel v x 1) u
  have fixed := prior_fixed v e hc ⟨u,hu⟩ hd
  have nG := level_normal v e c d
  have le : nextOf (level c F d) c ≤ level c F d (c+1) :=
    (next_spec nG c).2 ⟨(lt_add_one _).trans_le nG.strictMono.le_apply,_,rfl⟩
  exact le.trans_lt ((nG.strictMono ((eps_limit eps).add_one_lt cz)).trans_eq fixed)

/-! ## One step of the class -/

/-- The coefficient block is in place below a reading base of larger rank. -/
theorem coef_ready (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (dW : InPlace (pb T (n+1)) (W ++ [nodeRow 3 (slot W)])) (lt : b < rB F a n (j+1)) :
    InPlace (seqB T V n (j+1)) (W ++ [nodeRow 3 (slot W)]) :=
  inplace_of_ranks (pb_block g (n+1)) (seqB_inplace g hV n dV j) dW (seqB_block g hV n (j+1))
    hW.first (mul_omega_lt (rB_eps g a n (j+1)) lt)

/-- One move of the class: position block `V`, coefficient block `W`, over the reading base
with `j` segments, where rank `W` < rank of the base < rank of the move. -/
theorem class_step (g : Jumps T F) {n j : ℕ} (hV : Block V a)
    (dV : InPlace (pb T n) (V ++ [nodeRow 3 (slot V)])) (hW : Block W b)
    (ha : a < zr F (n+1)) (hb : b < zr F (n+1+1)) (lt : b < rB F a n j)
    (hi : rB F a n j < nextOf (level a F b) a)
    (dW : InPlace (seqB T V n j) (W ++ [nodeRow 3 (slot W)]))
    (bx : ∀ a', a < a' → a' < zr F (n+1) → b < nextOf (level a' F 1) (zr F (n+1))) :
    Block (img T (seqB T V n j) V W) (nextOf (level a F b) a) ∧
      zr F (n+1) ≤ nextOf (level a F b) a ∧ nextOf (level a F b) a < zr F (n+1+1) ∧
      InPlace (pb T (n+1)) (img T (seqB T V n j) V W ++
        [nodeRow 3 (slot (img T (seqB T V n j) V W))]) ∧
      nextOf (level a F b) a < rB F a n (j+1) ∧
      ∀ a', a < a' → a' < zr F (n+1) →
        nextOf (level a F b) a < nextOf (level a' F 1) (zr F (n+1)) := by
  have v := g.normal
  have e := g.eps
  obtain ⟨s1,s2,s3,s4,_,_⟩ := tower_step g hV dV hW ha hb hi dW
  refine ⟨s1,s2,s3,s4,?_,?_⟩
  · rw [rB_succ]
    have ge := rB_ge g a n j
    exact next_below v e lt ((ha.trans_le ge).trans
      (next_spec (level_normal v e a (rB F a n j)) (rB F a n j)).1.1)
  · intro a' h1 h2
    have sp := next_spec (level_normal v e a' 1) (zr F (n+1))
    exact under_fixed v e h1 sp.1.2 (bx a' h1 h2) ((ha.trans sp.1.1))

/-! ## The class -/

namespace Src

/-- `q` is a move whose position has the rank of `p`. -/
def sameR (p : Src) : Src → Bool
  | .seed => false
  | .mv p2 _ => p.term.exactEq p2.term

/-- `q` is a move whose position has smaller rank than `p`. -/
def lessR (p : Src) : Src → Bool
  | .seed => false
  | .mv p2 _ => p2.term.exactLt p.term

/-- The level. A move is admitted when its coefficient is at most as deep as its position, or
is one level deeper and is a move at a position of the same or of smaller rank. -/
def lv4 : Src → Option ℕ
  | .seed => some 0
  | .mv p q =>
    match lv4 p, lv4 q with
    | some n, some k =>
      if k ≤ n then some (n+1)
      else if k = n+1 ∧ (sameR p q = true ∨ lessR p q = true) then some (n+1) else none
    | _, _ => none

/-- The number of reading segments under the image. -/
def ht4 : Src → ℕ
  | .seed => 0
  | .mv p q =>
    match lv4 p, lv4 q with
    | some n, some k => if k ≤ n then 0 else if sameR p q = true then ht4 q + 1 else 1
    | _, _ => 0

/-- The image. -/
def im4 (T : ℕ → Pat) : Src → Pat
  | .seed => factorRows
  | .mv p q =>
    img T (seqB T (im4 T p) ((lv4 p).getD 0) (ht4 (.mv p q))) (im4 T p) (im4 T q)

variable {p q : Src} {n k : ℕ}

theorem lv4_mv {m : ℕ} (h : (Src.mv p q).lv4 = some m) :
    ∃ n k, p.lv4 = some n ∧ q.lv4 = some k ∧ m = n+1 ∧
      (k ≤ n ∨ (¬ k ≤ n ∧ k = n+1 ∧ sameR p q = true) ∨
        (¬ k ≤ n ∧ k = n+1 ∧ ¬ sameR p q = true ∧ lessR p q = true)) := by
  rw [lv4] at h
  cases hp : p.lv4 with
  | none => simp [hp] at h
  | some n =>
    cases hq : q.lv4 with
    | none => simp [hp,hq] at h
    | some k =>
      simp only [hp,hq] at h
      by_cases c : k ≤ n
      · rw [if_pos c] at h
        exact ⟨n,k,rfl,rfl,(Option.some.inj h).symm,.inl c⟩
      · rw [if_neg c] at h
        by_cases d : k = n+1 ∧ (sameR p q = true ∨ lessR p q = true)
        · rw [if_pos d] at h
          refine ⟨n,k,rfl,rfl,(Option.some.inj h).symm,.inr ?_⟩
          by_cases s : sameR p q = true
          · exact .inl ⟨c,d.1,s⟩
          · exact .inr ⟨c,d.1,s,d.2.resolve_left s⟩
        · rw [if_neg d] at h
          cases h

theorem ht4_led (hp : p.lv4 = some n) (hq : q.lv4 = some k) (c : k ≤ n) :
    (Src.mv p q).ht4 = 0 := by
  rw [ht4,hp,hq]
  exact if_pos c

theorem ht4_same (hp : p.lv4 = some n) (hq : q.lv4 = some k) (c : ¬ k ≤ n)
    (s : sameR p q = true) : (Src.mv p q).ht4 = q.ht4 + 1 := by
  rw [ht4,hp,hq]
  simp only [if_neg c,if_pos s]

theorem ht4_less (hp : p.lv4 = some n) (hq : q.lv4 = some k) (c : ¬ k ≤ n)
    (s : ¬ sameR p q = true) : (Src.mv p q).ht4 = 1 := by
  rw [ht4,hp,hq]
  simp only [if_neg c,if_neg s]

theorem im4_mv (T : ℕ → Pat) (hp : p.lv4 = some n) :
    im4 T (.mv p q) = img T (seqB T (im4 T p) n (Src.mv p q).ht4) (im4 T p) (im4 T q) := by
  rw [im4,hp]
  rfl

/-- What a move provides to a move above it: the rank lies strictly between the ranks of the
reading bases with `ht4` and `ht4 + 1` segments at its own position, and below the first
point of every higher position of the level. -/
def Tw4 (F : O → O) (p s : Src) (n : ℕ) : Prop :=
  rB F (p.term.rank F) n s.ht4 < s.term.rank F ∧
  s.term.rank F < rB F (p.term.rank F) n (s.ht4+1) ∧
  ∀ a', p.term.rank F < a' → a' < zr F (n+1) →
    s.term.rank F < nextOf (level a' F 1) (zr F (n+1))

/-- **The recursion on the closed class.** -/
theorem spec4 (g : Jumps T F) : ∀ (s : Src) (m : ℕ), s.lv4 = some m →
    Block (im4 T s) (s.term.rank F) ∧ zr F m ≤ s.term.rank F ∧ s.term.rank F < zr F (m+1) ∧
      InPlace (pb T m) (im4 T s ++ [nodeRow 3 (slot (im4 T s))]) ∧
      ∀ p q n, s = .mv p q → p.lv4 = some n → Tw4 F p s n
  | .seed, m, h => by
    obtain rfl : 0 = m := Option.some.inj h
    refine ⟨(Mixed.exact g .seed trivial).block,(seed_rank g).ge,?_,?_,?_⟩
    · rw [show Src.seed.term = Mixed.seed from rfl,seed_rank g]
      exact zr_lt g 0
    · rw [pb_zero]
      exact seed_inplace g.toSegment
    · intro p q n h
      cases h
  | .mv p q, m, h => by
    obtain ⟨n,k,hp,hq,rfl,cs⟩ := lv4_mv h
    obtain ⟨bp,lop,hip,dp,_⟩ := spec4 g p n hp
    obtain ⟨bq,loq,hiq,dq,tq⟩ := spec4 g q k hq
    have v := g.normal
    have e := g.eps
    have mr := term_rank g p q
    have one : 1 < q.term.rank F := strong.trans_le ((zr_mono g (Nat.zero_le k)).trans loq)
    have fin : ∀ j, (Src.mv p q).ht4 = j → q.term.rank F < zr F (n+1+1) →
        q.term.rank F < rB F (p.term.rank F) n j →
        rB F (p.term.rank F) n j <
          nextOf (level (p.term.rank F) F (q.term.rank F)) (p.term.rank F) →
        InPlace (seqB T (im4 T p) n j) (im4 T q ++ [nodeRow 3 (slot (im4 T q))]) →
        (∀ a', p.term.rank F < a' → a' < zr F (n+1) →
          q.term.rank F < nextOf (level a' F 1) (zr F (n+1))) →
        Block (im4 T (.mv p q)) ((Src.mv p q).term.rank F) ∧
          zr F (n+1) ≤ (Src.mv p q).term.rank F ∧ (Src.mv p q).term.rank F < zr F (n+1+1) ∧
          InPlace (pb T (n+1)) (im4 T (.mv p q) ++ [nodeRow 3 (slot (im4 T (.mv p q)))]) ∧
          ∀ p0 q0 n0, Src.mv p q = .mv p0 q0 → p0.lv4 = some n0 → Tw4 F p0 (.mv p q) n0 := by
      intro j hj hb lt hi dW bx
      obtain ⟨s1,s2,s3,s4,s5,s6⟩ := class_step g bp dp bq hip hb lt hi dW bx
      rw [im4_mv T hp,hj,mr]
      refine ⟨s1,s2,s3,s4,?_⟩
      intro p0 q0 n0 hs hp0
      obtain ⟨rfl,rfl⟩ := Src.mv.inj hs
      obtain rfl : n = n0 := Option.some.inj (hp.symm.trans hp0)
      unfold Tw4
      rw [hj,mr]
      exact ⟨hi,s5,s6⟩
    rcases cs with c|⟨c,kn,sm⟩|⟨c,kn,ns,ls⟩
    · have lt : q.term.rank F < zr F (n+1) := hiq.trans_le (zr_mono g (Nat.succ_le_succ c))
      refine fin 0 (ht4_led hp hq c) (lt.trans (zr_lt g _)) lt ?_ ?_ ?_
      · change zr F (n+1) < _
        rw [zr_succ]
        exact window_lo v e lop one
      · rw [seqB_zero]
        exact pb_keep g c dq
      · intro a' _ _
        exact lt.trans (next_spec (level_normal v e a' 1) (zr F (n+1))).1.1
    · subst kn
      cases q with
      | seed => cases sm
      | mv p2 q2 =>
        have ea : p.term.rank F = p2.term.rank F := (Mixed.exactEq_iff g _ _).mp sm
        obtain ⟨n2,_,hp2,_,e2,_⟩ := lv4_mv hq
        obtain rfl : n = n2 := by omega
        obtain ⟨t1,t2,t3⟩ := tq p2 q2 n rfl hp2
        rw [← ea] at t1 t2 t3
        refine fin _ (ht4_same hp hq c sm) hiq t2 ?_ (coef_ready g bp dp bq dq t2) t3
        rw [rB_succ]
        exact next_below v e t1 (t1.trans_le (reach_coeff v e
          (next_spec (level_normal v e _ _) _).1.2))
    · subst kn
      cases q with
      | seed => cases ls
      | mv p2 q2 =>
        have la : p2.term.rank F < p.term.rank F := (Mixed.exactLt_iff g _ _).mp ls
        obtain ⟨n2,_,hp2,_,e2,_⟩ := lv4_mv hq
        obtain rfl : n = n2 := by omega
        obtain ⟨t1,_,t3⟩ := tq p2 q2 n rfl hp2
        have zb : zr F (n+1) < (Src.mv p2 q2).term.rank F := (rB_ge g _ n _).trans_lt t1
        have sp1 := next_spec (level_normal v e (p.term.rank F) 1) (zr F (n+1))
        have spz := next_spec (level_normal v e (p.term.rank F) (zr F (n+1))) (zr F (n+1))
        have lt : (Src.mv p2 q2).term.rank F < rB F (p.term.rank F) n 1 := by
          rw [rB_succ]
          change _ < nextOf (level (p.term.rank F) F (zr F (n+1))) (zr F (n+1))
          refine (t3 _ la hip).trans_le (sp1.2 ⟨spz.1.1,?_⟩)
          have o1 : (1:O) ≤ zr F (n+1) := strong.le.trans (zr_mono g (Nat.zero_le (n+1)))
          exact thin v e le_rfl o1 (zero_lt_one.trans_le o1) spz.1.2
        refine fin 1 (ht4_less hp hq c ns) hiq lt ?_ (coef_ready g bp dp bq dq lt)
          (fun a' h1 h2 => t3 a' (la.trans h1) h2)
        rw [rB_succ]
        change nextOf (level (p.term.rank F) F (zr F (n+1))) (zr F (n+1)) < _
        exact next_below v e zb (zb.trans_le (reach_coeff v e
          (next_spec (level_normal v e _ _) _).1.2))

/-- Every source of the class has an accepted name in the first root. -/
theorem named4 (g : Jumps T F) (s : Src) {m : ℕ} (h : s.lv4 = some m) :
    ∃ c, nameChild T (0,c) = some (stem ++ im4 T s) :=
  named_of_inplace g m (spec4 g s m h).2.2.2.1

/-- **Total normal form.** Keep the move if it is in the class; otherwise the coefficient
absorbs it. -/
def nf4 : Src → Src
  | .seed => .seed
  | .mv p q => if (Src.mv (nf4 p) (nf4 q)).lv4.isSome then .mv (nf4 p) (nf4 q) else nf4 q

/-- The normal form is in the class and has the rank of the source, for every source. -/
theorem nf4_spec (g : Jumps T F) : ∀ s : Src,
    (∃ m, (nf4 s).lv4 = some m) ∧ s.term.rank F = (nf4 s).term.rank F
  | .seed => ⟨⟨0,rfl⟩,rfl⟩
  | .mv p q => by
    obtain ⟨⟨n,hn⟩,rp⟩ := nf4_spec g p
    obtain ⟨⟨k,hk⟩,rq⟩ := nf4_spec g q
    rw [nf4]
    by_cases c : (Src.mv (nf4 p) (nf4 q)).lv4.isSome = true
    · rw [if_pos c]
      exact ⟨Option.isSome_iff_exists.mp c,by rw [term_rank g,term_rank g,rp,rq]⟩
    · rw [if_neg c]
      refine ⟨⟨k,hk⟩,?_⟩
      have lvm : (Src.mv (nf4 p) (nf4 q)).lv4 = if k ≤ n then some (n+1)
          else if k = n+1 ∧ (sameR (nf4 p) (nf4 q) = true ∨ lessR (nf4 p) (nf4 q) = true)
            then some (n+1) else none := by
        rw [lv4,hn,hk]
      have c1 : ¬ k ≤ n := fun x => c (by rw [lvm,if_pos x]; rfl)
      have c2 : ¬ (k = n+1 ∧
          (sameR (nf4 p) (nf4 q) = true ∨ lessR (nf4 p) (nf4 q) = true)) :=
        fun x => c (by rw [lvm,if_neg c1,if_pos x]; rfl)
      rw [term_rank g p q,rp,rq]
      cases hq' : nf4 q with
      | seed =>
        rw [hq'] at hk
        obtain rfl : 0 = k := Option.some.inj hk
        exact absurd (Nat.zero_le n) c1
      | mv p2 q2 =>
        rw [hq'] at hk c2
        obtain ⟨k2,kq,hp2,hq2,rfl,_⟩ := lv4_mv hk
        obtain ⟨_,loq,_,_,_⟩ := spec4 (T:=T) g q2 kq hq2
        have one : 1 < q2.term.rank F :=
          strong.trans_le ((zr_mono g (Nat.zero_le kq)).trans loq)
        obtain ⟨_,_,hi1,_,_⟩ := spec4 (T:=T) g (nf4 p) n hn
        obtain ⟨_,lo2,_,_,_⟩ := spec4 (T:=T) g p2 k2 hp2
        have lt12 : (nf4 p).term.rank F < p2.term.rank F := by
          by_cases d : n < k2
          · exact hi1.trans_le ((zr_mono g d).trans lo2)
          · obtain rfl : k2 = n := by omega
            have ne : ¬ (nf4 p).term.rank F = p2.term.rank F := fun x =>
              c2 ⟨rfl,.inl ((Mixed.exactEq_iff g _ _).mpr x)⟩
            have nl : ¬ p2.term.rank F < (nf4 p).term.rank F := fun x =>
              c2 ⟨rfl,.inr ((Mixed.exactLt_iff g _ _).mpr x)⟩
            exact lt_of_le_of_ne (le_of_not_gt nl) ne
        exact absorb' g one lt12

end Src

/-! ## The translation on every source built from the seed by `move`, at every root -/

/-- The tape of `raise^[c.1] s.term` for the source `s` with code `c.2`. -/
def srcTape (T : ℕ → Pat) (c : ℕ) : Pat :=
  (Src.ofNat c.unpair.2 c.unpair.2).term.tape (lifted T c.unpair.1)

/-- Its image in the cone of the `c.1`-th chain root. -/
def srcImage (T : ℕ → Pat) (c : ℕ) : Pat :=
  stem ++ Src.im4 (lifted T c.unpair.1) (Src.ofNat c.unpair.2 c.unpair.2).nf4

theorem src_same (g : Jumps T F) (c : ℕ) :
    ∃ x, HasRankRaw (srcTape T c) x ∧ HasRankRaw (srcImage T c) x ∧
      ∃ j, nameChild T j = some (srcImage T c) := by
  have gn := support g c.unpair.1
  obtain ⟨⟨m,hm⟩,rk⟩ := Src.nf4_spec gn (Src.ofNat c.unpair.2 c.unpair.2)
  refine ⟨_,Src.tape_rank gn _,?_,?_⟩
  · rw [rk]
    exact (Src.spec4 gn _ m hm).1.rank
  · obtain ⟨d,e⟩ := Src.named4 gn _ hm
    exact ⟨(c.unpair.1,d),e⟩

theorem srcTape_eq (T : ℕ → Pat) (n : ℕ) (s : Src) :
    srcTape T (Nat.pair n s.code) = (Mixed.raise^[n] s.term).tape T := by
  unfold srcTape Mixed.tape
  rw [Nat.unpair_pair,Src.ofNat_code s _ le_rfl,raise_rows]

/-- Input: a tape alone. -/
def transSrc (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option (ℕ × ℕ) :=
  ((List.range fuel).find? fun c => decide (P = srcTape T c)).bind fun c =>
    literal T fuel (srcImage T c)

variable {fuel : ℕ} {i : ℕ × ℕ}

theorem transSrc_sound (g : Jumps T F) (h : transSrc T fuel P = some i) :
    accepts T i = true ∧ ∃ x, HasRankRaw P x ∧ denotes T i x ∧ x < height F := by
  obtain ⟨c,f,s⟩ := Option.bind_eq_some_iff.mp h
  have eq : P = srcTape T c :=
    of_decide_eq_true (List.find?_some (p:=fun c => decide (P = srcTape T c)) f)
  obtain ⟨acc,_,x,rx,nx,lt⟩ := literal_sound g s
  obtain ⟨y,ry,ry',_⟩ := src_same g c
  rw [hasRankRaw_unique rx ry'] at nx lt
  exact ⟨acc,y,eq ▸ ry,nx,lt⟩

theorem transSrc_halts (g : Jumps T F) (c : ℕ) :
    ∃ fuel i, transSrc T fuel (srcTape T c) = some i := by
  have some' : ((List.range (c+1)).find? fun m =>
      decide (srcTape T c = srcTape T m)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨c,List.mem_range.mpr (Nat.lt_succ_self c),by simp⟩
  obtain ⟨m,fm⟩ := Option.isSome_iff_exists.mp some'
  obtain ⟨_,_,_,j,e⟩ := src_same g m
  obtain ⟨f0,j',s⟩ := literal_halts_iff.mpr ⟨j,e⟩
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_max_right f0 (c+1))
  refine ⟨max f0 (c+1),j',?_⟩
  rw [transSrc,hd,List.range_add,List.find?_append,fm]
  rw [← hd]
  exact literal_mono (le_max_left _ _) s

/-- **The translation halts on the tape of every source built from the seed by `move` with
empty index words and no children, under any number of outermost `raise`.** -/
theorem transSrc_total (g : Jumps T F) (n : ℕ) (s : Src) :
    ∃ fuel i, transSrc T fuel ((Mixed.raise^[n] s.term).tape T) = some i := by
  rw [← srcTape_eq]
  exact transSrc_halts g _

/-- The three-way test of a translated tape against any accepted chain name. -/
theorem transSrc_cmp (g : Jumps T F) (h : transSrc T fuel P = some i) {x y : O} {j : ℕ × ℕ}
    (r : HasRankRaw P x) (k : denotes T j y) : (cmpName T j i).Compares y x := by
  obtain ⟨_,x',rx,nx,_⟩ := transSrc_sound g h
  rw [← hasRankRaw_unique r rx] at nx
  exact cmpName_spec g nx j y k

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mul_omega_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.class_step
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.spec4
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.named4
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.nf4_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.src_same
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transSrc_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transSrc_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transSrc_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transSrc_cmp
