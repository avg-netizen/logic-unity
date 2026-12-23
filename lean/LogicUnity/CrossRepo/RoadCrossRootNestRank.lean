import LogicUnity.CrossRepo.RoadCrossRootNestLaw

/-!
# CROSS-ROOT: the rank of a pointer into a nested closed row

`Moves.nest`: the row acts as the letter of rank `ω^(ω^ω)` over the word `A B B'`. The proof bounds
the action of the piece after `n` copies from below and from above by iterated closings of the word;
the exponents have the same supremum `ω^ω`.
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
variable {A B B' S : ℕ → Pat} {f g g' h u : O → O} {Φ Ψ : (O → O) → O → O} {P : Pat} {r x y z β e : O}
  {G : O → O} {L : ℕ → Pat}

/-- The action adds at least `x` closings. -/
def Low (h : O → O) (Φ : (O → O) → O → O) (x : O) : Prop := ∀ e u, Monotone u →
  (∀ r, powF h e r ≤ u r) → Monotone (Φ u) ∧ ∀ r, powF h (e+x) r ≤ Φ u r
/-- The action adds at most `x` closings. -/
def Upp (h : O → O) (Φ : (O → O) → O → O) (x : O) : Prop := ∀ e u, Monotone u →
  (∀ r, u r ≤ powF h e r) → Monotone (Φ u) ∧ ∀ r, Φ u r ≤ powF h (e+x) r

theorem sup_steps (e x : O) : (⨆ n : ℕ, e+x*((2^(n+1) : ℕ) : O)) = e+x*ω := by
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) ?_
  · exact (add_le_add_iff_left e).mpr (mul_le_mul_right (natCast_lt_omega0 _).le x)
  · have n1 : IsNormal (fun y : O => e+y) := isNormal_add_right e
    rcases eq_or_ne x 0 with rfl|hx
    · simp only [zero_mul]
      exact Ordinal.le_iSup (fun _ : ℕ => e+0) 0
    have n2 : IsNormal (fun y : O => e+x*y) := n1.comp (isNormal_mul_right (pos_iff_ne_zero.mpr hx))
    refine (n2.le_iff_forall_le isSuccLimit_omega0).mpr fun y hy => ?_
    obtain ⟨n,rfl⟩ := lt_omega0.mp hy
    refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => e+x*((2^(n+1) : ℕ) : O)) n)
    refine (add_le_add_iff_left e).mpr (mul_le_mul_right (Nat.cast_le.mpr ?_) x)
    exact (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ n))

theorem starF_mono (h : ∀ n, Monotone (Φ^[n] u)) : Monotone (starF Φ u) := fun _ _ l =>
  Ordinal.iSup_le fun n => (h _ l).trans (Ordinal.le_iSup (fun n : ℕ => (Φ^[2^(n+1)] u) _) n)

theorem Low.iter (a : Low h Φ x) (hu : Monotone u) (l : ∀ r, powF h e r ≤ u r) : ∀ n : ℕ,
    Monotone (Φ^[n] u) ∧ ∀ r, powF h (e+x*(n:O)) r ≤ (Φ^[n] u) r
  | 0 => ⟨hu,fun r => by rw [Nat.cast_zero,mul_zero,add_zero]; exact l r⟩
  | n+1 => by
    obtain ⟨m,q⟩ := a.iter hu l n
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,← add_assoc]
    exact a _ _ m q

theorem Upp.iter (a : Upp h Φ x) (hu : Monotone u) (l : ∀ r, u r ≤ powF h e r) : ∀ n : ℕ,
    Monotone (Φ^[n] u) ∧ ∀ r, (Φ^[n] u) r ≤ powF h (e+x*(n:O)) r
  | 0 => ⟨hu,fun r => by rw [Nat.cast_zero,mul_zero,add_zero]; exact l r⟩
  | n+1 => by
    obtain ⟨m,q⟩ := a.iter hu l n
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,← add_assoc]
    exact a _ _ m q

section
variable (m : Monotone h) (i : ∀ r, r ≤ h r)
include m i

theorem Low.star (a : Low h Φ x) : Low h (starF Φ) (x*ω) := fun e u hu l => by
  refine ⟨starF_mono fun n => (a.iter hu l n).1,fun r => ?_⟩
  rw [← sup_steps,powF_sup m i]
  exact Ordinal.iSup_le fun n => ((a.iter hu l _).2 r).trans
    (Ordinal.le_iSup (fun n : ℕ => (Φ^[2^(n+1)] u) r) n)

theorem Upp.star (a : Upp h Φ x) : Upp h (starF Φ) (x*ω) := fun e u hu l => by
  refine ⟨starF_mono fun n => (a.iter hu l n).1,fun r => Ordinal.iSup_le fun n => ?_⟩
  refine ((a.iter hu l _).2 r).trans (powF_le m i ?_ r)
  exact (add_le_add_iff_left e).mpr (mul_le_mul_right (natCast_lt_omega0 _).le x)

theorem Low.clo (a : Low h Φ x) : Low h (fun u => limF (Φ u)) (x+1) := fun e u hu l => by
  obtain ⟨q,k⟩ := a e u hu l
  refine ⟨limF_mono q,fun r => ?_⟩
  rw [← add_assoc,powF_succ m i]
  exact limF_le (powF_nice m i _).1 k r

theorem Upp.clo (a : Upp h Φ x) : Upp h (fun u => limF (Φ u)) (x+1) := fun e u hu l => by
  obtain ⟨q,k⟩ := a e u hu l
  refine ⟨limF_mono q,fun r => ?_⟩
  rw [← add_assoc,powF_succ m i]
  exact limF_le q k r

omit m i in
theorem Low.word (a : Low h Φ x) (hg : Monotone g) (ig : ∀ r, r ≤ g r) :
    Low h (fun u => g ∘ Φ u) x := fun e u hu l =>
  ⟨hg.comp (a e u hu l).1,fun r => ((a e u hu l).2 r).trans (ig _)⟩

theorem Upp.word (a : Upp h Φ x) (hg : Monotone g) (gh : ∀ r, g r ≤ h r) :
    Upp h (fun u => g ∘ Φ u) (x+1) := fun e u hu l => by
  obtain ⟨q,k⟩ := a e u hu l
  refine ⟨hg.comp q,fun r => ?_⟩
  have c := powF_nice m i (e+x)
  rw [← add_assoc,powF_succ m i]
  refine (hg (k r)).trans ((gh _).trans ?_)
  have q := powF_le m i (zero_le (a:=e+x)) (powF h (e+x) r)
  rw [powF_zero] at q
  exact q.trans (Ordinal.le_iSup (fun n : ℕ => (powF h (e+x))^[2^(n+1)] r) 0)
end

theorem low_id : Low h (fun u => u) 0 := fun e u hu l => ⟨hu,fun r => by rw [add_zero]; exact l r⟩
theorem upp_id : Upp h (fun u => u) 0 := fun e u hu l => ⟨hu,fun r => by rw [add_zero]; exact l r⟩

noncomputable def lowE : ℕ → O
  | 0 => 0
  | n+1 => lowE n*ω+1
noncomputable def uppE : ℕ → O
  | 0 => 0+1
  | n+1 => (uppE n+1)*ω+1

theorem lowE_ge : ∀ n : ℕ, (ω:O)^(n:O) ≤ lowE (n+1)
  | 0 => by rw [Nat.cast_zero,opow_zero,lowE]; exact le_add_self
  | n+1 => by
    rw [Nat.cast_succ,opow_add,opow_one,lowE]
    exact (mul_le_mul_left (lowE_ge n) ω).trans le_self_add

theorem uppE_lt : ∀ n : ℕ, uppE n < (ω:O)^((2*n+1 : ℕ):O)
  | 0 => by
    rw [uppE,zero_add,Nat.mul_zero,Nat.zero_add,Nat.cast_one,opow_one]
    exact one_lt_omega0
  | n+1 => by
    have h := uppE_lt n
    have s : ∀ {a : O} (k : ℕ), 0 < k → a < (ω:O)^(k:O) → a+1 < (ω:O)^(k:O) := fun k hk ha =>
      (isPrincipal_add_omega0_opow _) ha (one_lt_opow.mpr ⟨one_lt_omega0,by
        exact_mod_cast hk.ne'⟩)
    have h1 := s (2*n+1) (Nat.succ_pos _) h
    rw [uppE,show 2*(n+1)+1 = (2*n+1)+1+1 by ring]
    refine s _ (Nat.succ_pos _) ?_
    rw [Nat.cast_succ (2*n+1+1),opow_add,opow_one,Nat.cast_succ (2*n+1),opow_add,opow_one]
    refine (mul_le_mul_left h1.le ω).trans_lt ?_
    exact lt_mul_of_one_lt_right (mul_pos (opow_pos _ omega0_pos) omega0_pos) one_lt_omega0

/-! ## The two bounds -/

section
variable (hf : Moves A f) (hg : Moves B g) (hg' : Moves B' g')
include hf hg hg'

theorem nest_word : Moves (Calc.two (Calc.two A B) B') (g' ∘ g ∘ f) := (hf.two hg).two hg'

theorem nest_low : ∀ n, Low (g' ∘ g ∘ f) (nestF g g' n) (lowE n)
  | 0 => low_id.word hg.mono hg.le
  | n+1 => by
    have w := nest_word hf hg hg'
    exact (((nest_low n).word hg'.mono hg'.le).star w.mono w.le).clo w.mono w.le

theorem nest_upp : ∀ n, Upp (g' ∘ g ∘ f) (nestF g g' n) (uppE n)
  | 0 => by
    have w := nest_word hf hg hg'
    exact upp_id.word w.mono w.le hg.mono fun r => (hg.mono (hf.le r)).trans (hg'.le _)
  | n+1 => by
    have w := nest_word hf hg hg'
    exact (((nest_upp n).word w.mono w.le hg'.mono fun r =>
      hg'.mono ((hf.le r).trans (hg.le _))).star w.mono w.le).clo w.mono w.le

theorem nest_ge : ∀ n, ∀ r, powF (g' ∘ g ∘ f) (lowE n) r ≤ g' (nestF g g' n f r)
  | 0, r => by rw [lowE,powF_zero]; exact le_rfl
  | n+1, r => by
    have w := nest_word hf hg hg'
    refine le_trans ?_ (hg'.le _)
    have lw := (nest_low hf hg hg' n).word hg'.mono hg'.le
    have mu : Monotone (g' ∘ nestF g g' n f) := hg'.mono.comp
      ((nest_upp hf hg hg' n) 0 f hf.mono fun r => by
        rw [powF_zero]; exact (hg.le _).trans (hg'.le _)).1
    have it := lw.iter mu (nest_ge n)
    rw [lowE,powF_succ w.mono w.le]
    refine limF_le (powF_nice w.mono w.le _).1 (fun r => ?_) r
    have q := sup_steps 0 (lowE n)
    rw [zero_add] at q
    rw [← q,powF_sup w.mono w.le]
    refine Ordinal.iSup_le fun k => ?_
    refine le_trans ?_ (Ordinal.le_iSup (fun k : ℕ => ((fun f => g' ∘ nestF g g' n f)^[2^(k+1)] f) r) (k+1))
    have p : 2^(k+1+1) = (2^(k+1)+2^(k+1)-1)+1 := by
      have := Nat.one_le_two_pow (n:=k+1)
      have := pow_succ 2 (k+1)
      omega
    rw [p,Function.iterate_succ_apply]
    refine le_trans (powF_le w.mono w.le ?_ r) ((it _).2 r)
    rw [zero_add]
    refine le_trans (mul_le_mul_right (Nat.cast_le.mpr ?_) _) le_add_self
    have := Nat.one_le_two_pow (n:=k+1)
    omega

omit hf in
/-- The piece only adds. -/
theorem nest_inf : ∀ n u, Monotone u → (∀ r, r ≤ u r) → Monotone (nestF g g' n u) ∧
    ∀ r, u r ≤ nestF g g' n u r
  | 0, u, mu, _ => ⟨hg.mono.comp mu,fun r => hg.le _⟩
  | n+1, u, mu, iu => by
    have it : ∀ k : ℕ, Monotone ((fun f => g' ∘ nestF g g' n f)^[k] u) ∧
        ∀ r, u r ≤ ((fun f => g' ∘ nestF g g' n f)^[k] u) r := fun k => by
      induction k with
      | zero => exact ⟨mu,fun _ => le_rfl⟩
      | succ k ih =>
        have q := nest_inf n _ ih.1 fun r => (iu r).trans (ih.2 r)
        rw [Function.iterate_succ_apply']
        exact ⟨hg'.mono.comp q.1,fun r => (ih.2 r).trans ((q.2 r).trans (hg'.le _))⟩
    have ms := starF_mono fun k => (it k).1
    have is : ∀ r, u r ≤ starF (fun f => g' ∘ nestF g g' n f) u r := fun r => ((it _).2 r).trans
      (Ordinal.le_iSup (fun k : ℕ => ((fun f => g' ∘ nestF g g' n f)^[2^(k+1)] u) r) 0)
    exact ⟨limF_mono ms,fun r => (is r).trans (limF_ge (fun r => (iu r).trans (is r)) r)⟩

theorem nest_next (n : ℕ) (r : O) : g' (nestF g g' n f r) ≤ nestF g g' (n+1) f r := by
  have a := nest_inf hg hg' n f hf.mono hf.le
  have m1 : Monotone (g' ∘ nestF g g' n f) := hg'.mono.comp a.1
  have i1 : ∀ r, r ≤ (g' ∘ nestF g g' n f) r := fun r => (hf.le r).trans ((a.2 r).trans (hg'.le _))
  have b := nest_inf hg hg' n _ m1 i1
  have s1 : ∀ r, g' (nestF g g' n f r) ≤ starF (fun f => g' ∘ nestF g g' n f) f r := fun r =>
    ((b.2 r).trans (hg'.le _)).trans
      (Ordinal.le_iSup (fun k : ℕ => ((fun f => g' ∘ nestF g g' n f)^[2^(k+1)] f) r) 0)
  exact (s1 r).trans (limF_ge (fun r => (i1 r).trans (s1 r)) r)

/-- **The value**: both bounds have the supremum `ω^ω`. -/
theorem nest_value (r : O) :
    (⨆ n : ℕ, nestF g g' (2^(n+1)) f r) = powF (g' ∘ g ∘ f) ((ω:O)^(ω:O)) r := by
  have w := nest_word hf hg hg'
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) ?_
  · have q := ((nest_upp hf hg hg' (2^(n+1))) 0 f hf.mono fun r => by
      rw [powF_zero]; exact (hg.le _).trans (hg'.le _)).2 r
    rw [zero_add] at q
    exact q.trans (powF_le w.mono w.le ((uppE_lt _).le.trans
      (opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le)) r)
  · have s : (ω:O)^(ω:O) ≤ ⨆ n : ℕ, lowE (2^(n+1)-1) := by
      refine ((isNormal_opow one_lt_omega0).le_iff_forall_le isSuccLimit_omega0).mpr fun y hy => ?_
      obtain ⟨n,rfl⟩ := lt_omega0.mp hy
      refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => lowE (2^(n+1)-1)) n)
      have := Nat.lt_two_pow_self (n:=n)
      have := pow_succ 2 n
      obtain ⟨t,ht⟩ : ∃ t, 2^(n+1)-1 = t+1 := ⟨2^(n+1)-2,by omega⟩
      rw [ht]
      exact le_trans (opow_le_opow_right omega0_pos (Nat.cast_le.mpr (by omega))) (lowE_ge t)
    refine (powF_le w.mono w.le s r).trans ?_
    rw [powF_sup w.mono w.le]
    refine Ordinal.iSup_le fun n => ?_
    refine le_trans (nest_ge hf hg hg' _ r) (le_trans (nest_next hf hg hg' _ r) ?_)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    exact Ordinal.le_iSup (fun n : ℕ => nestF g g' (2^(n+1)) f r) n

/-! ## The row -/

theorem Moves.nest : Moves (nestS A B B') (powF (g' ∘ g ∘ f) ((ω:O)^(ω:O))) := by
  have w := nest_word hf hg hg'
  have sg : Segment (nestS A B B') := by
    refine ⟨fun j h => ?_,fun j h c hc cj d => ?_⟩
    · obtain ⟨R,e⟩ := hf.seg.head j h
      exact ⟨R ++ _,by simp only [nestS]; rw [e]; simp only [List.append_assoc]; rfl⟩
    · have la := len_shift hf.seg h d
      have sa := hf.seg.shift j h c hc cj d
      have lb := len_shift hg.seg (j:=j+(A j).length) (by omega) d
      have sb := hg.seg.shift (j+(A j).length) (by omega) c hc (by omega) d
      have lc := len_shift hg'.seg (j:=j+(A j).length+(B (j+(A j).length)).length) (by omega) d
      have sc := hg'.seg.shift (j+(A j).length+(B (j+(A j).length)).length) (by omega) c hc
        (by omega) d
      have e1 : j+d+(A j).length = j+(A j).length+d := by omega
      have e2 : j+(A j).length+d+(B (j+(A j).length)).length =
          j+(A j).length+(B (j+(A j).length)).length+d := by omega
      have e3 : ∀ x : ℕ, j+(A j).length+(B (j+(A j).length)).length+d+x =
          j+(A j).length+(B (j+(A j).length)).length+x+d := fun x => by omega
      have e4 : ∀ y x : ℕ, y+d+x = y+x+d := fun y x => by omega
      simp only [nestS]
      rw [la,e1,lb,e2,lc,e3,e4 _ 1,e4 _ 2]
      simp only [lift_append]
      rw [sa,sb,sc,lift_row (by omega) (by omega) (by omega),lift_row (by omega) (by omega) (by omega),
        lift_row (by omega) (by omega) (by omega)]
      simp only [sh]
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  refine ⟨sg,(powF_nice w.mono w.le _).1,(powF_nice w.mono w.le _).2,fun P r hP l e => ?_⟩
  have sq := nest_seq hf.seg hg hg' l
  have rk : ∀ n : ℕ, Block (P ++ appS A (nestX B B' n) (slot P)) (nestF g g' n f r) ∧
      (ω:O)^(nestF g g' n f r) = nestF g g' n f r := fun n =>
    ((nest_op hg hg' n).run hf).run hP l e
  have one := (rk 1).1
  rw [← sq 1,seq_one] at one
  have c := Block.close one (by simp) fun n => by rw [sq (2^(n+1))]; exact (rk (2^(n+1))).1
  rw [nest_value hf hg hg'] at c
  refine ⟨?_,?_⟩
  · convert c using 1
    rw [nestS,closeAt]
    simp only [slot_add,List.append_assoc,List.length_append,List.length_singleton,Nat.add_assoc,
      Nat.reduceAdd]
  · rw [← nest_value hf hg hg']
    exact eps_sup fun n => (rk (2^(n+1))).2

end

/-- The end of the row is exact in a window: the word has amount `β`, the row `β·ω^(ω^ω)`. -/
theorem nest_exact (j : Jumps L G) (ez : (ω:O)^z = z) (hf : Moves A f) (hg : Moves B g)
    (hg' : Moves B' g') (p : Pass G z (Calc.two (Calc.two A B) B') β) (h : 0 < β) {W : Pat}
    (hW : Block W ((ω:O)^((ω:O)^(ω:O)))) :
    Exact G z (nestS A B B') (β*(ω:O)^((ω:O)^(ω:O))) := fun V α r hV l m => by
  have ne : (ω:O)^((ω:O)^(ω:O)) ≠ 1 :=
    (one_lt_opow.mpr ⟨one_lt_omega0,(opow_pos _ omega0_pos).ne'⟩).ne'
  have a := p.over j ez h hW ne hV l m
  have b := (((nest_word hf hg hg').over hW).run hV l m.eps).1
  rw [log_pow] at b
  rw [hasRankRaw_unique a.rank b.rank]
  exact ((Moves.nest hf hg hg').run hV l m.eps).1

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
