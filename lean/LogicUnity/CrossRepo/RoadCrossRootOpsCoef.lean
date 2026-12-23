import LogicUnity.CrossRepo.RoadCrossRootOpsRows

/-!
# CROSS-ROOT: coefficients and height of a rank below ε₀, and the rows of the tape

For a notation `o` in normal form: `mc o` is the largest coefficient at any depth, `hgt o` the height of the exponents (`hgt 0 = 0`, `hgt (ω^e·n+…) = hgt e + 1`), `leastN o` the
least number of rows of a tape of rank `o` in a chain cone (`rows_least`).
* **`coef_rows`**: a tape of a chain cone with rank `o` has at least `mc o + 2`, at least `hgt o + 2` and at least `mc o + hgt o + 1` rows. `coef_sharp`, `hgt_sharp`: equality for `k` and for the towers.
* **`rows_out`**: for every `k` a tape of the class `OrdK` with `k+3` rows and rank `2^k`: the bound needs the cone.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Tm
variable {P Q A N : Pat} {a b x y : O} {k n m : ℕ} {T : ℕ → Pat} {F : O → O}

/-- The largest coefficient at any depth. -/
def mc : ONote → ℕ
  | .zero => 0
  | .oadd e n a => max (mc e) (max n (mc a))
/-- The height of the exponents. -/
def hgt : ONote → ℕ
  | .zero => 0
  | .oadd e _ _ => hgt e+1
/-- The number of terms, counted with their coefficients. -/
def terms : ONote → ℕ
  | .zero => 0
  | .oadd _ n a => n+terms a
/-- The least number of rows. -/
def leastN (o : ONote) : ℕ := rowsT (ofNote o)

/-! ## Sums and towers -/

theorem mc_aux (e : ONote) (n : ℕ+) : ∀ o, mc (ONote.addAux e n o) ≤ max (mc e) (n+mc o)
  | .zero => by simp [ONote.addAux,mc]
  | .oadd e' n' a' => by
    unfold ONote.addAux
    dsimp only; split <;> simp only [mc,PNat.add_coe] <;> omega
/-- The towers as notations. -/
def twN : ℕ → ONote
  | 0 => 0
  | m+1 => .oadd (twN m) 1 0
theorem twN_nf : ∀ m, (twN m).NF
  | 0 => .zero
  | m+1 => by haveI := twN_nf m; exact ONote.NF.oadd_zero _ _
theorem twN_repr : ∀ m, (twN m).repr = tt m
  | 0 => rfl
  | m+1 => by simp [twN,ONote.repr,twN_repr m,tt]
theorem twN_mc : ∀ m, mc (twN m) ≤ 1
  | 0 => Nat.zero_le _
  | m+1 => by have := twN_mc m; have z : mc 0 = 0 := rfl; simp only [twN,mc,PNat.one_coe]; omega
theorem twN_hgt : ∀ m, hgt (twN m) = m
  | 0 => rfl
  | m+1 => by rw [twN,hgt,twN_hgt m]
/-- A tower in front raises the coefficients by at most one. -/
theorem mc_tw {e s : ONote} (he : e.NF) (hs : s.NF) (h : tt m+s.repr = e.repr) : mc e ≤ 1+mc s := by
  haveI := he; haveI := hs; haveI := twN_nf m
  obtain rfl : e = twN m+s := ONote.repr_inj.mp (by rw [ONote.repr_add,twN_repr,h])
  cases m with
  | zero => change mc s ≤ _; omega
  | succ m =>
    refine (mc_aux (twN m) 1 (0+s)).trans ?_
    have := twN_mc m
    rw [ONote.zero_add,PNat.one_coe]; omega

theorem hgt_le : ∀ {o : ONote}, o.NF → ∀ k, hgt o ≤ k ↔ o.repr < tt (k+1)
  | .zero, _, k => ⟨fun _ => by change (0:O) < _; exact opow_pos _ omega0_pos,fun _ => Nat.zero_le _⟩
  | .oadd e n a, h, k => by
    have low := ONote.omega0_le_oadd e n a
    cases k with
    | zero =>
      refine ⟨fun q => absurd q (Nat.not_succ_le_zero _),fun q => ?_⟩
      have : (1:O) ≤ ω^e.repr := Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)
      rw [tt,tt,opow_zero] at q
      exact absurd q (not_lt.mpr (this.trans low))
    | succ k =>
      rw [hgt,Nat.succ_le_succ_iff,hgt_le h.fst k]
      constructor
      · intro q; exact (ONote.NF.below_of_lt q h).repr_lt
      · intro q; exact (opow_lt_opow_iff_right one_lt_omega0).mp (low.trans_lt q)
theorem hgt_tt {o : ONote} (h : o.NF) (a : tt m ≤ o.repr) (b : o.repr < tt (m+1)) : hgt o = m := by
  refine le_antisymm ((hgt_le h m).mpr b) ?_
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => by_contra! q; exact absurd ((hgt_le h m).mp (by omega)) (not_lt.mpr a)

/-! ## The rows of the literal block -/

theorem tow_rows : ∀ m, (tow none m).length = m+1
  | 0 => rfl
  | m+1 => by rw [tow,Calc.ready,List.length_append,tow_rows m]; rfl

theorem sT_rows {e : ONote} (h : e.NF) : ∃ (m : ℕ) (s : ONote), s.NF ∧ tt m+s.repr = e.repr ∧ hgt e = m ∧
    (sT (ofNote e)).length = m+1+(pTape (ofNote s)).length := by
  obtain ⟨ne,ve⟩ := ofNote_spec h
  have l : val (ofNote e) < ε₀ := by rw [ve]; exact note_lt ⟨e,h⟩
  have tp : top (ofNote e) = none := (top_spec ne).unique (h:=none) l
  have w := loc_find ne
  rw [tp] at w
  set m := findN none (ofNote e) (sz (ofNote e)) 0
  obtain ⟨nk,vk⟩ := sub_spec ne (eT_spec none m).1 w.1
  have es := sT_eq ne nk w vk.symm
  rw [val_eT] at vk
  obtain ⟨⟨s,hs⟩,rs⟩ := note_exists (x:=val (sub (ofNote e) (eT none m))) ((le_add_self.trans_eq vk).trans_lt l)
  obtain ⟨ns,vs⟩ := ofNote_spec hs
  have E : sub (ofNote e) (eT none m) = ofNote s := val_inj nk ns (by rw [vs]; exact rs.symm)
  have b := w.2
  rw [val_eT,ve] at b
  have a := w.1
  rw [val_eT,ve] at a
  refine ⟨m,s,hs,by rw [← ve,← vk,E,vs],hgt_tt h a b,?_⟩
  rw [es,E]; simp only [Product.layer,List.length_append,relabel_len,tow_rows]

theorem pTape_rows {e a : ONote} {n : ℕ+} (h : (ONote.oadd e n a).NF) :
    (pTape (ofNote (.oadd e n a))).length = n*(sT (ofNote e)).length+(pTape (ofNote a)).length := by
  obtain ⟨p,q⟩ := ofNote_spec h.fst
  obtain ⟨u,v⟩ := ofNote_spec h.snd
  have l : val (ofNote a) < ω^(val (ofNote e)+1) := by
    rw [v,q]; exact (h.snd'.repr_lt).trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _))
  rw [ofNote,rep_tape p u l n]
  simp only [product,liftAt,List.length_append,List.length_map,RawTransientClosure.copies_len]; rw [Nat.mul_comm]

theorem rowsT_cons (e r : Tm) : rowsT (cons e r) = rowsT r+1+(pTape e).length := by
  unfold Tm.cons
  split
  · rfl
  · rfl
theorem rowsT_rep (e r : Tm) : ∀ n, rowsT (rep e n r) = n*(1+(pTape e).length)+rowsT r
  | 0 => by simp [Tm.rep]
  | n+1 => by rw [Tm.rep,rowsT_cons,rowsT_rep e r n,Nat.succ_mul]; omega
/-- **The least number of rows, by recursion**: `1 + |block of ω^e|` for every term `ω^e`. -/
theorem leastN_cons (e a : ONote) (n : ℕ+) : leastN (.oadd e n a) = n*(1+(pTape (ofNote e)).length)+leastN a := rowsT_rep _ _ _

/-- **Coefficients and height of the exponent of a block.** -/
theorem block_coef {o : ONote} (h : o.NF) (z : o ≠ 0) : mc o+hgt o ≤ (pTape (ofNote o)).length+1 := by
  generalize ex : o.repr = x
  induction x using WellFoundedLT.induction generalizing o with
  | ind x ih =>
  subst ex
  have weak : ∀ {s : ONote}, s.NF → s.repr < o.repr → mc s ≤ (pTape (ofNote s)).length := by
    intro s hs l
    cases s with
    | zero => exact Nat.zero_le _
    | oadd e n a =>
      have := ih _ l hs (by rintro ⟨⟩) rfl
      rw [hgt] at this; omega
  cases o with
  | zero => exact absurd rfl z
  | oadd e n a =>
    have low := ONote.omega0_le_oadd e n a
    have he : e.repr < ε₀ := note_lt ⟨e,h.fst⟩
    have le : e.repr < (ONote.oadd e n a).repr := (lt_pow0 he).trans_le low
    have la : a.repr < (ONote.oadd e n a).repr := (h.snd'.repr_lt).trans_le low
    obtain ⟨m,s,hs,es,hm,rs⟩ := sT_rows h.fst
    have cs := weak hs ((le_add_self.trans_eq es).trans_lt le)
    have ca := weak h.snd la
    have ce := mc_tw h.fst hs es
    rw [pTape_rows h,rs,hgt,hm]
    have np := n.pos
    have q : (n:ℕ)*(m+1+(pTape (ofNote s)).length) ≥ (n-1)+(m+1+(pTape (ofNote s)).length) := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le np
      rw [hj,Nat.add_mul,Nat.one_mul]
      have : j ≤ j*(m+1+(pTape (ofNote s)).length) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    simp only [mc]; omega

/-- **The bounds for the least number of rows.** -/
theorem leastN_ge : ∀ {o : ONote}, o.NF → mc o+2 ≤ leastN o ∧ hgt o+2 ≤ leastN o ∧ mc o+hgt o+1 ≤ leastN o ∧ terms o+2 ≤ leastN o
  | .zero, _ => ⟨le_rfl,le_rfl,Nat.le_succ _,le_rfl⟩
  | .oadd e n a, h => by
    obtain ⟨a1,-,-,a4⟩ := leastN_ge h.snd
    have b : mc e+hgt e ≤ (pTape (ofNote e)).length+(if mc e = 0 then 0 else 1) := by
      by_cases z : e = 0
      · subst z; exact Nat.zero_le _
      · have := block_coef h.fst z
        have p : mc e ≠ 0 := by
          cases e with
          | zero => exact absurd rfl z
          | oadd e' n' a' => have := n'.pos; simp only [mc]; omega
        rw [if_neg p]; exact this
    have hh : hgt e ≤ (pTape (ofNote e)).length := by split_ifs at b <;> omega
    rw [leastN_cons,hgt,terms]
    have np := n.pos
    have q : (n:ℕ)*(1+(pTape (ofNote e)).length) ≥ (n-1)+(1+(pTape (ofNote e)).length) := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le np
      rw [hj,Nat.add_mul,Nat.one_mul]
      have : j ≤ j*(1+(pTape (ofNote e)).length) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    simp only [mc]
    split_ifs at b <;> refine ⟨?_,?_,?_,?_⟩ <;> omega

/-! ## Tapes -/

/-- **The least number of rows below ε₀**, in the cone of every chain root. -/
theorem leastN_le (g : Jumps T F) {o : ONote} (h : o.NF) (u : Reaches (family T n) P) (r : HasRankRaw P o.repr) : leastN o ≤ P.length := by
  obtain ⟨a,b⟩ := ofNote_spec h
  exact rows_least g a (low0 (by rw [b]; exact note_lt ⟨o,h⟩)) u (by rw [b]; exact r)
theorem leastN_met (g : Jumps T F) (n : ℕ) {o : ONote} (h : o.NF) :
    ∃ P, Reaches (family T n) P ∧ HasRankRaw P o.repr ∧ P.length = leastN o := by
  obtain ⟨a,b⟩ := ofNote_spec h
  obtain ⟨x,y,z⟩ := rows_met g n a (low0 (by rw [b]; exact note_lt ⟨o,h⟩))
  exact ⟨_,x,by rw [← b]; exact y,z⟩

/-- **Coefficients, height and terms are bounded by the rows.** -/
theorem coef_rows (g : Jumps T F) {o : ONote} (h : o.NF) (u : Reaches (family T n) P) (r : HasRankRaw P o.repr) :
    mc o+2 ≤ P.length ∧ hgt o+2 ≤ P.length ∧ mc o+hgt o+1 ≤ P.length ∧ terms o+2 ≤ P.length := by
  have l := leastN_le g h u r
  obtain ⟨a,b,c,d⟩ := leastN_ge h
  exact ⟨a.trans l,b.trans l,c.trans l,d.trans l⟩

/-- Equality at the numbers `k > 0`, for the coefficients. -/
theorem coef_sharp (k : ℕ+) : leastN (.oadd 0 k 0) = mc (.oadd 0 k 0)+2 := by
  rw [leastN_cons]
  have a : (pTape (ofNote 0)).length = 0 := rfl
  have b : leastN 0 = 2 := rfl
  have c : mc 0 = 0 := rfl
  rw [a,b]; simp only [mc]; omega
/-- Equality at the towers `ω^(ω^(…))`, for the height and for the sum. -/
theorem hgt_sharp (m : ℕ) : leastN (twN (m+1)) = hgt (twN (m+1))+2 := by
  have b : leastN 0 = 2 := rfl
  have z : (pTape (ofNote 0)).length = 0 := rfl
  rw [twN,leastN_cons,hgt,twN_hgt,b,PNat.one_coe]
  cases m with
  | zero => rw [twN,z]
  | succ m =>
    obtain ⟨j,s,hs,es,hj,rs⟩ := sT_rows (twN_nf m)
    rw [twN_hgt] at hj; subst hj
    have s0 : s = 0 := by
      haveI := hs
      refine ONote.repr_inj.mp ?_
      rw [twN_repr] at es
      exact add_left_cancel (es.trans (add_zero _).symm)
    subst s0
    rw [twN,pTape_rows (twN_nf (m+1)),rs,z,PNat.one_coe]; omega

/-! ## Outside the cones -/
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.Lanes.AstraA8.Five (stable_M short_case)

/-- `stem`, and `k` rows each of which copies everything above the first two rows. -/
def dbl : ℕ → Pat
  | 0 => Above.leaf
  | k+1 => dbl k ++ [againRow 3 (base++dbl k).length]

theorem dbl_len : ∀ k, (dbl k).length = k+1
  | 0 => rfl
  | k+1 => by rw [dbl,List.length_append,dbl_len k]; rfl
theorem dbl_iso : ∀ k, Isolated (dbl k)
  | 0 => BOPath.Above.leaf_solid.iso
  | k+1 => isolated_append (dbl_iso k) fun r m => by
      rw [List.mem_singleton] at m; subst m
      exact .high (by intro x hx; simp [againRow,dbl_len,base] at hx; omega)

theorem dbl_all : ∀ k, OrdK (base++dbl k) ∧ Valid (base++dbl k) ∧ Stable (base++dbl k) ∧ HasRankRaw (base++dbl k) ((2^k : ℕ) : O)
  | 0 => by
    have b := Body.ofBlock BOPath.Above.Product.unit
    rw [List.append_nil] at b
    exact ⟨CNam.stemK_in,b.valid,b.stable,by rw [pow_zero,Nat.cast_one]; exact b.rank⟩
  | k+1 => by
    obtain ⟨o,v,s,r⟩ := dbl_all k
    have pos : 0 < (dbl k).length := by rw [dbl_len]; omega
    have E : base++dbl k++liftAt (base.length+1) (dbl k).length (dbl k) = inflate (base++dbl k) (dbl k) := by
      simp [inflate,RawFrozenSuffixCopy.Lift,liftAt,base]
    have rk : HasRankRaw (inflate (base++dbl k) (dbl k)) ((2^(k+1) : ℕ) : O) := by
      have := add_isolated v s v (dbl_iso k) r r
      rwa [← Nat.cast_add,← Nat.two_mul,← Nat.pow_succ'] at this
    obtain ⟨a,b,c⟩ := again_rank (H:=base) (B:=dbl k) v s le_rfl pos (E ▸ rk)
    have cp := again_copy v le_rfl pos
    have tag : Raw.case (base++dbl k++[againRow 3 (base++dbl k).length]) = .M :=
      short_case v (show 3 ≤ 4 by decide) (by intro q; exact Option.some_ne_none _ (cp.symm.trans q))
    have st := stable_M (RawTransientClosure.valid_concat v v) (RawTransientClosure.stable_concat v s s) cp
    replace st := st.trans (congrArg some E)
    rw [dbl,← List.append_assoc]
    exact ⟨.back (.add o o s (dbl_iso k)) a (.inr (.inl ⟨tag,st⟩)),a,b,c⟩

/-- **Outside the chain cones there is no such bound, not even in the class `OrdK`**: `k+3` rows and rank `2^k`. -/
theorem rows_out (k : ℕ) : OrdK (base++dbl k) ∧ Stable (base++dbl k) ∧ HasRankRaw (base++dbl k) ((2^k : ℕ) : O) ∧ (base++dbl k).length = k+3 :=
  ⟨(dbl_all k).1,(dbl_all k).2.2.1,(dbl_all k).2.2.2,by rw [List.length_append,dbl_len]; simp [base]; omega⟩

/-- So none of these tapes with `k ≥ 2` is in a chain cone. -/
theorem out_cone (g : Jumps T F) (hk : 2 ≤ k) : ¬ ∃ n, Reaches (family T n) (base++dbl k) := by
  rintro ⟨n,w⟩
  obtain ⟨-,-,r,l⟩ := rows_out k
  have p : 0 < 2^k := Nat.two_pow_pos k
  have := (coef_rows g (o:=.oadd 0 ⟨2^k,p⟩ 0) (ONote.NF.oadd_zero _ _) w (by simpa [ONote.repr] using r)).1
  rw [l] at this
  simp only [mc,PNat.mk_coe] at this
  have h : k+1 < 2^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    have := Nat.lt_two_pow_self (n:=j)
    rw [Nat.pow_add]; omega
  omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.coef_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leastN_met
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hgt_sharp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.out_cone
