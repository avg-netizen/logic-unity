import LogicUnity.CrossRepo.RoadCrossRootUniqStay
/-!
# The cost of a description

`cD D` is a number of rows computed from the description alone. `UniqLower` proves that no tree with
long leaves has fewer rows; `UniqShort` writes a tape with exactly so many.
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
/-! ## Weights of notations -/

/-- The sum of `φ g` over the terms `ω^g` of a notation. -/
def wN (φ : ONote → ℕ) : ONote → ℕ
  | .zero => 0
  | .oadd g m r => (m:ℕ)*φ g+wN φ r

theorem wN_aux (φ : ONote → ℕ) (e : ONote) (n : ℕ+) (o : ONote) :
    wN φ (ONote.addAux e n o) ≤ (n:ℕ)*φ e+wN φ o := by
  cases o with
  | zero => exact le_rfl
  | oadd e' n' a' =>
    unfold ONote.addAux
    dsimp only
    split
    · exact Nat.le_add_left _ _
    · next h =>
      obtain rfl := ONote.eq_of_cmp_eq h
      simp only [wN,PNat.add_coe,add_mul]
      omega
    · exact le_rfl

theorem wN_add (φ : ONote → ℕ) : ∀ a b : ONote, wN φ (a+b) ≤ wN φ a+wN φ b
  | .zero, b => by rw [show ONote.zero+b = b from rfl,wN]; omega
  | .oadd e n a, b => by
    have h := wN_aux φ e n (a+b)
    have k := wN_add φ a b
    rw [show ONote.oadd e n a+b = ONote.addAux e n (a+b) from rfl,wN]
    omega

/-- The number of rows of a cut. -/
def nN : ONote → ℕ
  | .zero => 0
  | .oadd g m r => (m:ℕ)*(1+nN g)+nN r

/-- The same without the finite part. -/
def nI : ONote → ℕ := wN fun g => if g = .zero then 0 else 1+nN g

theorem nN_eq : ∀ a, nN a = wN (fun g => 1+nN g) a
  | .zero => rfl
  | .oadd g m r => by rw [nN,wN,nN_eq r]

theorem nN_add (a b : ONote) : nN (a+b) ≤ nN a+nN b := by
  rw [nN_eq,nN_eq a,nN_eq b]; exact wN_add _ a b

theorem nI_add (a b : ONote) : nI (a+b) ≤ nI a+nI b := wN_add _ a b

theorem nI_le : ∀ a, nI a ≤ nN a
  | .zero => le_rfl
  | .oadd g m r => by
    have h : nI r ≤ nN r := nI_le r
    change (m:ℕ)*(if g = .zero then 0 else 1+nN g)+nI r ≤ (m:ℕ)*(1+nN g)+nN r
    split
    · omega
    · omega

/-- An infinite last term absorbs the finite part before it. -/
theorem nN_big {b : ONote} (hb : ∃ g m r, b = .oadd g m r ∧ g ≠ .zero) : ∀ a : ONote,
    (∃ g m r, a+b = .oadd g m r ∧ g ≠ .zero) ∧ nN (a+b) ≤ nI a+nN b
  | .zero => ⟨hb,by rw [show ONote.zero+b = b from rfl]; exact Nat.le_add_left _ _⟩
  | .oadd e n a => by
    obtain ⟨⟨g,m,r,h,g0⟩,l⟩ := nN_big hb a
    have q := wN_aux (fun g => 1+nN g) e n (a+b)
    rw [← nN_eq,← nN_eq] at q
    have i : nI (.oadd e n a) = (n:ℕ)*(if e = .zero then 0 else 1+nN e)+nI a := rfl
    rw [show ONote.oadd e n a+b = ONote.addAux e n (a+b) from rfl,i]
    by_cases ez : e = .zero
    · subst ez
      cases g with
      | zero => exact absurd rfl g0
      | oadd g1 g2 g3 =>
        have : ONote.addAux .zero n (a+b) = a+b := by rw [h]; rfl
        rw [this,if_pos rfl]
        exact ⟨⟨_,m,r,h,g0⟩,by omega⟩
    · rw [if_neg ez]
      refine ⟨?_,by omega⟩
      rw [h]
      unfold ONote.addAux
      dsimp only
      split
      · exact ⟨g,m,r,rfl,g0⟩
      · exact ⟨e,_,_,rfl,ez⟩
      · exact ⟨e,_,_,rfl,ez⟩

theorem nN_cut : ∀ f : ONote, (cutW f).length = nN f
  | .zero => rfl
  | .oadd g m r => by
    rw [cutW,product,List.length_append,Above.lift_len,nN_cut r,RawTransientClosure.copies_len,layer,List.length_append,relabel_len,
      nN_cut g,nN,Nat.mul_comm]
    rfl

theorem nN_tow : ∀ n, nN (towO n) = n+3
  | 0 => rfl
  | n+1 => by
    rw [towO,nN,nN_tow n]; change 1*_+0 = _; omega

theorem nN_rp (v : ℕ) : ∀ n, nN (rpO v n) = n+v+2
  | 0 => by
    change 1*(1+(((v+1:ℕ)*(1+0))+0))+0 = _; omega
  | n+1 => by
    rw [rpO,nN,nN_rp v n]; change 1*_+0 = _; omega

theorem rp_big (v : ℕ) : ∀ n, ∃ g m r, rpO v n = .oadd g m r ∧ g ≠ .zero
  | 0 => ⟨_,_,_,rfl,fun h => by cases h⟩
  | n+1 => ⟨_,_,_,rfl,fun h => by cases n <;> cases h⟩

/-! ## The cost -/

/-- The sum starts at its first letter: this letter is the whole index of its own expression. -/
def stB (i : ℕ) (u v : Expr) : Cnf → Bool
  | (some w,e)::_::_ => decide (e = 0) && eqS (idxDS i u v (pureD w)) [(some w,0)]
  | _ => false

/-- The number of rows of a step with parts of `a` and `b` rows. -/
def stL (i a b : ℕ) : ℕ := 6*i+a+b+6

/-- The source with the form `w`, if every part of `w` has one. -/
def sO : Expr → Option Src
  | .seed => some .seed
  | .move i u v s => if i = 0 ∧ s.isEmpty = true then (sO u).bind fun p => (sO v).bind fun q =>
      if (Src.mv p q).lv4.isSome = true ∧ eqE (form (Src.mv p q).term) (.move i u v s) = true then
        some (.mv p q) else none else none

/-- The number of rows of the shorter literal tape of `w`: `blkW w` or the tape of its source. -/
def cM (w : Expr) : ℕ := match sO w with
  | some p => min (Src.im4 epsStep p).length (blkW w).length
  | none => (blkW w).length

mutual
/-- The cost of an expression. -/
def cE : Expr → ℕ
  | .seed => 5
  | .move i u v s => if s.isEmpty = true then cM (.move i u v s) else
      cH (stL i (cE u) (cE v)) (stB i u v s) s
/-- The cost of the letters of a sum in a step of `K` rows. -/
def cS (K : ℕ) : Cnf → ℕ
  | [] => 0
  | (none,e)::t => K+nN e.1+cS K t
  | (some w,e)::t => K+cE w+nN e.1+cS K t
/-- The cost of a sum with its start. -/
def cH (K : ℕ) (b : Bool) : Cnf → ℕ
  | [] => 3
  | (none,e)::t => 3+(K+nN e.1+cS K t)
  | (some w,e)::t => if b = true then cE w+cS K t else 3+(K+cE w+nN e.1+cS K t)
end

/-- The cost of a digit `ω^g` in the ε-step: three rows for `g = ω`. -/
def eC (g : ONote) : ℕ := if g = omegaNote.1 then 3 else 2+nN g

/-- The cost of a sum in the ε-step. -/
def cP : Cnf → ℕ
  | [] => 0
  | (none,e)::t => eC e.1+cP t
  | (some w,e)::t => 2+cE w+nN e.1+cP t

/-- **The cost of a description.** -/
def cD : Desc → ℕ
  | .low f => 3+wN eC f.1
  | .idx ((some w,e)::t) => if e = 0 then cE w+cP t else 3+cP ((some w,e)::t)
  | .idx c => 3+cP c

theorem eC_le (g : ONote) : eC g ≤ 2+nN g := by
  unfold eC
  split
  next h => subst h; decide
  next => exact le_rfl

theorem cP_le : ∀ c : Cnf, cP c ≤ cS 2 c
  | [] => le_rfl
  | (none,e)::t => by have := cP_le t; have := eC_le e.1; rw [cP,cS]; omega
  | (some w,e)::t => by have := cP_le t; rw [cP,cS]; omega

/-! ## Sums -/

theorem onto_cost {φ : Cnf → ℕ} {δ : Option Expr × NONote → ℕ} (h : ∀ d t, φ (d::t) = δ d+φ t)
    (h0 : φ [] = 0) (o : Option Expr) (e : NONote) (ys : Cnf) : ∀ xs, φ (cnfAddOnto o e ys xs) ≤ φ xs+φ ys
  | [] => by rw [cnfAddOnto]; omega
  | (o1,e1)::t => by
    have := onto_cost h h0 o e ys t
    rw [cnfAddOnto,h]
    split
    · omega
    · rw [h]; omega

theorem add_cost {φ : Cnf → ℕ} {δ : Option Expr × NONote → ℕ} (h : ∀ d t, φ (d::t) = δ d+φ t)
    (h0 : φ [] = 0) (c d : Cnf) : φ (cnfAdd c d) ≤ φ c+φ d := by
  rcases d with _|⟨⟨o,e⟩,t⟩
  · exact Nat.le_add_right _ _
  · exact onto_cost h h0 o e _ c

/-- The cost of one letter. -/
def dC (K : ℕ) (d : Option Expr × NONote) : ℕ := K+(d.1.map cE).getD 0+nN d.2.1

theorem cS_cons (K : ℕ) : ∀ (d : Option Expr × NONote) (t : Cnf), cS K (d::t) = dC K d+cS K t
  | (none,_),_ => by rw [cS]; rfl
  | (some _,_),_ => by rw [cS]; rfl

theorem cS_nil (K : ℕ) : cS K [] = 0 := by rw [cS]

theorem cS_add (K : ℕ) (c d : Cnf) : cS K (cnfAdd c d) ≤ cS K c+cS K d :=
  add_cost (cS_cons K) (cS_nil K) c d

theorem cP_cons : ∀ (d : Option Expr × NONote) (t : Cnf), cP (d::t) =
    (match d with | (none,e) => eC e.1 | (some w,e) => 2+cE w+nN e.1)+cP t
  | (none,_),_ => rfl
  | (some _,_),_ => rfl

theorem cP_add (c d : Cnf) : cP (cnfAdd c d) ≤ cP c+cP d := add_cost cP_cons rfl c d

theorem cS_mul (K : ℕ) (c : Cnf) (f : NONote) : cS K (cnfMulPow c f) ≤ cS K c+nN f.1 := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · rw [cnfMulPow]; exact Nat.le_add_right _ _
  · rw [cnfMulPow]
    split
    · have := nN_add e.1 f.1
      rw [cS_cons,cS_cons,cS_nil,dC,dC]
      change K+(o.map cE).getD 0+nN (e.1+f.1)+0 ≤ K+(o.map cE).getD 0+nN e.1+_+_
      omega
    · exact Nat.le_add_right _ _

/-- The cost of the first letter without the finite part of its exponent. -/
def lI (K : ℕ) : Cnf → ℕ
  | [] => 0
  | (o,e)::_ => K+(o.map cE).getD 0+nI e.1

theorem lI_le (K : ℕ) : ∀ c, lI K c ≤ cS K c
  | [] => Nat.zero_le _
  | (o,e)::t => by have := nI_le e.1; rw [lI,cS_cons,dC]; dsimp only; omega

theorem lI_add (K : ℕ) (c d : Cnf) : lI K (cnfAdd c d) = lI K c ∨ lI K (cnfAdd c d) = lI K d := by
  rcases d with _|⟨⟨o,e⟩,t⟩
  · exact .inl rfl
  · change lI K (cnfAddOnto o e ((o,e)::t) c) = _ ∨ lI K (cnfAddOnto o e ((o,e)::t) c) = _
    rcases c with _|⟨⟨o1,e1⟩,s⟩
    · exact .inr rfl
    · rw [cnfAddOnto]
      split
      · exact .inr rfl
      · exact .inl rfl

/-- One closing row does not change `lI`. -/
theorem lI_one (K : ℕ) (c : Cnf) : lI K (cnfMulPow c nOne) ≤ lI K c := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · exact le_rfl
  · rw [cnfMulPow]
    split
    · have := nI_add e.1 nOne.1
      have z : nI nOne.1 = 0 := rfl
      change K+_+nI (e.1+nOne.1) ≤ K+_+nI e.1
      omega
    · exact le_rfl

/-- An infinite closing exponent counts over `lI` only. -/
theorem cS_big (K : ℕ) {c : Cnf} {f : NONote} (h : ∃ g m r, f.1 = .oadd g m r ∧ g ≠ .zero) (p : 0 < f) :
    cS K (cnfMulPow c f) ≤ lI K c+nN f.1 := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · rw [cnfMulPow,cS_nil]; exact Nat.zero_le _
  · rw [cnfMulPow,if_pos p,cS_cons,cS_nil,dC,lI]
    have := (nN_big h e.1).2
    change K+(o.map cE).getD 0+nN (e.1+f.1)+0 ≤ _
    omega

/-! ## One inscribed row -/

theorem cH_false (K : ℕ) : ∀ c, cH K false c = 3+cS K c
  | [] => by rw [cH,cS]
  | (none,e)::t => by rw [cH,cS]
  | (some w,e)::t => by rw [cH,cS,if_neg Bool.false_ne_true]

theorem cH_le (K : ℕ) (b : Bool) : ∀ c, cH K b c ≤ 3+cS K c
  | [] => by rw [cH,cS]
  | (none,e)::t => by rw [cH,cS]
  | (some w,e)::t => by rw [cH,cS]; split <;> omega

theorem stB_form {i : ℕ} {u v : Expr} : ∀ {s : Cnf}, stB i u v s = true →
    ∃ w d t, s = (some w,0)::d::t ∧ eqS (idxDS i u v (pureD w)) [(some w,0)] = true
  | [], h => by cases h
  | [_], h => by rename_i d; obtain ⟨_|w,e⟩ := d <;> cases h
  | (none,_)::_::_, h => by cases h
  | (some w,e)::d::t, h => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl := of_decide_eq_true a
    exact ⟨w,d,t,rfl,b⟩

theorem cH_two (K : ℕ) (b : Bool) (w : Expr) (t : Cnf) (e : NONote) (d : Option Expr × NONote) (h : d ∈ t) :
    K ≤ cH K b ((some w,e)::t) := by
  have : ∀ t : Cnf, d ∈ t → K ≤ cS K t := by
    intro t
    induction t with
    | nil => intro h; cases h
    | cons a t ih =>
      intro m
      rw [cS_cons,dC]; omega
  have := this t h
  rw [cH]; split <;> omega

theorem stp_count (i : ℕ) (P Q : Pat) (j : ℕ) : (stp i P Q j).length = stL i P.length Q.length := by
  have l : ∀ (i j : ℕ), (lifted epsStep i j).length = 6*i+2 := by
    intro i
    induction i with
    | zero => intro j; rfl
    | succ i ih =>
      intro j
      have e : lifted epsStep (i+1) = largeRows (lifted epsStep i) := Function.iterate_succ_apply' _ _ _
      rw [e,largeRows,capStep,Product.movePosition,Product.attach,Product.attach]
      simp [Product.atBlock,Product.extendBy,Product.pairAt,Product.placed,relabel_len,arityPair,ih]
      omega
  simp [stp,Product.inscribe,Product.attach,Product.writeAt,Product.placed,Product.atBlock,Product.extendBy,
    Product.pairAt,relabel_len,arityPair,l,stL]
  omega

theorem blkWS_len : ∀ (c : Cnf) (T : ℕ → Pat) (U : Pat), U.length ≤ (blkWS T U c).length
  | [], _, _ => by rw [blkWS]
  | (none,e)::t, T, U => by
    have := blkWS_len t T (U ++ Product.placed T (cutW e.1) (slot U))
    rw [blkWS]; rw [List.length_append] at this; omega
  | (some w,e)::t, T, U => by
    have := blkWS_len t T (U ++ Product.placed T (product (blkW w) (cutW e.1)) (slot U))
    rw [blkWS]; rw [List.length_append] at this; omega

theorem blkW_pos (u v : Expr) (s : Cnf) (i : ℕ) : (blkW u).length+stL i (blkW u).length (blkW v).length ≤
    (blkW (.move i u v s)).length := by
  have := blkWS_len s (stp i (blkW u) (blkW v)) (blkW u ++ stp i (blkW u) (blkW v) (slot (blkW u)))
  rw [List.length_append,stp_count] at this
  rw [blkW]; exact this

theorem cM_blk (w : Expr) : cM w ≤ (blkW w).length := by
  unfold cM
  split
  · exact Nat.min_le_right _ _
  · exact le_rfl

theorem sO_move {i : ℕ} {u v : Expr} {s : Cnf} {r : Src} (h : sO (.move i u v s) = some r) : ∃ p q,
    sO u = some p ∧ sO v = some q ∧ r = .mv p q ∧ (Src.mv p q).lv4.isSome = true ∧
      form (Src.mv p q).term = .move i u v s ∧ s = [] := by
  rw [sO] at h
  split at h
  swap
  · cases h
  next z =>
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next y =>
    obtain rfl := Option.some.inj h
    exact ⟨p,q,hp,hq,rfl,y.1,eqE_sound _ _ y.2,by simpa using z.2⟩
  next => cases h

theorem im4_parts (p q : Src) : (Src.im4 epsStep p).length ≤ (Src.im4 epsStep (.mv p q)).length ∧
    (Src.im4 epsStep q).length ≤ (Src.im4 epsStep (.mv p q)).length := by
  have h := stp_count 0 (Src.im4 epsStep p) (Src.im4 epsStep q)
    (slot (seqB epsStep (Src.im4 epsStep p) ((Src.lv4 p).getD 0) (Src.ht4 (.mv p q))))
  rw [stL] at h
  rw [show Src.im4 epsStep (.mv p q) = _ ++ stp 0 (Src.im4 epsStep p) (Src.im4 epsStep q) _ from rfl,
    List.length_append,h]
  omega

theorem im4_five : ∀ p : Src, 5 ≤ (Src.im4 epsStep p).length
  | .seed => by decide
  | .mv p q => (im4_five p).trans (im4_parts p q).1

/-- The tape of the source is not shorter than the cost. -/
theorem cE_src : ∀ (w : Expr) {p : Src}, sO w = some p → cE w ≤ (Src.im4 epsStep p).length
  | .seed, p, h => by
    rw [sO] at h
    obtain rfl := Option.some.inj h
    rw [cE]; exact im4_five _
  | .move i u v s, p, h => by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := sO_move h
    rw [cE,if_pos (show ([] : Cnf).isEmpty = true from rfl),cM,h]
    exact Nat.min_le_left _ _

theorem cE_five : ∀ w : Expr, 5 ≤ cE w
  | .seed => by rw [cE]
  | .move i u v s => by
    rw [cE]
    split
    · have := blkW_pos u v s i
      rw [stL] at this
      unfold cM
      split
      next p _ => have := im4_five p; omega
      next => omega
    · rcases s with _|⟨⟨_|w,e⟩,t⟩
      · next h => exact absurd rfl h
      · rw [cH,stL]; omega
      · have := cE_five w
        rw [cH,stL]; split <;> omega

mutual
/-- No literal tape `blkW w` is shorter. -/
theorem cE_blk : ∀ w : Expr, cE w ≤ (blkW w).length
  | .seed => by rw [cE,blkW]; decide
  | .move i u v s => by
    have hu := cE_blk u
    have hv := cE_blk v
    have h := cS_blk s (T:=stp i (blkW u) (blkW v))
      (U:=blkW u ++ stp i (blkW u) (blkW v) (slot (blkW u))) (m:=stL i (cE u) (cE v)) fun j => by
        rw [stp_count,stL,stL]; omega
    have := cH_le (stL i (cE u) (cE v)) (stB i u v s) s
    have := cE_five u
    rw [cE]
    split
    · exact cM_blk _
    · rw [List.length_append,stp_count] at h
      rw [blkW]
      omega
theorem cS_blk : ∀ (c : Cnf) {T : ℕ → Pat} {U : Pat} {m : ℕ}, (∀ j, m ≤ (T j).length) →
    U.length+cS m c ≤ (blkWS T U c).length
  | [], T, U, m, _ => by rw [blkWS,cS]; exact le_rfl
  | (none,e)::t, T, U, m, h => by
    have a := cS_blk t (U:=U ++ Product.placed T (cutW e.1) (slot U)) h
    have b := h (slot U)
    rw [List.length_append,Product.placed,List.length_append,relabel_len,nN_cut] at a
    rw [blkWS,cS,Product.placed]
    omega
  | (some w,e)::t, T, U, m, h => by
    have a := cS_blk t (U:=U ++ Product.placed T (product (blkW w) (cutW e.1)) (slot U)) h
    have b := h (slot U)
    have c := cE_blk w
    rw [List.length_append,Product.placed,List.length_append,relabel_len,product,List.length_append,
      Above.lift_len,nN_cut] at a
    rw [blkWS,cS,Product.placed,product]
    omega
end

/-! ## The index of an expression in a step -/

mutual
theorem eqE_refl : ∀ w : Expr, eqE w w = true
  | .seed => by rw [eqE]
  | .move i u v s => by rw [eqE,eqE_refl u,eqE_refl v,eqS_refl s]; simp
theorem eqS_refl : ∀ c : Cnf, eqS c c = true
  | [] => by rw [eqS]
  | (none,e)::t => by rw [eqS,eqS_refl t]; simp
  | (some w,e)::t => by rw [eqS,eqE_refl w,eqS_refl t]; simp
end

theorem part_cost (i : ℕ) (u v : Expr) (s : Cnf) : cE u ≤ cE (.move i u v s) ∧ cE v ≤ cE (.move i u v s) ∧
    ∀ w e t, s = (some w,e)::t → cE w ≤ cE (.move i u v s) := by
  have p := blkW_pos u v s i
  have a := cE_blk u
  have b := cE_blk v
  rw [stL] at p
  have key : ∀ x, x ≤ cE u ∨ x ≤ cE v → x ≤ cE (.move i u v s) := by
    intro x hx
    rw [cE]
    split
    · unfold cM
      split
      next r hr =>
        obtain ⟨p',q',hp,hq,rfl,_⟩ := sO_move hr
        have := cE_src u hp
        have := cE_src v hq
        have := im4_parts p' q'
        omega
      next => omega
    next ne =>
    have k : ∀ y, y ≤ stL i (cE u) (cE v) → y ≤ cH (stL i (cE u) (cE v)) (stB i u v s) s := by
      intro y hy
      cases q : stB i u v s with
      | false =>
        rw [cH_false]
        rcases s with _|⟨d,t⟩
        · exact absurd rfl ne
        · rw [cS_cons,dC]; omega
      | true =>
        obtain ⟨w,d,t,rfl,_⟩ := stB_form q
        exact hy.trans (cH_two _ _ _ _ _ d List.mem_cons_self)
    exact k x (by rw [stL]; omega)
  refine ⟨key _ (.inl le_rfl),key _ (.inr le_rfl),?_⟩
  rintro w e t rfl
  rw [cE,if_neg (by simp),cH]
  split <;> omega

theorem topE_cost (i : ℕ) (u v : Expr) (s : Cnf) : cE (topE u v s) ≤ cE (.move i u v s) := by
  obtain ⟨a,b,c⟩ := part_cost i u v s
  have m : cE (maxE u v) ≤ cE (.move i u v s) := by rcases maxE_cases u v with h|h <;> rw [h] <;> assumption
  unfold topE
  split
  · next w e t =>
    rcases maxE_cases (maxE u v) w with h|h
    · rw [h]; exact m
    · rw [h]; exact c w e t rfl
  · exact m

/-- **What the index of an expression costs**: nothing, one letter that starts a sum by itself, or
the sum of an expression with the same head. -/
theorem idx_cost (i : ℕ) (u v : Expr) (hu : GoodE u) (hv : GoodE v) : ∀ (n : ℕ) (w : Expr), GoodE w →
    idxS i u v n w = [] ∨
    (∃ x, idxS i u v n w = [(some x,0)] ∧ cE x ≤ cE w ∧ idxDS i u v (pureD x) = [(some x,0)]) ∨
    ∃ s, idxS i u v n w = s ∧ s ≠ [] ∧ cH (stL i (cE u) (cE v)) (stB i u v s) s ≤ cE w
  | 0, w, _ => .inl (by cases w <;> rfl)
  | n+1, .seed, _ => .inl rfl
  | n+1, .move j u' v' s, g => by
    obtain ⟨gu,gv,gs,fu,fv,fs⟩ := g.parts
    have top : GoodE (topE u' v' s) := by
      have m : GoodE (maxE u' v') := by rcases maxE_cases u' v' with h|h <;> rw [h] <;> assumption
      unfold topE
      split
      · rcases maxE_cases (maxE u' v') _ with h|h
        · rw [h]; exact m
        · rw [h]; exact gs.head
      · exact m
    obtain ⟨k,wt⟩ : ∃ k, (Expr.move j u' v' s).wt = k+1 := Nat.exists_eq_succ_of_ne_zero (by rw [Expr.wt]; omega)
    unfold idxS
    split
    swap
    · exact .inl rfl
    next h1 =>
    split
    next h2 =>
      split
      next h3 =>
        refine .inr (.inl ⟨_,rfl,le_rfl,?_⟩)
        change idxS i u v (Expr.move j u' v' s).wt _ = _
        rw [wt]
        unfold idxS
        rw [if_pos h1,if_pos h2,if_pos h3]
      next => exact .inl rfl
    next h2 =>
    split
    next h3 =>
      have e : (some (j,u',v') : SKey) = some (i,u,v) := by
        refine sameS_eq (k:=some (i,u,v)) (k':=some (j,u',v')) ⟨hu,hv⟩ ⟨gu,gv⟩ ?_
        change sameK (i,u,v) (j,u',v') = true
        unfold sameK
        rw [h3.1,h3.2.1,h3.2.2]
        simp
      obtain ⟨e1,e2⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨e2,e3⟩ := Prod.mk.inj e2
      subst e1 e2 e3
      by_cases s0 : s = []
      · exact .inl s0
      · refine .inr (.inr ⟨s,rfl,s0,?_⟩)
        rw [cE,if_neg (by simpa using s0)]
    next h3 =>
    split
    next h4 =>
      refine .inr (.inl ⟨_,rfl,le_rfl,?_⟩)
      change idxS i u v (Expr.move j u' v' s).wt _ = _
      rw [wt]
      unfold idxS
      rw [if_pos h1,if_neg h2,if_neg h3,if_pos h4]
    next =>
      have c := topE_cost j u' v' s
      rcases idx_cost i u v hu hv n _ top with h|⟨x,h,l,q⟩|⟨x,h,l,q⟩
      · exact .inl h
      · exact .inr (.inl ⟨x,h,l.trans c,q⟩)
      · exact .inr (.inr ⟨x,h,l,q.trans c⟩)

theorem cD_three : ∀ D : Desc, 3 ≤ cD D
  | .low f => by rw [cD]; omega
  | .idx [] => le_rfl
  | .idx ((none,e)::t) => Nat.le_add_right 3 (cP ((none,e)::t))
  | .idx ((some w,e)::t) => by have := cE_five w; rw [cD]; split <;> omega

theorem cD_head (w : Expr) (e : NONote) (t : Cnf) : cE w ≤ cD (.idx ((some w,e)::t)) := by
  rw [cD]
  split
  · omega
  · rw [cP]; omega

theorem cD_pure (w : Expr) : cD (pureD w) = cE w := by
  rw [pureD,cD,if_pos rfl]; rfl

/-- The start of a longer sum. -/
theorem start_cost (K i : ℕ) (u v : Expr) (c d : Cnf) (ne : c ≠ []) :
    cH K (stB i u v (cnfAdd c d)) (cnfAdd c d) ≤ cH K (stB i u v c) c+cS K d := by
  cases q : stB i u v c with
  | false =>
    have := cH_le K (stB i u v (cnfAdd c d)) (cnfAdd c d)
    have := cS_add K c d
    rw [cH_false]; omega
  | true =>
    obtain ⟨w,a,t,rfl,h⟩ := stB_form q
    rcases d with _|⟨⟨o,e⟩,r⟩
    · change cH K (stB i u v ((some w,0)::a::t)) _ ≤ _
      rw [q]; exact Nat.le_add_right _ _
    · change cH K (stB i u v (cnfAddOnto o e ((o,e)::r) _)) (cnfAddOnto o e ((o,e)::r) _) ≤ _
      have three : 3 ≤ cH K true ((some w,0)::a::t) := by
        have := cE_five w
        rw [cH,if_pos rfl]; omega
      have l : ∀ b, cH K b ((o,e)::r) ≤ cH K true ((some w,0)::a::t)+cS K ((o,e)::r) := fun b => by
        have := cH_le K b ((o,e)::r)
        omega
      rw [cnfAddOnto]
      split
      · exact l _
      · have nn : ∃ x y, cnfAddOnto o e ((o,e)::r) (a::t) = x::y := by
          obtain ⟨oa,ea⟩ := a
          rw [cnfAddOnto]
          split
          · exact ⟨_,_,rfl⟩
          · exact ⟨_,_,rfl⟩
        have m : cS K (cnfAddOnto o e ((o,e)::r) (a::t)) ≤ cS K (a::t)+cS K ((o,e)::r) :=
          onto_cost (cS_cons K) (cS_nil K) o e _ _
        obtain ⟨x,y,h'⟩ := nn
        have b : stB i u v ((some w,0)::cnfAddOnto o e ((o,e)::r) (a::t)) = true := by
          rw [h']
          change (decide ((0:NONote) = 0) && _) = true
          rw [h]; simp
        rw [b,cH,cH,if_pos rfl,if_pos rfl]
        omega

theorem headS_cost (i : ℕ) (u v : Expr) (J : Cnf) (ne : J ≠ []) :
    cE (headS i u v J) ≤ cH (stL i (cE u) (cE v)) (stB i u v J) J := by
  rcases headS_or i u v J with h|⟨w,rfl,_,h⟩
  · rw [h,cE,if_neg (by simpa using ne)]
  · rw [h]
    change _ ≤ cH _ false _
    rw [cH_false,cS]; omega

/-- **One inscribed row**: the cost of the new expression is at most the cost of the base and the cost
of the sum in the step. -/
theorem fin_cost {D : Desc} (hu : GoodE u) (hv : GoodE v) (ok : D.Ok) (ne : d ≠ []) :
    cE (headS i u v (cnfAdd (idxDS i u v D) d)) ≤ cD D+cS (stL i (cE u) (cE v)) d := by
  refine (headS_cost i u v _ (add_ne ne)).trans ?_
  have t := cD_three D
  have z : cH (stL i (cE u) (cE v)) (stB i u v (cnfAdd [] d)) (cnfAdd [] d) ≤ 3+cS (stL i (cE u) (cE v)) d := by
    have := cH_le (stL i (cE u) (cE v)) (stB i u v (cnfAdd [] d)) (cnfAdd [] d)
    have := cS_add (stL i (cE u) (cE v)) [] d
    rw [cS_nil] at this; omega
  cases D with
  | low f => exact z.trans (by omega)
  | idx c =>
    obtain ⟨gc,_,w,f,r,rfl⟩ := ok
    have l := cD_head w f r
    change cH _ (stB i u v (cnfAdd (idxS i u v w.wt w) d)) (cnfAdd (idxS i u v w.wt w) d) ≤ _
    rcases idx_cost i u v hu hv w.wt w gc.head with h|⟨x,h,lx,q⟩|⟨x,h,s0,q⟩
    · rw [h]; omega
    · rw [h]
      rcases d with _|⟨⟨o,e⟩,r'⟩
      · exact absurd rfl ne
      change cH _ (stB i u v (cnfAddOnto o e ((o,e)::r') [(some x,0)])) (cnfAddOnto o e ((o,e)::r') [(some x,0)]) ≤ _
      rw [cnfAddOnto]
      split
      · refine (cH_le _ _ _).trans (by omega)
      · rw [cnfAddOnto]
        have b : stB i u v ((some x,0)::(o,e)::r') = true := by
          change (decide ((0:NONote) = 0) && _) = true
          rw [q,eqS_refl]; simp
        rw [b,cH,if_pos rfl]; omega
    · rw [h]
      have := start_cost (stL i (cE u) (cE v)) i u v x d s0
      omega

/-! ## One ε-row -/

theorem powN_cost (e : NONote) : wN eC (powN e).1 = eC e.1 := by
  change 1*eC e.1+0 = _; omega

theorem note_cost : ∀ d : Cnf, (∀ x ∈ d, x.1 = none) → wN eC (noteOf d).1 ≤ cP d
  | [], _ => le_rfl
  | (some w,e)::t, h => by cases h _ List.mem_cons_self
  | (none,e)::t, h => by
    have a := note_cost t fun x m => h x (List.mem_cons_of_mem _ m)
    have b := wN_add eC (powN e).1 (noteOf t).1
    rw [powN_cost] at b
    change wN eC ((powN e).1+(noteOf t).1) ≤ _
    rw [cP]; omega

theorem Desc_add_cost (D : Desc) (ok : D.Ok) (g : Good d) : cD (D.add d) ≤ cD D+cP d := by
  cases D with
  | low f =>
    rcases d with _|⟨⟨_|w,e⟩,t⟩
    · have b := wN_add eC f.1 0
      change 3+wN eC (f.1+0) ≤ 3+wN eC f.1+0
      have : wN eC 0 = 0 := rfl
      omega
    · have a := note_cost ((none,e)::t) fun x m => allNone_of_lt (none_small g.sorted) x.1 x.2 m
      have b := wN_add eC f.1 (noteOf ((none,e)::t)).1
      change 3+wN eC (f.1+(noteOf ((none,e)::t)).1) ≤ 3+wN eC f.1+_
      omega
    · change cD (.idx ((some w,e)::t)) ≤ 3+_+_
      rw [cD]
      split
      · rw [cP]; omega
      · omega
  | idx c =>
    obtain ⟨gc,_,w,f,r,rfl⟩ := ok
    change cD (.idx (cnfAdd ((some w,f)::r) d)) ≤ _
    rcases d with _|⟨⟨o,e⟩,t⟩
    · exact Nat.le_add_right _ _
    have three := cD_three (.idx ((some w,f)::r))
    have alt : ∀ x : Cnf, cD (.idx x) ≤ 3+cP x := by
      rintro (_|⟨⟨_|y,g⟩,s⟩)
      · exact le_rfl
      · exact le_rfl
      · rw [cD]
        split
        · rw [cP]; omega
        · exact le_rfl
    change cD (.idx (cnfAddOnto o e ((o,e)::t) ((some w,f)::r))) ≤ _
    rw [cnfAddOnto]
    split
    · have := alt ((o,e)::t); omega
    · have m : cP (cnfAddOnto o e ((o,e)::t) r) ≤ cP r+cP ((o,e)::t) := onto_cost cP_cons rfl o e _ _
      rw [cD,cD]
      split
      · omega
      · rw [cP,cP]; omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
