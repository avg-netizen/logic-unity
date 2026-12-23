import LogicUnity.CrossRepo.RoadCrossRootUniqLean
/-!
# No literal cut and no literal epsilon block is shorter than its computed length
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
open Compose.Tm (expo pathLeaf readName Zone top)
open Compose (Tm)

/-! ## Notations -/

theorem nN_pow (a : NONote) : nN (PointerCover.Stack.pow a).1 = 1+nN a.1 := by
  change nN (.oadd a.1 1 .zero) = _
  rw [nN,nN]; simp

theorem below_pow (e : NONote) : e.repr < (ω:O)^e.repr := by
  refine lt_of_le_of_ne (right_le_opow _ one_lt_omega0) fun h => ?_
  exact absurd (epsilon_zero_le_of_omega0_opow_le h.ge) (not_le.mpr (note_lt e))

/-- The leading exponent of a notation. -/
theorem note_lead (a : NONote) (p : 0 < a.repr) : ∃ e : NONote, 1+nN e.1 ≤ nN a.1 ∧
    (ω:O)^e.repr ≤ a.repr ∧ a.repr*ω = (ω:O)^e.repr*ω := by
  obtain ⟨o,nf⟩ := a
  cases o with
  | zero => exact absurd p (lt_irrefl _)
  | oadd e n r =>
    have lo : (ω:O)^e.repr ≤ (ONote.oadd e n r).repr :=
      (Ordinal.le_mul_left _ (by exact_mod_cast n.pos)).trans le_self_add
    have hi : (ONote.oadd e n r).repr < (ω:O)^(e.repr+1) := by
      have up : (ONote.oadd e n r).repr = ω^e.repr*(n:O)+r.repr := rfl
      rw [up,opow_add_one]
      refine (add_lt_add_right nf.snd'.repr_lt _).trans_le ?_
      rw [←mul_add_one]
      exact mul_le_mul_right (by exact_mod_cast (natCast_lt_omega0 (n+1)).le) _
    refine ⟨⟨e,nf.fst⟩,?_,lo,?_⟩
    · change 1+nN e ≤ (n:ℕ)*(1+nN e)+nN r
      have := Nat.le_mul_of_pos_left (1+nN e) n.pos
      omega
    · have g : Ordinal.log ω (ONote.oadd e n r).repr = e.repr := by
        refine le_antisymm (Order.lt_add_one_iff.mp ?_) ?_
        · exact (lt_opow_iff_log_lt one_lt_omega0 p.ne').mp hi
        · exact (opow_le_iff_le_log one_lt_omega0 p.ne').mp lo
      have := first_power p
      change (ONote.oadd e n r).repr*ω = (ω:O)^Ordinal.log ω (ONote.oadd e n r).repr*ω at this
      rw [g] at this
      exact this

theorem nN_mul {a b f : NONote} (p : 0 < a.repr) (h : f.repr = a.repr*(ω:O)^b.repr) :
    nN f.1 ≤ nN a.1+nN b.1 := by
  rcases eq_or_ne b.repr 0 with z|z
  · rw [z,opow_zero,mul_one] at h
    rw [note_inj h]; omega
  obtain ⟨e,l,_,q⟩ := note_lead a p
  rw [mul_power_of_first q (pos_iff_ne_zero.mpr z),← NONote.repr_add,← PointerCover.Stack.repr_pow] at h
  have := nN_add e.1 b.1
  rw [note_inj h,nN_pow]
  change 1+nN (e.1+b.1) ≤ _
  omega

theorem nN_self {a f : NONote} (p : 0 < a.repr) (h : f.repr = a.repr*(ω:O)^a.repr) :
    nN f.1 ≤ nN a.1+1 := by
  obtain ⟨e,_,l,q⟩ := note_lead a p
  have ab : e.repr+a.repr = a.repr := by
    obtain ⟨c,hc⟩ := exists_add_of_le l
    rw [hc,← add_assoc,add_of_omega0_opow_le (below_pow e) le_rfl]
  rw [mul_power_of_first q p,ab,← PointerCover.Stack.repr_pow] at h
  rw [note_inj h,nN_pow]; omega

/-! ## Pure blocks -/

theorem nN_cnf : ∀ s : PointerCover.Stack.Script, nN (PointerCover.Stack.cnf s).1 ≤ wt s
  | .nil => le_rfl
  | .say _ => by change nN (NONote.ofNat 1).1 ≤ 1; decide
  | .seq s t => (nN_add _ _).trans (Nat.add_le_add (nN_cnf s) (nN_cnf t))
  | .loop s a => by
    have hs := nN_cnf s
    have ha := nN_cnf a
    rw [PointerCover.Stack.cnf,wt]
    rcases eq_or_ne (PointerCover.Stack.cnf s).repr 0 with z|z
    · have e : PointerCover.Stack.cnf s*PointerCover.Stack.pow (PointerCover.Stack.cnf a) = 0 :=
        note_inj (by rw [NONote.repr_mul,z,zero_mul]; rfl)
      rw [e]; exact Nat.zero_le _
    · have := nN_mul (b:=PointerCover.Stack.cnf a) (pos_iff_ne_zero.mpr z)
        (f:=PointerCover.Stack.cnf s*PointerCover.Stack.pow (PointerCover.Stack.cnf a))
        (by rw [NONote.repr_mul]; exact congrArg _ (PointerCover.Stack.repr_pow _))
      omega

/-- The value of a pointer word, computed from the lean script. -/
theorem note_lean (w : List ℕ) : PointerCover.Stack.note w = PointerCover.Stack.cnf (leanR 3 w) :=
  note_inj (by
    change (PointerCover.Stack.cnf (PointerCover.Stack.Script.read 3 w)).repr = _
    rw [PointerCover.Stack.cnf_exact,PointerCover.Stack.cnf_exact,leanR_size])

/-- **The exponent of a pure block** has at most as many rows as the block. -/
theorem score_short {U : Pat} {e : ONote} {n : ℕ+} {r : ONote}
    (h : (PointerCover.Stack.score (stem++U)).1 = .oadd e n r) : nN e ≤ U.length := by
  have a := nN_cnf (leanR 3 (RawPointerWords.decode (stem++U)))
  have b := leanR_wt (RawPointerWords.decode (stem++U)) 3
  have l : (RawPointerWords.decode (stem++U)).length = U.length+1 := by
    rw [RawPointerWords.decode,List.length_map,List.length_drop,List.length_append]
    change 3+U.length-2 = _; omega
  rw [← note_lean] at a
  change nN (PointerCover.Stack.score (stem++U)).1 ≤ _ at a
  rw [h,nN] at a
  have := Nat.le_mul_of_pos_left (1+nN e) n.pos
  omega

/-! ## Zones -/

theorem zone_sum {f : NONote} {a b x : O} (h : Zone (some f) x) (e : x = a+b) :
    Zone (some f) a ∨ Zone (some f) b := by
  subst e
  by_contra! c
  have ha : a < ε_ f.repr := lt_of_not_ge fun g => c.1 ⟨g,le_self_add.trans_lt h.2⟩
  have hb : b < ε_ f.repr := lt_of_not_ge fun g => c.2 ⟨g,le_add_self.trans_lt h.2⟩
  have p := isPrincipal_add_omega0_opow (ε_ f.repr)
  rw [omega0_opow_epsilon] at p
  exact absurd (p ha hb) (not_lt.mpr h.1)

theorem zone_mul {f : NONote} {a b x : O} (p : 0 < a) (h : Zone (some f) x) (e : x = a*(ω:O)^b) :
    Zone (some f) a ∨ Zone (some f) b := by
  subst e
  have pb : (0:O) < ω^b := opow_pos _ omega0_pos
  by_contra! c
  have ha : a < ε_ f.repr := lt_of_not_ge fun g => c.1 ⟨g,(Ordinal.le_mul_left _ pb).trans_lt h.2⟩
  have hb : b < ε_ f.repr := lt_of_not_ge fun g => c.2 ⟨g,
    ((right_le_opow _ one_lt_omega0).trans (Ordinal.le_mul_right _ p)).trans_lt h.2⟩
  have q := isPrincipal_add_omega0_opow (ε_ f.repr)
  rw [omega0_opow_epsilon] at q
  have : a*(ω:O)^b < ε_ f.repr := by
    refine (mul_le_mul_left (right_le_opow a one_lt_omega0) _).trans_lt ?_
    rw [← opow_add]
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (q ha hb)).trans_eq (omega0_opow_epsilon _)
  exact absurd this (not_lt.mpr h.1)

/-! ## The invariant -/

/-- What a reading `A` needs at least: the rows of its notation, or of the epsilon number of its zone. -/
structure Fit (A : Tm) (L : ℕ) : Prop where
  low : ∀ f : NONote, A.val = f.repr → nN f.1 ≤ L
  eps : ∀ f : NONote, Zone (some f) A.val → 3+wN eC f.1 ≤ L

theorem Fit.mono {A : Tm} {L M : ℕ} (h : Fit A L) (l : L ≤ M) : Fit A M :=
  ⟨fun f e => (h.low f e).trans l,fun f e => (h.eps f e).trans l⟩

theorem eps_big (f : NONote) : ε₀ ≤ ε_ f.repr := epsilon_jump.normal.strictMono.monotone (zero_le (a:=f.repr))

theorem Fit.of_eps {A : Tm} {L : ℕ} {g : NONote} (e : A.val = ε_ g.repr) (h : 3+wN eC g.1 ≤ L) : Fit A L where
  low := fun f q => absurd (note_lt f) (not_lt.mpr (q ▸ e ▸ eps_big g))
  eps := fun f z => by
    have := Zone.unique (h:=some g) z ⟨e.ge,e ▸ epsilon_jump.normal.strictMono (lt_add_one _)⟩
    rw [Option.some.inj this]; exact h

theorem Fit.of_low {A : Tm} {L : ℕ} (e : A.val < ε₀) (h : ∀ f : NONote, A.val = f.repr → nN f.1 ≤ L) : Fit A L where
  low := h
  eps := fun f z => absurd e (not_lt.mpr ((eps_big f).trans z.1))

theorem fit_add {A B C : Tm} {L M : ℕ} (a : Fit A L) (b : Fit B M) (h : C.val = A.val+B.val) : Fit C (L+M) where
  low := fun f e => by
    obtain ⟨u,hu⟩ := Compose.Tm.note_exists ((le_self_add.trans_eq (h.symm.trans e)).trans_lt (note_lt f))
    obtain ⟨v,hv⟩ := Compose.Tm.note_exists ((le_add_self.trans_eq (h.symm.trans e)).trans_lt (note_lt f))
    have q : f = u+v := note_inj (by rw [NONote.repr_add,hu,hv,← h,e])
    have := nN_add u.1 v.1
    have := a.low u hu.symm
    have := b.low v hv.symm
    rw [q]; change nN (u.1+v.1) ≤ _; omega
  eps := fun f z => by
    rcases zone_sum z h with q|q
    · have := a.eps f q; omega
    · have := b.eps f q; omega

theorem fit_mul {A B C : Tm} {L M : ℕ} (p : 0 < A.val) (a : Fit A L) (b : Fit B M)
    (h : C.val = A.val*(ω:O)^B.val) : Fit C (L+M) where
  low := fun f e => by
    have la : A.val ≤ f.repr := (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans_eq (h.symm.trans e)
    have lb : B.val ≤ f.repr := ((right_le_opow _ one_lt_omega0).trans (Ordinal.le_mul_right _ p)).trans_eq
      (h.symm.trans e)
    obtain ⟨u,hu⟩ := Compose.Tm.note_exists (la.trans_lt (note_lt f))
    obtain ⟨v,hv⟩ := Compose.Tm.note_exists (lb.trans_lt (note_lt f))
    have := nN_mul (a:=u) (b:=v) (f:=f) (hu ▸ p) (by rw [hu,hv,← h,e])
    have := a.low u hu.symm
    have := b.low v hv.symm
    omega
  eps := fun f z => by
    rcases zone_mul p z h with q|q
    · have := a.eps f q; omega
    · have := b.eps f q; omega

theorem fit_self {A C : Tm} {L : ℕ} (p : 0 < A.val) (a : Fit A L)
    (h : C.val = A.val*(ω:O)^A.val) : Fit C (L+1) where
  low := fun f e => by
    have la : A.val ≤ f.repr := (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans_eq (h.symm.trans e)
    obtain ⟨u,hu⟩ := Compose.Tm.note_exists (la.trans_lt (note_lt f))
    have := nN_self (a:=u) (f:=f) (hu ▸ p) (by rw [hu,← h,e])
    have := a.low u hu.symm
    omega
  eps := fun f z => by
    rcases zone_mul p z h with q|q <;> have := a.eps f q <;> omega

theorem nat_note {B : Tm} {n : ℕ} (h : Compose.Tm.nat B = some n) : B.val = (NONote.ofNat n).repr :=
  (Compose.Tm.nat_val h).trans (ONote.repr_ofNat n).symm

theorem eC_add (f g : NONote) : wN eC (f+g).1 ≤ wN eC f.1+wN eC g.1 := wN_add _ f.1 g.1

theorem eC_index (n : ℕ) : wN eC (PointerCover.Stack.pow (NONote.ofNat n)).1 ≤ 2+nN (NONote.ofNat n).1 := by
  have := eC_le (NONote.ofNat n).1
  change (1:ℕ)*eC _+0 ≤ _
  omega

theorem index_fit {A B C : Tm} {L M : ℕ} (a : Fit A L) (b : Fit B M)
    (h : Compose.Tm.indexTm A B = some C) : Fit C (L+2+M) := by
  unfold Compose.Tm.indexTm at h
  split at h
  next f n e =>
    obtain rfl := Option.some.inj h
    refine .of_eps (Compose.Tm.val_atom _) ?_
    have h1 := a.eps f ⟨(Compose.Tm.val_atom f).ge,by
      rw [Compose.Tm.val_atom]; exact epsilon_jump.normal.strictMono (lt_add_one _)⟩
    have h2 := b.low _ (nat_note e)
    have h3 := eC_index n
    have h4 := eC_add f (PointerCover.Stack.pow (NONote.ofNat n))
    omega
  next => cases h

theorem next_fit {A : Tm} {L : ℕ} (n : Compose.Tm.Nf A) (l : 0 < L) (a : Fit A L) :
    Fit (Compose.Tm.nextTm A) (L+2) := by
  have t := Compose.Tm.top_spec n
  unfold Compose.Tm.nextTm
  cases q : top A with
  | none =>
    refine .of_eps (g:=0) (Compose.Tm.val_atom _) ?_
    change 3+0 ≤ _; omega
  | some f =>
    rw [q] at t
    refine .of_eps (Compose.Tm.val_atom _) ?_
    have h1 := a.eps f t
    have h2 := eC_add f (NONote.ofNat 1)
    have h3 : wN eC (NONote.ofNat 1).1 = 2 := by decide
    omega

/-- **No reading is shorter than its computed length**, if none of the leaves is. -/
theorem expo_fit {leaf : Pat → Option Tm} (s : Compose.Tm.Sound leaf)
    (r : ∀ {U A}, leaf U = some A → Fit A U.length) :
    ∀ k {U A}, expo leaf k U = some A → Fit A U.length
  | 0,_,_,h => by cases h
  | k+1,U,A,h => by
    have ih := @expo_fit leaf s r k
    have rd : ∀ {U A}, expo leaf k U = some A → Compose.Tm.Reads U A := fun h => Compose.Tm.expo_reads (fun h => s h) k h
    unfold Compose.Tm.expo at h
    split at h
    next e =>
      obtain rfl := Option.some.inj h
      refine .of_low (epsilon_pos _) fun f e => ?_
      rw [show f = 0 from note_inj (e.symm.trans zero_repr.symm)]
      exact Nat.zero_le _
    split at h
    next e =>
      obtain rfl := Option.some.inj h
      subst e
      exact .of_eps (g:=0) (Compose.Tm.val_atom _) (by decide)
    rcases Compose.Tm.orElse_cases h with h|h
    · rcases Compose.Tm.orElse_cases h with h|h
      · rcases Compose.Tm.orElse_cases h with h|h
        · rcases Compose.Tm.orElse_cases h with h|h
          · unfold Compose.Tm.pureAlt at h
            split at h
            next e =>
              unfold Compose.Tm.scoreTm at h
              split at h
              next => cases h
              next e n a q =>
                obtain rfl := Option.some.inj h
                have nf : e.NF := by
                  have := (PointerCover.Stack.score (stem++U)).2
                  rw [q] at this; exact this.fst
                have v := (Compose.Tm.ofNote_spec nf).2
                refine .of_low (v ▸ note_small e) fun f hf => ?_
                rw [show f = ⟨e,nf⟩ from note_inj (hf.symm.trans v)]
                exact score_short q
            next => cases h
          · unfold Compose.Tm.selfAlt at h
            split at h
            next e =>
              obtain ⟨B,p,rfl⟩ := Option.map_eq_some_iff.mp h
              have w := rd p
              have l := (List.length_pos_iff.mpr e.1)
              refine (fit_self (w.pos e.1) (ih p) (Compose.Tm.mulPow_spec w.1 w.1 (w.pos e.1)).2).mono ?_
              rw [List.length_dropLast] at l ⊢; omega
            next => cases h
        · unfold Compose.Tm.nextAlt at h
          split at h
          next e =>
            obtain ⟨B,p,rfl⟩ := Option.map_eq_some_iff.mp h
            have w := rd p
            have l := (List.length_pos_iff.mpr e.1)
            refine (next_fit w.1 l (ih p)).mono ?_
            rw [List.length_take] at l ⊢; omega
          next => cases h
      · obtain ⟨i,h⟩ := firstSome_some h
        unfold Compose.Tm.cutAt at h
        dsimp only at h
        split at h
        swap
        · cases h
        next li =>
        have lt : (U.take i).length = i := by rw [List.length_take]; omega
        have ne : U.take i ≠ [] := by rw [← List.length_pos_iff,lt]; exact li.1
        have ld : ∀ p d, (Compose.Tm.unlayer p d (U.drop i)).length = U.length-i := fun p d => by
          rw [Compose.Tm.unlayer,List.length_map,List.length_drop]
        rcases Compose.Tm.orElse_cases h with h|h
        · rcases Compose.Tm.orElse_cases h with h|h
          · split at h
            next =>
              obtain ⟨B,p,h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨C,q,rfl⟩ := Option.map_eq_some_iff.mp h
              have := fit_add (ih p) (ih q) (Compose.Tm.add_spec (rd p).1 (rd q).1).2
              refine this.mono ?_
              rw [lt,ld]; omega
            next => cases h
          · split at h
            next =>
              obtain ⟨B,p,h⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨C,q,rfl⟩ := Option.map_eq_some_iff.mp h
              have ps := (rd p).pos ne
              have := fit_mul ps (ih p) (ih q) (Compose.Tm.mulPow_spec (rd p).1 (rd q).1 ps).2
              refine this.mono ?_
              rw [lt,ld]; omega
            next => cases h
        · split at h
          next e =>
            obtain ⟨B,p,h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨C,q,h⟩ := Option.bind_eq_some_iff.mp h
            have := index_fit (ih p) (ih q) h
            refine this.mono ?_
            have el := congrArg List.length e
            simp only [Product.placed,relabel,List.length_append,List.length_map,epsStep,List.length_cons,
              List.length_nil] at el
            rw [lt] at el ⊢; omega
          next => cases h
    · exact r h

theorem none_fit {k : ℕ} {U : Pat} {A : Tm} (h : expo (fun _ => none) k U = some A) : Fit A U.length :=
  expo_fit (fun h => Compose.Tm.none_sound h) (fun h => by cases h) k h

theorem path_fit {n : ℕ} {U : Pat} {A : Tm} (h : pathLeaf epsStep n U = some A) : Fit A U.length := by
  obtain ⟨X,e,l⟩ := pathLeaf_short h
  exact (none_fit e).mono l

/-- **Every reading of the parser** fits in the rows of the block. -/
theorem read_fit {n k : ℕ} {U : Pat} {A : Tm} (h : expo (pathLeaf epsStep n) k U = some A) : Fit A U.length :=
  expo_fit (fun h => Compose.Tm.pathLeaf_sound epsilon_jump n h) (fun h => path_fit h) k h

/-- **No literal cut is shorter than the written one.** -/
theorem cut_short {n : ℕ} {X : Pat} {f : NONote} (h : smallG n X = some f) : nN f.1 ≤ X.length := by
  obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
  exact (read_fit hA).low f (toNote_repr h)

/-- **No literal epsilon block is shorter than its cost.** -/
theorem eps_short {n k : ℕ} {U : Pat} {f : NONote} (h : expo (pathLeaf epsStep n) k U = some (.ep f .z)) :
    cD (.low f) ≤ U.length :=
  (read_fit h).eps f ⟨(Compose.Tm.val_atom f).ge,by
    rw [Compose.Tm.val_atom]; exact epsilon_jump.normal.strictMono (lt_add_one _)⟩

/-- A leaf that `describe` does not read is long. -/
theorem leaf_split {n : ℕ} {U : Pat} {D : Desc} (h : leafG n U = some D) :
    (describe (epsStep 5) (stem ++ U)).map pureD = some D ∨ cD D ≤ U.length := by
  unfold leafG at h
  rcases Compose.Tm.orElse_cases h with h|h
  · exact .inl h
  obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next f => obtain rfl := Option.some.inj h; exact .inr (eps_short hA)
  next => cases h
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
