import LogicUnity.CrossRepo.RoadCrossRootWqoWwri
/-!
# CROSS-ROOT: deciding whether a term of the wider blocks is normal

`At.Nf`, `Tm.Nf` compare ordinals. `nfA`, `nfT` compute the same answer on the terms, from the parts up: on parts already found normal the comparison `cmpA` is exact.
* **`nfA_iff`, `nfT_iff`**: for every term, `nfT t = true ↔ t.Nf`.
* **`image_dec`**: a term is the exponent of a block of the wider class if and only if `nfT t && attT t`; a decision for the image in `image_iff`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
namespace Wide
variable {i : ℕ} {p q a : At} {c e r t : Tm}

/-- The coefficient `q` is not itself the first point `mv i p q 0`. -/
def okQ (i : ℕ) (p q : At) : Bool := match q with
  | .mv j p' _ _ => !(decide (cmpA p q = .lt) && (decide (i < j) || (decide (i = j) && decide (cmpA p p' = .lt))))
  | _ => true

/-- `ω^e` is not written as an epsilon number: `e` is not one. -/
def okE : Tm → Bool
  | .at _ .z => false
  | _ => true

/-- `r < ω^(e+1)`, by the first exponent of `r`. -/
def okR (e r : Tm) : Bool := match split r with
  | none => true
  | some (f,_) => decide (cmpT f e ≠ .gt)

mutual
/-- **The test for a normal atom.** -/
def nfA : At → Bool
  | .sd => true
  | .ix c => nfT c && decide (mkI c = .ix c)
  | .mv i p q c => (nfA p && nfA q) && (nfT c && decide (cmpA .sd p ≠ .gt)) && (if c = .z then okQ i p q else decide (mkM i p q c = .mv i p q c))
/-- **The test for a normal term.** -/
def nfT : Tm → Bool
  | .z => true
  | .pw e r => (nfT e && nfT r) && (okR e r && okE e)
  | .at a r => (nfA a && nfT r) && okR (.at a .z) r
end

theorem okE_iff (h : e.Nf) : okE e = true ↔ (ω:O)^e.val ≠ e.val := by
  constructor
  · intro k x
    obtain ⟨a,rfl⟩ := Tm.eps_form h x
    exact absurd k (by simp [okE])
  · intro k
    unfold okE
    split
    next a => exact absurd (by rw [vat,At.val_eps]) k
    next => rfl

theorem okR_iff (h : e.Nf) (k : r.Nf) : okR e r = true ↔ r.val < (ω:O)^(e.val+1) := by
  unfold okR
  cases s : split r with
  | none =>
    obtain rfl := split_none s
    exact ⟨fun _ => by rw [vz]; exact opow_pos _ omega0_pos,fun _ => rfl⟩
  | some w =>
    obtain ⟨f,u⟩ := w
    obtain ⟨eq,a,_,l⟩ := nf_split k s
    have m : cmpT f e = .gt ↔ e.val < f.val := (cmpT_spec a h).eq_gt
    simp only [ne_eq,decide_eq_true_eq,m,not_lt]
    rw [eq]
    constructor
    · intro x
      exact (head_lt l).trans_le (opow_le_opow_right omega0_pos (by gcongr))
    · intro x
      have y := (head_le (e:=f) u).trans_lt x
      exact Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp y)

theorem ix_iff (h : c.Nf) : mkI c = .ix c ↔ ε_ c.val ≠ c.val := by
  constructor
  · intro e
    have w := (mkI_spec h).1
    rw [e] at w
    exact w.2
  · intro k
    unfold mkI
    split
    next => exact absurd (by rw [vat,At.sd_fix]) k
    next => exact absurd (by rw [vat,At.mv_fix]) k
    next => rfl

/-- The first point is above its coefficient unless the coefficient is a later point above `p`. -/
theorem okQ_iff (np : p.Nf) (nq : q.Nf) (lp : coreBound ≤ p.val) : okQ i p q = true ↔ q.val < (At.mv i p q .z).val := by
  have jj := support epsilon_jump i
  have le : q.val ≤ (At.mv i p q .z).val := by rw [At.val]; exact reach_coeff jj.normal jj.eps (sec_mem i p q _).2
  have gp := At.mv_gt i p q .z
  constructor
  · intro k
    refine lt_of_le_of_ne le fun e => ?_
    cases q with
    | sd => rw [← e,At.val] at gp; exact absurd lp (not_le.mpr gp)
    | ix d => exact ix_ne nq (At.mv_fix i p _ .z) e
    | mv j p' q' d =>
      have lt : (cmpA p (.mv j p' q' d)) = .lt := (cmpA_lt np nq).mpr (e ▸ gp)
      simp only [okQ,lt,decide_true,Bool.true_and,Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not] at k
      rcases lt_trichotomy i j with h|h|h
      · exact k.1 h
      · subst h
        have k := k.2.resolve_left (fun h => h rfl)
        rw [cmpA_lt np nq.1,not_lt] at k
        rcases k.lt_or_eq with g|g
        · exact mv_low nq e fun _ => dia_pos p _ .z g
        · exact mv_coef nq e g (by have := nq.2.2.2.2.1; rwa [← At.val] at this)
      · exact mv_low nq e fun x => dia_stage h p _ .z x
  · intro l
    cases q with
    | sd => rfl
    | ix d => rfl
    | mv j p' q' d =>
      by_contra k
      simp only [okQ,Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at k
      obtain ⟨a,b⟩ := k
      have a := (cmpA_lt np nq).mp a
      have fx : Diag p.val (stage εF i) (At.mv j p' q' d).val = (At.mv j p' q' d).val := by
        rcases b with b|⟨rfl,b⟩
        · exact dia_stage b p' q' d a
        · exact dia_pos p' q' d ((cmpA_lt np nq.1).mp b)
      have w := dia_spec (i:=i) (p:=p) (q:=.mv j p' q' d) (c:=.z) (o1:=.lt) (o2:=.eq) (o3:=.lt) (y:=(At.mv j p' q' d).val) a rfl
        (by rw [vz]; exact At.val_pos _) (fun _ => fx)
      exact absurd (show (At.mv i p (.mv j p' q' d) .z).val = _ from w) l.ne'

/-- For a positive number `c`, `mkM` leaves the atom alone exactly if `c` is below the point. The proof is that of `mkM_spec`, without a bound for `q`. -/
theorem mkM_iff (np : p.Nf) (nq : q.Nf) (h : c.Nf) (lp : coreBound ≤ p.val) (pc : c ≠ .z) :
    mkM i p q c = .mv i p q c ↔ (At.mv i p q c).Nf := by
  have jj := support epsilon_jump i
  have nS := section_normal jj.normal jj.eps p.val q.val
  have lq : q.val < sectionAfter (stage εF i) p.val q.val c.val :=
    (reach_coeff jj.normal jj.eps (sec_mem i p q 0).2).trans_lt (nS.strictMono (Tm.pos_of pc))
  constructor
  · intro same
    refine ⟨np,nq,h,lp,lq,lt_of_le_of_ne nS.strictMono.le_apply fun e => ?_⟩
    have e := e.symm
    obtain ⟨g,m⟩ := sec_mem i p q c.val
    rw [e] at g m lq
    have es := mem_eps m
    have fx := point_fix q.val_pos (one_lt_eps es) m
    obtain ⟨a,rfl⟩ := Tm.eps_form h es
    rw [vat] at g m lq fx e es
    cases a with
    | sd => rw [At.val] at g; exact absurd lp (not_le.mpr g)
    | ix d => exact absurd rfl (ix_ne h.1 fx)
    | mv j p' q' d =>
      have na := h.1
      obtain ⟨np',nq',_,_,lq',lc⟩ := h.1
      rw [← At.val] at lq' lc
      have k : KLe i p q j p' q' := by
        by_cases s : i = j ∧ p = p' ∧ q = q'
        · obtain ⟨rfl,rfl,rfl⟩ := s
          have e' : sectionAfter (stage εF i) p.val q.val (At.mv i p q d).val = sectionAfter (stage εF i) p.val q.val d.val := by
            rw [e,At.val]
          exact absurd (nS.strictMono.injective e') lc.ne'
        · refine (kle_total np nq np' nq' s).resolve_right fun lt => ?_
          have j' := support epsilon_jump j
          have f' := lower_fixed epsilon_jump q.val_pos m lt (At.mv_gt j p' q' d) lq'
          have w := (point_le_head j'.normal j'.eps f' (At.mv_gt j p' q' d) es d.val).mp (by rw [At.val])
          exact absurd w (not_le.mpr lc)
      have t : cmpA p (.mv j p' q' d) = .lt ∧ cmpA q (.mv j p' q' d) = .lt ∧ kltB i p q j p' q' = true :=
        ⟨(cmpA_lt np na).mpr g,(cmpA_lt nq na).mpr lq,(klt_iff np nq np' nq').mpr k⟩
      simp only [mkM,if_pos t] at same
      have w := congrArg At.wt same
      simp only [At.wt,Tm.wt] at w
      omega
  · intro n
    unfold mkM
    split
    next j p' q' d =>
      dsimp only
      split_ifs with t
      · exfalso
        have na := h.1
        have a := (cmpA_lt np na).mp t.1
        have b := (cmpA_lt nq na).mp t.2.1
        have lc := n.2.2.2.2.2
        rw [vat] at lc
        rcases big_key ((klt_iff np nq na.1 na.2.1).mp t.2.2) a with e|e
        · exact lc.ne' (((sectionAfter_cmp_of_diag jj.normal jj.eps (b:=q.val) (c:=(At.mv j p' q' d).val) a e).2.2 b).2.1 rfl)
        · exact lc.ne' e.2
      · rfl
    next => rfl

theorem mv_iff (np : p.Nf) (nq : q.Nf) (h : c.Nf) (lp : coreBound ≤ p.val) :
    (if c = .z then okQ i p q else decide (mkM i p q c = .mv i p q c)) = true ↔ (At.mv i p q c).Nf := by
  split_ifs with e
  · subst e
    rw [okQ_iff np nq lp]
    refine ⟨fun l => ⟨np,nq,h,lp,by rwa [At.val] at l,?_⟩,fun n => ?_⟩
    · rw [← At.val,vz]
      exact At.val_pos _
    · rw [At.val]
      exact n.2.2.2.2.1
  · rw [decide_eq_true_eq]
    exact mkM_iff np nq h lp e

mutual
/-- **The test decides normality**, for every atom. -/
theorem nfA_iff : ∀ a : At, nfA a = true ↔ a.Nf
  | .sd => by simp [nfA,At.Nf]
  | .ix c => by
    rw [nfA,Bool.and_eq_true,decide_eq_true_eq,nfT_iff c]
    exact and_congr_right fun h => ix_iff h
  | .mv i p q c => by
    rw [nfA,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,nfA_iff p,nfA_iff q,nfT_iff c,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨np,nq⟩,h,l⟩,k⟩
      rw [ne_eq,cmpA_gt sd_nf np,not_lt] at l
      exact (mv_iff np nq h (by rwa [At.val] at l)).mp k
    · intro n
      obtain ⟨np,nq,h,l,_⟩ := id n
      refine ⟨⟨⟨np,nq⟩,h,?_⟩,(mv_iff np nq h l).mpr n⟩
      rw [ne_eq,cmpA_gt sd_nf np,not_lt,At.val]
      exact l
/-- **The test decides normality**, for every term. -/
theorem nfT_iff : ∀ t : Tm, nfT t = true ↔ t.Nf
  | .z => by simp [nfT,Tm.Nf]
  | .pw e r => by
    rw [nfT,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,nfT_iff e,nfT_iff r]
    constructor
    · rintro ⟨⟨a,b⟩,c,d⟩
      exact ⟨a,b,(okR_iff a b).mp c,(okE_iff a).mp d⟩
    · rintro ⟨a,b,c,d⟩
      exact ⟨⟨a,b⟩,(okR_iff a b).mpr c,(okE_iff a).mpr d⟩
  | .at a r => by
    rw [nfT,Bool.and_eq_true,Bool.and_eq_true,nfA_iff a,nfT_iff r]
    have n : a.Nf → (Tm.at a .z).Nf := fun h => ⟨h,nz_z,by rw [vz]; exact opow_pos _ omega0_pos⟩
    constructor
    · rintro ⟨⟨x,y⟩,k⟩
      have k := (okR_iff (n x) y).mp k
      rw [vat] at k
      exact ⟨x,y,k⟩
    · rintro ⟨x,y,k⟩
      refine ⟨⟨x,y⟩,(okR_iff (n x) y).mpr ?_⟩
      rw [vat]
      exact k
end

instance (t : Tm) : Decidable t.Nf := decidable_of_iff _ (nfT_iff t)
instance (a : At) : Decidable a.Nf := decidable_of_iff _ (nfA_iff a)

/-- **The image of the blocks of the wider class, decided.** -/
theorem image_dec : (∃ B : Bl, B.ex = some t) ↔ (nfT t && attT t) = true := by
  rw [image_iff,Bool.and_eq_true,nfT_iff]
instance (t : Tm) : Decidable (∃ B : Bl, B.ex = some t) := decidable_of_iff _ image_dec.symm

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
