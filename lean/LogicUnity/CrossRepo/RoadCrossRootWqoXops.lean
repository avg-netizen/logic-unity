import LogicUnity.CrossRepo.RoadCrossRootWqoXcls
/-!
# CROSS-ROOT: the ranks and the arithmetic of the class over the wider blocks

* `tapeT t`: the canonical tape of a term over the family `NA`, one literal block for every digit (`wT`, `wA`). `tapeT_rank`: valid, with the value as rank;
  `tapeT_in`: in `OrdW` if all epsilon numbers are attained.
* **`ordW_ranks`**: the ranks of `OrdW` are the values of the normal terms `t : Tm` with `attT t = true`.
* **`RankW.add`, `.mul`, `.pow`**, and by programs on tapes **`addW_spec`, `timW_spec`, `powW_spec`**, without conditions.
* **`cmpW_spec`**, **`canonW_iff`**, `canonW_idem`, `readW_eq`: comparison and canonical tapes.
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
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix)
namespace Wide
variable {U V P Q R : Pat} {x y : O} {t e r : Te NA} {a : NA}

/-! ## The writer -/

/-- The rows after the base. -/
def partsT : Te NA → Pat
  | .z => []
  | .pw e r => stack (Above.leaf ++ (wT (back e)).rows) (partsT r)
  | .ep a r => stack (Above.leaf ++ (wA a.1).rows) (partsT r)

/-- **The tape of a term.** -/
def tapeT (t : Te NA) : Pat := base ++ partsT t

theorem dig_block (h : Nw e) (k : AllW e) : WideT (wT (back e)).rows ∧ Block (wT (back e)).rows ((ω:O)^vw e) := by
  obtain ⟨a,b⟩ := back_spec h
  have q := wT_ex _ a (att_back.mpr k)
  rw [← b]
  exact ⟨⟨_,rfl,by rw [q]; rfl⟩,(Bl.reads _ q).2⟩

theorem at_block (a : NA) (k : attA a.1 = true) : WideT (wA a.1).rows ∧ Block (wA a.1).rows a.1.val := by
  have q := wA_ex _ a.2 k
  have b := (Bl.reads _ q).2
  rw [vat,a.1.val_eps] at b
  exact ⟨⟨_,rfl,by rw [q]; rfl⟩,b⟩

theorem partsT_solid : ∀ {t : Te NA}, Nw t → AllW t → t = .z ∨ Solid (partsT t) (vw t)
  | .z, _, _ => .inl rfl
  | .pw e r, n, h => by
    refine .inr ?_
    have b : Solid (Above.leaf ++ (wT (back e)).rows) ((ω:O)^vw e) := (dig_block n.1 h.1).2.powered
    rw [partsT,vw,Te.val]
    rcases partsT_solid n.2.1 h.2 with rfl|h
    · rw [partsT,stack_opsNil,Te.val,add_zero]; exact b
    · exact b.sum h
  | .ep a r, n, h => by
    refine .inr ?_
    have b : Solid (Above.leaf ++ (wA a.1).rows) a.1.val := (at_block a h.1).2.powered
    rw [partsT,vw_ep]
    rcases partsT_solid n.1 h.2 with rfl|h
    · rw [partsT,stack_opsNil,vw,Te.val,add_zero]; exact b
    · exact b.sum h

/-- **The tape of a normal term with attained epsilon numbers is valid and has the value as its rank.** -/
theorem tapeT_rank (n : Nw t) (h : AllW t) : Valid (tapeT t) ∧ HasRankRaw (tapeT t) (vw t) := by
  rcases partsT_solid n h with rfl|h
  · rw [tapeT,partsT,List.append_nil]
    exact ⟨start_valid,.zero (by decide)⟩
  · exact ⟨h.ok,h.rank⟩

theorem piece_inW (h : WideT U) (b : Block U x) (n : Nw r) (q : AllW r) (k : OrdW (tapeT r)) :
    OrdW (base ++ stack (Above.leaf ++ U) (partsT r)) := by
  have p : Solid (Above.leaf ++ U) x := b.powered
  have e : base ++ (Above.leaf ++ U) = stem ++ U := (List.append_assoc ..).symm
  rcases partsT_solid n q with rfl|q
  · rw [partsT,stack_opsNil,e]; exact .block h
  · rw [stack_eq]
    exact .add (e ▸ .block h) k p.st q.iso

/-- **Its tape lies in the class.** -/
theorem tapeT_in : ∀ {t : Te NA}, Nw t → AllW t → OrdW (tapeT t)
  | .z, _, _ => by rw [tapeT,partsT,List.append_nil]; exact ordP_ordW start_in.toP
  | .pw e r, n, h => piece_inW (dig_block n.1 h.1).1 (dig_block n.1 h.1).2 n.2.1 h.2 (tapeT_in n.2.1 h.2)
  | .ep a r, n, h => piece_inW (at_block a h.1).1 (at_block a h.1).2 n.1 h.2 (tapeT_in n.1 h.2)

/-! ## The ranks -/

/-- `x` is the rank of a tape of `OrdW`. -/
def RankW (x : O) : Prop := ∃ P, OrdW P ∧ HasRankRaw P x

theorem rankW_te : RankW x ↔ ∃ t : Te NA, Nw t ∧ AllW t ∧ vw t = x := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨t,a,b⟩ := h.all
    exact ⟨t,a.nf,b,hasRankRaw_unique a.rank r⟩
  · rintro ⟨t,a,b,rfl⟩
    exact ⟨_,tapeT_in a b,(tapeT_rank a b).2⟩

/-- **The ranks of the class.** -/
theorem ordW_ranks : RankW x ↔ ∃ t : Tm, t.Nf ∧ attT t = true ∧ t.val = x := by
  rw [rankW_te]
  constructor
  · rintro ⟨t,a,b,rfl⟩
    exact ⟨_,(back_spec a).1,att_back.mpr b,(back_spec a).2⟩
  · rintro ⟨t,a,b,rfl⟩
    exact ⟨_,(toW_spec t a).1,(all_toW a).mpr b,(toW_spec t a).2⟩

/-- The value of a normal term is a rank exactly if the term passes the test. -/
theorem att_iff {t : Tm} (n : t.Nf) : attT t = true ↔ RankW t.val := by
  rw [ordW_ranks]
  constructor
  · exact fun h => ⟨t,n,h,rfl⟩
  · rintro ⟨s,m,h,e⟩
    rwa [Tm.inj s t m n e] at h

/-- **The exponents of the wide blocks are the ranks of the class.** -/
theorem rankW_block : RankW x ↔ ∃ U, WideT U ∧ Block U ((ω:O)^x) := by
  rw [ordW_ranks]
  constructor
  · rintro ⟨t,n,h,rfl⟩
    have q := wT_ex t n h
    exact ⟨_,⟨_,rfl,by rw [q]; rfl⟩,(Bl.reads _ q).2⟩
  · rintro ⟨U,⟨B,rfl,h⟩,b⟩
    obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨n,c⟩ := Bl.reads B e
    exact ⟨t,n,Bl.att B e,(opow_right_inj one_lt_omega0).mp (hasRankRaw_unique c.rank b.rank)⟩

/-- **An epsilon number is a rank exactly if it is the value of an attained `At`.** -/
theorem rankW_eps (e : (ω:O)^x = x) : RankW x ↔ ∃ a : At, a.Nf ∧ attA a = true ∧ a.val = x := by
  rw [ordW_ranks]
  constructor
  · rintro ⟨t,n,b,rfl⟩
    obtain ⟨a,rfl⟩ := Tm.eps_form n e
    rw [attT,Bool.and_eq_true] at b
    exact ⟨a,n.1,b.1,(vat a).symm⟩
  · rintro ⟨a,n,b,rfl⟩
    exact ⟨.at a .z,nf_atom n,by rw [attT,attT,b]; rfl,vat a⟩

theorem RankP.toW (h : RankP x) : RankW x := by
  obtain ⟨P,h,r⟩ := h
  exact ⟨P,ordP_ordW h,r⟩

theorem rankW_small (h : x < ε₀) : RankW x := RankP.toW (by
  obtain ⟨t,a,_,rfl⟩ := low_term (Compose.small_limit h)
  exact (all_iff a).mp (all_low (Compose.small_limit h)))

theorem RankW.add (h : RankW x) (k : RankW y) : RankW (x+y) := by
  obtain ⟨s,a,b,rfl⟩ := rankW_te.mp h
  obtain ⟨t,c,d,rfl⟩ := rankW_te.mp k
  obtain ⟨p,q⟩ := Te.add_spec a c
  exact rankW_te.mpr ⟨_,p,allq_add b d,q⟩

theorem RankW.mul (h : RankW x) (k : RankW y) : RankW (x*y) := by
  obtain ⟨s,a,b,rfl⟩ := rankW_te.mp h
  obtain ⟨t,c,d,rfl⟩ := rankW_te.mp k
  obtain ⟨p,q⟩ := Te.mulT_spec a c
  exact rankW_te.mpr ⟨_,p,allq_mulT b d,q⟩

theorem RankW.pow (h : RankW x) (k : RankW y) : RankW (x^y) := by
  obtain ⟨s,a,b,rfl⟩ := rankW_te.mp h
  obtain ⟨t,c,d,rfl⟩ := rankW_te.mp k
  obtain ⟨p,q⟩ := Te.opowT_spec a c
  exact rankW_te.mpr ⟨_,p,allq_opowT b d,q⟩

/-! ## Comparison -/

/-- **The comparison of two tapes of the class.** -/
def cmpW (P Q : Pat) (p : OrdW P) (q : OrdW Q) : Ordering := Te.cmp (termW P p) (termW Q q)

theorem cmpW_spec (p : OrdW P) (q : OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (cmpW P Q p q).Compares x y := by
  have a := termW_spec p
  have b := termW_spec q
  rw [hasRankRaw_unique hx a.rank,hasRankRaw_unique hy b.rank]
  exact Te.cmp_spec a.nf b.nf

/-! ## The canonical tape -/

/-- **The canonical tape of a tape of the class.** -/
def canonW (P : Pat) (p : OrdW P) : Pat := tapeT (termW P p)

theorem canonW_in (p : OrdW P) : OrdW (canonW P p) := tapeT_in (termW_spec p).nf (termW_all p)

theorem canonW_rank (p : OrdW P) : HasRankRaw P x ↔ HasRankRaw (canonW P p) x := by
  have a0 := termW_spec p
  have a := a0.rank
  have b := (tapeT_rank a0.nf (termW_all p)).2
  exact ⟨fun h => hasRankRaw_unique a h ▸ b,fun h => hasRankRaw_unique b h ▸ a⟩

/-- **Equal ranks exactly for equal values.** -/
theorem canonW_iff (p : OrdW P) (q : OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    x = y ↔ canonW P p = canonW Q q := by
  constructor
  · rintro rfl
    have b := termW_spec q
    rw [canonW,canonW,(termW_spec p).unique ⟨p.valid,b.nf,by rw [hasRankRaw_unique b.rank hy]; exact hx⟩]
  · intro e
    have h := (canonW_rank p).mp hx
    rw [e] at h
    exact hasRankRaw_unique h ((canonW_rank q).mp hy)

/-- The tape of a normal term is its own canonical tape. -/
theorem canonW_tape (n : Nw t) (h : AllW t) (p : OrdW (tapeT t)) : canonW (tapeT t) p = tapeT t := by
  rw [canonW,(termW_spec p).unique ⟨p.valid,n,(tapeT_rank n h).2⟩]

/-- **The value is its own value.** -/
theorem canonW_idem (p : OrdW P) (q : OrdW (canonW P p)) : canonW (canonW P p) q = canonW P p :=
  canonW_tape (termW_spec p).nf (termW_all p) q

/-- On the smaller class the ranks are read alike: the canonical tapes of `canonP` and `canonW` have the same rank. -/
theorem canonW_old (p : OrdP P) : HasRankRaw (canonP P p) x ↔ HasRankRaw (canonW P (ordP_ordW p)) x :=
  (canonP_rank p).symm.trans (canonW_rank _)

/-- For a valid ranked tape: the canonical tape, or no. The two proofs are not used in the run. -/
def readW (P : Pat) (v : Valid P) (r : Ranked P) : Option Pat :=
  match decOrdW v r with
  | .isTrue p => some (canonW P p)
  | .isFalse _ => none

theorem readW_iff (v : Valid P) (r : Ranked P) : (readW P v r).isSome = true ↔ OrdW P := by
  unfold readW
  split
  next p _ => exact iff_of_true rfl p
  next p _ => exact iff_of_false (by simp) p

theorem readW_eq (v : Valid P) (r : Ranked P) (p : OrdW P) : readW P v r = some (canonW P p) := by
  unfold readW
  split
  next => rfl
  next h _ => exact absurd p h

/-! ## Arithmetic -/

def addW (P : Pat) (p : OrdW P) (Q : Pat) (q : OrdW Q) : Pat := tapeT (Te.add (termW P p) (termW Q q))
def timW (P : Pat) (p : OrdW P) (Q : Pat) (q : OrdW Q) : Pat := tapeT (Te.mulT (termW P p) (termW Q q))
def powW (P : Pat) (p : OrdW P) (Q : Pat) (q : OrdW Q) : Pat := tapeT (Te.opowT (termW P p) (termW Q q))

/-- **The sum stays in the class.** -/
theorem addW_spec (p : OrdW P) (q : OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    OrdW (addW P p Q q) ∧ HasRankRaw (addW P p Q q) (x+y) := by
  have a := termW_spec p
  have b := termW_spec q
  have t := (tapeT_rank (Te.add_spec a.nf b.nf).1 (allq_add (termW_all p) (termW_all q))).2
  rw [vw,(Te.add_spec a.nf b.nf).2] at t
  rw [hasRankRaw_unique hx a.rank,hasRankRaw_unique hy b.rank]
  exact ⟨tapeT_in (Te.add_spec a.nf b.nf).1 (allq_add (termW_all p) (termW_all q)),t⟩

/-- **The product stays in the class.** -/
theorem timW_spec (p : OrdW P) (q : OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    OrdW (timW P p Q q) ∧ HasRankRaw (timW P p Q q) (x*y) := by
  have a := termW_spec p
  have b := termW_spec q
  have t := (tapeT_rank (Te.mulT_spec a.nf b.nf).1 (allq_mulT (termW_all p) (termW_all q))).2
  rw [vw,(Te.mulT_spec a.nf b.nf).2] at t
  rw [hasRankRaw_unique hx a.rank,hasRankRaw_unique hy b.rank]
  exact ⟨tapeT_in (Te.mulT_spec a.nf b.nf).1 (allq_mulT (termW_all p) (termW_all q)),t⟩

/-- **The power stays in the class.** -/
theorem powW_spec (p : OrdW P) (q : OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    OrdW (powW P p Q q) ∧ HasRankRaw (powW P p Q q) (x^y) := by
  have a := termW_spec p
  have b := termW_spec q
  have t := (tapeT_rank (Te.opowT_spec a.nf b.nf).1 (allq_opowT (termW_all p) (termW_all q))).2
  rw [vw,(Te.opowT_spec a.nf b.nf).2] at t
  rw [hasRankRaw_unique hx a.rank,hasRankRaw_unique hy b.rank]
  exact ⟨tapeT_in (Te.opowT_spec a.nf b.nf).1 (allq_opowT (termW_all p) (termW_all q)),t⟩

/-- The three values are their own canonical tapes. -/
theorem opsW_canon (p : OrdW P) (q : OrdW Q) :
    (∀ h, canonW (addW P p Q q) h = addW P p Q q) ∧ (∀ h, canonW (timW P p Q q) h = timW P p Q q) ∧
      (∀ h, canonW (powW P p Q q) h = powW P p Q q) := by
  have a := (termW_spec p).nf
  have b := (termW_spec q).nf
  exact ⟨canonW_tape (Te.add_spec a b).1 (allq_add (termW_all p) (termW_all q)),canonW_tape (Te.mulT_spec a b).1 (allq_mulT (termW_all p) (termW_all q)),canonW_tape (Te.opowT_spec a b).1 (allq_opowT (termW_all p) (termW_all q))⟩


end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
