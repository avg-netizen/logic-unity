import LogicUnity.CrossRepo.RoadCrossRootWqoEterm

/-!
# CROSS-ROOT: the answers have normal terms

* **`seqD_nt`, `seqZ_nt`**: every answer of `seqD` and `seqZ` has a normal term `Ty.nt`.
* **`call_in`**: that normal term has a tape (`WT.tape`) exactly if the rank of the call is a rank of the wide class `OrdW`. So the answer can be outside the class, and the program sees it.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open Wide.Ask (Ty WT bigA ptW)
open Wide (Tm nf_atom KNf mkM_spec)
open Wide.Ask (mkO_spec)
variable {w : Expr} {s : Cnf} {t : Te Ix} {n : ℕ}

/-- The term has a normal term. -/
def HasNt (e : Ty) : Prop := ∃ s, e.nt = some s

theorem HasNt.num (n : ℕ) : HasNt (.num n) := ⟨_,rfl⟩
theorem HasNt.om : HasNt .om := ⟨_,rfl⟩
theorem HasNt.eps {a : Ty} (h : HasNt a) : HasNt (.eps a) := by obtain ⟨s,h⟩ := h; exact ⟨_,by rw [Ty.nt,h]; rfl⟩
theorem HasNt.add {a b : Ty} (h : HasNt a) (k : HasNt b) : HasNt (.add a b) := by obtain ⟨s,h⟩ := h; obtain ⟨t,k⟩ := k; exact ⟨_,by rw [Ty.nt,h,k]; rfl⟩
theorem HasNt.mul {a b : Ty} (h : HasNt a) (k : HasNt b) : HasNt (.mul a b) := by obtain ⟨s,h⟩ := h; obtain ⟨t,k⟩ := k; exact ⟨_,by rw [Ty.nt,h,k]; rfl⟩
theorem HasNt.pow {a b : Ty} (h : HasNt a) (k : HasNt b) : HasNt (.pow a b) := by obtain ⟨s,h⟩ := h; obtain ⟨t,k⟩ := k; exact ⟨_,by rw [Ty.nt,h,k]; rfl⟩

/-- The normal term is a single atom. -/
def AtomNt (e : Ty) : Prop := ∃ (a : Wide.At) (h : (Tm.at a .z).Nf), e.nt = some (.ofTm (.at a .z) h)

theorem big_atom {a : Wide.At} {h : (Tm.at a .z).Nf} (l : coreBound ≤ a.val) : (bigA (.ofTm (.at a .z) h)).isSome = true := by
  unfold bigA
  split
  next b e =>
    split_ifs with q
    · rfl
    · refine absurd ?_ q
      have : (WT.ofTm (.at a .z) h).t = .ep ⟨a,h.1⟩ .z := rfl
      rw [this] at e
      obtain ⟨rfl,_⟩ := Te.ep.inj e
      exact (Wide.large_iff h).mpr (by rw [Wide.vat]; exact l)
  next h' => exact absurd rfl (h' _)

theorem ptW_atom {i : ℕ} {p q c : WT} (hp : (bigA p).isSome = true) (hq : (bigA q).isSome = true) :
    ∃ (a : Wide.At) (h : (Tm.at a .z).Nf), ptW i p q c = some (.ofTm (.at a .z) h) := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hq
  unfold ptW
  have k : KNf a.1 b.1 := ⟨a.2.1,b.2.1,a.2.2.1,b.2.2.1⟩
  rw [ha,hb]
  dsimp only
  split_ifs with z
  · exact ⟨_,nf_atom (mkO_spec k).1,rfl⟩
  · exact ⟨_,nf_atom (mkM_spec k c.tm_spec.1 (Tm.pos_of z)).1,rfl⟩

theorem noteTy_nt : ∀ e : ONote, HasNt (noteTy e)
  | .zero => .num 0
  | .oadd e m r => ((HasNt.pow .om (noteTy_nt e)).mul (.num _)).add (noteTy_nt r)

theorem AtomNt.big {w : Expr} (h : AtomNt (exprTy w)) : ∃ s, (exprTy w).nt = some s ∧ (bigA s).isSome = true := by
  obtain ⟨a,h,e⟩ := h
  refine ⟨_,e,big_atom ?_⟩
  have := Ty.nt_val _ e
  rw [WT.ofTm_val,Wide.vat,exprTy_val] at this
  rw [this]; exact w.val_ge_coreBound epsilon_jump

mutual
theorem exprTy_nt : ∀ w : Expr, AtomNt (exprTy w)
  | .seed => ⟨_,_,by rw [exprTy,Ty.nt]⟩
  | .move i u v s => by
    obtain ⟨p,hp,bp⟩ := (exprTy_nt u).big
    obtain ⟨q,hq,bq⟩ := (exprTy_nt v).big
    obtain ⟨c,hc⟩ := sumTy_nt s
    obtain ⟨a,h,e⟩ := ptW_atom (i:=i) (c:=c) bp bq
    refine ⟨a,h,?_⟩
    rw [exprTy,Ty.nt,hp,hq,hc]; exact e
theorem sumTy_nt : ∀ s : Cnf, HasNt (sumTy s)
  | [] => by rw [sumTy]; exact .num 0
  | (none,e)::t => by rw [sumTy]; exact (HasNt.pow .om (noteTy_nt e.1)).add (sumTy_nt t)
  | (some w,e)::t => by
    obtain ⟨a,h,q⟩ := exprTy_nt w
    rw [sumTy]; exact (HasNt.pow .om (HasNt.add ⟨_,q⟩ (noteTy_nt e.1))).add (sumTy_nt t)
end

theorem towTy_nt {t : Ty} (h : HasNt t) : ∀ k, HasNt (towTy k t)
  | 0 => h
  | k+1 => HasNt.pow .om (towTy_nt h k)

theorem idxTy_nt {A : Act} {t : Ty} (h : idxTy n A = some t) : HasNt t := by
  cases A with
  | no => cases h
  | head => obtain rfl := Option.some.inj h; exact towTy_nt (.num 1) _
  | succ s => obtain rfl := Option.some.inj h; exact towTy_nt ((sumTy_nt s).eps.mul (.num 2)) _
  | new s => obtain rfl := Option.some.inj h; exact (sumTy_nt s).eps

/-- **The answers for descriptions have normal terms.** -/
theorem seqD_nt {D : Desc} {t : Ty} (h : seqD D n = some t) : HasNt t := idxTy_nt h

theorem teTy_nt : ∀ t : Te Ix, HasNt (teTy t)
  | .z => .num 0
  | .pw e r => (HasNt.pow .om (teTy_nt e)).add (teTy_nt r)
  | .ep D r => (sumTy_nt D.d.sum).eps.add (teTy_nt r)

/-- Every term of the answer has a normal term. -/
def PR.Nt : PR → Prop
  | .one => True
  | .first d => HasNt d
  | .later x => HasNt x
  | .no => True

theorem powR_nt (n : ℕ) : ∀ t : Te Ix, (powR n t).Nt
  | .z => trivial
  | .pw e r => by
    have hr := powR_nt n r
    have he := powR_nt n e
    have hp : HasNt (.pow .om (.pow .om (teTy e))) := HasNt.pow .om (.pow .om (teTy_nt e))
    rw [powR]
    cases hR : powR n r <;> rw [hR] at hr
    · cases hE : powR n e <;> rw [hE] at he
      · exact HasNt.num 1
      · exact HasNt.pow .om (HasNt.mul he (.num _))
      · exact HasNt.pow .om he
      · trivial
    · exact hp.mul hr
    · exact hp.mul hr
    · trivial
  | .ep D r => by
    have hr := powR_nt n r
    have hp : HasNt (.eps (sumTy D.d.sum)) := (sumTy_nt _).eps
    rw [powR]
    cases hR : powR n r <;> rw [hR] at hr
    · cases hE : seqD D.d n with
      | none => trivial
      | some x => exact seqD_nt hE
    · exact hp.mul hr
    · exact hp.mul hr
    · trivial

theorem ans_nt {R : PR} {s : Ty} (k : R.Nt) (h : R.ans n = some s) : HasNt s := by
  cases R with
  | one => cases h
  | no => cases h
  | first d => obtain rfl := Option.some.inj h; exact HasNt.mul k (.num _)
  | later x => obtain rfl := Option.some.inj h; exact k

/-- **The answers for terms of `OrdZ` have normal terms.** -/
theorem seqZ_nt : ∀ {t : Te Ix} {s : Ty}, seqZ t n = some s → HasNt s
  | .z, _, h => by cases h
  | .pw e .z, s, h => by rw [seqZ] at h; exact ans_nt (powR_nt n e) h
  | .ep D .z, s, h => by rw [seqZ] at h; exact seqD_nt h
  | .pw e (.pw f r), s, h => by
    rw [seqZ] at h
    · obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      exact (HasNt.pow .om (teTy_nt e)).add (seqZ_nt hu)
    · nofun
  | .pw e (.ep D r), s, h => by
    rw [seqZ] at h
    · obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      exact (HasNt.pow .om (teTy_nt e)).add (seqZ_nt hu)
    · nofun
  | .ep E (.pw f r), s, h => by
    rw [seqZ] at h
    · obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      exact (sumTy_nt _).eps.add (seqZ_nt hu)
    · nofun
  | .ep E (.ep D r), s, h => by
    rw [seqZ] at h
    · obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
      exact (sumTy_nt _).eps.add (seqZ_nt hu)
    · nofun

/-- **Is the rank of the call a rank of the wide class `OrdW`?** Decided by the normal term: it has a tape or not. -/
theorem call_in {P : Pat} {t : Ty} {s : WT} (_ : CallAt P n t.val) (h : t.nt = some s) : s.tape.isSome = true ↔ Wide.RankW t.val := by
  have m := s.made
  rw [Ty.nt_val _ h] at m
  constructor
  · intro q
    obtain ⟨C,hC⟩ := Option.isSome_iff_exists.mp q
    obtain ⟨_,r,o,_⟩ := m.2.2 C hC
    exact ⟨C,o,r⟩
  · intro r
    by_contra q
    exact m.2.1 (Option.not_isSome_iff_eq_none.mp q) r

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seqZ_nt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.call_in
