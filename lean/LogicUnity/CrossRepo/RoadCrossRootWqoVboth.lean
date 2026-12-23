import LogicUnity.CrossRepo.RoadCrossRootWqoVwide
import LogicUnity.CrossRepo.RoadCrossRootWqoEex

/-!
# The two embeddings on `OrdP`

`covP` compares descriptions by the trees of their tapes, `covW` compares epsilon numbers by their points. Both are defined on `OrdP`.
* **`both_low`**: they agree if the rank of the larger tape is below `ε_1`.
* **`onlyW`**: the ranks 1 and `ε_1`: `covW` holds and `covP` does not. So `ε_1` is the least rank of a larger tape where they differ.
* **`onlyP`**: the ranks `ε_0` and `C`: `covP` holds and `covW` does not. So neither contains the other.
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
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
variable {P Q : Pat} {x y : O}

namespace Te
variable {ι κ : Type} {r : ι → ι → Bool} {r' : κ → κ → Bool} {m : ι → κ} {K : ι → Prop}
/-- Other letters. -/
def mapL (m : ι → κ) : Te ι → Te κ
  | .z => .z
  | .pw e t => .pw (mapL m e) (mapL m t)
  | .ep f t => .ep (m f) (mapL m t)
theorem mapL_app : ∀ s t : Te ι, mapL m (app s t) = app (mapL m s) (mapL m t)
  | .z, _ => rfl
  | .pw e s, t => congrArg (Te.pw (mapL m e)) (mapL_app s t)
  | .ep f s, t => congrArg (Te.ep (m f)) (mapL_app s t)
theorem mapL_cut : ∀ (s : Te ι) {a b : Te κ}, app a b = mapL m s → ∃ c d, app c d = s ∧ mapL m c = a ∧ mapL m d = b
  | s, .z, b, h => ⟨.z,s,rfl,rfl,h.symm⟩
  | .z, .pw _ _, _, h => by cases h
  | .z, .ep _ _, _, h => by cases h
  | .pw e s, .ep _ _, _, h => by cases h
  | .ep f s, .pw _ _, _, h => by cases h
  | .pw e s, .pw e' a, b, h => by
    obtain ⟨h1,h2⟩ := Te.pw.inj h
    obtain ⟨c,d,rfl,rfl,rfl⟩ := mapL_cut s h2
    exact ⟨.pw e c,d,rfl,by rw [mapL,h1],rfl⟩
  | .ep f s, .ep g a, b, h => by
    obtain ⟨h1,h2⟩ := Te.ep.inj h
    obtain ⟨c,d,rfl,rfl,rfl⟩ := mapL_cut s h2
    exact ⟨.ep f c,d,rfl,by rw [mapL,h1],rfl⟩
theorem emb_map (H : ∀ f g, K f → K g → r' (m f) (m g) = r f g) : ∀ (t : Te ι) {s : Te ι}, All K s → All K t → (emb r' (mapL m s) (mapL m t) = true ↔ emb r s t = true)
  | .z, s, _, _ => by
    rw [emb_z,mapL,emb_z]
    cases s <;> simp [mapL]
  | .pw e t, s, hs, ht => by
    rw [mapL,emb_pw,emb_pw]
    constructor
    · rintro (⟨a,b,h,h1,h2⟩|⟨e',t',h,h1,h2⟩)
      · obtain ⟨c,d,rfl,rfl,rfl⟩ := mapL_cut s h
        obtain ⟨k1,k2⟩ := all_app.mp hs
        exact .inl ⟨c,d,rfl,(emb_map H e k1 ht.1).mp h1,(emb_map H t k2 ht.2).mp h2⟩
      · cases s with
        | z => cases h
        | ep _ _ => cases h
        | pw e'' t'' =>
          obtain ⟨rfl,rfl⟩ := Te.pw.inj h
          exact .inr ⟨_,_,rfl,(emb_map H e hs.1 ht.1).mp h1,(emb_map H t hs.2 ht.2).mp h2⟩
    · rintro (⟨a,b,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩)
      · obtain ⟨k1,k2⟩ := all_app.mp hs
        exact .inl ⟨_,_,(mapL_app a b).symm,(emb_map H e k1 ht.1).mpr h1,(emb_map H t k2 ht.2).mpr h2⟩
      · exact .inr ⟨_,_,rfl,(emb_map H e hs.1 ht.1).mpr h1,(emb_map H t hs.2 ht.2).mpr h2⟩
  | .ep f t, s, hs, ht => by
    rw [mapL,emb_ep,emb_ep]
    constructor
    · rintro (h|⟨g,t',h,h1,h2⟩)
      · exact .inl ((emb_map H t hs ht.2).mp h)
      · cases s with
        | z => cases h
        | pw _ _ => cases h
        | ep g' t'' =>
          obtain ⟨rfl,rfl⟩ := Te.ep.inj h
          exact .inr ⟨_,_,rfl,(H _ _ hs.1 ht.1) ▸ h1,(emb_map H t hs.2 ht.2).mp h2⟩
    · rintro (h|⟨g,t',rfl,h1,h2⟩)
      · exact .inl ((emb_map H t hs ht.2).mpr h)
      · exact .inr ⟨_,_,rfl,(H _ _ hs.1 ht.1).symm ▸ h1,(emb_map H t hs.2 ht.2).mpr h2⟩
end Te

/-! ## Below `ε_1` -/

/-- `ε_0` as a point. -/
def zeroA : Wide.NA := ⟨.ix .z,Wide.ix0_nf⟩
theorem zeroA_pos : zeroA.pos = 0 := by change Wide.Tm.val .z = 0; rw [Wide.Tm.val]
def Zr (D : Ix) : Prop := D.pos = 0
theorem zero_map : ∀ {t : Te Ix}, Te.All Zr t → Nz t → Wide.Nw (Te.mapL (fun _ => zeroA) t) ∧ Wide.vw (Te.mapL (fun _ => zeroA) t) = vl t
  | .z, _, _ => ⟨trivial,rfl⟩
  | .pw e t, a, n => by
    obtain ⟨u,v⟩ := zero_map a.1 n.1
    obtain ⟨u',v'⟩ := zero_map a.2 n.2.1
    rw [Wide.vw] at v v'
    rw [vl] at v v'
    exact ⟨⟨u,u',by rw [v,v']; exact n.2.2.1,by rw [v]; exact n.2.2.2⟩,by rw [Wide.vw,Te.mapL,Compose.Te.val,v,v']; rfl⟩
  | .ep D t, a, n => by
    obtain ⟨u',v'⟩ := zero_map a.2 n.1
    have e : D.pos = 0 := a.1
    rw [Wide.vw] at v'
    rw [vl] at v'
    refine ⟨⟨u',?_⟩,?_⟩
    · rw [v',zeroA_pos,← e]; exact n.2
    · rw [Wide.vw,Te.mapL,Compose.Te.val,v',zeroA_pos,← e]; rfl
theorem zero_letters : ∀ {t : Te Ix}, vl t < ε_ 1 → Te.All Zr t
  | .z, _ => trivial
  | .pw e t, h => by
    rw [vl,Compose.Te.val] at h
    exact ⟨zero_letters ((right_le_opow _ one_lt_omega0).trans_lt (le_self_add.trans_lt h)),zero_letters (le_add_self.trans_lt h)⟩
  | .ep D t, h => by
    rw [vl,Compose.Te.val] at h
    have := epsilon_jump.normal.strictMono.lt_iff_lt.mp (le_self_add.trans_lt h)
    exact ⟨Order.lt_one_iff.mp this,zero_letters (le_add_self.trans_lt h)⟩
/-- With `ε_0` as the only letter `Tm.le` is the embedding of forests. -/
theorem zero_emb : ∀ (t : Te Ix) {u : Wide.Tm}, Te.All Zr t → Wide.Tm.le u (Wide.back (Te.mapL (fun _ => zeroA) t)) = true →
    ∃ s, Wide.back s = u ∧ Te.emb Wide.naLe s (Te.mapL (fun _ => zeroA) t) = true
  | .z, u, _, h => ⟨.z,(Wide.le_z.mp h).symm,Te.emb_z.mpr rfl⟩
  | .pw e t, u, b, h => by
    rcases Wide.le_pw.mp h with ⟨x,y,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · obtain ⟨a,rfl,k1⟩ := zero_emb e b.1 h1
      obtain ⟨c,rfl,k2⟩ := zero_emb t b.2 h2
      exact ⟨Te.app a c,Wide.back_app a c,Te.emb_pw.mpr (.inl ⟨a,c,rfl,k1,k2⟩)⟩
    · obtain ⟨a,rfl,k1⟩ := zero_emb e b.1 h1
      obtain ⟨c,rfl,k2⟩ := zero_emb t b.2 h2
      exact ⟨.pw a c,rfl,Te.emb_pw.mpr (.inr ⟨a,c,rfl,k1,k2⟩)⟩
  | .ep D t, u, b, h => by
    obtain ⟨x,y,rfl,h1,h2⟩ := Wide.le_at.mp h
    obtain ⟨c,rfl,k2⟩ := zero_emb t b.2 h2
    rcases Wide.has_ix.mp h1 with h1|⟨c',rfl,h1⟩
    · obtain rfl := Wide.le_z.mp h1
      exact ⟨c,rfl,Te.emb_ep.mpr (.inl k2)⟩
    · obtain rfl := Wide.le_z.mp h1
      exact ⟨.ep zeroA c,rfl,Te.emb_ep.mpr (.inr ⟨zeroA,c,rfl,Wide.At.le_refl _,k2⟩)⟩
theorem ix_same {D E : Ix} (h : D.pos = E.pos) : D = E := (inferInstance : Fact (StrictMono Ix.pos)).out.injective h

/-- **Below `ε_1` both embeddings agree.** Only the larger rank is bounded. -/
theorem both_low (p : OrdP P) (q : OrdP Q) (hy : HasRankRaw Q y) (l : y < ε_ 1) : Wide.covW P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = covP P Q p q := by
  have sp := termP_spec p
  have sq := termP_spec q
  obtain rfl := hasRankRaw_unique hy sq.rank
  rcases lt_or_ge (vl (termP P p)) (ε_ 1) with lx|gx
  · have a := zero_letters lx
    have b := zero_letters l
    obtain ⟨n1,v1⟩ := zero_map a sp.nf
    obtain ⟨n2,v2⟩ := zero_map b sq.nf
    rw [Wide.covW,Wide.termW_eq _ n1 (by rw [v1]; exact sp.rank),Wide.termW_eq _ n2 (by rw [v2]; exact sq.rank),covP,tzLe,Bool.eq_iff_iff,
      ← Te.emb_map (r':=Wide.naLe) (m:=fun _ => zeroA) (K:=Zr) (fun f g hf hg => by
        rw [show f = g from ix_same (hf.trans hg.symm)]
        exact (Wide.At.le_refl _).trans (ixLe_refl g).symm) _ a b]
    refine ⟨fun h => ?_,Wide.emb_back _⟩
    obtain ⟨s,e,h⟩ := zero_emb _ b h
    rwa [← Wide.back_inj e]
  · have g := l.trans_le gx
    rw [Bool.eq_false_iff.mpr fun h => absurd (covP_rank h sp.rank sq.rank) (not_le.mpr g),
      Bool.eq_false_iff.mpr fun h => absurd (Wide.covW_rank h sp.rank sq.rank) (not_le.mpr g)]

/-! ## Two tapes of one letter -/

theorem letter_in {D : Ix} (a : Att D.d) : OrdP (tapeZ (.ep D .z)) ∧ HasRankRaw (tapeZ (.ep D .z)) D.d.rank ∧ ∀ p, termP (tapeZ (.ep D .z)) p = .ep D .z := by
  have r := (tapeZ_rank (.ep D .z)).2
  have n : Nz (.ep D .z) := atom_nz D
  exact ⟨tapeZ_inP ⟨a,trivial⟩,by rw [← vl_atom D]; exact r,fun p => termP_eq p n r⟩
theorem Wide.point_term {a : Wide.At} (h : a.Nf) (p : Wide.OrdW P) (r : HasRankRaw P a.val) : Wide.back (Wide.termW P p) = .at a .z := by
  have e := Wide.toW_spec (.at a .z) (Wide.nf_atom h)
  rw [Wide.termW_eq p e.1 (by rw [e.2,Wide.Tm.val,Wide.Tm.val,add_zero]; exact r)]
  exact Wide.back_toW _ _

/-- `ε_1`. -/
def oneI : Ix := ⟨.low oneN,trivial⟩
theorem oneI_rank : oneI.d.rank = ε_ 1 := by rw [oneI,Desc.rank,one_repr]
/-- **`covW` holds and `covP` does not**, for the ranks 1 and `ε_1`. -/
theorem onlyW : ∃ P Q, ∃ (p : OrdP P) (q : OrdP Q), HasRankRaw P 1 ∧ HasRankRaw Q (ε_ 1) ∧ Wide.covW P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = true ∧ covP P Q p q = false := by
  obtain ⟨q,rq,tq⟩ := letter_in (D:=oneI) ((attB_iff _).mp (by decide +kernel))
  rw [oneI_rank] at rq
  have rp : HasRankRaw (tapeZ (Te.mx 0 1)) 1 := by have := mx_rank 0 1; simpa using this
  refine ⟨_,_,mx_in 0 1,q,rp,rq,?_,?_⟩
  · have nf : (Wide.At.ix Wide.oneA).Nf := ⟨Wide.oneA_nf,by rw [Wide.oneA_val]; exact (one_lt_omega0.trans (omega0_lt_epsilon _)).ne'⟩
    rw [Wide.covW,Wide.mx_termW,Wide.point_term nf _ (by rw [Wide.At.val,Wide.oneA_val]; exact rq)]
    decide +kernel
  · rw [covP,tq,termP_eq _ (Te.mx_nf 0 1) (by rw [vl,Te.mx_val]; exact mx_rank 0 1)]
    refine Bool.eq_false_iff.mpr fun h => ?_
    rcases Te.emb_ep.mp h with h|⟨_,_,h,_⟩
    · cases Te.emb_z.mp h
    · cases h

/-! ## The other direction -/

def lowI : Ix := ⟨.low 0,trivial⟩
def seedI : Ix := ⟨pureD .seed,(Tool.okD_iff _).mp (by decide +kernel)⟩
/-- **`covP` holds and `covW` does not**, for the ranks `ε_0` and `C`. -/
theorem onlyP : ∃ P Q, ∃ (p : OrdP P) (q : OrdP Q), HasRankRaw P (ε_ 0) ∧ HasRankRaw Q coreBound ∧
    covP P Q p q = true ∧ Wide.covW P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = false := by
  obtain ⟨p,rp,tp⟩ := letter_in (D:=lowI) ((attB_iff _).mp (by decide +kernel))
  obtain ⟨q,rq,tq⟩ := letter_in (D:=seedI) ((attB_iff _).mp (by decide +kernel))
  rw [show lowI.d.rank = ε_ 0 from rfl] at rp
  rw [show seedI.d.rank = coreBound by rw [seedI,pureD_rank,Expr.val]] at rq
  refine ⟨_,_,p,q,rp,rq,?_,?_⟩
  · rw [covP,tp,tq,tzLe,Te.emb_atom]
    decide +kernel
  · rw [Wide.covW,Wide.point_term Wide.ix0_nf _ (by rw [Wide.At.val,Wide.Tm.val]; exact rp),Wide.point_term Wide.sd_nf _ (by rw [Wide.At.val]; exact rq)]
    decide +kernel
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.both_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.onlyW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.onlyP
