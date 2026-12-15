import LogicUnity.CrossRepo.ReflectionFivePieceBraces
import LogicUnity.CrossRepo.ReflectionPuncturedTranslations

/-! A sufficiently high finite bracket matches the first completed
infinite-scale bracket at every prescribed game depth. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RepeatHeadGame

open Ordinal Order TaggedSumGame VaryingSumGame
open AllFiniteScales PoweredCuts NativeBracedChart FivePieceBraces BracketGames
open FiniteScaleGeometry FiniteScaleGrid FiniteScaleTranslation
open PuncturedGame PuncturedTranslations NativeOpenTranslation PumpConcatenation
open FirstDoubleLimit (target)
open TripleLimitSource (triple)
open TransfiniteWaveInduction (rho)
open OrdinalSplitGame (unit)
abbrev O := Ordinal.{0}

theorem unit_absorb_rho (m : ℕ) : unit m * rho = rho := by
  change (ω^(m:O))*(ω^(ω:O))=ω^(ω:O)
  rw [←opow_add]
  have t : (m:O)+ω^(1:O)=ω^(1:O) := add_omega0_opow (by simpa only [opow_one] using natCast_lt_omega0 m)
  rw [show (m:O)+ω=ω from by simpa only [opow_one] using t]

theorem match_width (d : ℕ) :
    ∃ h, Game (OpenRows limit) (OpenRows (fHead (h+1))) (d+2) Fin.elim0 Fin.elim0 := by
  obtain ⟨h,g⟩ := pump_to_chart (d+2)
  have rp : 0<rho := WaveGeometry.rho_pos
  have absorb := unit_absorb_rho (d+2+3)
  have rl : IsSuccLimit (unit (d+2+3)*rho) := absorb.symm ▸ WaveGeometry.rho_limit
  have rr : unit (d+2+3)*rho≤rho := absorb.le
  have p := powered_game h (d+2) rp rl rr
  rw [absorb,←UniformScaleBands.width_step] at p
  exact ⟨h,trans_game g p⟩

theorem pair_on_grid {k : ℕ} {d : O} (j : O) (eq : d=grid k j) {a b : O} :
    (∃ i, d+a=low k i ∧ d+b=high k i) ↔ (∃ i, a=low k i ∧ b=high k i) := by
  rw [eq,translated_pair_iff le_rfl j (show grid k j≤grid k j+a from le_self_add)]
  constructor
  · rintro ⟨i,ah,bh⟩
    exact ⟨i,(isNormal_add_right _).strictMono.injective ah,
      (isNormal_add_right _).strictMono.injective bh⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,rfl,rfl⟩

theorem fHead_grid {k h : ℕ} (kh : k<h) : ∃ j, fHead h=grid k j := by
  obtain ⟨t,e⟩ := width_factor kh
  exact ⟨width t,by rw [grid,two_absorb (width_limit t),fHead,e]⟩

theorem finite_body_shift (h : ℕ) (a b : O) (bh : b < fHead h) :
    PairAtSomeScale (fHead h+a) (fHead h+b) ↔ PairAtSomeScale a b := by
  have roof_ge {k : ℕ} {i : O} : width k*2≤high k i := by
    rw [high]
    exact (isNormal_mul_right (width_pos k)).strictMono.monotone (show (2:O)≤2*i+2 from le_add_self)
  constructor
  · rintro ⟨k,i,ah,bh'⟩
    have kh : k<h := by
      by_contra! ge
      have m := mul_le_mul_left (width_mono ge) (2:O)
      have lt := (isNormal_add_right (fHead h)).strictMono bh
      rw [←fRoof_add] at lt
      exact (not_lt_of_ge ((m.trans (roof_ge (k:=k) (i:=i))).trans_eq bh'.symm)) lt
    obtain ⟨j,eq⟩ := fHead_grid kh
    obtain ⟨s,sa,sb⟩ := (pair_on_grid j eq).mp ⟨i,ah,bh'⟩
    exact ⟨k,s,sa,sb⟩
  · rintro ⟨k,i,ah,bh'⟩
    have kh : k<h := by
      by_contra! ge
      have m := (width_mono ge).trans (show width k≤width k*2 from by
        simpa only [mul_one] using (isNormal_mul_right (width_pos k)).strictMono.monotone
          (show (1:O)≤2 by exact_mod_cast (show (1:ℕ)≤2 by decide)))
      exact (not_lt_of_ge (m.trans (roof_ge.trans_eq bh'.symm))) bh
    obtain ⟨j,eq⟩ := fHead_grid kh
    obtain ⟨s,sa,sb⟩ := (pair_on_grid j eq).mpr ⟨i,ah,bh'⟩
    exact ⟨k,s,sa,sb⟩

theorem finite_tail_shift (h : ℕ) (a b : O) :
    PairAtSomeScale (fRoof h+a) (fRoof h+b) ↔ PairAtSomeScale a b := by
  have on {k : ℕ} (kh : k≤h) : ∃ j, fRoof h=grid k j := by
    have e : fRoof h=grid h 1 := by rw [grid,fRoof,mul_one]
    obtain ⟨j,hj⟩ := aligned kh (1:O)
    exact ⟨j,e.trans hj⟩
  have absb {k : ℕ} (big : h<k) (j : O) :
      fRoof h+low k j=low k j ∧ fRoof h+high k j=high k j := by
    have small := ((lt_add_one (fRoof h)).trans (finite_vc h)).trans_le (width_mono big)
    exact ⟨LimitTailShift.width_absorb small (zero_le.trans_lt (lt_add_one _)),
      LimitTailShift.width_absorb small
        (zero_le.trans_lt (lt_add_of_pos_right _ (by exact_mod_cast (show (0:ℕ)<2 by decide))))⟩
  constructor
  · rintro ⟨k,i,aa,bb⟩
    rcases lt_or_ge h k with big|small
    · have e := absb big i
      exact ⟨k,i,(isNormal_add_right _).strictMono.injective (aa.trans e.1.symm),
        (isNormal_add_right _).strictMono.injective (bb.trans e.2.symm)⟩
    · obtain ⟨j,eq⟩ := on small
      obtain ⟨s,sa,sb⟩ := (pair_on_grid j eq).mp ⟨i,aa,bb⟩
      exact ⟨k,s,sa,sb⟩
  · rintro ⟨k,i,rfl,rfl⟩
    rcases lt_or_ge h k with big|small
    · exact ⟨k,i,(absb big i).1,(absb big i).2⟩
    · obtain ⟨j,eq⟩ := on small
      obtain ⟨s,sa,sb⟩ := (pair_on_grid j eq).mpr ⟨i,rfl,rfl⟩
      exact ⟨k,s,sa,sb⟩

theorem fRoof_add_limit (h : ℕ) : fRoof h+limit=limit := by
  have hl : fRoof h<limit := (lt_add_one _).trans ((finite_vc h).trans (width_lt_limit _))
  rw [limit_formula]
  exact add_omega0_opow (limit_formula ▸ hl)

noncomputable def finBody (h : ℕ) : RowIso (PuncturedRows (fHead h)) (FiberRows (finCover h) 2) := by
  let e := shift_punctured (d:=fHead h) (u:=fHead h)
    (fun z zc _ _ last => exact_below_limit (zc.trans (width_lt_limit h)) last)
    (fun z _ zc _ _ last => exact_below_limit
      (zc.trans (by rw [←fRoof_add]; exact (lt_add_one _).trans ((finite_vc h).trans (width_lt_limit _)))) last)
    (finite_body_shift h)
  change RowIso (PuncturedRows (fHead h)) (IntervalRows (fHead h+1) (fRoof h))
  exact Eq.mp (congrArg (fun z => RowIso (PuncturedRows (fHead h))
    (IntervalRows (fHead h+1) z)) (fRoof_add h).symm) e

noncomputable def finTail (h : ℕ) : RowIso (PuncturedRows limit) (FiberRows (finCover h) 4) := by
  let e := shift_punctured (d:=fRoof h) (u:=limit)
    (fun _ zc _ _ last => exact_below_limit zc last)
    (fun _ _ zc _ _ last => exact_below_limit (by rwa [fRoof_add_limit] at zc) last)
    (fun a b _ => finite_tail_shift h a b)
  change RowIso (PuncturedRows limit) (IntervalRows (fRoof h+1) limit)
  exact Eq.mp (congrArg (fun z => RowIso (PuncturedRows limit)
    (IntervalRows (fRoof h+1) z)) (fRoof_add_limit h)) e

noncomputable def infBody : RowIso (PuncturedRows limit) (FiberRows infCover 2) :=
  shift_punctured (d:=limit) (u:=limit)
    (fun _ zc _ _ last => exact_below_limit zc last)
    (fun _ _ zc => PostLimitUniform.exact_below_double zc)
    (fun a b _ => DoubleLimitFold.pair_shift_limit a b)

noncomputable def infTail : RowIso (PuncturedRows limit) (FiberRows infCover 4) :=
  shift_punctured (d:=target) (u:=limit)
    (fun _ zc _ _ last => exact_below_limit zc last)
    (fun z zl zc xs l last => by
      have ex := PostInfiniteUniform.exact_below_triple zc xs l last
      rw [ex]
      unfold ExceptionalScaleCore.AugShape ShapeAtSomeScale ExceptionalScaleCore.AugPair
      apply and_congr_right; intro _
      apply and_congr_right; intro _
      apply and_congr_right; intro _
      apply exists_congr; intro _
      exact and_congr Iff.rfl (or_iff_left (fun p => (ne_of_gt zl) p.2)))
    (fun a b _ => by
      show PairAtSomeScale ((limit+limit)+a) ((limit+limit)+b) ↔ PairAtSomeScale a b
      rw [add_assoc,add_assoc,DoubleLimitFold.pair_shift_limit,DoubleLimitFold.pair_shift_limit])


noncomputable def zeroFiber (u : O) (ul : u≤limit) :
    RowIso (OpenRows u) (IntervalRows 0 u) := by
  let e := shiftedChart (d:=0) (u:=u)
    (fun _ zc _ _ last => exact_below_limit (zc.trans_le ul) last)
    (fun z _ zc _ _ last => exact_below_limit ((show z<u by rwa [zero_add] at zc).trans_le ul) last)
    (fun a b => by simp)
  exact Eq.mp (congrArg (fun z => RowIso (OpenRows u) (IntervalRows 0 z)) (zero_add _)) e

noncomputable def unitFiber (u : O) :
    RowIso (emptyRows PUnit.{1}) (IntervalRows u (u+1)) := by
  letI : LT PUnit.{1} := ⟨fun _ _ => False⟩
  let p : Set.Ico u (u+1) := ⟨u,le_rfl,lt_add_one _⟩
  have pe (q : Set.Ico u (u+1)) : q=p :=
    Subtype.ext (le_antisymm ((lt_add_one_iff).mp q.prop.2) q.prop.1)
  refine ⟨⟨fun _ => p,fun _ => PUnit.unit,fun _ => rfl,fun _ => (pe _).symm⟩,?_ ,?_⟩
  · exact fun _ _ => iff_of_false id (lt_irrefl p)
  · intro xs l
    refine iff_of_false id ?_
    intro row
    have size := (fact_shape row).2
    simp only [List.length_map] at size
    cases xs with
    | nil => simp at size
    | cons x xs =>
      cases xs with
      | nil => simp at size
      | cons y ys =>
        have ord := (List.pairwise_cons.mp (fact_shape row).1.1).1 p.val (by simp)
        exact (lt_irrefl _) ord

theorem singleton_game (u v : O) (d : ℕ) :
    Game (IntervalRows u (u+1)) (IntervalRows v (v+1)) d Fin.elim0 Fin.elim0 := by
  letI : LT PUnit.{1} := ⟨fun _ _ => False⟩
  exact unpointed_transport (unitFiber u) (unitFiber v) (refl_game _ d Fin.elim0)

theorem triple_open_game (d : ℕ) :
    Game (OpenRows limit) (OpenRows triple) d Fin.elim0 Fin.elim0 := by
  obtain ⟨j,g⟩ := match_width d
  let h := j+1
  -- Forget the extra two rounds for the prefix, but use them
  -- in the punctured interior to make the minimum match.
  have pre := unpointed_transport (zeroFiber (fHead h) (width_lt_limit _).le) (zeroFiber limit le_rfl)
    (symm_game g.weaken.weaken)
  have inside := unpointed_transport (finBody h) infBody
    (symm_game (punctured_open PostLimitUniform.limit_isLimit.pos (width_pos _) g))
  have tail := unpointed_transport (finTail h) infTail (refl_game _ d Fin.elim0)
  have fg (i : Fin 5) : Game (FiberRows (finCover h) i) (FiberRows infCover i) d Fin.elim0 Fin.elim0 := by
    fin_cases i
    · exact pre
    · exact singleton_game _ _ d
    · exact inside
    · exact singleton_game _ _ d
    · exact tail
  exact unpointed_transport (finIso h) infIso (braced_unpointed 1 3 fg)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RepeatHeadGame

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RepeatHeadGame.finBody
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RepeatHeadGame.infTail

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RepeatHeadGame.triple_open_game
