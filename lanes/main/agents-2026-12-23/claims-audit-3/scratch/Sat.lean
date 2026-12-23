import LogicUnity.CrossRepo.RoadCrossRootWqoClassEx
import LogicUnity.CrossRepo.RoadCrossRootUniqSrc
import LogicUnity.CrossRepo.RoadCrossRootFastUse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.RawLiteralReach LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.PointerCover.Stack
namespace AuditSat

/-- The hypotheses of `Co.amount_iff` hold together, with a nonempty amount, and both sides are true: base `sd`, step `ins1`, one closing. -/
theorem amount_sat : ∃ (V : Pat) (D : Desc) (C : Co) (k : SKey) (c : Cnf), Reads V D ∧ (∃ s : Sp, s.key = some k) ∧ C.Ok 5 ∧ C.canon = C ∧ c ≠ [] ∧
    Co.am (keyG ⟨smT,clT⟩) (letG ⟨smT,clT⟩) D C 5 k = some c := by
  have h : (sd.desc.bind fun D => ins1.key.bind fun k => ((Wd.cap ins1 (.one ins1)).inc D k).map fun c => c.isEmpty) = some false := by decide +kernel
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨o,d⟩ := Wd.nf_ok (e:=Wd.cap ins1 (.one ins1)) (j:=5) (by omega) hc
  have r := sd.reads hD
  obtain ⟨C,P,q⟩ := Co.find (j:=5) clT_exact r (by omega) ⟨ins1,hk⟩ hc
  exact ⟨sd.rows,D,C,k,c,r,⟨ins1,hk⟩,P.ok,P.can,(fun e => by rw [e] at h; cases h),P.am⟩

/-- `canonS_shortest` compares tapes of different lengths: two tapes of the class with one rank, 20 and 38 rows after the stem. -/
theorem shortest_sat : ∃ P P' Q x, canonS P = some Q ∧ TreeIn P' ∧ HasRankRaw P x ∧ HasRankRaw P' x ∧ Q.length < P'.length := by
  obtain ⟨U,b,b',r,r',l,l'⟩ := start_not_least
  have t : TreeIn (stem ++ U) := ⟨U,rfl,b⟩
  obtain ⟨Q,q⟩ := Option.isSome_iff_exists.mp ((canonS_class _).mpr t)
  refine ⟨stem ++ U,stem ++ blkW smallE,Q,_,q,⟨_,rfl,b'⟩,r.block.rank,r'.block.rank,?_⟩
  have := canonS_shortest q t r.block.rank r.block.rank
  simp only [List.length_append] at this ⊢
  omega

/-- The counter is not zero: the reader asks at least once. -/
theorem calls_sat : 0 < callsD [] := by decide +kernel
end AuditSat
#print axioms AuditSat.amount_sat
#print axioms AuditSat.shortest_sat
#print axioms AuditSat.calls_sat
