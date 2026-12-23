import LogicUnity.CrossRepo.DotCrossRootInternalComposeOmega
import LogicUnity.CrossRepo.DotCrossRootLowCutCompiler
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootInternalCompose
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawPersistentPrefix RawStablePrefixAccess
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal CheckedRawCallOrder
open DotCrossRootLowCut DotCrossRootCrossingCopy DotCrossRootWideSeam DotCrossRootWideSum
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaRepeat DotCrossRootUnstableOmegaSimple DotCrossRootJunkWord
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint RoadCrossRoot.Walk RoadCrossRoot.Compose
open DotCrossRootWideSumCompiler
open scoped Ordinal

/-- The decision is a finite structural certificate. All children
of a certified limit are handled by the uniform repetition law,
not by checking finitely many of them. -/
def unaryCert (rec : Pat → Bool) (P : Pat) : Bool :=
  if Raw.case P≠.limit ∧ (Raw.case P=.M → 3 ≤ cutLo (P.getLastD ([],0))) then
    match rawStep P 0 with
    | none=>false
    | some Q=>rec Q
  else false

def omegaCert (rec : Pat → Bool) (P : Pat) : Bool :=
  let D := P.dropLast.drop 2
  if P=omegaPointer D ∧ 0 < D.length then
    rec (base++D) && (noMOK (base++D) || rec (canonical (base++D)))
  else false

def sumCert (rec : Pat → Bool) (P : Pat) (c : ℕ) : Bool :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if 2 < c ∧ c < P.length ∧ P=inflate U D then
    rec (base++D) && rec (prefixFor U D)
  else false

def composeCert : ℕ → Pat → Bool
  | 0,P=>certifyInternal 0 P
  | n+1,P=>certifyInternal (n+1) P ||
      unaryCert (composeCert n) P ||
      omegaCert (composeCert n) P ||
      (List.range P.length).any (sumCert (composeCert n) P)

theorem unaryCert_sound {rec : Pat → Bool} (rs : ∀ {P},Valid P → rec P=true → InternalTree P)
    {P : Pat} (v : Valid P) (h : unaryCert rec P=true) : InternalTree P := by
  unfold unaryCert at h
  split at h
  · rename_i a
    split at h
    · contradiction
    · rename_i Q e
      exact internal_unary a.2 a.1 e (rs (raw_call_valid v e) h)
  · contradiction

theorem omegaCert_sound {rec : Pat → Bool} (rs : ∀ {P},Valid P → rec P=true → InternalTree P)
    {P : Pat} (v : Valid P) (h : omegaCert rec P=true) : InternalTree P := by
  unfold omegaCert at h
  dsimp only at h
  split at h
  · rename_i a
    obtain ⟨e,pos⟩ := a
    have vv := (omega_body (e ▸ v)).1
    rw [Bool.and_eq_true,Bool.or_eq_true] at h
    apply e.symm ▸ omega_internalTree vv pos (rs vv h.1)
    intro cl
    rcases h.2 with c|c
    · exact (cl ((noMOK_iff _ vv).mp c)).elim
    · exact rs (completes_valid (canonical_path _) vv) c
  · contradiction

theorem sumCert_sound {rec : Pat → Bool} (rs : ∀ {P},Valid P → rec P=true → InternalTree P)
    {P : Pat} {c : ℕ} (v : Valid P) (h : sumCert rec P c=true) : InternalTree P := by
  unfold sumCert at h
  dsimp only at h
  split at h
  · rename_i a
    obtain ⟨lo,fit,e⟩ := a
    have vu := take_valid v lo
    have vd := deflate_valid vu (e ▸ v)
    rw [Bool.and_eq_true] at h
    exact e.symm ▸ internal_tree_inflate vu vd (rs vd h.1) (rs (prefixFor_valid _ _ vu) h.2)
  · contradiction

theorem composeCert_sound : ∀ n {P : Pat},Valid P → composeCert n P=true → InternalTree P
  | 0,P,v,h=>certifyInternal_sound 0 v h
  | n+1,P,v,h=>by
    simp only [composeCert,Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h
    · exact certifyInternal_sound (n+1) v h
    · exact unaryCert_sound (fun vv hh=>composeCert_sound n vv hh) v h
    · exact omegaCert_sound (fun vv hh=>composeCert_sound n vv hh) v h
    · obtain ⟨c,m,q⟩ := List.any_eq_true.mp h
      exact sumCert_sound (fun vv hh=>composeCert_sound n vv hh) v q

theorem unaryCert_mono {r s : Pat → Bool} (h : ∀ P,r P=true → s P=true) {P : Pat}
    (e : unaryCert r P=true) : unaryCert s P=true := by
  unfold unaryCert at *
  split_ifs at e ⊢
  · cases q : rawStep P 0 with
    | none=>simp [q] at e
    | some Q=>exact h Q (by simpa only [q] using e)

theorem omegaCert_mono {r s : Pat → Bool} (h : ∀ P,r P=true → s P=true) {P : Pat}
    (e : omegaCert r P=true) : omegaCert s P=true := by
  unfold omegaCert at *
  dsimp only at e ⊢
  split_ifs at e ⊢
  · simp only [Bool.and_eq_true,Bool.or_eq_true] at *
    exact ⟨h _ e.1,e.2.elim Or.inl (fun p=>Or.inr (h _ p))⟩

theorem sumCert_mono {r s : Pat → Bool} (h : ∀ P,r P=true → s P=true) {P : Pat} {c : ℕ}
    (e : sumCert r P c=true) : sumCert s P c=true := by
  unfold sumCert at *
  dsimp only at e ⊢
  split_ifs at e ⊢
  · rw [Bool.and_eq_true] at e ⊢
    exact ⟨h _ e.1,h _ e.2⟩

theorem composeCert_step : ∀ n {P : Pat},composeCert n P=true → composeCert (n+1) P=true
  | 0,P,h=>by
    change certifyInternal 0 P=true at h
    simp [composeCert,certifyInternal_step 0 h]
  | n+1,P,h=>by
    simp only [composeCert,Bool.or_eq_true] at h ⊢
    rcases h with ((h|h)|h)|h
    · exact Or.inl (Or.inl (Or.inl (certifyInternal_step (n+1) h)))
    · exact Or.inl (Or.inl (Or.inr (unaryCert_mono (fun _ e=>composeCert_step n e) h)))
    · exact Or.inl (Or.inr (omegaCert_mono (fun _ e=>composeCert_step n e) h))
    · obtain ⟨c,m,q⟩ := List.any_eq_true.mp h
      exact Or.inr (List.any_eq_true.mpr ⟨c,m,sumCert_mono (fun _ e=>composeCert_step n e) q⟩)

theorem composeCert_mono {n m : ℕ} {P : Pat} (h : composeCert n P=true) (le : n ≤ m) :
    composeCert m P=true := by
  induction le with
  | refl=>exact h
  | step _ ih=>exact composeCert_step _ ih

def ComposeCertifiable (P : Pat) : Prop := ∃ n,composeCert n P=true

theorem compose_cert_sound {P : Pat} (v : Valid P) (h : ComposeCertifiable P) : InternalTree P := by
  obtain ⟨n,e⟩ := h
  exact composeCert_sound n v e

theorem old_cert_retained {P : Pat} {n : ℕ} (h : certifyInternal n P=true) :
    composeCert n P=true := by
  cases n with
  | zero=>exact h
  | succ n=>simp [composeCert,h]

theorem omega_certifiable {D : Pat} (pos : 0 < D.length)
    (b : ComposeCertifiable (base++D)) (c : noMOK (base++D)=true ∨ ComposeCertifiable (canonical (base++D))) :
    ComposeCertifiable (omegaPointer D) := by
  obtain ⟨n,h⟩ := b
  have e : (omegaPointer D).dropLast.drop 2=D := by unfold omegaPointer;rw [List.dropLast_concat];rfl
  rcases c with cl|⟨m,k⟩
  · refine ⟨n+1,?_⟩
    simp [composeCert,omegaCert,e,pos,h,cl]
  · refine ⟨max n m+1,?_⟩
    have q := composeCert_mono h (le_max_left n m)
    have t := composeCert_mono k (le_max_right n m)
    simp [composeCert,omegaCert,e,pos,q,t]

theorem sum_certifiable {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (lo : 2 < U.length) (pos : 0 < D.length)
    (b : ComposeCertifiable (base++D)) (p : ComposeCertifiable (prefixFor U D)) :
    ComposeCertifiable (inflate U D) := by
  obtain ⟨n,h⟩ := b
  obtain ⟨m,k⟩ := p
  let f := max n m
  have q := composeCert_mono h (le_max_left n m)
  have t := composeCert_mono k (le_max_right n m)
  have a : (inflate U D).take U.length=U := by simp [inflate]
  have e : unLift (U.length-2) ((inflate U D).drop U.length)=D := by
    rw [inflate,List.drop_left];exact unLift_lift _ _
  have len : U.length < (inflate U D).length := by simp [inflate,Lift];omega
  refine ⟨f+1,?_⟩
  simp only [composeCert,Bool.or_eq_true]
  apply Or.inr
  apply List.any_eq_true.mpr
  refine ⟨U.length,List.mem_range.mpr len,?_⟩
  simp [sumCert,a,e,len,lo,f,q,t]

#print axioms composeCert_sound
#print axioms composeCert_mono
#print axioms omega_certifiable
#print axioms sum_certifiable
end LogicUnity.CrossRepo.DotCrossRootInternalCompose
