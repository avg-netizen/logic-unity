import LogicUnity.CrossRepo.DotWitnessRaisedBandCompression
import LogicUnity.CrossRepo.RealizeRowSplitOrder
import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.RealizeTapePointwiseWidth
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase


namespace LogicUnity.CrossRepo.DotWitnessRaisedBand
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeRowSolver
open RealizeLaverLimit (numeral_at)

variable {p n c N:ℕ}

/-- A triple at exact translated equality height has a *forced literal
numeral*, not just a forced residue. This uses the original
residue_at_jump with the new compression bound. -/
theorem pinned (ret:Returns (2^(p+n)) (2^p)) (f:LTerm)
    (c0:0<c) (cb:c<2^(p+n))
    (sig:sigN (2^(p+n+n)+1) f=c)
    (fir:actN (2^(p+n+n)+1) f c=2^(p+n))
    (sec:actN (2^(p+n+n)+1) f (2^(p+n))=2^(p+n+n)):
    evalL (2^(p+n+n)+1) f=2^(2^(p+n))-2^c:=by
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let N:=R+1
  have BR:B≤R:=pow_le (by omega)
  have f0:actN N f 0=0:=actN_fix (by rw [sig];omega)
  have b0:0<B:=Nat.two_pow_pos _
  have v:actN N f B<N:=by rw [sec];exact Nat.lt_succ_self _
  have comp:evalL R f≤2^B:=(small_band ret f (sig.symm ▸ cb)
    (by rw [f0];exact b0) v sec.le).2
  have un:evalL N f=evalL R f:=unchanged (by rw [sig];omega) sec (Nat.lt_succ_self _)
  have bound:evalL N f≤2^B:=un.trans_le comp
  have down:evalL N f=evalL (B+1) f:=
    at_most (by omega) (bound.trans (pow_le (Nat.le_succ B)))
  have eq:=residue_at_jump sig fir cb (by omega : B<N)
  rw [down]
  exact Nat.eq_sub_of_add_eq eq

/-- The canonical numeral in the previous theorem realizes the triple
at *every* higher level, not merely the height at which it was pinned. -/
theorem canonical_triple (ret:Returns (2^(p+n)) (2^p))
    (c0:0<c) (cb:c<2^(p+n)) (t:Triple c (2^(p+n)) (2^(p+n+n)))
    (large:2^(p+n+n)+1≤N) :
    let g:=shiftWord (2^(2^(p+n))-2^c-1)
    sigN N g=c ∧ actN N g c=2^(p+n) ∧ actN N g (2^(p+n))=2^(p+n+n) ∧
      evalL N g=2^(2^(p+n))-2^c:=by
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let M:=R+1
  have BR:B≤R:=pow_le (by omega)
  have bN:B<N:=by omega
  have Bm:B<M:=by omega
  have Rm:R<M:=Nat.lt_succ_self _
  obtain ⟨f,sig,fir,sec⟩:=(triple_iff (N:=M) (cb.trans Bm) Bm Rm).mp t
  have e:=pinned ret f c0 cb sig fir sec
  let x:=2^B-2^c
  have xp:0<x:=Nat.sub_pos_of_lt (pow_lt cb)
  have xM:x≤2^M:=(Nat.sub_le _ _).trans (pow_le Bm.le)
  let g:=shiftWord (x-1)
  have num:evalL M g=x:=RealizeTapePointwise.numeral_at xp xM
  have same:=RoadWitnessRigid.same_residue (num.trans e.symm)
  have gsig:sigN M g=c:=same.1.trans sig
  have gf:actN M g c=B:=(same.2 c).trans fir
  have gs:actN M g B=R:=(same.2 B).trans sec
  have a:=sigN_project large g
  have b:=actN_project large g c
  have d:=actN_project large g B
  rw [gsig] at a
  rw [gf] at b
  rw [gs] at d
  change sigN N g=c ∧ actN N g c=B ∧ actN N g B=R ∧ evalL N g=x
  refine ⟨by omega,by omega,by omega,
    RealizeTapePointwise.numeral_at xp (xM.trans (pow_le large))⟩

#print axioms pinned
#print axioms canonical_triple
end LogicUnity.CrossRepo.DotWitnessRaisedBand


namespace LogicUnity.CrossRepo.DotWitnessRaisedBand
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width
open RealizeLaverLimit (numeral_at)

variable {N x k : ℕ}

theorem no_top_before {f:LTerm} (num:evalL N f=x)
    (hx:In N x) (xlt:x<2^N) (kn:k≤N) (act:actN N f k<N)
    {j:ℕ} (j0:0<j) (jk:j≤2^k):
    Width.cell N x j<2^N:=by
  have jN:j≤2^N:=jk.trans (pow_le kn)
  rcases (hx.mul ⟨j0,jN⟩).2.eq_or_lt with eq|lt
  · exfalso
    obtain ⟨m,_,hm⟩:=exists_first_hit hx.1 xlt
    have satN:Width.cell N x (2^N)=2^N:=by
      apply (hit_iff (le_refl N) hx).mpr
      exact actN_sat le_rfl _
    have mdvd: m∣2^N:=(hit_iff_dvd hx.1 xlt.le hm (Nat.two_pow_pos _) le_rfl).mp satN
    have mj:m∣j:=(hit_iff_dvd hx.1 xlt.le hm j0 jN).mp eq
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp mdvd with ⟨r,_,rfl⟩
    have rk:r≤k:=exp_le ((Nat.le_of_dvd j0 mj).trans jk)
    have hk:Hit N x k:=(hit_iff_dvd hx.1 xlt.le hm (Nat.two_pow_pos _) (pow_le kn)).mpr
      (pow_dvd_pow 2 rk)
    have heq:evalL N (shiftWord (x-1))=evalL N f:=(RealizeTapePointwise.numeral_at hx.1 hx.2).trans num.symm
    have act_eq:actN N (shiftWord (x-1)) k=actN N f k:=(RoadWitnessRigid.same_residue heq).2 k
    have sat:actN N (shiftWord (x-1)) k=N:=(hit_iff kn hx).mp hk
    omega
  · exact lt

theorem cell_step (hx:In N x) (xlt:x<2^N) {j:ℕ}
    (j0:0<j) (jN:j<2^N) (live:Width.cell N x j<2^N):
    Width.cell N x j<Width.cell N x (j+1):=by
  have p:0<Width.cell N x j:=(hx.mul ⟨j0,jN.le⟩).1
  change Width.cell N x j<value (2^N) x (j+1)
  rw [(value_source (2^N)).next hx.1 xlt j0 jN]
  exact (value_range p live.le (by omega) (by omega)).2.2 live

/-- A live initial run with its minimal possible endpoint consists
entirely of consecutive numerals. -/
theorem strict_run {M:ℕ} (hx:In N x) (hM:1≤M) (hM_le:M≤2^N)
    (below:∀ j,1≤j→j<M→Width.cell N x j<2^N)
    (hend:Width.cell N x M=x+M):
    ∀ j,1≤j→j≤M→Width.cell N x j=x+j:=by
  have xM:x+M≤2^N:=hend ▸ (hx.mul ⟨by omega,hM_le⟩).2
  have xl:x<2^N:=by omega
  have step:∀ j,1≤j→j<M→Width.cell N x j<Width.cell N x (j+1):=
    fun j j1 jm=>cell_step hx xl (by omega) (by omega) (below j j1 jm)
  have ge:∀ j,1≤j→j≤M→x+j≤Width.cell N x j:=by
    intro j j1 jm
    induction j with
    | zero=>omega
    | succ j ih=>
      by_cases z:j=0
      · subst j
        rw [Width.cell,(value_source (2^N)).first hx.1 xl]
      · have prev:=ih (by omega) (by omega)
        have k:=step j (by omega) (by omega)
        omega
  have le:∀ j,1≤j→j≤M→Width.cell N x j+(M-j)≤Width.cell N x M:=by
    intro j j1 jm
    suffices h:∀ d,j+d≤M→Width.cell N x j+d≤Width.cell N x (j+d) by
      have e:=h (M-j) (by omega)
      rwa [Nat.add_sub_of_le jm] at e
    intro d hd
    induction d with
    | zero=>simp
    | succ d ih=>
      have prev:=ih (by omega)
      have next:Width.cell N x (j+d)<Width.cell N x (j+(d+1)):=
        Nat.add_assoc j d 1 ▸ step (j+d) (by omega) (by omega)
      omega
  intro j j1 jm
  have a:=ge j j1 jm
  have b:=le j j1 jm
  omega

/-- A live initial row increases strictly from its first column at
every subsequent column before the stated bound. -/
theorem strict_from_first {M:ℕ} (hx:In N x) (xlt:x<2^N) (hM:M≤2^N)
    (below:∀ j,1≤j→j<M→Width.cell N x j<2^N) (j1:1<M):
    x+1<Width.cell N x M:=by
  have first:Width.cell N x 1=x+1:=(value_source (2^N)).first hx.1 xlt
  have ge:∀ j,1≤j→j≤M→x+j≤Width.cell N x j:=by
    intro j jp jm
    induction j with
    | zero=>omega
    | succ j ih=>
      by_cases z:j=0
      · subst j;rw [first]
      · have prev:=ih (by omega) (by omega)
        have k:=cell_step hx xlt (j:=j) (by omega) (by omega) (below j (by omega) (by omega))
        omega
  have z:=ge M (by omega) le_rfl
  omega

#print axioms no_top_before
#print axioms strict_run
#print axioms strict_from_first
end LogicUnity.CrossRepo.DotWitnessRaisedBand


namespace LogicUnity.CrossRepo.DotWitnessRaisedBand
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width
open RealizeLaverLimit (numeral_at)

variable {p n c₀ c₁:ℕ}

/-- Two distinct positive critical sources for the lower aligned band
exclude a triple from its endpoint through the next two aligned powers.
This is not a test of particular finite table sizes. -/
theorem two_sources_no_fork
    (rB:Returns (2^(p+n)) (2^p)) (rR:Returns (2^(p+n+n)) (2^p))
    (cpos:0<c₀) (cs:c₀<c₁) (cb:c₁<2^(p+n))
    (t₀:Triple c₀ (2^(p+n)) (2^(p+n+n)))
    (t₁:Triple c₁ (2^(p+n)) (2^(p+n+n))) :
    ¬ Triple (2^(p+n)) (2^(p+n+n)) (2^(p+n+n+n+n)) := by
  intro bad
  let B:=2^(p+n)
  let R:=2^(p+n+n)
  let P:=2^(p+n+n+n+n)
  let N:=P+1
  have n0:0<n:=by have h:=exp_lt rB.lt;omega
  have BR:B<R:=pow_lt (by omega)
  have RP:R<P:=pow_lt (by omega)
  have PN:P<N:=Nat.lt_succ_self _
  have B0:0<B:=Nat.two_pow_pos _
  obtain ⟨f,fsig,fB,fR⟩:=(triple_iff (N:=N) (BR.trans (RP.trans PN)) (RP.trans PN) PN).mp bad
  have rr:Returns (2^(p+(n+n))) (2^p):=by simpa only [Nat.add_assoc] using rR
  have pinUpper (w:LTerm) {c:ℕ} (c0:0<c) (cr:c<R)
      (sig:sigN N w=c) (fir:actN N w c=R) (sec:actN N w R=P):
      evalL N w=2^R-2^c:=by
    have code:=pinned (p:=p) (n:=n+n) rr w c0
      (by simpa only [R,N,P,Nat.add_assoc] using cr)
      (by simpa only [N,P,Nat.add_assoc] using sig)
      (by simpa only [N,P,R,Nat.add_assoc] using fir)
      (by simpa only [N,P,R,Nat.add_assoc] using sec)
    simpa only [N,P,R,Nat.add_assoc] using code
  let x:=2^R-2^B
  have fx:evalL N f=x:=pinUpper f B0 BR fsig fB fR
  let v₀:=2^B-2^c₀
  let v₁:=2^B-2^c₁
  let y₀:=2^R-2^c₀
  let y₁:=2^R-2^c₁
  let g₀:=shiftWord (v₀-1)
  let g₁:=shiftWord (v₁-1)
  have source (c:ℕ) (cp:0<c) (lt:c<B) (t:Triple c B R):
      let g:=shiftWord (2^B-2^c-1)
      sigN N g=c ∧ actN N g c=B ∧ actN N g B=R ∧ evalL N g=2^B-2^c :=
    canonical_triple rB cp lt t (by omega)
  obtain ⟨gs₀,ga₀,gb₀,gv₀⟩:=source c₀ cpos (cs.trans cb) t₀
  obtain ⟨gs₁,ga₁,gb₁,gv₁⟩:=source c₁ (cpos.trans cs) cb t₁
  have lift {c:ℕ} {g:LTerm} (lt:c<B)
      (sg:sigN N g=c) (a:actN N g c=B) (b:actN N g B=R):
      sigN N (.dot f g)=c ∧ actN N (.dot f g) c=R ∧ actN N (.dot f g) R=P:=by
    have fix:actN N f c=c:=actN_fix (fsig.symm ▸ lt)
    refine ⟨by rw [sigN_app,sg,fix],?_,?_⟩
    · have z:=actN_app N f g c
      rwa [fix,a,fB] at z
    · have z:=actN_app N f g B
      rwa [fB,b,fR] at z
  obtain ⟨h₀s,h₀a,h₀b⟩:=lift (cs.trans cb) gs₀ ga₀ gb₀
  obtain ⟨h₁s,h₁a,h₁b⟩:=lift cb gs₁ ga₁ gb₁
  have num₀:evalL N (.dot f g₀)=y₀:=pinUpper _ cpos ((cs.trans cb).trans BR) h₀s h₀a h₀b
  have num₁:evalL N (.dot f g₁)=y₁:=pinUpper _ (cpos.trans cs) (cb.trans BR) h₁s h₁a h₁b
  have vcell₀:Width.cell N x v₀=y₀:=by
    change value (2^N) (evalL N f) (evalL N g₀)=_ at num₀
    rwa [fx,gv₀] at num₀
  have vcell₁:Width.cell N x v₁=y₁:=by
    change value (2^N) (evalL N f) (evalL N g₁)=_ at num₁
    rwa [fx,gv₁] at num₁
  have cpow:2^c₀<2^c₁:=pow_lt cs
  have cB:2^c₁<2^B:=pow_lt cb
  have bR:2^B<2^R:=pow_lt BR
  have RN:2^R<2^N:=pow_lt (RP.trans PN)
  have xp:0<x:=Nat.sub_pos_of_lt bR
  have xN:x<2^N:=lt_of_le_of_lt (Nat.sub_le _ _) RN
  have v0p:1≤v₀:=by dsimp [v₀];omega
  have v1p:1≤v₁:=by dsimp [v₁];omega
  have side:v₁+1≤v₀:=by dsimp [v₀,v₁];omega
  have v0B:v₀<2^B:=by dsimp [v₀];have :=Nat.two_pow_pos c₀;omega
  have v0N:v₀≤2^N:=(v0B.le.trans bR.le).trans RN.le
  have endEq:y₀=x+v₀:=by dsimp [x,v₀,y₀];omega
  have live:∀ j,1≤j→j<v₀→Width.cell N x j<2^N:=by
    intro j jp jt
    exact no_top_before fx ⟨xp,xN.le⟩ xN (BR.trans (RP.trans PN)).le
      (fB.trans_lt (RP.trans PN)) (by omega) (by omega)
  have run:=strict_run ⟨xp,xN.le⟩ v0p v0N live (vcell₀.trans endEq)
  have next:Width.cell N x (v₁+1)=y₁+1:=by
    rw [run _ (by omega) side]
    have z:=run v₁ v1p (by omega)
    rw [vcell₁] at z
    omega
  have recu:= (value_source (2^N)).next xp xN (by omega : 0<v₁) (by omega : v₁<2^N)
  change Width.cell N x (v₁+1)=Width.cell N (Width.cell N x v₁) (x+1) at recu
  rw [next,vcell₁] at recu
  have ypos:0<y₁:=by dsimp [y₁];omega
  have yN:y₁<2^N:=lt_of_le_of_lt (Nat.sub_le _ _) RN
  have xR:x+1≤2^R:=by dsimp [x];have :=Nat.two_pow_pos B;omega
  have xl:x+1≤2^N:=xR.trans RN.le
  have liveY:∀ j,1≤j→j<x+1→Width.cell N y₁ j<2^N:=by
    intro j jp jt
    exact no_top_before num₁ ⟨ypos,yN.le⟩ yN (RP.trans PN).le
      (h₁b.trans_lt PN) (by omega) (by omega)
  have strict:=strict_from_first ⟨ypos,yN.le⟩ yN xl liveY (by omega : 1<x+1)
  omega

#print axioms two_sources_no_fork
end LogicUnity.CrossRepo.DotWitnessRaisedBand


namespace LogicUnity.CrossRepo.DotWitnessRaisedBand
open LogicUnity.TrackA LaverFBridge AppDyadicCritical
open RealizeTapePointwise RealizeCompletion RealizeCompletion.Raised

/-- The next power-of-two raised fork cannot follow an actual lower
fork: the latter supplies the second critical source at the new band. -/
theorem next_fork_false {q d:ℕ} (qpow:∃ k,q=2^k) (dpow:∃ k,d=2^k)
    (room:4*d≤q) (old:Fork q d (4*d)) :
    ¬ Fork q (2*d) (8*d):=by
  obtain ⟨k,rfl⟩:=dpow
  have dpos:=Nat.two_pow_pos k
  have eq₁:2^(k+1)=2*2^k:=by rw [pow_succ,Nat.mul_comm]
  have eq₂:2^(k+2)=4*2^k:=by rw [pow_succ,eq₁];omega
  have div₂:2^(k+2)∣q:=by
    obtain ⟨j,rfl⟩:=qpow
    apply pow_dvd_pow 2
    exact exp_le (eq₂.trans_le room)
  have div₁:2^(k+1)∣q:=(pow_dvd_pow 2 (Nat.le_succ _)).trans div₂
  have rB:Returns (2^(q+(2*2^k))) (2^q):=by
    simpa only [eq₁] using (Scale.divides div₁).returns
  have rR:Returns (2^(q+(2*2^k)+(2*2^k))) (2^q):=by
    rw [show q+2*2^k+2*2^k=q+2^(k+2) by rw [eq₂];omega]
    exact (Scale.divides div₂).returns
  have first:Triple (2^q) (2^(q+(2*2^k))) (2^(q+(2*2^k)+(2*2^k))):=by
    have t:Triple (2^q) (2^(q+2^(k+1))) (2^(q+2^(k+1+1))):=(Scale.divides div₂).jump
    rw [eq₁,eq₂] at t
    rw [show q+2*2^k+2*2^k=q+4*2^k by omega]
    exact t
  have second:Triple (2^(q+2^k)) (2^(q+(2*2^k))) (2^(q+(2*2^k)+(2*2^k))):=by
    unfold Fork at old
    rw [show q+(2*2^k)=q+(2^k+2^k) by omega,
      show q+(2^k+2^k)+(2*2^k)=q+4*2^k by omega]
    exact old
  have nope:=two_sources_no_fork rB rR (Nat.two_pow_pos q)
    (pow_lt (by omega : q<q+2^k))
    (pow_lt (by omega : q+2^k<q+2*2^k)) first second
  unfold Fork
  rw [show q+(2*2^k+2*2^k)=q+2*2^k+2*2^k by omega,
    show q+8*2^k=q+2*2^k+2*2^k+2*2^k+2*2^k by omega]
  exact nope

/-- The first previously undecided, nonvacuous band endpoint is
settled uniformly in q (without Leveled for the triple statement). -/
theorem no_fork_four {q:ℕ} (h:Range q 4 16):¬Fork q 4 16:=by
  have q8:8≤q:=by have :=h.top;omega
  have sc:Scale q q:=by obtain ⟨j,rfl⟩:=h.base;exact Scale.pow j
  have t0:Triple (2^2) (2^4) (2^8):=GeminiWitnessForwardFirstCase.triple_4_16_256
  have t1:Fork q 2 8:=sc.triple t0 (by decide) (by decide) q8
  have z:=next_fork_false h.base (show ∃ k,2=2^k from ⟨1,rfl⟩) (by omega : 4*2≤q) t1
  exact z

/-- Actual forward completion on every layout at d=4, n=16. -/
theorem every_four_sixteen {q:ℕ} (h:Range q 4 16) (H:Leveled):Every H q 4 16:=
  h.no_fork H (by decide) (no_fork_four h)
 
/-- At least one of two successive valid first-endpoint dyadic families
has forward preservation on every layout. -/
theorem consecutive_every {q d:ℕ} (h:Range q d (4*d))
    (h':Range q (2*d) (8*d)) (H:Leveled) :
    Every H q d (4*d) ∨ Every H q (2*d) (8*d) := by
  have d0:0<d:=by
    obtain ⟨k,rfl⟩:=h.gap
    exact Nat.two_pow_pos _
  by_cases f:Fork q d (4*d)
  · exact .inr (h'.no_fork H (by omega)
      (next_fork_false h.base h.gap (by have :=h'.top;omega) f))
  · exact .inl (h.no_fork H (by omega) f)

#print axioms consecutive_every
#print axioms next_fork_false
#print axioms no_fork_four
#print axioms every_four_sixteen
end LogicUnity.CrossRepo.DotWitnessRaisedBand
