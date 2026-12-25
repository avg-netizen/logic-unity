import LogicUnity.CrossRepo.DotWitnessForkRecordBandPrice

set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.DotWitnessForkRecord
open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardFiveD

/-- Retain the actual middle of the transported two-scale triple,
rather than only its numerical lower bound. The middle need not
be a power of two. -/
theorem amplified_source {p k c z:ℕ}
    (hc0:0<c) (hcd:c≤2^k) (hdvd:4*2^k∣p)
    (hz:2^(p+4*2^k)<z)
    (htr:Triple (2^(p+c)) (2^(p+4*2^k)) z):
    ∃ u : ℕ, 2^(p+8*2^k)≤u ∧ u<z ∧ Triple (2^p) u z := by
  let d := 2^k
  have hd_pos:0<d:=Nat.two_pow_pos k
  let N:=z+1
  have hzN:z<N:=Nat.lt_succ_self z
  have hlt1:2^(p+c)<2^(p+4*d):=pow_lt (by omega)
  obtain ⟨f,hsig,hf1,hf2⟩:=(triple_iff (hlt1.trans (hz.trans hzN)) (hz.trans hzN) hzN).mp htr
  have hf0:actN N f 0=0:=actN_fix ((Nat.two_pow_pos _).trans_eq hsig.symm)
  have hfq:actN N f (2^p)=2^p:=actN_fix ((pow_lt (by omega)).trans_eq hsig.symm)
  have hfv:actN N f (2^(p+4*d))<N:=hf2.trans_lt hzN
  have h2k1:2^(k+1)=2*d:=by rw [pow_succ];ring
  have h2k2:2^(k+2)=4*d:=by rw [pow_succ,pow_succ];ring
  have hdvd1:2^(k+1)∣p:=by
    have h4:2^(k+1)∣4*2^k:=⟨2,by rw [pow_succ];ring⟩
    exact h4.trans hdvd
  have hb1:2^(p+2^(k+1))<N:=by
    rw [h2k1]
    exact (pow_lt (by omega : p+2*d<p+4*d)).trans (hz.trans hzN)
  obtain ⟨g₁,hg₁_sig,hg₁_act⟩:=(Scale.divides hdvd1).motion hb1
  have hF₁_0:actN N (.dot f g₁) 0=0:=
    actN_fix (by rw [sigN_app,hg₁_sig,hfq];exact Nat.two_pow_pos _)
  have hfd_ge:2^(p+4*d+(d-c))≤actN N f (2^(p+d)):=by
    have h:=growth_across hf0 (show p+c≤p+d by omega) hf1.ge
      ((actN_mono N f (pow_le (show p+d≤p+4*d by omega))).trans_lt hfv)
    rwa [show p+d-(p+c)=d-c by omega] at h
  have hF₁_q:actN N (.dot f g₁) (2^p)=actN N f (2^(p+d)):=by
    have h:=actN_app N f g₁ (2^p)
    rw [hfq,hg₁_act p le_rfl (by omega)] at h
    exact h
  have hF₁_4d:actN N (.dot f g₁) (2^(p+4*d))=actN N f (2^(p+c+d)):=by
    have h:=actN_app N f g₁ (2^(p+c))
    rw [hf1,hg₁_act (p+c) (by omega) (by omega)] at h
    exact h
  have hF₁_4d_lt:actN N (.dot f g₁) (2^(p+4*d))<N:=by
    rw [hF₁_4d]
    exact (actN_mono N f (pow_le (show p+c+d≤p+4*d by omega))).trans_lt hfv
  have hf_cd_ge:2^(p+4*d+(d-c)+4*d)≤actN N f (2^(p+c+d)):=by
    have h:=growth_across hF₁_0 (show p≤p+4*d by omega)
      (hfd_ge.trans_eq hF₁_q.symm) hF₁_4d_lt
    rw [show p+4*d-p=4*d by omega,hF₁_4d] at h
    exact h
  have hf_2d_ge:2^(p+(10*d-2*c))≤actN N f (2^(p+2*d)):=by
    have h:=growth_across hf0 (show p+c+d≤p+2*d by omega) hf_cd_ge
      ((actN_mono N f (pow_le (show p+2*d≤p+4*d by omega))).trans_lt hfv)
    have he:p+4*d+(d-c)+4*d+(p+2*d-(p+c+d))=p+(10*d-2*c):=by omega
    rwa [he] at h
  have hdvd2:2^(k+2)∣p:=by rw [h2k2];exact hdvd
  have hb2:2^(p+2^(k+2))<N:=by rw [h2k2];exact hz.trans hzN
  obtain ⟨g₂,hg₂_sig,hg₂_act⟩:=(Scale.divides hdvd2).motion hb2
  let u:=actN N f (2^(p+2*d))
  have hF₂_sig:sigN N (.dot f g₂)=2^p:=by rw [sigN_app,hg₂_sig,hfq]
  have hF₂_q:actN N (.dot f g₂) (2^p)=u:=by
    have h:=actN_app N f g₂ (2^p)
    rw [hfq,hg₂_act p le_rfl (by omega),h2k1] at h
    exact h
  have hF₂_top:actN N (.dot f g₂) u=z:=by
    have h:=actN_app N f g₂ (2^(p+2*d))
    rw [hg₂_act (p+2*d) (by omega) (by rw [h2k1]),h2k1,
      show p+2*d+2*d=p+4*d by omega,hf2] at h
    exact h
  have uL:2^(p+8*d)≤u:=(pow_le (by omega)).trans hf_2d_ge
  have uz:u<z:=(actN_strict_active (pow_lt (by omega : p+2*d<p+4*d))
    ((actN_mono _ _ (pow_le (by omega : p+2*d≤p+4*d))).trans_lt hfv)).trans_eq hf2
  have aU:2^p<u:=(pow_lt (by omega : p<p+8*d)).trans_le uL
  exact ⟨u,uL,uz,(triple_iff (aU.trans (uz.trans hzN)) (uz.trans hzN) hzN).mpr
    ⟨_,hF₂_sig,hF₂_q,hF₂_top⟩⟩

/-- A third scale motion at the unshifted base turns the amplified
middle into a strict earlier triple at the 8d price. This uses
the misalignment of the shifted source, not just a repeated
copy of the two-step estimate. -/
theorem third_scale_price {q k u z:ℕ}
    (qd:2^(k+4)∣q)
    (ul:2^(q+12*2^k)≤u) (uz:u<z)
    (t:Triple (2^(q+4*2^k)) u z):
    2^(q+32*2^k)<z := by
  let d:=2^k
  let p:=q+4*d
  let N:=z+1
  have d0:0<d:=Nat.two_pow_pos _
  have pU:2^p<u:=(pow_lt (by omega : p<q+12*d)).trans_le ul
  have h8:2^(k+3)=8*d:=by dsimp [d];rw [pow_succ,pow_succ,pow_succ];ring
  have h4:2^(k+2)=4*d:=by dsimp [d];rw [pow_succ,pow_succ];ring
  have h32:2^(k+3+2)=32*d:=by dsimp [d];simp only [pow_succ];ring
  obtain ⟨w,ws,wa,wb⟩:=(triple_iff (pU.trans (uz.trans (Nat.lt_succ_self _)))
    (uz.trans (Nat.lt_succ_self _)) (Nat.lt_succ_self _)).mp t
  have ww:actN N w (2^q)=2^q:=actN_fix ((pow_lt (by omega : q<p)).trans_eq ws.symm)
  have dv:2^(k+3)∣q:=(pow_dvd_pow 2 (by omega)).trans qd
  have gN:2^(q+2^(k+3))<N:=by
    rw [h8]
    exact ((pow_lt (by omega : q+8*d<q+12*d)).trans_le ul).trans (uz.trans (Nat.lt_succ_self _))
  obtain ⟨g,gs,ga⟩:=(Scale.divides dv).motion gN
  have fs:sigN N (.dot w g)=2^q:=by rw [sigN_app,gs,ww]
  have fa:actN N (.dot w g) (2^q)=u:=by
    have e:=actN_app N w g (2^q)
    rw [ww,ga q le_rfl (by omega),h4] at e
    exact e.trans wa
  have fb:actN N (.dot w g) u=actN N w (2^(q+8*d)):=by
    have e:=actN_app N w g (2^p)
    rw [wa,ga p (by omega) (by rw [h4]),h4,
      show p+4*d=q+8*d by omega] at e
    exact e
  let y:=actN N w (2^(q+8*d))
  have aU:2^(q+8*d)<u:=(pow_lt (by omega)).trans_le ul
  have yz:y<z:=(actN_strict_active aU
    ((actN_mono _ _ aU.le).trans_lt (wb.trans_lt (Nat.lt_succ_self _)))).trans_eq wb
  have uy:u<y:=(wa.symm.trans_lt (actN_strict_active
    (pow_lt (by omega : p<q+8*d))
    ((actN_mono _ _ (pow_le (by omega : p≤q+8*d))).trans_lt (yz.trans (Nat.lt_succ_self _)))))
  have au:2^q<u:=(pow_lt (by omega : q<q+8*d)).trans aU
  have tr:Triple (2^q) u y:=(triple_iff (au.trans (uy.trans (yz.trans (Nat.lt_succ_self _))))
    (uy.trans (yz.trans (Nat.lt_succ_self _))) (yz.trans (Nat.lt_succ_self _))).mpr ⟨_,fs,fa,fb⟩
  have price:2^(q+2^(k+3+2))≤y:=(tr.sharp_price (k:=k+3) uy
    (by simpa only [Nat.add_assoc] using qd) (by omega) (by rw [h8];exact aU)).1
  rw [h32] at price
  exact price.trans_lt yz

/-- Three-scale price for every positive source in the first quarter
of the shifted band. Strictly above the 8d endpoint, not merely 5d. -/
theorem shifted_small_price {q k i z:ℕ}
    (qd:2^(k+4)∣q) (i0 : 0 < i) (im : i ≤ 2^k)
    (hz:2^(q+4*2^k+4*2^k)<z)
    (t:Triple (2^(q+4*2^k+i)) (2^(q+4*2^k+4*2^k)) z):
    2^(q+32*2^k)<z := by
  let m:=2^k
  let p:=q+4*m
  have eq4:2^(k+2)=4*m:=by dsimp [m];rw [pow_succ,pow_succ];ring
  have div4:4*m∣q:=by rw [←eq4];exact (pow_dvd_pow 2 (by omega)).trans qd
  have dp:4*m∣p:=dvd_add div4 (dvd_refl _)
  obtain ⟨u,ul,uz,t'⟩:=amplified_source (p:=p) (k:=k) i0 im dp hz t
  apply third_scale_price qd _ uz t'
  have e:p+8*m=q+12*m:=by dsimp [p];omega
  rwa [e] at ul

#print axioms amplified_source
#print axioms third_scale_price
#print axioms shifted_small_price
end LogicUnity.CrossRepo.DotWitnessForkRecord
