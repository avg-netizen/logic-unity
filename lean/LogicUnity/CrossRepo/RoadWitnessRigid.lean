import LogicUnity.CrossRepo.AppFiniteSourceSupply

/-!
# WITNESSES, forward half: two laws for the witnesses of a row at a fixed height

Table vocabulary (`sigN N w`, `actN N w`, residues `evalL n w`).

* `no_split`: **a least roof cannot be split by transport.**  Let `c·D` send the pins
  `pairs` and `b ↦ p`, where `c` fixes every pin and `b`, and suppose no word that sends the
  pins has `b ↦ r` for any `r < p`.  Then `D` already sends the pins and `b ↦ p`, `c` fixes
  everything up to `p`, and `c·D` and `D` agree at every level `≤ b`.  Hence all transports
  of one word that keep such a row agree on its requests (`split_agree`): the families
  `h·f`, `(h·h)·f` of A-R2391 need a roof that is not least.
* `bit_clear`: **an attained value is a zero bit of the residue.**  If `w` sends some
  `k < m` to `m` then the residue of `w` at height `m+1` is below `2^m`.  So a residue in
  the upper half at bit `s` takes no value `s` (`upper_skips`).  The solver compares
  residues at the height `roof+1`; this is the only link proved here between that order
  and the replies.
-/

namespace LogicUnity.CrossRepo.RoadWitnessRigid
open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open AppFiniteSourceSupply

variable {N : ℕ}

theorem actN_ge {a : LTerm} {k : ℕ} (h : k ≤ N) : k ≤ actN N a k := by
  rcases h.lt_or_eq with lt|rfl
  · by_cases c : k < sigN N a
    · rw [actN_fix c]
    · exact (moves_active (not_lt.mp c) lt).le
  · rw [actN_cap]

/-- A value below the first moved level of `c` has only itself as preimage. -/
theorem pull {c : LTerm} {y z : ℕ} (hy : y ≤ N) (h : actN N c y = z) (hz : z < sigN N c) :
    y = z := by
  by_cases lt : y < sigN N c
  · rw [actN_fix lt] at h
    exact h
  · have ge : y ≤ actN N c y := actN_ge hy
    rw [h] at ge
    omega

/-- **A least roof cannot be split by transport.** -/
theorem no_split {c D : LTerm} {pairs : List (ℕ × ℕ)} {b p : ℕ} (hp : p < N)
    (hfix : ∀ q ∈ pairs, q.1 < sigN N c ∧ q.2 < sigN N c) (hb : b < sigN N c)
    (hrow : ∀ q ∈ pairs, actN N (.dot c D) q.1 = q.2) (hroof : actN N (.dot c D) b = p)
    (least : ∀ r, r < p → (∀ q ∈ pairs, actN N D q.1 = q.2) → actN N D b ≠ r) :
    (∀ q ∈ pairs, actN N D q.1 = q.2) ∧ actN N D b = p ∧ p < sigN N c ∧
      ∀ t, t ≤ b → actN N (.dot c D) t = actN N D t := by
  have key : ∀ k, k < sigN N c → actN N (.dot c D) k = actN N c (actN N D k) := by
    intro k hk
    have h := actN_app N c D k
    rwa [actN_fix hk] at h
  have rowD : ∀ q ∈ pairs, actN N D q.1 = q.2 := by
    intro q hq
    have h := hrow q hq
    rw [key _ (hfix q hq).1] at h
    exact pull (show actN N D q.1 ≤ N from sigN_le N _) h (hfix q hq).2
  have hr : actN N c (actN N D b) = p := by
    rw [← key b hb]
    exact hroof
  have vN : actN N D b ≤ N := sigN_le N _
  have small : actN N D b < sigN N c := by
    by_contra big
    have big' : sigN N c ≤ actN N D b := not_lt.mp big
    have le : actN N D b ≤ actN N c (actN N D b) := actN_ge vN
    rw [hr] at le
    rcases le.lt_or_eq with lt|eq
    · exact least _ lt rowD rfl
    · have mv : actN N D b < actN N c (actN N D b) :=
        moves_active big' (by rw [eq]; exact hp)
      rw [hr] at mv
      omega
  have eqp : actN N D b = p := by
    rw [actN_fix small] at hr
    exact hr
  refine ⟨rowD,eqp,by rw [← eqp]; exact small,?_⟩
  intro t ht
  rw [key t (lt_of_le_of_lt ht hb)]
  exact actN_fix (lt_of_le_of_lt (actN_mono N D ht) small)

/-- Two transports of one word that both keep a row with a least roof agree at every level
up to the first entry of the second block, in particular on every request. -/
theorem split_agree {c c' D : LTerm} {pairs : List (ℕ × ℕ)} {b p : ℕ} (hp : p < N)
    (hfix : ∀ q ∈ pairs, q.1 < sigN N c ∧ q.2 < sigN N c) (hb : b < sigN N c)
    (hfix' : ∀ q ∈ pairs, q.1 < sigN N c' ∧ q.2 < sigN N c') (hb' : b < sigN N c')
    (hrow : ∀ q ∈ pairs, actN N (.dot c D) q.1 = q.2) (hroof : actN N (.dot c D) b = p)
    (hrow' : ∀ q ∈ pairs, actN N (.dot c' D) q.1 = q.2) (hroof' : actN N (.dot c' D) b = p)
    (least : ∀ r, r < p → (∀ q ∈ pairs, actN N D q.1 = q.2) → actN N D b ≠ r) :
    ∀ t, t ≤ b → actN N (.dot c D) t = actN N (.dot c' D) t := by
  intro t ht
  rw [(no_split hp hfix hb hrow hroof least).2.2.2 t ht,
    (no_split hp hfix' hb' hrow' hroof' least).2.2.2 t ht]

/-- **An attained value is a zero bit of the residue.** -/
theorem bit_clear {w : LTerm} {m k : ℕ} (hm : m < N) (h : actN N w k = m) (hk : k < m) :
    evalL (m+1) w < 2^m := by
  have h1 : actN (m+1) w k = m := by
    rw [actN_project (show m+1 ≤ N from hm) w k,h]
    exact min_eq_right (Nat.le_succ m)
  have hs : sigN (m+1) (.dot w (dyadic k)) = m := h1
  have d : 2^m ∣ evalL (m+1) (.dot w (dyadic k)) :=
    (sigN_at_table (.dot w (dyadic k)) (Nat.le_succ m)).1 hs.ge
  have ne : evalL (m+1) (.dot w (dyadic k)) ≠ 2^(m+1) := by
    intro e
    have top := (sigN_zero (.dot w (dyadic k)) (le_refl (m+1))).1 e
    omega
  obtain ⟨pos,le⟩ := evalL_range (m+1) (.dot w (dyadic k))
  have val : evalL (m+1) (.dot w (dyadic k)) = 2^m := by
    obtain ⟨c,hc⟩ := d
    rw [hc] at pos le ne ⊢
    rw [pow_succ] at le ne
    have c2 : c ≤ 2 := Nat.le_of_mul_le_mul_left le (Nat.two_pow_pos m)
    have c0 : c ≠ 0 := by
      rintro rfl
      simp at pos
    have cn : c ≠ 2 := by
      rintro rfl
      exact ne rfl
    have c1 : c = 1 := by omega
    rw [c1,Nat.mul_one]
  have active : evalL (m+1) w ≠ 2^(m+1) := by
    intro e
    have top : sigN (m+1) w = m+1 :=
      le_antisymm (sigN_le _ _) ((sigN_zero w (le_refl (m+1))).1 e)
    have fix := top_identity top (show k ≤ m+1 by omega)
    omega
  have dep := active_application_depth (b := dyadic k) active
  rw [val] at dep
  have two : 2^(m+1) = 2^m * 2 := pow_succ 2 m
  omega

/-- A residue in the upper half at bit `s` takes no value `s`. -/
theorem upper_skips {w : LTerm} {s : ℕ} (hs : s < N) (up : 2^s ≤ evalL (s+1) w) :
    ∀ k, k < s → actN N w k ≠ s :=
  fun _ hk h => absurd (bit_clear hs h hk) (not_lt.mpr up)

/-! ## Rows over the generator orbit are orbits one step up -/

theorem down {a a' : LTerm} : ∀ (d n : ℕ), evalL (n+d) a = evalL (n+d) a' → evalL n a = evalL n a'
  | 0, _, h => h
  | d+1, n, h => by
    apply down d n
    have e := evalL_proj (n+d) a
    have e' := evalL_proj (n+d) a'
    change evalL (n+d+1) a = evalL (n+d+1) a' at h
    rw [← e,← e',h]

/-- Words with the same residue at height `N` have the same first moved level and the same
action at height `N`. -/
theorem same_residue {a a' : LTerm} (h : evalL N a = evalL N a') :
    sigN N a = sigN N a' ∧ ∀ k, actN N a k = actN N a' k := by
  have all : ∀ n, n ≤ N → evalL n a = evalL n a' := by
    intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact down d n h
  refine ⟨sigN_eq_of_zeros fun n hn => by rw [all n hn],fun k => ?_⟩
  refine sigN_eq_of_zeros fun n hn => ?_
  change Proofs.III25.value (2^n) (evalL n a) (evalL n (dyadic k)) = 2^n ↔
    Proofs.III25.value (2^n) (evalL n a') (evalL n (dyadic k)) = 2^n
  rw [all n hn]

/-- If `u` sends the orbit `c, x, y, z` of `jw` to `z, t, r, p`, then `u·jw` first moves
`z` and has the orbit `z, t, r, p`. -/
theorem orbit_of_row {u jw : LTerm} {c x y z t r p : ℕ} (hj0 : sigN N jw = c)
    (hj1 : actN N jw c = x) (hj2 : actN N jw x = y)
    (hu0 : actN N u c = z) (hu1 : actN N u x = t) (hu2 : actN N u y = r)
    (hu3 : actN N u (actN N jw y) = p) :
    sigN N (.dot u jw) = z ∧ actN N (.dot u jw) z = t ∧ actN N (.dot u jw) t = r ∧
      actN N (.dot u jw) r = p := by
  refine ⟨by rw [sigN_app,hj0,hu0],?_,?_,?_⟩
  · have h := actN_app N u jw c
    rwa [hu0,hj1,hu1] at h
  · have h := actN_app N u jw x
    rwa [hu1,hj2,hu2] at h
  · have h := actN_app N u jw y
    rwa [hu2,hu3] at h

/-- Conversely, from the action of `u·jw` back to the action of `u` on the orbit of `jw`. -/
theorem row_of_orbit {u jw : LTerm} {c x y z t r p : ℕ} (hj0 : sigN N jw = c)
    (hj1 : actN N jw c = x) (hj2 : actN N jw x = y)
    (hg0 : sigN N (.dot u jw) = z) (hg1 : actN N (.dot u jw) z = t)
    (hg2 : actN N (.dot u jw) t = r) (hg3 : actN N (.dot u jw) r = p) :
    actN N u c = z ∧ actN N u x = t ∧ actN N u y = r ∧ actN N u (actN N jw y) = p := by
  have h0 : actN N u c = z := by rw [← hg0,sigN_app,hj0]
  have h1 : actN N u x = t := by
    have h := actN_app N u jw c
    rw [h0,hj1,hg1] at h
    exact h.symm
  have h2 : actN N u y = r := by
    have h := actN_app N u jw x
    rw [h1,hj2,hg2] at h
    exact h.symm
  have h3 : actN N u (actN N jw y) = p := by
    have h := actN_app N u jw y
    rw [h2,hg3] at h
    exact h.symm
  exact ⟨h0,h1,h2,h3⟩

/-- Every word that fixes level `0` is, at height `N`, the application of a word of the
preceding residue to the generator. -/
theorem pred_word (hN : 1 ≤ N) {g : LTerm} (hg : 1 ≤ sigN N g) :
    ∃ u : LTerm, evalL N (.dot u .gen) = evalL N g ∧ evalL N u + 1 = evalL N g ∧
      sigN N u = 0 := by
  have dv : 2^1 ∣ evalL N g := (sigN_at_table g hN).1 hg
  obtain ⟨pos,le⟩ := evalL_range N g
  have two : 2 ≤ evalL N g := Nat.le_of_dvd pos (by simpa using dv)
  have eu : evalL N (shiftWord (evalL N g - 2)) = evalL N g - 1 := by
    rw [shiftWord_eval,Proofs.III25.positiveResidue_identity (by omega) (by omega)]
    omega
  have eg : evalL N (.dot (shiftWord (evalL N g - 2)) .gen) = evalL N g := by
    change evalL N (shiftWord (evalL N g - 2 + 1)) = _
    rw [shiftWord_eval,Proofs.III25.positiveResidue_identity (by omega) (by omega)]
    omega
  refine ⟨shiftWord (evalL N g - 2),eg,by rw [eu]; omega,?_⟩
  by_contra c
  have one : 1 ≤ sigN N (shiftWord (evalL N g - 2)) := Nat.one_le_iff_ne_zero.mpr c
  have dv' : 2^1 ∣ evalL N (shiftWord (evalL N g - 2)) := (sigN_at_table _ hN).1 one
  rw [eu] at dv'
  have a : 2 ∣ evalL N g := by simpa using dv
  have b : 2 ∣ evalL N g - 1 := by simpa using dv'
  omega

/-- The residue of `u·1` is the successor of the residue of `u` when `u` moves level `0`. -/
theorem succ_residue (hN : 1 ≤ N) {u : LTerm} (hu : sigN N u = 0) :
    evalL N (.dot u .gen) = evalL N u + 1 := by
  obtain ⟨pos,le⟩ := evalL_range N u
  have ne : evalL N u ≠ 2^N := by
    intro e
    have := (sigN_zero u (le_refl N)).1 e
    omega
  exact (Proofs.III25.value_source (2^N)).first pos (lt_of_le_of_ne le ne)

/-- **Replies on a row over the generator orbit are third points of orbits.**  Let the
generator have the orbit `0, x, y, z` at height `N`.  A word first moving `0` sends
`0, x, z` to `z, t, p` and the request `y` to `r` exactly when its successor residue is a
word first moving `z` with orbit `z, t, r, p`; and every such orbit arises.  The residue
order of the row words is the residue order of the orbit words. -/
theorem reply_iff_orbit (hN : 1 ≤ N) {x y z t r p : ℕ} (hz : 1 ≤ z)
    (hj1 : actN N .gen 0 = x) (hj2 : actN N .gen x = y) (hj3 : actN N .gen y = z) :
    (∃ u : LTerm, sigN N u = 0 ∧ actN N u 0 = z ∧ actN N u x = t ∧ actN N u y = r ∧
        actN N u z = p) ↔
      ∃ g : LTerm, sigN N g = z ∧ actN N g z = t ∧ actN N g t = r ∧ actN N g r = p := by
  have gen0 : sigN N LTerm.gen = 0 := by
    by_contra c
    have one : 1 ≤ sigN N LTerm.gen := Nat.one_le_iff_ne_zero.mpr c
    have e := (sigN_zero LTerm.gen hN).2 one
    revert e
    decide
  constructor
  · rintro ⟨u,_,h0,h1,h2,h3⟩
    exact ⟨.dot u .gen,orbit_of_row gen0 hj1 hj2 h0 h1 h2 (by rw [hj3]; exact h3)⟩
  · rintro ⟨g,g0,g1,g2,g3⟩
    obtain ⟨u,eg,_,u0⟩ := pred_word hN (g := g) (by omega)
    obtain ⟨s,a⟩ := same_residue eg
    have rr := row_of_orbit (u := u) (z := z) (t := t) (r := r) (p := p) gen0 hj1 hj2
      (by rw [s]; exact g0) (by rw [a]; exact g1) (by rw [a]; exact g2) (by rw [a]; exact g3)
    rw [hj3] at rr
    exact ⟨u,u0,rr⟩

/-- **Two third points give a shorter triple.**  If `g` and `g'` both send `z ↦ t`, with
`g(t) = r < r' = g'(t)` and `g'(r') = p`, then `g'·g` first moves `t`, sends it to `r'`, and
sends `r'` strictly between `r'` and `p`. -/
theorem cross {g g' : LTerm} {z t r r' p : ℕ} (hp : p < N) (g0 : sigN N g = z)
    (g1 : actN N g z = t) (g2 : actN N g t = r) (h1 : actN N g' z = t)
    (h2 : actN N g' t = r') (h3 : actN N g' r' = p) (tr : t < r) (rr : r < r') :
    sigN N (.dot g' g) = t ∧ actN N (.dot g' g) t = r' ∧
      r' < actN N (.dot g' g) r' ∧ actN N (.dot g' g) r' < p := by
  have e : actN N (.dot g' g) r' = actN N g' r := by
    have h := actN_app N g' g t
    rwa [h2,g2] at h
  have up : actN N g' r < p := by
    have a : actN N g' r ≤ p := h3 ▸ actN_mono N g' rr.le
    have s := actN_strict_active (a := g') rr (a.trans_lt hp)
    rwa [h3] at s
  have lo : r' < actN N g' r := by
    have a : actN N g' t ≤ p := h3 ▸ actN_mono N g' (tr.trans rr).le
    have s := actN_strict_active (a := g') tr (a.trans_lt hp)
    rwa [h2] at s
  refine ⟨by rw [sigN_app,g0,h1],?_,by rw [e]; exact lo,by rw [e]; exact up⟩
  have h := actN_app N g' g z
  rwa [h1,g1,h2] at h

/-! ## The row of `middle` at a chart `[0,1,2,4,t,p]` -/

/-- The row `[0,x,z,t,p]` of stride two, written out. -/
theorem row_five {u : LTerm} {x z t p : ℕ} :
    Row N u [0,x,z,t,p] 2 ↔
      sigN N u = 0 ∧ actN N u 0 = z ∧ actN N u x = t ∧ actN N u z = p := by
  constructor
  · rintro ⟨⟨_,s⟩,w⟩
    exact ⟨by simpa using s,by simpa using w 0 (by simp),by simpa using w 1 (by simp),
      by simpa using w 2 (by simp)⟩
  · rintro ⟨s,a,b,c⟩
    refine ⟨⟨by simp,by simpa using s⟩,?_⟩
    intro i hi
    have i3 : i < 3 := by
      have h5 := hi
      simp at h5
      omega
    interval_cases i
    · simpa using a
    · simpa using b
    · simpa using c

/-- **The feasible replies of the active row of `middle`.**  At a chart `[0,1,2,4,t,p]`
(generator orbit `0,1,2,4`), the replies `r` at the request `2` of words acting on the row
`[0,1,4,t,p]` of stride two are exactly the third points of the orbits `4, t, r, p` of
words first moving `4`. -/
theorem middle_replies (hN : 1 ≤ N) {t r p : ℕ} (hj1 : actN N .gen 0 = 1)
    (hj2 : actN N .gen 1 = 2) (hj3 : actN N .gen 2 = 4) :
    (∃ u : LTerm, Row N u [0,1,4,t,p] 2 ∧ actN N u 2 = r) ↔
      ∃ g : LTerm, sigN N g = 4 ∧ actN N g 4 = t ∧ actN N g t = r ∧ actN N g r = p := by
  refine Iff.trans ?_ (reply_iff_orbit hN (x := 1) (y := 2) (z := 4) (t := t) (r := r)
    (p := p) (by norm_num) hj1 hj2 hj3)
  constructor
  · rintro ⟨u,row,h⟩
    obtain ⟨s,a,b,c⟩ := row_five.mp row
    exact ⟨u,s,a,b,h,c⟩
  · rintro ⟨u,s,a,b,h,c⟩
    exact ⟨u,row_five.mpr ⟨s,a,b,c⟩,h⟩

/-- The square of a word `y ↦ z ↦ t` first moves `z` and has the orbit `z, t, h(t), h(h(t))`. -/
theorem square_orbit {h : LTerm} {y z t : ℕ} (h0 : sigN N h = y) (h1 : actN N h y = z)
    (h2 : actN N h z = t) :
    sigN N (.dot h h) = z ∧ actN N (.dot h h) z = t ∧
      actN N (.dot h h) t = actN N h t ∧
      actN N (.dot h h) (actN N h t) = actN N h (actN N h t) := by
  refine ⟨by rw [sigN_app,h0,h1],?_,?_,actN_app N h h t⟩
  · have e := actN_app N h h y
    rwa [h1,h2] at e
  · have e := actN_app N h h z
    rwa [h2] at e

/-- **Transport of an orbit raises its end as soon as it changes the third point.**  If `x`
fixes everything up to `t` and `g` has the orbit `z, t, r, p`, then `x·g` has the orbit
`z, t, x(r), x(p)`, and `x(r) ≠ r` forces `p < x(p)`. -/
theorem transport_third {x g : LTerm} {z t r p : ℕ} (pN : p < N) (hx : t < sigN N x)
    (zt : z ≤ t) (rp : r ≤ p) (g0 : sigN N g = z) (g1 : actN N g z = t)
    (g2 : actN N g t = r) (g3 : actN N g r = p) :
    sigN N (.dot x g) = z ∧ actN N (.dot x g) z = t ∧
      actN N (.dot x g) t = actN N x r ∧ actN N (.dot x g) (actN N x r) = actN N x p ∧
      (actN N x r ≠ r → p < actN N x p) := by
  have fz : actN N x z = z := actN_fix (lt_of_le_of_lt zt hx)
  have ft : actN N x t = t := actN_fix hx
  refine ⟨by rw [sigN_app,g0,fz],?_,?_,?_,?_⟩
  · have e := actN_app N x g z
    rwa [fz,g1,ft] at e
  · have e := actN_app N x g t
    rwa [ft,g2] at e
  · have e := actN_app N x g r
    rwa [g3] at e
  · intro ne
    have le : sigN N x ≤ r := by
      by_contra c
      exact ne (actN_fix (not_le.mp c))
    exact moves_active (le.trans rp) pN

end LogicUnity.CrossRepo.RoadWitnessRigid

#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.no_split
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.split_agree
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.bit_clear
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.upper_skips
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.same_residue
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.pred_word
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.succ_residue
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.reply_iff_orbit
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.cross
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.middle_replies
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.square_orbit
#print axioms LogicUnity.CrossRepo.RoadWitnessRigid.transport_third
