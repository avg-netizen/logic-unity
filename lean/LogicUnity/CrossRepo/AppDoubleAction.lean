import LogicUnity.CrossRepo.AppRibbonCopy
import LogicUnity.CrossRepo.AppDoubleCopy

/-! The double limit preserves one semantic cap through *both* literal
copy calls. The non-root rows ride in a genuine transported two-row block,
rather than being discarded or replaced by order labels. -/
namespace LogicUnity.CrossRepo.AppDoubleAction

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRootAction AppRibbonCopy AppDoubleCopy RawCallOrder

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

/-- One root followed by the actual step-three row with parent at that
root. The second word is the terminal word of the block. -/
def Pair (c a b u w : α) (last : E.A) : Prop :=
  ∃ (v : α) (root : E.A), Root E root c a b u v ∧
    E.crit last = c ∧ E.act last c = u ∧ E.act last a = v ∧ E.act last b = w

theorem Pair.transport {c a b u w : α} {last h : E.A} (P : Pair (E := E) c a b u w last)
    (hc : E.act h c = c) (ha : E.act h a = a) (hb : E.act h b = b) :
    Pair (E := E) c a b (E.act h u) (E.act h w) (E.app h last) := by
  obtain ⟨v,r,hr,lc,lu,lv,lw⟩ := P
  refine ⟨E.act h v,E.app h r,transport_root hr hc ha hb, by rw [E.crit_app,lc,hc],?_,?_,?_⟩
  · calc
      E.act (E.app h last) c = E.act (E.app h last) (E.act h c) := by rw [hc]
      _ = _ := by rw [E.act_app,lu]
  · calc
      E.act (E.app h last) a = E.act (E.app h last) (E.act h a) := by rw [ha]
      _ = _ := by rw [E.act_app,lv]
  · calc
      E.act (E.app h last) b = E.act (E.app h last) (E.act h b) := by rw [hb]
      _ = _ := by rw [E.act_app,lw]

/-- Abstract seam calculus for consecutive blocks, including the
possibly empty prefix preceding a marked final block. -/
inductive Chain (B : α → α → E.A → Prop) : ℕ → α → α → E.A → Prop where
  | empty (u) (tag : E.A) : Chain B 0 u u tag
  | snoc {n u v w prev last} : Chain B n u v prev → B v w last → Chain B (n+1) u w last

theorem Chain.append {B : α → α → E.A → Prop} {n m : ℕ} {u v w : α} {r s : E.A}
    (P : Chain B n u v r) (Q : Chain B (m+1) v w s) :
    Chain B (n+(m+1)) u w s := by
  induction m generalizing w s with
  | zero =>
    cases Q with
    | snoc Q h =>
      cases Q
      exact .snoc P h
  | succ m ih =>
    cases Q with
    | snoc Q h => exact .snoc (ih Q) h

theorem Chain.transport {B : α → α → E.A → Prop} {n : ℕ} {u v : α} {r h : E.A}
    (R : Chain B n u v r)
    (move : ∀ {x y q}, B x y q → B (E.act h x) (E.act h y) (E.app h q)) :
    Chain B n (E.act h u) (E.act h v) (E.app h r) := by
  induction R with
  | empty => exact .empty _ _
  | snoc _ z ih => exact .snoc ih (move z)

theorem Chain.double {B : α → α → E.A → Prop} {n : ℕ} {u v w : α} {r h : E.A}
    (R : Chain B n u v r) (pos : 0<n)
    (move : ∀ {x y q}, B x y q → B (E.act h x) (E.act h y) (E.app h q))
    (hu : E.act h u = v) (hv : E.act h v = w) :
    Chain B (2*n) u w (E.app h r) := by
  have T := R.transport move
  rw [hu,hv] at T
  cases n with
  | zero => omega
  | succ n =>
    simpa only [two_mul] using R.append T

theorem copy_pairs {c a b x y U V : α} {J r : E.A} {n m : ℕ}
    (before : Chain (Pair (E := E) c a b) (n+1) U V r)
    (bc : c < U) (ba : a < U) (bb : b < U)
    (ic : E.act J c = U) (ix : E.act J x = V)
    (lining : LinedC E c m x y) :
    ∃ last, Chain (Pair (E := E) c a b) (2^m*(n+1)) U (E.act J y) last ∧
      (0 < m → ∃ l prev, last = E.app (E.app J l) prev ∧ E.crit (E.app J l) = U) := by
  induction m generalizing y with
  | zero =>
    obtain ⟨_,rfl⟩ := lining
    refine ⟨r, ?_, by omega⟩
    simpa [ix] using before
  | succ m ih =>
    obtain ⟨z,lh,l,lc,la,lb⟩ := lining
    obtain ⟨prev,rows,_⟩ := ih lh
    let h := E.app J l
    have hcr : E.crit h = U := by dsimp [h]; rw [E.crit_app,lc,ic]
    have hU : E.act h U = E.act J z := by
      rw [← ic]
      change E.act (E.app J l) (E.act J c) = _
      rw [E.act_app,la]
    have hz : E.act h (E.act J z) = E.act J y := by
      change E.act (E.app J l) (E.act J z) = E.act J y
      rw [E.act_app,lb]
    have rows' := rows.double (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _))
      (fun B => Pair.transport B
        (E.crit_fix h c (hcr ▸ bc))
        (E.crit_fix h a (hcr ▸ ba))
        (E.crit_fix h b (hcr ▸ bb))) hU hz
    refine ⟨E.app h prev, ?_, fun _ => ⟨l,prev,rfl,hcr⟩⟩
    convert rows' using 1; ring

structure DoubleGate where
  first : FirstGate (E := E)
  top : α
  outer : E.A
  outer_crit : E.crit outer = first.c
  outer_ok : Cap (E := E) (c := first.c) (a := first.a) (b := first.b)
    outer first.U first.W top

theorem Pair.caps {c a b u w : α} {J : E.A} (P : Pair (E := E) c a b u w J)
    (ca : c<a) (ab : a<b) :
    c<u ∧ a<u ∧ b<u ∧ u<w ∧ E.crit J=c := by
  obtain ⟨v,r,hr,lc,lu,lv,lw⟩ := P
  have bu : b < u := by
    have h := E.act_strictMono r ca
    rwa [hr.2.1,hr.2.2.1] at h
  have uw : u < w := by
    have h := E.act_strictMono J (ca.trans ab)
    rwa [lu,lw] at h
  exact ⟨ca.trans (ab.trans bu),ab.trans bu,bu,uw,lc⟩

/-- The literal call can use one fixed base lining for both gates.
The middle band retains its last word as the parent of the inner gate. -/
theorem DoubleGate.both_calls (P : DoubleGate (E := E)) (m : ℕ)
    (lining : LinedC E P.first.c (m+1) P.first.a P.first.b) :
    ∃ (A B C D F : Capped E) (U : α) (tag : E.A),
      A.word = P.outer ∧
      A.top = P.top ∧ B.top = P.top ∧ C.top = P.top ∧ D.top = P.top ∧ F.top = P.top ∧
      Capped.Below B A ∧ Capped.Below C B ∧ Capped.Below D C ∧ Capped.Below F D ∧
      Chain (Pair (E := E) P.first.c P.first.a P.first.b) (2^(m+1)) P.first.U P.top C.word ∧
      Chain (Pair (E := E) P.first.c P.first.a P.first.b) (2^(m+1)-1) P.first.U U tag ∧
      Ribbon E P.first.c P.first.a P.first.b (2^(m+1)) U P.top F.word ∧
      rawStep doubleLimit m = some (band (2^(m+1))) ∧
      rawStep (band (2^(m+1))) m = some (spill (2^(m+1)-1) (2^(m+1))) := by
  let q := P.first
  have pair : Pair (E := E) q.c q.a q.b q.U q.W q.cap :=
    ⟨q.V,q.seed,q.seed_ok,q.cap_crit,q.cap_ok.img_c,q.cap_ok.img_a,q.cap_ok.img_b⟩
  have initial : Chain (Pair (E := E) q.c q.a q.b) (0+1) q.U q.W q.cap :=
    .snoc (.empty _ q.seed) pair
  obtain ⟨last,rows,h⟩ := copy_pairs initial P.outer_ok.c_lt P.outer_ok.a_lt
    P.outer_ok.b_lt P.outer_ok.img_c P.outer_ok.img_a lining
  obtain ⟨l,prev,eq,hcr⟩ := h (Nat.succ_pos _)
  rw [Nat.mul_one,P.outer_ok.img_b] at rows
  let d := 2^(m+1)
  have hd : 0<d := Nat.two_pow_pos _
  have e : d-1+1=d := by omega
  have rows' : Chain (Pair (E := E) q.c q.a q.b) (d-1+1) q.U P.top last := e.symm ▸ rows
  obtain ⟨U,tag,preRows,terminal⟩ : ∃ U tag,
      Chain (Pair (E := E) q.c q.a q.b) (d-1) q.U U tag ∧
      Pair (E := E) q.c q.a q.b U P.top last := by
    cases rows' with
    | snoc tail final => exact ⟨_,_,tail,final⟩
  have ca : q.c < q.a := by
    obtain ⟨hc,ha,_⟩ := q.gen_ok
    simpa only [hc,ha] using E.crit_lt q.gen
  have ab : q.a < q.b := by
    obtain ⟨_,ha,hb⟩ := q.gen_ok
    have t := E.act_strictMono q.gen ca
    rwa [ha,hb] at t
  obtain ⟨hc,ha,hb,ut,lc⟩ := terminal.caps ca ab
  obtain ⟨V,r,root,_,iu,iv,it⟩ := terminal
  have seed : Ribbon E q.c q.a q.b 1 U V r := .one root
  obtain ⟨final,tail,h'⟩ := copy_of_lining seed hc ha hb iu iv lining
  rw [Nat.mul_one,it] at tail
  obtain ⟨l',prev',eq',hcr'⟩ := h' (Nat.succ_pos _)
  have ct : q.c < P.top := hc.trans ut
  have outerU : q.U < P.top := by
    have z := E.act_strictMono P.outer (ca.trans ab)
    rwa [P.outer_ok.img_c,P.outer_ok.img_b] at z
  refine ⟨⟨P.top,P.outer,by rw [P.outer_crit]; exact ct⟩,
    ⟨P.top,E.app P.outer l,by rw [hcr]; exact outerU⟩,
    ⟨P.top,last,by rw [lc]; exact ct⟩,
    ⟨P.top,E.app last l',by rw [hcr']; exact ut⟩,
    ⟨P.top,final,by rw [tail.last_crit]; exact ct⟩,
    U,tag,rfl,rfl,rfl,rfl,rfl,rfl,
    Or.inr ⟨rfl,l,rfl⟩,Or.inr ⟨rfl,prev,eq⟩,Or.inr ⟨rfl,l',rfl⟩,Or.inr ⟨rfl,prev',eq'⟩,
    rows,preRows,tail,double_call _ ,?_⟩
  change rawStep (band d) m = some (spill (d-1) d)
  conv_lhs => rw [← e]
  exact band_call (d-1) m

/-- A concrete semantic outer row can be formed without a new assumed
embedding: after the cube, apply the copy of the generator at κ₄.
It fixes κ₃ and pushes κ₄,κ₅ to κ₅,κ₆. -/
def doubleGateOf (C : ComposeLaws E) (j : E.A) : DoubleGate (E := E) := by
  let q := C.firstGate j
  let h := E.app (C.power j 3) j
  let outer := C.comp h q.cap
  have crit_h : E.crit h = kappa E j 4 := by
    dsimp [h]
    rw [E.crit_app]
    exact C.power_on_kappa j 3 0
  have fix3 : E.act h (kappa E j 3) = kappa E j 3 :=
    E.crit_fix h _ (crit_h ▸ kappa_lt_succ E j 3)
  have h4 : E.act h (kappa E j 4) = kappa E j 5 := by
    have e0 := C.power_on_kappa j 3 0
    have e1 := C.power_on_kappa j 3 1
    change E.act (C.power j 3) (kappa E j 0) = kappa E j 4 at e0
    change E.act (C.power j 3) (kappa E j 1) = kappa E j 5 at e1
    rw [← e0]
    change E.act (E.app (C.power j 3) j) (E.act (C.power j 3) (kappa E j 0)) = _
    rw [E.act_app]
    exact e1
  have h5 : E.act h (kappa E j 5) = kappa E j 6 := by
    have e1 := C.power_on_kappa j 3 1
    have e2 := C.power_on_kappa j 3 2
    change E.act (C.power j 3) (kappa E j 1) = kappa E j 5 at e1
    change E.act (C.power j 3) (kappa E j 2) = kappa E j 6 at e2
    rw [← e1]
    change E.act (E.app (C.power j 3) j) (E.act (C.power j 3) (kappa E j 1)) = _
    rw [E.act_app]
    exact e2
  refine ⟨q,kappa E j 6,outer,?_,?_⟩
  · change E.crit (C.comp h q.cap) = _
    rw [C.crit_comp,crit_h,q.cap_crit,min_eq_right]
    exact (kappa_strictMono E j (show 0<4 by decide)).le
  · refine ⟨q.cap_ok.c_lt,q.cap_ok.a_lt,q.cap_ok.b_lt, ?_, ?_, ?_⟩
    · change E.act (C.comp h q.cap) q.c = q.U
      rw [C.act_comp,q.cap_ok.img_c]
      exact fix3
    · change E.act (C.comp h q.cap) q.a = q.W
      rw [C.act_comp,q.cap_ok.img_a]
      exact h4
    · change E.act (C.comp h q.cap) q.b = kappa E j 6
      rw [C.act_comp,q.cap_ok.img_b]
      exact h5

/-- Per input, the two literal E-calls have one common algebraic
realization, with four genuine application edges at the very same cap. -/
theorem realizes_each_double_call (C : ComposeLaws E) (j : E.A) (m : ℕ) :
    ∃ (P : DoubleGate (E := E)) (A B F D G : Capped E),
      A.word = P.outer ∧
      A.top = P.top ∧ B.top = P.top ∧ F.top = P.top ∧ D.top = P.top ∧ G.top = P.top ∧
      Capped.Below B A ∧ Capped.Below F B ∧ Capped.Below D F ∧ Capped.Below G D ∧
      rawStep doubleLimit m = some (band (2^(m+1))) ∧
      rawStep (band (2^(m+1))) m = some (spill (2^(m+1)-1) (2^(m+1))) := by
  obtain ⟨g,hg⟩ := C.has_generator_lining j m
  let P := doubleGateOf C g
  obtain ⟨A,B,F,D,G,_,_,aw,atp,btop,ftp,dtp,gtp,ba,fb,df,gd,_,_,_,raw1,raw2⟩ :=
    P.both_calls m hg
  exact ⟨P,A,B,F,D,G,aw,atp,btop,ftp,dtp,gtp,ba,fb,df,gd,raw1,raw2⟩

/-- The genuine four-edge chain consumes five active slots at *one*
observer. A stage below 3 cannot witness the doubly copied cap. -/
theorem double_observer_bound
    (S : LevelSystem) (read : E.A → S.T)
    (app_ok : ∀ a b n, S.val n (read (E.app a b)) = S.val n (S.dot (read a) (read b)))
    (n : ℕ) (cap : α) (active : ∀ a, E.crit a < cap → S.val n (read a) ≠ 0)
    (A B C D F : Capped E)
    (atp : A.top = cap) (btp : B.top = cap) (ctp : C.top = cap)
    (dtp : D.top = cap) (ftp : F.top = cap)
    (ba : Capped.Below B A) (cb : Capped.Below C B)
    (dc : Capped.Below D C) (fd : Capped.Below F D) :
    3 ≤ n := by
  have step (x y : Capped E) (hx : x.top = cap) (hy : y.top = cap)
      (h : Capped.Below x y) : AppObserver.Application S (read x.word) (read y.word) := by
    rcases h with h | ⟨_,t,ht⟩
    · rw [hx,hy] at h
      exact (lt_irrefl _ h).elim
    · exact ⟨read t,fun k => by rw [ht,app_ok]⟩
  let f : ℕ → Capped E := fun i => [A,B,C,D,F].getD i F
  have steps (i : ℕ) (h : i<4) : AppObserver.Application S (read (f (i+1)).word) (read (f i).word) := by
    interval_cases i
    · exact step _ _ btp atp ba
    · exact step _ _ ctp btp cb
    · exact step _ _ dtp ctp dc
    · exact step _ _ ftp dtp fd
  have acts (i : ℕ) (h : i≤4) : S.val n (read (f i).word) ≠ 0 := by
    have eq : (f i).top = cap := by
      interval_cases i
      · exact atp
      · exact btp
      · exact ctp
      · exact dtp
      · exact ftp
    exact active _ (eq ▸ (f i).active)
  have h := (AppObserver.fragment_bound S (fun i => read (f i).word) 0 4 n
    (by simpa using steps) (by simpa using acts)).2
  by_contra hn
  have hb : (2:ℕ)^n ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hb
  omega

end LogicUnity.CrossRepo.AppDoubleAction

#print axioms LogicUnity.CrossRepo.AppDoubleAction.Pair.transport
#print axioms LogicUnity.CrossRepo.AppDoubleAction.copy_pairs
#print axioms LogicUnity.CrossRepo.AppDoubleAction.DoubleGate.both_calls
#print axioms LogicUnity.CrossRepo.AppDoubleAction.doubleGateOf
#print axioms LogicUnity.CrossRepo.AppDoubleAction.realizes_each_double_call

#print axioms LogicUnity.CrossRepo.AppDoubleAction.double_observer_bound
