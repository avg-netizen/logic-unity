import LogicUnity.CrossRepo.AppRootAction
import LogicUnity.CrossRepo.AppTopFinite
import LogicUnity.CrossRepo.AppObserver

/-! Same-cap transport for the literal first copy gate. Unlike the order-only
charts, the new cap is exactly the old one, and the comparison uses
two actual applications (Qi, Definition 2.18 and Lemma 2.19). -/
namespace LogicUnity.CrossRepo.AppRibbonCopy

open LogicUnity.TrackA LaverFBridge AppRootAction
open LogicUnity.TrackA.Raw AppRank RawCallOrder

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α)

/-- A semantic tail of consecutive literal step-two roots, with the last
embedding retained rather than identified with an arbitrary label. -/
inductive Ribbon (c a b : α) : ℕ → α → α → E.A → Prop where
  | one {u v r} : Root E r c a b u v → Ribbon c a b 1 u v r
  | snoc {n u v w prev r} :
      Ribbon c a b n u v prev → Root E r c a b v w →
      Ribbon c a b (n+1) u w r

variable {E}

theorem Ribbon.append {c a b u v w : α} {n m : ℕ} {prev r : E.A}
    (R : Ribbon E c a b n u v prev) (S : Ribbon E c a b m v w r) :
    Ribbon E c a b (n+m) u w r := by
  induction S with
  | one h => exact .snoc R h
  | snoc _ h ih => exact .snoc (ih R) h

theorem transport_root {c a b u v : α} {r h : E.A} (R : Root E r c a b u v)
    (hc : E.act h c = c) (ha : E.act h a = a) (hb : E.act h b = b) :
    Root E (E.app h r) c a b (E.act h u) (E.act h v) := by
  obtain ⟨rc,rb,ru,rv⟩ := R
  refine ⟨by rw [E.crit_app,rc,hc], ?_, ?_, ?_⟩
  · calc
      E.act (E.app h r) c = E.act (E.app h r) (E.act h c) := by rw [hc]
      _ = b := by rw [E.act_app,rb,hb]
  · calc
      E.act (E.app h r) a = E.act (E.app h r) (E.act h a) := by rw [ha]
      _ = E.act h u := by rw [E.act_app,ru]
  · calc
      E.act (E.app h r) b = E.act (E.app h r) (E.act h b) := by rw [hb]
      _ = E.act h v := by rw [E.act_app,rv]

theorem Ribbon.transport {c a b u v : α} {n : ℕ} {r h : E.A}
    (R : Ribbon E c a b n u v r)
    (hc : E.act h c = c) (ha : E.act h a = a) (hb : E.act h b = b) :
    Ribbon E c a b n (E.act h u) (E.act h v) (E.app h r) := by
  induction R with
  | one hrow => exact .one (transport_root hrow hc ha hb)
  | snoc _ hrow ih => exact .snoc ih (transport_root hrow hc ha hb)

/-- Geometric doubling with a shared seam, in the actual action algebra. -/
theorem Ribbon.double {c a b u v w : α} {n : ℕ} {r h : E.A}
    (R : Ribbon E c a b n u v r)
    (hc : E.act h c = c) (ha : E.act h a = a) (hb : E.act h b = b)
    (hu : E.act h u = v) (hv : E.act h v = w) :
    Ribbon E c a b (2*n) u w (E.app h r) := by
  have copy := R.transport hc ha hb
  rw [hu,hv] at copy
  simpa only [two_mul] using R.append copy

/-- The cap embedding reads the actual step-three last row:
c maps to the old initial root pin U, a to its cap V, b to W. -/
structure Cap {c a b : α} (J : E.A) (U V W : α) : Prop where
  c_lt : c < U
  a_lt : a < U
  b_lt : b < U
  img_c : E.act J c = U
  img_a : E.act J a = V
  img_b : E.act J b = W

/-- The first limit is one instance; the law allows any seed ribbon and
any fixed finite source lining. It retains the old first three pins
and the last image of the lining, not just its order type. -/
theorem copy_of_lining {c a b x y U V : α} {J r : E.A} {n m : ℕ}
    (before : Ribbon E c a b n U V r)
    (bc : c < U) (ba : a < U) (bb : b < U)
    (ic : E.act J c = U) (ix : E.act J x = V)
    (lining : LinedC E c m x y) :
    ∃ last, Ribbon E c a b (2^m*n) U (E.act J y) last ∧
      (0 < m → ∃ l prev,
        last = E.app (E.app J l) prev ∧ E.crit (E.app J l) = U) := by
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
    have rows' := rows.double
      (E.crit_fix h c (hcr ▸ bc))
      (E.crit_fix h a (hcr ▸ ba))
      (E.crit_fix h b (hcr ▸ bb)) hU hz
    refine ⟨E.app h prev, ?_, fun _ => ⟨l,prev,rfl,hcr⟩⟩
    convert rows' using 1; ring

theorem Ribbon.last_crit {c a b u v : α} {n : ℕ} {r : E.A}
    (R : Ribbon E c a b n u v r) : E.crit r = c := by
  cases R with
  | one h => exact h.1
  | snoc _ h => exact h.1

/-- The pins of the actual step-3 gate, including the critical pin of
its cap embedding. The base lining is separate and may have any finite
length that this realization supplies. -/
structure FirstGate where
  c : α
  a : α
  b : α
  U : α
  V : α
  W : α
  gen : E.A
  seed : E.A
  cap : E.A
  gen_ok : Short E gen c a b
  seed_ok : Root E seed c a b U V
  cap_crit : E.crit cap = c
  cap_ok : Cap (E := E) (c := c) (a := a) (b := b) cap U V W

structure Capped (E : EmbeddingAlgebra α) where
  top : α
  word : E.A
  active : E.crit word < top

def Capped.Below (x y : Capped E) : Prop :=
  x.top < y.top ∨ (x.top = y.top ∧ ∃ t, x.word = E.app y.word t)

/-- The cap does not drop on the actual E-call; instead the realized
last word makes exactly the supplied two-step application comparison
through a bounded-critical intermediate. -/
theorem FirstGate.same_cap_call (P : FirstGate (E := E)) (m : ℕ)
    (lining : LinedC E P.c (m+1) P.a P.b) :
    ∃ (parent bridge child : Capped E),
      parent.top = P.W ∧ parent.word = P.cap ∧
      bridge.top = P.W ∧ child.top = P.W ∧
      Ribbon E P.c P.a P.b (2^(m+1)) P.U P.W child.word ∧
      Capped.Below child bridge ∧ Capped.Below bridge parent ∧
      rawStep AppTopFinite.firstLimit m = some (succPat (2^(m+1))) := by
  have h := copy_of_lining (Ribbon.one P.seed_ok) P.cap_ok.c_lt P.cap_ok.a_lt
    P.cap_ok.b_lt P.cap_ok.img_c P.cap_ok.img_a lining
  obtain ⟨last,R,hl⟩ := h
  obtain ⟨l,prev,he,hcrit⟩ := hl (Nat.succ_pos _)
  rw [Nat.mul_one,P.cap_ok.img_b] at R
  have ab : P.a < P.b := by
    obtain ⟨hc,ha,hb⟩ := P.gen_ok
    have ca : P.c < P.a := by simpa only [hc,ha] using E.crit_lt P.gen
    rw [← ha,← hb]
    exact E.act_strictMono P.gen ca
  have UV : P.U < P.V := by
    have q := E.act_strictMono P.seed ab
    rwa [P.seed_ok.2.2.1,P.seed_ok.2.2.2] at q
  have VW : P.V < P.W := by
    have q := E.act_strictMono P.cap ab
    rwa [P.cap_ok.img_a,P.cap_ok.img_b] at q
  have UW := UV.trans VW
  have cW := P.cap_ok.c_lt.trans UW
  refine ⟨⟨P.W,P.cap,by rw [P.cap_crit]; exact cW⟩,
    ⟨P.W,E.app P.cap l,by rw [hcrit]; exact UW⟩,
    ⟨P.W,last,by rw [R.last_crit]; exact cW⟩,
    rfl,rfl,rfl,rfl,R,Or.inr ⟨rfl,prev,he⟩,Or.inr ⟨rfl,l,rfl⟩,
    AppTopFinite.firstLimit_child m⟩

/-- A projected critical observer, required only for the cap being
compared. This is a sufficient interface, not asserted for all caps. -/
theorem bounded_app_wf (S : LevelSystem) (read : E.A → S.T)
    (app_ok : ∀ a b n, S.val n (read (E.app a b)) = S.val n (S.dot (read a) (read b)))
    (cap : α) (n : ℕ)
    (active : ∀ a, E.crit a < cap → S.val n (read a) ≠ 0) :
    WellFounded (fun (x y : {t : E.A // E.crit t < cap}) =>
      ∃ t, x.1 = E.app y.1 t) := by
  let score : {t : E.A // E.crit t < cap} → ℕ :=
    fun x => 2^n - S.val n (read x.1)
  apply (measure score).wf.mono
  intro x y h
  obtain ⟨c,hc⟩ := h
  have h' : AppObserver.Application S (read x.1) (read y.1) := by
    refine ⟨read c, fun k => ?_⟩
    rw [hc, app_ok]
  have lt := AppObserver.rises S h' (active _ x.2) (active _ y.2)
  have b := S.bound n (read x.1)
  show score x < score y
  dsimp only [score]
  omega

/-- Ordinary composition is distinct from application. These are just
the action and critical-point laws used to supply a concrete gate. -/
structure ComposeLaws (E : EmbeddingAlgebra α) where
  comp : E.A → E.A → E.A
  act_comp : ∀ g h x, E.act (comp g h) x = E.act g (E.act h x)
  crit_comp : ∀ g h, E.crit (comp g h) = min (E.crit g) (E.crit h)

def ComposeLaws.power (C : ComposeLaws E) (j : E.A) : ℕ → E.A
  | 0 => j
  | n+1 => C.comp j (C.power j n)

theorem ComposeLaws.power_crit (C : ComposeLaws E) (j : E.A) :
    ∀ n, E.crit (C.power j n) = E.crit j
  | 0 => rfl
  | n+1 => by rw [power,C.crit_comp,C.power_crit,min_self]

theorem ComposeLaws.power_on_kappa (C : ComposeLaws E) (j : E.A) :
    ∀ n k, E.act (C.power j n) (kappa E j k) = kappa E j (k+n+1)
  | 0,k => rfl
  | n+1,k => by
    rw [power,C.act_comp,C.power_on_kappa]
    rfl

def ComposeLaws.firstGate (C : ComposeLaws E) (j : E.A) : FirstGate (E := E) where
  c := kappa E j 0
  a := kappa E j 1
  b := kappa E j 2
  U := kappa E j 3
  V := kappa E j 4
  W := kappa E j 5
  gen := j
  seed := C.power j 1
  cap := C.power j 2
  gen_ok := ⟨rfl,rfl,rfl⟩
  seed_ok := ⟨C.power_crit j 1,C.power_on_kappa j 1 0,C.power_on_kappa j 1 1,C.power_on_kappa j 1 2⟩
  cap_crit := C.power_crit j 2
  cap_ok := ⟨kappa_strictMono E j (by decide), kappa_strictMono E j (by decide),
    kappa_strictMono E j (by decide), C.power_on_kappa j 2 0, C.power_on_kappa j 2 1,
    C.power_on_kappa j 2 2⟩

/-- For each finite input a genuine base lining can be supplied by an
explicit modified generator. This does not supply all input lengths
in one fixed realization. -/
theorem ComposeLaws.has_generator_lining (C : ComposeLaws E) (j : E.A) :
    ∀ m, ∃ g : E.A, LinedC E (kappa E g 0) (m+1) (kappa E g 1) (kappa E g 2)
  | 0 => ⟨j,kappa_lined E j 1⟩
  | m+1 => by
    let h := E.app j (wit E j m)
    let g := C.comp j h
    obtain ⟨wc,wa,_⟩ := wit_spec E j m
    have hc : E.crit h = kappa E j 1 := by dsimp [h]; rw [E.crit_app,wc]; rfl
    have hfix : E.act h (kappa E j 0) = kappa E j 0 :=
      E.crit_fix h _ (hc ▸ kappa_lt_succ E j 0)
    have ha : E.act h (kappa E j 1) = kappa E j (m+2) := by
      change E.act (E.app j (wit E j m)) (E.act j (kappa E j 0)) = _
      rw [E.act_app,wa]
      rfl
    have g0 : kappa E g 0 = kappa E j 0 := by
      change E.crit (C.comp j h) = _
      rw [C.crit_comp,hc]
      exact min_eq_left (kappa_lt_succ E j 0).le
    have g1 : kappa E g 1 = kappa E j 1 := by
      change E.act (C.comp j h) (kappa E g 0) = _
      rw [C.act_comp,g0,hfix]; rfl
    have g2 : kappa E g 2 = kappa E j (m+3) := by
      change E.act (C.comp j h) (kappa E g 1) = _
      rw [C.act_comp,g1,ha]; rfl
    refine ⟨g,?_⟩
    rw [g0,g1,g2]
    exact kappa_lined E j (m+2)

/-- A concrete same-cap comparison for each positive literal copy
input, in the abstract algebra with ordinary composition. -/
theorem ComposeLaws.realizes_each_first_call (C : ComposeLaws E) (j : E.A) (m : ℕ) :
    ∃ (P : FirstGate (E := E)) (parent bridge child : Capped E),
      parent.top = P.W ∧ parent.word = P.cap ∧
      bridge.top = P.W ∧ child.top = P.W ∧
      Ribbon E P.c P.a P.b (2^(m+1)) P.U P.W child.word ∧
      Capped.Below child bridge ∧ Capped.Below bridge parent ∧
      rawStep AppTopFinite.firstLimit m = some (succPat (2^(m+1))) := by
  obtain ⟨g,hg⟩ := C.has_generator_lining j m
  exact ⟨C.firstGate g, (C.firstGate g).same_cap_call m hg⟩

end LogicUnity.CrossRepo.AppRibbonCopy

#print axioms LogicUnity.CrossRepo.AppRibbonCopy.Ribbon.double
#print axioms LogicUnity.CrossRepo.AppRibbonCopy.copy_of_lining
#print axioms LogicUnity.CrossRepo.AppRibbonCopy.FirstGate.same_cap_call
#print axioms LogicUnity.CrossRepo.AppRibbonCopy.bounded_app_wf

#print axioms LogicUnity.CrossRepo.AppRibbonCopy.ComposeLaws.has_generator_lining
#print axioms LogicUnity.CrossRepo.AppRibbonCopy.ComposeLaws.realizes_each_first_call
