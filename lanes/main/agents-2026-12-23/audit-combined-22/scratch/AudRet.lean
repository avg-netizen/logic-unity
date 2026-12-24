import LogicUnity.CrossRepo.RoadWeakBaseRetCse
import LogicUnity.CrossRepo.RoadWeakBaseRetDep

/-!
Second reading of RoadWeakBaseRet{Typ,Nam,Clo}: control theorems.
* `typ_ren`: two tuples of names, also over two orders, have the same type `Tyc` iff one goes to the other by a renaming of the seeds and a renaming of the marks, both increasing, the second also keeping "first mark" and "next mark".
* `resC_zero`: for m = 0 the restriction theorem `ResC` holds in every model. `woc_zero`: `WOc 0` is the well-order of the names over the names over ω, ω^(ω^ω).
* `retC_all'`: so for all m together the case m = 0 may be included.
-/

universe u

namespace AudRet
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Rea LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase.Res (Has Plc Pts Abv)
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {D L D' L' : Set 𝔐.N} (l : Lin D L) (l' : Lin D' L') {m s s' : 𝔐.N}
include l l'

/-- **The same type gives a renaming.** -/
theorem ren_of_typ {t : 𝔐.N} (hs : Ptn D L m s) (hs' : Ptn D' L' m s') (h : Tyc D L s t) (h' : Tyc D' L' s' t) :
    ∃ S M : 𝔐.N → 𝔐.N → Prop, (PI L L' S ∧ PI (NLt 𝔐) (NLt 𝔐) M ∧ MC M) ∧ ∀ i, i < m → NR S M (ent s i) (ent s' i) := by
  obtain ⟨y, a, -, ⟨-, c⟩, g⟩ := h
  obtain ⟨y', -, -, ⟨-, c'⟩, g'⟩ := h'
  have C := (copD_iff c).mp c'
  have R := copy_ren l l' a.1.1 C
  obtain ⟨kM, cM⟩ := C.mark_ok l l' a.1.1.1 a.1.1.2.one
  refine ⟨_, _, ⟨C.seed_PI l l' a.1.1.1, kM, cM⟩, fun i hi => ?_⟩
  obtain ⟨p1, p2⟩ := g.2.2 i (hs.2.1.symm ▸ hi)
  obtain ⟨-, q2⟩ := g'.2.2 i (hs'.2.1.symm ▸ hi)
  rw [← p2, ← q2]; exact R _ p1

/-- A renaming is a function. -/
theorem nr_fun {S M : 𝔐.N → 𝔐.N → Prop} (kS : PI L L' S) (kM : PI (NLt 𝔐) (NLt 𝔐) M) {x a b : 𝔐.N} (ha : a ∈ NmD D' L') (hb : b ∈ NmD D' L') (h : NR S M x a) (k : NR S M x b) : a = b := by
  have kT := kS.term kM
  refine seq_ext ha.1 hb.1 (h.2.2.1.symm.trans k.2.2.1) fun i hi => ?_
  have hi : i < len x := h.2.2.1 ▸ hi
  exact (kT _ _ _ _ (h.2.2.2 i hi) (k.2.2.2 i hi)).2.mp rfl

/-- **A renaming gives the same type.** -/
theorem typ_of_ren {t : 𝔐.N} (m0 : 0 < m) (hs : Ptn D L m s) (hs' : Ptn D' L' m s') {S M : 𝔐.N → 𝔐.N → Prop} (hS : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => S (v 0) (v 1)) (hM : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => M (v 0) (v 1))
    (dS : ∀ a x, S a x → x ∈ D') (kS : PI L L' S) (kM : PI (NLt 𝔐) (NLt 𝔐) M) (cM : MC M) (r : ∀ i, i < m → NR S M (ent s i) (ent s' i)) (h : Tyc D L s t) : Tyc D' L' s' t := by
  obtain ⟨y, a, e, ⟨A, c⟩, g⟩ := id h
  have H := ((hl_iff l m0 hs).mp a).2
  have tS (p u : 𝔐.N) (hp : p < len y) (hu : SeedAt u (ent y p)) : ∃ x, S u x := by
    obtain ⟨q, hq, i, hi, w⟩ := seed_own (H p hp) hu
    have t := (r q (hs.2.1 ▸ hq)).2.2.2 i hi
    rcases t.2.2.1 with ⟨w1, -⟩ | ⟨u', -, x, -, w1, -, w2⟩
    · exact absurd (w.symm.trans w1) (succ_ne_zero _)
    · exact ⟨x, (succ_inj _ _ (w.symm.trans w1) : u = u') ▸ w2⟩
  have tM (p j : 𝔐.N) (hp : p < len y) (hj : Mrk j (ent y p)) : ∃ j', M j j' := by
    obtain ⟨q, hq, i, hi, k, hk, w⟩ := mark_own (H p hp) hj
    have t := (r q (hs.2.1 ▸ hq)).2.2.2 i hi
    exact ⟨_, w ▸ t.2.2.2.2.2.2 k hk⟩
  obtain ⟨z, z1, z2⟩ := ren_copy l l' a.1.1 hS hM kS kM cM tS dS tM
  refine tyc_copy l l' m0 hs h ((copD_iff c).mpr z1) hs' fun i hi => ?_
  obtain ⟨p1, p2⟩ := g.2.2 i (hs.2.1.symm ▸ hi)
  have k := z2 _ p1
  rw [p2] at k
  exact nr_fun l l' kS kM (hs'.2.2 i hi) (z1.1.dom _ p1) (r i hi) k
end

/-! ### m = 0 -/

theorem ptn_zero {D L : Set 𝔐.N} {s : 𝔐.N} : Ptn D L 0 s ↔ s = 0 := by
  constructor
  · exact fun h => eq_nil h.1 h.2.1
  · rintro rfl; exact ⟨isSeq_zero, len_zero, fun i hi => absurd hi (not_lt_zero i)⟩

/-- **For m = 0 the restriction theorem holds in every model of RCA₀**: the empty tuple has one type, the same over all orders. -/
theorem resC_zero : ResC 𝔐 0 := by
  classical
  have ln := nlt_lin (𝔐 := 𝔐)
  have one : (0 : 𝔐.N) < 1 := zero_lt_one'
  obtain ⟨s, s1, s2, s3⟩ := one_term (0 : 𝔐.N)
  have hs (D L : Set 𝔐.N) : Ptn D L 1 s := ⟨s1, s2, fun i hi => by obtain rfl := lt_one hi; rw [s3]; exact pw_nil⟩
  obtain ⟨t, ht⟩ := tyc_ex ln one (hs _ _)
  -- the point 0 has the same type over all orders
  have all {D L : Set 𝔐.N} (l : Lin D L) : Tyc D L s t := by
    refine typ_of_ren ln l one (hs _ _) (hs _ _) (S := fun i _ => i < 0) (M := fun i j => i = j) (by bdd) (by bdd) (fun _ _ h => absurd h (not_lt_zero _)) (fun _ _ _ _ h => absurd h (not_lt_zero _)) eq_PI eq_MC (fun i hi => ?_) ht
    obtain rfl := lt_one hi
    rw [s3]; exact ⟨isSeq_zero, isSeq_zero, rfl, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩
  have emp {D L : Set 𝔐.N} (l : Lin D L) : Tyc D L 0 (pair (fst t) 0) := by
    obtain ⟨y, ⟨⟨a1, a2⟩, a3⟩, -, b, -⟩ := all l
    refine ⟨y, ⟨⟨a1, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩, fun y' h1 _ => a3 y' h1 fun i hi => ?_⟩, by rw [fst_pair, snd_pair], by rwa [fst_pair], ?_⟩
    · obtain rfl := lt_one (s2 ▸ hi)
      obtain ⟨p, hp, e⟩ := h1.2.zero
      exact ⟨p, hp, by rw [s3]; exact eq_nil (h1.1.dom p hp).1 e⟩
    · rw [snd_pair]; exact ⟨isSeq_zero, rfl, fun i hi => absurd (len_zero (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩
  intro Θ _
  have ab (D L : Set 𝔐.N) : Abv (TL L) 0 0 0 := fun i hi => absurd hi (not_lt_zero i)
  have lea {D L : Set 𝔐.N} (l : Lin D L) : LeaT D L 0 (pair (fst t) 0) 0 := ⟨⟨ptn_zero.mpr rfl, emp l⟩, fun s hs _ => by rw [ptn_zero.mp hs]; exact ab D L⟩
  by_cases h : pair (fst t) 0 ∈ Θ
  · obtain ⟨T, T1, T2, T3⟩ := one_term (pair (fst t) 0)
    have z : (0 : 𝔐.N) < len T := T2 ▸ one
    refine ⟨T, fun a ha => by obtain rfl := lt_one (T2 ▸ ha); rwa [T3], fun D L w => ?_⟩
    have l := w.toLin
    refine ⟨fun ρ => ⟨fun k => ⟨0, z, by rw [T3, ptn_zero.mp k.1.1]; exact lea l⟩, fun ⟨a, _, k⟩ => ?_⟩, fun s hs _ => ⟨0, z, 0, by rw [T3]; exact lea l, by rw [ptn_zero.mp hs]; exact ab D L⟩⟩
    obtain rfl := ptn_zero.mp k.1.1
    exact ⟨⟨k.1.1, _, h, emp l⟩, fun s hs _ _ => ptn_zero.mp hs⟩
  · have no {D L : Set 𝔐.N} (l : Lin D L) {s : 𝔐.N} (hs : Ptn D L 0 s) : ¬ TycIn D L Θ s := fun ⟨u, u1, u2⟩ => by
      rw [ptn_zero.mp hs] at u2; exact h (tyc_uniq l u2 (emp l) ▸ u1)
    refine ⟨0, fun a ha => absurd (len_zero (𝔐 := 𝔐) ▸ ha) (not_lt_zero a), fun D L w => ⟨fun ρ => ⟨fun k => absurd k.1.2 (no w.toLin k.1.1), fun ⟨a, ha, _⟩ => absurd (len_zero (𝔐 := 𝔐) ▸ ha) (not_lt_zero a)⟩, fun s hs k => absurd k (no w.toLin hs)⟩⟩

/-- **`WOc 0` is the well-order of the names over the names over ω**, that is, of ω^(ω^ω). -/
theorem woc_zero : WOc 𝔐 0 ↔ WO (Pw (Pw Set.univ (NLt 𝔐)) (LexL (NLt 𝔐))) (LexL (LexL (NLt 𝔐))) := by
  have lw := pw_lin (nlt_lin (𝔐 := 𝔐))
  have lt := td_lin (em_lin (𝔐 := 𝔐) 0)
  have z {t : 𝔐.N} (h : t ∈ TD (EM 𝔐 0)) : fst t = 0 := h.2.1.resolve_right fun ⟨_, _, _, h⟩ => not_lt_zero _ h.2
  constructor
  · exact wo_emb lw lt (g := fun β => pair 0 β) (by rdd) (fun β h => ⟨by rw [fst_pair, snd_pair], .inl (fst_pair _ _), by rwa [snd_pair]⟩) fun β γ _ _ q => tl_iff.mpr (.inr ⟨by rw [fst_pair, fst_pair], by rwa [snd_pair, snd_pair]⟩)
  · refine wo_emb lt lw (g := fun t => snd t) (by rdd) (fun t h => h.2.2) fun t t' h h' q => ?_
    rcases tl_iff.mp q with q | q
    · rw [z h'] at q; exact absurd q (olt_zero _)
    · exact q.2

/-- So at m = 0 the equivalence would say that `WOc 0` holds. -/
theorem retC_zero : (ResC 𝔐 0 ↔ WOc 𝔐 0) ↔ WOc 𝔐 0 := ⟨fun h => h.mp resC_zero, fun h => iff_of_true resC_zero h⟩

/-- **For all m together the case m = 0 may be included.** -/
theorem retC_all' : (∀ m, ResC 𝔐 m) ↔ WOcq 𝔐 := by
  refine ⟨fun h => retC_all.mp fun m _ => h m, fun h m => ?_⟩
  rcases (_root_.zero_le (a := m)).eq_or_lt with rfl | m0
  exacts [resC_zero, retC_all.mpr h m m0]

end AudRet
#print axioms AudRet.ren_of_typ
#print axioms AudRet.typ_of_ren
#print axioms AudRet.resC_zero
#print axioms AudRet.woc_zero
#print axioms AudRet.retC_all'
