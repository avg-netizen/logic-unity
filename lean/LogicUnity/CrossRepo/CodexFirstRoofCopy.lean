import LogicUnity.CrossRepo.CodexFirstRoof
import LogicUnity.CrossRepo.ReflectionTernaryStableCuts

/-!
# An actual finite copy at the first failing roof

The protected points are all the old entries, including any middle that
has to be pinned in a later use of the copy. The only assumption on the
upper interval is the persistence of old pairs up to the tested middles.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
open Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d k n u v z : Ω} {F : Finset Ω}

/-- A map below b of the positive diagram of F, leaving its old part in place. -/
def Copies (b : Ω) (F : Finset Ω) : Prop :=
  ∃ h : Ω → Ω, (∀ x ∈ F, h x < b) ∧ (∀ x ∈ F, x < b → h x = x) ∧
  (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
  ∀ x ∈ F, ∀ y ∈ F, ∀ t ∈ F, T x y t → T (h x) (h y) (h t)

/-- For a failing pair, any offending test must fail even this preliminary
stage. In particular a finite copy theorem on every test suffices. -/
theorem respond (e : T a k b) (cp : Copies b F) (kz : k < z) :
    ∃ h : Ω → Ω,
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, x < a → h x = x) ∧ (k ∈ F → h k = a) ∧
      (∀ x ∈ F, h x < k) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ t ∈ F, t < z ∧ T x y t →
        h t < z ∧ T (h x) (h y) (h t) := by
  classical
  obtain ⟨f,lo,fix,inc,keep⟩ := cp
  obtain ⟨ak,kb,R⟩ := (unfold_T ..).mp e
  have mem (x) (hx : x ∈ F) : f x ∈ F.image f := Finset.mem_image_of_mem _ hx
  obtain ⟨g,ord,fixed,pin,bd,r⟩ := R (F.image f) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact lo _ hy)
  refine ⟨g ∘ f,fun x hx y hy xy => ord _ (mem _ hx) _ (mem _ hy) (inc _ hx _ hy xy),
    ?_,?_,fun x hx => bd _ (mem _ hx),?_⟩
  · intro x hx xa
    have fx := fix _ hx (xa.trans (ak.trans kb))
    exact (fixed _ (mem _ hx) (fx.trans_lt xa)).trans fx
  · intro hk
    have fk := fix _ hk kb
    exact (congrArg g fk).trans (pin (fk ▸ mem _ hk))
  · intro x hx y hy t ht p
    exact ⟨(bd _ (mem _ ht)).trans kz,
      (r _ (mem _ hx) _ (mem _ hy) _ (mem _ ht) ⟨lo _ ht,keep _ hx _ hy _ ht p.2⟩).2⟩

theorem fails (e : T a k b) (kz : k < z) (bad : ¬ T a k z) :
    ∃ F : Finset Ω, (∀ x ∈ F, x < z) ∧ ¬ Copies b F := by
  by_contra! no
  exact bad ((unfold_T ..).mpr ⟨((unfold_T ..).mp e).1,kz,
    fun F low => respond e (no F low) kz⟩)

/-- It suffices to copy just the new middles and their roofs. All triples
with old middles follow from lowering the roof. -/
theorem extend (b : Ω) (F : Finset Ω) (f : Ω → Ω)
    (lo : ∀ x ∈ F, b ≤ x → f x < b)
    (hi : ∀ x ∈ F, x < b → ∀ y ∈ F, b ≤ y → x < f y)
    (inc : ∀ x ∈ F, b ≤ x → ∀ y ∈ F, x < y → f x < f y)
    (old : ∀ x ∈ F, x < b → ∀ y ∈ F, b ≤ y → ∀ t ∈ F, T x y t → T x (f y) (f t))
    (new : ∀ x ∈ F, b ≤ x → ∀ y ∈ F, ∀ t ∈ F, T x y t → T (f x) (f y) (f t)) :
    Copies b F := by
  classical
  let h := fun x => if x < b then x else f x
  have left (x) (xb : x < b) : h x = x := if_pos xb
  have right (x) (bx : b ≤ x) : h x = f x := if_neg bx.not_gt
  have bd (x) (hx : x ∈ F) : h x < b := by
    rcases lt_or_ge x b with xb|bx
    · exact (left _ xb).trans_lt xb
    · exact (right _ bx).trans_lt (lo x hx bx)
  refine ⟨h,bd,fun x _ => left x,?_,?_⟩
  · intro x hx y hy xy
    rcases lt_or_ge y b with yb|by'
    · rwa [left _ (xy.trans yb),left _ yb]
    rw [right _ by']
    rcases lt_or_ge x b with xb|bx
    · exact (left _ xb).trans_lt (hi _ hx xb _ hy by')
    · exact (right _ bx).trans_lt (inc _ hx bx _ hy xy)
  · intro x hx y hy t ht p
    obtain ⟨xy,yt,_⟩ := (unfold_T ..).mp p
    rcases lt_or_ge y b with yb|by'
    · rw [left _ (xy.trans yb),left _ yb]
      rcases lt_or_ge t b with tb|bt
      · rwa [left _ tb]
      · exact top_down p ((hi _ hy yb _ ht bt).trans_eq (right _ bt).symm)
          ((bd _ ht).trans_le bt)
    have bt := by'.trans yt.le
    rw [right _ by',right _ bt]
    rcases lt_or_ge x b with xb|bx
    · rw [left _ xb]
      exact old _ hx xb _ hy by' _ ht p
    · rw [right _ bx]
      exact new _ hx bx _ hy _ ht p

/-- Ordinary signed sampling on the segment below b gives precisely
the clearance used here, without any marks or additional predicates. -/
theorem clear_of_signed {n : Set.Iio b} (s : SignedInitial n) (lim : ∀ r < b, ∃ t, r < t ∧ t < b) : Clear n.val b := by
  intro x y yn p
  have xn := ((unfold_T ..).mp p).1.trans yn
  apply top_cofinal ((unfold_T ..).mp p).1 (yn.trans n.prop)
  intro q qb
  obtain ⟨t,qt,tb⟩ := lim (max q y) (max_lt qb (yn.trans n.prop))
  have yt := (le_max_right q y).trans_lt qt
  have xx : (⟨x,xn.trans n.prop⟩ : Set.Iio b) < (⟨y,yn.trans n.prop⟩ : Set.Iio b) :=
    ((unfold_T ..).mp p).1
  have nn : T (⟨x,xn.trans n.prop⟩ : Set.Iio b) (⟨y,yn.trans n.prop⟩ : Set.Iio b) n :=
    (Condensation.initial_agrees ..).mp p
  have st := stable_of_signedInitial s xx (show (⟨y,yn.trans n.prop⟩ : Set.Iio b) < n from yn)
    nn (⟨t,tb⟩ : Set.Iio b) yt
  exact ⟨t,(le_max_left q y).trans_lt qt,tb,(Condensation.initial_agrees ..).mpr st⟩

variable [SuccOrder Ω] [NoMaxOrder Ω]

/-- Two new points above an arbitrary finite protected set always have a copy. -/
theorem copy_last_two (o : Often b) (l : Lasts b z) (low : ∀ x ∈ F, x < z)
    (two : ∀ x ∈ F, b ≤ x → ∀ y ∈ F, x < y → ∀ t ∈ F, y < t → False) : Copies b F := by
  classical
  obtain ⟨n,nb,above,cl⟩ := o (F.filter (· < b)) (fun _ hx => (Finset.mem_filter.mp hx).2)
  let g := fun x => if ∃ y ∈ F, x < y then n else succ n
  have early (x y) (hy : y ∈ F) (xy : x < y) : g x = n := if_pos ⟨y,hy,xy⟩
  have last (x) (nx : b ≤ x) (hx : x ∈ F) (y) (hy : y ∈ F) (xy : x < y) :
      g y = succ n := by
    exact if_neg (by rintro ⟨t,ht,yt⟩; exact two _ hx nx _ hy xy _ ht yt)
  have floor' (x) : n ≤ g x := by unfold g; split; exact le_rfl; exact le_of_lt (lt_succ _)
  apply extend b F g
  · intro x _ _
    unfold g
    split
    · exact nb
    · exact o.succ_lt nb
  · intro x hx xb y _ _
    exact (above _ (Finset.mem_filter.mpr ⟨hx,xb⟩)).trans_le (floor' y)
  · intro x hx bx y hy xy
    rw [early _ _ hy xy,last _ bx hx _ hy xy]
    exact lt_succ _
  · intro x hx xb y hy by' t ht p
    have yt := ((unfold_T ..).mp p).2.1
    rw [early _ _ ht yt,last _ by' hy _ ht yt]
    exact mark_of_clear (above _ (Finset.mem_filter.mpr ⟨hx,xb⟩)) nb.le cl
      (l.mark xb by' (low _ hy) p)
  · intro x hx bx y hy t ht p
    obtain ⟨xy,yt,_⟩ := (unfold_T ..).mp p
    exact (two _ hx bx _ hy xy _ ht yt).elim

theorem copy_two (o : Often b) (l : Lasts b z) (low : ∀ x ∈ F, x < z)
    (h : (F.filter (b ≤ ·)).card ≤ 2) : Copies b F := by
  apply copy_last_two o l low
  intro x hx bx y hy xy t ht yt
  have xt := xy.trans yt
  have le : ({x,y,t} : Finset Ω).card ≤ 2 := by
    refine (Finset.card_le_card (t := F.filter (b ≤ ·)) ?_).trans h
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    exacts [Finset.mem_filter.mpr ⟨hx,bx⟩,Finset.mem_filter.mpr ⟨hy,bx.trans xy.le⟩,
      Finset.mem_filter.mpr ⟨ht,bx.trans xt.le⟩]
  simp [xy.ne,xt.ne,yt.ne] at le

/-- The first failing roof must be a successor. Every obstruction contains
its predecessor and at least two *other* points at or above b. -/
theorem first_failure (o : Often b) (l : Lasts b z) (e : T a k b) (bz : b < z)
    (bad : ¬ T a k z) :
    ∃ t, z = succ t ∧ ∃ F : Finset Ω, (∀ x ∈ F, x ≤ t) ∧ t ∈ F ∧
      3 ≤ (F.filter (b ≤ ·)).card ∧ ¬ Copies b F := by
  classical
  obtain ⟨ak,kb,_⟩ := (unfold_T ..).mp e
  have kz := kb.trans bz
  have fs : ∃ F : Finset Ω, (∀ x ∈ F, x < z) ∧
      ∀ r, k < r → r < z → ¬ (∀ x ∈ F, x < r) ∧ ¬ Copies b F := by
    by_contra! no
    apply bad
    refine (unfold_T ..).mpr ⟨ak,kz,?_⟩
    intro F low
    obtain ⟨r,kr,rz,h⟩ := no F low
    by_cases L : ∀ x ∈ F, x < r
    · obtain ⟨g,m,f,p,d,u⟩ := ((unfold_T ..).mp (l kb e kr rz)).2.2 F L
      exact ⟨g,m,f,p,d,fun x hx y hy t ht t' =>
        ⟨(d _ ht).trans kz,(u _ hx _ hy _ ht ⟨L _ ht,t'.2⟩).2⟩⟩
    · push Not at L
      exact respond e (h L) kz
  obtain ⟨F,low,h⟩ := fs
  obtain ⟨no,cp⟩ := h b kb bz
  push Not at no
  obtain ⟨w,hw,bw⟩ := no
  let t := F.max' ⟨w,hw⟩
  have tm : t ∈ F := F.max'_mem _
  have le (x) (hx : x ∈ F) : x ≤ t := F.le_max' x hx
  have ht := low t tm
  have ze : z = succ t := by
    apply le_antisymm _ (succ_le_iff.mpr ht)
    by_contra! hz
    exact (h (succ t) ((kb.trans_le (bw.trans (le _ hw))).trans (lt_succ _)) hz).1
      (fun x hx => lt_succ_iff.mpr (le x hx))
  refine ⟨t,ze,F,le,tm,?_,cp⟩
  by_contra! small
  exact cp (copy_two o l low (Nat.le_of_lt_succ small))

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
