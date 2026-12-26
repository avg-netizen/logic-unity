import LogicUnity.CrossRepo.ReflectionRecursiveTriples

/-!
# Canonical triples at a first failing roof (A-R1417, §2)

A mark at b is a triple with middle b at the first possible roof.
A cut n below b is clear if all pairs below n which reach n also reach b.
This is the only part of signed sampling needed for the two-point argument.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof

open Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d k n u v z : Ω}

/-- No pair strictly below n dies between n and b. -/
def Clear (n b : Ω) : Prop :=
  ∀ ⦃x y⦄, y < n → T x y n → T x y b

/-- Clear cuts arbitrarily far up the initial segment. -/
def Often (b : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < b) →
    ∃ n < b, (∀ x ∈ F, x < n) ∧ Clear n b

/-- All pairs strictly below b which survive to b survive at every earlier
roof than z above their middle. This is the first-failure hypothesis (*). -/
def Lasts (b z : Ω) : Prop :=
  ∀ ⦃x y⦄, y < b → T x y b → ∀ ⦃t⦄, y < t → t < z → T x y t

theorem Often.above (o : Often b) (kb : k < b) : ∃ n < b, k < n ∧ Clear n b := by
  obtain ⟨n,nb,hi,cl⟩ := o {k} (by simpa using kb)
  exact ⟨n,nb,hi k (by simp),cl⟩

theorem Lasts.clear (l : Lasts b z) (bu : b ≤ u) (uz : u < z) : Clear b u :=
  fun _ _ yb t => l yb t (yb.trans_le bu) uz

/-- A positive map of the strict initial segments, preserving also the
pairs whose roof is the endpoint. -/
def ToCut (a b : Ω) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  (∀ x ∈ F, h x < a) ∧
  (∀ x ∈ F, x < a → h x = x) ∧
  (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
  (∀ x ∈ F, ∀ y ∈ F, ∀ t ∈ F, T x y t → T (h x) (h y) (h t)) ∧
  (∀ x ∈ F, ∀ y ∈ F, T x y b → T (h x) (h y) a)

theorem toCut (e : T a b c) (F : Finset Ω) (low : ∀ x ∈ F, x < b) :
    ∃ h, ToCut a b F h := by
  classical
  obtain ⟨_,bc,R⟩ := (unfold_T ..).mp e
  let G := insert b F
  have m : b ∈ G := Finset.mem_insert_self _ _
  have sub : F ⊆ G := Finset.subset_insert _ _
  obtain ⟨h,inc,fix,pin,_,keep⟩ := R G (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact bc
    · exact (low _ h).trans bc)
  refine ⟨h,fun x hx => (inc _ (sub hx) _ m (low x hx)).trans_eq (pin m),
    fun x hx => fix _ (sub hx), fun x hx y hy => inc _ (sub hx) _ (sub hy),
    fun x hx y hy t ht p => (keep _ (sub hx) _ (sub hy) _ (sub ht)
      ⟨(low _ ht).trans bc,p⟩).2,?_⟩
  intro x hx y hy p
  rw [← pin m]
  exact (keep _ (sub hx) _ (sub hy) _ m ⟨bc,p⟩).2

variable [SuccOrder Ω] [NoMaxOrder Ω]

abbrev Mark (a b : Ω) := T a b (succ b)

theorem mark_iff (ab : a < b) :
    Mark a b ↔ ∀ F : Finset Ω, (∀ x ∈ F, x < b) → ∃ h, ToCut a b F h := by
  classical
  refine ⟨toCut,fun copies => (unfold_T ..).mpr ⟨ab,lt_succ _,?_⟩⟩
  intro F low
  let G := F.filter (· < b)
  have mem (x) (hx : x ∈ F) (xb : x < b) : x ∈ G :=
    Finset.mem_filter.mpr ⟨hx,xb⟩
  obtain ⟨f,bnd,fix,inc,keep,pair⟩ := copies G (fun x hx => (Finset.mem_filter.mp hx).2)
  let h := fun x => if x < b then f x else a
  have hb : h b = a := if_neg (lt_irrefl _)
  have hf (x) (xb : x < b) : h x = f x := if_pos xb
  have bound (x) (hx : x ∈ F) : h x < b := by
    rcases (le_of_lt_succ (low x hx)).lt_or_eq with xb | rfl
    · rw [hf x xb]
      exact (bnd _ (mem _ hx xb)).trans ab
    · exact hb.trans_lt ab
  refine ⟨h,?_,fun x hx xa => (hf x (xa.trans ab)).trans (fix _ (mem _ hx (xa.trans ab)) xa),
    fun _ => hb,bound,?_⟩
  · intro x hx y hy xy
    have xb := xy.trans_le (le_of_lt_succ (low _ hy))
    rw [hf x xb]
    rcases (le_of_lt_succ (low _ hy)).lt_or_eq with yb | rfl
    · rw [hf _ yb]
      exact inc _ (mem _ hx xb) _ (mem _ hy yb) xy
    · rw [hb]
      exact bnd _ (mem _ hx xb)
  · intro x hx y hy t ht p
    obtain ⟨xy,yt,_⟩ := (unfold_T ..).mp p.2
    have yb := yt.trans_le (le_of_lt_succ (low _ ht))
    have xb := xy.trans yb
    refine ⟨(bound _ ht).trans (lt_succ _),?_⟩
    rw [hf x xb,hf y yb]
    rcases (le_of_lt_succ (low _ ht)).lt_or_eq with tb | rfl
    · rw [hf _ tb]
      exact keep _ (mem _ hx xb) _ (mem _ hy yb) _ (mem _ ht tb) p.2
    · rw [hb]
      exact pair _ (mem _ hx xb) _ (mem _ hy yb) p.2

theorem mark_of_clear (an : a < n) (nb : n ≤ b) (cl : Clear n b) (e : T a b c) :
    Mark a n := by
  apply (mark_iff an).mpr
  intro F low
  obtain ⟨h,bd,fix,inc,keep,pair⟩ := toCut e F (fun x hx => (low x hx).trans_le nb)
  exact ⟨h,bd,fix,inc,keep,fun x hx y hy p => pair _ hx _ hy (cl (low y hy) p)⟩

theorem Lasts.mark (l : Lasts b z) (kb : k < b) (bu : b ≤ u) (uz : u < z)
    (e : T k u v) : Mark k b :=
  mark_of_clear kb bu (l.clear bu uz) e

theorem Often.succ_lt (o : Often b) (kb : k < b) : succ k < b := by
  obtain ⟨_,nb,kn,_⟩ := o.above kb
  exact (succ_le_iff.mpr kn).trans_lt nb

/-- Marks are closed under limits in the middle coordinate, regardless of
whether the limit is a clear cut. -/
theorem mark_of_cofinal (ak : a < k)
    (cof : ∀ p < k, ∃ r < k, p < r ∧ Mark a r) : Mark a k := by
  classical
  apply (mark_iff ak).mpr
  intro F low
  let G := insert a F
  have ne : G.Nonempty := ⟨a,Finset.mem_insert_self _ _⟩
  have small : G.max' ne < k := by
    rcases Finset.mem_insert.mp (G.max'_mem ne) with h|h
    · exact h.trans_lt ak
    · exact low _ h
  obtain ⟨r,rk,hi,e⟩ := cof _ small
  have below (x) (hx : x ∈ F) : x < r :=
    (G.le_max' x (Finset.mem_insert_of_mem hx)).trans_lt hi
  obtain ⟨h,bd,fix,inc,keep,pair⟩ := toCut e F below
  exact ⟨h,bd,fix,inc,keep,fun x hx y hy t => pair _ hx _ hy (top_down t (below y hy) rk)⟩

theorem mark_comp (e : Mark a k) (f : Mark k b) : Mark a b := by
  obtain ⟨ak,_,_⟩ := (unfold_T ..).mp e
  obtain ⟨kb,_,_⟩ := (unfold_T ..).mp f
  apply (mark_iff (ak.trans kb)).mpr
  intro F low
  obtain ⟨h,bd,fix,inc,keep,pair⟩ := toCut f F low
  have mem (x) (hx : x ∈ F) : h x ∈ F.image h := Finset.mem_image_of_mem _ hx
  obtain ⟨g,bd',fix',inc',keep',pair'⟩ := toCut e (F.image h) (by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    exact bd _ hw)
  refine ⟨g ∘ h, fun x hx => bd' _ (mem _ hx), ?_,
    fun x hx y hy xy => inc' _ (mem _ hx) _ (mem _ hy) (inc _ hx _ hy xy),
    fun x hx y hy t ht p => keep' _ (mem _ hx) _ (mem _ hy) _ (mem _ ht) (keep _ hx _ hy _ ht p),
    fun x hx y hy p => pair' _ (mem _ hx) _ (mem _ hy) (pair _ hx _ hy p)⟩
  intro x hx xa
  have eq := fix _ hx (xa.trans ak)
  exact (fix' _ (mem _ hx) (eq.trans_lt xa)).trans eq

/-- At a limit of clear cuts, any two incoming marks have a mark
between them. No stability is required at either source. -/
theorem chain (o : Often b) (ak : a < k) (ea : Mark a b) (ek : Mark k b) :
    Mark a k := by
  classical
  apply mark_of_cofinal ak
  intro p pk
  have kb := ((unfold_T ..).mp ek).1
  obtain ⟨n,nb,kn,cl⟩ := o.above kb
  have mn := mark_of_clear (ak.trans kn) nb.le cl ea
  obtain ⟨h,bd,fix,inc,keep,pair⟩ :=
    toCut ek {a,p,n,succ n} (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [ak.trans kb,pk.trans kb,nb,o.succ_lt nb])
  have ap := fix a (by simp) ak
  have pp := fix p (by simp) pk
  have pn := inc p (by simp) n (by simp) (pk.trans kn)
  rw [pp] at pn
  have m := keep a (by simp) n (by simp) (succ n) (by simp) mn
  rw [ap] at m
  exact ⟨h n,bd n (by simp),pn,mark_of_clear ((unfold_T ..).mp m).1 le_rfl
    (fun _ _ _ t => t) m⟩

theorem mark_iff_below (o : Often b) (ak : a < k) (ek : Mark k b) :
    Mark a k ↔ Mark a b :=
  ⟨fun e => mark_comp e ek, fun e => chain o ak e ek⟩

/-- Every pair of old sources aiming at any (possibly different) middle
points in the new interval is ordered by marks already in the old part. -/
theorem Lasts.chain (l : Lasts b z) (o : Often b) (ak : a < k) (kb : k < b)
    (bu : b ≤ u) (uz : u < z) (bv : b ≤ v) (vz : v < z) (e : T a u c) (f : T k v d) :
    Mark a k :=
  FirstRoof.chain o ak (l.mark (ak.trans kb) bu uz e) (l.mark kb bv vz f)

/-- A mark surviving past the next roof can have no isolated source
among the marks at b. This includes the next uncovered case of A-R1417. -/
theorem Lasts.accumulates (l : Lasts b z) (kb : k < b) (bu : b ≤ u) (uz : u < z)
    (e : T k u v) (wide : succ u < v) :
    ∀ p < k, ∃ r < k, p < r ∧ Mark r b := by
  classical
  intro p pk
  have m := l.mark kb bu uz e
  obtain ⟨ku,uv,R⟩ := (unfold_T ..).mp e
  obtain ⟨h,inc,fix,pin,_,keep⟩ := R {p,k,u,succ u} (by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [(pk.trans ku).trans uv,ku.trans uv,uv,wide])
  have hu := pin (by simp)
  have hk := (inc k (by simp) u (by simp) ku).trans_eq hu
  have ph := (fix p (by simp) pk).symm.trans_lt (inc p (by simp) k (by simp) pk)
  have t := (keep k (by simp) u (by simp) (succ u) (by simp)
    ⟨wide,top_down e (lt_succ _) wide⟩).2
  rw [hu] at t
  exact ⟨h k,hk,ph,mark_comp (mark_of_clear hk le_rfl (fun _ _ _ p => p) t) m⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
