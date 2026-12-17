import LogicUnity.CrossRepo.RoadmapTriples

/-! The earlier starts at one middle impose a single bound on the images of a response. Lean by Astra (6.3 high), 2026-12-17. -/
namespace LogicUnity.CrossRepo.TriplesProtected
open ReflectionCertificates.RecursiveTriples RoadmapTriples

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e q : Ω}

/-- Permissible image roofs above a for the fixed starts at b. -/
def Safe (a b c v : Ω) : Prop := ∀ x, x < a → T x b c → T x a v

/-- One auxiliary point suffices for every image roof, including when the
set of relevant starts is empty (then use a as a dummy). -/
theorem control (a b c : Ω) :
    ∃ p, ∀ v, a < v → v < b → (p < a → T p b c → T p a v) → Safe a b c v := by
  classical
  by_cases h : ∃ v, a < v ∧ v < b ∧ ¬ Safe a b c v
  · obtain ⟨w,⟨aw,_,no⟩,minw⟩ :=
      wellFounded_lt.has_min {v | a < v ∧ v < b ∧ ¬ Safe a b c v} h
    unfold Safe at no
    push Not at no
    obtain ⟨p,pa,pc,np⟩ := no
    refine ⟨p,fun v av vb pv => ?_⟩
    by_contra nv
    rcases (not_lt.mp (minw v ⟨av,vb,nv⟩)).eq_or_lt with rfl|l
    · exact np (pv pa pc)
    · exact np (top_down (pv pa pc) aw l)
  · exact ⟨a,fun v av vb _ => by_contra fun n => h ⟨v,av,vb,n⟩⟩

/-- No query about T(x,b,z) at z ≥ c occurs in the preservation clause.
The separate image condition uses only Safe at c and the moved start. -/
def Fits (a b c d : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < d) → a ∈ F → b ∈ F → c ∈ F →
    ∃ h : Ω → Ω,
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, x < a → h x = x) ∧ h b = a ∧
      (∀ x ∈ F, h x < b) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, (y ≠ b ∨ z < c) →
        T x y z → T (h x) (h y) (h z)) ∧
      ∀ z ∈ F, c ≤ z → Safe a b c (h z) ∧ T (h a) a (h z)

theorem fits_iff (bc : b < c) (cd : c < d) (de : d ≤ e) (anchor : T a c e)
    (guard : T a q b) (cut : ¬ T a q c) : T a b d ↔ Fits a b c d := by
  classical
  have ab := ((unfold_T ..).mp guard).1.trans ((unfold_T ..).mp guard).2.1
  constructor
  · intro row F low ia ib _
    obtain ⟨p,ctrl⟩ := control a b c
    let G := if p < a then insert p F else F
    have sub (x) (hx : x ∈ F) : x ∈ G := by
      unfold G
      split
      · exact Finset.mem_insert_of_mem hx
      · exact hx
    obtain ⟨h,m,f,pin,bd,k⟩ := ((unfold_T ..).mp row).2.2 G (by
      intro z hz
      unfold G at hz
      split at hz
      · rcases Finset.mem_insert.mp hz with rfl|hz
        · exact lt_trans (by assumption : z < a) (ab.trans (bc.trans cd))
        · exact low z hz
      · exact low z hz)
    have hb := pin (sub b ib)
    refine ⟨h,fun i hi j hj => m _ (sub _ hi) _ (sub _ hj),fun i hi => f _ (sub _ hi),
      hb,fun i hi => bd _ (sub _ hi),?_,?_⟩
    · exact fun i hi j hj z hz _ old =>
        (k _ (sub _ hi) _ (sub _ hj) _ (sub _ hz) ⟨low z hz,old⟩).2
    intro z hz cz
    have bz := bc.trans_le cz
    have az : a < h z := hb ▸ m _ (sub _ ib) _ (sub _ hz) bz
    have transfer (x) (hx : x ∈ G) (xt : T x b z) : T (h x) a (h z) := by
      simpa only [hb] using (k _ hx _ (sub _ ib) _ (sub _ hz) ⟨low z hz,xt⟩).2
    refine ⟨ctrl _ az (bd _ (sub _ hz)) ?_,transfer a (sub _ ia) (top_down row bz (low z hz))⟩
    intro pa pc
    have ip : p ∈ G := by simp [G,pa]
    have tz := top_down (incoming anchor pa pc) bz ((low z hz).trans_le de)
    simpa only [f p ip pa] using transfer p ip tz
  · intro fits
    refine (unfold_T ..).mpr ⟨ab,bc.trans cd,fun F low => ?_⟩
    let G := insert a (insert b (insert c F))
    have sub (x) (hx : x ∈ F) : x ∈ G := by simp [G,hx]
    obtain ⟨h,m,f,pin,bd,k,s⟩ := fits G (by
      intro z hz
      simp only [G,Finset.mem_insert] at hz
      rcases hz with rfl|rfl|rfl|hz
      exacts [ab.trans (bc.trans cd),bc.trans cd,cd,low z hz])
      (by simp [G]) (by simp [G]) (by simp [G])
    refine ⟨h,fun i hi j hj => m _ (sub _ hi) _ (sub _ hj),fun i hi => f _ (sub _ hi),
      fun _ => pin,fun i hi => bd _ (sub _ hi),?_⟩
    intro x hx y hy z hz old
    refine ⟨(bd _ (sub _ hz)).trans (bc.trans cd),?_⟩
    by_cases before : y ≠ b ∨ z < c
    · exact k _ (sub _ hx) _ (sub _ hy) _ (sub _ hz) before old.2
    push Not at before
    obtain ⟨rfl,cz⟩ := before
    have xc : T x y c := by
      rcases cz.eq_or_lt with rfl|l
      · exact old.2
      · exact top_down old.2 bc l
    rw [pin]
    rcases lt_trichotomy x a with xa|rfl|ax
    · rw [f x (sub _ hx) xa]
      exact (s _ (sub _ hz) cz).1 x xa xc
    · exact (s _ (sub _ hz) cz).2
    · exact (cut (incoming xc ax guard)).elim

end LogicUnity.CrossRepo.TriplesProtected
#print axioms LogicUnity.CrossRepo.TriplesProtected.control
#print axioms LogicUnity.CrossRepo.TriplesProtected.fits_iff
