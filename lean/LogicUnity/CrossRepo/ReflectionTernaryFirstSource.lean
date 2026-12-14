import LogicUnity.CrossRepo.ReflectionCleanTwoLeafZFC
import LogicUnity.CrossRepo.ReflectionPortFusion

/-! An exact joint sampling test for making a regular port middle
itself a source at its first possible successor roof. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Any active source pushes its incoming edges at the next row's
middle down to a common predecessor, above all protected points. -/
theorem source_samples {a b c : Ω} (src : T a b c) (F : Finset Ω) (low : ∀ x ∈ F, x < a) :
    ∃ w, w < a ∧ (∀ x ∈ F, x < w) ∧ ∀ x ∈ F, T x a b → T x w a := by
  classical
  obtain ⟨ab,bc,reflect⟩ := (unfold_T ..).mp src
  let G := insert a (insert b F)
  have incl (x : Ω) (hx : x ∈ F) : x ∈ G := by simp [G,hx]
  have aa : a ∈ G := by simp [G]
  have bb : b ∈ G := by simp [G]
  obtain ⟨f,inc,fix,pin,_,keep⟩ := reflect G (by
    intro x hx
    simp only [G,Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ab.trans bc
    · exact bc
    · exact (low _ hx).trans (ab.trans bc))
  refine ⟨f a,by simpa only [pin bb] using inc a aa b bb ab,?_,?_⟩
  · intro x hx
    simpa only [fix x (incl x hx) (low x hx)] using inc x (incl x hx) a aa (low x hx)
  · intro x hx edge
    have h := (keep x (incl x hx) a aa b bb ⟨bc,edge⟩).2
    simpa only [fix x (incl x hx) (low x hx),pin bb] using h

/-- The cutoff at a says that any pair surviving to a can use every
later top. We use it only for pairs strictly below a. -/
def StableRoof (a : Ω) : Prop :=
  ∀ {x y}, x < y → y < a → T x y a → ∀ t > y, T x y t

/-- Move one local head into a fresh position while preserving all the
incoming one-successor tests on the protected finite set. -/
def JointSample (a b : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < a) →
    ∃ w, w < a ∧ (∀ x ∈ F, x < w) ∧ ∀ x ∈ F, T x a b → T x w a

/-- At two isolated successive points the new source test is exactly
joint sampling of its incoming marks. No global overlap map is asked for. -/
theorem first_source_iff_joint {a b c : Ω} (ab : a < b) (bc : b < c)
    (next : ∀ x < c, x < a ∨ x = a ∨ x = b) (stable : StableRoof a) :
    T a b c ↔ JointSample a b := by
  classical
  refine ⟨source_samples,?_⟩
  intro sample
  apply (unfold_T ..).2
  refine ⟨ab,bc,?_⟩
  intro F cut
  let K := F.filter (· < a)
  have inK (x : Ω) (hx : x ∈ F) (xa : x < a) : x ∈ K := Finset.mem_filter.mpr ⟨hx,xa⟩
  obtain ⟨w,wa,greater,sampled⟩ := sample K (fun x hx => (Finset.mem_filter.mp hx).2)
  let h (x : Ω) := if x < a then x else if x = a then w else a
  have fix (x : Ω) (xa : x < a) : h x = x := if_pos xa
  have ha : h a = w := by simp [h]
  have hb : h b = a := by simp [h,not_lt_of_ge ab.le,ab.ne']
  have cls (x : Ω) (hx : x ∈ F) := next x (cut x hx)
  refine ⟨h,?_,fun x _ xa => fix x xa,fun _ => hb,?_,?_⟩
  · intro x hx y hy xy
    rcases cls x hx with xl | rfl | rfl
    · rcases cls y hy with yl | rfl | rfl
      · rwa [fix _ xl,fix _ yl]
      · rw [fix _ xl,ha]
        exact greater _ (inK _ hx xl)
      · rwa [fix _ xl,hb]
    · rcases cls y hy with yl | rfl | rfl
      · exact (lt_asymm xy yl).elim
      · exact (lt_irrefl _ xy).elim
      · simpa only [ha,hb] using wa
    · rcases cls y hy with yl | rfl | rfl
      · exact (lt_asymm ab (xy.trans yl)).elim
      · exact (lt_asymm ab xy).elim
      · exact (lt_irrefl _ xy).elim
  · intro x hx
    rcases cls x hx with xa | rfl | rfl
    · rw [fix _ xa]
      exact xa.trans ab
    · rw [ha]
      exact wa.trans ab
    · simpa only [hb] using ab
  · intro x hx y hy z hz edge
    have orders := (unfold_T ..).mp edge.2
    have xy := orders.1
    have yz := orders.2.1
    rcases cls z hz with za | rfl | rfl
    · have ya := yz.trans za
      have xa := xy.trans ya
      simpa only [fix x xa,fix y ya,fix z za] using edge
    · have xa := xy.trans yz
      rw [fix x xa,fix y yz,ha]
      have yw := greater y (inK y hy yz)
      exact ⟨wa.trans (ab.trans bc),stable xy yz edge.2 w yw⟩
    · rw [hb]
      rcases cls y hy with ya | rfl | rfl
      · rw [fix _ ya,fix _ (xy.trans ya)]
        exact ⟨ab.trans bc,top_down edge.2 ya ab⟩
      · rw [fix _ xy,ha]
        exact ⟨ab.trans bc,sampled x (inK x hx xy) edge.2⟩
      · exact (lt_irrefl _ yz).elim

open Cardinal Ordinal Set

private abbrev Pt (κ : Ordinal.{0}) := ↥(Set.Iio κ)

/-- At any uncountable initial ordinal the previously proved
successor-cardinal cutoff makes every incoming test global. -/
theorem stable_of_uncountable_initial {κ : Ordinal.{0}} {a : Pt κ}
    {d : Cardinal.{0}} (unc : ℵ₀ < d) (da : d.ord = a.val) : StableRoof a := by
  intro x y xy ya fact
  have ycard : y.val.card < d := Cardinal.lt_ord.mp (by rwa [da])
  have hi : Order.succ (max ℵ₀ y.val.card) ≤ d :=
    Order.succ_le_of_lt (max_lt unc ycard)
  have cut := Cardinal.ord_le_ord.mpr hi
  rw [da] at cut
  exact (CleanTwoLeafZFC.port_test_at_cardinal_cut xy cut).mp fact

/-- An arbitrary true row with an uncountable initial ordinal as
its source produces genuine earlier global port extensions, jointly. -/
theorem earlier_global_ports_of_initial_source {κ : Ordinal.{0}} {a b c : Pt κ}
    {d : Cardinal.{0}} (unc : ℵ₀ < d) (da : d.ord = a.val) (src : T a b c)
    (F : Finset (Pt κ)) (low : ∀ x ∈ F, x < a) :
    ∃ w, w < a ∧ (∀ x ∈ F, x < w) ∧
      ∀ x ∈ F, T x a b → LongPair x w := by
  obtain ⟨w,wa,greater,h⟩ := source_samples src F low
  exact ⟨w,wa,greater,fun x hx mark => ⟨greater x hx,
    stable_of_uncountable_initial unc da (greater x hx) wa (h x hx mark)⟩⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.first_source_iff_joint
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.earlier_global_ports_of_initial_source
