import LogicUnity.CrossRepo.StackCore
import LogicUnity.CrossRepo.StackTerminal

/-! A finite forcing sample for a family of paths through the last
depth drop and the rank-preserving M move to closed rows. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows} {n d D : ℕ}

namespace DepthStack

private theorem closed_forced_nonempty (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (s : DepthStack 0 D) (es : List ℕ) (hne : es ≠ []) (x : ℕ) :
    ForcedMinimum R n (s.closedTarget es x) (s.closedValue es x) := by
  by_cases h : s.context.floor = 0
  · rw [s.closedTarget_of_floor_zero es x h, s.closedValue_of_floor_zero es x h]
    exact closed_mixed_forced hR hn D es x
  have cp := LogicUnity.Lanes.OpusA.shapeOrd_pos es hne
  have count : (1:O) ≤ (s.bareCount:O) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun z => h (s.bareCount_eq_zero.mp z))
  have lo : (1:O) < shapeOrd es + (s.bareCount:O) :=
    (lt_add_one (1:O)).trans_le (add_le_add (Order.one_le_iff_pos.mpr cp) count)
  have eq : s.closedTarget es x = fun a => s.context.top (shapeOrd es) a + a*(x:O) := by
    funext a
    simp [closedTarget,h,(zero_lt_one.trans lo).ne',lo.ne']
  have gen := ((PowerTarget.power (le_refl D)).shape es).add
    (s.context.generated s.small_floor).2
  apply PowerTarget.forcedMinimum (d:=D) _ _ hR hn
    (s.closed_minimum (presents_canon _ _) es hne x)
  · rw [eq]
    exact gen.add (.finite .base x)
  · rw [eq]
    intro a ea
    have first := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (nestedPower a D)
    rw [mul_one] at first
    exact (add_le_add first (s.context.prefix_large h ea)).trans le_self_add

/-- Unused high levels may be removed even at closure. Rebasing preserves
the total shape used by the first two cases of the endpoint formula. -/
theorem closed_forced_minimum (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (s : DepthStack 0 D) (es : List ℕ) (x : ℕ) :
    ForcedMinimum R n (s.closedTarget es x) (s.closedValue es x) := by
  by_cases he : es = []
  · rcases s.rebase es with ⟨_,z,_,_⟩ | ⟨D',t,fs,ne,eq,cnt,nat,top⟩
    · have h := s.bareCount_eq_zero.mp z
      rw [s.closedTarget_of_floor_zero es x h,s.closedValue_of_floor_zero es x h]
      exact closed_mixed_forced hR hn D es x
    · obtain ⟨j,hj⟩ := nat he
      have nl : ¬ IsSuccLimit (shapeOrd es) := by
        rw [he,shapeOrd]
        exact fun l => (Ordinal.one_lt_of_isSuccLimit l).not_ge zero_le
      have nf : ¬ IsSuccLimit (shapeOrd fs) := hj.symm ▸ not_isSuccLimit_natCast j
      have T : s.closedTarget es x = t.closedTarget fs x := by
        funext a
        simp only [closedTarget,top,cnt,nl,nf,false_and,if_false]
      rw [T,closedValue,eq]
      exact t.closed_forced_nonempty hR hn fs ne x
  exact s.closed_forced_nonempty hR hn es he x

/-- Both coordinates of the closed translation occur in the signed order-two core. -/
theorem ii6_closed_core (s : DepthStack 0 D) (es : List ℕ) (x : ℕ) :
    s.closedValue es x ∈ canonicalCore 2 true ∧
      s.closedTarget es x (s.closedValue es x) ∈ canonicalCore 2 true :=
  (s.closed_forced_minimum (presents_canon (· ≤ 2) true) (by decide) es x).core

/-- Every finite tail falls strictly below the parent, and the positive
fundamental indices exhaust that bound, even for the empty forest. -/
theorem closed_family (s : DepthStack 0 D) (es : List ℕ) :
    (∀ x, s.closedValue es x < s.value es) ∧
    (⨆ m : ℕ, s.closedValue es (2^(m+1)-1)) = s.value es ∧
    s.value es < smallVeblenOrdinal := by
  have P := s.valid (presents_canon (· ≤ 1) true) le_rfl es
  exact ⟨fun x=>s.terminal_lt es x P.2.1.1.1,s.terminal_sup es P.1,s.value_lt_smallVeblen es⟩

noncomputable def translateClosed (s : DepthStack 0 D) (es : List ℕ) (x : ℕ) :
    MixedTranslation := ⟨s.closedPattern es x,s.closedValue es x,s.closedTarget es x⟩

end DepthStack

namespace MixedTranslation

/-- The last index takes a depth-one marker to a depth-zero child.
The child and its M image have the same rank and endpoint. -/
def ClosedRun (R : Rows) (S : Finset O) (p : MixedTranslation) (w : List ℕ) : Prop :=
  ∃ (v : List ℕ) (m D : ℕ) (s : DepthStack 0 D) (es : List ℕ) (q child : Pat),
    let t := s.translate es
    let u := s.translateClosed es (2^m-1)
    w = v ++ [m] ∧ Path R S t p v ∧
    Raw.case t.rows = .M ∧ Raw.M t.rows = some q ∧ Raw.case q = .limit ∧
    HasRankRaw q t.value ∧ Raw.E q m = some child ∧ HasRankRaw child u.value ∧
    u.value < t.value ∧ Raw.case child = .M ∧ Raw.M child = some u.rows ∧
    OnSample R S u

theorem ClosedRun.mono {S T : Finset O} {p : MixedTranslation} {w : List ℕ}
    (r : ClosedRun R S p w) (h : S ⊆ T) : ClosedRun R T p w := by
  obtain ⟨v,m,D,s,es,q,child,hv,path,c,mv,lim,rq,step,rc,dec,mc,close,H⟩ := r
  exact ⟨v,m,D,s,es,q,child,hv,path.mono h,c,mv,lim,rq,step,rc,dec,mc,close,
    H.1,H.2.1,h H.2.2.1,h H.2.2.2⟩

end MixedTranslation

private theorem closed_single_run (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) (es : List ℕ) (e : ℕ) (w : List ℕ) (hw : w.length = d+e+1) :
    ∃ S : Finset O, Forces R n S ∧ MixedTranslation.ClosedRun R S (translateOpen d (es ++ [e])) w := by
  have ne : w ≠ [] := by intro h; simp [h] at hw
  let v := w.dropLast
  let m := w.getLast ne
  have len : v.length = d + e := by simp [v,hw]
  obtain ⟨S,last,F,path,L⟩ := open_single_run hR hn d es e v len.le
  obtain ⟨D,s,fs,rfl⟩ := L len
  let q := atUnit .nil .nil (.mark (s.forest fs) (.node (bare 0) .nil))
  obtain ⟨c,mv,lim,step,mc,close,rc⟩ := s.terminal_fundamental fs m
  have P := s.valid hR hn fs
  have rq : HasRankRaw q.rows (s.translate fs).value :=
    (hasRankRaw_unique (.trans c mv q.rank) P.1) ▸ q.rank
  have U : (s.translateClosed fs (2^m-1)).Valid R n :=
    ⟨s.closed_rank fs _,s.closed_forced_minimum hR hn fs _⟩
  obtain ⟨T,G,H⟩ := U.sample
  exact ⟨S∪T,forces_union F G,v,m,D,s,fs,q.rows,_,(List.dropLast_append_getLast ne).symm,
    path.mono (fun _ h=>Finset.mem_union_left _ h),c,mv,lim,rq,step,rc,
    (s.closed_family fs).1 _,mc,close,H.1,H.2.1,
    Finset.mem_union_right _ H.2.2.1,Finset.mem_union_right _ H.2.2.2⟩

/-- One sample covers every requested prefix and complete word. Exactly
at length d+e+1 the final E and closing M reach a certified closed row. -/
theorem translate_full_paths (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) (es : List ℕ) (e : ℕ) (W : Finset (List ℕ))
    (hw : ∀ w ∈ W, w.length ≤ d+e+1) :
    let p := translateOpen d (es ++ [e])
    ∃ S : Finset O, Forces R n S ∧ p.OnSample R S ∧ ∀ w ∈ W,
      if w.length = d+e+1 then MixedTranslation.ClosedRun R S p w else MixedTranslation.Run R S p w := by
  dsimp only
  induction W using Finset.induction_on with
  | empty =>
    obtain ⟨S,F,H⟩ := (translate_open_step hR hn d es e).1.sample
    exact ⟨S,F,H,by simp⟩
  | @insert w W _ ih =>
    obtain ⟨S,F,H,U⟩ := ih (fun v hv=>hw v (Finset.mem_insert_of_mem hv))
    let p := translateOpen d (es ++ [e])
    have single : ∃ T : Finset O, Forces R n T ∧
        (if w.length = d+e+1 then MixedTranslation.ClosedRun R T p w else MixedTranslation.Run R T p w) := by
      by_cases eq : w.length = d+e+1
      · simp only [if_pos eq]
        exact closed_single_run hR hn d es e w eq
      simp only [if_neg eq]
      have le := hw w (Finset.mem_insert_self _ _)
      obtain ⟨T,_,G,V,_⟩ := open_single_run hR hn d es e w (by omega)
      exact ⟨T,G,V.run⟩
    obtain ⟨T,G,V⟩ := single
    have left : S ⊆ S∪T := fun _ h=>Finset.mem_union_left _ h
    have right : T ⊆ S∪T := fun _ h=>Finset.mem_union_right _ h
    refine ⟨S∪T,forces_union F G,⟨H.1,H.2.1,left H.2.2.1,left H.2.2.2⟩,?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · split at V <;> rename_i he <;> simp only [he,if_true,if_false] <;> exact V.mono right
    · specialize U v h
      split at U <;> rename_i he <;> simp only [he,if_true,if_false] <;> exact U.mono left

end LogicUnity.CrossRepo
