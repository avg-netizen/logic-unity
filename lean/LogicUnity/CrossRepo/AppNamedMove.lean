import LogicUnity.CrossRepo.AppSemanticCompletion

/-! Algebraic movement on named points, as in Qi's Lemma 2.11.
No separate supply of movers, and no ordinary composition law, is
needed once the actual rows have action witnesses. -/
namespace LogicUnity.CrossRepo.AppNamedMove

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawTransientClosure
open AppMixedSuffix AppPartialCopy AppRibbonCopy

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

def Jump (E : EmbeddingAlgebra α) (u v : α) : Prop :=
  ∃ h : E.A, E.crit h = u ∧ E.act h u = v

theorem Jump.transport {u v : α} (h : Jump E u v) (f : E.A) :
    Jump E (E.act f u) (E.act f v) := by
  obtain ⟨w,hw,ha⟩ := h
  exact ⟨E.app f w,by rw [E.crit_app,hw],by rw [E.act_app,ha]⟩

theorem Jump.trans {u v w : α} (h : Jump E u v) (g : Jump E v w) : Jump E u w := by
  obtain ⟨f,fc,fa⟩ := g
  obtain ⟨e,ec,ea⟩ := h
  have uv : u<v := by
    have p := E.crit_lt e
    rwa [ec,ea] at p
  have fix : E.act f u=u := E.crit_fix f _ (fc ▸ uv)
  have r := Jump.transport (show Jump E u v from ⟨e,ec,ea⟩) f
  rwa [fix,fa] at r

theorem finite_jump {θ : ℕ → α} {u v : ℕ} (lt : u<v)
    (adj : ∀ k, u≤k → k<v → Jump E (θ k) (θ (k+1))) : Jump E (θ u) (θ v) := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases e : u=v
    · exact e ▸ adj v (by omega) (by omega)
    · exact (ih (by omega) (fun k a b => adj k a (by omega))).trans (adj v (by omega) (by omega))

theorem get_row_act {θ : ℕ → α} {P : Pat} {ws : List E.A}
    (R : Rows E θ P ws) {i : ℕ} (hi : i<P.length) :
    ∃ j : E.A, RowActs E j (P[i].1.map θ) P[i].2 := by
  have hw : i<ws.length := R.length_eq ▸ hi
  exact ⟨ws[i],R.get hi hw⟩

theorem named_adjacent {P : Pat} {θ : ℕ → α} {ws : List E.A}
    (v : Valid P) (R : Rows E θ P ws) : ∀ k≤P.length, Jump E (θ k) (θ (k+1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hsmall : k<2
    · have hz := v.base_len
      have e := v.starts.getElem (i := 0) (show 0<base.length by decide)
      obtain ⟨g,hg⟩ := get_row_act R (i:=0) (by omega)
      have eq : P[0]'(by omega) = ([0,1,2],1) := e.symm
      have hg : RowActs E g [θ 0,θ 1,θ 2] 1 := by simpa only [eq,List.map_cons,List.map_nil] using hg
      have h0 : E.crit g = θ 0 := hg.1.2
      have h1 : E.act g (θ 0) = θ 1 := hg.2 0 (by simp)
      have h2 : E.act g (θ 1) = θ 2 := hg.2 1 (by simp)
      interval_cases k
      · exact ⟨g,h0,h1⟩
      · have a := Jump.transport (show Jump E (θ 0) (θ 1) from ⟨g,h0,h1⟩) g
        rwa [h1,h2] at a
    · have idx : k-1<P.length := by omega
      let r := P[k-1]
      have row : RowAt k r := by simpa only [show k-1+1=k by omega] using v.rows (k-1) idx
      obtain ⟨j,act⟩ := get_row_act R idx
      have hfit := row.step_fits
      have hpos := row.step_pos
      let a := fromEnd r.1 (r.2+2)
      let b := fromEnd r.1 (r.2+1)
      have ab : a<b := by
        let p := r.1.length-(r.2+2)
        let q := r.1.length-(r.2+1)
        have hp : p<r.1.length := by dsimp [p]; omega
        have hq : q<r.1.length := by dsimp [q]; omega
        have pq : p<q := by dsimp [p,q]; omega
        dsimp [a,b,fromEnd]
        rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
        exact List.pairwise_iff_getElem.mp row.increasing _ _ hp hq pq
      have bk : b≤k :=
        (fromEnd_antitone row.increasing (show 0<2 by decide) (show 2≤r.2+1 by omega)
          (by omega)).trans row.own.le
      have e := (finite_jump ab (fun x _ h => ih x (h.trans_le bk) (by omega))).transport j
      have ea := (cut_image act hfit).trans (congrArg θ row.own)
      have eb := (ceiling_image act hfit).trans (congrArg θ row.next)
      rwa [ea,eb] at e

theorem named_jump {P : Pat} {θ : ℕ → α} {ws : List E.A}
    (v : Valid P) (R : Rows E θ P ws) {a b : ℕ} (ab : a<b) (bd : b≤P.length+1) :
    Jump E (θ a) (θ b) :=
  finite_jump ab (fun k _ hi => named_adjacent v R k (by omega))

/-- Raise only the *last* endpoint of a nonempty lining along the
adjacent mover at that endpoint. Older witnesses and length remain. -/
theorem extend_lining_end {m : ℕ} {c a u v : α} (pos : 0<m)
    (L : LinedC E c m a u) (jump : Jump E u v) : LinedC E c m a v := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨z,prev,w,crit,first,last⟩ := L
    obtain ⟨k,hc,ha⟩ := jump
    have cz := LinedC.lt E prev
    have zu : z<u := by
      have h := E.act_strictMono w cz
      rwa [first,last] at h
    have fixc : E.act k c=c := E.crit_fix k _ (hc ▸ cz.trans zu)
    have fixz : E.act k z=z := E.crit_fix k _ (hc ▸ zu)
    refine ⟨z,prev,E.app k w,by rw [E.crit_app,crit,fixc],?_,?_⟩
    · calc
        E.act (E.app k w) c = E.act (E.app k w) (E.act k c) := by rw [fixc]
        _ = z := by rw [E.act_app,first,fixz]
    · calc
        E.act (E.app k w) z = E.act (E.app k w) (E.act k z) := by rw [fixz]
        _ = v := by rw [E.act_app,last,ha]

/-- The synthetic top row needed after a successor-copy seam: keep
θ₀ and θ₁ and make the successor image of θ₁ the later name. -/
theorem rebase_first_row {P : Pat} {θ : ℕ → α} {ws : List E.A}
    (v : Valid P) (R : Rows E θ P ws) (mono : StrictMono θ)
    {j : ℕ} (j2 : 2≤j) (hi : j≤P.length+1) :
    ∃ w : E.A, RowActs E w [θ 0,θ 1,θ j] 1 := by
  have hz := v.base_len
  have e := v.starts.getElem (i := 0) (show 0<base.length by decide)
  obtain ⟨g,hg⟩ := get_row_act R (i:=0) (by omega)
  have eq : P[0]'(by omega) = ([0,1,2],1) := e.symm
  have hg' : RowActs E g [θ 0,θ 1,θ 2] 1 := by simpa only [eq,List.map_cons,List.map_nil] using hg
  rcases j2.eq_or_lt with rfl | j2
  · exact ⟨g,hg'⟩
  · obtain ⟨k,hc,ha⟩ := named_jump v R j2 hi
    have z := rowActs_app E hg' k
    have f0 : E.act k (θ 0)=θ 0 := E.crit_fix k _ (hc ▸ mono (by decide))
    have f1 : E.act k (θ 1)=θ 1 := E.crit_fix k _ (hc ▸ mono (by decide))
    exact ⟨E.app k g,by simpa only [List.map_cons,List.map_nil,f0,f1,ha] using z⟩

end LogicUnity.CrossRepo.AppNamedMove

#print axioms LogicUnity.CrossRepo.AppNamedMove.named_jump
#print axioms LogicUnity.CrossRepo.AppNamedMove.extend_lining_end
#print axioms LogicUnity.CrossRepo.AppNamedMove.rebase_first_row
