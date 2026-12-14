import LogicUnity.CrossRepo.DeepRequestsEncoding

/-! Emission of a lifted list. A list captured at stack depth `a` and materialized at
depth `a+δ` is emitted, after raising its own request levels by `δ`, as the original
list was: requests to outer frames read the same frames, requests to its own inner
frames read the relocated ones. With `δ = 0` this is the statement that emission reads
only the frames a scoped list may name. -/
namespace LogicUnity.CrossRepo.DeepRequests
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)

theorem look_append_left {st : List Fr} (f : List Fr) {r : ℕ} (h : r < st.length) :
    look (st ++ f) r = look st r := by
  simp [look,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem look_append_right (st : List Fr) (f : List Fr) (r : ℕ) :
    look (st ++ f) (st.length + r) = look f r := by
  simp [look,List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem look_concat (st : List Fr) (f : Fr) : look (st ++ [f]) st.length = f := by
  simpa [look] using look_append_right st [f] 0

/-- The comparison of a stack `st` (depth of the original) with a stack `st'`. -/
structure Rel (a δ : ℕ) (A : ℕ → Prop) (st st' : List Fr) : Prop where
  am : a ≤ st.length
  len : st'.length = st.length + δ
  inA : ∀ r, A r → r < st.length
  outer : ∀ r, A r → r < a → look st' r = look st r
  inner : ∀ r, a ≤ r → r < st.length → look st' (r+δ) = look st r

namespace Rel
variable {a δ : ℕ} {A : ℕ → Prop} {st st' : List Fr}

theorem push (h : Rel a δ A st st') (f : Fr) : Rel a δ A (st ++ [f]) (st' ++ [f]) where
  am := by have := h.am; simp; omega
  len := by simp [h.len]; omega
  inA r hr := by have := h.inA r hr; simp; omega
  outer r hr hra := by
    rw [look_append_left _ (h.inA r hr),look_append_left _ (by have := h.inA r hr; rw [h.len]; omega)]
    exact h.outer r hr hra
  inner r har hr := by
    simp only [List.length_append,List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · rw [look_append_left _ hr,look_append_left _ (by rw [h.len]; omega)]
      exact h.inner r har hr
    · rw [look_concat,show st.length+δ = st'.length by rw [h.len],look_concat]

theorem top (h : Rel a δ A st st') (ha : a < st.length) :
    Rel a δ (fun r => A r ∨ r+1 = st.length) st st' where
  am := h.am
  len := h.len
  inA r hr := by rcases hr with hr | hr; exact h.inA r hr; omega
  outer r hr hra := by rcases hr with hr | hr; exact h.outer r hr hra; omega
  inner := h.inner

end Rel

theorem Term.emit_lift (t : Term z) {a δ : ℕ} {A : ℕ → Prop} {st st' : List Fr}
    (ht : t.Ok A st.length) (h : Rel a δ A st st') (hz : z = .forest ∨ z = .body → a < st.length)
    (e : Regs) (j : ℕ) : (t.lift a δ).word.emit e st' j = t.word.emit e st j := by
  induction t generalizing A st st' e j with
  | nil => rfl
  | @node z i k hi hk =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    rw [hi ht.1 h hz,hk ht.2 h (fun hz' => (under_inner z hz').elim)]
  | unit i l hi hl =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    have hl' : l.Ok A (st ++ [(⟨e.q,e.p,j+i.width⟩ : Fr)]).length := by simpa using ht.2
    rw [hi ht.1 h (by simp),hl hl' (h.push _) (fun _ => by have := h.am; simp; omega)]
  | mark l b hl hb =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    have ha := hz (.inl rfl)
    rw [hl ht.1 h hz,hb ht.2 (h.top ha) (fun _ => ha)]
  | copy b k hb hk =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    rw [hb ht.1 h hz,hk ht.2 h (by simp)]
  | @req z c i k hi hk =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    rw [hi ht.2.1 h hz,hk ht.2.2 h (by simp)]
    have hc : look st' (if c < a then c else c+δ) = look st c := by
      split
      · exact h.outer c ht.1 (by assumption)
      · exact h.inner c (by omega) (h.inA c ht.1)
    rw [hc]
    rfl
  | om i hi =>
    simp only [lift,word,FWord.join,FWord.headed,Head.row,Head.push,word_size,width_lift]
    rw [hi ht h hz]
    rfl
  | kf => rfl

/-- Emission of a scoped list reads only the frames it may name. -/
theorem Term.emit_congr (t : Term z) (hz : z = .items) {A : ℕ → Prop} {st st' : List Fr}
    (ht : t.Ok A st.length) (hA : ∀ r, A r → r < st.length) (hlen : st'.length = st.length)
    (hag : ∀ r, A r → look st' r = look st r) (e : Regs) (j : ℕ) :
    t.word.emit e st' j = t.word.emit e st j := by
  have h : Rel st.length 0 A st st' :=
    ⟨le_rfl,by simp [hlen],hA,fun r hr _ => hag r hr,fun r h1 h2 => by omega⟩
  have := t.emit_lift ht h (fun h' => by subst hz; rcases h' with h' | h' <;> cases h') e j
  simpa using this

end LogicUnity.CrossRepo.DeepRequests

#print axioms LogicUnity.CrossRepo.DeepRequests.Term.emit_lift
