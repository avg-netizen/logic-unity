import LogicUnity.CrossRepo.RawLiteralReach

/-! Valid ordered addresses make partial ap strictly
order-preserving on its actual domain. This is independent
of whether the resulting pattern has a raw rank. -/
namespace LogicUnity.CrossRepo.RawOrderedCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw

def Increasing (t : Row) : Prop := t.Pairwise (·<·)

theorem head_getD (t : Row) : t.headD 0=t.getD 0 0 := by cases t <;> rfl

theorem apEntry_strict {t : Row} {l x y a b : ℕ} (ord : Increasing t)
    (pos : 0<l) (span : l+2≤t.length) (xy : x<y)
    (hx : apEntry t l x=some a) (hy : apEntry t l y=some b) : a<b := by
  let H := t.headD 0
  let A := fromEnd t (l+2)
  let B := fromEnd t (l+1)
  let K := fromEnd t 2
  let j := t.length-(l+2)
  let k := t.length-2
  have nz : 0<t.length := by omega
  have jt : j<t.length := by dsimp [j]; omega
  have kt : k<t.length := by dsimp [k]; omega
  have jK : j≤k := by dsimp [j,k]; omega
  have eH : H=t[0]'nz := by dsimp only [H]; rw [head_getD,List.getD_eq_getElem _ _ nz]
  have eA : A=t[j]'jt := by dsimp only [A]; rw [fromEnd,List.getD_eq_getElem _ _ jt]
  have eK : K=t[k]'kt := by dsimp only [K]; rw [fromEnd,List.getD_eq_getElem _ _ kt]
  have earlier (i j : ℕ) (hi : i<t.length) (hj : j<t.length) (ij : i<j) :
      t[i]'hi<t[j]'hj := List.pairwise_iff_getElem.mp ord i j hi hj ij
  have mono (i j : ℕ) (hi : i<t.length) (hj : j<t.length) (ij : i≤j) :
      t[i]'hi≤t[j]'hj := by
    rcases eq_or_lt_of_le ij with e|h
    · subst j; exact le_rfl
    · exact (earlier i j hi hj h).le
  have AK : A≤K := by rw [eA,eK]; exact mono j k jt kt jK
  have HK : H≤K := by rw [eH,eK]; exact mono 0 k nz kt (Nat.zero_le _)
  have named_idx (u : ℕ) (mem : u∈t) (before : u<A) : t.idxOf u<j := by
    have it : t.idxOf u<t.length := List.idxOf_lt_length_iff.mpr mem
    have eu : t[t.idxOf u]'it=u := List.getElem_idxOf it
    by_contra! h
    have le := mono j (t.idxOf u) jt it h
    rw [eu,←eA] at le
    omega
  have named_dst (u : ℕ) (mem : u∈t) (before : u<A) :
      H<t.getD (t.idxOf u+l) 0 ∧ t.getD (t.idxOf u+l) 0<K := by
    have il := named_idx u mem before
    have kl : t.idxOf u+l<k := by dsimp [j,k] at *; omega
    have it := kl.trans kt
    have ip : 0<t.idxOf u+l := by omega
    rw [List.getD_eq_getElem _ _ it,eH,eK]
    exact ⟨earlier 0 _ nz it ip,earlier _ k it kt kl⟩
  have named_order (u v : ℕ) (um : u∈t) (vm : v∈t) (up : u<A) (vp : v<A) (lt : u<v) :
      t.getD (t.idxOf u+l) 0<t.getD (t.idxOf v+l) 0 := by
    have ui : t.idxOf u<t.length := List.idxOf_lt_length_iff.mpr um
    have vi : t.idxOf v<t.length := List.idxOf_lt_length_iff.mpr vm
    have iu := named_idx u um up
    have iv := named_idx v vm vp
    have uhit : t[t.idxOf u]'ui=u := List.getElem_idxOf ui
    have vhit : t[t.idxOf v]'vi=v := List.getElem_idxOf vi
    have order : t.idxOf u<t.idxOf v := by
      by_contra! bad
      have z := mono (t.idxOf v) (t.idxOf u) vi ui bad
      rw [uhit,vhit] at z
      omega
    have ul : t.idxOf u+l<t.length := by dsimp [j] at iu; omega
    have vl : t.idxOf v+l<t.length := by dsimp [j] at iv; omega
    rw [List.getD_eq_getElem _ _ ul,List.getD_eq_getElem _ _ vl]
    exact earlier _ _ ul vl (by omega)
  have dispatch (z w : ℕ) (someAt : apEntry t l z=some w) :
      (z<H ∧ w=z) ∨ (H≤z ∧ z<A ∧ z∈t ∧ w=t.getD (t.idxOf z+l) 0) ∨
        (H≤z ∧ A≤z ∧ w=K+z-A) := by
    change (if B<z then none else if z<H then some z else if z<A then
      (if z∈t then some (t.getD (t.idxOf z+l) 0) else none) else some (K+z-A))=some w at someAt
    by_cases high : B<z
    · rw [if_pos high] at someAt
      cases someAt
    rw [if_neg high] at someAt
    by_cases h : z<H
    · rw [if_pos h] at someAt
      exact Or.inl ⟨h,(Option.some.inj someAt).symm⟩
    rw [if_neg h] at someAt
    by_cases pre : z<A
    · rw [if_pos pre] at someAt
      by_cases mem : z∈t
      · rw [if_pos mem] at someAt
        exact Or.inr (Or.inl ⟨by omega,pre,mem,(Option.some.inj someAt).symm⟩)
      · rw [if_neg mem] at someAt
        cases someAt
    · rw [if_neg pre] at someAt
      exact Or.inr (Or.inr ⟨by omega,by omega,(Option.some.inj someAt).symm⟩)
  rcases dispatch x a hx with ida|na|fa
  · rcases dispatch y b hy with idb|nb|fb
    · omega
    · have step := named_dst y nb.2.2.1 nb.2.1
      omega
    · omega
  · rcases dispatch y b hy with idb|nb|fb
    · omega
    · rw [na.2.2.2,nb.2.2.2]
      exact named_order x y na.2.2.1 nb.2.2.1 na.2.1 nb.2.1 xy
    · have step := named_dst x na.2.2.1 na.2.1
      omega
  · rcases dispatch y b hy with idb|nb|fb <;> omega

private theorem partial_members {α β : Type} (f : α→Option β) {s : List α} {r : List β}
    (h : optMap f s=some r) : ∀ y∈r,∃ x∈s,f x=some y := by
  induction s generalizing r with
  | nil =>
    injection h with eq
    subst r
    simp
  | cons x s ih =>
    cases hf : f x with
    | none => simp [optMap,hf] at h
    | some y =>
      cases hs : optMap f s with
      | none => simp [optMap,hf,hs] at h
      | some t =>
        have e : y::t=r := Option.some.inj (by simpa [optMap,hf,hs] using h)
        subst r
        intro z hz
        rcases List.mem_cons.mp hz with rfl|later
        · exact ⟨x,List.mem_cons_self ..,hf⟩
        · obtain ⟨w,hw,he⟩ := ih hs z later
          exact ⟨w,List.mem_cons_of_mem _ hw,he⟩

theorem partial_ordered (f : ℕ→Option ℕ) {s r : Row} (h : optMap f s=some r)
    (ord : Increasing s)
    (effect : ∀ x y a b,x<y→f x=some a→f y=some b→a<b) : Increasing r := by
  induction s generalizing r with
  | nil =>
    injection h with eq
    subst r
    exact List.Pairwise.nil
  | cons x s ih =>
    cases fx : f x with
    | none => simp [optMap,fx] at h
    | some a =>
      cases fs : optMap f s with
      | none => simp [optMap,fx,fs] at h
      | some t =>
        have e : a::t=r := Option.some.inj (by simpa [optMap,fx,fs] using h)
        subst r
        constructor
        · intro b hb
          obtain ⟨y,hy,fy⟩ := partial_members f fs b hb
          exact effect x y a b ((List.pairwise_cons.mp ord).1 y hy) fx fy
        · exact ih fs (List.pairwise_cons.mp ord).2

theorem ap_ordered {t s r : Row} {l : ℕ} (tag : Increasing t) (source : Increasing s)
    (pos : 0<l) (span : l+2≤t.length) (h : ap s t l=some r) : Increasing r := by
  unfold ap at h
  split at h
  · contradiction
  · exact partial_ordered _ h source (fun _ _ _ _ xy hx hy=>apEntry_strict tag pos span xy hx hy)

end LogicUnity.CrossRepo.RawOrderedCopy

#print axioms LogicUnity.CrossRepo.RawOrderedCopy.ap_ordered
