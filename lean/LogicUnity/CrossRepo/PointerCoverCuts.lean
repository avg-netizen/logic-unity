import LogicUnity.CrossRepo.RawPointerAccessible

/-!
# Covering the time order and the cuts of a pointer forest

A link to slot `a` copies the current suffix beginning at `a`.
We may place the image cut earlier than the image slot. In particular
the image of a parent need not be the parent of the image child.
A root is unconstrained. Both maps must be strictly increasing.
The two maps lift together through any positive number of raw copies.
-/

namespace LogicUnity.CrossRepo.PointerCover

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawPointerAccessible

variable {s t u v w z : Word} {f g F G : ℕ → ℕ} {a b i j k x y : ℕ}

/-- `g` sends cuts to cuts, `f` sends slots to slots. All indices are
zero-based. A positive link naming slot `a` has literal address `a+3`. -/
structure Fits (w z : Word) (g f : ℕ → ℕ) : Prop where
  cuts : StrictMono g
  slots : StrictMono f
  before : ∀ i, g i ≤ f i
  bound : ∀ i, i < w.length → f i < z.length
  hit : ∀ i a (h : i < w.length), a < i → w[i] = a+3 → z[f i]'(bound i h) = g a + 3

def Cuts (w z : Word) : Prop := ∃ g f, Fits w z g f

theorem Fits.refl (w : Word) : Fits w w id id :=
  ⟨strictMono_id,strictMono_id,fun _ => le_rfl,fun _ h => h,fun _ _ _ _ h => h⟩

theorem Fits.trans (h : Fits w z g f) (e : Fits z v G F) :
    Fits w v (G ∘ g) (F ∘ f) :=
  ⟨e.cuts.comp h.cuts,e.slots.comp h.slots,
   fun i => (e.cuts.monotone (h.before i)).trans (e.before _),
   fun i k => e.bound _ (h.bound i k),
   fun i a k u l => e.hit _ _ _ ((h.before a).trans_lt (h.slots u)) (h.hit i a k u l)⟩

theorem Cuts.refl (w : Word) : Cuts w w := ⟨_,_,Fits.refl w⟩

theorem Cuts.trans (h : Cuts w z) (e : Cuts z v) : Cuts w v := by
  obtain ⟨_,_,p⟩ := h
  obtain ⟨_,_,q⟩ := e
  exact ⟨_,_,p.trans q⟩

theorem Fits.take (h : Fits (w++[a]) z g f) :
    Fits w (z.take (f w.length)) g f := by
  have k := h.bound w.length (by simp)
  have b (i : ℕ) (hi : i < w.length) : f i < (z.take (f w.length)).length := by
    rw [List.length_take,Nat.min_eq_left k.le]
    exact h.slots hi
  refine ⟨h.cuts,h.slots,h.before,b,?_⟩
  intro i t hi ti e
  rw [List.getElem_take]
  exact h.hit _ _ (by simp;omega) ti (by rw [List.getElem_append_left hi,e])

/-- The strict-parent time-ordered embedding is the case `g = f`.
One may impose additional conditions on the images of roots. -/
def Parent (w z : Word) : Prop := ∃ f, Fits w z f f

theorem Parent.cuts : Parent w z → Cuts w z := fun ⟨_,h⟩ => ⟨_,_,h⟩

theorem parent_prefix (w t : Word) : Parent w (w ++ t) := by
  refine ⟨id,strictMono_id,strictMono_id,fun _ => le_rfl,?_,?_⟩
  · intro i hi
    simp only [id,List.length_append]
    omega
  intro i a h _ e
  simpa only [id,List.getElem_append_left h] using e

private def splice (G g : ℕ → ℕ) (a x y i : ℕ) : ℕ :=
  if i < a+x then G i else g (i-x)+y

private theorem splice_mono (p : StrictMono G) (q : StrictMono g)
    (old : ∀ i, i < a+x → G i < b+y) (lo : b ≤ g a) :
    StrictMono (splice G g a x y) := by
  intro i j ij
  unfold splice
  split_ifs with hi hj hj
  · exact p ij
  · exact lt_of_lt_of_le (old i hi)
      (Nat.add_le_add_right (lo.trans (q.monotone (show a ≤ j-x by omega))) _)
  · omega
  · exact Nat.add_lt_add_right (q (show i-x < j-x by omega)) _

private theorem cycle_hit (e : g a = b) (mono : StrictMono g)
    (ext : ∀ r, r < a → G r = g r) (r : ℕ) :
    sh (b+3) y (g r+3) = splice G g a x y (sh (a+3) x (r+3)-3) + 3 := by
  unfold sh splice
  by_cases lt : r < a
  · have h := mono lt
    rw [if_pos (show g r + 3 < b + 3 by omega),if_pos (show r + 3 < a + 3 by omega),Nat.add_sub_cancel,if_pos (by omega),ext r lt]
  · have h := mono.monotone (le_of_not_gt lt)
    rw [if_neg (show ¬ g r + 3 < b + 3 by omega),if_neg (show ¬ r + 3 < a + 3 by omega),if_neg (by omega)]
    rw [show r+3+x-3-x = r by omega]
    omega

private theorem append_copy (h : Fits (s++t) (u++v) g f) (cut : g s.length = u.length)
    (old : Fits w z G F) (ext : ∀ r, r < s.length → G r = g r)
    (len : w.length = s.length+x) (len' : z.length = u.length+y) :
    Fits (w ++ t.map (sh (s.length+3) x)) (z ++ v.map (sh (u.length+3) y))
      (splice G g s.length x y) (splice F f s.length x y) := by
  have fb (i : ℕ) (hi : i < s.length+x) : F i < u.length+y := by
    rw [← len']
    exact old.bound _ (by omega)
  have gb (i : ℕ) (hi : i < s.length+x) : G i < u.length+y :=
    (old.before i).trans_lt (fb i hi)
  have lb : u.length ≤ f s.length := cut ▸ h.before _
  have bd (i : ℕ) (hi : i < (w ++ t.map (sh (s.length+3) x)).length) :
      splice F f s.length x y i < (z ++ v.map (sh (u.length+3) y)).length := by
    simp only [List.length_append,List.length_map,len,len'] at hi ⊢
    unfold splice
    split
    · exact (fb i (by omega)).trans_le (by omega)
    · have := h.bound (i-x) (by rw [List.length_append]; omega)
      rw [List.length_append] at this
      omega
  refine ⟨splice_mono old.cuts h.cuts gb cut.ge,
          splice_mono old.slots h.slots fb lb,?_,bd,?_⟩
  · intro i
    unfold splice
    split
    · exact old.before _
    · exact Nat.add_le_add_right (h.before _) _
  intro i a hi ai e
  by_cases early : i < s.length+x
  · rw [List.getElem_append_left (by omega)] at e
    have fa : F i < z.length := by rw [len'];exact fb _ early
    have hit := old.hit _ _ _ ai e
    have lo : a < s.length+x := ai.trans early
    simp only [splice,if_pos early,if_pos lo,List.getElem_append_left fa,hit]
  · have lt : i-x < (s++t).length := by
      simp only [List.length_append,List.length_map,len] at hi
      rw [List.length_append];omega
    have ll : s.length ≤ i-x := by omega
    have tl := lb.trans (h.slots.monotone ll)
    have run : sh (s.length+3) x ((s++t)[i-x]) = a+3 := by
      rw [List.getElem_append_right (by omega : w.length ≤ i),List.getElem_map] at e
      rw [List.getElem_append_right ll]
      simpa only [show i-x-s.length=i-w.length by omega] using e
    have large : 3 ≤ (s++t)[i-x] := by
      unfold sh at run
      split at run <;> omega
    obtain ⟨r,er⟩ : ∃ r, (s++t)[i-x] = r+3 :=
      ⟨(s++t)[i-x]-3,by omega⟩
    rw [er] at run
    have rt : r < i-x := by
      unfold sh at run
      split at run <;> omega
    have image := h.hit _ _ lt rt er
    have shift : splice F f s.length x y i = f (i-x)+y := if_neg early
    rw [List.getElem_append_right (show z.length ≤ splice F f s.length x y i by omega),
      List.getElem_map]
    rw [List.getElem_append_right tl] at image
    simp only [show splice F f s.length x y i-z.length = f (i-x)-u.length by omega,
      image,cycle_hit (x:=x) cut h.cuts ext,run,Nat.add_sub_cancel]

theorem one_block (a : ℕ) (t : Word) : blocks a t 1 = t := by
  rw [blocks,blocks,List.nil_append,Nat.mul_zero]
  exact (List.map_congr_left (fun x _ => sh_zero a x)).trans (List.map_id t)

/-- External links retain their cut images. Every internal link
is translated to the corresponding copy on each side. -/
theorem Fits.copies (h : Fits (s++t) (u++v) g f) (cut : g s.length = u.length)
    {n : ℕ} (pos : 0 < n) :
    ∃ G F, Fits (s ++ blocks (s.length+3) t n) (u ++ blocks (u.length+3) v n) G F ∧
            (∀ r, r < s.length → G r = g r) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  clear pos
  induction n with
  | zero => rw [one_block,one_block]; exact ⟨_,_,h,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨G,F,old,ext⟩ := ih
    have more := append_copy (x:=t.length*(n+1)) (y:=v.length*(n+1))
      h cut old ext (by rw [List.length_append,blocks_len]) (by rw [List.length_append,blocks_len])
    rw [show blocks (s.length+3) t (n+1+1) =
          blocks (s.length+3) t (n+1) ++ t.map (sh (s.length+3) (t.length*(n+1))) from rfl,
        show blocks (u.length+3) v (n+1+1) =
          blocks (u.length+3) v (n+1) ++ v.map (sh (u.length+3) (v.length*(n+1))) from rfl,
        ← List.append_assoc,← List.append_assoc]
    refine ⟨_,_,more,fun r hr => ?_⟩
    exact (if_pos (show r < s.length + t.length*(n+1) by omega)).trans (ext _ hr)

end LogicUnity.CrossRepo.PointerCover

#print axioms LogicUnity.CrossRepo.PointerCover.Cuts.trans
#print axioms LogicUnity.CrossRepo.PointerCover.Fits.copies
