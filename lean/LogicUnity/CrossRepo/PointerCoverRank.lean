import LogicUnity.CrossRepo.PointerCoverCuts
import LogicUnity.CrossRepo.BOPathProjectionFailures

/-!
# Rank comparison through time-ordered cut embeddings

A terminal root consumes at least one slot on the right.
At a link, truncate to its image and open both sides the same number
of times. The matched copies give embeddings of the actual children
at every fundamental index.
-/

namespace LogicUnity.CrossRepo.PointerCover

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawPointerAccessible

variable {s t u v w z : Word} {f g F G : ℕ → ℕ} {a b i j k x y : ℕ}

open Ordinal RawRankCutCertificates RawNodeProjection RawBLPWellFormed
open BOPath BOPath.Above.Words
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {α β γ : O}


theorem Cuts.truncate (c : Cuts (w ++ [a]) z) :
    ∃ y : Word, y <+: z ∧ y.length < z.length ∧ Cuts w y := by
  obtain ⟨g,f,h⟩ := c
  have b := h.bound w.length (by simp)
  exact ⟨_,List.take_prefix _ _,by rw [List.length_take]; omega,_,_,h.take⟩

/-- Simultaneous simulation of all positive replica counts.
The target prefix may be chosen before seeing the count. -/
theorem Cuts.opening (nonempty : 0 < t.length)
    (c : Cuts ((s++t)++[s.length+3]) z) :
    ∃ u v : Word, ((u++v)++[u.length+3]) <+: z ∧ 0 < v.length ∧
      ∀ n : ℕ, 0 < n → Cuts (s ++ blocks (s.length+3) t n) (u ++ blocks (u.length+3) v n) := by
  obtain ⟨g,f,h⟩ := c
  have b := h.bound (s++t).length (by simp)
  have l : s.length < (s++t).length := by simp [nonempty]
  have last : z[f (s++t).length] = g s.length + 3 := h.hit _ _ (by simp) l (by simp)
  have before := (h.before s.length).trans_lt (h.slots l)
  let y := z.take (f (s++t).length)
  let u := y.take (g s.length)
  let v := y.drop (g s.length)
  have len : y.length = f (s++t).length := by
    rw [show y = z.take (f (s++t).length) from rfl, List.length_take, Nat.min_eq_left b.le]
  have cut : g s.length = u.length := by
    dsimp only [u]; rw [List.length_take,len,Nat.min_eq_left before.le]
  have parts : u++v=y := List.take_append_drop ..
  refine ⟨u,v,?_,?_,?_⟩
  · rw [parts,←cut,←last]
    exact List.take_succ_eq_append_getElem b ▸ List.take_prefix (f (s++t).length+1) z
  · dsimp only [v]
    rw [List.length_drop,len]
    omega
  intro n hn
  have m : Fits (s++t) (u++v) g f := parts.symm ▸ (show Fits (s++t) y g f from h.take)
  obtain ⟨_,_,d,_⟩ := m.copies cut hn
  exact ⟨_,_,d⟩

theorem ranked (h : Allowed w) : ∃ α, HasRankRaw (encode w) α :=
  pure_ranked _ (encode_valid_iff.mpr h) (encode_pure h)

theorem pre_ok (h : Allowed z) (p : w <+: z) : Allowed w := by
  obtain ⟨_,rfl⟩ := p
  exact allowed_prefix h

theorem enc_pre (p : w <+: z) : encode w <+: encode z := by
  obtain ⟨_,rfl⟩ := p
  simp only [encode,nodes_append,←List.append_assoc]
  exact List.prefix_append ..

theorem charge (p : w <+: z) (h : Allowed z)
    (r : HasRankRaw (encode w) α) (d : HasRankRaw (encode z) β) :
    α + ((z.length - w.length : ℕ) : O) ≤ β := by
  have v := encode_valid_iff.mpr h
  have k := encode_pure h
  simpa only [enc_len,Nat.add_sub_add_right] using
    prefix_charge v (pure_stable v k) (Projection.pure_free v k) d r (enc_pre p)
      (by rw [enc_len];omega)

theorem pre_le (p : w <+: z) (h : Allowed z)
    (r : HasRankRaw (encode w) α) (d : HasRankRaw (encode z) β) : α ≤ β :=
  le_self_add.trans (charge p h r d)

theorem pre_succ (p : w <+: z) (l : w.length < z.length) (h : Allowed z)
    (r : HasRankRaw (encode w) α) (d : HasRankRaw (encode z) β) : α + 1 ≤ β := by
  exact le_trans (add_le_add_right (by exact_mod_cast
    (show 1 ≤ z.length - w.length by omega)) α) (charge p h r d)

theorem step_le (h : Allowed z) (d : HasRankRaw (encode z) β)
    (m : ℕ) (e : step z m = some w) :
    ∃ γ ≤ β, HasRankRaw (encode w) γ :=
  rank_below_call d ⟨m,by rw [word_move h m,e];rfl⟩

private def Compared (w : Word) (α : O) : Prop :=
  ∀ {z : Word} {β : O}, Allowed z → HasRankRaw (encode z) β → Cuts w z → α ≤ β

private theorem compared_closed : Closed Compared := by
  constructor
  · intro z β h d c
    exact zero_le
  · intro w α ih z β h d c
    obtain ⟨y,p,l,e⟩ := c.truncate
    have hy := pre_ok h p
    obtain ⟨γ,r⟩ := ranked hy
    exact (add_le_add (ih hy r e) le_rfl).trans (pre_succ p l h r d)
  intro s t α r pos _ ih z β h d c
  obtain ⟨u,v,p,_,sim⟩ := c.opening pos
  have hy := pre_ok h p
  obtain ⟨γ,k⟩ := ranked hy
  refine Ordinal.iSup_le fun m => ?_
  have e := cut_snoc u v m
  obtain ⟨_,le,j⟩ := step_le hy k m e
  exact (ih m (word_move_valid hy e) j (sim _ (Nat.two_pow_pos _))).trans
    (le.trans (pre_le p h k d))

theorem Cuts.mono (c : Cuts w z) (h : Allowed w) (k : Allowed z)
    (r : HasRankRaw (encode w) α) (d : HasRankRaw (encode z) β) : α ≤ β :=
  compared_closed.all h r k d c

theorem Parent.mono (c : Parent w z) (h : Allowed w) (k : Allowed z)
    (r : HasRankRaw (encode w) α) (d : HasRankRaw (encode z) β) : α ≤ β :=
  c.cuts.mono h k r d

/-- Transport to the actual rows, using the canonical pointer decoding. -/
theorem decode_mono {P Q : Pat} (p : Valid P) (q : Valid Q) (u : Pure P) (v : Pure Q)
    (c : Cuts (decode P) (decode Q)) (r : HasRankRaw P α) (d : HasRankRaw Q β) :
    α ≤ β := by
  have e := encode_decode p u
  have f := encode_decode q v
  exact c.mono (encode_valid_iff.mp (e.symm ▸ p)) (encode_valid_iff.mp (f.symm ▸ q))
    (e.symm ▸ r) (f.symm ▸ d)

end LogicUnity.CrossRepo.PointerCover

#print axioms LogicUnity.CrossRepo.PointerCover.Cuts.opening
#print axioms LogicUnity.CrossRepo.PointerCover.Cuts.mono
#print axioms LogicUnity.CrossRepo.PointerCover.Parent.mono
#print axioms LogicUnity.CrossRepo.PointerCover.decode_mono
