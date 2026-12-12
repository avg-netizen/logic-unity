import LogicUnity.CrossRepo.ShortStep

/-! Simultaneously match a finite set of epsilon points above a fixed
point of the epsilon function. The matching also controls every epsilon
point between the new anchor and the last chosen preimage. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

structure ShortShift (p x r : O) (H : O → O) : Prop where
  le : p ≤ r
  re : (ω : O)^r = r
  low : ∀ i, i < p → H i = i
  atp : H p = x
  mono : StrictMonoOn H {i | (ω : O)^i = i ∧ i ≤ r}
  eps : ∀ i, (ω : O)^i = i → i ≤ r → (ω : O)^(H i) = H i
  pairs : ∀ i, (ω : O)^i = i → p < i → i ≤ r →
    ∃ l < p, ShortAtom l i ∧ ShortAtom l (H i)

-- The last image is either the limit itself or a previously sampled atom.
-- It therefore lies strictly below every new maximum in the induction.
private theorem short_above {p x : O} (pe : (ω : O)^p = p) (xe : (ε_ x) = x)
    (pq : p < x)
    (S : Finset EpsilonAtom) (hs : ∀ i ∈ S, x < i.val ∧ ∃ l < p, ShortAtom l i.val) :
    ∃ r H, ShortShift p x r H ∧ r < x ∧ (H r = x ∨ ∃ i ∈ S, H r = i.val) ∧
      ∀ i ∈ S, ∃ j : EpsilonAtom, j.val ≤ r ∧ H j.val = i.val := by
  induction S using Finset.induction_on_max with
  | empty =>
    have xeps : (ω : O)^x = x := by
      simpa only [xe] using omega0_opow_epsilon x
    let H := fun i : O => if i < p then i else x
    have lo (i : O) (lt : i < p) : H i = i := if_pos lt
    have ap : H p = x := if_neg (lt_irrefl _)
    refine ⟨p, H, ⟨le_rfl, pe, lo, ap, ?_, ?_, ?_⟩, pq, Or.inl ap, by simp⟩
    · intro i hi j hj ij
      rw [lo i (ij.trans_le hj.2)]
      rcases hj.2.eq_or_lt with eq | lt
      · rw [eq, ap]
        exact (ij.trans_le hj.2).trans pq
      · rwa [lo j lt]
    · intro i ie ip
      rcases ip.eq_or_lt with eq | lt
      · rwa [eq, ap]
      · rwa [lo i lt]
    · exact fun _ _ pi ip => (pi.not_ge ip).elim
  | insert a S hmax ih =>
    obtain ⟨xa, l, lp, al⟩ := hs a (Finset.mem_insert_self _ _)
    obtain ⟨r,H,h,rx,top,cover⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    have ha : H r < a.val := by
      rcases top with eq | ⟨i,hi,eq⟩
      · exact eq ▸ xa
      · rw [eq]
        exact hmax i hi
    obtain ⟨t,F,rt,tx,te,ft,fmono,fdata⟩ :=
      short_step xe h.le rx h.re (h.eps r h.re le_rfl) ha lp al
    -- Keep the old map through r. Every image of the new interval exceeds H r.
    let G := fun i : O => if i ≤ r then H i else F i
    have old {i : O} (ir : i ≤ r) : G i = H i := if_pos ir
    have fresh {i : O} (ri : r < i) : G i = F i := if_neg ri.not_ge
    have new : G t = a.val := (fresh rt).trans ft
    refine ⟨t, G, ⟨h.le.trans rt.le, te, ?_, ?_, ?_, ?_, ?_⟩, tx,
      Or.inr ⟨a,Finset.mem_insert_self _ _,new⟩, ?_⟩
    · exact fun i ip => (old (ip.le.trans h.le)).trans (h.low i ip)
    · exact (old h.le).trans h.atp
    · intro i hi j hj ij
      rcases le_or_gt j r with jr | rj
      · have ir := ij.le.trans jr
        rw [old ir, old jr]
        exact h.mono ⟨hi.1,ir⟩ ⟨hj.1,jr⟩ ij
      rw [fresh rj]
      rcases le_or_gt i r with ir | ri
      · rw [old ir]
        exact lt_of_le_of_lt (h.mono.monotoneOn ⟨hi.1,ir⟩ ⟨h.re,le_rfl⟩ ir)
          (fdata j hj.1 rj hj.2).1
      · rw [fresh ri]
        exact fmono ⟨hi.1,ri,hi.2⟩ ⟨hj.1,rj,hj.2⟩ ij
    · intro i ie il
      rcases le_or_gt i r with ir | ri
      · rw [old ir]
        exact h.eps i ie ir
      · rw [fresh ri]
        exact (fdata i ie ri il).2.1
    · intro i ie pi il
      rcases le_or_gt i r with ir | ri
      · rw [old ir]
        exact h.pairs i ie pi ir
      · rw [fresh ri]
        exact (fdata i ie ri il).2.2
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨⟨t,te⟩,le_rfl,new⟩
      obtain ⟨j,jr,eq⟩ := cover i hi
      exact ⟨j,jr.trans rt.le,(old jr).trans eq⟩

/-- Match the sampled atoms by fixing those below the anchor, sending the
anchor to the limit and matching trailing powers above the anchor. -/
theorem exists_short_shift {p x : O} (pe : (ω : O)^p = p) (xe : (ε_ x) = x)
    (pq : p < x)
    (S : Finset EpsilonAtom) (hs : ∀ i ∈ S, x < i.val → ∃ l < p, ShortAtom l i.val)
    (gap : ∀ i ∈ S, i.val < p ∨ x ≤ i.val) :
    ∃ r H, ShortShift p x r H ∧ r < x ∧
      ∀ i ∈ S, ∃ j : EpsilonAtom, j.val ≤ r ∧ H j.val = i.val := by
  obtain ⟨r,H,h,rx,_,cover⟩ := short_above pe xe pq (S.filter (fun i => x < i.val))
    (fun i hi => by
      obtain ⟨hi,xi⟩ := Finset.mem_filter.mp hi
      exact ⟨xi,hs i hi xi⟩)
  refine ⟨r,H,h,rx,fun i hi => ?_⟩
  rcases gap i hi with ip | xi
  · exact ⟨i,ip.le.trans h.le,h.low _ ip⟩
  rcases xi.eq_or_lt with eq | lt
  · exact ⟨⟨p,pe⟩,h.le,h.atp.trans eq⟩
  · exact cover i (Finset.mem_filter.mpr ⟨hi,lt⟩)

end LogicUnity.CrossRepo
