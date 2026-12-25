p='RoadCrossRootMainCoitDirTruth.lean'
s=open(p).read()
s=s.replace("""        · simpa only [Fin.snoc_castSucc] using hw i
      · simpa only [Fin.init_snoc, Fin.snoc_last] using q
    · rintro""","""        · simp only [Fin.snoc_castSucc]; exact hw i
      · simp only [Fin.init_snoc, Fin.snoc_last]; exact q
    · rintro""")
import re
i=s.index("  have st : Os N D (LS D) 3"); j=s.index("  unfold Cr Bef\n")
s=s[:i]+"  have st := os_step3 (N := N) hc he\n"+s[j:]
i=s.index("    have h2 : Os N D (LS D) 3 fun v A => (v 2).1"); j=s.index("    ofn hc hS\n  have oD")
s=s[:i]+"    have h2 := os_step3 (N := N) hc he\n"+s[j:]
s=s.replace("""variable (N D eo) in
/-- **c is the part""","""theorem os_step3 (hc : Closed D) (he : eo < D) : Os N D (LS D) 3 fun v A => (v 2).1 ∈ step N D eo (v 1).1 (Pt' A (v 1).1) := fun a ha => by
  refine (((os_step (N := N) hc he a ha).rename (![1, 2, 3] : Fin 3 → Fin 4)).and (Os.dt hc (fun a h => LS.two h) (Dt.const True) a ha)).congr fun v => ?_
  constructor
  · rintro ⟨w, hw, q⟩; exact ⟨⟨![w 1, w 2], Fin.forall_fin_two.mpr ⟨hw 1, hw 2⟩, q⟩, w, hw, trivial⟩
  · rintro ⟨⟨w', hw', q⟩, w, hw, -⟩
    refine ⟨w, hw, ?_⟩
    have e1 : w 1 = w' 0 := Subtype.ext (Ordinal.toZFSet_injective ((hw 1).symm.trans (hw' 0)))
    have e2 : w 2 = w' 1 := Subtype.ext (Ordinal.toZFSet_injective ((hw 2).symm.trans (hw' 1)))
    change (w 2).1 ∈ step N D eo (w 1).1 (Pt' _ (w 1).1)
    rw [e1, e2]; exact q

variable (N D eo) in
/-- **c is the part""")
s=s.replace("rw [show w 1 = w' 0 from Subtype.ext (Ordinal.toZFSet_injective ((hw 1).symm.trans (hw' 0)))]; exact q","change Cr N D eo (w 1).1 _\n        rw [show w 1 = w' 0 from Subtype.ext (Ordinal.toZFSet_injective ((hw 1).symm.trans (hw' 0)))]; exact q")
s=s.replace("refine ⟨fun k => h ▸ k.1, fun k => ⟨h.symm ▸ k, ?_⟩⟩","refine ⟨fun k => by rw [← h]; exact k.1, fun k => ⟨by rw [← h] at k; exact k, ?_⟩⟩")
s=s.replace("⟨not_isMin_iff.mpr ⟨0, by positivity⟩,","⟨not_isMin_iff.mpr ⟨0, mul_pos omega0_pos (pos_iff_ne_zero.mpr hi)⟩,")
open(p,'w').write(s)
