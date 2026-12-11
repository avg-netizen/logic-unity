import LogicUnity.Lanes.AstraC4.SourceBinaryOnePaddedBuckets3

/-! Weighted marked derivations whose endpoints have six free prefix bits, a
fixed binary one, and up to five binary tail bits. The certificate cancels the
offsets anchored at the empty tail and all fitted bit masks of degree at most two.
The data comes from X0009's `x0009-exact-t-6-5-full-2.json`
(SHA-256 `dcd0297e42f31123551a81aa911ba3f84d281328a2e72988b815cb5222416e60`). -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 SourceBinaryOnePaddedRoutes SourceBinaryOnePaddedKernel

set_option maxRecDepth 100000

private def rest : List PadEdge := (chunks1 ++ chunks2 ++ chunks3 ++ chunks4).flatten

private theorem valid : (e0 :: rest).all (goodPadEdgeFor fixedBinaryOnePadWord) = true := by
  simp only [rest, List.flatten_append, List.all_append, List.all_cons, Bool.and_self,
    valid0, valid1, valid2, valid3, valid4]

private theorem shape : (e0 :: rest).all (goodShape 6 0) = true := by
  simp only [rest, List.flatten_append, List.all_append, List.all_cons, Bool.and_self,
    shape0, shape1, shape2, shape3, shape4]

private theorem bucket_eq (b : Fin 16) : slice b packedSource = slice b packedDest := by
  fin_cases b
  · exact bucket0
  · exact bucket1
  · exact bucket2
  · exact bucket3
  · exact bucket4
  · exact bucket5
  · exact bucket6
  · exact bucket7
  · exact bucket8
  · exact bucket9
  · exact bucket10
  · exact bucket11
  · exact bucket12
  · exact bucket13
  · exact bucket14
  · exact bucket15

/-- A quadratic binary-prefix model with a fixed binary-one pad on six free
prefix bits precludes strict orientation of every rule. -/
theorem no_strict_of_source_binary_one_padded_bit_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (model : PadModelFor I 6 0 (fun _ => true) (bitPadTerms 6 2) fixedBinaryOnePadWord) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_pad_layout I hw h00 _ _ _ model _ e0 rest valid shape (by simp)
    (SparsePadBalance.covers _ _) _ pos uses positive
  apply List.all_eq_true.mpr
  intro j _
  apply beq_iff_eq.mpr
  have counts := balanced_of_buckets chunks packedChunks packedChunks_eq bucket_eq j
  rwa [show chunks.flatten = e0 :: rest by rfl] at counts

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_source_binary_one_padded_bit_model
