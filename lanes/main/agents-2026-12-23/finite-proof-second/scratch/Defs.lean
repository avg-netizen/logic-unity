import LogicUnity.CrossRepo.RoadFiniteProofAudOrder

/-! Checks that the definitions written out in PROOF.md, section 2, are those of the library. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open Diagram (baseStep following fill)

theorem d_slot (U : Pat) : Product.slot U = U.length + 4 := by
  change (Product.stem ++ U).length + 1 = _
  rw [List.length_append, show Product.stem.length = 3 from rfl]; omega
theorem d_block (P : Pat) (j k : ℕ) (h : 2 ≤ k) : atBlock P j k =
    [([3,4,j,k,k+1],2), nodeRow j (k+1), ([3,4,j,k,k+2,k+3],3), nodeRow j (k+3)] ++ relabel (k-1) k P := by
  change _ ++ (_ ++ relabel (k+2-3) (k+2-4+2) P) = _
  rw [show k+2-3 = k-1 by omega, show k+2-4+2 = k by omega]; rfl
theorem d_base (T : ℕ → Pat) (P Q : Pat) (j : ℕ) : baseStep T P Q j =
    T j ++ (atBlock P j (j+(T j).length) ++ relabel (j+(T j).length-3) (j+(T j).length-4+(atBlock P j (j+(T j).length)).length) Q) := rfl
theorem d_block_len (P : Pat) (j k : ℕ) : (atBlock P j k).length = P.length + 4 := by
  change (_ ++ (_ ++ relabel _ _ P)).length = _
  simp [relabel, pairAt, arityPair]
theorem d_large (T : ℕ → Pat) (j : ℕ) : largeRows T j =
    let X := (T j ++ atBlock [] j (j+(T j).length)) ++ [([3,4,j,j+(T j).length+2,j+(T j).length+4,j+(T j).length+5],3)]
    X ++ [nodeRow j (j+X.length)] := by
  have a : (Product.attach (atBlock []) T j).length = (T j).length + 4 := by
    change (T j ++ _).length = _; rw [List.length_append, d_block_len]; rfl
  have b : (Product.attach pairAt T j).length = (T j).length + 2 := by
    change (T j ++ _).length = _; rw [List.length_append]; rfl
  have m : movePosition T j = (T j ++ atBlock [] j (j+(T j).length)) ++ [([3,4,j,j+(T j).length+2,j+(T j).length+4,j+(T j).length+5],3)] := by
    change Product.attach (atBlock []) T j ++ [readAt j (j+(Product.attach pairAt T j).length) (j+(Product.attach (atBlock []) T j).length)] = _
    rw [a, b]; rfl
  change movePosition T j ++ [nodeRow j (j + (movePosition T j).length)] = _
  rw [m]
theorem d_next (T : ℕ → Pat) (j : ℕ) : nextBase T j = largeRows T j := rfl
theorem d_eps (j : ℕ) : epsStep j = [([3,4,j,j+1],1), nodeRow j (j+1)] := rfl
theorem d_placed (T : ℕ → Pat) (V : Pat) (j : ℕ) : placed T V j = T j ++ relabel (j-3) (j-4+(T j).length) V := rfl
theorem d_follow (T : ℕ → Pat) (P Q : Pat) (D : ℕ → Pat) (d : ℕ) (w : List ℕ) : following T P Q D d w =
    let U := P ++ baseStep T P Q (slot P)
    U ++ body (slot U) (fun p => placed (baseStep T P Q) (D p) (slot U)) d w := rfl
theorem d_start (T : ℕ → Pat) (P : Pat) : (Placement.start T P).fixed = P ++ (T (slot P) ++ atBlock P (slot P) (slot P + (T (slot P)).length)) := by
  change P ++ (_ ++ (_ ++ relabel _ _ [])) = _
  simp [relabel]
theorem d_factor : factorRows = [([0,1,2,3,4,5],3), ([3,4,5,6],1), ([3,4,5,6,7],2), ([5,6,7,8],1), ([0,1,2,6,8,9],3)] := by decide
theorem d_stem : stem = [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2)] := by decide
