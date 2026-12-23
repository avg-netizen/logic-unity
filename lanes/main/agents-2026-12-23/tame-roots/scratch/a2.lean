/-! ## Where the names are not canonical -/

/-- The root of `stable_needed` is ranked, and the scan is not the order of the ranks there. -/
theorem limR_not_fit : ¬ Fit limR := by
  intro h
  have key := h.lt (m:=number adA) (n:=number adB) (a:=((3 : ℕ) : O)) (b:=((3 : ℕ) : O)) (by rw [names,path_number]; exact name_A) (by rw [names,path_number]; exact name_B)
  rw [earlierAt,path_number,path_number] at key
  exact lt_irrefl _ (key.mp scan_false_less.1)
