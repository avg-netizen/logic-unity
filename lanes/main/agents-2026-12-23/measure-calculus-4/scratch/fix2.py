import re
p='MainMeasExpInd.lean'; s=open(p).read()
def r(a,b,k=1):
    global s
    assert s.count(a)==k,(s.count(a),a); s=s.replace(a,b)
r("""        have e : isum r h ((a :: w).map p) = iadd r h (p a) (isum r h (w.map p)) := rfl
        rw [e]
        obtain ⟨L, e⟩ := all_named r h (p a)
        have := add_mono r h (le_refl (p a)) (zero_le r h (isum r h (w.map p)))
        rwa [← e, iadd_pt, List.append_nil] at this""","""        have e : isum r h ((a :: w).map p) = iadd r h (p a) (isum r h (w.map p)) := rfl
        rw [e]
        obtain ⟨L, e⟩ := all_named r h (p a)
        have := add_mono r h (le_refl (p a)) (zero_le r h (isum r h (w.map p)))
        rwa [← e, iadd_pt, List.append_nil, e] at this""")
r("rw [ex_append h, ex_append h o l, val_append, add_assoc]","rw [ex_append, ex_append (s := s) o l, val_append, add_assoc]")
r("ex_mul h]","ex_mul]",1) if s.count("ex_mul h]")==1 else None
s=s.replace("ex_mul h, ex_mul h","ex_mul, ex_mul").replace("ex_mul h]","ex_mul]")
r("rw [one_lt r h g o o, ex_mul]","rw [one_lt r h g o (show Over _ (t.1, t.2 ++ [j]) from o), ex_mul]")
r("exact MainMeasMov.W_principal_absorb hρ","rw [W, opow_natCast_symm'] at hρ ⊢\n    exact add_absorp_sorry hρ")
open(p,'w').write(s)
