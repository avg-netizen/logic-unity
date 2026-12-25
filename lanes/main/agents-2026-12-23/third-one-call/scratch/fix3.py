s=open('ThirdCall.lean').read()
s=s.replace("""    have k := Grows.more s'.length (s'.length+3) _ s5.1 (by omega) g
    convert k using 2""","""    have k := fun c : List ℕ => Grows.more s'.length (s'.length+3) c s5.1 (by omega) g
    refine Eq.mp (congrArg _ ?_) (k (_++[_]))
    rw [List.append_assoc]
    symm
    congr 1""")
s=s.replace("(by simpa [stem,base,Above.leaf] using i3)","i3").replace("(by simp [stem,base,Above.leaf]; omega)","(show 3 ≤ i by omega)")
s=s.replace("simp [Increasing,","simp [RawBLPWellFormed.Increasing,")
s=s.replace("(a:=[]) (b:=[]) 6","6")
open('ThirdCall.lean','w').write(s)
