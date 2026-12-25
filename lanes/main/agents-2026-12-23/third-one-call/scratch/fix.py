import re
s=open('Enum.lean').read()
s=s.replace("if formOK r then","if fOK r then").replace("def sh (r","def fOK (r : Row × Nat) : Bool := (r.1.all (3 ≤ ·) && decide (r.2+2 ≤ r.1.length)) || (r.1.take 3 == [0,1,2] && r.1.length == 6 && (r.1.drop 3).all (3 ≤ ·) && r.2 == 3)\ndef sh (r")
open('Enum.lean','w').write(s)
