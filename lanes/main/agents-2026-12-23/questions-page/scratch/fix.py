f="lanes/main/agents-2026-12-23/questions-page/QUESTIONS.md"; t=open(f).read()
for a,b in [
("the computer has checked a version of the theorem, but all readers of the paper text so far were sessions of one model.","a computer proof of the theorem exists too, but it does not show that the definitions are the intended ones, and all readers so far were sessions of one model."),
("and would still lack a use in a proof.","and would still lack bounds for its strength and a use in a proof."),
("our patterns there see only the order of the steps and not the measure, which is proved.","it is proved that the patterns we can build there see only the order of the steps and not the measure."),
("which is about 35,000 lines.","which is about 35,000 lines of computer-checked proof."),
]:
    assert t.count(a)==1,a; t=t.replace(a,b)
open(f,"w").write(t)
