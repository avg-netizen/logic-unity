# two loops one after the other: a word 1^m 0^k; a 1 at the end is exchanged for any number of 0, a 0 at the end falls away;
# in the first phase (letter 2 in front) two letters 1 are needed for one restart
LETTERS=3
WORDS='2?1*0*'
RULES=[('0',''),('2?1*','1','0*'),('21','1*0*'),('2','')]
