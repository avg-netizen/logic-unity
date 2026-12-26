"""question 2: values = sums over letters, several steps per element. A finite automaton N over {0,1} as a system: x over {0,1} steps to every accepting
run of N on x (a word of the same length over other letters, value = length) and to one fixed run word of length |x|-1. Value of x: |x|+1.
Right exactly if N accepts every nonempty word. Shortest rejected word for a small family of N."""
import itertools
def shortest(primes):
    # N accepts 0^n unless n+1 is divisible by all p: one cycle per prime
    n=1
    while any((n+1)%p for p in primes): n+=1
    return n
for ps in ([2,3],[2,3,5],[2,3,5,7],[2,3,5,7,11]): print('states of N:',sum(ps),'; shortest word on which the proposal fails has length',shortest(ps))
