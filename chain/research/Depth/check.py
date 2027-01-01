#!/usr/bin/env python3
"""The finite-dial control. All subgroups below are formed by enumeration."""
from itertools import product
from math import gcd

def dial(A, a, b):
    # Project the two winding graphs along their common horizontal axis.
    n = len(A)
    graph_a = {(a*i%n,i) for i in A}
    graph_b = {(b*i%n,i) for i in A}
    reach = {(x+y)%n for x,i in graph_a for y,j in graph_b if (i+j)%n == 0}
    # In A x A the class of (x,y) is the class of x-y modulo reach.
    classes = {frozenset((t+r)%n for r in reach) for t in A}
    agreements = sum((a*i-b*i)%n == 0 for i in A)
    assert len(classes) == agreements == gcd(n,a-b)
    assert (reach == set(A)) == (agreements == 1)
    return len(classes)

if __name__ == "__main__":
    for n in range(1,21):
        for a,b in product(range(n), repeat=2):
            dial(range(n),a,b)
    print("All 2870 ordered pairs of windings on dials of sizes 1 through 20 agree.")
    print("Table entries give the quotient size and the count of common points.")
    for d in (1,8,9,72,360):
        counts = [dial(range(p**3),0,d) for p in (2,3,5)]
        print(f"Gap {d:3d}    8 marks {counts[0]}    27 marks {counts[1]}    125 marks {counts[2]}")
    for p in (2,3,5):
        H = 3
        n = p**H
        counts = [dial(range(n),0,d) for d in range(1,n+1)]
        order = sorted(set(counts))
        assert len(order) == 1+H
        for d,x in enumerate(counts,1):
            assert order.index(x) == sum(d%(p**j)==0 for j in range(1,H+1))
    print("Sorting gives the clipped exponents through depth 3 on all three dials.")
