"""Independent finite stress tests. These do not replace the Lean proof."""
from itertools import product
from fractions import Fraction as Q

def check(ok):
    if not ok:
        raise ValueError('failed exact check')

def grids(n):
    count = 0
    worst = 0
    for mask in range(1 << (n*n-1)):
        def sign(i, j):
            return 1 if i == n else (0 if i == 0 else (mask >> ((i-1)*(n+1)+j)) & 1)
        band = set()
        for i,j in product(range(n),repeat=2):
            corners = [(i,j),(i+1,j),(i,j+1),(i+1,j+1)]
            if len({sign(*x) for x in corners}) > 1:
                band.update(corners)
        front = {x for x in band if x[1] == 0}
        used = set(front)
        length = 0
        while not any(j==n for i,j in front):
            front = {(i+s,j+t) for i,j in front for s,t in product((-1,0,1),repeat=2)
                     if (i+s,j+t) in band and (i+s,j+t) not in used}
            check(front)
            used.update(front)
            length += 1
        check(length <= len(band))
        worst = max(length,worst)
        count += 1
    return count,worst

print("Grid cells per side, exhaustive sign patterns, longest shortest crossing")
for n in range(1,5):
    print(n,*grids(n))

# A triangle wave on R/Z, and its graph shear on the sup-metric torus.
def short(t):
    return min(t%1,(-t)%1)

def supdist(p,q):
    return max(short(p[0]-q[0]),short(p[1]-q[1]))

def u(p):
    return ((p[0]+Q(1,4))%1,(p[1]+short(p[0])/4)%1)

def v(p):
    return ((p[0]-Q(1,4))%1,p[1])

points = list(product((Q(i,32) for i in range(32)),repeat=2))
for move in (u,v):
    check({supdist(move(x),x) for x in points} == {Q(1,4)})
check({supdist(v(u(x)),x) for x in points} == {Q(i,128) for i in range(17)})
print("Torus shear and countertranslation:",len(points),"exact samples, 17 composite displacements")

# The four-element cyclic group has no coherent half. All functions tested.
for f in product(range(4),repeat=4):
    check(not all((2*f[x])%4 == x for x in range(4)))
print("No pointwise section of doubling on four cyclic states, 256 maps tested")
def classify_triangles():
    strict = 0
    degenerate = 0
    for size in range(3,101):
        def gap(t):
            return min(t % size, -t % size)
        for i,j in product(range(size),repeat=2):
            sides = (gap(i),gap(j),gap(i-j))
            perimeter = sum(sides)
            if perimeter > 2*max(sides):
                check(perimeter == size)
                strict += 1
            else:
                check(perimeter == 2*max(sides))
                degenerate += 1
    print("Cyclic samples of orders 3 through 100 with third point anchored")
    print("Strict triangles:",strict,"degenerate:",degenerate)
classify_triangles()
# New checks. Time is measured in turns, all fractions are exact.
from itertools import combinations_with_replacement
def cyclic(n,i,j):
    return min((i-j)%n,(j-i)%n)
def via(i,j,n):
    return (cyclic(n,0,i)+cyclic(n,i,j)+cyclic(n,j,n//2)) <= n//2
count = 0
for n in range(4,45,2):
    for i,j,k in combinations_with_replacement(range(n),3):
        check(any(via(a,b,n) or via(b,a,n) for a,b in ((i,j),(i,k),(j,k))))
        count += 1
print("Two of three on even cyclic grids with an anchored start:",count)

# With two independent circular coordinates and sum distance,
# every point has an opposite and the minimum condition fails.
tips = [(1,0),(0,1),(-1,0)]
def taxicab(p,q):
    return sum(cyclic(8,a,b) for a,b in zip(p,q))
origin = (0,0)
check(all(taxicab(p,origin)+taxicab(p,(4,4)) == 8 for p in product(range(8),repeat=2)))
check(all(taxicab(p,origin)==1 for p in tips))
check(all(taxicab(p,q)==2 for p,q in product(tips,repeat=2) if p!=q))
print("Two-clock grid has an opposite and three mutually incompatible stops")

def recal(t,c):
    return (t+c*short(2*t))%1
def direct(x,y,z):
    return short(x-y)+short(y-z)==short(x-z)
grid = [Q(i,24) for i in range(24)]
count = 0
for c in [Q(1,4),Q(1,100),Q(1,1000000)]:
    moved = {x:recal(x,c) for x in grid}
    for x,y,z in product(grid,repeat=3):
        check(direct(x,y,z)==direct(moved[x],moved[y],moved[z]))
        count += 1
    check(all(abs(short(moved[x]-moved[y])-short(x-y))<=c for x,y in product(grid,repeat=2)))
    n = c.denominator
    x = Q(1,4)
    check((n*x)%1 == 0 and (n*moved[x])%1 == Q(1,2))
print("Betweenness preserved:",count,"triples. Opposite outputs at 4, 100 and 1000000 turns")
# A translated integer rule attains the one-to-one error bound.
count = 0
for n in range(-10,11):
    for eta in (Q(0),Q(1,360),Q(2,5),Q(499,1000)):
        def f(x):
            return (n*x+eta)%1
        for x in grid:
            check(short(f(2*x)-2*f(x))==eta==short(f(x)-n*x))
            count += 1
print("Doubling discrepancy equals distance from the integer law:",count)
