"""Rebuild all necessary constraints from the set-theoretic definition and check the RUP certificate."""
from itertools import product
from pathlib import Path
import gzip

ROWS = (70, 82, 122, 126, 222, 226)
V = 256

def bases():
    """Vertices appear in increasing binary order of their anchor selectors."""
    start = 0
    for d in (2, 2, 4):
        end = start + d
        for pre in range(2**start):
            for labels in product(range(d+2), repeat=8-end):
                base = pre
                gens = [1 << j for j in range(start, end)]
                for j, tag in enumerate(labels, end):
                    if tag == 1: base |= 1 << j
                    elif tag >= 2: gens[tag-2] |= 1 << j
                cube = tuple(1 + (base | sum(g for j, g in enumerate(gens) if mask >> j & 1))
                             for mask in range(2**d))
                yield cube, d
        start = end

def constraints():
    yield (-1,)
    cubes = list(bases())
    def mixed(c):
        yield c
        yield tuple(-x for x in c)
    for c, _ in cubes: yield from mixed(c)
    for t, row in enumerate(ROWS, 1):
        for c, d in cubes:
            yield from mixed(tuple(v+t*V for v in c))
            for j in range(d):
                yield from mixed(tuple(v+(t*V if mask>>j & 1 else 0) for mask,v in enumerate(c)))
        yield from mixed((row+1,row+1+t*V))

def check():
    db = dict(enumerate(constraints(), 1))
    ninput = len(db)
    if ninput != 195565: raise ValueError("Unexpected constraint count")
    last = ninput
    used = set()
    with gzip.open(Path(__file__).with_name('proof.rup.gz'), 'rt') as f:
        for line in f:
            n, *r = map(int, line.split())
            if n <= last or r[-1] != 0: raise ValueError("Malformed line")
            z = r.index(0)
            c, hints = tuple(r[:z]), r[z+1:-1]
            if len({abs(v) for v in c}) != len(c) or any(not 1<=abs(v)<=1792 for v in c):
                raise ValueError("Invalid literal")
            assignments = {-v for v in c}
            for h in hints:
                if h <= 0 or h >= n: raise ValueError("Bad hint")
                other = db[h]
                if h <= ninput: used.add(h)
                if any(v in assignments for v in other): raise ValueError("Satisfied hint")
                undecided = [v for v in other if -v not in assignments]
                if not undecided: break
                if len(undecided) != 1: raise ValueError("Hint is not unit")
                assignments.add(undecided[0])
            else: raise ValueError("Missing conflict")
            db[n] = c
            last = n
    if last <= ninput or db[last] != (): raise ValueError("No empty clause")
    print(f'Verified {ninput:,} constraints, {len(used):,} input clauses used and {len(db)-ninput:,} derived clauses. The final clause is empty.')
if __name__ == '__main__': check()
