"""Reconstruct and check the universal obstruction from three tail subsets."""
from itertools import product
from pathlib import Path

def constraints():
    # A positive literal j means that entry j is blue, a negative one that it is red.
    yield (-1,)  # Swap the color names so F(empty) is red.
    cubes = []
    for block in range(3):
        earlier = 2*block
        later = range(earlier+2, 6)
        for stem in range(1 << earlier):
            for labels in product(range(4), repeat=len(later)):
                base = stem
                a, b = 1 << earlier, 2 << earlier
                for i, tag in zip(later, labels):
                    if tag == 1: base |= 1 << i
                    elif tag == 2: a |= 1 << i
                    elif tag == 3: b |= 1 << i
                square = (1+base, 1+(base|a), 1+(base|b), 1+(base|a|b))
                cubes.append(square)
                yield square
                yield tuple(-v for v in square)
    for j, row in enumerate([34, 58, 62], 1):
        shift = j*64
        for square in cubes:
            for select in [(1,1,1,1), (0,1,0,1), (0,0,1,1)]:
                edge = tuple(v + shift * s for v,s in zip(square,select))
                yield edge
                yield tuple(-v for v in edge)
        # Y_row was chosen to give the opposite of the empty-tail color at row.
        yield (row+1, row+1+shift)
        yield (-row-1, -row-1-shift)

def main():
    db={i:c for i,c in enumerate(constraints(),1)}
    assert len(db)==6727
    inputs=len(db)
    last=inputs
    used=set()
    for line in (Path(__file__).parent/'proof.rup').read_text().splitlines():
        n,*r=map(int,line.split())
        assert n>last and r[-1]==0
        z=r.index(0); c=tuple(r[:z]); hints=r[z+1:-1]
        assert len(set(map(abs,c)))==len(c) and all(1<=abs(v)<=256 for v in c)
        assumptions=set(-v for v in c)
        for h in hints:
            assert 0<h<n
            if h<=inputs:used.add(h)
            cls=db[h]
            assert not any(v in assumptions for v in cls)
            free=[v for v in cls if -v not in assumptions]
            if not free:break
            assert len(free)==1
            assumptions.add(free[0])
        else:raise ValueError('A derived clause has no conflict')
        db[n]=c; last=n
    assert db[last]==() and last>inputs
    print(f'Verified. {inputs:,} constraints on 256 colors. The contradiction uses {len(used):,} inputs and {len(db)-inputs:,} derived clauses.')
    print('No positive final size n admits the requested (2,2,2,n) coloring.')
if __name__=='__main__': main()
