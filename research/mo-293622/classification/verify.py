"""Reproduce both finite answers with Python 3.10 or later, without a SAT solver."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from pathlib import Path
import gzip

HERE = Path(__file__).resolve().parent



def masks(base, generators):
    result = [base]
    for g in generators:
        result += [x | g for x in result]
    return result


def positive():
    # An assignment is determined by four counts; there are 4*3*3*2 possible indices.
    sizes = (3, 2, 2, 1)
    mult = (1, 4, 12, 36)
    model = 0xee1d1e32d11e2e1cd2
    def color(mask):
        index = 0
        for size, weight in zip(sizes, mult):
            index += (mask & (2**size - 1)).bit_count() * weight
            mask >>= size
        return (model >> index) & 1
    checked = 0
    for k, d in enumerate(sizes):
        start, end = sum(sizes[:k]), sum(sizes[:k+1])
        for before in range(1 << start):
            for places in product(range(d+2), repeat=sum(sizes)-end):
                base = before
                gen = [1 << (start+i) for i in range(d)]
                for p, dest in enumerate(places, start=end):
                    if dest == 1:
                        base |= 1 << p
                    elif dest >= 2:
                        gen[dest-2] |= 1 << p
                if len({color(m) for m in masks(base, gen)}) != 2:
                    raise ValueError("monochromatic cube")
                checked += 1
    print(f"YES for (3,2,2,1). Replayed {checked:,} labeled cubes.")

def negative_clauses():
    # Variable number m+1 denotes the color of the subset encoded by bit mask m.
    sizes = (2, 3, 3, 3)
    total = sum(sizes)
    edges = set()
    for k, d in enumerate(sizes):
        start = sum(sizes[:k])
        end = start+d
        for before in range(1 << start):
            for places in product(range(d+2), repeat=total-end):
                base = before
                gen = [1 << (start+i) for i in range(d)]
                for p, dest in enumerate(places, start=end):
                    if dest == 1:
                        base |= 1 << p
                    elif dest >= 2:
                        gen[dest-2] |= 1 << p
                edges.add(tuple(sorted(1 + m for m in masks(base, gen))))
    # Complementing every color preserves the problem and sets color(empty) to 0 if necessary.
    clauses = {1: (-1,)}
    for i, edge in enumerate(sorted(edges)):
        clauses[2*i+2] = edge
        clauses[2*i+3] = tuple(-v for v in edge)
    if len(clauses) != 657801:
        raise ValueError("wrong number of clauses")
    return clauses


def negative():
    clauses = negative_clauses()
    last, count, used = 657801, 0, set()
    for line in gzip.open(HERE / "negative-rup.txt.gz", "rt"):
        fields = list(map(int, line.split()))
        identifier = fields.pop(0)
        split = fields.index(0)
        conclusion = tuple(fields[:split])
        if fields[-1] or identifier <= last or len(set(map(abs, conclusion))) != len(conclusion):
            raise ValueError(f"bad syntax or order at clause {identifier}")
        hints = fields[split+1:-1]
        if any(lit == 0 or abs(lit) > 2048 for lit in conclusion):
            raise ValueError("unknown variable")
        # Assume the negation of the proposed clause. Force each remaining literal
        # of a unit clause until a previously valid clause has no true or free literal.
        assignment = {abs(lit): lit < 0 for lit in conclusion}
        conflict = False
        for hint in hints:
            term = clauses[hint]
            if hint <= 657801:
                used.add(hint)
            undecided = []
            for lit in term:
                value = assignment.get(abs(lit))
                if value is None:
                    undecided.append(lit)
                elif value == (lit > 0):
                    raise ValueError(f"nonunit hint {hint} at {identifier}")
            if not undecided:
                conflict = True
                break
            if len(undecided) != 1:
                raise ValueError(f"unforced hint {hint} at {identifier}")
            lit = undecided[0]
            assignment[abs(lit)] = lit > 0
        if not conflict:
            raise ValueError(f"missing conflict at {identifier}")
        clauses[identifier] = conclusion
        last, count = identifier, count+1
    if clauses[last] or count != 161997:
        raise ValueError("certificate does not derive the empty clause")
    print(f"NO for (2,3,3,3). Reconstructed 657,801 clauses and checked {count:,} derivations using {len(used):,} original clauses.")


if __name__ == "__main__":
    positive()
    negative()
