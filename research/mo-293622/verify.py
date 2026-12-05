"""Reproduce both finite answers with Python 3.10 or later, without a SAT solver."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = int("eec1eec1cc12112ceec1ec96c852152add16d812113e62e5316e152e62e5ee52", 16)


def masks(base, generators):
    result = [base]
    for g in generators:
        result += [x | g for x in result]
    return result


def positive():
    # A color depends only on the four counts in the subset. In each later
    # block it is enough to enumerate unordered assignments of its 3 points
    # to unused, base, or one of the three generators. Retain multiplicities
    # to count the actual labeled patterns checked by this compression.
    choices = []
    for labels in combinations_with_replacement(range(5), 3):
        freq = Counter(labels)
        multiplicity = factorial(3) // prod(factorial(c) for c in freq.values())
        choices.append((freq, multiplicity))
    checked = classes = 0
    for pivot in range(4):
        for prefix in product(range(4), repeat=pivot):
            prefix_val = sum(v * 4**i for i, v in enumerate(prefix))
            pref_mult = prod(comb(3, v) for v in prefix)
            for tails in product(choices, repeat=3-pivot):
                colors = set()
                for selected in range(8):
                    index = prefix_val + selected.bit_count() * 4**pivot
                    for j, (freq, _) in enumerate(tails, start=pivot+1):
                        count = freq[1] + sum(freq[2+i] for i in range(3) if selected >> i & 1)
                        index += count * 4**j
                    colors.add(MODEL >> index & 1)
                    if len(colors) == 2:
                        break
                if len(colors) != 2:
                    raise ValueError(f"monochromatic block cube at {pivot, prefix, tails}")
                checked += pref_mult * prod(weight for _, weight in tails)
                classes += 1
    if checked != 2086637:
        raise ValueError(f"incorrect count {checked}")
    print(f"YES for (3,3,3,3). Checked {classes:,} count patterns covering {checked:,} labeled cubes.")


def negative_clauses():
    # Variable number m+1 denotes the color of the subset encoded by bit mask m.
    sizes = (2, 2, 2, 3)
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
    if len(clauses) != 43137:
        raise ValueError("wrong number of clauses")
    return clauses


def negative():
    clauses = negative_clauses()
    last, count, used = 43137, 0, set()
    for line in (HERE / "negative-rup.txt").read_text().splitlines():
        fields = list(map(int, line.split()))
        identifier = fields.pop(0)
        split = fields.index(0)
        conclusion = tuple(fields[:split])
        if fields[-1] or identifier <= last or len(set(map(abs, conclusion))) != len(conclusion):
            raise ValueError(f"bad syntax or order at clause {identifier}")
        hints = fields[split+1:-1]
        if any(lit == 0 or abs(lit) > 512 for lit in conclusion):
            raise ValueError("unknown variable")
        # Assume the negation of the proposed clause. Force each remaining literal
        # of a unit clause until a previously valid clause has no true or free literal.
        assignment = {abs(lit): lit < 0 for lit in conclusion}
        conflict = False
        for hint in hints:
            term = clauses[hint]
            if hint <= 43137:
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
    if clauses[last] or count != 4557:
        raise ValueError("certificate does not derive the empty clause")
    print(f"NO for (2,2,2,3). Reconstructed 43,137 clauses and checked {count:,} derivations using {len(used):,} original clauses.")


if __name__ == "__main__":
    positive()
    negative()
