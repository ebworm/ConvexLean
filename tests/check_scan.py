"""Exact rational regressions against an independent convex-hull oracle."""
from fractions import Fraction as F
from itertools import combinations, groupby, product
from random import Random
from typing import NamedTuple, Optional

def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def is_strict_convex(points):
    if len(points) <= 2:
        return True
    p = sorted(points)
    def chain(seq):
        s = []
        for a in seq:
            while len(s) >= 2 and orient(s[-2],s[-1],a) <= 0:
                s.pop()
            s.append(a)
        return len(s)-1
    return chain(p) + chain(reversed(p)) == len(points)

def shear(points):
    if not points:
        return []
    xs = sorted({x for x,y in points})
    delta = min((b-a for a,b in zip(xs,xs[1:])),default=1)
    ys = [y for x,y in points]
    k = F(delta, 2*(1+max(ys)-min(ys)))
    out = [(x+k*y,y) for x,y in points]
    assert len({x for x,y in out}) == len(points)
    return out

class Record(NamedTuple):
    vertex: int
    length: int
    parent: Optional[int]
    group: int


def direction_groups(points):
    edges = []
    for i, (x, y) in enumerate(points):
        for j, (u, v) in enumerate(points):
            if i != j:
                right = x < u
                edges.append(((0 if right else 1, F(v - y, u - x)), -x if right else x, i, j))
    return [(key, [(i, j) for _, _, i, j in group])
            for key, group in groupby(sorted(edges), key=lambda e: e[0])]


def scan_start(n, groups, start):
    slots = [None] * n
    pool = [Record(start, 0, None, 0)]
    slots[start] = 0
    count = sum(len(edges) for _, edges in groups)
    steps = 4 * n + 8 * (count + 1) + 16
    for number, (_, edges) in enumerate(groups, start=1):
        previous = slots.copy()
        frozen = [None if slot is None else pool[slot].length for slot in previous]
        shadow = frozen.copy()
        steps += 16
        for source, target in edges:
            if frozen[source] is not None:
                candidate = frozen[source] + 1
                if shadow[target] is None or shadow[target] < candidate:
                    shadow[target] = candidate
            assert slots[source] == previous[source], (start, number, source, target)
            parent = slots[source]
            steps += 8
            if parent is None:
                steps += 12
                continue
            length = pool[parent].length + 1
            assert pool[parent].group < number
            dest = slots[target]
            if dest is not None and pool[dest].length >= length:
                steps += 24
                continue
            assert len(pool) < count + 1
            slots[target] = len(pool)
            pool.append(Record(target, length, parent, number))
            steps += 48
        assert shadow == [None if slot is None else pool[slot].length for slot in slots]
    return slots[start], pool, steps + 4


def recover(pool, slot):
    backward = []
    steps = 16
    while True:
        current = pool[slot]
        backward.append(current.vertex)
        if current.parent is None:
            assert current.length == 0
            break
        parent = pool[current.parent]
        assert current.parent < slot
        assert parent.length + 1 == current.length
        assert parent.group < current.group
        slot = current.parent
        steps += 24
    return backward[::-1], steps


def check_order(points, framed, groups, polygons):
    n = len(points)
    opt = [0] * n
    for subset in polygons:
        first = min(subset, key=lambda i: framed[i][0])
        opt[first] = max(opt[first], len(subset))
    fallback = list(range(min(n, 2)))
    best = fallback
    best_score = 2
    total_steps = 4
    total_records = 0
    total_traces = 0
    edge_count = sum(len(edges) for _, edges in groups)
    assert edge_count == n * (n - 1)
    for start in range(n):
        slot, pool, steps = scan_start(n, groups, start)
        assert slot is not None
        total_records += len(pool)
        # Check every local witness. The global program charges only saved improvements.
        path, trace_steps = recover(pool, slot)
        k = pool[slot].length
        assert len(path) == k + 1 and path[0] == path[-1] == start
        assert (k if k >= 3 else 0) == opt[start], (points, start, path, opt)
        if k >= 3:
            ring = path[:-1]
            assert len(set(ring)) == k
            assert min(ring, key=lambda i: framed[i][0]) == start
            assert all(orient(points[a], points[b], points[c]) > 0 for a, b, c in combinations(ring, 3))
        if k > best_score:
            best, best_score = path[:-1], k
            total_traces += 1
            steps += trace_steps + 24
        else:
            steps += 16
        total_steps += steps + 8
    assert len(best) == max([len(fallback), *opt])
    assert len(set(best)) == len(best)
    assert is_strict_convex([points[i] for i in best])
    assert total_records <= n * (edge_count + 1)
    assert total_steps <= 228 * (n + 1) ** 3
    return n, n * len(groups), total_records, total_traces, total_steps


def check(points):
    n = len(points)
    assert len(set(points)) == n
    sheared = shear(points)
    initial = direction_groups(sheared)
    polygons = [subset for size in range(3, n + 1) for subset in combinations(range(n), size)
                if is_strict_convex([points[i] for i in subset])]
    baseline = check_order(points, sheared, initial, polygons)
    slopes = sorted({key[1] for key, _ in initial})
    if len(slopes) < 2:
        return baseline, None

    cut = (len(slopes) - 1) // 2
    theta = (slopes[cut] + slopes[cut + 1]) / 2
    framed = [(y - theta * x, -x) for x, y in sheared]
    assert len({x for x, _ in framed}) == n
    finite = direction_groups(framed)
    before = [sorted(edges) for key, edges in initial if key < (0, theta)]
    after = [sorted(edges) for key, edges in initial if key > (0, theta)]
    assert [sorted(edges) for _, edges in finite] == after + before
    return baseline, check_order(points, framed, finite, polygons)

def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled")
    grid = list(product(range(3), repeat=2))
    cases = [s for r in range(10) for s in combinations(grid,r)]
    rng = Random(261243442)
    wider = list(product(range(-4,5), repeat=2))
    cases += [rng.sample(wider,rng.randint(3,10)) for _ in range(300)]
    cases += [[(0,i) for i in range(10)],[(i,3*i+1) for i in range(10)]]
    results = [check(points) for points in cases]
    for label, runs in (("initial", [initial for initial, _ in results]),
                        ("finite", [finite for _, finite in results if finite is not None])):
        sweeps, blocks, records, traces, steps = map(sum, zip(*runs))
        print(f"{label} cases: {len(runs)} sweeps: {sweeps} direction groups: {blocks} "
              f"records: {records} improving traces: {traces} scan steps: {steps}")
if __name__=="__main__":
    main()
