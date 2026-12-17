"""Finite falsification tests for selection and restoration arithmetic.

Run with standard Python 3.10+ using normal assertion checks. Selections are
enumerated directly, independently of Lean's Nat.find implementation.
"""
from collections import Counter
from functools import lru_cache
from random import Random

if not __debug__:
    raise SystemExit("Rerun without Python optimization to enable all assertions")

N = 16
stats = Counter()
mutants = Counter()


def omitted_indices(bits):
    return tuple(i for i in range(bits.bit_length()) if bits >> i & 1)


def profile(bits, ray):
    return ray - (bits & ((1 << (ray + 1)) - 1)).bit_count()


def selected(bits, last_rank):
    stop = last_rank + bits.bit_count() + 1
    return [k for k in range(stop) if not (bits >> k & 1)][:last_rank + 1]


def interval(lo, hi):
    return ((1 << hi) - 1) ^ ((1 << lo) - 1)


def cut(k):
    return max(0, k)


def check_window(xs):
    assert xs and sorted(set(xs)) == xs
    old = xs[:]
    if len(xs) > 1 and xs[0] == 0 and xs[1] > 1:
        # E(0,j) uses exactly the long-chain link at j-1.
        xs[0] = xs[1] - 1
        stats["skip_zero"] += 1
        assert old[1:] == xs[1:] and xs[1] == xs[0] + 1
        mutants["forget_zero_replacement"] += int(old[0] != xs[0])
    a = xs[0]
    whole = interval(a, xs[-1] + 1)
    keep = sum(1 << i for i in xs)
    bits = whole ^ keep
    assert bits & 3 == 0
    assert selected(bits, a + len(xs) - 1)[a:] == xs
    for k, x in enumerate(xs):
        assert profile(bits, x) == a + k
    if xs != old:
        assert all(tuple(xs[t:t+2]) == tuple(old[t:t+2])
                   for t in range(1, len(xs) - 1))
    stats["nonempty_selections"] += 1


@lru_cache(maxsize=16384)
def check_restore(bits):
    # Work on every cofinite list containing 0 and 1. Recursive calls
    # first establish all higher links on K before introducing the first gap.
    assert bits & 3 == 0
    if bits == 0:
        return 0
    missing = omitted_indices(bits)
    i, j = missing[0] - 1, missing[0] + 1
    while bits >> j & 1:
        j += 1
    D = interval(i + 1, j)
    K = bits ^ D
    assert i >= 1 and i + 1 < j and D | K == bits and not D & K
    assert K.bit_count() < bits.bit_count()
    assert all(a > j for a in omitted_indices(K))
    depth = 1 + check_restore(K)
    stats["nontrivial_restorations"] += 1
    stats["shared_gap_endpoints"] += (K >> (j + 1)) & 1
    stats["max_depth"] = max(stats["max_depth"], depth)
    # Enough positions to include a tail after the last omission.
    t = bits.bit_length() + 4
    s, k, g = selected(bits, t), selected(K, t + (j-i-1)), selected(D, t)
    assert s[:i+1] == list(range(i+1))
    assert s[:i+2] == g[:i+2] and s[i+1] == j
    assert k[:j+1] == list(range(j+1))
    assert s[i+1:] == k[j:j+len(s)-i-1]
    mutants["one_late_lift"] += int(s[i+1] != k[j+1])
    # Evaluate the symbolic beth index of the orbit count at every rank.
    beta = 0
    for n in range(1, t):
        visible = 0 if s[n+1] <= 2 else s[n+1]-1
        beta = max(beta+1, visible)
        assert beta == s[n+1]-1
        stats["orbit_recurrences"] += 1
    for l in (*range(t + 1), 127, 1007):
        pI, pK, pD = (profile(q, l) for q in (bits, K, D))
        assert cut(pI-i-1) == cut(pK-j)
        assert cut(pD-i-1) == cut(l-j)
        delta = pD-pI
        assert delta == l-pK and delta >= 0
        assert cut(pI-i-1)+delta == cut(pD-i-1)
        assert (pD-pI) + (l-pD) == l-pI
        # Strict positivity of the interior, not of the entire ball.
        if delta:
            assert pI >= i+1 and pK >= j
            assert cut(pI-i) > 0 and cut(pK-(j-1)) > 0
            mutants["reverse_shift"] += int(cut(pI-pD) != delta)
            mutants["assume_positive_boundary"] += int(cut(pI-i-1) == 0)
        mutants["lower_radius_instead_of_upper"] += int(cut(pI-i) != cut(pK-j))
        stats["ray_checks"] += 1
    return depth


def large_stress():
    # Long alternating and highly uneven gaps, including an infinite
    # selection sampled at finite windows. Reference enumeration by lists.
    rng = Random(20261217)
    for _ in range(400):
        xs = [rng.randrange(12)]
        for _ in range(rng.randrange(8, 81)):
            xs.append(xs[-1] + rng.choice([1, 2, 3, 9, 37, 113]))
        check_window(xs)
    for start in [0, 1, 73]:
        for stride in [1, 2, 7, 4096]:
            check_window([start + stride*k for k in range(50)])
    # Depth test without relying on the process recursion limit.
    bits = sum(1 << l for l in range(2, 2050, 2))
    depth = 0
    while bits:
        n = (bits & -bits).bit_length() - 1
        K = bits ^ (1 << n)
        assert selected(bits, n+1)[n:] == selected(K, n+2)[n+1:]
        assert K.bit_count() == bits.bit_count()-1
        bits = K
        depth += 1
    assert depth == 1024
    print("Large-window stress passed for 412 selections and 1024 successive shared-gap deletions.")


if __name__ == "__main__":
    for bits in range(1, 1 << N):
        check_window(list(omitted_indices(bits)))
    for q in range(1 << (N-2)):
        check_restore(q << 2)
    assert stats["nonempty_selections"] == 65_535
    assert stats["nontrivial_restorations"] == 16_383
    assert stats["shared_gap_endpoints"] == 8_178
    print("Exhaustive results through label 15", dict(sorted(stats.items())))
    print("Intentionally false variants detected", dict(sorted(mutants.items())))
    assert len(mutants) == 5 and all(v > 0 for v in mutants.values())
    large_stress()
    print("PASS")
