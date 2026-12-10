"""Rooted unordered trees and their paths. Labels start at the root."""

from functools import lru_cache
from itertools import combinations


@lru_cache(maxsize=None)
def trees(size):
    if size == 1:
        return ((),)
    choices = [(n, tree) for n in range(1, size) for tree in trees(n)]

    def assemble(rest, first):
        if not rest:
            yield ()
        for i in range(first, len(choices)):
            n, child = choices[i]
            if n > rest:
                break
            for others in assemble(rest-n, i):
                yield (child,)+others

    return tuple(assemble(size-1, 0))


def parents(tree):
    result = []
    def visit(t, p):
        i = len(result)
        result.append(p)
        for child in t:
            visit(child, i)
    visit(tree, -1)
    return tuple(result)


def depths(parent):
    result = [0]
    for p in parent[1:]:
        result.append(result[p]+1)
    return result


def origin_mixtures(n):
    # Extreme points of sum(mu)=1, 0<=mu_i<=2/5, omitting the root.
    for first, second in combinations(range(1, n), 2):
        for third in range(1, n):
            if third != first and third != second:
                yield (first, second, third)


def trimmed(parent, mixture, also=()):
    keep = {0, *also}
    for k in mixture:
        while k >= 0 and k not in keep:
            keep.add(k)
            k = parent[k]
    vertices = sorted(keep)
    positions = {v:i for i, v in enumerate(vertices)}
    return (tuple(positions.get(parent[v], -1) for v in vertices),
            tuple(positions[v] for v in mixture), vertices)


if __name__ == "__main__":
    print([len(trees(n)) for n in range(1, 14)])
