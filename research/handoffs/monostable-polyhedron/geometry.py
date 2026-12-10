"""Exact solid geometry for the support planes in Reshetov (2014), Appendix A."""

from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm


# Plane i has equation n_i . x = n_i . n_i. Labels are one-based in the paper.
NORMALS = (
    (19, 70, -410), (0, 289, -186), (-26, -389, -2), (-6, 207, -331),
    (13, -329, 101), (1, -167, 233), (-5, -263, 181), (0, -73, 253),
    (-27, -85, -443), (0, 107, 201), (0, 181, 103), (0, 287, -27),
    (32, -394, -134), (0, 18, 244),
)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def cross(u, v):
    x, y, z = u
    a, b, c = v
    return (y*c-z*b, z*a-x*c, x*b-y*a)


def planar_hull(points, normal):
    """Monotone chain in an injective coordinate projection of the face plane."""
    omit = max(range(3), key=lambda k: abs(normal[k]))
    x, y = [k for k in range(3) if k != omit]
    ordered = sorted(points, key=lambda p: (p[x], p[y]))

    def chain(seq):
        result = []
        for p in seq:
            while len(result) >= 2:
                a, b = result[-2:]
                if (b[x]-a[x])*(p[y]-a[y]) > (b[y]-a[y])*(p[x]-a[x]):
                    break
                result.pop()
            result.append(p)
        return result

    return chain(ordered)[:-1] + chain(reversed(ordered))[:-1]


def primitive(row):
    """Positive rescaling to a primitive integer row, preserving its sign."""
    scale = lcm(*(x.denominator for x in row))
    integers = [int(x * scale) for x in row]
    divisor = gcd(*integers) or 1
    return tuple(x // divisor for x in integers)


def product_row(u, v):
    """Coefficients of u^T M v in the three diagonal then xy,xz,yz entries."""
    return (u[0]*v[0], u[1]*v[1], u[2]*v[2], u[0]*v[1]+u[1]*v[0],
            u[0]*v[2]+u[2]*v[0], u[1]*v[2]+u[2]*v[1])


def subtract(u, v):
    return tuple(a-b for a, b in zip(u, v, strict=True))


class Solid:
    def __init__(self, planes):
        normals = [n for n, h in planes]
        if not all(h > 0 for n, h in planes):
            raise ValueError("the origin must be strictly inside every halfspace")
        # A nonzero pointed recession cone in 3D has an extreme ray on two
        # independent bounding planes. Rank three rules out lineality.
        if not any(dot(a, cross(b, c)) for a, b, c in combinations(normals, 3)):
            raise ValueError("the normals do not span three dimensions")
        for a, b in combinations(normals, 2):
            ray = cross(a, b)
            if any(ray):
                signs = [dot(n, ray) for n in normals]
                if min(signs) >= 0 or max(signs) <= 0:
                    raise ValueError("unbounded halfspace intersection")

        vertices = set()
        for (u, a), (v, b), (w, c) in combinations(planes, 3):
            U, V, W = cross(v, w), cross(w, u), cross(u, v)
            det = dot(u, U)
            if det:
                p = tuple(F(a*U[k]+b*V[k]+c*W[k], det) for k in range(3))
                if all(dot(n, p) <= h for n, h in planes):
                    vertices.add(p)
        self.vertices = vertices
        self.facets = []
        volume6 = 0
        moment24 = [0, 0, 0]
        for n, h in planes:
            on_face = [p for p in vertices if dot(n, p) == h]
            face = planar_hull(on_face, n)
            if len(face) < 3:
                raise ValueError("an input plane does not define a facet")
            self.facets.append(frozenset(face))
            a = face[0]
            for b, c in zip(face[1:-1], face[2:], strict=True):
                size = abs(dot(a, cross(b, c)))
                if not size:
                    raise ValueError("zero-volume tetrahedron")
                volume6 += size
                for k in range(3):
                    moment24[k] += size * (a[k]+b[k]+c[k])
        self.volume6 = volume6
        self.centroid = tuple(m / (4*volume6) for m in moment24)
        self.polar = []
        for n, h in planes:
            offset = h-dot(n, self.centroid)
            if offset <= 0:
                raise ValueError("centroid outside interior")
            self.polar.append(tuple(x/offset for x in n))
        self.neighbors = [
            [j for j, g in enumerate(self.facets) if i != j and len(f & g) >= 2]
            for i, f in enumerate(self.facets)
        ]

    def statuses(self):
        status = []
        for i, a in enumerate(self.polar):
            gap = max(dot(a, subtract(b, a)) for j, b in enumerate(self.polar) if i != j)
            status.append("unstable" if gap > 0 else "stable" if gap < 0 else "boundary")
        return status

    def metric_rows(self):
        # Rational diagonal change of basis to condition the numerical discovery.
        # Conjugation by this nonsingular map still ranges over every SPD metric.
        polar = [(16*x, y, z) for x, y, z in self.polar]
        rows = {}
        for i, a in enumerate(polar):
            for j, b in enumerate(polar):
                if i == j:
                    continue
                if j in self.neighbors[i]:
                    rows[("b", i, j)] = primitive(product_row(a, subtract(b, a)))
                rows[("r", i, j)] = primitive(subtract(product_row(a, a), product_row(b, b)))
        return rows


def reshetov(omit=()):
    return Solid([(n, dot(n, n)) for i, n in enumerate(NORMALS, 1) if i not in omit])


if __name__ == "__main__":
    for label in range(15):
        try:
            body = reshetov((label,))
        except ValueError as exc:
            print(label, exc)
            continue
        status = body.statuses()
        original = [i for i in range(1, 15) if i != label]
        print(label, len(body.vertices), len(body.facets),
              [i for i, s in zip(original, status) if s == "stable"], status.count("boundary"))
