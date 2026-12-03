import Mathlib

/-!
# Barycentric coordinates of the Elkies point

Clark Kimberling asks for coordinates from the side lengths and any three positive
inradius ratios. Source: https://mathoverflow.net/questions/311013
Credit: @titoreinaldo

Number the vertices cyclically; side `i` is opposite vertex `i`. For normalized
barycentric weights the three areas are the weights times the area of the
triangle. The cosine rule below computes the two remaining sides of each
subtriangle. Thus `inradii` uses the ordinary formula twice area / perimeter.

The proposed coordinates are limits of a specific iteration of square roots and
arithmetic in the input data. The starting vector is the centroid.
-/

namespace OMA.S_mo_311013

noncomputable section

abbrev Triple := Fin 3 → ℝ

def isTriangle (s : Triple) : Prop :=
  (∀ i, 0 < s i) ∧ ∀ i, s i < s (i + 1) + s (i + 2)

def mass (w : Triple) : ℝ := w 0 + w 1 + w 2

def normal (w : Triple) : Triple := fun i => w i / mass w

/-- Cosine of the angle opposite side `a`. -/
def cosine (a b c : ℝ) : ℝ := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)

/-- Length of the sum of two vectors of lengths `s,t` meeting at cosine `k`. -/
def diagonal (k s t : ℝ) : ℝ := Real.sqrt (s ^ 2 + t ^ 2 + 2 * k * s * t)

/-- Homogeneous perimeter of the subtriangle opposite the first vertex. -/
def face (a b c u v w : ℝ) : ℝ :=
  a * (u + v + w) + diagonal (cosine b a c) (c * u) (a * w)
    + diagonal (cosine c a b) (b * u) (a * v)

def perimeter (s w : Triple) (i : Fin 3) : ℝ :=
  face (s i) (s (i + 1)) (s (i + 2)) (w i) (w (i + 1)) (w (i + 2))

def update (s r w : Triple) : Triple := fun i => r i * perimeter s w i

def bary (s r : Triple) : ℕ → Triple
  | 0 => fun _ => 1 / 3
  | n + 1 => normal (update s r (bary s r n))

/-- Twice the area, by Heron's formula. -/
def twiceArea (s : Triple) : ℝ :=
  Real.sqrt ((s 0 + s 1 + s 2) * (s 1 + s 2 - s 0) *
    (s 2 + s 0 - s 1) * (s 0 + s 1 - s 2)) / 2

def inradii (s w : Triple) : Triple := fun i => twiceArea s * w i / perimeter s w i

def represents (s r w : Triple) : Prop :=
  (∀ i, 0 < w i) ∧ mass w = 1 ∧ ∃ k : ℝ, 0 < k ∧ ∀ i, inradii s w i = k * r i

/-- The iteration gives the normalized barycentric coordinates, for arbitrary
positive ratios and every nondegenerate triangle. -/
theorem main : ∀ (s r : Triple), isTriangle s → (∀ i, 0 < r i) →
    ∃ p : Triple, (∀ i, Filter.Tendsto (fun n => bary s r n i) Filter.atTop (nhds (p i))) ∧
      represents s r p ∧ ∀ w, represents s r w → w = p := by
  sorry

end

end OMA.S_mo_311013
