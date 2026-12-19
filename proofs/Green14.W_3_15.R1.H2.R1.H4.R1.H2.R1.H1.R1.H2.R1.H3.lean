import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3

Extend the given colouring by putting blue at position 217. The certificate below rules out
an avoiding extension. Every split covers both colours, and a leaf is checked by repeatedly
forcing the third cell of a red pair to be blue and the missing cell of a fourteen-blue
progression to be red. A new progression must end at 217, giving the required difference.

The propagation checker and parts of the endpoint argument are adapted from Michael Siebert
and contributors, retrieved via LTS Wiki. The case masks and search tree are specific to this step.
Source: https://github.com/lefttosolve2/open-math-agents/blob/443c8b169eebeb782e2deec5d9961ec4d8bfd028/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.lean
-/

namespace W315_R1H2R1H4R1H2R1H1R1H2R1H3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Bit (m i : Nat) : Prop := m.testBit i = true
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma pow_dbl (n : Nat) : 2 ^ (338 * 2 ^ (n + 1)) = 2 ^ (338 * 2 ^ n) * 2 ^ (338 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 338 n))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 338 n = 338 * 2 ^ n := by
  change 338 <<< n = 338 * 2 ^ n
  rw [Nat.shiftLeft_eq]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 338) : tiles n m < 2 ^ (338 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (338 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 338 * (2 ^ n * 2) = 338 * 2 ^ n + 338 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 338) (hj : j < 2 ^ n) (hx : x < 338) :
    Bit (tiles n m) (338 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 338 * j + x < 338 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 338 * 2 ^ n ≤ 338 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (338 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 338 * j + x - 338 * 2 ^ n = 338 * (j - 2 ^ n) + x by omega]
      exact ih hh
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def AtBit (j m x : Nat) : Prop := Bit m (338 * j + x)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 338 → ¬ AtBit j m x
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma low_lt_338 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 338 := by
  change (1 <<< N) - 1 < 2 ^ 338
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 338 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_338 hN) hj hhi).mp h)
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) :=
  rawR_at hN hj hx hk hm (bit_and.mp h).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 338 * j + x - k = 338 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 338 * (j' + 1) + x - k = 338 * j' + (338 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (338 + x - k) (by omega) (by omega) (by omega) hb)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) :=
  rawL_at hN hj hx hk hm (bit_and.mp h).1

-- Positions carrying red neighbours at offsets -d and +d respectively.
-- An outside endpoint sees an adjacent pair. The middle point sees
-- neighbours on both sides. Intermediate pairs stay inside the lane
-- because one of the conjuncts is the original red mask. Only step's
-- final intersection with the board uses the result.
def force3 (_M d r : Nat) : Nat :=
  let left := Nat.shiftLeft r d
  let right := Nat.shiftRight r d
  Nat.lor (Nat.land left right)
    (Nat.lor (Nat.shiftRight (Nat.land r right) d)
      (Nat.shiftLeft (Nat.land r left) d))

lemma red_clash {N : Nat} {c : Nat → Bool} (hn : ¬ Goal N c)
    (a d : Nat) (hd : 0 < d) (hb : a + 2 * d < N)
    (h₀ : c a = true) (h₁ : c (a + d) = true) (h₂ : c (a + 2 * d) = true) : False := by
  apply hn
  refine ⟨true, a, d, hd, hb, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
  · simpa [ht0] using h₀
  · simpa [ht1] using h₁
  · simpa [ht2, Nat.mul_comm] using h₂

lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 120)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  cases hcx : c x with
  | false => rfl
  | true =>
    exfalso
    unfold force3 at h
    rcases bit_or.mp h with middle | ends
    · obtain ⟨hl, hr⟩ := bit_and.mp middle
      obtain ⟨hle, hleft⟩ := rawL_at hN hj hx hd' hmr hl
      obtain ⟨hbd, hright⟩ := rawR_at hN hj hx hd' hmr hr
      apply red_clash hn (x - d) d hd (by omega)
      · exact fr _ (by omega) hleft
      · rwa [show x - d + d = x by omega]
      · rw [show x - d + 2 * d = x + d by omega]
        exact fr _ hbd hright
    · rcases bit_or.mp ends with first | last
      · obtain ⟨hb, hp⟩ := rawR_at hN hj hx hd' (masked_and_left hmr) first
        obtain ⟨ha, hk⟩ := bit_and.mp hp
        obtain ⟨he, hz⟩ := rawR_at hN hj hb hd' hmr hk
        apply red_clash hn x d hd (by omega) hcx (fr _ hb ha)
        rw [show x + 2 * d = x + d + d by omega]
        exact fr _ he hz
      · obtain ⟨hle, hp⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) last
        obtain ⟨ha, hk⟩ := bit_and.mp hp
        obtain ⟨hll, hz⟩ := rawL_at hN hj (show x - d < N by omega) hd' hmr hk
        apply red_clash hn (x - d - d) d hd (by omega)
        · exact fr _ (by omega) hz
        · rw [show x - d - d + d = x - d by omega]
          exact fr _ (by omega) ha
        · rwa [show x - d - d + 2 * d = x by omega]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 120 := by omega
  have hd6 : 6 * d ≤ 120 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (338 * 2 ^ g) ∧ s.2 < 2 ^ (338 * 2 ^ g)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (338 * 2 ^ g) := tiles_bound g (low_lt_338 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
-- Use the most recent 9 split flags as a context. A byte selects
-- a leaf or a split according to a context-dependent cutoff.
-- In a subinterval of width f starting at a, byte b with remaining
-- quotient u leaves the new number u * f + (b - a). At a split
-- a binary prefix then specifies the point. No distribution or
-- decoding assumption is required for the covering argument.
def cuts : Nat := 0x80f68084e6d9bc31d8cfed3cc1a57017f6dae39ddfd5721ce8a5ce1caf6f6102e6e6c482fec8c11afdd0ef1cb0795b0fedccd963dec65d07cf97aa0865361b8080f2f680fbd0b95b80e5f16fc4c26301f2bbe6b2fee65c06da93b3096f491b80ddd3ea6af5c7a708d8d1d60879451e06b39cc530c68f2703976e8d024880808080e6e64b80d0ad5fe6dfff40d9b78210f6f6f0b6fde38f05e9becf08773f328080f6df92fcd5ba03f8dee608794b2e08af9fc030d3903001976c9f0147371a1ae5b5d156d8b99c25dfc4e026c1893401e7bedb73e3c02f019878a10664320680c7a2c348c9b09304d1b2d80361402c80b98fbd1eba862080c4801a801a808080f6dfdd62e0c5a225e0cfe22dbea76a22e1d9da88e4d67118d1aacc1db4791e05e6ebed78ffc6c619e4ddef21b2772b02ecc1d865edc32d0196759a0452268080e6d2fc88e6d0bd4180c3f05bdbc52702e6b8e3abdcde31019573a203522e0880bea4c746cdac8b04d1b5d9025b472a80b38fb332ae8815809156bc1ae6801a80e9becd5ee3bda522e1d0e12bc89f6c04f4c3e483deca7c07e3a7cc045d492780d8dadf6ce5cac007f6dbef05613a3280b594ba2cc29e20048c658e0568808080dda3cd60d3c08923e5c0d829c3872108d6c6d875d7c426087e6d9d02350e80808d90bf4ddfa87223e4d4cc01340e80802f6780591a808080091a808002800101
def codes : Nat := 0xcd8cd3cd5cd1cd7cd2cd4cd0ccfccbccdcc8cceccaccccc5cc2c0fc11c0dc5dc0ec10c0bc0ac06c08c04c09c05c07c03c02bc7bc9bc6c01bc7bc9bc6bc4bc0bc3bbfbc4bc0bc3bbfbbebbabbbbb9bbebbabbbbb9bb0b1bb22b1abb0b1bb22b1ab19b17b18b16b19b17b18b16b14b12b13b0cb14b12b13b0cac1abdac1abdac1abdac1abdabcab8abcab8abcab8abcab8ab7ab6ab7ab6ab7ab6ab7ab6ab2ab1ab2ab1ab2ab1ab2ab1a2ba29a2ba29a2ba29a2ba29a24a23a24a23a24a23a24a23a21a20a21a20a21a20a21a20a1ea1da1ea1da1ea1da1ea1da1ca15a1ca15a1ca15a1ca1501274378b68483969075e65893073a77b67479b68a75064b00273e7816807a368e75564f8a469377266779568874764800a74078568383468f75965692569677766b79868974c64a9ad73c77d67f79d68c75264d89e69176265c79268674564200e74178768483669075b65892a73777967479a68a74e64b9b473d77e68079f68e75364f8a169376566779468874664800673f78268383168f7576568a669677566b79768974964a9a873b77c67f79c68c75164d87669176165c78d68674464201074378b68483869075e65892d73a77b67479b68a75064b00073e7816807a368e75564f8a269377266779568874764800874078568383368f7596568ac69677766b79868974c64a9aa73c77d67f79d68c75264d89969176265c79268674564200c74178768483569075b65892773777967479a68a74e64b9af73d77e68079f68e75364f8a069376566779468874664800473f78268382f68f7576568a569677566b79768974964a95a73b77c67f79c68c75164d87369176165c78d68674464201174378b68483969075e65892e73a77b67479b68a75064b00173e7816807a368e75564f8a469377266779568874764800974078568383468f75965691f69677766b79868974c64a9ab73c77d67f79d68c75264d89e69176265c79268674564200d74178768483669075b65892873777967479a68a74e64b9b373d77e68079f68e75364f8a169376566779468874664800573f78268383168f7576568a669677566b79768974964a9a773b77c67f79c68c75164d87669176165c78d68674464200f74378b68483869075e65892c73a77b67479b68a75064b9b573e7816807a368e75564f8a269377266779568874764800774078568383368f7596568ac69677766b79868974c64a9a973c77d67f79d68c75264d89969176265c79268674564200b74178768483569075b65892673777967479a68a74e64b9ae73d77e68079f68e75364f8a069376566779468874664800373f78268382f68f7576568a569677566b79768974964a93273b77c67f79c68c75164d87369176165c78d686744642

def cut (z : Nat) : Nat :=
  Nat.land (Nat.shiftRight cuts (Nat.mul 8 (Nat.land z 511))) 255
def slot (z : Nat) : Nat := Nat.land (Nat.shiftRight z 9) 255
def tip (z : Nat) : Bool := Nat.ble (Nat.add (slot z) 1) (cut z)
def push (z bit u : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft u 9) (Nat.lor (Nat.land (Nat.shiftLeft z 1) 511) bit)
def afterTip (z : Nat) : Nat :=
  push z 0 (Nat.add (Nat.mul (Nat.shiftRight z 17) (cut z)) (slot z))
def payload (z : Nat) : Nat :=
  let q := cut z
  Nat.add (Nat.mul (Nat.shiftRight z 17) (Nat.sub 256 q)) (Nat.sub (slot z) q)
def lookup (i : Nat) : Nat := Nat.land (Nat.shiftRight codes (Nat.mul 12 i)) 4095
def nextEntry (z : Nat) : Nat :=
  let w := payload z
  let a := lookup (Nat.land w 511)
  match Nat.ble 256 a with
  | true => a
  | false => lookup (Nat.add (Nat.add 512 (Nat.mul 8 a)) (Nat.land (Nat.shiftRight w 9) 7))
def splitPoint (z : Nat) : Nat := Nat.land (nextEntry z) 255
def afterPoint (z : Nat) : Nat :=
  push z 1 (Nat.shiftRight (payload z) (Nat.shiftRight (nextEntry z) 8))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match tip code with
    | true => leaf s (afterTip code)
    | false =>
      let p := splitPoint code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (afterPoint code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 338 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : tip code
    · dsimp only
      let p := splitPoint code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (afterPoint code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (afterPoint code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 338 * j + x < 338 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 338 * j + x < 338 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 338 * l.size ≤ 338 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 338 * (l.size + j) + x - 338 * l.size = 338 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 338 * l.size ≤ 338 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 338 * (l.size + j) + x - 338 * l.size = 338 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
-- The two overlapping windows [0,256) and [82,338) fit one lane exactly.
def spread (m : Nat) : Nat :=
  let v := diffuse 8 m
  Nat.lor v (Nat.shiftRight v 82)

lemma spread_at (m i : Nat) (h : Bit (spread m) i) :
    ∃ x < 338, Bit m (i + x) := by
  rcases bit_or.mp h with ha | hb
  · obtain ⟨x, hx, hmx⟩ := (diffuse_bit 8 m i).mp ha
    exact ⟨x, by omega, hmx⟩
  · obtain ⟨x, hx, hmx⟩ := (diffuse_bit 8 m (i + 82)).mp (bit_down.mp hb)
    refine ⟨82 + x, by omega, ?_⟩
    rwa [← Nat.add_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def reject0 (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 338 z.size))
    Nat.beq (Nat.land (spread clashes) active0) active0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma reject0_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject0 N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject0 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (338 * 2 ^ g) := tiles_bound g (low_lt_338 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (338 * z.size))
  have ha0 : Bit active0 (338 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 338)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (spread clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (spread clashes) (338 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases spread_at clashes (338 * j0) hdiff with ⟨x, hx338, hcx⟩
  have hxpow : x < 338 := hx338
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_338 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma packet (g rounds height code : Nat) {s : Nat × Nat}
    (ok : reject0 218 g rounds height code s = true := by decide +kernel) : ClosedState 218 s :=
  reject0_sound (by decide) ok

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma via {s : Nat × Nat} (r b : Nat) (h : ClosedState 218 (r, b))
    (e : s = (r, b) := by decide +kernel) : ClosedState 218 s := by
  rw [e]
  exact h

def redStart : Nat := 0x20500000000000000000000000000

set_option maxHeartbeats 4000000 in
lemma red_bits : ∀ x : Fin 218, Bit redStart x.val → x.val = 104 ∨ x.val = 106 ∨ x.val = 113 := by
  dsimp only [Bit]
  decide +kernel

def blueStart : Nat := 0x200000000000000000000000001f011001000000000000000000000

set_option maxHeartbeats 4000000 in
lemma blue_bits : ∀ x : Fin 218, Bit blueStart x.val → x.val = 84 ∨ x.val = 96 ∨ x.val = 100 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

-- A forbidden progression on the extended interval must use the final point.
set_option maxHeartbeats 4000000 in
theorem finish (hclosed : ClosedState 218 (redStart, blueStart)) : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro r h108 hp hmid h100 h106 h96 h84 h104 h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbound : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbound : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hsmall : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hsmall⟩, hd, fun t => ?_⟩
        have ht : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases red_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h | h | h
    · dsimp only at h
      subst x
      exact h104
    · dsimp only at h
      subst x
      exact h106
    · dsimp only at h
      subst x
      exact hp
  · intro x hx hbx
    rcases blue_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h
    · dsimp only at h
      subst x
      exact h84
    · dsimp only at h
      subst x
      exact h96
    · dsimp only at h
      subst x
      exact h100
    · dsimp only at h
      subst x
      exact h108
    · dsimp only at h
      subst x
      exact hmid ⟨109, by decide⟩ (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid ⟨110, by decide⟩ (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid ⟨111, by decide⟩ (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid ⟨112, by decide⟩ (by decide) (by decide)
    · dsimp only at h
      subst x
      exact rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck0 : ClosedState 218 (0x8000020500200000000000000000000000, 0x200000000000000000000000001f011001000000000000000000000) :=
(br 70
(packet 10 7 18 0x54af6174baab07eb2d6053e1128e8d4ba3a1938518f5f86d23461dc56eddb95d72b504e4676bb17a4e112e6abb235ac782b76a831bf0457cc7d4751fadb30550eceb8d2faba87ddd58eded2631d349c87affe8f1d4641b3ff1891e829b1b2d4c20cd8e08fc2cffa9698baa05bac1f247c79899f7530ca7acd9196c39a90e8157a96960ba58f6bc1400432973d0df74cd4efea346a8db3f723e43630d6a55e2b685aab0d29b542edf7a56f5061f15289deba3ab0410dc40f82f1b1f1fa32ec872c25db3aa8111edb7027d3e9d6b9b60f8141afe14e5d140ec967ccea5801efeb1539b9a6134fb834f346d00534aacf3bf606b3511ee463ad10f322d92521fda97d61b95b0bc3a144673f0f8eb3f82b1e45b4f604dc038e2159bf59195cf66f81f3d73aecd18e3108e2cfc6dcf00ef405dea295a99d497cb73381c7c10790f30caf45729311b63fd46bdd2cce4b6934ac3caf36c413b5903c43dd83f29bedb54b2200cf9300e4709c9f2685c0096af2989670e065f935cccfe3e023152173263e8eb3edb1fa8f0dab2012dd5f2b1e86763b0f4a46b8107152bbdf410e37d77c7bcbe2e04f00ef9b79783f2ba9faa46383c05b87efe7a93e7b07b490bbf189b913bdf54cb8926cc4ded49d3a5d3f71cdd46d74960a7396a13013dcc6c001fe06687726878e4a8d1b05942ea55b7622c0f3bfe9a3f4c654433e7409b326ba858bd22e20041c7b08af6e21969ba2c3911c0963aa7cbc617f11a5aed458c8ec94ce02d10b7c8784ccb4c62b8d13853cf461eeb7f2763f8cde023a93b687537ca220e66193eb2295f936fa348596793ff87ff431a1adef61ff622305faf42def7f1b756c5dd83ede9af35d27952876f77c69cbd3429e75f5f128f87c93d24c420656fb5f55da3aabc1825d5e8ed041d9c70b45aac3599d066e9c592eda346522673b4aa534f4424b8fabd1f93df9abe7a67ab055771b08fff1694bcbfe2ea7bc975d2f589e027953deb02d8caff3a2c9ef96ddcd1bdfd8dfb0791b6e9108ea0d9bba5f98db35a96c7624a4958555fb6e8e9f6062e8818c063e8b0cf0b4569d692cea02125bbab24fec4c6e28cb1b1100e35843da4e96795f79f1949c0da8a0854e220f840a8e40087200a5f813c9d7a4cd161c6d6c4129cb450bc13496c58b7ae9567c4ec7c736b42ceeca1a8a30ce26a50b1e92afc09fb45d646fcd4a8dbcafa59a1c0ff3257f3c5f8254210927fa82f5410b86e79491b4abf126d9a91c0bde7c491948b4820536a133f2dfbee70062bbaf3a82e74c228dea41efc7db7c5713b3d3ec01d54053916985b6bc0485f4a85ce418c5cc3595e439d74b2313044ecc4cf86116c862517e29b32906072303e44ee40ba20e40996db01cf4a9826b03e707a1c1c435793fc06093d7663c8ae74122aad8fcb02acf07d04a19b5dfd800)
(br 126
(br 90
(packet 8 6 11 0xfff4bbf094014fc054c79de12908007278fc170df0c8091fa12dd63fad260b9f828cef42b41392f739a81aac4fd5271286e3f3094a69f82cf8aded0b3e33fb557c97c30a0fc692f50302f32ed94b0afd060fac70b0be5650687ff335fbdda29372b4fdbf8978dcb12d76e8771193fc816b1d04a253edc70a722b599f7a0b7871a835113dce2bbca18e4b7811a00)
(br 85
(packet 9 7 15 0x1c45eeba5f4ba629383d192c6033997b2f64556301cfaa2b5e0b6d3a33056f30f0069547633a1b1a871a9d7eaf6fa60a43971fd3491b03f28755057e5cc7029f407dbe5caf84f37379abd16d470766b7eea48fa02753e191221f2b9305485936b57079d2c9a69e074bc6e11ff7e47e8884a156220906392afcbf6b297117d297a46dbc11049ea52f629adc7868ba6d6a6729ac55a7c05eb8c2a766fe1513867c1b243e5a4a8f1eaea1ac4c23e6efe58ca50213755cdf4de2acb33c03e01fb84334a987b69a71171545afe32a9f491c755ae3895d5335da22892a067429a653e041b567bdf095b3b233567f619c4e670e73dcff064196ee55df1dd81c41231710fcfffb129c5503c88eaf4acee5f111d7a8cc5af9cb8284ce11aa9d4dee20cea4ac93fd0be728ad07567abe9913002ee2ebc387c1725783cef68cfbac2b5205987d8c388fd1011c1b463fd6e4fc79d13b15d17197b157ada1fea529a0ade61b4c8b3de4b799b013c1eade458b289abb4371ac57e1e35dc4f5d47319388932364e9544aa28397b6c7411ad6a9f7abed05140c6e017a00)
(packet 10 7 19 0x563dbf4d6e143f1c61cdd93cf4dff329f261974c84d2ce7dbfcc69d1b8b8240a0782fc37dc3b793ffc38f942ec5d65645fc0643759a0fb13f0db43b432aca8d7382cb9938b65dbb1aefbd9995f1f58281d2dbaa1bf08946dc6d602e9e73176fa9e216bb02e9bb91aa46d74b1b5de92d0f47214c41859f31a00eede11ad51d2216754929e5398ca1141761244cae7f3f6ac3a380e62323589ca9046cdcc2626955e3d686a64ef7d8349934689495d5aeb2269d5c4d2029dad215a23ea1e50025f8cecb2d0979c01b8a4d7d94dce541706588dfdd1366223ff942c49ad8a21ed3f095f76082fc5aa2672076dfa22552c574ebd92b6b9db8e21272f71d1067beb4328487d131b2f4496dbe25d3073948ef214d6756bb3255fbe7db0c507b3c9155211bb1b8ce75da7cf7dc42e906341d72713700b7f96b7003d9e2b8dfbe1ecddedb876001aa5fe79cce0b6812c77d6a31477949eb6b55360021c0b995903f666704cb0e676eeecf4b0e5c12c6f80440e8b6596cb1fd57d64d50b06645a1ff62395bd296c811680af6e0a06a181a9045dd35bab79f26c3ca89b62e35f94105c4237505c18c9238b38045f0858e304352bc5d6d9b6b4d90f0df830dcdc2bdba8e02febfc96c090a7bebc9a7dcb877786e6d8b9f0e2b01f1b17c363991c579bbda994149715522bfb7e62de719ba4eb659fec7799152d912898cdeb317a0c7c36ec98ae3cde6065428e5ea61dc03884f532b5f59438baed5cced1a233b08a06326fd7a1e9a592a0d3dfdcdb7ea460f431c39d8f426755a696f6b456926a70c8251bab604320079f7c87c5e39226ff4d256df68a89c0e40aee2d64e7e034e26222bd7503c9cd94ba99d5ae8bb52a74028e112f30cece1036cfa65ae8be5c8a9c429033bc51f6d39329a872de767163d96b0febcbbc18d86b4a4a240ce168754f89c3760d68f8d14d6cc550247fda1047ea6fc932815b6434a72aa88409192a45dacc34000)))
(br 140
(packet 10 7 18 0x18fb95913e2d10f1721e5ce8203a03c85a2b497ab8345e527dfa0258fab7ee2afd1020c5f5d0d6cf73c33f3d1a1f24005cd72f0220e5e0581e0cc216cbcf6d836411c16714199692c4e50c041110fa876a92cf3cd15061f77a205d6fba46796ad01c4e86e6f4dcdb3d16779c5051ec5d310e908c7b92cfd815d2a14ea2a2fef7655b08cd6154c795c207c325f10c3ac49c6e2ec13b7e2d98f3003e81928696d9565df5b3c5f739f71844f7cbc3944808c43ad944bdc63a8d90672e21b4771aa67d35ebb5a4bef3edf61513f5808cd67cda60c419c6b6cf5ab77dff72e93989ada04b8132ce2ce1bfb67df3057609e424e398cf7889d59926fc517a9dd18e34f749ec7b8157d5eb29bcf2035772cab53321eb866565d95d28cd2fffa25a381ae1f24be64c008354d6ced7f54f8d7337fca769e08a4dc2d6d59afcd093fe9cecd9bf9c8f885ad83fcf1c90add19af6e1c79192b0094af23d7685c4e316588b3a9fc4956af1dad37a3f1a2a3925876862567c1bf176fb29d688e8d4e8f659b933a747c4fb2bee86d92bdea936a2312b2b1d0449a91deb1ccf0aac0637b9710b31dc071e9f2ace1f6b6ac3504752b9ecb1c68721ea53370fd145b843d27fe104e4e350cef8fd110843006d431bb9b5598fd6da134c7f5d5797e040345c22485d128510e567143e1e7c10443a8b8c76d25a6318aef6af3258d0922a78b8478a3af21c52e42923115d40f99abcd43f06d7a6443a444a97977046a4319e3548999b03c909168b1db9a2f9646b02a01bfc2c8d18d045f68724fb1bade95eec922422fc197215983d65b302cf748be8c59590a2ab30d40b6a18f6ec4f0005c2e9edf505cb16d8fc2ceb822e6a19c46cae9f5e801ad712cd7163e07cfd6297cb871fa2862c2b80831e54f8b4de1a9dbc075fdf7d94634a4f4a1437aaf0190331393567b6fc1839d7e204339d63173220e7934f0611c9b95311bdfc9e85db9deb48b1cfe218331e0ef37fef43980b3d5f04c4b77998bdb94f39cb569e3f231d8811b72a7954b61f8de2a1009c7297064ab284fa2854f5f3cb944262a44751f470b664016e47690033c402a2fee0090d30a63b42fb7ce887db8541ec31963e3e2cf07759400)
(br 98
(packet 10 7 18 0xc4364c15767abfdc034ebf00a3e9737fa68a66ed9034f0da9ec5e58319c9030c8a0c8d1d71b1cad680b57f9ea7c128ac72ef36fadbccc1deec41e960993fb888aab3d542246263c3139c9dbc04f6a1f2140ecbacc10f469dd06d366904ef49bc3ccda1555f88b1b95eb8ad2834c070b14bebad262a88c8585690ee406ea3ffca4c5e7187fa82fec8581f076122c9c70ce7a5105cbd955deeaa44fb03dc25272274ae71943d275ac6ef332d3de436d8a9730cca5ef371b158fd8ee52c7d63e05543de1f4902ee0b3d6b444b37d03bc6a806318198e1217f62ba6a2cfd169e2f049ab39f9a493a33d2df2ffdbab501f01678dfdd123e0704622062c549e3431b54144f1e8bf4bec5af49021cc407db77e6a4e955d2cdcbff6b69886660c4dfbee61005bda1d1f2e2c121249090df2f8108be4fe6205f5b7b434e02ebc99888916b1b70a3161499287bb41e9966e0c3b00ab3ff62f1f7285ba9b551b24c621ef285d31c527b91b33d4628a319ecd4a4b96f36561aff1840772f8cb8dc7201789cb0624247d292dae3ada5116b513bedd52254d4da2231ce9fae03051f3b4cc3f52cc85337ab28f12441127ce3b24678f534e9543c0c5974ba23b3f38d73875f527b91d2d5834c9cbc80beb3e46e2efff446680b00a5cab12fa800491e8c259cd4bc6a46cbd36b66a68ca639dbab19fdc5189d55e303ecb19be249c391253d16eeb553bf24ab0025ab4ce35c8b4b14c47c64d9362706b2c4199d864820293f795726c1eeedba15164dd15a6e7a330512d4398059a20c3e67414e77894b1c1151f15940b208c02b459473dfe6da98235b8ce0064f1b7e4c33c00)
(br 147
(packet 9 7 16 0x3e465e2532fa337d8fce2b47f72626fec94a193cf8171fb4c94403f3c8cfcdd447b0811fe8ee7f0a62069dd59e32b39755ea0f51f4bc73d394b4c96156db553277aa11c3b4e462952b626d47b85df750c5741420551fb1b9ff6b2de00c72df9e2540693ce3157fb802a87a8a4c0f1d4451c948808b08cf7e8c7d7fdb28cd4591df7aef02b09dc28cb32738480c3df4fe01aeb5d3f2a4b8f20790f09435f3048505cb20710aa9c27db4ddaddf0a8d2e6c947ea76ff8f12f4b83a29b90f7c5e8f2af18a2e1eda690da4348cec657fb1f3d91ad7b0de36795df708479ebe8d836db87d322766efa504f9ee4c9300abfc28b421141aa9d6169db91d907570de7b32d24e6c2bc270cd4d7c648868349dedf1a4450907bb3859e19cb6e5ff46fc0820e3307cf480387c51a23dd28975f8048abbdc67b28ab2531b2f3c256ca4493344cbb172923a0d7c38cc9683123e2df59ad3d0dd4372163954cd4eefb606f53ff63557a1423ebc1b7e9241e06725085bf1e2c700cea602d8b5891b3e9b593d20c69226b7527bf0335969e54d381c75c2348f1efbfc1b02aa5d7db4cc8b21383476171bac5b83a3a064819151a0a1d0606315509220d4aeaa300382af78d7ddfc00)
(br 154
(packet 10 7 17 0x63808d3125ea4d0f9a5878d4ef715d0308195d8af7b35880ab300bc8b60630002a902fe67ddd337f5daf6f0055c2ec24eda9d1ac4f60e2b8741d20d93fc18c17946ca59cbddf556e0446b69a4cec389b8904a3526a8068aa46383ae7c4bf8b53551c15ababca1d1c31f42ef1516df935f7f8cf4983294b4ba73e2a7b66558cf3cbe522b55d4aefc1276af507a163b6b7a67b1c63531f361134d2d0faf89f8c498531a00ab0ee4e119ee44d20ccb39cf4d847ac23a7161088131998098fe69d22e40aea53696c6ba1696a10649eed4411c7c911a8868f26f40b86d0d55667993c5a1c278262f7cc20a80125e112e658e2f2f23405be6b8aedd34cecd579ee3074abbc00caf04545b890590af64071b47570f320bc483524d9e2c70b6b8947b71c658b2e8285fc2e525244fafc4f55bb9aafb70b8be4f5556902c4aaf15b97a2a3b46dfec7079a190b3799e2a64dadaa7866a48790d2ef6c8e93fdad3626cb01da4e3824ea1cdcccefd363502d2d2f683ec60b791426bffe22078c91eb507d859048db3f2face92c04a52faf7d0a334d17ed0f10e0fe58b4c75a6c3ca8c4d8d4aed4de0b58aef081d20eac865baa6467bf3aa140c772a466f9ce6b38e475f745e52e1cc0937e57e569a91b1de8fb4b1adc66960963850f695fe425b27bb527dda1330a340b9809b35b7d586f6a1d8c7b30be0cbcda4bd8cb6c360e4afa3c5ee07d56c5a7b3e8520aa652fb22bef5af40664cbd4677c5460167e2d2e5b77ba57cac9ae14d08b057f20ba9920d88bc44f86de9fb6df9589de9a8320dd6e981eb98e8dbc518382db863c2d45ff2de5520a2c623b38436958eabfb4f60902f3cadf018d54ca035cad51735a67efd2dc49347316dccbeaafc05931039967089f81d7923d84728e3813a9a3db89eb9b7483fc0a33070cc7a9e202bdf8179754ec16f37c3e1df7fc714b4962fb60caa7ccaef5d339098f2d1dc219e4a2953efb129b04dc0035228a19c18817714d6d04f681099baa08bf0ec1a4ad1483a7519ab11e33599a0284a3c26a8ebdfbacc7f6789000b46286dabb8378677ef9e5bf238197d6f8f58c600acedc10790d32f9c00fd1ac614baf4ace305c6d0ded616d58094aa1bb514755654f1e5c6671a75b6885c200)
(packet 10 7 18 0x1ec507e54f0e357ffe9c659222dbd78fc718d476489a489b868f25df70fbd3c1ce14da78c76e663f030488f2fb45b5a07643a2afe02cd5b909e7b3838ff9f481d848bd6c86bc536193d8d8346ae4675e9f504ef98fcab15c916ff87d8f32deeb81ae9e155d12cf088c6c14d3b10ae867d18407340a24417790b1ed1f3f90e4beb3d58a86e633c30c3ff4cabbfa6394fd1557f4c56303ea520d70dc24bf2a8821903e16ddfaf659c12842c82b50c0d242b2adfb3cdefa624ee16cb3501d709a5d0b4949bdfcccd6388f239d8c62be7998076c2d291a3263aa82d7576db578e289c921be086eda6662b2942b33348235196f061f10569d9b7f66736f6d8d760f1b08b926b7bed794e82a54d5f6aa45074187855b48b8fd91c51d91809c08d52ac29b7dc77d522964b8e2029816b8e724bad1f384e7caf5c1b73923f1b91644b794cb2d9432e249be4ffe7412cd228a5a9d88dc0d85de96b25af7da6cd5b2794c6a89bfd339fe88fcd9b434a244a36705583c2c29371efe4679b557fb8377cba0864004743654fea15336126b1b8a2fed2bed9cc17c97defdd0810f883f69238a113d8b29871e1e09f5b77771bb10bba7cd2d8c8cf595afba3a5a044c32263d38f41b2a30675b84d52865845b4fac59429739b1ba6b73fcb44de17d5eb69177a4f92ee13eea214f1f462d1d01c155d0980a7347ecc4fd967ae42763782afd8f930e3c2d2c11c15719b4e82ba26af03dbd16a9475d431c2ef00f56ca5d32b155bf7bf66656c9beca2e9b9f118e6d38125272ecb16a14ce4a7d7588933ec293bb2eb7514e2e282f676dfae43279bec70967532e7b05b6e4632b13bdddad12620b4efd02aa89ff0539d003e29834f4509ebf6a237f6b0c0eea9ad68ff88cb52d16380c872c4d19c37b25b72c1bc366e4fa1245146629fc8e0bf8742f8b1965d08e63bb9fafa001bb86bedca100d956b103fbdc682c085cb7568093c4b321ced0c2e39e7384bcccdbf3c3c56ed988caba54125756bc96f2c2aa94db950beba8b3dab38c5c8ebe5823d5d1ff22c5640b9e6f96f17700f8c35d6fd1daa9a37d52eb714452f9e93d4c08e66049a24d752096bcb89bfa3501932df71bade82600)))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck1 : ClosedState 218 (0x400020500200000000000000000000000, 0x200000000000000000000800001f011001000000000000000000000) :=
(br 132
(br 139
(packet 8 7 15 0xabca73bcf89176fde1723976281e74919f1b624ca496714f4769ceba0107e0f6363df37c50b2767da3989a4c3a1b4166d29f969b9582e125fbc332968092b6f84171fd3ebf41ce379f84f9e808c8a9a24c6bd30a97ff396cb2ee5c051fc3e72b2122dcd5fcfffcfa8b7967c60174f69dcecd753f89fa1b5b495b613f5f1121a028de6ba7cf930a31152a99ea69da143dcb3f67bbeaf632169b196fec9ff82a875a0d93c670a3be877dc4ec663db78055a78b0fd95ae4978d1b3f6f59f5ff7caff7719cb81687628fe8011fb204b2a97e5b7f6e5d30d9ad8281ca6b5b3312198dc933b5bc60eeafb58f76c8800)
(br 123
(packet 9 7 16 0x26b4a9d1369499df21eb127d28191ca55918481b27f7eef5a64a05419eec904a566b1f985ba51f088e897c53d91bb41e540e3da96e7cf8a04a950970dc4b13964e56757966032012adda6187ac17e831bd9afe8ccb8dd5856126b45136b44f88d1fd151e715c1e5d2ddbb0e73292aa58c54107486a5dac7ba932a2cd1fd78bdff0e942d6a4d31b2f79a074c25b5fb5f452b282bd5d39faff90e168ab38cbf4977ee62561ea30a72e0523af51dc948457bfb659ea43dfe453c023b22c9d6fe54ac7f63d6b0bfdcfe4ca6b1defc333d33e9c3ca6a9280ac138db6b26a7f9ae2987b1e6d9746760e0bae5a14881ae1f32e698310ba1e3167c1b8f1a367b0c36285c4c53ff2cb3d705e42bd2f8e1552616b61f0a5b8fc88038b445f245871d4e86c4e9b95fda012b02f3330a827cb4851858f8383efb75776ffbcd073deadf6c22011e5b44d329ccf48267c32be4acb7dd9cfef27af7100e703f14d06f536639af6e20879349479ebe9fd5d185375102d234131b41d727800ce73103d4e5f189091949cf0d547404128bb289d7ddb2451eaef7335e352a22bbd74821bb2212e30368f19670debf35b83616a0e2874493c196176f9c04787525dab428b0cb477d0f2d7f212f1b728c7ae37daa50b2d145345a5b6e2de7a19f17cc41835c9e6e53269db28d2250d88f355d8fbbb24ba600)
(packet 10 7 19 0x8faaba2052aa27504a7d2951176e966fc3d99b4c8a8b4b271c274ee05495039189aa16c1ef34b4f2f7078db59ce9fa52c7db688668742bd8fd65a53662a4929872e44c2ac64da900d77ff3229f899435686282e18f7f598fe074d5f2cf01c9375da21f784d7b10f086839b6d5d93fbe38e9f0a36dd3927da81e27f35fb242b66a65929ec8c25207b6ca3f8a8857dea74972cf0d74e42bf6e9ef1d80975d2dd9a4a6b1895f856f2e67aa92384e6d726aeee82bc7f6ca2ab2c6d7a4f9ec9106a790286140474d05ef6111a2e5887c931e5f4439cd60e144484e1245c08526567167305004aa6dbd279b7453bb613af442219876790796b91e527773ac723d2e82f23be4de21011c004116be95a165c55ebb6647a0215c5f44edf7ef3605ab93062109157a912dad0b78b7d1c8ebfb552000e0ebcb7c2fdadc49f8d9e022836926e3f58c9e250687822ee0017fc8c51739c3d951c54423936e4039f536821594f191954830a357d7e2050c1e30fb3e3ea93a6a583473dcfac44f4d74ad72a1de5e77cc166548b0e2552c8e3e4af00348062577a8f061f84ba55247ed6bc18b13257eac7bfdf0bd43e4d6a205194404692dbba8979a8b6043638a6a6433f657d2b5b6b9b8c7bf90b187482e90b769a0b2ce200c0be46575a80811f4e3db5e84a60803830ff4663c457f377bb6a215675ec94d0c8b72d70f0b49d37e30e8fea2e39aa041cb3a949c84a35ce31cd8a92ca166082b0cec23d082c8feb4b123c6f374dbf6175ca61481cfbaa9d41aab6a251d0c90638881543ca581a168f715c4569df851011b3d4365d1f8ff63afc80a5ba540dd8732a310b877ae5219f7aeeb0727b183df3963f0f9b7d3f00aae0a3226e6fe83203c70e51889c5d4ad1bf7d5f593225106aa934bc59321fa712c2b1770d0a6e4d27b92e42e643805e1d6d7b0ba5dc2d8fa6d9b82b2dfa30b2b9d6448e7cbf731d2379d97e5c174e440a5343ad6699bd64fb1f27b8ef1dbaafcd44fa3f94c3e79a3e6f3e9856358abe1e884ba6d213922bbef80082ef0450322b1b809bc7b2142d387f314464cc57bbef7b028725c50466c324c9c6e9feacbdd2abcc21751b5093744110f37ac06f997f5ed69b7e6ea0372fe610647bbbdabc400)))
(br 126
(br 127
(packet 10 7 15 0x1b4b4c932ecb7d955d7eef48b8b5cd2b667ade48e98110ffb93a9703ca63a61c11658b075e682cc76a9f28b55b28af39563aa7da86a2f8f4cbe0ce3bb93dd11561a3fd3c0388ce958a8392c31304cc64a4c34bdb2cf299235da86e1d16724295742098d8c34d03b973b5b9fc62045c9848501525f5203031c316a35266660bb5c91011ce13884565f1bc62ebe0f7c42fa98d61dae044712fafc676152945671ccb7b4ead466eb7ca31c94c2c290c219fdc059de5d3da12d5fb5b58edff202112650e10998943582cc88a77a214635eeea7259904859809df629cbe7d32cf1509507ccf8582ce7f7fd56fe4f67fbe8b34b9368eff102f00aec330a940bc876ef80f35d75318796c2c1b4c45300d01d85744abec45b11af5fb3c7a14f73ddee6b54e57d6f7f3346baf1f335b0f23988b38e8c330a95a69929c730eb73e6fb7461ec6e434232c135c5fab9e13b0c6b8953a36f446089e10a9a00b8da41bcadfb376ada791ce2fec4e66674e393f6fcf4ae7d282d855b131c1ed4f7db545e17fb1991134e952a139fcb30b21b18070c1b9cfd56f674e9d600cc5d6efccad6d99134be305da6696f2d8ccce951aa16bc05df05f04a23ef352a6159a476715add5eb13db2600574f0f54c24c07674ec7aa201a459e00a41bd49623cf861c774f0605add4d5bd78a1468e1cb758cd3f49e409247bb0f47ee8d5df82ea7ca92f691583b85a2b14ba2ddfa46f4dc0d104cab6ddd61388840493b69dc34ca31c75545bebe9d9ad2afedca385c9375600)
(packet 10 7 16 0x19e234451c58cc4e33d34c8f0c0f3b73dd17ffc7194586c121ded0124138995b33596190f327065df3746a5cad51cdf14f506d70a24e5cde6cc65684f30a8b6302f1ca0f5d10fed4c9c68cdf8336a73840e8c4f4600cac67ac45a2323e0ca189cb9a8fc40c96bcb84faa05dbcafa7fe2dcec48c1fcceff983a6fdb77eef799f3a9e8b98a28f54a982ce8dc5b8c3f98bfed5bdab850dbb39a86fd91a4524836301c02fbaf3efe00ad575b7a9edd9c13f44e167586415b3f6434870b1db4f7949e85f2b65d5520f18b7329489a2049182f03f6292624fc9c6043ac2574fb917acedaff3ab04362b2ab90d82e023d2756aba5e955993f2ad27024e76d9ba29c85c26926296e3403f3aa2f362c74b330e5ea7d2c35c5c59d2d1386dd96ef9be0562091aefada149878da9889726394b8cd7763e8fea92affb80e246b838d456adb42e594df0a360588f4877ffd6861b4d920d1407f205269cf41b53f83679328f4f492bc10c155ef96872bbabe9fd5ca14fa325c7d1800b12edb2814f0b69f2f20efe21590ba42d001d5bbb88d778bc94eb39995947e22f4ed107a44e9f183f64161d10bf58c45969ef0a69cef0fce30801fec0c95c7d7471b8d06e198f7a5d32a91ca129b580a6fc8e2bebe232502e5e56b86680925b443934fe57926d7e5b373b0df83a299faabf3f6f3294ef7bf3919d53a0d4960ff60c95a63a2c6fabf74c0f4464ce904fa2e2aa6a697abe8620e4b8b3667f9b18d51a4937e796e18168edc558e3840be1e22f84e6865e4921e1e8db07d633c4418ba4a921f714ed3111e101432dba89e4c2444a49dd4d27ae2ba78bd371082a55b5a43eaed879a326b47b655f0dec0fdcdaa7b1b131d64de1e0ebf928eaaa546271d21ed279a62c885e3c40dfa60da733ebde2abb7430396c07275e6e6295e6cc8dbfeed84d5ff58d234fd0ed334b21304f42634c9bb27bb9fcb31e81f6b1b3a1c8ab3737b6084c34f7b9bce063750351af51de7281a45a60e42b3635229502ad22e191a7a35bdc44353f40de2282c98d5c6221d646f05155167213de0b179f249a640ca1b9f3f7786bf51b3b6f97625c4f1d503198cfba69112c252219209434acf892c67ae4cd1789c4f65e910b08526b44d4ff37eaf9c2feda7fd6b72b575de18492d65d416dfca00))
(br 138
(packet 10 7 20 0x44091330da4b9175f9f9364111fb72cdf0f1ed1454e4cf31592ad3ae9393f21e93c665d32d3cf4cd58e84e9a60c1b769927346f5a805178fc10878e1285b98db7354eec79f2bf1a726a98de87e4f57cd10962c2fc8e5a52342db0b22002a53b0643af8d8158741839c39b4720f697175da0ec0f4ab67627c51ea821e0ada9116a3597e853ea67b571f142bfb3cd41c9b1b0ab5023503b0acc26ea16931a71954e52dbaddc9da31d241b8383e79db73cc9f6f0c26f32a6d5721659aff68812bb234538180c7aa2384adacedd46d15bcd8400f5811c5256413d150ac9cf63537898c990d1d2ba7f6670b42cc888a9699fa3e3f25c4723cdb4e6cd2b8a38cfadf549d32f81f533d1834cd0458dabd8333e89965e8f785c52b00246e47c583f6c51d0492af2e523e058b04a7b9d7150d924b353a500db7c5521dc19ec45895b2496bffc6b970c3a45903138314d64db9208c13bcab6eb843c111848d624695c3c4a94b4d93b62ed6ee75ab0b46ce17f19ae35879d99fe35a2f75251b62d8f69cea98be11cffc365b05e29d607397988a70ce41835ae7ad55a218b9aacb1967f572f54492cda2427f28b2ea298b246ac75cb814479ea28fbbc6bf2e9160bb5c0b10086e43e0ba041ac5dfe13da07dbe73c30421bbf7805f4c83546a3828f9c54d66def66c7cadac07597041c997dd08b1219dd756dacbd78490e4f272081a644049bc02829b0664f3edafdb2c40bb7302108fc5cda85460497306f73fa3d4054e72e9e27bc00c7f4ca2222c0efa7eb43ba5fae92c7463dd36ad290c5002f04152a0c5b323350d425fd4442840fe11f3db13bc507d88bc58df959a987d9f7381d06664cc2a0e5021e00fa9267e0c84af76e799a90ddb49eb6099547e0d8eaaa07a6f09895954199d6c0887c545488f202ec1edb27149015567adcdc48e47b2803dabc40b86274547219d2bd9424ac27912593854d9071b9a502d9a34c4286786c14ba397d844480c40b12fcd7c7941804c69252a7c0a963049ebdfe650cba99a01c4454a167ffd29e76ab95749b3e4e2a4f4e4e9719e99a8ad3f340066d90c5bd251f8d68f25edccaa445f962a7d9a1a511f847fcede498e9bcb0647b6e323f74cd5ff4c2d665e52ded30596327958f378b5bf31a62b0ab7de92d57c397c6c8755210daa74a7712782c5a39f887334981c067d4259dcff2f5f85ade408e7074ee2bb12153aaaf8440835c1a1e21eb8f6b13646b7fe79609b06b61348bd3028690fbf735f90309c5f4137c8c23650c3fde13019b99a63e411c6921089a93acd140201140bc3ad6e8113d28fd515711eb75401dc7a2aaf49eaec9cb7483a14e49f0341571a904cda2fcdcdc3c1d78ce416d39c400)
(br 123
(packet 10 7 18 0x546e8de0b2d22248912bb5eaba253b9117235174428868f73ffe96736aff6864abd47a888dfcbc46db6f92408f5b4caa014dd10251aedbeac26e8661a7f11cb2ce441f56e4f04307678d8002a4befb76d08695db5acde49a7d999619d8dbb26afab88cfa4682aa77f3b03253fd2cbbc0b0865fbb4e81d56fb25d10b6af22ea463f6ffe74766e23b948ee3131d0b882434f54a959a99b5ab71e0b1ae55373b077517d6c68257732832cf7461fcb11a09d2394b997292bdeea65120333ed7a3c2260a65c10815bc7537339079cfbfd126311e7c174ed97c9897aff7e18948f2db52df51cd044149d536f5cda5b22ab02f76d4848809cee1368ebd9371305639eadd8639f98bea4bc9943e9e16ebdb5395d2f3052c948a85ccf0ee40dc873dbb71279ac6312c72a013a7529c3d70d2a48884946bb2d4a7b6cdaeb8723068f7dd22f9775d046b85e4749235bd231cee44b10cec4f8dce920194662b92cc620f34c27cf9aaedba7c6cc89d03323aa6858955395260f5168d1b15f54fbe90b878951e044d6316dd71253c517378e94faa02d64857ef1f81d08d70ca40af79533a608c50110875a9a783116b0aef7e7b0c0d50d1e45023f5eff03a2b7f712fcbf275db69666d717857706303d63e19bb997c674e5bc9d96e6270a5797dfa95fda285a569c0f8214e8e46d161c6bde70b234112fd3b81c31d6481f9db937b931d6ce9ba9818a0e7db92085ecb7c50377cdcd3eea24cf3f82d7e217d4b673a537b8c7be75cc565c9851196c152d20fde68f5b6c3a4917e4ff2d21c1a8f4580dcf4a0a61a7b9809613bd6581dfd33017bf5c0081dbd72710efc171e946eb882daf40126d888d12c4f8bef9b4eeafde09f73e86e5671bc38b45d8451d9534d470e05b5212169e40d9aee05fef1a837172b90abfa144223654d77aaead2fbd9515abf0bb07eb6dd8d5055d7189e9f5a28152d2f522516db1aa600)
(packet 10 7 16 0x39170c48b21f7bec633421c0cc3e45befd299a9c85dfd5471abd44f4ee7ab9a7d5b503295240613e2502dd3524451101131731b01d40edd58ed72e7979e9e7e1a9d16bd2f2b1de0f3326cca738d29d24e509213b6dff48abd959068c2d63b8ab1ee4debf32b80c99ce112c371948aba270c00cf59d302c811c9420845562553a20d08199fa82024f356935958837eaf4473ace52632b91dbd0c846a42d48d771c33ed025ea9eaf170c143d42605c032dfa77daf06b0bb05f85bdf04c94edec6390879cf4a4ff00aa7e3c07ec8c889d259cdfdd843a84b3f7bfaa1c9d0d2f18bdcbdb991e27a443068a17a8388817c1a6afc13e8842cbd7ac4e6de4a0770fa8cc2fb833cc6ec455f71cca7bb2b85c1d468b5d8e2fc2e6aa41ec617b8f00e2514d9d80e55dc47a38393c5a527941f55207cc7c88631c449e967fd4497c12c61fd1b0cddfda13442609b502a54b4c99d94a2490e05a2f58521031132f54c470b81d0cc2d247026afec9f05e3f3187f10b7c96993937eebea0acf106db6540b51dbefdfe4214c311f0aef4123398a4b3ef197567aa9f1169e812886375e1a75d9e300dcdcf829cf132a1b5902b227e3961117759f558791af575ff690dbdfb928e8eed5856f285124ae6d49cc5794d69bcc4c7ad97ed8f0c5c09871ee72ecea4deafa45282d9a647a4a9a88652c8748bb87aae96c98f29aa6c5e3b790d1a363d04ba66d18f06e113ec91ab0c4a8f67b2267ad4397357a0727c6b1528e1dae2e4bccbf257f59898404c578be7ecafad71e61bc25bfc8c605926e00)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck2 : ClosedState 218 (0x20020500200000000000000000000000, 0x200000000000000000000840001f011001000000000000000000000) :=
(br 127
(packet 9 7 15 0x13580a598462f0ce2ddc58ed9854cd14f8ae1e1f0263733b43461ddcd2ef7abdea099a9db5a2eba1d247007f0793aa0f71aaf983fa9873427ac6e05a5d9e5b5622bffe9f8f775c9be59defb34f02732537f460c66fca1c4bbf1824deca310776f440f41732de8f3a9b60f1241c20fda6342342d885e9ec267ec5643a50050bc27e23b4c8d9a8e1d5341cb1d2ddfa2f5edc817a09d828633f3455d875085f88401a389c7e03ba78299c3c3056753ce6f6196a331446c91b790a254f680566d6e22eedd7857d22f1fd54e5b36b4793700ea8cbc228746286a801441f417c813395871693e9fab253728e2b3c2184243ed6e5e6f149ba6b988a0ae2844f5a5f4fde4bc746eabee8dbd3f2bae481ef6b29d54afff6369bd6392f5f493846c3a923091976621eb620c32d5d95937e96be1f025e1bb8fbf225882f61e7e3a45094fd4ef8c015efd0c6640f902b1773fa5436f91551969099a3415246075e3ad09b35cd1223b1dd08a237d0838b5b25a0f5cc6a941b3d93c29e77460b0e89f3742ed57245f3bee197a9ba759241a14766d4eeaa781b68c6043153ef9694e344b7986486d633c282746e99865577dac6c88e6c7f176eb8485b6e7796ebce57625772c4906497b203d7233c6ae18b5d25b7cb73751500c52ae62717baa177927591756aeb7d0de250e0e3289c849b44710a083d4cf7c200)
(br 79
(packet 10 7 17 0x4abed5d6359d9f1501efb95b34dbaabc011721172d1a0d1103815c69a61342846f828f61b0f1e15ec1ed3c1d06c346f32c9f62fa8589214375f703d9b05863425fb50f24bf16ca5ab9a42e33bc0109f257f0b62e902955f65daacb7d3f529fb55b19c7210976ae005ee8dd03301162271f3f2424b2e75d1c4340e63b17f010af0bae7fb9e00852ebc28b4ecbc04ee10057bdff9c2ad6a533e13ecae9f9bf7e14b0458e603af1c0d2334a4cef11121f640eb3c9acb81315fd92d13caf59563e66309aef0bf03a4ec825b931c25d4e231517b575fd9b28146c51993422949e12e6b9c33350440d4b626ea9acdde8a2166571a3884c8876cda27c96969baf35d415401117ef2b7400d3ef7dc4a03dec05ad714216a3d28643653c420a8d744bd5e5663e8a3e90d5c88f4464a532c929a5d15df756f2f07754d69f224e5fd5c1232e41db8bfd3fb7b743449f2436ff506c26f14268c1945e606888364fb29da3237651148e641a79147946d5e5e875a1256d40b0b2df1f1d8630da65ac8c3742ccbebcf04ba9d8a84f444542cccef77728636b3e9d3a6988d53b45ebb311524e74fb452b7c60a6472f7b59de00f8c9da82e9171fe8935ad495423d70b5a0d1799cf64c628e8633e7700bf114d52b7957ce644cf06775d4a635fb86adc3975d30289416a67e26b31fdf89f09b992a65e8b9d7288d64aa3c4d49ef14218cdba7082b046c4f1014253fc731fc7bf42b3b1c37ebdd9996dcb59ad2dd102d3c8e859f5addda470dc22d39fe284840f588b904cf82f0fabff732e275d14b0bb7416f3368119707ea8d6d8c78cbcf1342c4c18027483d34c3422cb12502dc5b0fb57649816eb99e9403220645a63003995a2f441bfa5001432f594400)
(br 91
(packet 10 7 16 0x111b221c8167527d6a80b6e1d2d7b2a7b845c3dcbedea1a44c939e38bfdc74aac3e66ebd5fd4256af1def651051dabfefad95d5473f1c1f6418898331c53ffffea656558bea75434c16a1da6c0a49762776ba804f4e90b8915818e558f22f0aaa31ec5fa21dea0b9f62ec17156623ba62e6fd6c285cd34a23c7f65220a4ce38c6ee1157e15e353bac5f25d61f4709d9f8c97704648af5049a6bd3230ad5026b6d3b9cdc9888fc262d659317d11a2e33cce4a53e3c3e4ddb2606d5e889a02891ea4380e4a728a5622452b4cc8751c0046aeda84d8c200c0b39bf391108441ac1c81ec158252bad1da942be71ac7eabfec13617c4bccf238caf0aae201350ff74f589ad947a211f7b0fa419f89cf074ca26dd84ee7c9bd4e7aa95d57af8e941a89e3cca66976d33f49f907ca034d366b0e925bfe2bde4b9a9b8650df4f9af0d07aca31aa7039ed940d31ff724dc217c80258e6dbe3e30e24b631ac7e614906e08c28f60a9d57e4172660860801517e888927a610e99ad84e72cada8340459d86be8aa93793e63da3e1216f8f99482c3abb9c5d215156d69863b361cfc88426600e1de1e813af101c06849f9de9ba64fc4d7addcf82b2c4c3598934567c30a78d826da595e5cc9e54c76b85f75b054165a6c917c0fd21b777ffb2f7196703c90c348ced19e498956ba2e1683084d9451b2b1d72e6b8100a7d55d1e336fab7fab6851288f69449a72e0ea057776b0c3eea7d81550c2d3ceb3d445528b73c88ad339e845f484bbce2194e8682272fa0f0800)
(packet 10 7 18 0x18f05858b070c8b42f92d2536aeedf732cdaf4cafce63292177022403ed7d41292cbc25e37cfdc2e8585489654fd9548f9ff08fa2e85d691de494994c32f9efead0da525c9d702cb04c6313cc3ae72b6691ce7958412701cbc762e22569636231b1df040323086b63e57915f3e5cea75bdce8acedbca71813e79c07748d7dbdb0c06d50b2f864a093d97d7234c1199909ea27c2a2e0ad88eb50749e268033c8357f1a57f6c9b457d3fffd55c2e25f4e2063321cd381f534a86ec4b0cebe3c2e088185859ecb6f87e3d37220eda726e474016283ba867139180bafa3a542cfd9a1acba16a876bf125ab8da22b8d8bbdf3f5dda80267ac0e647fc0bc39d9778f82d23423a2141e3bb687cf55ddbc558cf0efac3e84af36706e8cb9684d1d697c88ac78419564ad3ad1a8a7e0374e0e8af475adf80129c416480657eb871c05365c0385edee7fba619f52e689f69e3199b77514d72d46909fe80f402e7f2ef8fac6bafb0b04fd74ac98dc6227559e4fa0f3d309a8ea6f687ff524e023227c906fdc0cda6f037cb7cb18a488b41a7b7da299e0e115891ea1f43c7512421a0057c56f4e1457ef9ec24156363fa36f3a1d60db6e1ff3603cae18acc0734ee4ff0748233e2618fa6be079203e1516993f7f26a0bbd69529c64b0fe0a83f1e56864a86cae44de30d00eeda8b987d20bcde7a0b00cb49b79ce05b4a51b4a07abfbf58cf51d95060698e5d55cccbe01a59c51f7cfd5865141cddf45f7aae533a7051f07949d9331f661133ea9366fadd114ccace1bd1a54d8ebc27fed2862141fd03169f23301803f725391ffb2db4a2e544244e85e93b756def02ea1c9f21e400f90ee62278f15c4ba6fd2b88a345c66756d778a938a2c7eb5c83a869869ed961bd559dc253f6a449c1631253c99eebc9a4eb7aed690e63063968200))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck3 : ClosedState 218 (0x20500200000000000000000000000, 0x200000000000000000000842001f011001000000000000000000000) :=
(br 85
(br 129
(packet 9 7 14 0x40649939349eaeb6e36cf37002a4f88002ed203bd915063410de66a9db059035a8473d82cb34c913db01de94bd373462b40d2b6ff17bd799760f88283d0403ac4d6b1a60e845a65ccd830892924e1b6bad6b164cdfa939007b52f1e4218ed25431aca8aabe5e0270c510f548590c5c2c7ce9d1931c6934beff180266f3b2c5d94a024be470b4478cce6ab6cfa6f4a2418b2566991c14dc508850ce7e82d21ce1637e9fe40a44118ef67744ffe737d4f9074f591181284b8f4f47a65e402d20d64284a1587e49dd78b5cdd815ce24b8a6bd2932deb847f386bd62f6f8d5baf55c3855359ae0c781d735f83e371ad4f1e29c041054bffaf96bc0560c0e61a5448af69ec314d4dfa44281ff0098cf6cf3d0736415cf6bacd99ce0dc1098586ff52125e30085efd141d95946703df27846a3d0b3a25db76e89c0f683475e6a92f962111de3cf720a3f8cde57aeb9d8e4f393f31855cd8a5dd099541f91c9e349dac3928976a92859cd1db5abca46fc91fa1b286b0875401d4e79099fd6ef661ade239f09f524d46be5d53e3650fefe0db6c7b450e7ab93d192e7ac5b3bab24fa5a8e00)
(br 126
(packet 10 7 17 0x188ce36e55c822e29541089185d81648e355fbf8530598e251ce74e7ff324ca1d80d2566184f02bc0caa82de91c66ace8a2b54e2436abe815211725be87f6fd8cac549d2fce86927ae3fc6458baa3c58949259f5428c2061ce31de51bbc863c4f1c6817f40ecd2a5f9a8f554a405b4af0eec4b0b0e2c2bf3c7cd6faaaa0db89610e0f3caf6e28a3e741fee50f4908143c3e0e0dd936bd90747ebbb13c740b1728b5bcdecb254c783346225a744d364aa9c09a0b493695d7c4a9ad2ceee04939ccf9ad04aa7031e2d71897c1c98d3dafb026e10b4046afbf82d3f7beed85bc7f8d7a6875cda7be081eddf0f917d3891b412819e3efa143d843d1beff6b7a018376ea3fde216bb680fc231eea16bd03d7c9086190c0f96281ce8eb8c76311bc99dd1dcb13c7f8324c928bac72964034fa9a3017d5e30eb2db5a16bfa16b0dcf75496cd6b71dd1609f0e2186352a35d4b08c28fca4b0703fe8f1d0b1a6729acd9549851835c9070e439febd24508439ee57dc3b7c5f5f47723aa0b8754cb5dfd61145a0e9fc5d8e6838bc9ccc8c49855a17c0a8dae9632c8e880798c9e9c22ca93db40a4dc1d5a18d9970c46176e5ced28bcfe1f2d53d9095deec1972b59acccd99c676ce20d9d37f21d6847cdb81b34b6ed44e7f8c7bf25b9f18f643bc72a62e4facebded8a1cdf9a7b6b881992666ef0f8eab2f77441595e0aff79f97cd886d17995d5bfdcd3db01cd261ebe0c1d80dc58c220cad4a3e9ebe14e74c55af6a786872174f5d1d1edf0d5f48044cd37ab45c9402f8bedeefa35dffdb8d1698ce6be28f6cf9e2551aca3f0bad3141451fd4972df98fcafee0da80f2f7a1c902e600d34833ab7aefb001c9c5fe00)
(br 132
(packet 10 7 19 0x18c5622a0674d5f8c8df20d86d0abbb893958d20ef7ccc96df5a2e3c45d37fdffc64c3763b69ff8136569b2a9d4998b99dd5ff5e93c84ccbfc1cbaee346f48b67bee0ce8a1bd18c743a09b3e97d4b542bdb3339e694c7f1820ed1c2514b4353be76a3b56b394da6d3bcafecd193f552b896a6619d4ac60b054b7034ae96b2c2045ea66530f830e966e696367169e3354fc2aef04f16f681aed37a895baf3e899d9e279c8888b656e97337d48e7034e766788c590448613b5981d2411ec00a435779d11314f3632106b8b3925e55f2266aceb3108701bfeb5496a11de8069c2427ee09312d359e752a75ba76e5d6bc2f5dd69d3e9b97073aab7b4e28e414d5e8ca79bc779d141780559f031388edc2195d3d94b8b5c33ae97d140684eeed6fe3c367a30ef86505520de207c066f4d475a2da04960ee62f029843fdbe9c80d1a67659bcf026778d8decef2cf603cd891990f46a99746e5da4a12d11212fc0bc139f62165a025d1b22b9328067cdd5e15e421c06e0d6871f428bf57dcbc28c8bfada36c85acbcf99ed58d72bf0d4b689ce96b41e451f4b7444d2988b94e314a019e953a0f4e6ab44a030d2f70862887c0e97e5c73de6e20beb71a8970cb59c7837f319366b07059d33542263961c78b2528f935e84dad97f4b5a61b0b9396bd00dc7ebc3e4c61dea45fcd89dcabcd8331aa80a73a427b1978ca5c6dd976defbbfbe8729129ea3099e47aa69fdfa409cae2d505ce12b9c62fd24d9762d921e568114fb096924b54b2b74e000)
(packet 10 7 17 0x12646961e1fcac0472cb08b942a40d1bac9e321a11af8da56ca3ddf58328729878b385536f1bff6dc656024b165411bcfe86d3cf443b2311f8f767ae822f2c513643e0d96064f7709f86ea1d7e2685ccf31f88b79e0d65b21aba74ed22388e3b7697d3033caa975a71d695bb587b636fc255abca4e1eca679fcd31149b7cc1a788faff01cd080b3f06cb930159ac906dcf51b0be589363342848d8b823f89ff0605aa5fe6cb06273277843b3b783fab655fde93321f74b9971edebf17ab4b974dce2cfffbd49fc88ec94396af764cd141d1e67a620afb11143146c03aabc51308a783c12052c101d94b0f0c722953f2e1b11af3a1673f1dd9937975327e8d8c3a6b75a0b3f2d38c71e2421b7aba54f60c2355b5eedd991b1cd9c6389713aa5544295779cafdb9878f871189c09ae775d63268e6be189c7c9e75fe3de75f696c4bca2c872a35ff85a58498b9ee9d6dbc4607b34dd8127c03725767e448fe1d71c1d2c3d160604b25732f5a0a5bd9524a90c2e7b1cdb3fa85d6f416d20dda13ff7979f3415def00b8b7aee97d4d934efb27667d5c75c45d70089088390973d8506be6fa970383412cb42669557193078ef17bb50036e08209b60b29dfb459ee3e02e59092c2a8519162a561f50ef722f49d726c2826bbb5f2eb6246b4e0d29fa6147997890641b080c23edcf87ff64ca9cfb02ce241d940b13ed1f7fa5e1c7c139299bd7a3a140f425686b905da43a357124db80a35a5bdbea167ab14739946cb4d0e0da4d1512d806822c8dc12b994138ea9eccd8ef848693d9c0c16e0a370d06fd335550fb975781606c85bb5ad1aa704f42a88f6a63d8ac7f5262dbd943b6499dadf6ddfd18835f768489cd4b87b9d2e91e069f541a0dc4cbdaace4266186d0416b53d48b09c1ee4b9125440f6d25ed33570eca4fdca14d1954c3286a88ee837441633b662e9bb436936febe5a2495c8b04faf9adec11cc4f61a1363c7e5d8594c35503e8448ca6220ae7d261bb05e36269e8fdd0e69c5dd4f7f4ff88509c661de1bf024f75a568867135a11516fcb5e7018112b943e22dcc16c168ceb4f996ba5fe57af9000bdda86d0c9767190961ca49aca43251ff2b9e77046c225a6b5e000))))
(br 90
(br 127
(packet 10 7 21 0x3132d6e16b39e1df99081ed4a946d0274f2cb9d19390e4e6c6fefa18fdebae8c087b2f08a136a2fd8a5a0b9a59c5d665f49e705a7257a5c9e87c6b2b78c8265ef7017ab0f72edc5b22caae4443ef17cc02b35da85e6cd5ae6dabbd9d7d8e36fe3a54034838b4ed6394907c1ac68fa7a4e511b0dbd15ad30e06081b0085f3e45a35f78dca8beafde8df1e0230bb06d82271e8aac16e9f2c15878639aa70270c8351919482213d2497cd9c020b1df3680b595548bc6a732e2568523a5dce833d6da67c3edae73f6d1933435889083cab916d9c74570ad82c5e4efdff6f43e8b9f4b61f85bed90323f2ed4212b1f878dce051086c3889285b105d756f1d77488436354defe471c051f59ab8cd2e9ce87034944c3b02dce97255f6dda154a03abc4ad42ded3323161378c951cc0fda37705242847067f1d9d80538e2b866d7c8c8713fedb0446c539d3daff4fd7f0dc66da85ef3198205443031ccb9076b352e67b3ad1092275a24ac2b60052c4c76c67883363f73fbc3090e603c0cdc88bf3f75d3d2b27255d2af1c4aa7cbd6bcd3f855b7bd9d807fdd8da30d2143ec4115e4592b7f9a2b78f28ea1d503716a76a9046b14eeb6fe7b28a7e52e9b8ee2c2f646fbf09d7ab50f8c4657c12901a2fcecc3fa4c3d547dab283d03dac8463a3bfeaf0e4745dc663ed3610f9fef0406ee70090cb9321cc9394b8a5f106129e9f9fa8150ddd70d2c1878abb374f91b7d489e36ed77c17acf8f79c5e35ede28c9a296cb59ee4d0834d78497516a64ecf840504049da16afc0c92a86cc204c1e5ab2645b49258dd852049bd8b603197f30cbd1147d741b744955bdd40d3aac18474ef1484bb0c9ff5a1b693c288c193360ea5738b0a7da54d6d7f16933998087fad571562b8084b21013017a45865fb4d9639088a0362ce7b7e4a16f57a6a6fcb94231c3770b125e84fef6bfa900f7b71395c08834f0caf9e505c9cb0ece34ced1e4241084dce45441bd7154ea605db9984fe6d5ae8a2eec98506f1032d3d5d2a28af838e41ec268a1f0202286fed8c3e8eb6cc82f0a00)
(br 121
(packet 8 7 13 0x5340321928bb0819a366e19f3b2105f373a2bbeed68458104b4eff4f25f01e1ad106f01aba423e1d4341924a031dfac9bd112bada62c4dec7fd67593a57ee0b5c8d1a549a702bf3c5219e01941b63337e8051a1beb9171d0a17f50cfd18050670fc811d64972f1dd7552e3aa30f3c0b51093c48a987736cd1f6908217fc3f123ecd0fba8e3a0574a1bf5e52f5034c8600)
(br 79
(packet 9 7 16 0x32c62a5024118e7fbcb40e20c7b46e1475ef66d399fae738d1ef1c06dfb5e8dd51f6eebb97b250a0f01d4bbd955cfaca6c8942007928db70ef30cf44b9f25883edcf4b8e9edb9fd93ad616d5c4db9dec965d7c9c3c30f05edd0bd9f70cbc1c2155967d205153087b648f42fe743b4b5d1caebdd9334ad1983e04932dbf7e31676b15efed8881a66c5d68346a9466e28836fe29b679f7ebef312ed95f2337cd28c192167a587719ec660490fa442c80ad24f412bcc2185e1b1d123b9226519e8836fea76dcfc5d8c4a25a3edc1c12ef58ead7b41b40036e11d92e8dff0ac28512df09f468aaa909cc8e4057bcfec9ff13cfb1133e263de04cbb0a1e1ed382102c415d1cb8cb4a2a4a3fecf663c9cb1f4505f71422fb84453a1aa1f47911a3cd488499cd45c1e4e31a1e9aed4633f9b415b49c664b68a23efad78c008df2862545dfc3b38702d4f65bfc3102d3c426f4a7e6a49edf50fcf4610aa270d6072ee42d6b90ba736022a1b4765e342e406a1b8790da4e8699df3bddd53fea1344ad9783a162421a4746a823087aa524280e916abc475213c7879c29ac5901ca8a83aa38fe92c03b4d8ef3b27e48bebbe1f5c28ab57dea22b2117914cbad94d96b4f36043f14069940b5ba048beeb3ad1ec3c1724b3f3b4164b8685e9716caab8c389e42b0632ff61d5b4e00)
(br 139
(packet 9 7 18 0x5615cce1cc07739efc2d158fd610daaa086d685aeeda46276d9bdf0f770515259935bd91ff095dc3409f7e1f0968c744a1353dd75044d8aea104f4441bb0b9f500476294989993b92fbeafd4fa79e0b51da5802f5735c756d0a0a367163c85513813c33d0fe3cef16f7e9d0f948fd0861a1e2294d5a9e287881f39874702e436bf4aedf6689ed59ee2923c6d290918b582e448032b22fed20ddd58328c606139642a9074cc754f79690aaf1ceeb3d330e9df4219d5dc84c4adf557dfa934b3feb3e15b35c1284cf4b4707a81ca178b0d4eb0188744e12affa97fe60e32545a9de8ecdd4620c7912900edf23452750c93c2cdbc679ecaf4522964425f6a4f28178fa9b2290cb567ba766226c54274dc419e921f2bc66a6dda6d783143a3f0e023a9e196110d18fa3e0a7fcdc94a99b482eba4bc59e315cd16ad4106e9b31c35cbc9a716ae7463595765a22ff3b3a1e20eac567873648f658b0dc74da1ad2622f400af746eb6efacd73d467abe763b926cd87fb6992c62723fa4ba865c628afcceb1774e2ddc590beb480f874a0e1f49da11ac966ad6258f9eaf21ef2ca847ea7448aec84a23a774c005409a2fcaf5d23fb6752c5b000)
(packet 10 7 17 0x4d0aad7c1111f59081b67d7568f306648c4803e86b9e79ab5d4c8c7efe9ff63fa5f480542d8c25cfa3aa062100eaa023bebe4f08546ce76023d02c9021397303447312c453b7ddea2e5008f8fee6f4c94e6ea11ac537d93870403e0b4dfc06e18cbc931ddc97c9402d131acd096154ecfb9449fd02dbc7f4db8af25a41ecd7af7287d5b828933b344ba66c77f0e9718558de1ac95740e4841c94f14bfa628ed17e73ce0a98e913c515552ecab61627f45e0465a5c4829662af0c7ac2063a8a1306f648b42050402d642d1b14b6d5223fc2079532c31099cc272d37f49a8116ceb752afe8f86d0457c58027166afebb2a7bf58eb65b8416dea4ab288ea0c9b507a91ab3f15f8c031da6ce9ded3d842976a9aa3e270c7555e15808c786c5ade8a82d0845b00fea3fa53dee50908fd126e4a14adafb3d6f2bfc2d6292052dadc15853f6f480dac106cbc691c70fca205c7ce1b02c2bd70ddcdb3f881d0991ffef7ce446b59fc567d6d902dcc963d625b3d55b61af4b103e64ca16c61fa4d541f74cdd1e7f0988df828489c0eb3a6c1ea964fab06d87f2dea1ce2bac0db1b086b494efaf98ddde03dde6fd3ac8f4fd07275bd6176267cb3d5ee1b8e5980a53f7276dfdfd97d49a95493be84537c6714122dbaac8e47f3131c4593f3bace17ef95ea2ad4bc1b90e3ae0db18b845ec3a21d663744025dde013cdf5f9b5a173d30b3294d519ac6b0c6630070070891059aed1c165ec92817e1d83659e906baaafddd61c0f11864ef46c0553fff777593b3adfc7590c0d94d516573969dc4620d825f7410f7363f524ab513cccbff66a2c2a339c8d14a27e68bdefa562a0deec638c922e4cbbba20120b3c02e5adf4b3617b07142467eb37fca3096d2870857d822d470d3017fa01aae377658c1bb362f0efbc9b22638a00)))))
(br 140
(br 70
(packet 10 7 17 0x183e5e02092b4ba5f3c62ac829fa105b16972a253b4f583e07ee9caa74f66092af8db1a6d2877e76316a1197236b279c9fbecbefaa3742ae0842a4fb8455fc3451a989bc86ed5a69a0cdf3d1500a7ed0a1c1738b86dd47bd427667c34f48875210f38884647facc07508adf67e184e35b848229d085768c064d1e477237901e3de305cd6aa5ed9417dee7646249f745f8f973e8455be5225ec303950f47e8315e5ffcffb68348475d39fe180731981ed480f28f88ee9609219e5bbb50b1607709c1fea6e1884df98a43b371fe52b3c602f03498bcfbe55d1e2019732fdbb6dde81962cec33dc2d7d296c6bbfc803c5839d590b81b9fac28bad0c85b0ce02a566482ceaf50a01ebe459bd80d8c0270321d6bb3ee786a81e6af6f9364c2042beac0d98e13d767963da9bcf5d25c0cb6b9e5adeaddbaed7c15690a393e6e163cc662a42514a0c5ef1576b6516a508ee9ad0fdf4f52a48e5842fe985d37d58c8c857b246fd5918c853ed7aff3ef82e137ba024df97edf7282efda28f880a39475a9712ecb77aecc01a13976118a1b2a6e9d48b493c80f632974a3444b9aa5dd57a4acfe1a1516bc652ec1c7bf58f6bc3cbe47550fbecdd969b4e72e2e76cf928a7576ed63d91c15de99e110634d0034859972954e21268f07342ca93df8afe13e88e420236ac72572ca346a7bdf01172cbe4fc0b0846b2ab57bcc1c85c10a534881d9669a30d1247433b2e46381176764f8e7c99b1588e88b037fe0fb501eabaa5093d90a87723c81467d3edcc1d480b6b7a6fb7474ad77540b7d39e45db1dfb429755871623b169000)
(br 65
(packet 10 7 19 0x130ae831882eaf18a59b315fe3a4742c3a6eaf5efc32fcebf9935dd5fa33b31af5dffcf59fbaffdb508067f5cfe466b20d60f838a08ae12cb6a3fdbb823f7408a87be2013824affe887caedad1457ee05a2bdf68c0462180c60e00b5164b8241c6e5511ae88e5af527691dd57326203e78b10f838d817854ba1214343f99b6e39830f7c3a7b29e05104a5faccaa1bade93938398080501892ff5e0dc71b46158bc22ce6670ec8e1d3e9824588bb2fcc4682e193394393564596ac482a61ea878e4eaf4174f710fb975a86c893bdeb6f712a06e8719332a6575020072a7694481cdf74ae38b17bd9d14d4ca560c70ad972e17169b2c288539d4c0e7e2dfb3ea699831bb531190790239b36792ce5cd8bc4337f803f310cbf71dd65ce464ff05eb6a9877488510a25122e47020df3dd86707c534aa37c666ca0708320b909b724e4f2072f64862d2dd9ea8fa24bcb5210bf96f275196421c1ca1c61a63edccc401ede2445f538829529ba24145d36e273a378a7e84cb1791710fb4e4fad0cc6cc0b1ebce8728be6dda09f3f911adfaf66b056be45f69d5a13ce3f7c7a814f443cdee201b6525de661e14aa841d8c19b3b28bd194ca5409ef3a6acc1ebaf02cfcaeb32053d80e8b0626beffbbec847af8911465582e403c47bd3c7abe4029c6adf4188ba4d4cd06240e275168be961f35b97def35b92997e447e1953964c8315a4248e5477aeb398f80d645a7b130530fcc94d3ecb7ede2bd9f5685dfc5088d23218d84217d5d3eab3ece61dfe2cfb696ab3eae6f04baf7e8ffb45973912f9617ec038acc7e0b9a06a000)
(packet 10 7 18 0x14ee9cf25cdc50c1912d5314044b3a769f9bd6627ba2dc622f42410d68af5df69d7efee692ed53cbbfc12e065c7fd0f76e515333f021f5d110e1beda7fad1a92053f3b151a9bf4b176f9b486c94093ed3d0e13e96621b86f00fce33dcc91554d4f246ba39aaaf268d248884efb483532d211c4c0a8a9b28b5164be5c521bf35806fb2b2f95224d70a1b2143a4c8d2aa1fc17d25362d11933858e70d74e5297077b32bd2111ad065ce9b113d9519e691efada11bb2eb75be2a4b7a07ce5926ab0e71bcada96ee011f61008a4484f071bb87a21a3c31441ee4a57eb2a473f56768fbb27145a6c2d4ac56f5ef61100888b2b4ef6b459d6f8c3eadc40b8310a8e883a444976dcea1632e8f5ecb6c2ef6bf288ab0c57fc7cbaa09a6d54cecb4c50be407302cd8584578a8da5e22011e59c67a23beb830a9e09a71c9b35665130939d67a0db609b883b66ee7b9d2bcaaf2c2b28f47def064d1a49b4d4b1f0da71fa31bb0268770c2276a4998dd54646d676255013fcf21b09984b8e229cd8acbaeba4d1e60d7ae93688eca7b76abd62104167294275e3f352db2431f06294e88b341c70e009011f8aec5098598e3fa479b381d2d82aed95fadfaa51089a2f7f19f037660579e36afc28741baf537564201d73a41a7efad8a9ef0f876ad27481e2b841afb4a661ccb23fe28d2769af361f3212c13ecbdc3c2f81c86d56c56e7f3e009161257fc25dec53f0d9fb07ca631c39bf3bc010ca8b14f88b7886dd43da9872782052e0d6732b8cc623b4b7466f07d70662d1d953e0c1ed474107290dff3947e8e4fb9d2e10e55bac3bfcf9a6f89693fd2584e7c71d82fdd523551a2fbc0aa1f117081dd0ca37120605c3d3b6249457ae864010dff5938cf14c42fe60a31b7f3554ff82f4668d4b99c1ffaf5090ae8b5b8006f1f86ddf652addcddad64feefc24dc07db7b84b2b113542ef102ad33e9e0cc3394c7bc88658cc63b51e6832a20877afcf0ab32aae7aa5ccc8c397374aa3491e54cead55917b30ac658d9c37134ab5628f581e595f176e4a6a79052530a05acb895655125f1ee4e5d2b6311f6b73d48842f307f22a56474cb21ed76d9376ac00b40d88495fd72d22eda8d7fd807ba66cc0ec4ac89d713b8c10054d187a30e7dee910f6369eb1fccf9ab7a7d26bd5dfa256d45a068b3c94c791614d0f534ea965b5e31291e45a6ee6eb6dc18a00a9dbe1fea8dca411673606686b8a25d5ce3a5f7bdb302e6347f00e6be32a715a966599cf76800)))
(br 145
(br 70
(packet 10 7 18 0x73d12df1591cf32a7b355e5515eada89474553adf16e1ea554d35f490e3dde876a2aec83dcb65b4136ad0537a7c3ebb087c8bf26f1c8ab8c40c5746bcf3eedd577787b7bd4dff437bf48649e213ac4446509b8772cd4896370d822fdf34fd67140e78f2f0304821d9f8d31e9b6722bbe5b79b7cac1ae7e06b87579037ea6d8a19438af636f087f164c273dec1038f2239fd827004f582570e294024bcb0ea0c72acd67d6c7f8e13d83c312e83b98115b5a1025ada979bc2cfbfe6fed7c9233d3e623792156017f7c2fbb76eabd046365c27450c5260a22a9329ed9ea317f66720243fc6c41508e54a3ce1cba98c56e9ba9c73ecb61f8dd337f1a6904383a6740f8507e03093417e2d5bcc2373054d61f008aae59fe6a74b5669f31b988312dd01142e79f07ac737eed7aaeea497c40f134b8c68776257805a6c5d1a167774127148b6796dba8c51e8281eb931cbca278693af5491d174a01769bfba2996ae4d4d1492838c90cf5d9c613808a135b8e22e74c37cfac94da4168fb955fb92c595e1ab9f549c41fe80cae2cfcbd0fbfc6bac64b9fad793f769df6e18d849e4621cf85d88baba86235084074306bb1424fc1ac1984be97ce56f52616e9680929d49b3e4fdc69a08af38a7097f275042e8b9d76438256adfe195f797872959b5d47753208c4cae4f9373886c4fb0139ed3c9b843dd50944754c59a5417d9f3b375653f3b4bc538b33706e663e9bf0f528773583a42c58c7eb507cab45d8c5b8ca115e3be6893f705a7464dcc03ec610f0b643fa75a7fc230a8b6a875ab9cf9775e2cef8d89c832dd3d08830d93328502473108d91646d729079f2764bce9fd2a3a07f9bfa91528c49aab888efcb47773cb694596ad62ac05d431071de65ebd483a8539a70bcb1e82932071bf944543f4289b635e5475b8c1cb7c02f8831911e41a1f6597fd7b201dc31f34b5b44efdfefdc5fae69940c7771c0037bed85cf5ad821e9805fa82de00)
(br 126
(packet 9 7 16 0x6fa36295ceef4658852009f968b76cc0472d2b06be682c045adcc31203db795d18e3d02b81c6538e36acbf2926959b5b552531e0ec7c7305bbd092edf299487ded2b0eff24bcc83000fbedd85f65e46191a91a247d120a232950330372682c0cc3448759b80bf6062755cba05c2ff6f216ee67c7e26babe6b2fd82a8df03b4439e654d3b9857c623b65613a0742412303fd9108a04d40c6cee204eaf3e30b2f85691623e338826c84604305126c118b735b2eacbf12de20d30c1456581221f4e718dfb7398a5b2e919bcf48fff5f7abe46a2ddce0ef54a86165cca6c039883d9e3d28be73290ccd31598f020d12844a505d79c103540cb7940b442b67a7e563c7e1af7557358a3e8bb0f65aa11815ffaed9afbb3e705d04942fa328370d7877caca333eb9d4fe484a9e44e54c06f56f875c0f7c105634fa0ab2d2b94cdca76ab89b4c3910b4bccda398c79edde00)
(packet 10 7 18 0x733881511e26ed6ad364bfda5bc4352956f5aeb7d0b75598b83a71ab1cb6acb383f0de2905b1a856b9235948b8e39d2d73b02b9e37f62bd7d209baaeeba8ad3ccfcf658df801cfd5465f4fe10e093118e6968025bf0a680eee1b5cacb170e4cf30142a26b93c9d3ce329d7caf599d4787ea2470e17d73bcc5dbd6c822473de347176df51cac48b567cb4993a3ea7beb90cb4850533fa960f7fe72d2f489fbbe05d3215ce535fe64960b52aff59276da0d49a4b70da4914b7d86a52e3bdba47f998d3f56549b927c816b8ae65cd75eb8a1e2eee83d71f8de12c74f5975a50945e424d21b9fd561c89ab72589f4dd3de7e7c1600a48c8249e5d0f0f8f9e78065ef12575d4483f6db57b5d748d2e771266121dd04ec2714df2a0479d7d59ce543c3db41eadf5e45eb36fcf57b5d96e0967c2d906acc7d945eefad8691bd04e07f225dcd9a30b7166efbb7f1bb116a5841e8a98f76208e097e270e50c9abb87e91e82574100ca5f3cf5485207e5e20017300e84ddd897caa7512e8ac72c4f1c6ca6c914b20728ea7c87a149e12b191c19e0e154142124d2bc71a12e52f0867e6417458f1e89ba071005d2cdc5204c9d631f1f1a3d21eda7d9a73ba79a321961ef0d1dcf18c6438cb5abc422e9ca0c6f9ad00fd6a965dc2ff67cee42b61ce6af862bed83a37229b12a89cf86a550c75d2ed6ad042cb2483534149a3ccc21a69a891c9ef7ca74b122c1ac94b8333ea53419926e9fbbb4cc6dcfe4b5c7e4fb6dfb7da0070532b60d325b02c1625865a91b92a501bd0fe22787ebcbad287ccfaee47db9c73037c1ef1a746bde7b61a23f735f025e94d4c4edc619e8da9d93cd70dbe7c8bb53b61d3f5b40e2b2b664b6b21b036ed1728021c90644b780e6fb185496c34aaf1bf3884e9af4d09371192dc474c2231fb999751d0ebbb7286b80aea52b5575fa28a2ba82687185d072ca10d7321be8cd743881b8f084ea2808b0f431269dd32b3b1e161b4bb4c35550456be5bac504c5952bedebf1589f16ad076ec9474e631143d3e12dd40f882e7e0a6cb1b8089ce65e6446f8621ad9c402175d68f9f73efb566346337a776ff250ffdcab6bc70d3ea3333f5643bd48229ba2434a8b4468b883e65d30b1acc46f4c79a4c707b0d4743a5756a5c2c15b7d5cbb5662652ee8efed6867e23e51365eef21a2f74d749039b7972c5b4f7b67bb5f0651ab3bccc81261f5d379afb90e2834281082e766b1f73e610fe7345c3ae9c9a28d9b1e66cb16f98057dcaa3e3b910e6a384358c51babdbb4827d8772ec55bd5c3ea6b40874feccd0bfdfca4833b69e3067a84bb8305f79d8469c0bf7a11af6f2f4c891405ba2469e3881b98408980b8cfac61e7e7dd48a366a0688c3fd18ede9d4c520b643576c18253803faee4ffe0abe9b89d7102aeb648431d346d98885902eaec6dcf4d1716eca5ff4462f20eb7ca8bb514d7d1f3da8c293052cf018ee0ab0552bbb2e00)))
(packet 10 7 17 0x3ce10cce294b2da9ba80c8d1249d0d279e1a21f1b8baa2fdb5af5cb6efbce27df80f8c70f1ef3c81724340d972ebd56044ce97efd33e2147c17b3d2c09708b0d688e63aebd5eb8b74d7b1a03c37b8f0ef99b7bcd58d48c187229d57000188bd3b4a403ec4762c1f20fe56312cd31a8e7ef29ab7808a607dc04fb06ffea17a6e5dec250e5a01b015b54314e95de12cedbb4a5c5c4178d0e468553f70c97bb67069d0a7e93338c7721cc95ad4cadb224f67fb61ccf349648f72553ab79dd952a6a03dacfdaa127aa89d8fe3b015e30c8269e9f7373f683cd9d5141f43609ba0f92f3ce6cd9690ced1ea9b893870092d504506aec160a656b185f67a78ba646cf6d9bd364207a6b7e5253a69ad78b7b83fb2dad4bf566320464af00da50c5a25e7dae09cc6da809560c3d4d745b3ef928e226bbfaeb1191b5345dc22619689612048cdf390d9541382dd86c195e5b325fd1edd4ce92294829c06764548903a6506a4cb994935c8bcf49ed06499ab8b0e4b7144515657f3a599a6c20d34c4ba2e7cf6b72623a669a09fe5ee0d2096a8e0c6df38f37f582817756fe2956faec1f432f70a850961b0cf442c29feba6c9b8f816e7d2f8dca31584dc7e66a13fa8bc28a252f93d9ed19dcbfe89c2d62cb37183ce8288e7902c2c757603d995f167b3632248f33de487e2b1e56846b93233a102d918783f7d1bd31c0759f7924761904503555d94dcd23e8580ac2e653451bb257bc15960d25699cba587b2e84fa3255bf4b6ff6448c18b2a95778a243f55ca4aca2d4e25b17a37d97f2c1fc1aaa4b5fb564edf1171a11894cf4f6d7f2a0f6cd3796368bf56470900292762618c383bb5773c80918d7bcf7bcd9cc306b715310dc4dde7b2ece24cc65dae8fdb0cf10b89f18fea23aae72f2abd630ad1557b753698bef629f20ce6ab2aa903b0d97661f4fc884d2a0ed14cd99b35df6dd7972997a7fa5169b5794d5feca558748c544371e062c9b998459cf39a50ecd171ee6c84e50eac092d39c47a79cc08d1fd64da26506b4e4e33cd8bb94f5329e00)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck4 : ClosedState 218 (0x8000020500040000000000000000000000, 0x200000000000000000000000001f011201000000000000000000000) :=
(br 132
(br 87
(packet 9 7 16 0x4b995ac11774ca9cfc51728b2deee21233d0b2da6504bb365ef690f6dd848fe0876e2c03651cd908d9be4a1e4137a87609eec251dce0a942973be44b5fd1a89c9dbdf0be13c2e08bb1739d6a4328d3122f2b0ec773335478f8ee79e86ca94e1fd7998d431fd7897bc393f382cc52a88aaf77c7ca30db6ed9f2c797b0cf7e1188b1267e77e7085066009e23ce7da68c3cf173b7583baa33dc4aa13ad16319c36db934b126d2494e28cc2d2944f4fa9167ff76e5375f2e5aa6307385b777f183b9be879999f885029c2734410fe92fd1a654b5d4ed9b0015175a513a1dc873096229d30e6622193b28c2bcb4e48a7983d6a1242a7654ee7c9fc483513fc5c5d5b0e6838c0eed307b8baebe3dba53670b3684a1266da08745a4a0b578066a4140596936105a4e7a85109289e53d3a167296611e2fd8144e9ce7001cc2476814655673bee610b0c5a901b83d0185bf8423998a5f547df878e620994da4a3f6f5c17e827c18987ca10e6bd11c3bde9bc00)
(packet 10 7 18 0xf881c388a262c66e6153914407eab922d4eb59ff992f04253a8d92c5468efe9778d4be70a4b6a62afffb9f2be3273cb51ba2c987b059d0d6095bbaf8bfd20423fe3093331838c838fea76a97fda0a4c2b5a38d57f564afe0a588ee48b09f1953fddcbf630797462a2a6f90f6c1db583ba7faf2750e42a8e261a45329235e45be4930de7f283a178259040460f129ed12cc71d4b9b780013396dc91d506e0802987f1414ed248557b10a4445fbba4f09697f89fa07578400d4ed5d6782c7040cf2915ac4b06a15ca3c67b536018476d60be54df448de26d3779f033829fa046c60533d0f0b0c88bf8d92af5c79917bc2a05308c0e17406d56dbc9b830263f933a73e0fec1c4afe964922d868415363964e5ee2d76ffe506136b9278185c18d44b154dc50fd7cb75e9a2a1cf93a541e5c22242fb8dfa90bd6df38694684cb9ea0eca56b98233bec043234c53144c0cc92ff31d191e9dca03b364279ca917f17451f602290c516f9688d2dcfd58524d06482bf66a6236581831953f0a1d08aa439e0449f0bb39fcb66faa19e6755e7ddf82b6af50be45633c66453c6306b941708d5b4c37a425cfd2d231647b95411e36452cc50c1ce5d2d8e1790e572ea065f53badd7bd9db8aed5b3ac2c8b2a06a3dca9c6f44ab3aa8d0fca31d4dbf821b2518f34a40bef6e8934311fac0276d70da2a54301981bfddea2fbb49eb20c4155ca73211aacb18d0a717edcb7e6878a51a1e2b1e8aa1dce7ad2c9a23256a75d2af4399421d3a04f3da115b38eea0586ceabbe0562e292173abfd42527b8c250e311c53e300789e24ec83ec8a396d39457406a8821c200e77e93d374b6372d0106621be6be5f6ec25da5d1decf102f40bd022b76957652c7e0526b5799b5c9bd02a50ec66fa1119f7e62684b45503a8d0fd56cfae7c0ed5247ac818d4769f9daf21b808f84ebe0d580d7785bfc01b47488a26369d8305f036eedcc80c6b47d106951e27ab9c49796ea732b4aa556af76f4c88a79059250094a19107e448d7d8f49de0e6c48f2e20d1095fce4b82ccee0deefa3a1288c36d83b38693bdcf9e41889f01ca122689f496c4111540a689517a6c87abd0e63236cbce7ba97a005d23b76daae742adf049749952ee6958dac5bf8d95049f63b160e8e93f939a77785f2a8c7fa3eb5614bb017b2d1ce104c2abb7f70532f091a0659960d0a646af68ba52cfc160f8ad0855753ac16b1b7bf479c60fed0be0f0bef87c6e6c5396213607460eb94146ef61074de62900aa2f7b3c6f836b3b6717859ec5d75f7cc126fe8ec56e43aed2acd2c4d58919f841f7af77e010040ab7b258bf9fa777b1d791cb840ca09943b312105224848bc567e8a67e40a3a8c6005c9d52e8fe22e00))
(br 116
(packet 10 7 16 0xcb0ba499485d22d949aeed9b545f0e77838cdfc69fbd54eaac692c83c90450e3f73472ae7f1585e684cfa59b3126b41104e3037e04a27b4d1e8b892ce6fb2fcf14016d327101d017acd9e95831d0d35fe85fd8e966e7d3cc665bdc9540fee80f34ed5be7c23ccaab19b227928c15ce5c94bd30e91d8701d31590db6571e88cd37e177cd22fce8c3af7a71a8f697a43f775090d10540c702e093d9c246b84fc326b8f4cbe57394e600594a3a289225494197543b8e93b30d4ccf9a44c618c9e01fa7a8327250f54759997f7877e6411399d0a2fe91110f15eb9b8ed6454b672e3536f02c7c39451f1ea23cb74be62fc6646be44d236b6f21fe9ab93e446a4cfa8aea0b7474691c49f33a0e8c6dc65e141279a0bc046f3a2204c22117144181602d67aa834c5b8b54ad9bdce7d15a0a4a77d1a3ed1ec1641167c476e4e0de0ca46a938f5013c6628b54e9d9806580a491d6d0813216e21b21229cc901c6cade127fe08e7000d50a8c2328840ad73a06d48de6647208d5180653e736f60b58ecc782586de414fa40833df59450e37c0099f141a625ff4384d04b9013055d8eda3ec1548c0c5b6f00c8960036fb066ac6e82769056c69d56da50f66f4cd0d7ffac72745f963da9bd2baaa76945c9d9d08e1dc40cefb57a1d6ed2550cc63248def1e80edcef2a0d129e5820787b134739383e1d934d8b8c03f0f114d9d94b85891ec358fa6739c03aac6adce9304ef9c7d65e89f861281ea0839994d4679c77c6fcccb88f68e34675815418136347039d3306b22527db6c5e1d51175d83bc7fa09834ec87ade0e8756401d087fd8770843342a17de741d9a860d1f8cb3bc5b2eaabcbf5433ea097f41ab2d7199cefae27309d1c300b9b9c4b8c4a485361c49051ccb37b433fc350c31ed0e04a9b195ad55edfa814cbfa473ca0043c427c85e8dd889fde20038ecc43eaa00ae710a823cee4ed53c14d0800)
(br 130
(packet 9 7 17 0x1c071af4d0edfe44628abf0665e541e554da43fc736e9eb85f23bc963c2bf0865dc7814d0017e00f4feb424b1623984afba7a3b6ebdf46c6bc9e25fbf75eade25dcded02ae04640ae7a7b4abad802ecf0447019f87ebd1ea9f288e4f3e176e91db04a71ab712e2d9646da3aba2aa16c3b1a8121e4eecc426b7f01821c0897c3b9faef96d8b03cc78ffac3ba47bffe94f207b6bad6943cd1dedd1f14331e0173b1763ce7f29f39ad4063bb3af35a6ecb6ce35858f65376f6f4950fa3ca2154f05119c220ee58d009131f5d1c33ec1b91a54d23131b57bc1aa48f204af613e42cfa9c4fedae9fec977488f86157c3048defc7180761919be3c0f4a87c3f227c5a72b5883268a486ab9432a2394e805cebc121d8cd15bad7aede6777c86c1fbdde6ece2c661cd47dc02ed2407c39f819ce62513e9d4952b7735cd77545d8d7c92b8aa5772135a4d6f083c9d7ffc140da4131ca2622a8a2bf0b66ad715d004234849b29ce9c48c35eac51f7a8d1d4a025bbbb8087d24bf7a3a0c5e8948e41b8e332b85fedb07d11e8ebfa1206e8f0568883d111aee90f18fbfa71f0994e7c9ce2476d9ade97e27583e0b51c1d563a9e87a663a9182bb8fddc7845d76bf4e252ec5859c2fd27a022c1566264260a5af869b48b08e24692960bda528092bc83912b535974c2e6e98419db1e455a2d3f3a7180b40cfdef236da3590687bc7adaee005f10c7aae4623ea5c85c1b39e6a0fab1f800)
(br 126
(packet 10 7 18 0x423a45fb0534502b48d4fd693675a6cf267acf49c51ac973ef7e4a8332d9d2abe5bb1c9fd567be65b7d88d22f33bc25fe3076530e1f291514ab9e512c7c9ec8a768d628cb9fe661a31ec2872d8c0f0d89bd8be0a6b40460b0123e90bded8d87310eb94bbe3bd4af343c878d28beeb0a9b15574543737efe5448979ea7a89f7fc29cb166888ff07794e7e505e73e1273b8cb8a5c81fd60b27f6365dac075f0408f67f76ad070dcfb8615e0d5df522eb4a074415971d1b356eff9f96bd8f3af8a5bcc4d69fd59b337e0d1c9d450142ec02d3b69ce5a69c6adb4b8ad141cbb547f6940ae7b86a0e382d6cf60a48a5632509fd45241a5f61b793108ca41ecf1e6786f029c26c5be7a122a8a73b52ec1ed5c8e3b39450472443c4854dacf36291d41b2a795f842aa84c8c2079db8b80b22697b14eb20ea41b6e649a44428eb51368534f8cb1eb58d96f157ea33d4d85ec2abddf9dbf0fd52744d6ff0523445571a7b0985abc581f3c3234634f00e831571a4301f3a39e4cf42d1bebdb158d4d04517e42a502866b4121acc144d4cb81a1f8a7be8f3765f8c0d0245f28ca2bcb49a00e6966bff93c8c4b4da00f7f96d7cfe97489526ded5f9140fdadb9e292e37d74413630f239b51f2890860c66f62461c1afb27ebd1c966df02c3facccb73ac71d4f09044625c09b980aac578fece56c2aeef781ff271392310d22690b689785e84594a63ee0b9f87ba7a71c0b7c547626313dbbd51ea4dc86a6d7885d0aa1ec5c346badf824c5f039c2e7a7173740ea3e3147ea6ad1d1c2cdf93600613c11f32594561e70195258ad4f0be78436033622db86a90b9a108d7be6ba8cc488bd8c5f8bdd762487fde50deb62467ef0ffb320b26bb4b7375f7bbda1bab2ee4e825027b0a4d49a520b2f13cc8f9479eab5402f70542121c9c19912e18f0316ac3fead5d9091c41cb200)
(br 114
(packet 9 7 14 0x94c87939da6f0f5faabd77673510211be9336fa24d45a093582b0ab79081832e5c5752b0b83bf5735df1c26e9065fa0abbe2cc7a26a3aa239714fb298df20a0572d8b1d3350207dca97a86e92b134cab5343edb236611e97671bb519c4376bef3994017818bf676121ab59d97ccc96cf966928b9fbbb334e4f1681a9f46bb45503cb6700a9fe0066720804c7333a41fa58d355e95aaab42bcdf1f61ccd62bf9e7ec76e4e55f3c976415b23dc75c68c016b963e4e83a10788b6eaa29fab1b4fbfc93e8c922c2466df49852ea6b3d7d42d2d6bb951a8fa977564d79ff9e0ecbf4cd874631b2c120971cb18a42301fb0a044c6889ad41b4eabe45db4e423ab6c64f2545acf9f7d0f5091d419a03c174ec69e41ea2de87bb81ef412263b93401092c9ce8b341c1f97d3786b8f9e73bb7bb4daaa27036f1b86f458a2f74cf2018afa1b0ea5adebd23bb7c1df1347f649e4e875849bc253a00)
(packet 10 7 18 0x1363797a6b59ad9460060ded1f7723b7de000da27767fadae8219002ab405fcc50ce2775adc37e12529876e0513ab252d73063d46e90ceaa1c2a21dfa7fa81c5a03b509b1899e6f2fc261c2f2309492b15d21550a7a36e0dda4cee0ab917b691311c1a38a7e5b279193d4631d1304ffb301fccac8db4c3d9d7aca8ef2a58f8e05e5c32fb909f984f41d4d145f7fcd0ad9eaa47744a6d6dc5fe4f8e4f9dba37193a4edc74e1740434ce59a1228b53b64ea000f0e8c596f201b16e1e0ac2bfe4fb9ffc8d0188f433f36866f87f62481c083844b8b05e42d8362d276b5c760fb787d7680f39f166594a6f342850f8a5950c2aead04d26fa74d0b9e426ade55d1f28585b212101027d0eb073675a3b16e1f6b29ea45031010731b0c874d78a764ffac4ee098a764af57ae1c5bc1623f5504885ada0df3eea2073c100f665198ea48fa16443c151b116152d74963d5c78f02bbc00f7ca9292a596eb16e783da610d3f520269d554af6a63c2655ceb2c269bf92165402bba539a5649169bb1f477998158e918bfd96bd19fc67c58585f7d17971e01b5f42902f90dcb2765a18e3c12fc16048c37996d7cca05cf5cde67724244a1609f58667a80244f377b230a3c573d16ff61a3632d9fc678fd2b98b6c5bcbf72cbe5dc037ce6538474ab15995f561f57a39c6fee193262fa11c1b5ff9af534840875b0a7ea47f6ac68c7e714acf94129e3abbb1825328c03f3186e564290e2da871b10302c981ee90929c417e447e271f7c7154ece6b1d65f509612c250e9bdd0fd1c33513673249f9cb3946647296a204c7d9e9b480b2d3f8e4bd48a47aa5bc01ab61118b5ee9d7ecc93e1fa2812d99b8ff91b9384d662053a30d5fa0da9f8a5898111267416122d3f5a807cb09d2a34c6751d9945b80c240ff2bd5edd44038426697ea35a114c1bd17b4328bd0d65ae87d3ce0782b6f6e4a254ea80918374ba967fd58ac9f47eecbd6c5267317c8c81c702e6671bbb971adfff44696f2e1775b4b0eebbb04a5f7cdeb38ea430a1605243da837bcbb6ec2d77f93c2b4bae27cd9c468fe9ece384a8bca8b726f2799f64d29835099d63f206c5643ce92d6e3cef7647d993677bcf4ac85a0fad0e349aedb78d806b5549a1c77b1feb82f58cdd975379eaecd150cdbfbd21b33a920c4378ff0b3941087c80f6c4368a40ed11b15e78f30977aedf29454734ec78f65fbee34c6c1c86a6b929fa1a6df957e390574853a31e5b96a71d4c4a65502c54965b491e9c3ec7b3f440394344844b945090df6fdc267bbc895a1fa36e4793767d3359b8873bfc5ddcc3615f1065c1cbf5bbeada38a26e4cb7ae37c752f1c3cedbd7ef5ab994de4b10e891c215fbca1d79e0b20265fca0eca0910802fc23761d0f42e4801ae04a11731329ef27e0d102837dd6f9e1e70efc27af31d9e68b435e3800))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck5 : ClosedState 218 (0x8020500040000000000000000000000, 0x200000000000000000000800001f011201000000000000000000000) :=
(br 107
(packet 10 7 16 0x3676f83c90c6404a056e7086a6e7677c147275fcda1575198d11abf5167f67d967fd1e571cb2dc17d6e6c5051ce548fa8c159c044e2b1fc5d490699eaf55fdfa7f4cb7927d96a558523fec3842833dc6d0c917ed2e6f5ed7b6c5af5bb6e06639dc5a59fc533edb5245d1444e5b1c8878a578ff15a411785a68fed58265bc85ddcd08030d6e4129f12df44057fde563d573f456bb27a25743b1211a9668c6dc324c7d8d2079711c3d881db0bbf54537900448b668e3fe2029f3c391e120911a025576c2801969f1093268249906316b3e3fdaa67a6bf987b77ef5f190b679308e45a258a8f451d01c5d9d61959660b39575a8d655864db45134522e2a3f8f3b6f62ef2951473f61811d952da1981902637628014fb090f65edf0ad83ce434e4dd5e95d5bd6c146f0c48ee3c96b6c33e9251629d1daaf00749f978d90e8ab8096a9bbba36387bbca6d93fb60d117565077e8d647f7dfb9770b669b14e7966dff386a6e4cb320193e3a0d422a3b601335cb3262cc25f38a243704efd57f7a890eab43bfb2b77089e73a9a82821699c8b3f0e4edca10f333408c347622a6a11fc4fcec3e52b5d8fa56808bc39a40c9c9cc3c6d3f776434c1554468bfb945aec4afa44212d0ff43ecc641b2b6961a94673d11d3ab7eb5e5bdca01e5778f709c1764c9e141c97a3e099954b38cb6cbf3faa265c08dd29674d805bed8e00c33d5797b8fcbfd89999362ae1577a9c66e7683fdc3f17fb8ebedc8e1d57516a7593ef7f3e379b2194f59ea40323a4af3dc2ab37ee96e64d21b5d5b7469f0c1fa8768b98c5ebeefacc9ef89e78397c3da681ae4ffad9d1d23a230869625c99c882027576662c19ca1e36d000)
(br 87
(br 145
(packet 9 7 17 0xfeeadeb7efe542d0c2bf488f540e2d144eee97108fdcb31eed3cba94b8260a31b8900fcc9b95231c6c704e3db23646b66cab6fe0158fa40ce17c7d475b2694e3482cf8c31cd2d1883e493fd4603bfb91fe2bc68a7b983e01d6f0b44ca1969dd53e8e00f6f0ddebed559117fe41971b63d3922e57b210bb49e5fdc7f57ed38f5330bf69aa9c1529386eb84d2f1b9f903b9b24ec785695b369f52080cb5285259133a8fc81769db326bbf3aaf5d65c0a389dd1bb330345b07601b1757f1d8ba80be94750f295627973ecd5c10a31681922067d01b68c9a1146c6177859a289f7bbc0444c670227d3f2028f9016447b4827b14b0cd85333f3f32be04c7a964bb424c41f99dd4bf67530dc9900baa61fca60a6e1aae7158ccc997c19fe24a45c4c96b2f8b809fe8f009283ac4fb32d7f48238d4f0aa94400d5c18bfda2a63a97a82792d90f7394e278f568a4d09c212682571bf6547c081a5a20d77c214b617730dafec7487073025e439df0c198d62152d15da5e054393b63a60ce08dc77e888c44db0ce6d3a21c78c2b99564aa5d1f382fda9665e51efb38d2c997ed70a1139276f3ee28407ab50942f912f50df14faba081f9a1522b6ecb105a2ff42a659b60bdfea74c44c1fb908f5545eae26d909ae2430f6d36705e53df87587a13a7c0f96227f04637a19801106e63b78d3901fa00)
(br 115
(packet 8 7 14 0x741345186ab09f886eb136bc41c098e576fa2e0f2a3d16e3648e286b0ac7a0faeb487f4417f9045f3af4e9c0d0a2e4b94d13d84ff5045af4aa651495d40933931c9eea36dceedcdeb608648582b9d588116f5a38fea7c4d69de4a2133a9d7bf1aa349a476e2201afc9de735c30947691194003185c120d5d4170e95b715e675285a274256505a3d23a3d00e4a0c6cbb6e3ab15bb1e977ec3a15bfac935d1fd93ee6aad05ce10bdd78eba161fd68dfde107e599d6f355b1d60dd303c3a79c1e4c6ddf1e38d7aefbf51bae00)
(br 127
(packet 8 7 14 0x11209c09c82d2e266fe3ffd73d73e41c94d2f58b5de0ff4dd0260d6a757d85567bc521edc5d269cf508c9ddaaf9bbbc28310a48ee8b66b1607219ff5e5e346602cfa5c195bda12212ad87e23403b16d1a2b9e668e3eda5374d9a73d30a6fd79b41aa8a75c8f70ba0e04f754b0b66f70f7344c0f99766019b5d4328941ff4fb6f8a0916d6b3846be490210b80979d248d35aad593bac669e36ad1a41138c21a923a74c11912c122102d2afd99e7705df4a0ebab9583b6bdb7684f3034df88b1261bd82ee7719ed22b4ef5c54a2e08712d1fbe6ba7b2ba6554f27d0bacb82754809fe3a00)
(packet 10 7 17 0x157364c82f32f48c411b452031ae030612cfeae4d1d8d4bc6ed393c2d393fe3796fe4b8dac9480c6817557aea1a361d5e90de44d7df04987e52a2189e84c1755494a5cee4bf082a4d6f8e0303eed0e9fbb1c054c9b401034262b92f59e0cacad9b695b3fe9bd884d1d7af3f85a4210e7db3e51913f2a747bfd6c25e9b8783d533680b774119594d708902730b2ffbb9800c7eb3ddee398be538f5b8f3ac351a13093f81a0e4ffc7cf0f8a5015c6670818dbf432cfed85df64f192a8b8a0a9235820e9af32eac0be1e8bc1f1e4354d6c16d26785d87f78d7dbb2e9d51632143d3445fe7bad13359db20c0bb6d49c39ec53826e4469cce9e09632a38a7ce0623a82ec28f1d6474dbf449701d4a78c9eedfaef5bd99f9e29ba10cf56f76ec886b50a1fe83d549bfe8a46879c132e4b433fbf5fab1f6d74ff5e34a64c7f77cc334311c1814b51cbeaacf83ec121078daf2585d194686a5fb6f0a6267a0d64e74bf933b9e201d725d3eb790a8c5dd51f490750c7e03a87eb4a214e9a2e52928802d3da491c4da5064d6a24367b1e08ebd51f90c8cf2eb4f55c86316af4d9247097a885ce5f59549bd29f6136c4317f0059d43081b2ab5784cb2363eb4ec504c292cff09ac83035feaf5cc94e330fda749a43b2fef58b3777f113316542289026effc2c4da34bb3e0042447870447fdf47c24d4e58b5001ca7d54430dd7b39567c2e3f2011b5b0f761d95261569c622cbe73f8fb45a99c235f3a1aaa3d05404779d11e53c5ec17d2475837c8b4c7d52c1a3e54c9ed33f08276cb94d5c95aea2d2e12c4e15c7c08e7338c49b2764f9542d851ca9bf4cc6a391ccc0b7dbb36ad1d9167c0db6264550927219fd0c313fadf501ec533c1634095711e7db1cad6e7481111ec63514a0910172d1ffa3dc96a68fb6c83278eeda7ff3e2e4aa4bdbaa72cd0fdc10c0bba287974b77f1c87cddfa0085b3d5fb17e21af227ad0d6d6acb0773cd15f18b54b2cae87f59171448f5f1b1db63cbb8cec3a3dd78c7ab08d0a4370c05fb2b9cc5327d0649095b76f530825b1a0e120e6a796b9ae9f9bfa78a994481fdcc35e67fe19bb0e341e6d48deef915d7e77e363637320d4dd8f51520515cc2388a099c23e157f86e40a39477f7910c6a5c034390c92100fe91957cd5d0aadb62835ad595c3f76f3f51426f59efbf232f06755c03d607c14783bca3f957a69bf6de613e33ee1179f4bbbb053bf645b6046bf913ed6fef28fe54c8b00700a8575a7fc083ddd0f1a1e0ae8000))))
(br 91
(br 82
(packet 9 7 15 0xcc77242fb2f02d60c99e46b4cdeb9c7d7ef1d0ede4321ff9062df4e9635127ca0c5c507874ba782b936aca3ad339bde5bfd499d203e926566a847b5dbfabbed44738ee2422bca18b22d6f4b9d75f2de330cfc79e1b42f7aa7c44107dd70253121d9a548e91fcad3c234e0600ecca9e00e5d308a6e04671e41e0963f1fdce6e202776b6b58c5f7b662da8f546f01e396fb41477ca0f9687ffdbeb983b8061a4a37f32d55068c897cc86d9259d2e941a93fc0119ca80e027b62f2152e36dc15879f1543ab1c870351d8618c76e63ed4a7503df0711ce6806cc6b0c81d96cc3bb55355c1d59615a8a808a48434d84b320018487ff8ad92ce6ec83aebd25c2b0e51d6f4e37e71aea3dabf6ddb143828f0b183abff6ed72a6573822702e1c5b4d462000)
(packet 10 7 18 0x1a7cd4735a44282426856b16e536a3f7decf153f3695f16265d1c6102997a45d50a3c132abda48ace3689c11e24079cca47f2874a6eb074d4d1ff603062aeec6d64436fafdae4058de98b0469c7c79508e00a468f50e80fdb513cbf55fd6f9f1c493945abe3c0d4b32c0fbf9f1b311d3e7552e5a8b0c224330a707cfa1eb6bcceed3f0824759668888392ee832948a67b78386c094242705dcec5e341e0eee40402a7fdb3f03411c3476013b65ae00ba8ecc1fd3c1fb97e3704ea8d26b7ad33ccf7c9a26c2467cb10b4d4485010da77e3f17e73fd11793238091a4b5467a1b989272918972409dee8c4eb358febe17e2fbd0389b8e33de7933053bc66a2900cce05f88e09229ab8cda58af9efb25220bee15fbe83a092f7406867177b25903881e8a218f628afdf2bd7ae2d8a3120e6ca7ce6463ddc486e7d2e99c2e7016a50955879b2052783fb665b6d5970180c90a05eec513f55639697cee8201861458fccb0591cf352b0e7184fbdcab6db9f95b948af8c6fea9567607fea8723b0f473645555bceff2af38d9cbff0bdba6381c34c13c2b816c1636698a1a00b036a3f7f5d8edfef962b34d05ed5c97de31a67bda6200e18eadbfc1b11db69774b9b7d8c419cda69f01aec0a34a635c502bbad8cb14ff8db4bf727f74f3a0aa69e1533dbb508ab63122757240ab9898ae5119e02cac9eec5692a67c672c2fdc762604beb26400bb1e085630e4000502f7ecc2546c7cf9889a6c6b11b1045237a447d34a46657438eac8c8961dfc09d955b0cf2af2e49f0002d1181e30a5f9df446e9058529e68f3f43ac7c93e9c6dc417b0c3e6ffb13ddf16cf9f93d8c50150d103ac3d0447244ead9e82985b14dd035b741b322b7458cf8c724785a32b6d6aba9d3855258a99e84c140fdd76fef14a47f29d59fdaa3593ac35aa42e082f897e8427cadcc0949f5b8405e3e43a2ed3dc3c921b92f6fbb3e7c37aa1d9f3ff6e6c0039a53f6f83b04d109e3cbdecca80c8ff7646f0a7b298b786cf8b188d21df8336cd996ea4ef97fc1b611ffc52feb2de454d89bbd6cf5d2638673c823b4679791557cf8c2cad01589e92af1d5d5c6fd9aff7a0cd92c86eb3eb2d021833951dbe0ace904a793e7951f3cf33140d7cefd5cbf3c687386476db4a3f3ec87997f13b818d2de5b3712e99c04a7b0cdea5b73f191f4793d4a3d358115ec4a2e998a86839cabc3d3d22528a5dcfc8419f1dfaaec434effebc623da91c60e4962c00f1df47d45ee86b79da492ceb8c8c9bf09d7c1edd57a35910c276c7d641215314c05117fc6537213b5a4b55da4a2474cd6a381b18bd925fa82b8f06430d0a8232acb1f1af23cd4f8c0b1022975f975846437b3785df9b16ed8686022bfb4a52f5842bb97214525cf1fd75c71e07b353ecb7add8b764fcea623885ea74fe432c48a036f4102bb837af93474073ba59a59f9220df34d55ead77732b24c00))
(br 101
(packet 10 7 16 0x9be041c8e2797c4830e0b2e8b2a403594bfdd4e5860133dd5641c3c73f4119ddb0ddb0c8c8383721a010f47cb608df267642f91cceafe2578b686eb7befea1c797ceeba2124ea1967439843ee2e4df75f203a2b2ad718eece442f5baea3c5bd813073b9b8579905aa15e09a304d7a860158e3be2dacfaa39963be5096698739902497e81ae977fa414c4ad201619fec275e458583670f8447a4d8cdcf079deb189a90f0b8c583b4785d53eb5522033e046b29ca36427e5c82cb8c5beb8e7118399dc9180a4f02da1105a217243efbb57513c71da9a1d9c13445378feab09c4226726fd5e4a717de569529553fb18baa16f08158cc79f57db1b8c9facd13889f2478858e8a55313ee3c643daec33ae2d91ff9a6b3f3d9c0efbd622d34299e412fd5d580caceb6255ff55573fad9a951d34340c1946e0eeeaadbae47d770099b6d86519e3e537490457f3274fbd75ccef5ddcd6c1ce001a8081faca7bc917bd87fb77542f289a86a3d5a17865e8af6ba3cab99bb2ec498bba57436f6518194bbe3eb41ca0c94a8b2bff89de610ef533090c7cb2fdaa01f98088798602787d87c8b807602a0cb76a7defd9949663f0a6c44ca31d9592c3bd2d04a361be87c303ec5c507dde97ea58edc6082ab332243b5d2a425eb9a002a2d60fca9e3145be01908848c287caea3e3e544b9d2850ff6386a663c45e8d417f986cc3fb79f45f056550cc33e54ac879c0baf57543db18ca99838e7bbf4a73cb62a84507104d325244f3099547631e93127745bd728bd94e3d909c16946625ffaf0580d2783f37d8ad13135d9f32e060a18650685cfc2bbce1d7f32da285a3b7d2da228c6deace6ae3c94ba8f97b8670908da50ccd02fe5b7804e08c1db1489282610ddf53d8a42f372aaedea43e4a1c1f3cacfd4e8e298435a655603b833fcce6fc805d3f12f3c544c90da84ec9dabcb7036c8278c4c6d58b6f1a63bbf5dc558e0330e3ab80dfbeb63f75a69328803ed1ce50ce8753c54bfd198c13f7a936588402b29d571bf58e00)
(packet 10 7 20 0x80d41dbeec2318e8f45cf38ded82626db462cea3b22784dccb119a5b3b6fc19b2d616603c2660694ad18acf817ba6b23e60e023a577b24e4f1a075b118286c8facd2898f885d2af6484fb7e2960e8e71e857a5b25bc8f8c54fc2894e3455892d5f1de9d9f4c170097a21f31ae79fcafc65c3c1d1d93f3199c9693b1ecfcd470ac127112dbf8bd550951b76a67f056ae7b66e07fcc909d486ac86cf37d777927723793a0dc5a162456a56680a1cd308e9421a72a8bf1e0aef9f8867530c067fed4910d9eb6bfff37c49aed3fefbfb95837b26e9dfedaca86db4b7e450cc45779a385a22e53877012db1b4798e943f4d08f75d6c991388ea331f43815be7dd904d73d3dcaae176c2c002bef090ada55f3270c6a95c1ed341889530505fb22699c20a131abf21eab40b12b5443c18d324f6bf3fba06fd1eea366addb5aca6d40bb6029a55472ee8dd23fd4c2358b71fb0f323aae393d046311cc05496153fea462cc69eba40b7e35be29405cdff527c1274998cb87a3762576754a7536b8354dbcaf8e9c54f1b244cfffb6741b034cd693c7690408fa3f30b9711d27cdb5e420e80eff3c227c98bdcb1d84d4770a1032642c9d2f0a24d0052d140abb6b33d2598e685cbc75b393815d16dd10afb0fbdff3122835f8a071e0f410b74fcbee0cdf3abbe90b51c0fb8e8c6b7ed3ed061837d34f24410359396f6cfb3db0592e7dd11c36dab6c15c8a5605de6abcde65fbb9cd6bacbb2e26e170e61bb2c869eabe82d13644c2bd3f615de9e4a84dee883e2c0ee2eab2b55886412b99c42839ae614bd506a1783a8006e523cd1aa103e22a3bc3cba689db5368568d4170ad2a997d75d6d14e99aef21df6f26d3b47f901c8559347fd651048e92276ec4f0e26a9b2735b78a868aa0c1ad1d3b10369456b8a7bd299681f56c2e763ec1714b03be1228ddd137403cfa7941d84e4de5fdd718f4e712494afbdd2d305a15d0800e6edb84226491dcd7541fab27ac8d8010dee712c8c4cc36cb4419a074d01247cd0d31c62e9a2dfd46f8e03a7310f97d305a1457ce2f4f4fe4575c444c7292b1f0a87048fc07e55f3f73a1745ccf18bb40911ffbe1237ea6a2e35b8afa7f04020cbaee339d6002b2d0fbb79569e217d36c2c26636824413218376760c47f479e52e072349b6c65c32059f1de92555224e5b56fa3fdddab517ac82bd4228a5e8f42da49ff21641de64c0034a08d1916ef9fc8719447a01c0d21039a3a277b88158ec51ee8d4cc573f72ac4025c8401433d7fe2ff5f4e63ba18f586a3c9a84378fab4620cf5ce1ffde6e3e6da197be426014ca1d4b3cf9e4d220cebe2956f81c5f21d45434639c8da8168a20a17eadb286272e0f39a584b79e47243833759721b26c1ebe4a62fb91178392cf7ee2f51e2096bc171d0bd2dd5b5b201b21eb64ece61eaa6865aacb1665c3ccddb58c5b25e10559e55dad9e9311bbacc6a768078f917c4566026c82633fa47dd2ea78500bab6a4ddbcadc00)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck6 : ClosedState 218 (0x200020500040000000000000000000000, 0x200000000000000000000800801f011201000000000000000000000) :=
(br 127
(br 89
(packet 8 7 13 0x3e6556a2c24cbafc4880997cd491901369740be6c63b7ed82c07d59679ce2883edda7f2a675df8feffed5cf1455a166e6efcd834d78566e9086c4e53b63673a8d4b403fd9e8f00ab096ec99911ef1658a626f7bbb03ed7af03dc74d935c22169387653c7bb035d1d8eafed6ba851a33374c802dded7d327ab977b44ddd55ba30ec3486f86f8d7507dbf54071f26e053dd886287b82920e293ab1381817781c3f615c523a76d25facbe0865fa17763ffedb8ca2e8b0415ee0c3a07546e5dbcbc66d37bb74cb920923f52a2d266120dfabce7494842f8e699a6075f6fe1bfe3c7a0683a7600)
(br 107
(packet 8 7 14 0xccc8c59b068ba8d75e4c1e6b59834bac5f3a5a3c501193e170d515763021fcd49ef6c7bf455818095de7a0be121bce218238e647926226159672a741e1510509231f56b2b3d4b533e533aeb41ed20891255a0cd39ebc79a795a60c98cf2af9c42e3b11a3a574efc4161614d43a6943ca14d50642c692e7c3930974becdfd03308a29e9e8bf5cde8086fcd8adf31ac6c3fd2dfb5b3cce6f3ca38d61b623d07f7899d596db9e6fe57f28853476dd2687e54b38b4498fd283a852378c36ee103ee8e27e4bc7d74b714cd4249800)
(packet 10 7 18 0xff2711ab7bcc3a3b4c9a9881437914f540dd62b9a56340de6aa0b75fdeb39757fcb7e6323a6722d15cd81a1e4fd735a7191b04724ea3cad2c7c79a1040db79cac833e2ea65cad049717a947e52920a6d03b795dd1450242a5c3d1b1a5a0a46bc1400668e4d81164872af0fdb42f5684300c06babec058a12d17fdfc1b13dd74452d26f382788b2b19152e4ea06358360323e4cd9d2be14c0ab756d4be27ff85987766f552467c6b08503948962dbafc424c20d886371b3e571112eb2b4dc78a2f2ff1e26fca09cd4898a8973194976bdf2e749616b524dc8869075b49558edd886c2e95df5316df9deb0adb829bfd48de21b0bb3154819c221360ac56b4d3af0a25336fb1a365fbd4b341d707ee244500dd340f7cd48d6b84b86e37006714837703c53be7167df77eee114fd10b865c8979537aa6c611052ff70ff497c9d63f353b896e31e0d164890bf7fa491cbe88dffa54c676fa8f5e6d7d7131cd5796620d06939ba25e2474b01a77b577bce43752880d27695cdbe2f816a259102163339cdd9c16a1162307bb8a5648288d1e1b8a140f10c6798b7adf29ca56051eaf73d87d5594b30dfdbb334e4a6134786134efbb790bfdc1ae7d1385eadf262402fb28695ea1d00984aaff6db98fe3d5384d0b7d5b74f18f950ca74499b8cc63b3c79db6a4b5d39bdc6e6b77879feb02c7c4d0e0573892a007ac3cecd6c01fdca27fafa8b2f1aac06e45570010e6e1fb8b80e2c1da2ac8bdd2770b33fe5e276578fcfcfb62221ae16b24fd94630e1f10ab786ffbfd3c02044ae01dc2381084d090a67c7770742ebcfb05b2a505e8fd55227bf069b6ed5b33da456ad39ccd801205cb2a810f4cbe021c93bae3c2fc60404265910fce6801df2438300036bd15493d46414ca9ef66e987434a744ae1df6dc9be5379b7d698fd30e34d69a333c5fa7ff4cfeec9de2370aec4048a1dd73c9ccc47d7ddab85d58f5d6c572fd201752f39dbf4e76b1e2e4c1051f231f0b414c48829ee711670d201fa62f9032d10b2a194510944405869347e668a78b0a005057accf2a50fde12fdd776e1165a05bc6d05c1e8ba4396b7d3961ef52394ee353b44ab9823a2a6e78e9562d3e6348e7cd86b5fb899c120e2faeb6455497ac1f6321246b42da90eb23e25caf5d31eb8254cf3b93b60ea68b37543d13afcd6d25ecccc2485572c795d44cd0df473c216e7e99e9d02937566450527b5d6e62c835abc05d37524713af1a9f00e1c14e79c27536da5f7daa5993687d469edc1ed587dccb111ae49ee76d29feead31ffa15661cc50d69589404ebb4b2e59a7edda69d2ec9cc7dfdaadb6eef1f7683549b1fa05af11bdb3a56d02fc91400)))
(br 91
(br 132
(packet 9 7 16 0x704912177662ca192adbe49b2f53d12c920c3401e9a659d745c3ceccd08c58ccf3134194f6bb6a09ff5421497f2b55b0d8f59ecb1a22ef9ef7251a9eff88b90954c1c4f4febd33cfe65b6997e923a38a2c8c0aecee63302d9e17ca3fbe75787a969c2292eccd8a321a70445609d4f77393c3dbcdf4ca2b4a72423b7e5d88d34baba91af8b79a00099d56241cb971ad1ab84a2598e43ffb14f40626a9d6650586619a797d1c1a69fd109c5c8e8d8c203e9264e8be9244499f39db6850d628e5c5ca0205f86ede0038c82ceb6f88b8153ecc0a98f4038a5ebb20639050ad36c7156fae9d185a6f5caaecba85280ea8a2ffe9c6dcdd2b55218d27c552ad7177aa2fd980f988946242c6b95eb942390900076e206590beb3a0351ec92527e471eecaf6cba0f2dbb0c682cabf65b03fbe1ff3ffb1f2128946e3485d4ed4fcf5777f35e95d28d1f5384674d66402abbb17c5d16664ae509c2ce99cd87b268d5c46fbc158401b2e5ab0ef71365ee471a07a7e35a9e5448aaa72f8093e65cc2d4a8944967cafb3e2f5217633537113291c3ee1bf662446bdb91bb84c6e49cf042b1d030bbe213f77c12dce605dfe3b4c5d5041b34503fa016902089ff7af228e858d2ee00)
(br 142
(packet 9 7 16 0x873b647debc1a58f9855a3015a0d663a47616aef1759989a1c98220e45d28b33a6532fdf05dfb9585c69ba63371c06e8abb2ae89c7c2ef74aecf3201d0b1d49c7704e0ddd797435f521a2763f90566f0db6c0645dadfcddb877846ce63bc503b28c30b5ebcb08b0f0d5cc2f3237954bb47b08360ed98088dd1a8068d4f5192d547c6d1b9318cad8b8b63f62a21fad853c62fc18474914cdb798ebe3cba39fccbec5760e22cc7ad7176935071e845ca406778f7efe45edc3a4d7ad1b60dfff14aecf12cfd807b290abe4efa8fec16a37741afd61149cbdc8153afc421d3cec8b8aea0f3183e9e7a8c1ebd16879d06a867981a60738fe607738d5950a511c1eeaef494e2016b9ee145c4b49fe60d3deafb6f3767d4587222a1c9db7293dc66d7aba957c7751a8aa78cabb58ac6ab545d4faba56b94d4e13e402092e7b2af6a71cf6fc178d88d121fe8fafc0620dd37ccb958cfd51c75611829c655efcfe7fd65a51ae7f05c690fd8ba901a948f22b3cb3453cae7da63fc16fa3542d6973fee82dc00)
(br 137
(packet 9 7 16 0x417b2b5915f0e4c96adc75020c53f6c085ad2be0e91370c12d4318cd7fbe30e51a254fb69ce9270b39c6b2aa5ada21ae95fe54ee85cf02357bafa80b91b838a08a0aa11532ea21de91692e92a7152e723cefb4028b2fda75f9aa0c8eccfd36caaa1c2c123365c9ff938750eb6d003289e1733d2363e960d626a58183b2585bc598aec928bc81a2b16608ad0e875c5300e8cbb897b91b220db1f0d145524a43d9b4b9ef424b9fd707f9c370a372528c19ced74fd878da4f5d0c38a7d6a4dd2ad06609cd1dd22692f56fe2c1543998bdcb802582f4ee7068d6eb8dd13892a96bddb3a15a96da6c6a1a157a49e4c13c70dae4183bee2db80b96b64af7f82f609033a7e9a009d03c2485259f0d7516ed42754a888c285119fdde7157647b4fcaf48d5f142936e34b3bf527292a697331cd8b453b9b600f25e7c8f39e24d027df26a9f55c14453542dd4fdb59c9f136b286ab728147d6bc94007c12d84392ffbe342be22701662efd187118e1005b10941164f8425f70a83c58dd8ca1b5620b5959d847ec278dd00c3626925b005cd5754793b3aedd385400)
(packet 10 7 16 0x8f80c5ecdf61717af2eedbab42a084d5e87e02aaa8bd60b87a30957932fe37a749cc9367c500958fca7a67c67bd7704d0cd7d779930f1fa8d6bba02ce2784fd544a747d6ec1d2e8f270ec75728b67a013290e67ee86f59e017e9e143f9e21ec5b68dd6db7896a4bdc64ded807f5a53f6471caf4172c1bb96ee6329755d7a6a38f6f09b87058a97548a33b795e877c2b49813bba205d4468003fea044d3aa420354f4e7326524de19b89d0443f1c4ce2775884e59a8c37cd81edf7fd03d6ba5c23f27fc1a05d9c6293dd178ad0e1ce0357af78b5bbee807bf2fc86a69becd86b185367ee54a413b8e99c7dfe3eca52643dc4ff33c7610aecc2ff1bbd5b4ea13cfbd772399df82abb00606c6c26bd9922a8dd164bdc2c968cc5a08f56106ecfba45dc973b627fba6885746fefa93c6670e7acd681ad6860c2fb5cdaead6d475527dfbdea5a05fe645065b0c364b696b66384e2e4ee69c59b3bd0687db7b8a848aeba74f479840c7662f41386eace414dfc3c09d3b3b2e507dbdc2edeeed307550e4d9a65ff0c2bb861aa7cb1919dc8760e4c1451b1e06026641ec96bc6ab7ab57f3ce34cabc230ffc85567e02c50354e5b1d9405c9ba5a9f8da9a5a48911600dc4f84f48ca02c5a38f161a32e18aa718e6c3f5716f94cca953e1cbd5b7de8dcac1fa7b212175da7f308a1ec7f2bfe066fbba24f00bc80fc8010e24016d2a3209eea63a08b580d6344c3034b3cd2aaf798a355d35f0ec814447ed74a4a557ab269e8da8e6521d50d9862d623791fbde00aaf6825c11cd87fb84859f1bacc90c59f0319c2034ac60debd4691b44718d0b7bf6ccf72d136ac2480ccc349a8a62eb6f036dfd1dafe6143251ee15d46bfaab78c55948afcbd01ffc72c674a80622d4ed945e6d9cbe3897fa80e4cb49a9129e0950066ec06b5b9ab2c3627f2f657181c088f91e1fe533d28f38173eacf422cc2da3e5c75a59f26e377d85efc83bd697b05a53649e1ec3eef3552de7a1b3ced6422489349b3e2067846ebcdf13f8791ad947bfbcca35c9e9757bfe319a3af70d8a49892cbc29e627a9e72012b0e8c2491aa2fe35854cb59cb44cb205b23305a00))))
(br 107
(packet 10 7 15 0x62933e819052a1bc90cfbafa61d2c19994e31468f2953007667ff18f8f30537fd7042da3f3c9e60bfdea31b0729ab2d4fad3fb9d91e68f9c6c6251c6048709a9936bfa5d986ceb85d2140ca1ac57a3ef4d78c791575d0f843bade2813b052a6218441695e6d28b5c802bf75ae316b3be98c14c5169af10e84bb7f32028fbd0f055715deb9aacc7d4231d6a92dd6d0d92b83dceecb46b13dbcb659c9648ed2df4475d22e4e8bed4591c58b2c04def3f66b441b16a76a1d3743f96b67f6248cbda0d817c75a378faadcfacc20ee71d95486278df52d9e37d8b1ac6fe660c5247179d04736034c8d8c8a6450343636bd0e1aa1f398a3e9a9c2108c3fd761e815bbf3731e5ce1f04340ed0773596cc6993fa0f96a3710743d9e69774aa2cfc59635dc3ec7e2e658c253ddf5634330228e80740369d5e4ed7137ae285ff72498fa3129cead7456ba75fce644a8c262e037540c5ca477863d620c71e4531eb4348654863da73534fd31f1b863fe25155a89d5783516144b806f41f15aba91e6f542fbc2ffd1575f518d8af30010d38034f8df6eb6841cb473cfdf64dac3168b8cd531eceb8de86eb0b54e2a32f202a94915e2be04d49d3a3e4511508660d58d52c26dee60177dfa6d437b68103cdd26471a97ad7e88e4e5640a1a96c49904d4f5b20f9071cb1cde350cbaa5f76d4a481646428c27b079b8bd3e1f97e4bfd2af0610787168c1fe2a3bfee3cf7fee09e909e691b42099589c5ba2be8b54fff7fb2d5d61288e28127bf7cc66669f1878652956b01fd8094cc038e4ab825dd02ea195bd9c745d040e2c8c829b6f78373060c7c7519abce6c9ba29dfffbf6163dc36054c47ff019fe0de04ae64499e69b4f41b99cbb09e2d87d9f5e0f0f3de30fafb8a8455ac52b2dab3bb050c6109bfe6a732177f8d29bed44ff5460cf567fac727457d987dfbddfab1e35681e0f695a95467451ef67be2328635ad11ee3835c77200d8a2db7d2863b42ceaafed9fb0b75e95005a79f53e21dd70a3b6b5fc66069f1c7815844c2cfa7baae4b870311e57b609153a8d1e5a8dae7c8d59bff76303baf80296432af1850c18df59a34947b688fbfc4358fd01f55a47826b013ce00)
(br 87
(packet 10 7 18 0x4160a5aff14ea842eec17e32d0eb3d6e8ede01bbd75a656773507d441fc20611a255a681262fe26a82dc14aba5fed7d31f94dfce268b3318cb8d28a1c93864b3d4589311721ffca1b38fd14f7ed87e12dc3e15b5b654ba10c7f523cc73010e8eaf048a4648eacdbdb240a9fefa4ddbca984c0930fd43a24bc02d8005227fedfd79906f92398393f3bc3c68f681d66de6637aed4abd5a88a80dbbd1dca708a86b4116677d6b68e635c27df27c43c41e9d0f0d0a7abb5c55e8e1d2006510d3c512e7610c0adf3daad0797776aedd59e983d6775ee67b9430ad3a903b1bff9580a70fdd87d6f3d879ada322a888631f7110a719c8ebfdf41a6b805ebcc8226b539f8a6daca89bf9cb41d7bf1141247548af374b19e54b3116f52e425b251a6e49ba293d016dc29c9d7f34a25643615d850a287870ed771c6c8c93c6d43fa61a5daaa1dd149bdb7b78f3f99ea2da7785192c7604c1ec93ae71105903a29d56cc1703f318a645cb550ab8dcaae4f9ce7d4a4e6e9a1cb034a56cbf28c32a8f047f3021f87f724bb8ac203475229dca9b1b99954e2f0e0dbc9712dab324c1c85ad2bb125b93e09831c27f221e658bf48ec08b24cae3686a97ebf5e8eab515c000529d7db34a84f307aae89f794b80c2ff3023d18395c957bae867095b2bd755dcdd444064273ea667544fc6aaf19c2c4fd3e2dc5d4e30d913e1325bea00aed97a7103f8e2ab11395bbdac41f4d562360ac6dc3db6e4d47fc40116f3310319070bcfd668a87e1269b4db51c04a43e6402a89b5ccb7540de578b2afea21b4aef4e0a35e8a03a7459641d35dbe2124b9a9fa35ac99a08b6214e3c481e45e14ee6a54b4a26275ad9d8cbd23912b769a4315c328bf219114f5ca6fb555ba40aa29ab76c997665e90458ffde095cffc42c842a3fca4f89e51ee451ad07b4f42914d14e60ddf0b32240ec70047d3923d622c9bee5911d08254623f43b47f67d6a81e253bb8227c2c18cee82707624f9d23222f0cc74a770a10a6576eca384c08edd9378fe18eb1a571cae41d98d6f128a591820d7d3c8a9e44f13e79c1c6daa473a4315d012eeb5e59886a99b68857cbe7e190e3de8c46dc8a276b495bc38902da7419a3ee1d0bef47f4c2832ba7b16cabcf76661ca3e67382388928c3be029c7cf67fffa84b3bd957b2e56a1a46b129b90261dbfce00)
(br 119
(packet 9 7 16 0x50f0ff3045b34b1bbde0c464e34750ab09d583c2d0cdbbb56b89cd089420b34766967cce185aace3106ddb99403d698c915f7bc537722e2a999e24f401e128b461ff080c076588326d147db4ce0e6b3316f429580ce43ac44124c60890ca31a9491f670176633563e2bc3f255e115d02e9a4ba2fd7e7cbb117dd730b43dfb30cceb02f4bb4126fbdb24d4a11fb81afe39f309f36ab7ead7b4021569c4aa353cb4ea98be7454dc734f51ef7a8cc469e851d15fbeab42a0bb3ae59b8153c286f30a728fdc150a09c231b5438117cface34e1d14de6fb277b2bb6a31fa368e37bdd0ea5528bd6d1c2a3ab41742b2889dc64957bdd2c2f768c528e45459a505e5fb6290d70fee578b5e727da89a0ed99d0826bd790846cbaf9d1f718c99e433796bc968fa5fe10a1f2c393efe1bffeb55720a7fd1284c44196400)
(packet 10 7 16 0x164f88223dde6a7cafad08afa52eefa3863e78dc8d25642e256df6fa41ea820bad9b44062f63b8dcc1b8a1b78a371afed7ca23ae1f20f478f8feb3ef0ec3ef0245cda888b1a3f457d1789a451d727f3353e28362912a3f6310b2be0800b8a30a63e18e3c615bf2dfb7923097fa9aa3d02900c4a85972c5319cdc56e7b18ba641accfd0f1059fe445b237fe606bb670aa063ca48d62a85e39bd2067fd5b5b93af4e00d07233c676b185d8f7c53a7685df89e8c6987221a5fb0648b25d6e7fc1736098fcf5b23f92c95971460e2a26c8f2b5437ff974752a7f7bbc57f0f4d8f3a2508b926c3f9e85eae24402886df5e1d0dccea9ecdb79cc9f0cf71030dafffeae7ae03d20b51220baba06fb19784022391aa5167804bd3602d1ca0165a89b1f555078cf2a9d62392fd274c98fe0e3edcb15bde2bcab9416fab53e114fb09751f57593a2dfd0e8741623196a69a1fe168fb908c62b2ff4ffe61b5578ff2e02c58908e95f1111cdac3d514a6d24c1fb9dadc50d479cb6bbd8136b7829bd4bc6f469ea890afb1a224b9e29bd045948ba735b7d71792d6f5f4233bb7a6e2d533d18be1f89e976bba56c9873bc65fe588ec0af253731e09d3fdf42d000749cab4fa1ccfc962af1a2104a6bf601c10ce3286f2c3ad81da209b0fdd0e38ed046a74d8f006a9b6e87e901724ef87628ab34645ad19448a123217933d29da0e4ff916c9a678e0d566d6b74693b9f00a19ee377bd664b8052e4c18e6b7f58fe8b4242031c0e111dbfafdab0cb860c3d11b4336065708a3c676ef3b7c1bdf4ee5e4086531f8dd91115a3c41e379bd5666e503fd2756d6ac83e26ec4e91b7282ceaa659c1d34b884170e065137c366dd341877bb2ce3349a1bc99a01e53ee3f3057eadf6d2c010d4edc24979005ea25bd7c4bc899088b4632e8aad665a5b9874484401d43506e5a953d5750eecc3e9bde550e33e582a892ed110e5a8f5163c04cbb0742edd3858c7074bedebdabd3ed75f102eda4827bb53d6a32e6f2a74d1683691129c15f480592d8ea07829daf02790832124b0b4d39bd5e80b3aab3cd795e98f277bf85676898154522a538296698af57990604144b26605a759c65a925a06ac9ce30066f1013b2a52d65ad622e7d63a75d0afeb5be215cf115259300394171a3297fccdfd48fcc0886b4a6e8de502b63d6de3ef0abe9051d8e1f1e6861fc74c5d2c62e682f7da56d2174e217decfd5256c38e4b20d9ab893d02d41230eccc124990e4a41390ba30c96c5d8a1d1935460573f32f6acce46b34d78596615dfea04b6a3cf78e438b6c8cc60d8887c61b95f4f0a930bfe138939bae5a1c93ccc61a126b5b0715ac7d6805528706826e1b1e4f94f8c72f13dadde31f87296b3870d1c00))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck7 : ClosedState 218 (0x220500040000000000000000000000, 0x200000000000000000000820801f011201000000000000000000000) :=
(br 127
(packet 10 7 16 0x1097b513b17a3556909c64eed89704f47136474c5988b4221276f6784d9e17530f385bd64e4588ac6005240bdec95855fe728f62dc61679bf2c4d691715f3a8d165549886a2ee77c638a0bc63f94271479da646e9ab7d92156aa8a7ebed4d9322a8f5d5977b7e75ae3d6cd964af4b5b9937dd413cf504cf8207a63aad4666ec5fe8c2cec10fe335e12339c2dd5b66b27da76e3dbba8fe0f79f26e57eb7fa7b6d8fc127f65a00a930df676999d5ef33db7c02d5cc243bae0c41eaf61d3c9b43b26a1069ecdbbe7d40775bbb848194cbbde86fd834012900610380edcddbba75b9eb9dd982af44e239e52f36cb16b1c2f469cfdae260714ab97f0195a3821dd5a36979246997ed1c23d97c7dd0d9ed4790baaa40f74b6ed4ee7fb0bfe4802e52389615e2468891c5f1fc822e1152123c93b644687361c2f878360c82ed7fe0fd6215a756508f16c18a52933eeed2421c404d13f97184c48d2997a0eaa933c2c64708ad5d8588bcb9623b2b67003731c7456df71580d822d3de744f0457419456379704d6c5c572a92dca0f2ce610698cb215fd1300992842323d31a8f7929b05a9cd1db421f426216fdde950d9913ba828b04c54a2e648ab0b563934b2de8a188575f333c96f84c0886acc6fc0f6a14f0cf934fb0373fe01480ccee3800d2c48f423498ff3bf6c7dce1fb86459d4f696fcd26ecb11b007c7c24a2f346acb3a84f78516d5a6c8f0aeefb1f56184d08956e28232b9a73fed022266fbf9bca8b9f66cb2e83db2feae3e2e1d3977aee27fcbf26377a7ae83e0c77c44cc974b65de8fde9a0e03075c6dd2f73e0ec03f177c22cce09478607239c47b54e97710b2f3f687ff51cfdd57d940ca5eb6d04f072c7b800)
(br 131
(packet 9 7 14 0x4a4b418f3cfce006c069f93705171e2c357332bd8d36be21e94a4a960c2ade5ef186016568fdec66ffced23df6ba26e74d58854745f58a647822768ac4b983d4c3f601b65d755ea51ab8af85d85f5474c8c2846981c92785e17fb7ece32efecca4c7acf25280479d0655c444e0d2030b06dd69a926c09d176e1468d03ad062546d98f933647bec0b456e6708e3ba8fb97dfaf48781f76d4a5e224ac5c79bab3f9f9ab334c1a8c8de3b3ac8a68b3606b112894e968ad8b27fc547fa8d645d5f3d904d7b82f36ae829741d81af40d9cd3f98b2de0bb2ebc4771503cd7828f53ad62183f13d7030c0a4348fa6588f3d97e0e3819d16863cd63da451250f2ba98edb992cbb7987368f620f9722f4e72e1201785a40f18984365179da8ef8f01fa21a66bed97d23c7ba913b4ce408052a1e19b2268656633be298a2c9e0f9c0fae44bc19e18759ab0ecfbaed7ade51f1f9a2a4fb5a3d19aea97d71f5d3a97ce08daa571c405c70750aa81f50a48d40e568b2d141f16f4d056bb137ddb7de00)
(br 119
(packet 9 7 14 0x400ce5ee157e4d949bb1eb6feafeacca7fdf17127bd41b4841c81052d562e506d6dbf150399d5ab58ae0b141c471671f4e5f69dfe629b8b8e6f11883da83d852a5a7132923b6c6aac67d6828e007c2edffb53ced3a935fe3142cb611f02e7eeedc8d830e6e3c98adcd9bb80ed96ed2ae3de18ca79d6f43dc70ced48805f386118f007251fda9030edc670e998450ed67c48dd9c0127a0f8edb91f32a7cacea8e0493ab9e95ff451949a9b71428aa078a5ea61b01a625b2af11a0b361c6f8724569bc0a56154c05b220ffcd005725e4b5ff8ab9033e6819dd222e57f7dacef349f15aff08b0497061d071b7b20ce2911aaa3ccdff171c5c8525bb7e70d63ebedb5e6d4a10c4d1311a35285745d856d02e9f490589bc6699f0c02b3dc4dacd82966f7e92953a8c822fc42816fd95b2d5a357867c2958e9d41c7daeb4418f7029dda22fdc9eeebb0306150a7c433d348532508df9399d7d665fc3977f02cd77c73315d1f9803513db31a29cac5b0e83111fda13ee548cd07203d86d85004fca16b87e05c5ed90d939e68f91034b85cc7de3a00)
(br 125
(packet 8 7 11 0x30b2e6e136f01a921b26996d9775645796948e83435243cedd782263609a23e82d82c6778ccc6c661c656ad439e9c7106af2c1e99aa81cb6352e357a938ba40db053b802e57e8d332c7ca3fec8670f6ecfec250bfc4fc5da1d4e053de070476e7e3529731f9728e80287b359c454a68947c8b9cfadbfb7b211f0ec3c0680da45ac276c521598f14b088985c93aa042f29ab69fe1a4a4cbb48536336db4712e3f1ebdb33bc10a00)
(br 126
(packet 10 7 17 0x1b2ce0bdad11a810ca6846b344a9ea73714b1a28712bb33581e37a144163fbb73367274aa5ba3f86a4cb60e34430795e1f06d2716c902840ca359e76568322df9463d604e1c40f6e37f35002f6bf20d7658903dd1edfb7f89722d3a7a13aa0ca8bbea2d83bab9f37063831029dbd5bbf183f611c9dfbb740c11e4f17238846e17442c9c292a9e12a1995c946c99312cfab9e8de36cb945e79e79bbd4145d3dc9c6f75d574a6ab102fdac958e89e703e515b12d5aac7da2f5b978966f1ce74784c17d07cef60d3fe5bfcde410d490d4dbbfea48d65817917271618ba2b77b0a9077d43bfff470a1b38a4424f7baaccce9d387e96e0a385809264d6c29be69d3fc8af8c90cf9af9377613d1bc212dfbf80bf93cd39d027c12c6aa83afeffb0543302c3c288d80a814274d5e145b5a8b9e0d28edf6bfd1f3afdc2b94a8f71184eed3f527c3c40cff6d1d258ba19734080f87f8ce13c894c60381312641e76dfb060a4c756ee1a9dc83a12223062cbb17a11f2cf8a85eff4e0746c1aa854dcbd2014f04cc49bc1be49e9d7a78d0560a146e7781fc574ff0c0612f515b26764117b246e15016e31fcf0aa86dc15a2a41b90b85ae33b02525361468121fa13a8eab2ad7896622fbd6a36b34746d7e1850b1dc4f59541bcfe5a5b99ac1f82517a314d195bb3577c72db92cc0061a6f2c1e933763780b52f81ca684c2390e488552a8ee45aae75d0770aac72cf2afae443b4a2cdffde881858c6b8bb9130b4263f0c4f09098bc291a5b127edc13d85c221b6b4061cec551a93d1c34847ca2eaf6a1c38cdb644610d4a89044d2abfaa27d86f7a02853a7a4fedd5be3c1ac2bca2a934918805c6c92425ca2f2a547e00)
(packet 10 7 17 0xb166cacb077423269ee909d58f14ad93d88a4d487ada5e437b1fabb04e6522c6f5b00acfbc350e7cc2a7b3d3afb8cd16feb8a70845c356e31e17acdf2e8f03341697ffd5973e36309197fb28bc8d8cc2893da15335d497b33e46ae28b1d7ec85abb9859283b219e3818eadbdd4674ee8f3e4ad68204d8756aa938fde282bb9f6fcd115f0c4f540e6bf11a0276a094c1dad721c8d9f0e817911a4c3b08daead118ac25e21aafa1dfba8ed9487548d34e222b0f8f7c0af7cfca12e269a613ee41631027f1fa3f9030657f0b642d5ca8a785e68e01a0d79f4b912a32353137209320a3ce931f70c2fbc89812f0da95eaaff61d8a6eaaed1f6c3e6e31c399371afb060fe56e5ff9792d7916a6acf51b1e9e6abe4c7e71419a54430fb7a4d8ba2e7f2028f0bf2518ad64521ed089c52ab93b0f322a660a35d0903a88a74e6de9089951cdc03fc3956e89eec6b4b1d21a13acc4a3854ae6e7c467d3f947334a0be333e95ae0725b6b1f0a951c88943b36f5eaf64173cbdb4e223d11948a82314ec54ce76c4374364bf6150a1e9e68a185b903d08f948e27c2e86f8380083b9cf14cd4018f139dc3d724b216836466ffa72fb2d3ad8e8eb0d40dc28febb70271105fc2f327ac062dba4ccea5d374c4834a3b09e947ca1b5aef66d0e9bb14ecf376f72cc6e7bd67cb1ab5c268114792d28051b81922062712e94355ea6b39f2109293540e1df2caae592c4ff66fabf608736a227e7ef714994b3b5480f276060382423a1f26027ab594cdc21206ce58121b593891eab84b41d07f442fc52cb81de8ab98146377f1be564dfb2be40049e38dc28dc40ba25b327d7ad702bccc33fd24b84e7d5463be2292651d7c62b742094bcafc043ff5a28ac8d4df36c2d1dc99eb5578e654be25941fd3a80f04cea78f90fb9253b135ef8e4bf2396be2c4f67224352b5368e98cbdc1a21c5e09e1d40c8348d5153f02ed6b9c9712a060c355e0bcd6fe96bc717fa2ada9c713a72df27e360dfa00d90a02c7067c47feec7d47c4945492904111efeb7e85b5e4a23a030bca7d48c729a42c7baeb866f34eb7095661e9f9a41c826f9f6f9fbe02b0bff5c75169ca747de17ede437c83086709d9eaf43b359b6aacbdf19b8a5c208fac9651b37c33989e14113bea24fbda33e087d0e60f0a550b6b280c822f2a6d38b837cc6a417406f5ffb0441dcf2ddc0304c37854ecd3505935382309cbec5ef5c15160e0260c814fc1075ac449989ebaa5b11cb1926808fa4dc1751d6734acea1eb9067f31d4cbf7dfe1fc00))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck8 : ClosedState 218 (0x20500040000000000000000000000, 0x200000000000000000000820821f011201000000000000000000000) :=
(br 114
(br 147
(packet 10 7 18 0xfba44d8c6ce9f3239bc68e372f4f04a2435502bd7fe7f1f290f16768201ecf69afacab36c4073a5e47c69c0ca9b855a28fff648947f6d4bdec61835bf705b53cb72df383e2f525ce7029586111e08bfecd01da95b13e470318f6c075a9f043fca178c3b1891f8d272042a69733e789bd8a076f953f8e83ef4aa09cece3b9056d407a407b0b301ecd8329203b7d859322654975659f18d181d227bc8ce875772d20bf10a2b5fc12f36006f281b6d66f18bded58db9d76560ec1574b34214de81f42509ebb281fb4a1fc72235a9fa36ae837f7bafe2d824b1dbe4a40c89e907bdee336a72c11718b6959623e1f63edb1b2d59295b852a115667483d7542cfe8d9cea8582b1771835a3972bd97ea39fdd23030129ec58021322387c342346adb8f32bc7c7156eebd667681db73325858748f679c3cb9eed8eef99da0ec0a8f49a3e24a6942ca2a2cd5bd71d4eb6a5fc46f1979facbb57e6ce764a0e9567dab9c05790400ee751d44a852343ef85fc90154394a39edde3512254baf93912327f7d86d2fcd195496f81f97c2e91aca87a1dd79c54d99f6a99ddcdacb74d9e7b61f8a43f92f85e651c0b20915a5655f5e85a4b0e63c68bb695188baf8cd3046c84953b1312060a4e69f142bbb8500deb1a9ead93c1c0b39b8e3b4b50f2569f711ba5da40a7956bdf41d1a4cdadde169e4ea8136308f4cbc63a8262caf07def19f2605666f7a06153f764c85ad7e2aaca214eaeb6979111f4738947f4e40b533d58b9ca6200a9df9e0d740f56947e45b752d4294bf1286a2312ee204f33ed5369538feb7a1aac0092e6107c0f2bc156addad7105f326570305a9f5e49e2a4df15ced828da67f6efc4a6d9470006fc0e3ac27bd64ecf4a3134d9be369b40064da41f56120cf1cf463e50c2a56de7e6e4dff005ebb12a925a78c89ccec39625a21553d61d28e075b34f71b5e273b697b151cc6e972c2aac60c4db951998d0403893879d5497bdecbcf6c98fc21f8cd364150c1fee8f41fc08f26941aaabaa901862e87c75c08ec1bcf556bfd1600)
(br 75
(packet 10 7 18 0xec0814cc02e764e4c1b759f1015d760b118c4ed0c81c8f7cc331c5c48152faa541d83ab1ce9d5bdff6a16babae49b446515203e4eb37fde6fe6127888802f90eaa539b2614aefbf7b7638014ca6130163fe712a35202da638753291e0b1ba4e2465856383cccb713ca742e561fdf7b20797aed0503107badfd09ef4ad57fce7f354580e41de91f3c9b2a169c77742a0793d3aad288baf48e1b5ff180c3921517c69ca0a560b947a0b51d4252c348902776de31c4dd335701a9e52864cec49b5032e75314d95cdfdacc3c01d42772c5bca3264ccb0506576bf3a719a0a465c73da8304504b5eff18d5c9cc9094b5a09e054d4e949434d647fc3a2aa77dab9c7d1d89e48b35740166f6a0b281c7d423ff92866b3a2649c331dbf6d920ae569fcbfd502c5fdb88dc04bbf72136446e637ba72bce8bd31e3336b6de06f568f4cb5bc98ba8162d17f2b2b64748aa53ecf584508a4bc46608c0c4d719c65e7a25c4c42fb7a068645bb294e2e53f1858445983dd4b197c34937da43ba5e28adba06ad9e19baa979c57c79e760d0aa4208e4bad44f30bb29d486c88dade08a4534e3240ba2864a6b60ba8cdaba864d56c8f7c8eebb5b830518e49a97021aba1595812b18e2189dffa838a28f0fcd65907e170b49ba22f9e1471e04efd892517b7653779221f36cd3b9700a7ce0c64ec522099d5ed29fa601d4c469e7fcbfbce975a30fef8553f8f09078854a58217c8ef83b96fa6ebdc84a556f13c2c45d7e5b01103ce22baaf8f06b1f8241aeb8cf773fe2d423a14d79cffb107f92262cf4f548e4a4935e8f1951ea8d2423d74fdb0b8a2947cf58a3b37eef169978b741433be743aaf2310ee1c91004e9bc859b2b01b953bfce8cfd690ac1487ee19317376946b345a154df1d5f484bbc1dcfc94451f43f9fcb43bccf980dd0b1366fb0de7178f34be7dec7299bf322a0e3f58e6675e5eef31cc74d57900c5fb8562003b535af1fa9982dc50d9735408116218ff3146f00b8b9c7dda72bfc600)
(br 141
(packet 9 7 16 0x423d3f0a03d5f92b1e8d02fc7f575795865f4b63b21b12d6f11e5328c30faaeaae09aa950518c7f7b36189b6da9bd8e1a5b971de1d0cd4a1315b1de7dc2101541ac35ec25f13379982ed337802e9f93332ede640ead918be8cbff01b80f5d98743d2c19cee0cef49915694da56c94c3abc75c78448ccd5f25a18aa32957bc43665b9c322ea857e0b2025ee002c16708b617c8b32d35d5d5eb792d34060729dfad8f121db6e9f83e2a0bbd6458779daf6d95222cd3619b409d53c318f1494f6659ce9f9a241b8f9cee12cd958f140eb00f3b8a7b464bf32534b64dbe2f2098b09806f608954dfd08a371d7c0f145691ca92373a4323bccd8505facf200315929e159b76107be805f9b48e7175bd91d4e096d65a6336571db7f09c55c04ef8bc7f2417ebe14614342803793a2f6aa08ea3fa6ccf3f5d2e1ab34286beec8378c22ef464e2527a3af42a5ca66d7a740206ff76b630beb9e98eca5afcec89c12535a7981693456da493ae720fb668db6cde3347aead69ade5c0e5d6e4dbd7c847cc40651162500180347921e066526383b8ffee2c3840c195c46841e2eab7c2ee7125d302a7a9200)
(packet 10 7 19 0x32e85fc79527164d2e279a66300a73edad1ae697400470aecb3f3c574cf43086119c9a126bf1e3f406a746c39d4af8ca3a2b9625d26ab83a1a2f9401b63c6950064858017d45ab0e45fa89ad895c81c3161b834a8673bf32b63767e7097b6f6b2728db8ca760c6c3ca9b601d2e21199ed098559e06b4b8fac5c967c0530f6e8a1b951c71ee4be298d873edef8871adaf980fbd6789de9c01ba3f6fe857961f361985b511659f073e5faa5713fd0f9e4f9f234eeb5f5f496996854ab4207a81a9bbfbcc82faf10d78da14df9376e8feb775dff9b9b6e68b5af84c2506b653c79e91bf1b2aab0078653dc2bc339a501cfd1f8e990dd31e83aa405b5f400aa2d39f888867d8a8d81d70c96877eda6dcf866b6cece2277f1b5f3f59673f6653cdaa62b8fd96d1638f5dd372c506c3f76c2daa88feab31f26915869d776dbdcd2d2e52c3e9fba661e3c1c2486cbc2057dcd76267858445230bcd7f957d88ff8d2f3b96cdd6f5493d51402a518e46a606dc86a2fc8c10b19a4d129ae6101e3b72cbe865adc5971c4fa6de7047e33a9537de4e9d28a2e92686d8ae4fec54b01b3dfee5f50a60677ddb9c8c4fe61d1fd50070be207650cad446f396cf43a91c87402d54a6f068b4101ce78626a012f0ce12912f6ff02ac40aaba9367c15320e2ed1c91b71b17ccd133a3da5a35f366bc9680b9bcd091852c9c3d58af5e98e995325c43d154bc7aaedee5006aac074fb35ddaeda0d04de6e2fb3183193243f9fbef009501c327114e90ef56598d8bbd18a7e93697164e6530b8156843b4575c8732830465bdf16345105bff092d359805515111d88fea331c0d53a5561a609220bd330f838fa4bd10783ef39f63a9a97dad723059ea7c1d6a5c2c99d180d7d0c69bc944d5d4bd9013868df7d33e1c4b5ce8fd927acebdadf6a96ee552b6478909cca95bf2c360d6405cd1df59554b906c168ffa738180d76c3c62ce0e20fd2089a350df387b1bab2dcf1d13e0329b12250051fed4df8cdfb77225eefc750e19feac4c415f65d5e9ec4f950d59a0df84d8eb4fab9ca5acd26ae7490a5d5c97f8dd2685513b5d9409795c6d429fc22cb47e112dee59ff2a4a2f9f3f7ed2f1ead429d7c46c55945339f480b90e35cf7af96ab862c5116cff20fade266e102cc1389fbc44c124ee1172a88769230283e2f13097cf1a31026e9a9b08c6b5095416f22b04772c03ce375e357e0632b9c00768f55eec4cde1ac22b495c73c2ef073cdefa0dacf50d252bb0c83701d9e016fe7a48f12a90a3feee67303e020521716281f72d558015acc1fddb64f0225d8654c234d15d8a148751b5b1797f02741b24e1e8d3c71da6fb917be6e70866a698b6b962e8362d6455800))))
(br 126
(br 75
(packet 10 7 18 0x61de9c45dab08e1659e992a691fd37dfe02a3e0cf1bc5286180a2b6fff0f94fd2ca845810c15fdffe9e972150ad2212fb57cbf7fd517df17ac8f12f0c58ceecfbcc7cc0b00f6815b99b8f3579fbc65cedd9737f797759957f64f2eac24ac7d8fd263c62bde8af309d5010d6a7a25121b3993b64c27a78c7d0735220d45c00991bc3f97c0285b80e4b9e0475fc95b2083f32775d510e8c2e2c2accf61d100926cc44e2f8c29b45169dd057371cb6833ae2f6b9836c8fc88f6bd973847d67dc81d25ec1a1093f8f8981e11b61d2088c10e6fd115e2b118fc957f9c10a5a178851e4eb6f5ea70d50ade9c836333450a8662d043f1bed7e85bdc49bcda8f1ef949978f4f04aa9c1bcbc4b04fad66c36da33d2f16945d4b3af287e99c8f76aa71c9c17e936d68475f986711247556c1dba9bfc56f5a3fa417d84e8819507ddf159949df7e70c99c52c17ebaf74e2422494824468fa378f9bffda9b28f7a81599193e83d1108390a41763708ce7241f77ea3bf40ceca41990807bee9a64057967f619ff7fafb369584f93fb415602e477637bc308d6d97b7a25124ac874a3399c9cba49fc00da2e822073e751f5e5c9c99d739d669b9150144af917fd44cec3839e4096f145e5adae47b8ef87f7d6f4061fdd3a03112a0358772380e761fdd1dcd5d9cf9214f2a3cabc44ee09ed6c22e5e9a8f7891e973b7e7ccd29905d5b3a2323ad82f4f234a82b874c72902967bc0bc3a61071114db511284cb32242f422c505607192ea7cd7f7cf13d8a23e4df04c5948499edce5ff6e2cf05629fe2ac51aeade711433e57259e6ad23e483fda4a3b1be3fd2ec9b2d835671ff14e0c18fa174889cab86554cb704820a10554f4a220d10a5cc32ebd488a09c669a09f57d81cdf5c7340f9f6727d9bb04945af2c93b7ccc5271c16e72c0a87d7989be4fcd3f0c81d263eb124b96ba61669b1440900908a8e78b03f682ebed0ced0a41e31da78e0d88f7d8457bcaf7adb31a380bf8ad25032a486652622574eac1eaeb5ff2545f20183c1b24c1270740ae0d207e3c47eedc43019f93903dd7056903ece088fbd51e320e7db669e43c8dbe3a2fcd2e8f1a0cf32bf0cc1eeba5e433839cba9e38e198a01f28051800)
(br 81
(packet 10 7 16 0x16f06bb1c6258d4e1f64fffd54901055d426a08adb9529a4657e004b26df0c28fcb71bb13470fb73488e006717ab6be3bf9bf6d85e589723b6940f486438f46cd2740bae1e3ec38155820bbd97396989af712881f15edb8abd10f2ef7081d3ef1eb74e26d4978639cab1a7193a293dcd815905273da275254a9740a9dc7acdfb940d42c7196d6f15be6a22aa0e1858b6cf2a68b99a063bcbc656316a4e63c9e7f12237fdb30ffdeecdf7950530e7c7079e58e209a0e180397666fb1c7919f5f1c14be5b940f8195a9d18b0c0f1579eba829e2f9d861f0edd728e6f20266150bd79bae18ced6583cb37b530123fad6f95ba748e37ace04c1bda4697c6f93f2cb765cb70918af8c662645a2e1c68d6cc8b30baf117755af17a8007c9206dc39b619165f2706d666111a8a4c3b220d1aedb6383f0154b1cc4e9a35716c414a5bba186a91767e191a57fcf044f7015c5ebc782d24104c6011375b5b312a24cf619b361706c47523efe2993908cddbf8067753a44ef8a4e174d40b3763e615ce8eb3fde2980ae7b3dbb4cf066d994468805d100eb15a7839f3192921e7cb9070297b86ce49a28975eb1b416cd48570fd25bfed41b5c2d58fc3241d4a3061683ccc600c80c64ef2f0120dbd6b72587adb9f876586cb5765ee7e9642fa5ebb966992cd104ee81249fc3e2227e4ec6d0268e43f88209e41479a35f3acef5814072fe3388fec4148b58d0a8a6cff6313f8dc45b0471224e3f34abccf2d87b930912928595903ac07e70d2a333410e82ebe2068e70cee498b8f25d6255e702ab1aefbf1da6b5a31c44a672456d8d443d2ea9841d46bfa0bd8eb8d6ab272e93fca687d5c7815ec3acb2063a48932e579b9eb5cb5e3211c9dc379eec4f5457e896b845b1cb4898dfd619fd6abccb808d6acc262b0fad6220ed4b74766a527a39867c4086cc68894df60df57468e6dab4b17107e600b18ee8a37ba45b13e7452f1ae02821c381610261b95c15a053d5b25c00)
(br 87
(br 130
(packet 9 7 13 0x1f43ed30ab241e5dff603328ec23d09c37a834087681a1dbadd2fff007fbd3aa94d153eba3d8bf6a2b944c0c0bf892d1c2b7e5a53c0021da15e36da016082b9993d7eb06ff0b11ab1a4a7b181e00e7d5f3adb4b122fab9bae43ca7f93ad0eb45cf8cfaa2db3d99d6969df8483c8bb29c16f609b948c4c8e2c61ccda902c6273adffafdb79a1c00152f5bee363093004ce708e7a523d0390f5118e9de6da2da3bae476c5fb54631d3f3e2effd06d9f91ea85df3097644566db01de4f6ed3437622af9adf596b854f32a203792ee851b4472083915cbef033c4560587c35457ce26a453af745c5cf42189d44fc4e27d4ecd0d241ae9ea6344e639458b815c9e2e7a7338a12830f8f90686b298254ef4c8ec81a0222179d95d6bd85a230800)
(br 88
(packet 8 7 12 0x3f1e71cec8842e33d304addffd2fa127663561d682fa55fc6f84bbcdbd21a55804e830c6bf727a0d021941b134cfa76cdc08a7c16a40b843cbaedb3898af1193a19083ae30874368098b63f80174a816ff2c207fccaa850fd1b99700d04f8a5a26c80252081720163615aa896d67e62ecb0ed031a7afae155b557327f54636366e7b76250abe89980639ed6a7d91e8689c9fd3e9847792e4b862a1879a83812d606a1e860a43c57f9cab9054d9b2dd8a5505bf8b1a15c2fd67cf260c33f7d00aefbfcacbcdd91bfe8e7b82e8d7143d30efc88c200)
(br 137
(packet 9 7 16 0x1201cf6dc82a140c7ac86b31519c7f815ad6fac4b86e4737f68387d2be7283942337c8970cd3e878056de2bf1ef7be292923f01668f726b4e09ad0eab499893d6ea031b5d9278cfd705150c83e2e70bd8d00c810295fab72c180c51bb417b6e26886dbd137fe2ff6805797ac867bc481dae1c490ef20b59dbaf31292c3df8b5abae99d01cda11faac736b1aae03462389d597198d6dde7ce9221558fdae91a601e011cd92ab2289ecedd1890ed2f71ccf4b8716d21c77e9aebf4cd48cf893104b31ae9d19c2c88e05317005f5bd676111594b387f7c124f882a91fa31fc2dab006e0bdab227774d40812199b66dffab21ad0c6ccc6e53398444e1ddd30b8c98cf29022754a243b46edf7b8401745142a29e282e247ec5ebb881874eac2aceb095231b4ac79e9e8d60ca0d6263b67a1505ce138221f5dde98f3e7a732caa9dd582d26fac1065c6c58af62a8b11d1e4a40ab1bfa59f991d32d340d8998a215bcde7ecfd8dde07a847c8dda9ca093a94275953790bd8b8701de4fffb5dc51bea844e8bfe1027e2b792a72118f0e363b521d35337c0a2611cbc0a21c6bc0a881e5a454433ea261086b020d8c88af2b16e2e14d5e62dd01cb5f775a67bec3abe4c81a80ba4800)
(packet 10 7 16 0x96da5f0c6617a5f8f93bd4766670b64d68f215cb33ae7fbd32ba808d1621216e3f3e896374b333e2a5b290356b2a9a9557d238576addde550a5e820ee8e8cdb9621f68e631dbab7236b99ede91ffcc94cda324361c77a010f7d744959d94f36dad0e1af2e5b9a335eb606c09712aeb13004ea71e5b14034bb745556547d86876864d6a97005bd28e92c93318ed3451487940d9c1833c91e3d9e4a95ee414655462031f19881496c28b8f740eace5f2715ed0a4ca4f15daf7da87cde9704166d4e8d10493c932bb35b28fdee4673af31ba790d14b81b78946a1014c2157b4ec9b0ce5220b4623c1bc712d2739c47f7ad39e473151d4ab5b3c9b4c33c63225e2fd5727a9f3673927d9ba35f3f92ce59f2389b938c5e52ba9650c2f0969cab9334da8c01c8b59926e2ed1224d4a3bf164323a1f80a8362dbe1a3cd74f955013d2377749301c749fce79e20627f64c16d3b5edf290e9ba7ef8614f56154c787973d52433d4cfeebf05b14a06e24376c3851eac19febe2505961d3d405d0cad3b8fc64b82f8b0ed820ed660c1b81df1d904a93aaff1fc00a3aadeea74356bc10db98ef6c96bc13e07d7d8efdabe1127781a9dfa19ae34ef91f687408b37b9df1d0b901fe33c20b65fa5a1c4fdf60aa5c83e8d75e380048f286a157f886588989a42e1774a95b5acfb181d82259d22e34571d5f16ccbec1eb062a193952be348a55e6d2b69dcdf54419e1b763f7dd91e3f711cae742b2b87315ab1e6e3501122824ce9ae737a5823ef1263ec6ac9853552e7d642a9623948418b03e2bfb4030ffcfbf67506b8e29bab32ff91f0a8a99a4cc3f0d9d01401cde2d8f9f150e6c6887c073c20944fdf3cc7d99dde81a3ea090490539ef182e6796231e7f368f38f34b08da06f55fdbe49e3938279f30a70fe669b163eea1aa6e10b9f8ed7e3a2ba30d43091315d18975d1dcacf8d0fd4a82e0a2b4b631dabb47b494f266cad98789cffebafafea0f69de00))))
(br 141
(packet 9 7 18 0x13909b9c8a4202fd357e24c561865933325ce5427988ed204aed3de2e8205830d62bfbf498e9702efbfca738b4b3bbeaf6e774a2fc11ee822805a600a066ad55168bb6e7db2996e3647026674d88843a5e12aca244399ff11746099c23cdf6912fdcd7dd28afb777d48dad72341199668719fc8a0e6617ab4a2b2b10431c3ae71d60a36d9ed4f1bc1ebf3d4e88d85b424f69c1db0a44c23521bc3751cc5f363f6de82a4ff4b44c143f473e56a7f65512672c61d9f85f357599de7f862ee3c3cad3f4542516198e2b5fb0d40547f32459a98df63c3713dd7a8588909e312cfef99d7f5c63214e8544203d255680a1cd8f00179efc09ac19e227db5016eef5c93e323d3f76de99b9ecd19310cfed085214ae1c691a7ff3ea49061e0495537d6d5c6943857d6874c91be8c9a00f03c69565e4f40730de8af5201526afe4e1a0eb750158acd0969e287b0ed310cd57d2aaec49daddbb7d071e15b0772f3256a6804dc3078840f27e46ac99afe434cd50d60b0b2564f811d824ed1374a361c9bf8d4eb439b4b724f3dc02ce7452a235bb166ea8862000db37d5d3a97c8ecef4a57f929a9d60934d6c26e919c62c46e484702d5c896ca519913fd901c6cdb9d02d6d14dda2f70ca1239f29436719f9fee67d1e595dba33e89d2d675e41db9e3713da2f3d4d1e38f383e16941760429edb0df2128a5871b2db552b386e22e616859fff9e15ee3791f187256c3a5e405bd5a226d34eb8c5316f0442c8a81801c0ea4a1f28d200)
(packet 10 7 16 0x20ad689a7ca5d2459cf5f410540f6867d84dfb90516b07968119dc0a0d145c1a3d26f608a01e51e0bc208f0f5d83a4bf5e25eebf4e26bc0df2f535cebdadbfa76f0588fe928b68eb6fc02e7e4a742c240ab22a11a76f16c619bff6d727fee7d283bdbf6cbe7d68643c8e54a1518601dab63882caf8bde38c6a9c59368e7f70aeaf33572c90b1b64adb50afead1c7968c0f36971f1bd8e87eaf7cdcb05b317d880f058f211dc789a3aaf7d146e0cf7550b19fb1912ec4a04f66ded968390ba8a6482b805781e2b5c6a42174d0c9d9bba533174678d63a70a92daeb4f20b69f5114d4df5f4c2220234c48f8f304f5af4187016d2e81ff458d5d9003155270c385bc27a2c2e9be2eb64bf873517ceb331b51f74a80ffba65af4564d2cf9490bedf9e80ec56af6190c8076a49d571f9ee553f8d17af022f9820302f845a407df7922b37584b16a2d14edeff63566ff725088fec9bc595c8ec1551854ef42315c154ac6fb4c5001ad9f415628c016244b0c0578380e6562098e0584f207955388c7af8e09bc91b8a045055490bc97c3f7081e973590dbfc80f60d276b3285f3f3d8dbe59cde4a9861a00381192a08e2079ed6f0bd712b3d717c35ec0b163490f88e698a4c2183f12a8cd1c111919f0729f9b4d69fe701b698312cf36f51db922dbebbc20d326ed57e0a0035face772a4335ce42b17691a8a3439e740a5639f1c3993a2a3816b9f41afbbd3c48870a9660512f686da6d278f063c77ad4fb1c863cbd9cde299f53e8a61ef1be99ac774592a903a741e87f8c634d4c7781ba78f302442567e111f7410e0c26342c04f712af39af9c76048a7b6c4be19c4bb3f0387a100b8fe35918e4a5454ef3b328eed838e16ac408e8cf52c6d0d16d51136a2a67fa635e5777cb388355e47bf080bdb2764cbc49dbce9d6bdbb48b6d49ca06a88ca639dfd683c178720a1a3b0cedd9d461411c5cf1cd5ebf1ce3c4b31faf3916bf535cbdfde7a610ba7423f876893bc5ecb5d05e6d7b139475e6405374fcdbbdca75bf8e110daf0c6466b66157d98663739af34b5a588a4a20341303fc5f36935d8900d0760fc4e0d3e3cba9eb5b07a99961333e276a9b8449d4b7775b03face9291671a6dd9cbe6bbc2d6d0c58f6d618e5f497281f326785f3f42468cffa826bdff0c36ecba1e6557958c18dbce7328000)))))
(br 87
(packet 10 7 19 0x6b3a68c3d8010726e16a6b589ca615611578961d424b927edf31228a6a1d11724fb4bcd3275118fca9b7fe5b3742483d754596ef4a9538a99ea1885312b2ec852e03e033bac29df90b096cfac5039f58bfe6edc1163afb56008bb4bcf34b0edc338fa77e5db8c2f8e8290417af525b82777a6fa21b846acb0c6ce5ddc27d73ef0717741ddd9cf0f1140c785c1109816c6d1235dbc7deed93f36b56df20c4cf4a6376582996ea26ace2e0c1392ea0984132d3b285783f1a86256593e0f01bf97f5bc0c49133dbaa951a288f4b0ad81e20a4189437ded4dcf9447431d228e57e1da51d5dc0705573883920a387deb7c52b603c4d99a352729ed75901adc80b2823b12c3ddc190fda915329d95b23fb89ed4eb1233738307a089bb141f9d5b54d865865f79b2e55c9d4147650dbba7794d09e2f1069b3dd089a29192813263f5323db972467d6380fbfbbbd2466c620d6b7dc2569d3a88dc891d61aff69950d904bea23bbd136df882269c449f42246702a2324ba51e7441f1adbcf29604bd2d7ebacd5427edc8476550f9a9314c5ef43a48e1de0c73075242a05b629c799711bcc13627b7bf985a33e3f1ef94228e763c3183a1e5b0316e865f9aa327aaae1c553c464cd0f36449a03e0c4976624691b3e54f9403954c186b7ddcf5b71c3f9ef49e85b04a710f0c4cdd41d7901d80032c94030fd686566e340708645011199442a072280687852de033f479ce4490605f05f0d57acfa35935d47511a9a9a8f369d4caeaa6f79521b51f9dfb9136d28c6bc2400eafb5e15d0a32c939ca66e9bc8e5f986cc654000106ba61b388d49e0780a3364a1041721b434f3d941f127673e611b5e434be207272d9701432bf42a02913fd0a9d606658f07ea5ede32aef3bd58d9cbc4e6b9db6870da5c16741b3e4923ceb9f99fa45bc2eb77119146add2574aaa1183802b5ed9dfd76cb1133f39906cd6c9c3294882bd4b9be65d28fe01bd43c5291bcc0d172d09c5e2fe9b9208fa8eb0b6d70240f7df561dc3615ff39cb0fbfa83201cf2780afd1b8c31dd4f4443905b94258ada061655d16a32ddb46c86b0cf38b0b4a54990c77d633aa4f18de3192007375de43470fb3d739696c5845fdf4ea5dec79e571a3d186ef35dc375afe0d79c1cb5e5715bb9f30758de70b0c5d2037c8cbf223e297e36ed10b0f0386bbb9fa22a323921ed2b29b7f46485dfb8ac6ba1f9e3b67992dd53ee1e23806146f96b83efcf7096e6cfb5f113db1884f857549a3afbdd0d9827652986573fa8241f96277fcb5fc36b2ebd66ba1a7fcb40757e39074a044b525d65859fc47265034d48922c908451b422ec232f410e4a038efd1d3267ee1d901c0b8189294cad4c1b36d27b8fe4f6d12e0939327196dfcee3275ea0f9a897bfa6e791909a2f2ebd051c3b023eeb01afb13fb24e8c7629ac2fe8beda00)
(br 81
(packet 10 7 17 0x215a9d50eadafb5ffdd0e38771f39054bf850a0fac145ba4a70aa723bbe975db920ec38928f400e8b24ced16d60b19ec818a39ef341874e6cff26210500299655f4835d61050bf4b04a5a1080b44c59be26acf442ed085df5d72e77c6db3079fdbbcb946a3364e812525ddb1901816dc00058c199c04f6d536f2ad7a31747082591de8d0d9c8ddd7a7fc51799ee8dc5aa299937537423a8c8755887a0021242b08244c1d12f11b55dcb19302a6e3fd21b8a2c5629164a6968801dd70a5c2f39b2c2ae5af95ee72665394d3590a1a5d46ecbb0092f8b0bf46dd4bc034a1a72f3aabd0e0354fea886f0d78deb07834a6e70dfced4c9a096c6c5d629cb83d2d8612b85b9b63d1db529016e7c8bb3662352f8c699511ed7fd8355e4446958188cd3609b9a73bb1485b7c87a70101b83f666d58f1ccc49446659b3ddfbce45f64ec727ee9921792dba81d48d883424ab2ce696c35c805d44a93bbe4f8f37e356abf20b05b2551c2a1c71c0170f4f1ac09f4f3cc61adc14322f445d994d15058bbd43e393d7f06933c3a677aae5fc336ba90aca210cdd2ff738a6951ccb78b1225f1efada931522256a1d80478d329cb3a642567681572e93ebe2fcc45ac556abeb6ab0e526bd1ca19852a74749eabd91d837e89b4b7b8c14c84af0d3934bef19bbf9f581d264cc178a295f989573ab85b03f12b1d6738d8c8d537bec1f2f676d395468e74426a16dc632943a8dfa92769c8201c786c50557d05cbba9edd39f1d74826a7208216ff804f57b8af5e12dce97263440752eddaf4688e5d461f7c13870f865e91339ab658554804e27cf0910879b361a92f078124d4c1f4ca5bb45f127ba8668a975601350e0de01ff460042bbedea9eb660a470145ad78902c48f94c4d815e1a62db8778da318bc9c390510e03869cd29db6360f33413dd149973cc0687637cda36043399f98be8f062e9ce6b654228cb36c63d4465355c2ed5da84e43804d2ab58ee346f323cd400e7434fc9efda61187ebd839d025a8e0a1aca03457f33c29f6e083c7705ad6c4ee4bbdb21a97f49dcb13a29eb1658ee5d654a1bf16aa4dd6e590f6469ec92a2c86bff4c0f6c9be9ee1eb0c83be9d97de2321974ecfd383c67e29e71b2ef2521476200)
(br 141
(packet 10 7 16 0x80377301be44b7f5bc2cb0e0eb6c2bd45acbb22dab9aaec7de47b5001aa5e92b19c336fcd78fa854ec4df04b8342bdba9c091aed6c70d0312bff7c6c88b508f59ef686791a65f5a532772d206741df56f6c88362e75835bcff23a8c6e70c026beb14e58f91fd17c3aab13c1ab217c5e544a5be9d7c969775c0411136b517719b4a424e7477b8fd9de2e7dd195787e0b50710e5ccb022f0bb409acf24b8cd53416dc029204a3d1a55c2bfc5eddf6c6d28bd3fa368dc25e8c911b27ac2930a5aa342fcd2bd51414dc8dc6000927e3e8aed3b251ebf0bf79d95f3befb3b5d323f986e8c18d740e10d2194bd75ba59f8eae05dd9d26c7b90a73dda60584c2d5e04c5b08bd35713e5d19b930b939bb986e2f2f1802b7095097bc2f428799b5e37929ba372bb3ca5e19501b484fff18c307038cd766db64e90f79e1a4fb10144961f19cc983901f20b3ce5a456c2db229cc58e240c2ead9f2b621bfd79f7c3710b327ccdf1e9635fa11222ab48c00faf0e15d02490edc67ecfd8f3a0094b9b21a40a0b65fe215febdf6528c7aace448f7efd2c86e32016cfa629de59a106f9e6aa89a4536faabb63387546d2827ecce32d6852fcc17ff1ce12b518e20a28640ee332415480f0196925432cdb5c40515eaf350fa1b7a1898f2137f4f759bfb52fe46f217d144bd2beb4e6f53d3499e32f8661df3404a38d27cdf05c05e6ea83609addeeddf8e12858e70861c667d0dd67080d1f1c18391c0006088dad7fbd1e29800)
(br 147
(packet 9 7 14 0x5d13d186a248ad4cca0c3b3eccc6b84dfb3db97c8113e6bfd3cb9f28dd3a2c320e0da92775735b03228bc06ab3136f0e978d6945838c37db1faa0e8c85cd7f984050733fce9332e581fb9af1df12ef9c5be24d1c446c20d1fcb37ece468bce65cc190e6b2ffade7a83d75642d9f9b9a6487083acdeb30a410fadcd8e7611c1fa8c9d81c0ec00fa5522cfe9bb310ec38ddea68f77f2f35c11f9ba6112e84aef62c2fa26ed176ee67058de32f246d97d3cc9cbecbf3945bf2729a3dfbcd758e107fb241bfb036ad0e7c4f761f636653718448f929d75267feba591b09d3a75d7f8a86c1533ac90e579f111ad99f6cf90ed23812e8732a48db276522bde8a926639b515059b26cf072036dc6cfb410dd73350e1f60314abdd2b5738aeddb7808e018af4d1f7e50c896090b3575ad49082ee71a221184a10150e08bc9ce9c719af1a7a6102f342d89a41c037df65ddd67b77221381bea3e2694cf96ed19c34ed44ce24e97e821dccc831819ff52916a97a3cd4e0aafe2bb313c34bce29812bd8d9cd0dd166bc2fce7427ddb02af3995caed384bd98518784f148befbea7a30e03c437b756751ca66e6c89f1667622b96d0a96697fcdaf015c69ae1418f2aef85e6e7a9c6f3a856ee5383795f96f19619d0bfbad7475aa373f286ba6387c68ebae5843b38f41a9af3d0ecb207469ee1bc72fd93b269b1fc694cab1992044b35616ad5a5998f9144dff0a26769d4121628800)
(br 75
(packet 10 7 18 0x88b437e7e887b44e9e2195f12d59a08423172ce50ba25e600a4ecdb7c87737c1ae29cf1a92514d471dddd2adc2036f58ee87a0e8b14c863986c3c0d5800394824d874cd542a16e6de1f17ebc281f098a723cde98566a1dfc1094ea7504739efda5a0de81f41751962d33b22474488d1dcc29a76da73798acf72e9e7850fa8f5db9714d305ceaff176a62098b7f1e8d8358b9f4c38b6898f9e83d50d69d0854074dc2dd41a0e194ec47efa6df0359425d7392558cfcfe5843d56e1e64c6f188cb34587aa79f7aa6ef2772f0a98e1f36d9ba6c703fd5f3fcd5f1601b554ae7690fde0bfb1748f19f69a802219ead0d78627fbc89e6e8ed7378ce71cdb4d4181dfaedba17ffbdc12b2f4e6996db3526a436eab4880f74649a6f9b8ad645cedd433cc18afcaaf7b610c55e4b2fd27a3daf8120f8e3f3415ce14c869ade0734080be338064f5d3b676858369117b0a05fd522b71fcdf79e008288f65177d871edd28f801719636c4a38d97c31677fadb0be24b534da12c2e8ab88eeb248dbf60b45a1027d6a89a2540a917c83dd6ce91c2d07c58b7122562dc5d3e7d9476895bf0f8e63cdfea40d85e25d0db04b92827526d2c15f9e3a3df7636b89e44af5d24f98e90d62eb678a1817af328b75dd4cb4e652352d81f7d33ffd04065a8445c8b286f835b7518cb8373564897bc0ca536a99fc00a962ca58b79dd5bcd2c4150d2b72b026d5aadc82695caf09364f03d3bfc2d55199cc2c53ca4e9718fd0c6e105b5d3549a7897b84cf263f3dce566d44d421af8141f82ae98a22eb0dc067c77aec9cd5fc01e239ee73bdf85b210de51c2ccd441916c68da3239f8a2c64b8803cc4f4f31ea4fa4203e8c6149b6afb9e9b78159959805a961cab0b038ed10aadeb97003d04714dc5ad97d4502f1610a4fad509e99a3c672ede06698424a78d928b6593e84d704bc590992388f0dda37ea7955f94f8d9f3af6fac154167ee42d16d3a008b453396409bb48b3fc0914a280e115c33c3775ee420b3cab1080d91ef9dca5cb627cd4c04592dbd1ce4a9c382bd4193bac00)
(packet 9 7 14 0xfd4321b4a588bab3473165c0ad42511b4e960f348a8e3c8ce0c07fba4d1022ed2f04b86431e75a14f8e991532d09b88aba3bded2e618f426ccfb8dee2ff6d29e47519d0908f5d7b0a294fc30dca6af6a78ccc2a1671d69e0d2b17f1b90ddf343fd8c4ed83f6bc4898253e61fbac7ece288ee14c17becdb990c0595437c59179931bac233d4b31962304b7067a78d3d21275f47680681b2d072f35d7988359fbd9a2b8b0d69e790a3ee53516c3a87924982b70565aa6ca4fee76023a20c18c261bd78b5d950ccfcbf11791709184fa6c6bfd0763cc5f852595e584f7cd9cbc29950136669acc95fc69e37ce6cc618b5955087494cbde0d59291e29740595a3cfaf357c3d8af057416efaa7f8c64c77e263e5225b3402075e8178560c69a19323c7bd140d974093bcd4c2c93063d82b1c971d5ddb96cb6dece6f7f4f26b5059f2a3cb9b002169988f406ac5da6ecf9a083990affcc008cec5625f5806494bdf615f17376e605dc779b4c6d2f846cb3937038b53570fd273b2ce05e83036902f853d467047f987f4ee33a54fa1004c4b1da7d46c683e86da75f800))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck9 : ClosedState 218 (0x1000020500008000000000000000000000, 0x200000000000000000000000001f011241000000000000000000000) :=
(br 85
(br 82
(packet 7 7 11 0x123c494af89ef652ff1e7d954e85a1836e51ad88e53ea4baf06f17f770a7d676f9da0846222527c5d7cfff457a6b8c127e7255c3fb1596479466f4411e4c5ef88b4899eb59f1afa11345e3b6b96cf9e200)
(packet 10 7 18 0x273d978735d2764d909d68d4dee4c68b9ea2e318eee9cc3d4e94a9f00432ee62a0ac593673ace3b07226464ea2258369ac303cdd9345623ee2b12a4d5369023e5181c033fd1ade792a4ead28cfcc33ea298c7e8ceb8d5bb3be6392f032fbaba6678db6f10cd93647fd898a1e10186ddf1d9d3902298979d59cc17586268a02c90416fd0941c291208da41d3e269cadf9621c2c9068b2a465e3f72d9a2673aadadb0d64c1b3460c28efbc2a7c86f9a5f2a72747c3333fbb4a21292d44b70696b3a6add5f05ca1c16b2da6b2a9ef0e1d2fb56a56df24f5f56b97afebfff40d61de9cb6d02a63a80719cd33ac1983c548cc4fbfe7a49bf495d39a2ff468eedaae150602ee795478e683cfc3842e2ab2903d34b505add8a85e1396d0934950be91266cb594e05f2668dd994aca7646fb428398829971e4bba030ba4b116a24086d9779f0ebd02e5fd079b80b609197686cd5a3e5f04ef881e605a47c3e27af6f5f28d031f3063c2a1db2f7d157d07c43cbe166c56f2145c241d2e8f9ca8d45a8e4765e97550a16b616b6dfc2650e52e193b86d4a9c067fa36bb82ec59a1096aafbb1b1e4c4e5339e2e9f689571a9a584a9791afbd26ad9a982fe2ea643f9438a1396c64d889985c741f6c89fd075efd842ee56a212263ee0a74c589a9af7047b95fc99ddbdae7a36b1f371a49f03a60cd1efe38bebd2f4805f2b8172c7b9e737a7468c11c2f7d1dab0e692efdb3718254bf9a3381e1c995983b563ca84b3ec72a84602bbd8a9f179a83fe51b5a506a653203986d22dbf591bb7e541d5be9b49fdbc2873e2902d87446701b778871abcaee8b68390c4e171464c868187f733b43fba44b81048a91762474d3bb61d014270cdb363af15317607a04077a154707ba94557932d21058da05d5cf071a5079f5c093288be9dc452d46d750fff223d761cf6dc170ac99c527b80ce1525a4b8a0290a83a705bba826fc98f1d45665945fed062d4b55e84fa9a8d093dc5ed920ed7bf84587338c05829d323c688557c5fe4008bd2462ecaf3d5ce117527e1d55f63ef616ec7d2e33df01b921292f13a7c2e3e562684ab4e281f195e60b47eb66a6d738d1e245b41d557012365f025cf0b806dc523f0a4cccc31c73c51561742d866e2819c9042d158661c26b09526ce35f37c1c09cafbf8bc7f2e752f77922a92ee112456c0d74bc3693f5af9abc653b181ca6fee6143f43269cc6ec4328611d4b3750fa522a2f9ea804a6eae9b9e46ea072914a066965d3592ce8987cf234d964ed8d739e4b845761eab4414b73acb16ea5958218f0719582a2a4a55c43cdeaecf05f8126a69dfb029b866ab04b7410c1fc8c1617d0b82b8012ed77dc7272704e55e8a0fa573cc52161e18452785b417a6694e4a418f4a7984e3683e4f5ce06d83659d31cb31ed889ce62db1d094c7720eac38fc023682f6673d2c41575cd58b41224cff3e658f6d9a4637e81d3d751e0194a2203db470d400))
(br 115
(packet 10 7 17 0x474b840ef5b134d596c830889cfe87146d04ec62b4fd9f9b8e0e051bcfa29bc21e2beef896058dda9b648001fa5557136c7ecac0cf29a46391312c65c6cffe372042132e5589bdf21e5211ffd3d9b9e5b003b13f4ff41967bcdc47f98c71f5490bc5498c29cdd23a64b44675d11be15f3b095194fb3d03ca091210d9589d3fd2e19aabd36e398d4b190c6cfa2822e3c99f0f74cd35a56da9903af1656a5d126bbb9eca134d3755cc541e194a16307bb92cfd584f7fb6fc2af02b8330cf63e1339b6b4d0e08c553e99a5aafc7eb53b7be49fe4e2e78548119c9e1f2f04deed03f29ea10e19730ea9f3445fedf80525174fe6fe1951857dbd7a3c6e18c26807be3719f6e1f72b7fe94d8fd10fffba6592a1a7c3c28f86176308e88a7275e625ac69882b22ed767429db47105650c9315b3aff004af3046c844a6ad2b7d14288b5d1b359d74902adf8d846887671aecac17d5ef3c62dc5847b2230f10a0c9a5926273559bd47454aa1080231cfafe8d7972202b13a51e9aaacfb1c77bc48163434ea2fc1bc252b5d5c4799ac3e1be54cd0e01a0d5ba2352163fd5c7fe0f122c9487f2b8e41ea5b02db4658361e148a780c547e10fc6f7976b1e42aba2b746efde77d874a1572452efc952864d8253a58dffa2f09c67642e7e069c002287474142679be699df06c1fc25b5d9c138d0e0a03bef2435a9b733999b1846cdf05bd07c6528d35e9fa003a3a56c77a9b30a9e29d268c3e858ff853b580a725a5ea1436ce704e58b0ae10e65309e561b696c87174bff045b2eaa8563fda05c5a95901e181722458d08e5bd8c925422065e721249b353cd56b23da74ad69ebdc4e73fcd4da722017f8ae84e56fc03e642313589372b1cd9a58fb4da7274d9be69673524f77342a185ec3a64772e0086f1ee532543469be5b434f047dd5249e4c36773d05c2e6f57747c9b5e56153367c8a945d6adc9e2b2509d217345146babcebf174c88ec99685ccf24ffbca30cffe3ff1003ca734c44a2fee1f7dd2b0d70eeecabd7968a4206a82914da68277cb39bbd2fe9a3db22f95ce00856a710674c7adcc46e686dbca8a3894c204edb854c3334cda892152e68102a2afdd46c31df2e946b55c96e7a2ee89c00)
(br 130
(br 88
(packet 9 7 13 0x1167016c0395712bcaddf1aca4f0a468d09bf54cd92683b3479a23e3dd41f559f739e8bb86549fa8c700bf0252cfc0abae43591d91a676bf845d77d17c86eb25465c9967915b55097298e83c9db2c8497c4847117387c894c948769e3dbb0ec2c2a93e559b10f8968801feecf947ca51d50dc4aaa3118f7b2251e8bae0314a59bd5bdfedb3402fc319de5d7bfea206866a03c9922dda214bfb5c695b41144471e09322a7ddaa15286ed5ac7b6a89bfe25736bdcff8cd238b9534caab90225bbedbfff6ebf0ec548f5ef813b4cf1dd7deab9f2789c00bec275abb68eec8ca99c73f2bbb33a5e36678c827d04e8f719a8aef1fe384bb13a64f284524c7abb3a3a6878232a59226ae235219eb3d90422b55c826f840c3cd11f1c45995ae680582e0dea522c84927d9b28490dafefb81c99f8b90c5263b26aca151d8d6260c0623966fa20c77e31478caf8cacd7d36e02748302e7b75e4000)
(packet 10 7 17 0x1e10ef6707c67c0c0de21a6118c35ede66fa2cd4635ae2db2c3c8c25fc14da6798cfc9e89ad1d2f676596c26eeb5ca2bcf9e33711d91140d12f304140a0f64e2f5c6c887e2dd36ed6e80854ca6c27ba2a73a0819e65bb3959ccbaabb57bde9a8fa1dc524e64ca905b48c9b0ba3a256d1bca5e816607b0684e42e64b140bb0888d308cfab6874ee9e0d94e34300abc3d5e87bfe4700d1e0a10da6b593a833e6655b3bee3268d068a87e6fd3a722cfbd36fc6a106553f23c254d40e4857f165e617b72950b4373e0b128252445e54aa91413512bbdbe1656fb904ed04cc64474f1e7ce4590261e907eea465f10053a5893b78078cdda61a666ff24e29d9491c6f93ecd9788d565d785f3ab7bd5d75eb19d96deb8ef739967a79e68d488b347dc4aeef9ecc52098b43623b58cc4eba271eef3f5f47f3179d8b8ef531c7afb3fb0922f08668d3cfcf8d498d281e9fe00a7bd0e17808ee201bb4dc23f72dd65971824a3b70442dfec678e75189ea50f997e662046e5016a6d149008ad94b884fbc48441773c899a9f8dcf5a0d5194b8fc38bc53cb4dc82b6b781b8a761450d0eb5226e53365f3e0e1f926bfd9a03f9f9703da614bea5aea74e822b5ef81d9ad3317ff89b402dcd385a95dbdbc02a4df51adf9c1b59f5fc4e817369f2cee342d58e6b5fe0718860f7885242ff3862df26af79d9968d506d94c8d0c9150a59ea48a888b27e1a01a7a38bbae59b181388510c85cffba49e7a54652c33507b1d8b16bf0221e0bf75438e9a13a5ca4c8bfb638de900c4679f3845b5f679ce56749bd26fcece5619dec18deea44b97ea774c79367827cad21f7ea05ebff146bc59c3c1f0dedd91adba821c3de26f600dc89d284cbdd19da51691afd7bb0b5bd9eb7277fb90f3359db48e1494543890bcb4ec9bbd4cfc4d95d96fa6ec3e0566fcc4fba09c208d828416b3cbbaff22be493d7821c07397fe45ba60347efca96f3ffdaee45616a50527600c8978f95aec13658a24c8f27558383bfcf2089efc3e5121d597828a4daa3daee45859891e5fb1ba2d73284b55eb0535cc4ac5526c2c037337aae0a870f228410ac6153d693cf3f5f17ad8569d7c9d26a89a145df17bd61267bc6c15d64ecf8b2710688e49fee054240310fad169054df3545b34d3aa03d1e63f938e8efa2b3d8982f9938886e1911302ae3e804c9a27fb8e991c4044608db1673d20b6eb7d1538268496bee7eaaa476e2afe71e96a685c8484a5659fccae992f3bc17965f2417e9da29cebfc1dc5ead566985609eda34b7169c29494f76553916668beba0df074edbe5765de600))
(br 135
(packet 10 7 18 0x2d3a8a9a913ef61ec9d06c55ad898999452aae89f31477910949d5328b8f0b9bc3c0bfdc475994956301d3602189735cf5cdcc08e3678f0ced3a8b6648807831f5817dce61cd02ec042544508a728b3fe74a7052fa916fc391c4432b9d084da323c900b40d26841fabd7aea56214b8606344fc9f56f5777106d64e8c984a05370c111a8b9b70c479b1e10265cf56f89353ae532618217c07b48bb3f3d1c990f3adc88d4a41c6a750aef45117bd98289fc77ed45f1a3805c83c936c372673fb0b982643af6234c9f66bfc23fa747e0a4a1c53428471fd7c51e247756f67d14e8c5735bc8c3eba5a129df0ddad32c79e3d6c4111e9e7c1dd952eee42bc77f57f0d605c5b8b773544401560b35eeeb7e1700db12229629ccb581ff4387df3216951debb3b321ae9a3bf313feaf54fbd8fa13d8d11c6e0a0115734be24d554808a141e3b463b3654eaac91afc753d08fbaf5809f0f25e269d8ae2946b63680f944f90373263e093fe056dd566fcd797d07022e4e2ac2307727fd086d5b86515e0f118f973b118aef95b644b04c5d76cf07d9dfd564fdcfac3c65c0bdbfb20ce5ee8b108622bbca5140a98399f56dc06ad31f427805f7ed498b16f5dda3273582f15be89e938d4fba881e89f56341345f882d1937992edbee36ca6f1d65658676080672cc2e6ffa346ca60a8242775e61e19612d38eec7d7496e23c2cca123a0ed081f2fdb93bcf47700f7539bd4869227fc70359a99a074a6a178a772a3fa2f909b4056b642db2aabefff7dab801037101f072219e73359badfc594d3c18877fd7b50b7f13efc20721efdda964ac1d23b9eec348ee1956082fae724b38f0d6b30155d7b70f627566a0dba8469b09bce51b1bff380d315ce9410a59f64b4fb9eb2284ffaa03ffb43912c3817bbfc3c2b8e3f52c06a3daaddd26347f04a3042f8545720d7413d2ea9a37f5d86e6c7724cf25629a81a87fe6f14fca9aa27f4f8db506190140e77c79abc4619d826ac45d623a48032d1dc28fe35fc3e52ff4e9d6c1169a3c4608e7421354d02634471a1304538c282b2c6f2f5fec9ce524ff08689eefc195f3480d11f0f187e94734ee19c8595c407e28ba37f52a53f8ed17407c00bb6ac0a200)
(br 75
(packet 10 7 18 0x21e86a52cbc89167d542d6236250b07d8b97d154e864587ff8911fbec04a51a3ea65a348ce13f4ba74b0e083d37c224212be0cfa4f2be88e51e8d3d47ca8c782f1b4958b3a095b9205953f66d88944b440fe00b7102e4a8a01373ee260b8f843d91ecbcda1413b0bca73e83f86d8e52b39f7f7a37c36ef759ed71f5938a1f3cc0a96455b418be93103db25d1151f4c78d695c4222d4266413d1c5a65d904cd0db2a69fa6d2ec8cfa2c64f97f7a59ecfa666ce52a0d13776dac71077a5163718266727df9a65c9474cbd23ffc269ef4207bc53b128db389bbf89899c488c6231639c17dcdf850aa6d78a6f4b815fb6940483f4680cf4b3638db7e7c2471ab77b21b4923ef45902138c07165f4bc6e610d14ea5f94d208e9d02d234121eaf22af1621421fd09c1249b882d0612f62a65fef9165bdef3b2a3215388c7ffa8fd0849552ae3774be6ecbf7b4e0125b4e7cde2c226cd7b748fbeacf754a27e9e80d02639bf8734a05f7232e2fd3da2d270d76c9210bba321d104b47c15299a381b2a8179c8c4b158cda9e928bf4b737e9112118ec41ed90c7d88453c9cdd67f918082cedf97474a8b0344b91d6149a91faf867f038406caddf17fbedca4eabf14df45c57dd6b13ee227e503ab8c7fed5e340b978321b902007a5e0947a74d740197225e3bf494e84394871456a745c028ca1cb6d8e51b96b1ecce4d10c89cba0c90bebe195dd9c6fc97fd9df7b0eb874b5129c38628024099b3de24c5788c3a6520c5dd24bca8033a677d66cbee6d1c197a05b78e6f2cadb299b6ad5519fbe40a58f6c1cfe35ec8584dfc29e63ff0af81629a48f29cad6ad64d984a4a83e754323abbe5aab45aa9879693625b21afbf0abe26fbdcd73e9a32fdc2a34e671fcb1f6d4462446616d52fc61c712d000154ef751289fefb15ea8980dc672c5701cdfd0571d870e47d4bdeef7d92645ded580e4e6c4334f2b30e36e100870f61589201491440514c8b34d957cb07644f377918ee8ad4bb4c899f0d552ab0f720fbc76d18c9409edffc52306ef94ad480534eebd6babfb0bb9ee649578f32592826b83cf2cd550ed0543ef0a3b7f43fc12a7ba1b040f77600ad4c347864622f9a8f5746cd9dc0d2a4574c4e781de3f8df2adf869096c3044781428794446a00a0c52366696af51acebb6df8ad77e47a4b56af0c2d9bd4aa54c048407821107c1bf4f9ede15c4057d38af53f05d6c461490c08187eaffbe92d3bb5f65c5c5931dc7c32f92495088278c1b8a74ee8add5c6f1d3839cbe78d567a235f4ee0e6bea44087de63152900143f0f67ff0158fc82d7b708cae8f7a6954ecf2f923383973953f1d7cd04e97470e5d76bc0320b54ebb0458921226a818a0922fb7935d41d10fa87c4e77d70c54bcc96ebe9f5a3f0c492c0008c33db08ac3e0fd219c052e180b65dedf90475c00)
(packet 9 7 16 0x234daa2257a0df0ad42cfb359ae8dec45fe10fb6398a87f7920f159c04fa68da143069143ea35f20f8c18313b0d6d8b38e8f01dc34c61537878f7f7c0cf0e3a65dc1dbd599b4df3e4b2cf23e3102fcf1a098917265902993d307624d040a67a1c32c7bc21fee8cf8be113213ffc8f6e2708d43978ce75fff641c470ecaf9ff921db6ab2d7146bb0580c3b3ddce1b59e9b752ad413316e05a6376ca76ff34b481708c8d2a247c95667a65ac9f42040902399dfdcce11450ff9788a87b789092964f12ec1ceacbc40c3dd24063057d3a9c98680974d9da2cd93499e0055905dd726543f6d75aea99444d9dbbb2f1bffc472994b8ff832662b72f5bc028904d857f68b4db1805d78c390951dd86c80eb82d851705b14ef7d3c41f79159437016996f3b7569de92330f8b389e8088c4d770663020d60232670c1e21eabe5c90b120c65317ca2045caed516c046c2dbffdc308b0da00))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck10 : ClosedState 218 (0x40020500008000000000000000000000, 0x200000000000000000000100001f011241000000000000000000000) :=
(br 85
(br 138
(packet 9 7 16 0x3cb9f9c35fd1ceb377d4ff9fd72530609e37ba5084ebdfa72533604e73122799850377deaeac5098530a6d88e1be06ffa085bd5e000620dffd0b56c3a63aa6e157d931d724c5ca1b57ae64983fce3449096d80ae4d90056ae6cfad6d7418d0f716a719fdbeb8aab95a1781eafc52d1e10af70394aba2fbf173d1391938f0f1c3402e4fc73b5fa0c9bc447efbaafd2f231da913ef6f841751eda37ae453444ad7c85d966533d174d10c4d61141bcab8f33a6cc68bab95469edc05aa1a5beb0af4c1dd465ab320d465baebc14e79f40bfa959d3200e5f3b14475960e83f245526db4a7a53c80e49d63ea0c41a78289eca0d4164d89fda5f0c1f73bf1022107fb59e38d6ba4cbbe3e9d6623ce84b5c631db66c69cdaa5638a40965633bcbd7bf7d9dda8fe11ed0f0d13b4803ac75c30cfe510c1059efd3ce659d638fae615d2e494ce014539a51eeda9b81c00)
(br 75
(packet 9 7 20 0x27f14e0b9af66be73fc458e374999092fa719293eaa92f8b809de295eff9fea79d5c1f7626f97d53f7eb92d2713a54e62461d3dca7490efaaa70a1b578acd51a07653b288db39d4e093563da6dec3ec2eb0b714f17041c506b6d4e3b9c2907fa4f35ada56f617b7eddd48c7f1491fea9f1cbd769286899a363ecf2c67db62daae9ad86f17eac38f2c28e8b28b8c1bfa91894d94079f72d4f5aceccda256192d2368b3bd6d3cd91bd8772c535f69b0d1e69d4800406827d356b60f9303c71886e0db160389ed7212407a8d17e4ed2fd2b4254dd80a3ef53150d4799173194ef4811b23989ca05ab680a7b71d75fd24b4b02fcdda3c331fa5780c30ac6fd04ff6b310964c9cc9ad93314170c543d7801e8ec952e09f4b6b21cb2d452cc77f52b9d785bc9dd6201c0d58335c1aad5dce1688d51d1a93b907a9597f4256b01ff571fe12636f7a42640d8400e0af2a6d8e1f50b1a58b433899daa2258dfd4fecaa6ab94692d96180b30e01e5a5c29ec51d847d8ebd1a262f1da0b5f866c1904ce3a3d5ab6258873dab7f36b40d2e32bd74bffa7d2cd99cc495c733d0fa9a8884373cbe88323d8dfd177303bb97649f31c10eb8918b0fc508b8bdeb734d55308f88317542ee7b93a34d430712663d4912995576e904581e381b3add4e00)
(br 129
(packet 9 7 17 0x11e90d9fe5ec34a5e85e38bb2abe294897a9dff61d1006ccb01ad8071cfb883088f96b9db9e7f5481df3d7d4ce60e9bf61810130104112c85551af6f0c808be673f0da2b1b87681db76ccf3f05e49077c4d128d95184eb4f47d13cf7ad1e1049ce19c07773c00a0869536fa443ca1fa40825e0697fc2c88d6c1527cfddd39a51e59c8ac5432332df7c0bbde65107c2ecad17d8295026e654800e380818c26edf594d597430d7e8a4ae60c401c4704dac20ee975a32248e494509b847df76302a97855bb3e8970ca3a6fa262edf30c07d2b23e9f6bbef6d7a61534bcaef4e248b502984609d612d94a5d52ac0159e2709e62fb3e57739daddd9b74a5edcc9f20a1df8ddf63f809082fb991d767242c2c155335678d313d147d43f575066cb1376d7ea629d0c6125767e35e3c9e46b98fda304c00)
(packet 10 7 20 0x11ab7b07a11ee76d7ebdffef4da3c48e2bc10ced2c39d5a5f5ef311fb8e3e80e5b9e608b19a8e49d3cc89f93b24dd413dbe422100760cb475873bd11a89c41e479694a653d09ee1e7ec65026af2800f5ff3f675ffa2d3691efebcd76c78e8c2ee6c1b245680332c826ec70b4dbd60cbe5d6a34a88cc0d4129ce43c0b13e1a3b9faade283f78fda1356fe77a5c8f9133b88f70c3b05767daed95d46958e3ce4cb0e8014460cf36bc5477b2be5531a03d8a625ce443945f93f6a5227ef2fab5171b99521a983291c59d6bbf545cee873f200f1a93e1625d1fc0c8ba0d5d16dbd9433499a4d2b7c100b1f050d42d66cd709ca5c508c4c3748344a7c9659d83322af5a3d7d9b6000a0f7aae91f82e729ca3f5fedbc31489017090ca6927ca11a367b90a44fc3dca40a055669cb2b2349d4901dfeaa181baf1eec92817c0da5d4d62ba7b594ba50ed82ea98b1f481cdf9c6fd837004d56df773190ef8bc004cae028e77e6a2243574f1c5c609a1c3159ad2636d477d1fb552e168d41ab270fcf48919a5014cb51a618ef6802358cc3883f64ce0000f2dfa490d3f78bfac3009170eece076111dba13042fad4c761c0044641bb5588c4529d61485790df89959da90981389ff54a8eceea4e624b81019d05e507f2e51be10b0f8cbab84de3ead0e444ed5211014dbb56cfea3b116eef68ab826eda5ff7d7ebacc382a45f332a4e261cee26bbb41ed31f7855435a64ed0cc711729f0f3435da8b1533054ae5141f61157c022bd1529eaef53db5c9cb5684496c3951558d3a0707e9986efbd0f65bafe9849835653d15df0222350a9cb57136baaebad1b2054088c02328feccb21f84d552d54c378232f4211867cdfa7e34f3dae3d9d1b9546894186d85d5a36f41a11b09323134ee8e653e45c4bed70a76e3e42acfbc7094452739120d4c38ce0476aa72702f4a865f4fb33ae9f4bbd2a0ef891ab53ce2fff22cf71bede7de8210630468c014470c845ddb300ccd944647b491b0ea05115cf4c071e261e63cd046cd0af2c1142e1f7066450bdc2d5b3522301f994e859ec6517aa8e93e201bcc0627d0c401fb8e2315e36a46ffb3fb1aaa76751cb6da2577be843297455131ac82e78c14ec7bf18f0e2924ca1c92e89912f2d6b6e2d334165a7469a863eea6052b4822cdaa1c132025b8f83179a3c9a8ea0e1bfa7f4127d3ff33937f813e2c32a77df19ce605b5290e10f37150f6d239efc1e4b698b86a90e86dbb4cce0ff46423916a23a5d10f3640553ee2faa618c4fc4851ab3301789a04a63ee7530fdf55c9444d297b94512b6a3eeb0bc61be32e260fac04da35f253d940929fe74963092c4b8e9e283e6d610303f1473f0b7718c7158f634d2656d63541edb10f2748944a76da8a4be5c2f0b3b4fb759cf527ae5aaa0636c18c935facd58a0a1a5364c68fc7bdfe1c006515bceefa57fbffed8aaf686361c760b8831ffd90a4bbdd8fffcc92bb7e921f1d655ba3b44a81d7161717d5fab16b552483c464ee802a75cefc307e00))))
(br 75
(br 130
(packet 10 7 20 0x2b17685d3e3c733784b36021013c5c4fdfb81f9b7bc2925a2e171cd2b5b15ce6e9297b3ce3cae4dd5463014343d9f48335400e50e6a5b54231f6c79081bfc8e287192d175255241a74a170b449f59b33dbcda5a2826b007084ae8b7ea50b46783cea6d00f212236b3c5142485706ba0020c1f24cceeb1e49acf4e5b0091f9a744c99dc74d38a49081b1da608d87b81e009a91223ce238beeccbeb324135da9f81cbb74e4bf07acb77b71eed649699910eb58fa2b29d7e4a43b13eecbfad9d0d77a0f7361417ebc14594ec048970b18ef2423912a3ae537911c1931371b0cf9289ea4ce9bde71945660f2a553cf4c0eb5535fdf7610ecf42d6749b9a34769a402a78d16891906551a162781dc1f967a9874f54fc92f866786cbde5983b56c15ed1fd2cb317810cc8231e067bbf2327496cb9587f61195a2e1708dc5402f5b6f10ab1a5d953671ca61c5f91209441c1965edb0354ccc7ac09bf42c93500af311735b897390f31c183658c94093fc2722b706c4b869760b7e09727cd0581e18bf0f566018b671e88c3e6dcd1850a53afcc68d144521586eeacb206a7f078a290c109cb0feaadb787318792f5decf1e594b2630193f5f74e9017c51c8a14affa005243ad50fc88e19b48ba043561aaa6d2c13aceb36ec6e8e5ec325f1347a87004152c01ee0d03ba8496213c2c2576b054c099db44e0fb4eddcd4cf4da30851e489b9d253dc2c047ca58847bde8da02cd868a42e5e9a8210f6823ff09a5bc15b0444ca6ea2ca913321030eac255fd744c56784da3663bfbed0baf754aa07b6d8f62338f6a712fe233ee1629b19a7e819e0bfdac35a123ed61e82dc57f70c529bd2ada2992c10d3b67f7d5709d7347214c8f0e03aa82935591ffabefb1730b503e073338924019680218564efd4d508408c00)
(br 135
(packet 8 7 14 0x53d8dd88a730bf22f32767029567d7325fe0ac9273315aaa3873001aad83cf0e505917bfd0d44561a7e28158808a5c8b191a82ab3cd51530973e6f1aa30c27482d5b024ae674346a1e9cd4bcf15e1b4db54f8ff76c9c375dbd80f283b5169552f055a322189162169cf0494b64c294466325e6bbbf2378828a040e504442d3b150900190bc179e59cbbce7e8c8cf62c1ee4ec6f272d7bc65c4b715b930d75ab295725a834b755b00344e8f31feb04d61eb7a109cac1ed49159ed8f6fa22666e94b4a4c1d0331477d9419b61f07e272a7b1817d190f73cfb816955931514265dbcbb5c493ae7204f3c1f835ca800)
(br 140
(packet 9 7 17 0x27431253e23f0e46e9b25bc281fd5f658cf1f4e8d8be537d3b55397116903f8f8057a701f50a6da29a4fa44fe60d99560b96be5f794742f85dbfd4ca2a040ad1f33f49c04152170a6b402ef71214385a9dc4c51960752249bce49ebbd8b727433ad4aa302b50e375c573b72cbcb0686f7ebd2e92886a48ef2cdb52716e7f192cb5576ce3bae4800c598d32a70fb62cd0e54f36fa6dd4a1fa3f88276feb93eee4d97a35abab4122fe8aa6029f7225aa1411807a58be807940ee3590aff01105e4b4775522bd515d09a9f3c1b5df9135fc5313051a50605d3df07928c81d37e3b161364fb078fb632c380662b0aeb557c2194b0d75bcb7fba6e010a96fdfbf34499e2ae55f30f2ea1444cbf59bb9969231fb77e0cc5bbd81c216f3f47f7ba6180afb7bffe4a25f402107917206890f97f3cb2ef10c3c803f747392e301bf0e951d050ae8b4804cf42ff8d1ee4d21e451d44966a53e53ba29c31aac86326c22b93317ff2f77d249d64b0a0328bd39038d60f676aea985e1bbd9bf7b62fc799346283b2c2c4d55a4f5b8294b71ad5b763016ef6e05071dfc1c7866d30e3fdfd646daa7cf4ab9e1977021acdba54cdc9b8b1f6a91a7444e10f57e5c712f5d8fab844d7d875e5272424832be43fd127ac06b0eea3b750467600bdb4cc3b364b4d39814399df9bdaf69a1cfaa03f0f531807200)
(packet 10 7 20 0x15036f63ee1848bb67a00c1d5acae97a6df962a51dc102990aa63584a743917f71981b2188911bafbc74702439492d65ac72cdba263597b61e47c9a1c31d9b49c3fa4fd3c9b4a5bd0c61d8039c7bb8572d9febae313f2303f722ec9af38f1b4766fdc900f8f874ff52c8e0719289fd57530bd4f9c0b5e8117cabd439e7d1572dada77ff290e9d7f61c99bd327f6da13c01238ffed7bb16451dc067b705fd2e462f7b65cfd578f1abe7e3b5ebbab15a9437cc69d138baea478680142973fda1855912975e069e3dcbdac9ef9f59ac722091821669843eff70371383225c0384d4c2a734fcd54a189d6153ebb28aa4984a695b49cb3c72024f2fd79033eaba20bbbca30f6d3d5245615bc3e05af75cb6cd090fedbc6848b7318d28444939e3aaac90b5e6f1972ca3971bbee126d9401be9855d1aacd98fa5517ae0855183ad9f27abeb0cbb5ce012031dc24f0a31dfcd1e3cebe7c0b897916c48c6b517532b72e8f97b04edabbb718180a467712302ed1ec887c5d9bb4840d46676c79031a17686bc969353581a65778d78348abe82eeb136ac9f923530f4ec4d18e141e8babf6755cf59d0b5d35f602d19d5389567f49de47ce8ad43656adf9dfe51e2141f4c6ee603322fc2ed0ff9633d5eafb88bd773341a3163eef52417a2c8dbb0d849ecdf0f876700d8512fd798e8f12b40030fcd5030ab8da00119e08d516b61ec1f74c128f3c5c810a91d8dba4365f5141c658809bb7f55cd3818cfcea4024ffc5b6ad0e13a675dfd5555332f35e2330d02f73ad898213db9bd38725d622949e3f0ba9b4ef9cc573606337bb0415f2d348b133b23a845c3bd59c3feab40c260154db6c121dd142cb4d2e83cc6232c0dbe562616cc69c56f239e74a013e29e54450427eb1f0c72200c5ca18bff3d39adba80951c324c0e8f2a98266dc7cc293509007e014d191afada07596e1c1fb7fba833fa636ee2579333f1aaf39290f315d19c57fc47bee561e8234b9beac3ae5a532493d4063a75369f643340eb9a22476958f1ef1f47b9f1a046182e4b2439f117e31de00))))
(br 80
(br 89
(packet 9 7 16 0x44a6cab611081f9a371e18a74c2fa8d792f89338e6767df8d085c34d55eda93ff4b3e7666bfeedcea06f1edf27c10871b288a4f1b31fefa7c571840afd73bd9f7ebf365e64b3260d0eae6f4cbf7fe2696a834c4f127bcfbb84dc7d54a33c42186c61971d71e683e7c535db2627087d98cdae3c5bb5709c7a4a9673ea5e989a10c3c350f94e829806bb1f42ce1004581b7c4deafe9660cc4b4f0012ba4ad2e2d59abc9f5fd226043e55ba02463a5a98eeb1d343f94939cc8f74ed345a7189fd5104e2fca0de4d3e29e35b5c0edd262bc24c5f86d96610f49fa432a3ddda5d772604fc4e43e147f4f0bbce0d1b6fca116653da4ebf4a7971c9b30f53865b4599794067161a20ebb2920677c0e8de2d0a854ff4acc31be39e9e28578ba4810dd01442767c44729c98cba2acd1adc1a485d800)
(packet 10 7 18 0x2149e1b0bba6e355820af445b0599e34f88e04dfc8c885f79e34839c89c9030d078e74b5f0d345db3162f79e0174cbf18799957d01ac953931a29692501de06e0e498a899383ebda4d0dcb9072ddfe5242897788fb8769bbe08219c1625c651559ca18f2ee55049fe89e477b3ceaff6169f5850d1a58fa54b67cda2fd4792654d1d17af00e2076d4d991b178ec6c1bd708fbe3470673ea30a5f45bd4c1d09a298f05ecd765f8bc7daaaa556a908000521dd59009a21fb160f37ad97db1d5de9f680a9e2f5db44de88a823147fccfd3826fe70d35e42514920201e23fe8f7fe1b07149b170710644b0b71272f2d9123744510ef14cddede764a2649ea0d517cee18fd641348fd84179546785a72c9994eca5cf75db941d61ca0deb9e225d5976377e4f8c8ee322d86d0160413bcb02c9537d5740f43abdf80fe2fa372f13969447d6c4d9e8f4fe38b1679fcb6c0048645673ae85d7ef35ed22c06bbd1ab665c6be08c8fe3b0e5d75254d8232465fc5af2338808d17affa53ecbf9929681f531f3821333ddaad464feecb51089b38c8f77b46599d05fc4ae7844448964b6d3c1edd0abbde0d831b582dce2e573e2d72c007bc5da73d71bda36614a9fafb06e7d0c27c18fa15fbc0356f91ed9b9aab8e3f333510884044dd1c0486824ac6ed47e4e65bf6ccdabff478780f96d8ccf7ab3e295cefe4acc6c50c7e24172e48962a8083b897fb221a75b50140c393f2fb87d70f4a97c9eaa496b8a329715c627d1f6dd5798930ef2f100a32306ef4de563b4438715a8e4e46bd0309e77f8c0fc2b661e39591125eab394a370afd8a9784b72b9e2c3411b9feaa1e09018d834c72c5a9e0c13fa040176e550607dfb61f493d4cb941c0d2769a133698f77cb717f2f09ff9637cd94235e4f2e8c15a3eae4363b6e0bb61cfb51d7e822b3136c704af44866794785b520a731268eb99858f379b0544cd68116161364804f5a25ad80c5683deb84c3937b2f4739d23c5788b7a93c855183269e186d3ff9ca62e106f0f14c52e202fc04c0b39a94c2b7407a6ebc5b91644822cec47b898a7edf8587871a4148818e701177db67739c9d55f90cceb809ffda882303baec59d56f53638a53ea88b6b45fee5b2e64509f495e94cf1b553aa90c01b66fd21b0185ef88f933876a643136be8a28246b95484b9d10e7f0659c75862fb1ddaec48e56517da31220e5978d108666f1571fbd0086d79876f5a86d9ade7950fcc3bc5839ede3eabdf587f8a7ad560730bf463f13f34afad511514cd69488bba3a6aea3b7d2c98d87a59ce0cc26fc2af80bac40cc694a64336727512e797184bf52305d91425b0a7ace8a7140748a8d24487feff28e9961cfd5c7150d966ce63080ac00))
(br 130
(packet 10 7 19 0x2fb832b4c841bb5d1f2bd7b4b44b2a440efde34ce022e45144686e9a27ea6725d5823e1ace6b0f2079a6a37e201012e550d026c610b54e09bb5db3d074936944a53a8dfba13ce3ec39a219bc816d723c2ec7b745cb31d9707521b79b03dc398352501e42227196976ffa2da18b0314fd83b3fd22aa75c477a8d3283a6ebd38762b2a1c939cb6a77e7dd3ececf13b4403a8c3c2b905fbb3cb7a5751cfa296b73418d63c84b02817b2511badc91c7f6ddf9e7518849a63f4319fe432faecbedf0088e0b97f6a77ca6234f367ee7925c43ac445e7ad7f02cce1142eb31c51975ccf6fbf9ab5df421e28d679e419bb8292da30f66f7be07e9f9efe77e3962c916d4b391aa2b9c8c2cd92b91622974c1920f542a8432d5f3ec29d355f171cd088e826507e480eea08e234c2b203ebd0b32df0f9dba6eececd89586d6c6d82286fc3a35a14dacc490abe5d85e28010d1f614c5e653e2a699df53fc0c3a728a2920422edda8f796414e525abe4497a6c0f0a2509bf3ae5ca6627e1849c92b452a80674204c4368372462fc3c6b5c7f35fbc12bbb725075e76c4699c382cf261cd91cd6d04c210f39e2cb59af45d2ee2d973ac0dd743e52181514877892a0367965c46da072d700ea1f6a0d8d54c3df5f93ee2468106c88be9dca4f9a8e0464084afd649e2860b6d0da0d157c1db06da0322b49ed9ff83181f0463ecad1ced42e7e9293f613ebc2f0d7ddf46a4e642e49eee7b705602e41195da0b738a0a74dbc1afdc462db9f17c8003369910e835063e154fe540fe670afd59b8f45ae9e206ab6d6824d389fad05cf3f9465079d118abd92a4f29aca870b3d0cbec4c8512d0943e8dede5c3240e1472e2ce6d4694f6f1fe642686a74d9586732a917b21f7e72f03f78ece39eca7ea53624f50888215ec80c4d94d65af8f4538de40449d585183fd83dd6429ac0abadea7acef011ebdcebf3785fe9c79117e793ebbb52baafceccc02c57e579158cc544f5c9ac638af59f3491dea60fbd9fb3d3eff3b23994b4ed60f434f64e44a8ec0ba4391d6398f67f0f3e9bff9b136a278845b75c47515d2454e3d319ba7f676717546d7e40a0fc31e7190cacb5a2ef1e5b123983d9fde3903d8de0d06560ceaada856ceccd87c701a4312badd30f429db45df1193c39e97339ec2cf954dd5ce683afc421dd6dbc7e14471cbf443199cb90ec6dd381dbb9a732740e1219b1800)
(br 135
(packet 10 7 19 0x95f8faa594bb97ba334c593e5c899433928a52801893883b5d8b6b21b141efae7fe473540783b0353e27a18da87c14f0e0a7d9ca17e3e00a691c31d1478e19380d186b5a7d4a3eb273e0081a7995bbd3de729fc786bf2e1a1377b12696b9d965a61821bd2dc67457da07fb616e8f0d6d471b354e0cb4f4c6dc2e7529198ab051ce7c30dc5551bce8b600347b37af2584ac29fadbf72b6e1786e39c5f32a2c70af7e51e05252343261ffbff726c848db101a39809df141f16e9f1898596f69dc1d182bac555817515c3018d6eb440f7420c09e6e8345c61ef9be13e44070dc5d053b70c0a0ab15a770ba18f8cce99e668f3022aa19f3ef7b46070ece43afd26873333ab25edf55924c5aef78437938603d129aca747c40c8129f21580f37fbb3b579abe2f7b8a492777cc7eb565c153b4d9c1993e117e6174ec2bf27f25d1b295e6f106d14b0e5f53a4810a0d204ca1fa7073e398711fb72fb83e796ce78a09c5a30ede37034738a81e33e6d071f9788d3cea00d92e4e3970ba5a46682f4a8c0a46868f855047ca3c56c97c2e7b84db91e24b12ce20a71a30c9d6f74cb991564300b1cd2b271ed92e166b2944e17decc70f4ef820d1f5c03fb37463fdf10d84f1475e2e2487a1e308dbbc35257df1079e776bce0f75d4c1bf456ab21fb3e73a89d3393d76281243a94763be99f4d1e94c2e329b426c03b7e3570b67180f718bbd509202fa5741812cd099e2b94917f92c6538aac4de0b606d64c3c98b325957b306657e3fef20e13a98e91a7957374dbc739aa8711700ff1e3eb02f908d5df520641a5f5252d23227a780dfb2a6365029220bdd986e8570955fadd9f37259929dd5a4847e631dca4f659d24ba87c08d51caa9d729e2c8d492785332b9e6044eafc90cb086965e954df544020f012194323a27e38040437b38fa7ef4af564ea78ca2d2004db73b437687633ce59a5499e46200)
(packet 9 7 17 0x409eafd4257964db15aabc9c04e4047b9b44dde026aa8ed9e8695a821dcd7cbbdcda4da2e4d79ffd43b9d95cdfb422f838edcd16c4a1b845294ce7f45050d71b8469a9576487671e368bde00266c35932605a244707a40ea5b1a61e983adcaee233e0cf5bd6eb99d985c7f44681bdf321d18bc4d6514e42fbb84d3bca185297e38afa068d9cfe17cc64c00f1365484ba41f3f42b049455e49a22e7217986391e0ed646681f2200590a7506ecdb34908adbed0fe00aaaea036cd7b0d93b6bebe22f124b15718c2e49f78c4460acf42babc4045ac227e2555dc02b3bf464b01d99fad093f2aaff967fe6eb93b5fd4f8579fa92edf40f7d1061e01fc510c4f06bce3decf915fc5e9bdc3799ed7630f921798d96d5af17e85bc046e67d2996e0d5263578f3c437e124bd34212756f5c40fa1af84ca7ed9fe71b21ba0bbaa0c1c140946f22c6d739bb574607524876ebf0dec4f73c5983aa5d8d1214a15a0d1fc5b390d97d868a728a3607edecdbde95aa41954ab897af74480d8eace5009d32d50f7a37ee68292f813550f3404b1654c367a6eaf94ef806ceed8518d35140600))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck11 : ClosedState 218 (0x20500008000000000000000000000, 0x200000000000000000000104001f011241000000000000000000000) :=
(br 123
(br 130
(packet 10 7 17 0x54952a9e72e008f055a2a1e4a32710178a9c7191bf07209019f875407c0499564a8af032d4f89c30687d4e58bc1a43883a7e929403964330809ca22cf25240020fa53359c07f2def4e613bc62358ecc6e4dd4ce2c7b33b278b1c3002ac3063f83caf43f84e6a88a1a7262970e3629320eb7f4f1bd61ca4799de0c8634541e226a62a95f7d34ec5d3bbdf74773d4179c29bc9dbe5dfa6f4c482a93b8971679e365024fbf85faf72cb80992a683e4d0463aab78552dace698765204c7f9e8d24df3414697e6501d28cf0e1b348d5ead48ff0318b5190a806ebea650e9c46b88f7e1bc272d0ed0f6272b49c68da159b7b2019853a5842abe962e49beb9978464cbf22845d9426755a1111007dfd23bbc0e3d6ea3db719d943f33042c3446bf9584f640402ade7b9f8967c54b8e5218594cac9e53a606039268e4a5b73b7fe645a47671fcd239875431bbda86ea1fcddc85c46adef60528c9420f0d8497861549e6aa5cfd23d5ac216d98590cf9444af84b619946cc6eb5bc1bf4276fea330d07f12e694e558cda0e16c627d3a2ed39dc0a5877425bc2ccd28d367665842fb1503fc6cf547fc395e4045254286dd17563361be2349f85a810c4d0d4617a7e3b5e311a3c88f254258b61a79a504389186b7d26f93a030b464e41f46dee71ffb204b1db0f7ba96fa97ecd1f15a3171c1bf9fab3371a4d3f46cb5afbc63098a47b72471655495843f32ab08c068afd4abad23bdfcd2fd67dd33e4370c4348a0025365b4e2686c024c58439e6c2108d4870ba66c9cae45e2fa54d6cea6490d20d2213fea06ef54c1657b0e8e0f32cac12bf0d16edc7362dcdcc6a9eec2e69cac57850a3b222537386cafba69cdcbfbacd055972141df3a32ff32554c01df88c488d0a37a172b1c435c978d77f3af8e56698054d0912f4c5b645397d846caad16bbe9caa16f962ff9b86fea102458fa12966109844c70dfc7e418e5d06555d6fb83060f957eae11ffae768b9fa603edc29417d78a1b1196685b7c0258f73928675c51cce24312f1946e21f349153bf8da1cc7fea3b4a2fbd5af73188234dc739a77a8d62157a2ce9e4abc2f7df706431808961534764fa42d4e06604eba2a213eb498739060ae88505e30bbc11f0413dbb0af2816531194c893d7008a1780e7382625103ae8a30d8773ca1b85b996339e0fd3728c269ce261c7dbd3aaaf872e02a11958e70f199fb0c287507761adce780c230650249057c49ba9b54f288a9647359c59000)
(br 115
(packet 9 7 17 0x8c12dce29d2a0c01f7846e68e178d13d860256444eb12db233e5d2796769f7ac6fb1e53c9ecfd507353c79d60ee6ba9ada598db6ce56923a135c196ff5b61c615651a7492c02c79d23682829b6ab901e69a04282edc9be09628948424abf495a1616357d5a62f3279640bd6b393e2645ff03e5d804be7284c01f55352029c16ea4bb6c9f3101ff3cfd7ab40f4049e17f10c6a4228b6a87032850f391fa3b08990bf86ec4148bcee2d95e06058642e571a4b6cc52c421ab33c4a1912dedb714766dbb250fb3b4c318e0edcb860dd6f658d62d319f59ebd9f63c94daaba2ab981b6fedae324e230227947e1810a5a7d2c1efc2fda39054f3b1d68b8e8cd8435b5880733453a396b1a18d10e8066469f0e5b83d87325ca15df86b234a009bffe3bcffd9dc1de74c6129005e7e1aac6a8cc545b56f76cc4d6c3e423cb6cbe15d5cec929c00)
(packet 10 7 17 0x109d28e69308f7dcab09cb107f106c945f4aca469105d24db1d6357d54fc8fc26857f20cf6d2b50b7b428c023c0c313f1031feccdc0ecb6bdbd3b94f007dc4dcfa9e06fac870af637db5062a6cabfb5b06849de0e062b8fa980dc878acd097cc958558090586b91cf81052e81d4bf1f4a8e08573bb8acba696621cb8bc23828d9dfe601a727373eeef7f6766293272b3e6492b0fc0a472d0aa2f613d62052f087d1a5e88cd3ec2681b837f43e37ba8f8e797c88201f6954695d1bbe7a84a90b7ed60384d7c37a1177184cc97a1714b99002db34c91bd666a6593423a14c80c2cdef1ffb489ca863a2a15834a8d8c17b5091b5b9e5628c32590f87f3c9247b3fd8f17cbedeb8665100dec5e05806b983987347978494b7cd896bccd4c461b06b46c1eb96675f0b8842a97aecc2ab7ef0481b4db14c9f8451e36b5b58f8fba8251e8ef36714fd535ea5edc17799657039040c9064be1c80b5c440ac3697d135d58dd8a4b23194df88c348e85cb7fed4c5b5010f82535c211067d5ec1adb328b3ffa0cc8800a8b1cc48bbb984f6996a1bec1512fb40468b32f9195bb7ff2cf4fe6b6885a4e666cee198ec8d849d422368e45a4a91bbb193b71a68d81081cb93e4dde0b0aa2a57b9090d52d27322dc2228788532bd9917e44c0ee0b9883677665fefe6bfe66daaacb341dff9bd84c06b046db6e37d64e69e7c5672b8e27b6b0903cca9a152392240515f8bf6a807c6ba3e28ab769ac5c7932ab48b5c2b31f3a436eec8a8eff85b44cca8494977272a570a0d5cff4fa9052912e78dc8e3ddd67374a0ad2a4ab5cccc63676319a57955633745bfe70485e6f358085a3610400964117a83b891c48293558b31b5694337e5f3e10b9c60ade42775c12aaf45a26e364ba06c7e48bd41b49b6c1bafc4675a4e2de37293c2bdbd1523f3ca24318145ab680d514b400c693301d07bf8052ea4c4259736536976448e6b955ffa78021eb5d5881279c612cdd25b600988687711517b0d80263e77d76bdac4293a740d109847c04fdde3bf00595692b14a1af999924134c2e4b9a003608ff65772ec9673b41270bef53bc54c58984b3eaa8e40368f0ee889381348ed6638083cb0a16943b3bcafe7208bb67a42b6dd4a0ffd1194e0677f1a68593f8fe1555f66bd5fef7fbeb74f96aa00f678aaed75821eee963e886a2c03df88c9f3b1662f1a7250b1d46630b99404b1b3e3775c453081f20fc929ce39322b6cdd18bca6519de72d03e3edc4c56bfdf6285f17f9feb8289dd12c0eda513dda7739f67d9a60958f3dddce3beea14e44a590c76fc97a7c256e90b18846245a60aaa7f79e7022ca3323014a0556bd6d3784371b55782023d9d55000)))
(br 114
(br 80
(packet 10 7 17 0x4940a5fbbe24d7e7b085564641cf1a32901182d80c5004149e9b7cd9f2d02abd1eb2cb90093166f863fb44d04c617a8399486d95081cfe788a05bf5e8d8cd74c791ebb21301683259c56abffe056e9ca38df8d2d687dd479dd9cca4a07c3ccbdce01d160ec26a977e8f1bfe54d57975bc19799ff13978d32b631d89e60ce1fe99fef5b819641d38d51b8987a3029a234c48c04eb6e30b33b02f17bbc0b53c933a84517c28671b234aa84cb691b2b4937cc5a535b169ef088cb57685ab9afae0c1f248e3b8d3646be585f3cfd602544e3dd6ff23536665d82451e168bc01ee29a443e984c6257a8d7aa74dc9cadae09fbad358aadf1535873216c2d99264da054e4404ab0984a7872e993dad0fb987603df108da5f2dbb4ad0cbe95914d0204c724f72f02cd8ba5649da11da56944206d219968dec5f333a27bb0d6f532696f18013b167ab02c8c26035b395b5eb06c867c74143fd1c042592affa0b0a901f93fa3d6f0c5c9e77f54e9979a9548e5cdf8d0d6720a4615de90365e7d8a82e1e267f6d9fb033b60c2ac0ec4c99ca601c1350de5eed30c18f91648650f3e62d7fe677a548287ab5b8a478620a0b66d0c7700fe69c0f0d656f896d8369bb02385d00285e4e9283488bf1e2ba662ede9749a993da2d1cb8a98278f50759e5c62774493e1a60f577e985a29d299c8f44d054f94e6926f3175f32c8a89d7b7fbf40f22e8030c03b473f06cb05208b68b029b2dea703f3eb6120c13b9a8813cfe632e4946874cedd583bb96ae242ccc2379236f95bfd1cf6eda5ea10399ad26e8bd27d961adce3c65ba8b9d910f230aabd529b3a651bbfa116e86cf72fd275f1e39983e449bc553801554eccccf7009761f37ff660751d2da339d281ca8094b43671aa251318de0c6eaf3fa444b17456c80c6684b47b13dd48c4dec160d6f4a6de88f6690b67b6b5dfa4072031900143211601c5d68d0ca2572e1443dac1de275e54df4c7d9bca03e110d3d20459b5bd81da5e3ad3f8c33e3d3dee1e2acb4dd8225668a738b3fd493268bac48dd2b68924159f8345d587f4b9c0b8cfe1c571dc55b4852c8fcc4a352872dba55ad2434ea52185cfaf5d129d31d5ba22911b500400)
(br 85
(packet 10 7 18 0x96617731c5a2cead26035364a8e48fc699062ea835e9eb9993ee8ed7dc867988ee4a4e62a4a7ff9bd7e65e0a26ff088284bf1c9ccddd732e47cd21214c1945deb761259ccfb216ee58b5b32e7229d65968e1532eab117cf45725da6f1224786982761959fa4b8183ebf642d0fe9b01895b5cd06272527b131012d9bf6d0db85c6735334070a52c7c07f5cd6e2319efd6cdf1a1f573ccc2fb951fb7283f37ef35ce9eafa248276c3b4d299203ae429c5fca862abcb889407934e90a1f5be5003640fc264ba520519f0597637c6ffa42c4521d7b343c28d81bd0f11668b96155d3355d177486448a89645b58159c3565192f95a3466fb1f76f160bc48e48b7fd67ba182fbdcfcc5442eb7bc094da37109bbce20b554e3e5efbd9f0fd3cc80f20aa7a5122bb8e4b39fc7c68cfeba2bd10525910869410d8e10eedd0fe45433fb2e0ef95eb8b8edc29674faf719067e8b1c28504b8d6695fd812967794711e4b79efe88af1fced9557e7746da53a41b1e954c7ff064b015eda70130f5b3bd042e4efaf38b3f0547fa8c5295447fe71818ba8034a6b5c7e659bc55b86675817c7ba13f6ae2ffa27de91ee066f63fd66c11cc72c523b6e2fbe3b80ac4c11445e8708fa81ef5e1c64c807e181189334c24a82d85e5b9c486435db86d88296398364751e7d390b555472e6a0739a4deef7399d022e89b7e1b714ce62c62e2a76a39b87f80ab5888a627eefa10f3e8b3960ec198463bc3e69e01a4df791a2b8e3dd317e2f5d52112ceb15a652892e3f110b06adbb70b3aa8ce2425490d047d77e5ba1737b2950897a96ec0ca02b14d016d52bd3851b060c7668ef8368b7a240736fdea10443adc4db27f7fef7afefc7974a7b7e90adff82d872248633b98ea2b45dd13bdbaf1ca5c2c4a0c8ed1f67fb31b49db944e5fecb0bc70af32803d0c751f74ccc9d8409818a62d0659ce7f3972540b41fe6c3f62e353e00)
(packet 10 7 17 0x15445b0917db0032434a89ba27d0cc48ca628c1b09667ecb736ffb80cb972e2f022c1da1f332e03b61fc310be2478c1134ef21beeab91988989ea6cd839bdb119e2d29cbeaa2ba357187e1743f285e6bed0460324a4209029a6f1787ee37cfbd5d13db03d99bb1e890b43d7b914a6814a3a65a6842e0bc401734ae6ea2d634f7d63a2cf29355ca7a84396225455e70d4341233c84a719cdcbf81dafdf814b7aa476cbab0f1613ff05194921379266cdf61b60a229fd5e0d275870f374d002a8773da06031b3c799159091c76d080d65ab0940a69a3ba4a801d5fa15e8f083aa43dc1d747144081f70f02dddbd2fb49c9302218fd12801104200270e73adf6e9051db6e68a3471202b8023c62dbaee3e84bb9cfb5798f835644438bdb30fb05ae58d10721e42b569ec00c5e46d6deb087e2ec6ec375ea20796a257762826455b3ff642014466f39415abc5f661dc198d2290d3438d4f3151e415d9aeae3e12a9ef001f6253ec49eb971c7b47dad43abc90376ea986c2f31a36f30b375bb02cb41277a2574dd6dc53a88505e401b5075968a03a5fe250e2002be04aef44008e40398f956cd4508e9d2ed00706dee0a227f0dd0d22f907bbc7399bc75b617a7924437aae51e66b51782258406216293e9616fb22210230565ae133a852217883bf1aded36ac610a6b0d2ccbb40bc28502f2c33a63343853e9d64db00837c364247597f1fa196b38119da5172f66c94b044e2da6c74287bbb8b24ea022b74d47e1ab0429f4552d2dbb04a75ec13e0f5729d9e0c2f68b9c416ca8771f7449057f09a193a6055e829fbc1ae39be34ccb070fc862526940dde1219b54cfc675502a5a61285a2faf108b4e87d231b2b9499095a7ec109c2f83d8fdae41e79304c5e17eb37f53bebe9acbfc164e33678832acb912314a387fb1d5e7ae5f6527d24247f7fb64ea46b09e3e66d76f4d9cf8ebe577deebda7c07db5798f819b774821e583a33f96a5e289895316c44df93e1e2fb0f6393c1411170cfdfb4320e144c9ca78f5632fff14cb64952611ac9b533425ee875cd87312146efd636839585dc98296205c8edb5f35ea417ea71fdd3684296ad4bd0d9f16167c064935a563a2007012a2f657048cddefaac8f330ea5f8e66c5df9673c2c220d2049037a39b6b6654c736614296d01ba98f9578b3da20e43216ba8c81d82a27882745e61019f2974c31187583e791176fff8a874298b94ccc6f2f08746683d0ea0fe3c02f2709bae50dd985cfc146119b22ba169d99c8fa6c881585a601383f591d5e531ada58b083d07eea54621a571b7457a73d72fb265b344a5af10144d360ae50f038f434084dc25f74d271a1b136cbd7160a8c80ef01f1c2cc79554a130eb3d8209f61cd6a57ebe1020014c24dc26836c1b4ea5235786b1a615cbe85fd625bd88624400)))
(br 117
(br 85
(packet 9 7 18 0xbd094eb36df9b95d55c77a17400db230bb124904634fb438d0b9578a0546055ade14b30e813e82e0a49613fd4b48e07b835e51ef09e8aee18352c8a7bdb7a4a4dcab28f5b2ee7681be5dc4c9e2b5fee79ab704f3f75456a5ded73f4652f0c82f81fdd03ce3b91e6efc455e8c9802cae746e652af7313df599e3aa32939c4bb0a77c3c89eda4aae8e382cc3c6d94b02d4804df183b1944a49b2abb195e78cde9474a8ea13405a80aa2bb2b797d20a8586c48cfe464b2fd58a43c37c84bc451ec455561723b8403b2f280cd3c9dc01e39873598a9c8e9428ed068ff21fe55cd011ffdbe2c85f3b176a3bfe63e00287912a835fc61d92c8b000693038b70588d44faf279106f18aa0e0b439873aa575532fbce72d940b59bd62aded5e706f6135687c1cc8a7abb5f54eceef6a1ae832ca455da68c8081c8026e8a00)
(br 75
(packet 9 7 16 0xe56243404b77cf6f40c374ea9f288bdda5650e932907c9e2566cc6629bd1d89e3ca1a160ef5f3208c353c794cc1aaf31f74c2dcb560a9b5b448caa834f1368311b8c8eb000f5d6e3c49935ccdea6b3d722b2bb3e55951c244c2d5e671955dcf2f93a0018441eb0fa293621fa23d327228b43918ba6b6138c75af645805c2f1f7f1e95e16368bbdd632964ce5476f2d3b3b84ded9f3e8b406190ecc40924326fec3ad7721544ef2e4575314125699d0e65455b328cb972f1407d50ec633aaad13c084a6dc55873af322bf4dbe20605445c89191c820b55d751c11126f654e8f4bf6f3274cd30f27c4d6855a4720275b509c73255d4dd4d2106c81f754b2b15a167d447fe52b78bfb47c5d885078eb1b671fdc3fd0bf4be269852d91d74195efc6693104a90aff2aaf721439fedf05597a2508b27ea92bf543895fc18d1fd9de0f06cf00c00)
(packet 10 7 19 0x46b6241c1eb830d9fb3ee73179d8dd5d4a341c8a04ec93e4aad312e21c887d4225ad9718b4333f33a72397e3d6b9997761f69c89924d25b4acd4d9c9478142c3956a679ef5ce3a46c5b5194215ba69927b62371d734b5a7eed175e7279d6817ececad0bf5a783307369e5d8e397c9723c194c9c96a8a8e06cfb00b3b0899edadecf8af8fe69a06fb9abfc872a8158e2a9dae50264f5f874ad977de31b782c5711a23c7e4e2a1406f112e26179d292323002155e12e38c20203b30679918581cbe8cc0e6511f83beaf79ec9d6d469b946a963099ccc685a637230e6067e8d43b01a0c5a4df242d89b378f38d42c3af97949a33de07e6bd91801ff01e979645f43926065c9652b93b2b169cb00c7433c8325d68bec698b91db6b781e16868879188ee8fad4e12214c1ddac1dd02b91fa9441c44b7de7976f5e00663e182b309296fc9a77e68caba191327325aac90d6b7bb2efe2a6ca124a8469104d5afdd8961ce5417f288e5c3bf1242c571ae8ae0d8c4ccb0a2bec96050de9b6666470bfed81a486056a92dfc9c839253d2dd8ee0f680f88674cdfc232ca8e9f751d92c515e30c43cb873e2096d3c75a1eb9365af2246c1c653ef3c9cc869b6699983b1c44b02aec0ae9041580a49118def1ee24df98f2600db25748c3909c6b705e668aff166110579040a156ae5bbd3391c79ae0bc5e924788c2beb299bf0dac8a85a657c4becc4935df766fd09f8c140408289fe40854419b5ef79add9e4d022af7a49d69ff8e1ffab0cb010e5ddea458be709f3785c29260712c34bd419f73567d8385676c25d4c1435ac832fdaa2e9debc9378bd855ddfb18bcde32a3df4b084f1dd85fe2095e19b384b587b724834d427290df8e20428cda3b3f783c9d4566c4dc897b804c880b5740e366755642f3568a3a445f496221f10e0892bf5c2d47927ae9ab77e64a508278cf594c26eee2626632e3b9b58ff0d4bf2540efb12880b146cb1ad9d4557f0f1e3b67f778ef271ba928eed8b0bcc46d485c8f8621a1ac9a1cccdba63be7c363c1a0f0ae868bf0894f309031dc359f04de7b9dda8046da385034ad988c07b097a89bc91c738d8542c58c5193706ec9fee8b2306145411acf7c12b3a2ffe6040754c8f94b41b07f0d1bb0ec0f27ab2dda1152e43b54034328a026fb0f9dcea99aa7d75d915676c587f97c1ab49b0999ce26f2783ba37ced355e61d0c493c28d9d2cb366c849a1ea8dd91c1b1deb98f76142c11b97626f8a68d7d53e00da3ddfbb55a501c9b43718f8636888e7b33d0999c38f01935f7212a551b3ead64347cf1f9b6d5aa14963712d977c1f9cf2e76187ebdeecebe6cd7b3f1b0ebb348dcae6cebabf457b180c6b3726d7c631bb74f529a7a5573358a2d2d0f904fa6fc5374a4776fcaeb698fcf77da6b230ed2f9f8c572c16fd3551e7ff8237283809d3fd2078266491300307237e320a623da78a0934c8b603189c18878660a4f2778e32e7ee9a3b82c76d5000)))
(br 78
(packet 9 7 17 0x152ca11a8847d50f586ae201c77a0de95afcb0b2dca9de14de41514b30105957d10793c3f391dbb32a9fb1f5372986226cd00d6c3db35d93bcdf46cfd5f3bc36f00f5787f9d2cd88c78cc9507c073312e424051ef7928faeff43c12802ab6f6ed07b391fa6482b17a489577b3504be420a20d1a4123d7a5e17308cf7935144e3591755ff74157554af7844a157c50860bd60cf8698690bc009488078e620e8078fa4e4a707a3ef04a09a3353b2ae74977c71547996c9502066b13c9168aee5bfd0ce23bf6ef5ce59e45b6c85bb204d7bd50bfa8adca9c50fdfdd996cd9aff11ef6f1bf03eefe9b18cc358fb2ac981827212ef17d02f6747bd1c287ee1e11074251a45175189dd07e88a6814dc00215cbf4bdab25fc7f09bd6f5c8c588408ddd837336e3b1ce7fa36700ce48c89c2761ac8576aa0daf31a5038e8a15e8040340d9a50361ab1739ba419962f22271cacec9d99e3462a3fd5ff324bed2ebfa32082a588e2c1619d54be245749f7df27225af333dea8c940e09a1894d40c281e2fe014d37460931ad14f100354fc5b263827fd2096e4a0e5fa2019944a3aa937afca00)
(br 72
(packet 10 7 18 0xd908015b858e239b54b31eefee9d7ecea5a6be4be2678575d2d6bf074d12f1c411af96c2827bd1c363c88f493be1acabb24e258ed8dad03c5b355ddb4cf48bac5197b736ebf7f3bb088784758b83f9812916cb01fe3bb2f70c7cdcf7cb3e00dc08293bf7c9bd47ed58670f49f05813a9183627cf0ee8d51eff6c62aa2d75e2a4fb9b78c8965d8f39f28bc55e51f22bc3b5aadb510eea1386cc7a9a38f4d99826a7ccb63c56dfe925e2a0f7ccffa8ec7e0869a822ed4b731952b99c26666498e67179ff399511f246b873fafa405e97324f20b1975e40f71bfd00416c0df2c14c4266e49191775ee1860388f6408c64ed33dfefebc7da3c4acd6738e02f55cf0f24ac9db33c9d4f6a7555b2577fa57080b31e5a60ac33172ce2ff30db5584ce275678483f34a5a1b3344ef51e31e8d4b7c2810c5c6d9194f41c4eb65c33e0c76cd9d5bad28282de2ca776a8d344cd82ece6a9d4a32c274591eb9ddd7e0b2700c1ebe9ce86a94cef342ee7ea4ba429833d5098d73d389c9a90967e36a62120426b60f5e971ae5469754ebf6e04d1cf042a7d2ad248b37be278bd0ea16811df7627673eb2ea7e6c29baa5f1eba413d5727864a444acc1fbe013c284cf34dc1d6e829c0326194e50ea93ce4d05962630d60c6d16d3832c6ed7e25db7648f4edc13106580fbc9317ab6cc89da7837b1d8762aea22fa0dcad9282e83ab9e42905c839fce5ed2f5ef5770d98cd2238a9cf8fa108c97376eb6a81b948e40306f4672bba93ff171b13b7d39dcc548274ab645e27d30fe73b653c510ff50d1052e9c8c516d302ea13b9f8b0c1be499de50ea95cab0c8cbb4afeebe1ea8f671de2e5201a407aa96a4323b1646257e4fe3c7722be021062b26b68124be42841b378846970ed0981bd20a35907df481abc64a417f8d7729889191ade894c65fdc60b7ff6c31e3d8e047b6b0c3c7d5c7399d69c067a1d7bd9265a8a3f6c441db081cb147f8b8714510f95e379fae035f705836a8702b7065d946bd6eb76faab7ced67f07a766ddfb2c0cadf407891cb42d9ebc87a9f4ac10e3a86cfd7eb15ab18378285d626be88ccb78451a877769189339d1710fc98aa76099ef3fadb17ec353bf457228a6c3878e25df5ceab87db8084390a805f21c9c56c274054c87bcb414dc3dcadc0e95553df3e1bea899c8f7e6728ddb288d10ea0b8382737b1d5c6f500c93f0eaaa21b18d9ca3f47f9c159d5e5c43a3f6ae351eebd4bd5983be00)
(br 138
(packet 10 7 16 0x4bbc8cafa4ad666f25f5acd03904086292e193aa2b0c975d4ffe9cd9ff20aced2b4a766c84bdefe0b9a7131e786ab975170ddcace44236d59776d97563e90152430b02f626c0e4a6b0af08b035a01de37d81dfb91558b2f422c96c588c5aa84e3ed33f1ba63deab9b249ee28b29af2a140654e22c4d812febb996dd837c9125b46389df213b51f88f1bad3d3b0270c06f906a221e2514d949bd504e49aa99f950aada4fc4a5e8e86a03fee92a7a6895d9afd6b1d97be446f9926396f96a98b59b417839b248059f09d1c6b11b4c32779b8d2fa7b098b7e503e5b369e97059c47e6f7b8e806c8e053e0bf6d7b7a238577e096c36efb6116302f44960a03a0308451873be4c76d312e5472c605c60a8622c3b0327ca25eb2ec8c7a81ee22b3e0f63488aacb1b376096638914f5b7db5294a90716238993aa845c9b0414beeab317fa65c92a0ac4e9c86b8569b49aeb9e2d5fd6aaf8a08276e57580caf9ce85a2d70b1e7978fea3fc190c33e2c03f68140669569acc4fd2d2b313e901d9ee1ed30336106aa45fa338bd3dbb9b86975cda7f092afa731729730debc2bf42464dc113ad42171867f58a6ec5aa19706ec00c23f925d8ad68df55bf774cc8eb792419ef37fc4f0a4c21557b234afa2b0f946dc8b405fb9e11b2177fefe23bb092afe3261d27e13287552dc5a942948b8e0f788dbebcd1948540cf2b5931e7ed9944916c32dc900dbb09f68630c2244d34f7ca74da31890e2e24c4427e3ed72a0c1ab4ecf36d1fe0b52721e999b547f2bd1aaef749c3b06ed534e97569c79f7d029505a1e51fa3b04abce70f04ab47123bd56d02392bd17974e64bdf96288853753241283a85ddbf288254666d777952a12abce24577b9c0f6e20ab5712f668052bd0ab86f79194e3774e17471ac9929ee673a12eca2dea6768756ea22deab7c263e3964d464800)
(packet 10 7 17 0xd5435682edb98768657e7893726b984799bba4dfd223074f3e8f2ddfbe1d279ea1b219843cb23f6d049abe504dbf157c159c29a8491cd547c03cce76d7b5f48e5a4df5b398951f1836bc98442b20e7674295e2a1a243b938d3c02c56c9be21963bc9c4fb1e41cd103d0171c1a44e475936d18fee40ea3147a907343ef7f8fdee3a45dab2913e067bbe4dcbe0d501a9e373d13b1664a001bd85d6820b8b06116d5e851c4c1dff2d162e1f2a7ad77511b8bc735a1bd73aee8b429fc73ad88617a28f57820eaf8c5992e1a9b5b0ac9021239e1a0d41a78b3a7e415cd8295b697841c8b2c3fb860f88e8dfe376aa6689d73fa9dd5eb630f9c65be510511177f98febab89e5391bb41a25257ddb4be197e07ada567e11ff859d3c049869830f9395caef26d7937544e974ba73e3da3a69f46c28d45975a96cf60a58a869f00bd197f57fd4bd506735d8a255a86a4bdf888ac4e7cfda090b13b7f066583f7db80a4168f1603afe455815bd66178b0ce26a099acbfe6996e4bce6c9e7969f4b4ec8aee4d30867e6a398fccc444cdec53e6de2fec4f111bab1090ce4f09888588e924ca0226c04aacd9bdedfa0bd9ecee08c74c7fb5b7d697e3dad3626c8ae8182196c20e5dca4c258fbe186ebe40e408ef6d8e712b5c69e436b652940562d06a640c31bdda06c98bcf54544c9b4f5d3e3217e30f47417490180729d21f500b009711b9fd5b2022a2c99a0429e70cd4169ee312490d43443c1a8a26e1cbc50d548818670e3ae661576ea6aef195e4d85364d731acb9aee18a3cbc07b891b59c9cb54cc90faa8ef16c6cfa3df4b491989f38cee0481e814b843fbac19067f75bd208a8fa748da7503aeb0107c3bdf788d852ea5d6fe06ea7afe435c7a1401f708805b0788f3790a0c810b1d4818ffca8a2432baccbe5e3a9ae1399d4ff908c0f83101d65e99570628129be571fbee48edc3146c5bc18dd193a79a4d05d9ead6e09637a11ce9b6e1e9553e7ca6aa3099ed192a02eb929ac28c98fa4534d454e96ec639fa8b0f7457b72595f3cb6e63e6db34da15499da349847318770fbd5a310fc3dd8835e2a0ff7c038f36601cd3b354c61f0a4a27cb806fd56c712c95163edfaefc03e8568583f17e9fb96651465695210b65909ce590f200af516dac8aaef8ad1024900f4b85ea91c216de9b5e929345cca6286301f3d0ca53320eae0fec96ce44b7b7f4cf7275ed4b0f6ca839516bc420254cce0d128ab0960ae10849d01f833b249f3ff96e4f43c5ecaf25f217b1df30e45dd2cf91f629a993a3d2e1274a0c468de00)))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck12 : ClosedState 218 (0x220500000000000000000000000000, 0x200000000000000000000000001f011249000000000000000000000) :=
(br 72
(br 98
(packet 7 7 11 0x6689043e4e9ea514268c0737d47ee47d5a1d4d49bc2a260de6357f05d48324b39c562de8e8c2d94a31b9973396a9c48173dc8a58995bc898a7dc18ec6b3346437f7cdeff8d0594248f09a2402ba879f9d7eda167e166d824676df9c9955602c0f7bf64a5166f834032f91529b7c200)
(br 94
(packet 9 7 16 0x4747ae54c569b85185588e4b198f5397895086b0f03020d3e3eb637df954332caf2620d5d2a9028819869727d7aa024d57fdd6acacb6a332440c903ba0dc14b18a22d69cc7b47f6e630d777fdaa74b686c06fa60ec12bb8766672d55bea8c8e0564a40bf0dd50fd0cccc57c743314dec4cbc39acf770031b5084334abc85cbda1eac16e0f813383e43ee2c3687d4a0a6aa85e89eaae83409ca8823f542b5c00135333573d55a4562de8ec152d268777f86fc734eee4d14927c5016152f28ed2713ed5b9698df6d95dce42019f557332a165199c78c5b48bdb6aa66cba4d158f5ed4788429c7d2e47b033f97e2d90d063e2087b3150589884bda954dac15795c8cabe00f4d5001b6a57842b26d15ba3873e90c4b4fff876c38a72e56a00)
(packet 10 7 17 0x13253b6c9801d54816bf4318e63717254328729ab36397a23bf8ce8f34d9100b9805ead95d74a1acdc3db1aeb2ad9756643c87a109af3f87e2249cb06fe2f3a79d9620443fa519c9a03679dffa7796a788937d871c4afe91d6e3dd3c31b1b5a0dd5e6994093eaeb15cf2a52cd8f0a6a6c6345e34e1d3e766e2f2d0140f725cad5a958fcb760dcba5f4ef4a04a672360ca069c5f0afec039c35aef1274fb22425214e81a3491bbf89f4b4eed6a3ea488848df33108ca2cd1b48555fb5b8ffb3a35a6d0562c3c289fd0092db0e8a313c0c11b655442192696f53e43cf1b00922702d66339416ef726dde9bc053e7539b680cdee74ced58631e954da4275f56f2a8484d2e7618f6dcf264143a5319c2e07bb91b02e2f4d50506cfc4dbebec99a26ded2499204cbbf0c36391321194dabe87548669fa16431f372fc631728b7a65035c51e33158d0ed2056347ee6a30ce959097d4f3f89b80c5401966cfe7856bb91c89263aea0f712c852f478b014e5fdb0839533d6eb2130710b949ad8169a6f87f0d1fe38a0fcd085888d96379ee21735004c8896c639448282dc1406c55d337b6c5b66c69f478afef676415c0391748cb41e22fc27f8e6b953e8ecae9317b1f3c2ed6c6e27457e1bfaa4055503cecbeac295ec979d3e0cd4583175db3fa360b159bf8a488e8a2337cf8872d03c78f2e6b1d8147f8aac596fe4d5a0492a7acb9d633fcaf37a0ae6060f49bb3b7b359fe20208bbcd23fe4ab127ffa52b8371b8992362c1a82c2e3e0fc26453cdb1506bba974be4ed2060550f1683af4dcec55ccf0bcdbdd37747624149884ae75321bfa4e9285c25875fd06a1a89578f6af124f22d6115643fc9d10fa127a0ffe18d293d188a0ddd30cece9f8fcdec3bc74413ac7484835a8819195ad78b550afe14af1e804e00747a7d9f1fe9bc3eb50f5b135abc1cc4872d961a21aa3129503e5ea67c0490d240d5058729cb83f0bf3ad86db306bb86e2c7a40168884d103522296b2e1a22975074af7ed7660f9ef9703341c5a7c8b0e8877ef1abcc23976148148abeea682df04a19e41945933296f4885d6a2036b5225d208edd1b5afb4052fa100ddff01ab8e9c86c398a820c00)))
(br 81
(packet 10 7 18 0xafa763affa6b9735c06684d0e7b26948442e566e53fc2b4fd7bc2218031b1108bfe062b97740d0d38af9ccd4af4c48f7f5d4a6911236cd94e44edf86b9275862822a6e8e44e5b9d2f0bd5fb70215e6f4683ae322511b9faefe27e6622a28cd01f6c0e7a6511c0bbd6c516027350b311470526c4687e1c643a30fd9311eb1f7dac5b5b043eebd46d5c4d8809a64541a57cef1b3340cccdb83b0eaf628cf1e8b862abb96248bac167b04221840d269e25a99a17ca418fa68dce8c0acd901372fa0aa45d573ca9ae457ec4744dfaca3420c3a7956088ec6926e381bc0ee8fc76ec81766d9a709988884d825dd8ffd36d04a1c1718e74de7b780f6a85cd4d68e3f97c6d7e226aacc0a5e982b9e73f5c37a4c79c2e7c1755ed7c3c2977fd8ce6c50c4a3cd80d0e333eec03fc8c64899bbd967a0993bb637a445b87ec05e7b6429aeeaf5f45ba682869507b7044a9e51254d06ff581a28180b72a8db537d451dc4a64fdff2a9bac52d232ea60b5d4f6d8b76a7c4473c3cfab6f89c6206079850c17cf7612519ff1a513b222e4a0f6de48d976a1479851bc5d2072055f3edd876df903693595e1004009f33405fbe64f9dbba1ed6a7a2f6eaadc34d4e7c4a5393c57eef612f5f64d55cb335f3b5264d8b7827c60b3d51c76d76c720a69f6108ee7889ff9e5802572a699a8c005d90bf18a9433f300f40a4c855b24110c5ed34ae19add6c55dbe1901728c657c0e60cbef350734fb4c64d080892233664c83f750c777897be6d969dbd57b382cb97726a67e2ccb72cc7ace7eb21b34516017d2907cc260ab323c326a3bf7a5292af098ba6186399040e16a4bd4a7591184c838c7a7235620bf75f413548a81290750499496963757e568be995e72f72c842a41eddb8e21c6349afd5f2ada25b52a57bb2172b954da7e38b5585a00222e801659f4401a6337520eec09f3d8511e5163c4287d47f327ef568e297c0be0cde5b7ec89d4150902ec8b9a58725b8fea4f3258c563178db8bd2760d9b8f86e21b439707bbecfc3489bc0c78f5b56dfa3407761a97c228bfc9f7594038e58b1d30a927be7901ba5b0d5ae5ab84ceb2db0fb0afce9e39266b26a6ff837158272c4d825d50410b176dc3e827d49865afc94ef2eba59fb7cfee217333f27feaa1f39c0116ca52fe3751f01dca0b64192dd726ab7a06443d5ca1b8b4d646f6a186b4b6f04f7a90f8f21abba485b3636bc9000)
(br 75
(br 89
(packet 10 7 20 0x214a7ab8ea692f6661d06f7eebea6ab3dd8aa7a6408a6f5b67e75b02832ac5ee965142ce260faf1b1c0a777ca14b66ba78f28f3b12c3523befab022f7234e13c722452567ccdc3c4dcf7b405c15a0906ffe6c49b37e7d738c9fa2d06ae3b893c91fe164767fd7051b6e8992f76b841d31e10e88cfac0bd04a4523a20f11c90adbd411a984e4d15b05ae223a98364213536aa4545b41fc003e2c90253650e4f565b2e3b777fd244523626d83c1369a836becae7eb730f8a2585a0167dd0a0e61602c84f37d8206668b8424503a83e22cc00e8f4491a1b561196e9d14921e4612e67161f42d636f60891c3bcff8b40fd38fc7a3b108152ba7b4d99ccfd5e2190f03358d878b8b18a12de5249c7f0b1af0b9bfc979fa3066f1509d69541e40bc2ff3426e3f56237f5429dd7ea6fe08f478746c034cd522679f21294a2837bc8786e8d7ef397523741c8671284c7529e5447f459073f81f6c1d85642c8ee24ba72083259ff636683eb488410e8f01d1ea345375f74ff20059272c5e564cf323a99a11b91000977cacd4e1096a3933bfdca589b0e382eb20ca8c422c6a595d9a0a5f5ed8614c375baa0ab0820111cda599eaf97a23bf6782fdee1e03dd124669c82bcf9ed252d22b69366123889efcc12560caaef7af8113e377199ee6d2bdb46b9cc861e6013bf982b6a3994a55e07b6b0f6d3f4cd5f5c66fa6c066b4458038d75bbcbeac95992a2ce9501d9b3986d21b13878d9180f97e89f80c313ccddd3630e4c7e5ee3c3d2c5ef13f9e201022330eb990b684d1cb42480de4465e73df991fffd258e6a34427cbfa4460fede0872af7e2e98cd834f3a8cfd0dd28c7988a9f1e1dcd3403b44bbca72bfbff91a9f86b9d3183bd135dfb9363582471dde9648e2061e796dddbff2f1df7b387251c8e2367088334a9db18a6dcb71ccd90fabda7e4103cc59d4f44a62b1e83fa58e634331e0053172acc62f655d05f9a4eee135cd01ecae139505a9d00410006bb106e7ada37015ca7e65006a12995702b982df379435f83508da4a98d919756bc0db8fce8cfea58761f690607ebc9c37e5eb07faf3ecc354c9aacf70fcb8907413350e17fd6566f29ad5588027b2a48da4542a609f9e4b1bb5bf7bf0ba400)
(br 98
(packet 9 7 15 0x427e3b2a5dfd29f5483a1e522a7a4ac2bab630686fa1e062ff8aed99e0412cab1c287be8bf7576da70fb80db82d13702b696af643598ac396c139b99f0cedf9be3ca5d7ab66c50c868dd500a49f0d317347c36e4c56ae59692e4ee6c787c40778861ad5bd45f7dcb10e361e79ee18f7ac651e2527d4b1981b4d81e4a07cf88c255183ea20db088740836e884e1cc469d75209c94ad6732c1bc42c3412ca3c12bc9397841994f68f26d5135e8a923dc1b271e4957cd33ef22f2f7d43e1f80bf256116abb508a980280c95ee67d1307bb26abe6d8176f498cc533bdca28d26f1993414d89b5df7dac63b2fb781ad326b40ff3926f624deb9cdc5f69d252a2898ed25bf36fe1a7ed3a8cbfc5ccb7fcea2e1dfeeef8b8f284e59760834b0386ee7ccab00caca771bf3a2cdc358a7b628395ed64029c48fbda08dff09d854149b6a77dd62d0ae102fb3c0fc9845ae71e0204ac4a93787e57811eddd86fd4287f6e92daeda39828e00)
(br 97
(packet 9 7 14 0xb329fc65fec605281411cc10fb537afe53b1237a3d8a7166be889fd1474580f7b5c6eced8611ec2ee86bea73cebc0a9970239d620453a31ae3bbcf712c99d92e61ee5ebd2b1e9f5db21310ebb5b2842ca8cdd376a5d21cdd34f314f2fe514d4c27c6a62420f49d100391e4ed1ee4fdc608d5ee7bd6aac38daa6f42d7ae460d6bb2e57dc2ee59be771cb0063f965e3014df1d365b0fd5e635948e6573cc9578cbcbc7cc6829680251df29ea7b68111c896e107747441ceca5cbcdf01d40298366903e2295f5ecaddae9badd316f1397ca8a53f0bc610189e1a7cde6a305d0ae42d7364444113bbed41e4a9512896d826159d2868045213a2615facc23dc7003fcb85dcef5b3660bd2132fd141038d53b237d986a0958eb45483e6d65aadfe2baadf3a6a9b01683d69eb362957fed890431fdd087469a90ce5bde2ed238f5b731f21585836e3975d3ff47636228c130aa1540c12450b43c552c3836bad88db1185cd58d13e6a60aa286912d4f2a96d8891cb9252c204eff45ebffa3c44c47ad1fb5a05ca4d2da6ff28a51178e4c49fbd8e069000)
(packet 10 7 18 0x35b43ee5f4c6fe99f454da8fdef283f703ad164742d9f8c282ccba7b020189e82a5be7a696dec3cc4f7a471bdaba8eec5125e7fb89999fd764fb2599f31ca4724283ba25e832d4a309114c32f6d06c07c8617daa7ada6503723533eadc0f34100e7c0e0364b90299277c7bdedafb8fe3138d6ba3dc3ab1abbf5ca0fd68abd446c27d3cba8a09d7117d89a65bba5b6a088a1d3bb4735ff08d9b4fd3f00b3456c900b7480ad136d9bc49b61675946c19aae387aa0056f3d4ca57d1afd5acf81f1c0b2e156b431f6e32c2de05e2227ac509ad2b0f6abb9a5775b5fd3f09389e1527a7b64180d8f34b13aeabde7112548b309f57f9d7c668259fbaad03c3cd33d158617caaafd64ed0a8b5ea56a34b75cb408c83898bd410705f1e0bed5a6ee6bb3233d4b6fd9ee5c461e64dd29ede3d868ba2436374f3aac214bc3790e6b6c88ef5dbe9c6d7868012244e8bbf1f6e8f61835ebdc36095ac78c46c44fd1bde4379c1d7ba7cdc152df9bdb669b7df3dac8eca3ec39821f1f14d4766b4900fa1c23f3f0f8156bdf39d1e649cb9506f4288fbb520fc67c008cabf156d5f92bb3d88dfd17007fdac46c9afa5793acdfdd553afcf337780d56a06d32012d8bdc24d50c33d3e4fae89277ce2abfb39645187bbc45d7991995ad97ad5d80de8b87d516d28ac84f207c2a0562f6e2686023f341a93c723414077430c6af369ce1b041085d8da80757a961173b3404e8de11d4d2c95a34f2ddfbc506797c559d1a82e34c31b436ffb42425161c7bea8d573d708f48a94569da35e12631ef06f51e7ad6be69438463cd62d7303a8f733fcf1701cc86ac41330eff124c749465b822878f1ce018b9296a63f3fbf8678bac3febdb61cdbb994c98d8a6e1be4e65982357f8579fd34bed029e580e982d7b52b304447ac913b3d698273cece98877a7b9991b2e8131a81164e043290428d6998c4a14b6b27a1354e6d1110c3ebd5dbe207faa9b0925167bd3e4971b89deb7d966bc7b81850d4c756a940db431190b9fb8bf80c0c87640bc86327c03a0796801d53301c098d03efdd38d30d37ada8e129c45168b0bd9796c8917f3a58480536ab646c2386e15a1040ce45e988ecaf8ccc3ba1ffff470e536f76769aeec86cafb8329c74d9a71a3a5c24faa2540c1627aa97accf4bee825b83ff20bfa6e1a1f59e894474d20409ffbb7080c222fab947e978974d31e931b5913af7b919b0e76b92eaf88d8972a68d77075dead6c25dabcecf5db8bc60b11c3c880cc779aad154c03517c26329754b058bd25af3beaa346ad3d69544cd68aa589f37adea35fd859308c30e00))))
(br 78
(br 85
(packet 9 7 17 0xa15478b5afb4777849afede0f3301e0fa2c6eb1097ef6958f815b54122d3cc87f1a8058acde7f2879aab32868138f01dcf7dde948d807c837d70f97d8bc32c90126a3b792048f99fcbae641024c5383a30054c2c988809bc95142cdec2613e9e571b030c950b1e906d7a01a8818e042d006124184629dd283b2bc8b0f4215010ce43605f5b68077733e7d9c1dad13d5cada779d83047b657865b4f7b708df4841318b8483f8de57d5d3e93def35668374247c4524ceab28fb3ba9d36972a468afb25fc790991f281c475c1461a939f089717e9f1c2e436cf3dc35513396d954f147ec940ccf0f8ea56961ba5b9001647d4cd54fc4b6144309aca1c464b50dc237121db693b32fac15fe9bdca519acae3d99bc9dca94fa9c6be0940c6eee48c14a10db375f30c4600495185b14d21d4f3cf9c7fe47c2af1b17d4110d0d7e022f73b323f44438e0bfe841544a296dbe102761b4e1e838c0cdbeacffbe98a47d2b43de773edb39dc24bdaac9a4b1b6e5123dcc06034ac329c6d117626ae9cc89ac78149ea13350abaa33e086711db9dfdfca6a39506233b5954fb36a401ae169e5caf950b7bc7ff9df09cbaeea41c5a54d1d95399029fb323d2022363aa332da3d97834b8461b6e1e1fb710c380c1d0fafaa531514d48615082e40eb6ab5e451047b16f16e4b8f6c83eab9a7e7b27dfb990c61bf400da27ee95613c00)
(packet 10 7 17 0x33f10c3ab754be314cb02116cdc53b6772d1c598d94b802302136c7c8009e92325790b69cfca5ecbbf7755dca4eeca36e40eb3fafdb76ec84697bd01c4b8ecc823b8dc8f1b9edc6d84e3eed2f3370733209a21a22fd378fa1e6d5aa56f1f69798489370eb6d23a3835da3f26fabde9aecaace72206355170201005edcbfda5908a9f6b00343ffab8d93365d5bc3b0b342e04eef75fe17ba82a09a9afc4e27ede0575cb6d7ffb95d8613533de80e3118c96094aab68be7077b2d77c281bc4b585325689c73b4130006818bebbbfeee1237023701537952026569ca051f20613225cb67c9aeb0edc604ff0ee67787e18b9b37ae394cd19fea3c43f75ee4e177550c423918540a77242d93737f81f29ade7b894d15746b22fdfaf991dcc76316d41dfffab63a1efeaf95deadc57eabf8f5fa81c006b7af0a2d4d870351438f02358cf4ee78e7b3bb22dcf61872681427856270f97ab69e049ecef902544f8456c60cbc14c065554f098f195cb299437995c3ad9e795f2eea8259189293583c0d48053c98a96c7038861a9a21c2fdda673e2e75784fa17c72ed70ee212fda082fbe8758da413acf1d375811ad8f076ec45b12e73fbc50f021418033489891305c1217f19ebaab46d30b1a25b2a7e30a34f65bf6b2c583003f161957244adb8bea7e28e71471b6ff8f167a6fba7827f4fe9d73165e46319b853927a90ab2a6e1ed07c26b32e9e569d745e569f87a5ac7953e9723c3dddb3e2856a92e211df58d478aa4d6ac3b7dee2f563d7889ad83bb3df3d334c0847629c528130b1bd644474fa6776f2823c9a69348ca5ae36eb42ff8c62aedfaa1f1b5420da488af66c1be1881e6f4d12ea59726a19486556fc7f8f73f473d27a8fe26b81beb07302554a4bb9a2ccb6a629c2764664297f824513f6b7f9ca8fa5d8e7373c532789088ec5a66abda8242bdf47cce150f1607e324338802183e0d158aed8315c9933f4f14561d22c48468ce55d913ccff18a7e2fe6e091adae6c35ff7d3ad55e7928545219ba6ce6d550b4e875bbce1806319d8fc54ab0e3691222efa868b7ef21bb8faf51d20886a2dde0c4b1ebf41561b1a828472fa2628b763df584056bfaccfa6995aa34019107dc77a15b445448d5a0f92d9517e89c00))
(packet 8 7 14 0xd11546b3e74ab1929cec7505a258cd6d860071e02f6522c9d191f38931e9a8b4c9275b3eee3de0dc1269688b31f186ab41d6bfcc9f20b450491a9d32ecbcb606b3514e5be3529d915a0e3c55c93d06b6f1beff7eb163c541c2652105605227bab0aced1fbd6c7d94a0ee7ae57d97b17a03815badd1e2f80d0ccfcaeede4e6e3776f8a680c41b032e3435335fa37327ba17d8111f67261fb2ec5db51f5d7371cc64c39104aecc0ad62c54279b13c07ef0483966758837fd3167a9fd353d3c1b74b4fd3bed7b3c4cce37ecd90cfc430a5bb161e2829aeada4eebb873ad0732aabeed4c8a004ff490ffd294a131f15b9b1bbf187399dfcecdeb9c400)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck13 : ClosedState 218 (0x20500000000000000000000000000, 0x200000000000000000000000021f011249000000000000000000000) :=
(br 123
(br 78
(packet 9 7 17 0x50f565dc05167e9bc99fe3e9b9d421776aa1d017ef48f42c71a189286939f619d129933ff7d5c7cb3f1838142d93a7c51ebc09102f1b0ca2eafd47c99a6d5766eea788ed156ced7797c2b1ef2cc9031b4a60a91c8b267b30d3467271528e1875251c10bca6c3de5d1387752b141f07e984739dcdf9606add97321a99bef4a2e5b63a332d7ccce4e680682040a967bae58d3e86948b3ca5f9a393d7c7aa00b88d51dda380d70ac105c617d672ca6c168dffaccf18c883e054e66c8328bae0eca55ecc31fb97dfc1294dbfc19317b3e113a537fade18d4343bb742c048c60f440e01f6d0340928952193159c366b7d5ab92959780dc9db44cb04f08127c88a35435ce1b9f80eb10efc0050a5eb3c27dd4b9bc8521afb9cc00d656f867281e918c3331672ec89d6225060bdf705f989c46019cc7248fad3639c0ab12781483e7701252c911ce1d40ed385e4e3018193ac9a6ec0bf42060b299ca8324d6a928ad9d64023889bd65ee5af7ea9631dd30276af8be7068dbc52c202370152f606197e1ae3186dcbbf635bcfdad5cff57793bd33a51c67574197ab9edb2d80427354a420438974c4d57e0e6598eb34d88021f5b874711352c4bbe7689e1853d9ace0d9f1848d28ba38ccb2a6d21945700e07633cec95c169300b4e9eb8472de3595e10608cab40a070b4fe296d22709c14a4579e0743b400)
(br 81
(packet 10 7 17 0xa6b29e3df0c8ebce41d6192ed5a7b6de63f2e2d13866945081ab1e7db5c5aab03510a4dec532b7259870d7027e6668a0f5855112e714f5e8af9580c6169ad90f1d9147156de137526ab193222844a13c185b7e17ade85d5050391df862e903cbab2df473d8ee047d50feeef7e8bc37aaefc1de7506b8dfb70b380e6d6624c8310a1297ab024381bde49c354d3e217ecb7b8e175be9e4f5b6e3017004602bdafeef7fa438bdf48003744c09ad421ba069ca64ac4e97b6b148c39bfa1f7125910aa109280c72a2b079fe7852ac7bd13efb1b4ab3f102bd9dfd366d3e135b7e896d9ee4be55336746dc6b8728f38775d3ab87344eaf33adf014e34c3561ed1ce39c5b23c89a2a69b6870f45cd2ae714b13b084d899601deb6064c9cdd6df6b95391f731f5de258d29b81e79bf659b9cf18f1e9e87098c91b97bfecdaedf670abdf021a6532f52399f39eb6f9fc70ab7bf531e0ce2a379e4a78a99942cd4ae5d48a629542c36c965e117b6ae58ef6f82f62fc9ead65780f28f771cb1532e9305c8bba7ec0ce851dfd5ac1e9dac6a687e68a1508b5c9cb93e5bcffccc0662f3a2b8b76493f0151cab8f6d0c9372939509708648b62433542a682b3fb48ed7be9e1fc60459201ca9fca493c5f89411b70c61e6e9c3006a957953aa8fbfc52ad721f8c43f8ac5ae7be7a4b2e301d53dc1b9be7099d2feda6f6bba224c9552a73434a0f3981a60bd4f028ed3dd5726b268ba1ec3eecdc07b3d3b0899bcd58e321a1f4dd8f94d614485e2afbd6e58a058c9ca23c337e378ffe4cb4a40dd3e29d7b0a0ec2798dfc108b521d4ac6a5333b7f7bf6f30f4b0dd1d81bbe892cf905bdd01bb8eb262742fef54af8aa33efbf2f16da3292b5fc73a0b88c03209c830987d5904f8177c3e4c5437ea90699f28dc5e0be69636c148e6607f12ac84befb9a782043cc3995d45de820756c447a852df6c38fb9661419d04e6e6ba679b89d645074732a8055f180f3f3de3dfb7999ed71f3eee25a5d832e95ce5f12ee6220b36efb8c5109764d88a952867955cecb9686545d4d087be9abba29d29ffdf45ad54f2af206b141940095439b759a6d3452da6380bc776fad5b8faf31d7107754e1755ca8f69bda9557fa3cb76ab699fe9dc8305bb5356a841e07df500b96457d37c7a48b33fc9b53b112f179c42649be6eee1a73479555baf6cf7ac551145613d9988767147da87736d5a418aa78ca9533451f7841cedeff943ae95c00)
(packet 10 7 19 0x48e9b8449f7f719b732a0dc78ecc2679114586052abb7063c2f94f816b32595c691d517d08954fba2e6603053e726a4d68f8ca6b2c9c221329203e711ef12b9db12ee8b3f8912410dc75fabbb07e146a38e1a3f3e274cb66ab5ef026c9238dc2c1e83bd11597755dcf631821474e61911f74911d9e189cdcdf7255e1f6bf568e594e300968b7d4d0868459237640f878ef01eefbbdd0fbddc702c30b430bcb36cd6da24bf638c0d2f0c86e12b40025d4907169f6dfd7a4e530ba2313dfabeb21e1b408ef46169ae6aa55491318911d9157da3aded0a9866d8f3510f3cc50b9c1de4b03eb440c8c19a47982dc37fe0d5336af8c9c9dcd8555b6547ba41a67f7f611fbf5f3e598439c7204b1f682a1e9b54eb48ffdea44a5b4daf47c11a4163eb5484af6f81a95882b9fb8490e0e337e72ca25589dd558b09364b2819f29e45ea5718a96c9b738ebef5a59b063012c0ea741cb547b77612c91efe2cef57bedb56c7e2846f01cd9a2691ca5a51a6cbe0541cabf66e047ad502b6773ad96d9d68c8ca73447ab0a9fb097f36308c25ab0b489a8bcb8d89fa32a8eae59fe55821f87bbc42c244412c82b3f24e0ba390bb8851d62aba0131660ee947e99a4887debcc6a95302fa9a05034922679d7637baa89dc810092454180e8ef95cedd8379dbcf47bbb77b908eda99ffd9cef2607f2f4d008965f835a5ef066eba77d18c97f85aa7b820e94919c1c8e866aeb5daec04bce0713d71876c1e50a3965ed48b9c59ecb9c6f247bb91cde359185e07528e0041ec4bb6b3f40e60a4fa8cfc94a4d98cc61ae9f8b331e2a6bb8e5857027f8a4373af6d2647e9121df012ba2b66564e5c42ec091be51471aed3d4d2081ca119cd11a45111cab1d493f6d5d67e280389df7aaa3b383bde7bb7a2cea7304d502316d45a89a7758e599f0191c43fc727d6b6724713f7ae227796a1a8ee380ff0357e392d1b653dec73bcd41edc91aa6f82a515d2ee091f7ee8c15d5d86322208305dfcfc854d6c8a1c8d6a3c4739b018319939198099a87250f327b3cf28e35ca23a3b3c6434f0cfa24da82ebef2f6cd108f99dc2209e0ecf111632f4e94656baf99dd2ec19941d48ff132303708a56ae9aadbbf6c83247e061607077d54b03d2f81fbe1e4ca5cd04400)))
(br 114
(br 91
(br 81
(packet 10 7 18 0xfb3f65189339eec541185cd456009ed36a0ab653a5ee63f83861798c39a6b1c6257bb8006cc7c162e3c5f031897807b2da584b8290b6257b1f3401c002df4ee81768b1037546a8a9b3cc6b61e9384769f9153d93fe7c87f87ad9a097d6cf0e82b2b40df9eabc4b9736b906de3576fb3d3cd592ec2b7a6ac1b17c0dffc6348d6bc516b2dea914c482fcfe059768b6805a239f760842a15ba52a30d4563d4966750ee8df9941e3a820173f9b5885634fb03d4d132a2e17752fa48077440e81009c5e238052f1881d1593cf1a36d535475719e1bbe537784611e42f47237bec9d5a1af9c10481f1ab137732e84030633f1f3425b59ff5e1ee3b4c7ad6eb4184a4ebf959e89a0d9702f21e76985f24170687f26154537ec7fb692cd8035d9eedcaf8db80f0795a0d37498cf5d56fc03110be6885c25cbff400392421bd1ba0dca7167a3283ca3349750fed74b9c77832a4e23a197fba14a40189984370b8f54a36d3d21389ddfaf266791dd2bfcaea6d0bdba0946ae6fc732e6e8e33ddec34b5e4cf021aceea2e2068d79a1242fc23c0c4c56e6567a323864dd6acf974ba870f96164efe2f603dd510145937d543601e3f9f969adbf9dab1ee9e26618714d2911d47e1784f976250b53b83eb1935ef467782bee24289125ba408ed4075166f32d0bb44fe22cf6544257cf119dbefd556eb331266dd4103206de4999648e4602c249e3a6812e72a9cb415d043360f2fe5f3b6415a4f0d209d47ce2e3913da89479adac6a81e444ee9052d7a562abc36998c591906dcff87dad788806d747fb652de4e8e091c94f70f05f195f5bab51a76050f764a781fa79deab155ecbe4559a6d088f51ddbf998b5116aa75f2b0f8344cf17325e61b8d2b0ab2ed41f165bb2243d3accac183069b55e6d2ec425324b3c182c45a727bf071198cd0f9e6088decfef58de3f31ce662bfea1768131a01cc80a6f7b22e832e0945b10f2ade039ea63c9d5dbac04fb8c77107276a659b595d9ba4cbdf7dc55b9c04b8519012f3a63e95fb01286b1fad6f9244806c60ce8ece4358db37a4db3d1ea52deca05ac0a1ca8c8565b5cf9d95be3949d596726080e86a71e2a13b999397374cbae00)
(br 75
(br 129
(packet 9 7 16 0xb03f224cd3815e3df5461071d29295355637ad01c46b21e27e5d719ad768701fb94f3a7628e8f1620fdb31b4f1acfb727e212ae5dae0e4a6378cbe3a03018c545698872cc3d2060a8d20a3645ecdc31a768e19df256008b84b25074ca97dbcbedca8f1cd7c608cd63644e1e3f08879b3dd1297173a176cca3c97317d1e15622fcf4b40eeda5c6ccfeb2183924c1680f63f3da9ffbf973e871a83f371af0fb2a1f8f5b880823c8fd4db752356efb1290c94ad9878751d862cbe7355b3eccc498930503ffff49c8f2eb87dbdf64f0fe1635804aaaccf58368cb270a81a6f28affe1caf9d09e6e59de4b48537b30076344f491a45d3c9b369db7a1dfabdc85d10c918dbefec0ec1b33cacfa6c9857dba2d6017a913ec33c87f9d28a4c45f3759f56deddf2ac3e245ae253e00)
(packet 10 7 18 0xc7a8e04a548ad593c66a8e7cdd40d3cfd1c94059bbd1823f9ba62184bddecf851970af23944760dbfc56daa33c721184778977b868941644cb5d1c29cc5e1d2358665dc13761b7c3f2ae0b8e2de64bd13fdce6a5fc0bb65ad757e7afa6508bfc7b5ad649fce8b1747aab3040ed65c1572d2160a90170d2a546b024b4a64e6851e557aee5f3cc4a404868d2dd96c9cff05c2592f937941e8bb5b549dac0337a45bb4ea2001b41a7527ad49bf3da3fb7e1814fe39f40ef329bda91aa6d425fd9055cb1ebde83e66dec97367578909173954c09db7f35fe48cb00d253a2a638895fd7a2625ade8cb68a18bf05a0c46634af03b9aba0e31d9a55aad76c91313c23a6509f5aa734ce1063122b5810dd8f1e57847681ccaa079d340066cc68465cce4dae93198995ccafb6d7b1abb548cff621f98693aa0be0c02b7dfd9041918081b7faa855e50983c234268d21d33879213f28ae5b4ed9ac3431ee79a168f95d5de331881e30ccaf89ca7a0ff25c347ec2f1d5c56c9710d40df0b59c94feab8729193974199648c10c5bfef66e72f93779f24d2c788b720f87489aa26e1df535bc77fcfb4a7b1a4ea4b6fb2a98015a07d1240606b8077e7e311e9cd8c1093a28a51a25b3b3ab8271129a5dedd0c39fb9a522a1c8db07ae9a57d25a522cf500234c766c2d96d81e5eb0354e7057bf84b0958c72c6691c302e9a08611efd09f8af54fb069c358a9829b167081c2fef92724d161066bf0dcc72c29ec447fbea53f4bcc5a1fba606b6415fef004519831a226ffde71c5f03e41c033b0add2ae65b10f784a3145eace4ecff93d6cf08f3b7cb97d1bec8d1bb4f98a095f8af6aa0841e32f5aa90d04b3db80f892cabea4b26de1d65ca459edd2ace8ba0bdef56b4867f052a25c6b1ec7d636ecdc79ba64bbbf8cdbf922bb36b0223d7cb6125b5c786c663cc8734aa4e7911c7cc590be46705c370a56bbceb53ef69757f101908f87efb3a89081427f1aeb409277f3a045b39af7dff05c83d00f13e24dec1fd22b679e44394d659491fba748fd62e8dc1f24e66445b87e6798c55c45f59e612a12229d9236dbabdb19cc612be7776d5545dbdb2e9026ec5490e3562b6ba0513f87e7cbabbe9ef22808808667a793ba0365619da0aa975ed598ba1fa75465cce832cbd4f9060d95b68432b640b42c2936342065e940117264f6b0f1c4071cff259b2cb89eadc9a31379bea16944248409295695a1c0bd9c5d1a565a53d82fbf7bc46dce3801aecc44953b01f007e6ec84a9f4049eb4937bfcccf94d910c6c90254fa0e8be38ef7fe2eecee9abca53cd098b2f922fb398dbb3be8d431ad8fb34d0635ed16189cbff3e6a2a28fad7f75002cfdb043a42ec0cd3917e07319682d3dca68ca5da5053f7f32f5758d24b0e2af061734300023a184428ef90000))
(packet 9 7 14 0x273f28dc31d9993794a0e544bd6638d25e56fa634e30a6f164c35de31858140ef4f07b9347ede56842367f39c28ad1c73997c3c0b66629aa8078d3c004969496ba556fe1ec4ee0b20248abf67a9a9303b7b11db0b46e107165d72ff267e03483292a1407c0eb21f15d566742d7498ccbf581f4bf4f34d4072a21677ce99092b70603bbd200453bdbc938f59ceae24da0043f21a90c02ed88a3c23c63258ed382fb3e113a9acf2a06e71e30b7f7e38b00e895f6ffac65f4ea607fdd61f50a715a65a0d5e7fc2ed500c8bee8ec72771e4443e44bb77b9790b7deb53b050df40c185305dffa5d808b06ddcfa59b88007024684eca0aafcfb233f704d17f11944f51f3d5324b7f79c31b633897d4b6d414d78cc7d4a7c1fe5f956579e6cb4405a777bab32d013eb2cd613e73c3ce3603098e7bdb6466082178da680d68d5057e332edb0f85e3a00)))
(br 88
(packet 10 7 20 0x1678da61189cede5ce2b7fc4f9d78d5ea07203f053a0b46715979ccc239955a1e3d3cf90d9b4ea52e1515e39874fc674c3965cf7eae6593665b5daaaf4fdcc52c56482bfb157bd8bf58f4383efd39f58e7ef24ad3ba4957e8de096b0256dac86293d8d7108da480bea0695241ced85e4830ffa3a6836b8ed946a433388c368f02f82873037b82e7aad4de756586c62931b881fa2821cf3dfd89d4d8d4c54b64e3205a6a62f954bdcc7916f01fdca553ba1d7d71077663c643e2c36b065756d4d4e4d9195a2f91dc38279304a7cf22cab7543205bcdfd8a1e746f609e4421af73d08e7d15d278c3f48db6fd8f939852cf257f404aef8d884ce25a32df330594c76ad8b7058a2dcfc3953bb0747ed9f906918a27ee4ec41a7411a8078e79d2f912f3456335622e200d2fa137001b5354758b4a9ae98c641daa3131d5284975e1923179874f35c6cb88e17a4bb669d47eb52c76b6bbe112ad1966b9fdbff9fa3d64bc113f02ac7a9abba4858966028f85141526c8b348dcc98280a9ddce1394fe744d0f592880239a58848c12799111323164674e7ff08d014940f7ee9e6db188fb44ae6a37f0e5e7da215ef52711856c19bef410d4e82cbe59b4df97cf935f6f43bb54b432c9d3d9a7b5a050a1d4028102744f5628ddbfdd8c72d57ac7c64ab93c39c866e09a61f847122db13413795533da9cedd8e72a28b955366a83b3bc6acda6815ed75e3a438f38633a562598b18a801d9d590d93f752b24b22330eeed11c47eabd949d7337063b5799544f35127c605a76db96e38586643e2eda83ccb65eef97c033501486381cdb73778b5d19cfd968c98de778b779f387a202d7babaa9101431b326d93739580784f4e7ece4920d4ad51a0b56cf649b9d3e70cd829c99b66412c820d3fe167d4e2f77856b24b7d7864fc48439a089625c06881ba279df02558e409f59360060d515d0bbfa70f1a63d8379343906dfeeda577264edcf7e360be859326d125a0070c8a43c7a9fcab5128e8cc68eae236af42e970e8f10bc6b046e3412e0cfdea6a2184639d07b16b1288f408779e6aac7c5dabee683f5bbad610f0c16db50d6933f71b92363b1fce8264d232381c24ed94325244eb85a7d18ec3ab35a4d8f66df4a08b0afe414b27e89e1aa7ee9062d604f5dea4ba9eee0bf89f85f505dc28a13f7b13eb994b300f1f0f0dca6e7b994e340a22f2f91bd0c36fccce78466813414f146a85b9f1c476ce8dd5d42246f19cacd5a47754761f3f0e0b91386d838c00)
(br 89
(br 81
(packet 7 7 13 0x511d91166047ba96387ba441b236564f807730981ad88fabf1b1e86783ec70f91007f16a763bc889d4fc3c044bf71b4c4f40d21c5ae8d9a03591addc9221a7f044c38e8700d2849d83a6eeda06c75d0611b97f8be0a78236e0cb59f28f9dcf85ca76d35ea7cde42918909806af36a76c9600)
(packet 10 7 17 0xe589f4cffb693ee3adf3569e744bbaa00d8cf5b9dd19309ee433c350b638ecf20008ae7f4958691c3ce139be3888b96fb13f468d8df4be3e48a3d342998d30e39dffb57ff12eb40d03dd912f3ffb21120a104e14323ae37eaddb69b281b5ba0921ad946cc09222e3ea1b0a1a77697c6fe96dd649ade6fa6a3ceeb5a5738e9ef9c9be0e30652dc696223758412c7b3deb4a03cce1e31093854bcddfb761976fbfb0d3a54b316b76da71117a8fedc5d71391fe1a6e4234d8b10da235cef20f4db0bddf89039763333848051bd387c4196f1e07a03230be84784a4f3a23660bfd536d98046d710c28ac4bd28c211c732074b82758e94b2cac2b72f82669efa0812213d58d963c2c1e63bf6b6c4e5c2e22eb58eed86134e16d1c2a722abedba6ab4b53e442e14e735d8da2686519f5b34c68f07c774fdf00a775de1b2718fc05f70ba860127a7a44f30bc278d188739a1170fc97dd2d9cbf2392481fd2dd997f3f7d1d2b9475604fbc9ce8bf65b1059f87fef83c335dc42b3ae8f8dabb6747fdc79417fea189fd2b3971588017c078c622c03e83b62e445cf039ee5495b102da03686b2b4f69e4581cff41517a69cffd59a1c1bf740e68e35236b240035a5b3b5560d6ee18d3b5319f5ebbe7bb59dfb8b9a69faeb540632a48a2e37b5faf4f8062a35c57ec654d2f11781dfecebd331758b21368140629679d4c509cb3725376c532c584fa97e58bd6fcc899c903976a803bc88d19d7129c5f66379de0e12f0da1dbf325049d3aad111786c160e98ae76b0c3598f3c56368cbb269864f50410acd6be71c65633d4eba2ae6bce6d213fd450e491029cc45a53bec01165cda7098f872e31854108a7bffbfd1de082e06615a0c9fec1d0bf1cf26ba08b0ae96e8348cf03da4bb1aaf55c8237a428576aca0461ef23f8a1673b78355b427bb18921b801c9d08fc33c7178b2b5202ccb6d1d7abf5c6b52f5c7eff3828911a17eaff02eae79d330500063129ee08f8789d0bca52e36224d5d2ccd0ffbf066b92ccc219e25150bfcbfa36f82ee1fbbed396bb79d82f6dac8a7711a50a6dc440c4d95fbc21b460a705bde65d8e3e3b2845d732d1241dc72d6a1ac030f3785df5c999787a2ecfc76c76e7153ba7d4edca40f1e4532f2d35c313dccf20413167f8f6d450a7a3591a7d01a4dab27de16c4f03e24d57ea1e87809d21fbdd7a784eff941ecca4403869ddb7e427d8c67ac25518c53fc743171a8c9bc180617e18efa8da93f49163989cac8f84a1633f004b324a9291d3ed3d521b169dd05717d9d3a5cbcfc5dc6e0608b238138bc0fbf2c793db44d4ac2c91278ec5179b1d4e4f3bfb4e000ac83dbb531f25d70c00d8d4bb3a621984519f55d88b11d9a99b7ad7749ad1fb23c8539245c8909495164ef68309fd8348340aba789ad24c17eef987f59a6a6ed5809f1840343193044acdc882be636e16f9340cf120b749b27e26312848ef7fbb430c33d46e8f82019d63800))
(br 92
(packet 10 7 18 0x22f693197a4600f24a4e3263263378511c805f7d4a0c6c5b308187c4174c33b18e8c31f39d1286ebfe07bb963df56c6042452afb02c616dc69eb43e89d0d836d06a285c0bac964c75dd96008ee75d66f9f469f5edc9edc8882bffc48f840697fd9b8e84817c6c093f9cc2d58eeec1fd4c31c32a9f879f7394a00f0b8766c2c29fcd2ef1ceee11dca385df25c4bc78e4c0c80254c8054747c4ae1db87945934395926503693a517ac2d7056e5d1304fa36e56f5a0fa730949e7f5ae862538449da016a191b5554218ed1c7e394948428f5a28ef095b587d657e3fd8c597c74cff95ce675cf899803a28037a0536220d7ea07e9ec740dbf81f478be08055e364da7713a484fda0bb94cda80f60c7190b06f4b287fa52cc677a2414cd16611b5895408445ae9b21c92a372901df2c6e607f71592e5367574f02037f653fdd11687a3e1402ddf1552f2d8ab6792cbc5ac0f343121a12625089dfba19165473434c299dd70ae2e74435ef31bfc921ee30047a4aca047c82ee5d970dc5d524e42d86c3f918e763937d3fe069288ea5c935fbd2caaf4ee142702a6aa8b1c6863bdff771170f992223a9a1c0a7cd6ab4dff156f9dea30190296178297855bddd05cee9496427f4fbbcc314928108a1c97c5f8e9dc95a47dfbcbe59a4e65f46313f0b9199ae5f640549ba928e6d02afb67ec46fbf62c0f58fe23692d2ae6b1153d6f509ee78fac4756002df7a78370012dd19b487db3096768a23d3b30b8077f0a36b218db27678860367a785c72cf2d9b78290395d169e0953689937e0013660e90374c149ec56117948951bd9ed5c10679bab25fdfecfa5ed5c75e8aa5e23db3b2837f96a26da38fe14b89f25786460f7a00dfc3dc3206d0374b1def262a8e88cc3300803aae9fa725c127f3e867b8d49a8fcade337f54c48a476804dbcb752d2bbd71f283468247d0c5e631100bc1d8db1bc73a31dc31015afcae533d5129c7d3a20ac44d6f7ea863d60f5b87a6c4667b6c7296ffdd8c86979789a8f0144455fae6f129d160ddff4dd03d28d6d6c420474983f728e65dd6d7a4c97c4431172cd24e97ff9f32a16902be0ee0a8d3c246cd876c95eb3126135f0ad3d0df838939d808e3dcc88a7b310becf02623a2e2652e6f4dc03a360e174c22c19b15616c1d6b08b0c86ce60e6b027f401000870689a0e2edea6d2cd406b3aa8c4d469d289191566fe9ffa29ff90e73699555d36eebc183971736d9532ca3fc42c87f700de7003779abe067e0f5f71c0b9dcd6659f48e4822bc4f7b7c58c0abade0f7e63f027fce2f87aac7d2ace53da9f9436b273a00)
(packet 10 7 17 0xc77e4dc6c966651099c47457db3a5d5a076ee33afffdd00382efd80852675b60867c6a95aca452a99bf0a0b10b472ea5cf26b20b767f81e0d6af907330d1829dcd04ad99bca3ee918eb1acb6ea349f6b4280626ae303d6fcaba7f5f9576c88a0e672c6d619b0cdb31d75239288359d249ac3fe6c1f4b91a68e3295179d18bd5fca6fd973a7179404b8e2a94f44940846cb94f3071df1c0bca8c1b61152801cfdffca2db1b28d0411e4d87d75d0d8a3add24be097817baa58272e24790c943209fd2c15eefd7ae0bb2de4c5f7572abebdd1b065fbef346e725ec85211ed1a263cfa4be0faffa5b1c81fac179625927bdb4c61252d50345be6a0516489906a2dc0caa01f471c4858a8bbc242583d951748a7adc6b1ad4ab71ee653cace21d3fdd2a3e7a0827706ee99287ecb1603e7da29d518c657e980cad1de8a10a6637da85c76fcc2aa2f4ec7d34d5f16b72de8957e7c481852c3a37fa68e9746d4ca617102b4f54f3ff1b6558ce101195dddf304ace3aee12f11a53ff71537d9df9f2b295d00a0985dfde2b74c51125ed21bd545593857455a570ada061d489df1feff7932fac80616cd19eec1692e9cc9590db01e111d9ba16ab1eff373a7706a138003f0f768cebfd4dd2b94763ef2f877f516ee73b667021141fb95d4556d951b62c46cd5113b00066aeb619d94788a138b21da8ae9e785b4c70180023afac1f777a4773c3c7d774837f0fbd4dff91d4dc223bef36d5a5d314b36e9ae60a92cd515e662b27bc9552b32ee76d35ba5a969a04f14e68c88b662c04fb1cdd6298a1b436c98ad9592290c9e8ca2ba90d82f090deb102924300595c652343023cec45cdb06a9376ed18120ddca5732fe3088a3eca2a7941ef50394339aac891acd66aa0f4496f9afb7e6def47671853d0af8d599ffd937f15d1b6d2e877f92f5e1c83d94a94e7112fb6d5ef940bc293d8b067889a33a4cb3eecb96a6abe8653caa0afbfd269076ef20cf5c61efc13900b852b0cb8ced9b4fdd53208a2b8ef26b4dbb6a3fa1835a6af909c00)))))
(br 107
(packet 10 7 19 0xb85264a328c1648f13ae416ece005f5143694ed609a4d930b6c6c8b7956f10bb4ea880924425026ed415d15590a055b4f7ab5bc6f1a94f5586bfaffa3646e5d54f3679b096f2931358754b96ae801e16f6fb0048acd5791d113f97e486512d3889a4fb0c70d198273f05043c894ab53a4d60d0f843fd744957941b6e168f6901c6def01810486e9c420840eb0cf6caec3eb5f7badf6e85ca8645908e39d29c2fa9e98061ea37315bf2fcd357150693cf81437c8b194035599b20dcca8879b3f92467e68dbd36191f04caa1a5b8577807932cb7a57b1208382a2c513f26bcbb3b5548b0de1e62b03fd2ccffcbf07089b96e125e9a1cfa6181f841896ad3c73748783d90e019104778b2d71e9edfa456b18a1628cb86860b5483d382e38671ea03a5ce177237b3e4504cfc3b1ae6143c71accf8eb32a658da10dc05e796a100f43c362f22985a89f21f9ddeb2f7585853f93b44953e00306116c9c69ecfabd4e7b2ead3f74b4fb4368ca63c235fb6a13baf67d1dd941dea6db97d540c5b0aa49e89874f88b09fd837cbe09453d04c0daf2182db00c671204d8844c69cca683a83648cd396e2e6d331a43c46f12f7ef850d541a1d701bf4ca71b5fd5ed4ce15f21b39afc70d35caad769c8c6185fbec322062460dd569afb868fc4fd4f3b74f1c6f118d1a1fc06f02f55de8571e06b128866b950608fd4f0f0bafcce35415a3d1f9576ca8c0cdcc7dd7079a1ad768790f906dc5110206fb68c12f36e0196a3ac68c801fc1b4da11582f9d663f0e5fe959a5d1ab218dcb08f7e2f2a6ed0b39897517692cdb216c80549ede0c0e9eab97419d5faeaa6a422494b2b135b1ca3102bfd55be0064b8ec9fa1135df7daaaf7f2bc5068e7b9659288315ce6ee122007898303e0517e667594bd759e9e0ec33066e55e6efaff7f9a2037d9de4063720e841e5bbf68a84f6add8980bc34fd670f0d44295f883520bc2c8e4b621b15f7cb120609fcc78968275f2d3139ef8c251eea842e5e50dac3ed4f61b7a26b377b55c49e41be9be857f956aa03556bb704b92af8109acbf311b0d530a241831bdb4a6ac16f4ca8360de2cdf45eaf0ad766b8feb05dc29f01094e3f590440941f9fc0821881c6d3f01efa0f2c4b2b3890b6b3ec9257ea6fda88841f5eff4dadc77cc31d799447059faefc1989fa18019a59f5510ce490ad1505568988ac3609c05b21b779c56d2dcd038a95db2e073d8b60df6cba3c887fb2eb60e0c0d589e770b63ccc58cc32a02846af1dfb7cba83afa6ffe125ff4fe06a316ca88c0766be58174992377e697a8363b586bd22cbcd13246765fea00)
(br 135
(packet 9 7 16 0xce25243587af7717acf96079221980c225f2b6f27c4e7ad8297a156026d482cfdf303ce4104bf142a89e9a1f73146142613e3f83672671a27dba798bea695f54b91d0fff7f7cb1afd3b82eb70a6963a10008888b51e6c5513c318be11e76557f7b13e2a2146f44d25787a7528883d1c0984d0cd5316ba28f4eb1e22e8c81620797722cf941b1e11a6678a9304bb83e7fa61936eb29a05e706daa289bae501d1805f1938c924bcd0e10748de5172d0422a7bed1ff4dc3ff2d6b94f99b2f051631711d4c9977d14ba8ba478d2c895072b84cde2fe1da2c8b1a402666fb0e99cbc765685dbd1d61c56ee823a1872513e061a574279c8436e9b00d9c78f9f36e4a80946986cda3b78c38898429a3b86f71085072d0e6ef38615b094a6faeeb81c7446e2898e57032ff36e2261753297edec46a6dbe400)
(br 103
(packet 8 7 14 0x2e238a32833c88b0bc24a8e97a6ebb895bdcc54bf3c24a5280f53098b52c8187071152e80648edde5a292061fe6fc96284bdd3815f1a5f474c81fdaa99aab6dd65d7798ad6ddfab169ce4cf0e8b14394a4157029a5438c350844b4e4ee44045d10adda45fb5540daed31e0faaedd9846f7a21da117951b3305de55fc634085863999cb5f7bef297865472c06b59061ce1031eeb8e71a74ae6bfe8f6e99f565a5cea20d0bc3d9de53a74c26058989021b5e09c3bcf16ebe6d4be5ab8df0b03672ac6fac94f1782cfe4508861e2cb3510a4df96f41449072d9a02fe957bacd1323e967114765446cb9f7874ed4a7dfefec9e7ef3abc2fc1456809c72ed887afa7c628a54d572a00)
(br 83
(packet 7 7 9 0x122080ccbab438ac6620afb5a3d2dfe7c8d36a81711b1bd5144f6b7c63fa66784070809f1263364b0666fee4ce08df5c5d635ef0094063ed8cbfb4b7a294cbb7774e7299bc87400)
(br 119
(packet 9 7 15 0x369f763e0a9ee05e401df45313e1231f0141a93616732230d9dd726fad7e925e002b0dcd9203ce38cccad9cdb9c5a1c826ebb3b977a23671b8466b2f820354057d92264a62b096f890c89a8267ff5e8b773751070455f327b6c8cd0de94de1e296b073a534d0e65e607c9540863d1d949d818aa59f464aab0923b5b9aa8205a407148081c41700b579bd5f80e7327880117c5407fe3c9efbfd4f1f5a8cea11d266283bc0006b481fc797eca89fbb55bcac7de7c3544625a2425d6abe00b9294cb98e4504d94977016adce6e11d355f7f0c61c9db8efa481cb1e0479980a4322faea7f85b07ec8fbbba48fe3873cbe15e4fca3d186475a4ed62079c8b7fe5f407a1f9234a92468df3a45b7ed197774afe8d37fc805c8d45d5981307f80e0bcd55862a9fa64a270f8dfe40a9ff058139a68478d72200)
(packet 10 7 18 0x130d21c2ce35695958ea55960fc4dee2677340896593ad4c1023dd1083368a83af6238abcc9a5c4341eeb6221bc80464589eb9de89a209f0aef668f6936f1bea43929d40aac374b5b19a2e11d587efa4057bcc569a65b7170e2c25676e0004b14544a2aa4bf8faca71e82eb16d03fc6084ad50d5061965ad74eb3c74b1a34f9903e5f8e67b8be71c7cabce0322e3c2789fcfa9e165a9bbaa40d2f92f8db08897df2caa0c0d68724f1df55374a57539068aba4adc8764af2b182f6019c92e3a692508a246f58495dc0975adbbdc20448403f7c9aea94f179712a9beb8b632aa5a96287cad12546a855f86683d8b691a14e1032c8bfa4979b480870adedb203df2852966c087348ae6f6b128893bb953e0b22ee4c772ec0eabe8079efe1637a60c22647d6175f2bb5d1c01159b4d39d6f00a2edfe9bf8fb7c6cf8a0dd7ac8161747c8dafce24056e8d769da9b6f2acc9c40eb8f5765704a0711616cfafb2713fb72f1637f826bc515548b9fd86f1f0983967e45f326fa9536fdbff754dad84ae87e4de4609cc5226ecb58d1f5c9ddfc6cc0df0cf101f6e414083bda2abec48e7c86170b4ebee533ae92f197a3977786ab58c7c47bdd2b5c8f90e9e334f99bd026a1377d9a941e75c65e7fe2523bb7fe66dda99b6f1c20d243ee5031e58503ea4bf738960b19d978f6aab0cacdef7c4e924dd17fe385460d403b1a39dd4926c2af39c6c08bed380929ba1968876c9b079812aef55b74a07bd575ead3c8169604db4ed998e0fe58f2175511a2aead5938eab051f88fcc084c0acec78c9130fa4a22ae1c7fa0f73e1b8de5b857b9747321d8e07e41c931f1a038a61dbd71b5641eb8c068cd5d374a3e1a6dcef24aabe87d76d4992a166e435349a3aca31abf3ad3ac8ee0ed487fff80169816132a8b059c7dd434db6d28a8489fffc1b3db9984399e61879ea9ed8d6f203f2a78a08538aa9cf627c7e166a702f581e99efd3236bb84d62d63bb5d7a5a50fefe2e90f4a5b4513cfe5aba3537b30f105620313ebb30046b2c4a1e90483be920aca56491db7a81e2e74877852a725421494cbd77eb20fafece6cfc6f051cb2ba7f4f2a997601997b864dc353997e5d499002c3c96dd9478c3c352040cd025a6c12a882e617f8804ccbe11fce0e2678bc41cd985f787f0add13867a4da825d994f6a567ad7178ba4c778c9a4a620be100752a0abd37ba0dc165b200))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem closed : ClosedState 218 (redStart, blueStart) :=
(br 93
(br 135
(via 0x8000020500200000000000000000000000 0x200000000000000000000000001f011001000000000000000000000 ck0)
(br 130
(via 0x400020500200000000000000000000000 0x200000000000000000000800001f011001000000000000000000000 ck1)
(br 125
(via 0x20020500200000000000000000000000 0x200000000000000000000840001f011001000000000000000000000 ck2)
(via 0x20500200000000000000000000000 0x200000000000000000000842001f011001000000000000000000000 ck3))))
(br 90
(br 135
(via 0x8000020500040000000000000000000000 0x200000000000000000000000001f011201000000000000000000000 ck4)
(br 123
(via 0x8020500040000000000000000000000 0x200000000000000000000800001f011201000000000000000000000 ck5)
(br 129
(via 0x200020500040000000000000000000000 0x200000000000000000000800801f011201000000000000000000000 ck6)
(br 117
(via 0x220500040000000000000000000000 0x200000000000000000000820801f011201000000000000000000000 ck7)
(via 0x20500040000000000000000000000 0x200000000000000000000820821f011201000000000000000000000 ck8)))))
(br 87
(br 132
(via 0x1000020500008000000000000000000000 0x200000000000000000000000001f011241000000000000000000000 ck9)
(br 126
(via 0x40020500008000000000000000000000 0x200000000000000000000100001f011241000000000000000000000 ck10)
(via 0x20500008000000000000000000000 0x200000000000000000000104001f011241000000000000000000000 ck11)))
(br 117
(via 0x220500000000000000000000000000 0x200000000000000000000000001f011249000000000000000000000 ck12)
(via 0x20500000000000000000000000000 0x200000000000000000000000021f011249000000000000000000000 ck13)))))

end W315_R1H2R1H4R1H2R1H1R1H2R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 :=
  W315_R1H2R1H4R1H2R1H1R1H2R1H3.finish W315_R1H2R1H4R1H2R1H1R1H2R1H3.closed
