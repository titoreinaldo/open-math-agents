import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1
import Mathlib

/-!
# Green14.W_3_15.R1.H2.R1.H3.R1.H4.R1.H1.R2.H1.R1.H3

The specified positions form the initial state on 0 through 217. Each split considers both
colours. Propagation forces the missing cell of a red pair in a triple to be blue, and the
last uncoloured cell of an otherwise blue fifteen-term progression to be red. Every leaf
forces a colour clash. Thus a colouring with the stated pattern contains a progression.

The propagation checker is adapted from Michael Siebert
and contributors, retrieved via LTS Wiki. The case masks and search tree are specific to this step.
Source: https://github.com/lefttosolve2/open-math-agents/blob/443c8b169eebeb782e2deec5d9961ec4d8bfd028/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.lean
-/

namespace W315_R1H2R1H3R1H4R1H1R2H1R1H3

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
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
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
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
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
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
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
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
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
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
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
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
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
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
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
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3.lean (via LTS Wiki)
def reject0 (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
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
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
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

lemma via {s : Nat × Nat} (r b : Nat) (h : ClosedState 218 (r, b))
    (e : s = (r, b) := by decide +kernel) : ClosedState 218 s := by
  rw [e]
  exact h

def redStart : Nat := 0x6001008000000000000000000000000

set_option maxHeartbeats 4000000 in
lemma red_bits : ∀ x : Fin 218, Bit redStart x.val → x.val = 99 ∨ x.val = 108 ∨ x.val = 121 ∨ x.val = 122 := by
  dsimp only [Bit]
  decide +kernel

def blueStart : Nat := 0x2000000000000000000000001ffe002280000000000000000000000

set_option maxHeartbeats 4000000 in
lemma blue_bits : ∀ x : Fin 218, Bit blueStart x.val → x.val = 91 ∨ x.val = 93 ∨ x.val = 97 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 ∨ x.val = 115 ∨ x.val = 116 ∨ x.val = 117 ∨ x.val = 118 ∨ x.val = 119 ∨ x.val = 120 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem finish (hclosed : ClosedState 218 (redStart, blueStart)) : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H3 := by
  intro c h108 h121 h217 hmid hpattern
  rcases hpattern with ⟨h91, h93, h97, h99, h122⟩
  by_contra hn
  apply hclosed c hn
  · intro x hx hbx
    rcases red_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h
    · dsimp only at h
      subst x
      exact h99
    · dsimp only at h
      subst x
      exact h108
    · dsimp only at h
      subst x
      exact h121
    · dsimp only at h
      subst x
      exact h122
  · intro x hx hbx
    rcases blue_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · dsimp only at h
      subst x
      exact h91
    · dsimp only at h
      subst x
      exact h93
    · dsimp only at h
      subst x
      exact h97
    · dsimp only at h
      subst x
      exact hmid 109 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 110 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 111 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 112 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 113 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 114 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 115 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 116 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 117 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 118 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 119 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact hmid 120 (by decide) (by decide)
    · dsimp only at h
      subst x
      exact h217

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck0 : ClosedState 218 (0x6001008002000400000000000000000, 0x2000000000000000000000001ffe002280000000000000000000000) :=
(br 83
(packet 10 9 17 0x57c7ca745d0848192a1c55a7922e22e9d1e5f281262a583b8193118a20a3b509b49698a79939dc5892a408774e915339ec7ca2a8b2422582aac5f6628b1508c519c314ba10c9c3593a628fd40cce3ecc51f6673dc5d023e5172729ebec36913310f940b14ad10335a866a7f14f52d219a8c51ac7b12ef23ed5b1974f40931142d51ec971124b8972e89d25c8125de68e11635a844bac44b2b8ad2925d20462dfc4a9621aed6fb18a7dd8d5b0c5a58a14a9624e5353d8a5cd43c9620cb2cd74fafc3c568da274cb408ba40d170ec90cc4508e24ac54ce1e5169f206484e23452a1c5214b54b18a505218bc0cf22367f0eea48f327588d12548b13a459c44aa4eb107920a676289556d34f605198a74ad13aa14493d40d494847da268b12a81913629b62a25a45ac49d1157d899bed3a5d2aa98ab52eff0f2214ce4d433a04f62c4954ac424d37c9ac972588b8b18aa04972787915a58c54569622b4a18aa144a84ac5e2a4b92dfe22ccb1e46b4f8d12549d1b43592b391171523a466569715a1e5169f2fb5c448d544cfe174f93c8ff224851212f9e4a23ecd73fc69a14e225c6b0cf31688d11962f9b43690a82905344721e51335c8ec5d021248134440c3d26f90ee214d6475413e6261aca2214e298c558a1e46b9fe44a627110a3fce27d8712147fc7435a12d5988714c513211b44169e9c889886711cbe4369ae1fd124252d1133899c857ca053a690ff4b8659e4973fc3fcd62e9fc8b978ff3547cbee261ae3590a9710af92621ae81165b0a27152e840be4974299412e317f9f21ad313e4f2ad589a232cd552c36bfd2f0ff0d735389e4819aa9c902f94e92b4bcf945441b544fa5e40dfe108f9899c432a150510f9785f43e26c29754291103959034ae8eaf90905d3c8f7479390313c7b26e438b87cd8c416072b2c64ae8efb1125353554eb649d217d93548493bef262848b95c5c7e90382a42424629f74745e5737226416564151322644e5737a3895a1293c4d3d8bd3c96a2a3ed1525e2e224f24ac95c9c58c898b8d593be41e5f2fb908a1a5d7cfe2430526e82c247e88582a121e4f60724e3b0f6891fa2843db460ad71226a87c9e55a21442a44790f21d0f293338569e435c847c92ed110a81224ee4f1122b4d6344da22e42a04829a49a244c52e897142fd2126992ef90661a54f42c14568da3e4d64f08a62974961428a8a17ccb5059394f20b4922f2b08550d6c96c54285aa4260a213e450a26267f978a6a14b7935a5c0cafc54114d64492a89a43170ba48de4999518ba5e2332f5a5219a89aa853112f21262226426919644a063a94cb48aa4e4e52d1278da5b17273159e899cd64289bec89a423c865488851754210a4d5032ea8496c84a6b46561e41eb443294d5865a810baa1bcc15fe4141b4f2909a2215438d0f289067658a16a842b2c659e468a733d29268b1442a84429021ad42fb142688959cd3f1a1742f89e9d44d7e1ea5)
(br 69
(packet 8 8 14 0xa1568ad7c9549b9fea30ce528af3889510aa57f87f9b88a94a3fcbc8d8feff568714dd8a4ac9e9ff2121649962f90fea52562ba163fcbe1cdf22854a4bab48d8e21cd4a4bb4626770ba338a514a7f867408ff7925a7f85d52a2b2b5088a88787de48a9357c9c58a51c7f1f24ba2a25d152e8b13ac3c3d94aaf0a5a489517c8a8ec52942568be6633466a84ad3fbfcee1fc56a7c4f87f5692b170cd8da262369556bfc8efb12a2c4e6668cd3687ede47fc4c7ecac7d85d87921242fb7fab487b162a43c2bd46817ca0c41a5e4a891528832954612639cbc2562a7c9dce2204f615c9712f35142398cd1cd06814f8714c4286567320c998a3418a139c5c3895a4ae66335158ba7cbe4c49523ad112a569d45693a334a18a8d1204852754a2f22aa4852c5d2a4ba4dfed7)
(br 104
(packet 10 8 17 0x12d3e4529cc8712ecd0be4b4e60e6a543a24a099a69a54a3a6a59d123e65234c9690e898ed34474da3fd2a226ff25b0f23a49cc4fb449132630f4bbf42d9fe2a4e62629d6692f295291631da68ff42d2d47487a5dfa274a51e5123525643d9642d0946d0f669522a63a3fe7210694d35390cb8ba424b12b81a72ff1095859b352f91d09565c0c4aaa4968d71231313a659a6ff8e8312448190343a849506ce43f8e6414398a982bec2c95243d2d28c4cee2170f41596508d54a2850311349b3445df646cd71aeb13b9032c5434d25a44e6a4bc871969398ce4837c91d43d472568dbfc4de3a6d7e99c4a8d6334fe6b891334974252b23a3fb2e5e4cc819f717152a89a67dc6dfe35c65c3ca092952d1c958a69a7298da1e4852f21cd78ebfc4394a46d4d2951248cd4878fb4b50b9492f50e3a819c85f29ecd4e47fa72fb105269fe2f8b11b4a942c3fd9a58c3df6770f2891fe3fccd8787944b2c6a287172862c63b2b12e46d2ad71525892f3fe2e4d61e3912a1dd2e1cc97ac69a817e9ec899429c91b24f170d713528fd106f906ba5d2a1a4f941a053e28489134954e44992e204f6fd14245d057cc4e5ea30fe368ee122ff418b14a8d70da950daa15d43b93d909212193751937314fe4b496c74da0fe27c4ca3c2c7ea5a1dcff8ec3c9690f3fe3a6d43ce41b54222e6d4ad35121fc969dc4a889a4b5c3b9f623b0f859467311d369294e87395c0c99a9625439a84b649ca4c844a9433d1432d18b79828d349c50a4f2d2766b610fe484ee6b90b699f63143696e7a968914b66a04f44c3d371fed78ece47f8ee42df64de3a5260a4a6123fc773ec9bc75054241dd0394a12246720dba90520a7f14265cbe5b4d529744a5f645c911023f4accb979177f89790c4d1b421a74699213bbfc44dfe934b887a0484b144f92e145029d448949b445dae4b50b13f292fa746b90b3989d2fac4a299a35c9f5187b44cf228d3d0af1335c6ba724b4e889b2d23351ae48a4df271)
(br 132
(packet 9 8 13 0x334ad18a939fc5298aaf1058c8a1a095b9b84bd6e6b2f19a398919a8713685190ea11269ab151222f297c82b68249a6a49e2f312531595a0c0da717c9295052b3e62a5052b668a115c4b9ac7c97c7ca0d5a19a7ca8419a757ca2a7162c4c95881bf9199982b52f1946e6e225054a9354151915a4d58b371024a55a58a549e1e49acbc96942d32370524e2c62ea386749a0c95578a0a550549ca1a624b6b735106f92527ca6a15ba3ca683172f89722b411223f4bb35142814fb5c35922294ba5199a2952b8a890a0c7cc4c4ba7c528a54b9230f5689a8ad7ca847ca2a716292b2633507b254af4f2a64166a40a7dae52482a3694d6c95a4f1522a50858ab4a13f95387d1c989f26295a534d5938a118af9668d535d2f3518a4d4ad50a9452fb0f96a8833566217c668cd9bbec7c8e649a0c7cc4c4be6e12193a95157d9158997444d5e97a8d42143130bab122644c7252c3c508f92454789cbc41a7d5a13ead12e2246b2793e27c77371425692b46c7b113175797c8d8b18b851c5cbe4fa0dae37)
(packet 10 9 16 0x484508e654a2424e3650513033f462926f90c53d96249cc54a52d9e9194a6967ecac549272154a49df23fcfd3e452a4f2d569192ea2b54b2d62c4c17ca9315064650f27d2a0ae891621a97c529f29093ea925c336be9392152cc48994a1c50ec596871254a195c970e243bfc9f3c8fd335214a4335023e4e2c514a336d6ad9f2334bf3157b2c2951d988a1142b1a0a962943887143b144494a9526a96abe5e22466cd53e15e224495499a8119a717e87125aa510652a82af14a5f7c8cd4d53d14b5129b3112b4c65a2b5fa4cd2d8ad04958cba58a57ec65fed72528290f46c39aeeaf8a91526e82c845162aa7a6f29ad90b242cd35c28a42a1095669b43f90b534ad879ec314ad3890544d42f919a6ba4217d5f139629430f7c92e4b1174b85128c792869a5d9a9134548ac5c38b14456dea10b18d91726ecb9892e4651520c58a6aad22621cbea11c88a95ab12e9fc2734d8c8a14666a8a95152458e7b3522ea198c3e8e35c99aa24e682890ad256364d4c58ca0b4d10f2c67a908a92c454ccdae5044d64e99ca543311213155e31490a844892745d42afa09134a4a158858d254d8dc55fe2441b4ee2b4fe21c8957a854a1fe7b25c989f241a447fa421fc751ff2d8a929243174b5f2b10aa2c52a485313e512a912d448854b531288771e496a9a7ea550248a94a0883488891f2cd2555228222ef940abc253158bbfd620f25186b4aa049152b5c899138b8f96693d1f3138a91522acdaf8cd14b379588144ca241496ca4a7ce4892a240be4958cd7cc54e2c526e958a345562829174ad210ff589279ecc453e6af9948a32a493aa71510a5493d9abe62648513254578b28712a2b2421ae264ac54488da5d0fe8da154aa12423f61e224f93fcaa29489a56909f252a5c7ca27279689127c899fc528a52c5278ba1636ad228b11625f1055499b3513a58935938b1158e6ff14a4c47b3e5629089ad1c5897e9e5793d4d52144c3d8da6b7f9dc1cc79528ff1e45d1531328a24579fe17c82a7c99bfd06294a32a45144b5c398d61f2cd4150651e261cc9d1e44b60a66a0c4d3d84d23715226892e84d4285d15e831068125a24e96d062acd28b14908730e6a3588775290519ca37c85d1b47ca66399dc44a7c8ba8eb641466a04ff09d669dc669052f93ed51f24fa147c8f94087319c9c8ce6b7fa8d0645c528b13a8cd54c3c1cc5e9f9b8398732f9ac49e431522e57be626a126a48562af8f90bb131c95f5286b4ac8aa8b211339089789cd5fe1cc99bfc7fa8ca14fab46efb)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck1 : ClosedState 218 (0x6001008010000400000000000000000, 0x2000000000000000000000001ffe002282000000000000000000000) :=
(br 101
(packet 10 9 17 0x7ad12148a9fa294493f4c23f51d68aa4418c23454a1f4529ccf6950fd216625848552a74398a9216a514a5b152011fa1fe3d529473fd223512231a0cfa534711f4998968f09a978fa1b0ba475524aa0cc2af24e9693b90921c3933ad92a979157f87917cae2623d1ff1519c989fa93a067907752a147eaa4328fa52d2f25e93c5f1e4b52745d4a1b07a52b44f611d45d3119c6aaf1029115e7920e19e8e204f24c54a68cf4c6a70e653dfe0e6f92b90b29aa949c97c747f907173083d07b3d0e2730aa913e8a506a0ee35489f4712554e9322a3fcf64989d2b8a55787520e3a9cea21ec68a943d94afd4aa2c3e8ae4193a4889115225c1c7e9222a521309ed0225287894aa6420fc9d17d6c5485d8a8a9899fc3892783a55fe42c611cc87065218e6455ae7712999a1642c7d438ee95529172c27ec548aa5af9227291063088ad25292e4f69521e10e68cc62e89a743593fa39151fcf64e9747ea5a3993a57896be49689dd96430f25b130857c9fb15c38fd0ca16cfa730923eabd2a1f4af15e612148ba75aea51522bd0b0c34d2154a227211fcd77ca051e1543fc1c4abfc152ff9687f45d133c8fc2f90a57252998af3fe2a10aa89532115f27282938ae1b2561e214a91feaf0959390e2e7b0c2489522051e455073f98d4e41c7ec5489a7a3a8ff1d47f9ccf62bc89de54a21e7b252a57ea5516fb24e4191d87949a383ec3c8b2bc458853392a4e94d10aa754e3c95a3a2a4a715f2b9094147457a3aa793bfc6892d9bb1e22c54a5693b446ba0dfe1a27335cfe5453314e2f87a4e0e3eca4ae45c917610f24be66818d1a891343d1da48930f2499170790a143467a9691d4b6934d528408f2459ae8540c248fb14aa47dac2252d142a941fe0e41c838ea2629e1e29d524cd0f85a4df3051fa7d9168188f0e24aa9c9dbec87a2f1e12a40daea72868b21ea4bee8e4bca71fa87a2d2623c950ff2114e7d92c3b8732151653bfc489ae9322e909212592129dfe5f988ad15a850befd0ff8b9147e8e6938471dc874a8af0f6a91cc851851efb0ca0c279568811e467968797e87b2b50aa71fa1ecfd309333f50a2b4fd21e7ea16e68b5290f21eaf25e95a9252573a0a668b095478ffa7a6687a9ca094d22d2d25b4725296bfc57a5b85a493b24f4190bee2b19)
(br 73
(packet 10 9 20 0x11307b6b89e1c5fea725a99a121c626116858e9333450944c4de6689d6cba8716890799c2c578d18994e8bc78b9524d144dff051ae4554a344cd478fa184cd172255fe714588f51a84458f25787b12aa5116af7e8a5429133fc1ed4e8f5c86518c832669588ad05fe3fcedaf19067528fa19c9e2951e22d2757915424951f4429fc83a16af6b8a523c2591e7f50b24424e22130f2bd174187b2bc8ea4e1f61f3b23a5cc4d1e424c911ea511ed1958d1296426a24b296af0793d95f2745c0ca7b529174bbfc418ff0a94152f7fc3cf75b12e879fe2b72f3fe563fcaf1f30f45c4d4e56ca734431c54a50eebed2c53a5c217173390a7f14e42d1d7cabc456322163a4b51982bfdaf7b116a495b2864268855b68b90a22e451478f6833442888a5491d285a235a68a5116b90a532a9c92484292c9b689543e9b1512e5c8d74ad144de42cd17244d2b41e422bd2b0911e29e1e43dff1727a6b97226f2166b44e2294b9172592a4d17e8d11421554f6d1274bca1878d1829052bed65d53164cf41423ca9d09649098c8a787845164d12845188a5087968a9c284b2114fa830b24b89141927464f6b91ad34324cd30857ae50614a43cce7b1e54e491722e4b2549a2fd0dd944a8854187d34503207374fcb633453aa4f64b49505d130ce8335cfe146a72073719307279074543f607197f907206a714e4f0852b9ff13878ff35c8310a7f1726b96c8191540e321dc952122f1c45297285878b93fc9e6b0fe5c90522e153317fc3d4e7bad852bf47110a49e2629452ae61e4b4818c9e47c86b2884789535a9cf6552be963fc51d2ca59dc428ef0714a3d8f98795ea74591523252c148a99a579c46894a8aa1453946428d73db246ba7e4b5052854aff95883061418ee8f28c53a6f1913c8990622c8350c3c4e94a1f4850f27b829fa3f62a4552759e0e257091fa4091ea10ce428f68390341d42d13f8a721293a66d7578a511e7d24e84ae50387d7c8aa0eada56454f95f46bb26961a2b91f31335cb640c8dbe66f2f10622cfe3f55b4c4a12968b8c93724ea710623e1ea1b5898be44a9fa3e90a0cea735e9a425154b4857c83eabc4f22a9593170d88b27e41b445488534572a723247917578d11fc8ed721eb691d43d6f49e9a0b245abcb924e81d34e20cab93250b072da43d6f0f4849a32da687b23c3fa843ca9dfa3450aa51276886750887b342064e6babce21c4c942be40b4f122388af0ee328793ea94b6a0649e131525c8995e4ae2e3fd4e29c9510aa547ae45792d0f34125a5292f331027fa9e76d78c9071ae5b57c6b94b190713099b370716b8f9106d14ea3c2c9218386152bfd42294772747f8ff53ebe12a18490c9e0e7c9f6f21061d9ec3d9e48547942a72124b8771ad0b3349715b5394f8bc669a4863ab9879744283b116a550887a94975c8529fe879f28b1f485a561c516b90fed13b91541c338e2f920e0fc3952a54848ee372e449df2255294860e1e50a10c309fa9550b451e0d17f95e710fa3896c1951d4791d3fcdc4a8767b25dae73)
(br 69
(packet 9 9 18 0x851fa4de164bcfc12f09398ff2f0e64bbfc879927c885528733fe3a3e4ae3fd2e454fe43c9510f8ea12a521e3fbe439a5cee53d0f1098ad1439cac7c8734ba1e571fa879fe3fc74bf131fe2159218e6e28d212544a8fd8bcae2a7ca0c979417f8a587c1c4c5fea0ae214b5313f506629484d20e32ff4a89123289a943fe0e3d984fefb0ff3f59a534c98a87dc4c8326e4854a61568fd21e7fa14518ff1850a2bce252a6f3114a4c64217c96c4e1e95c541887130a6ecf8c93729e2b90f29485be4ef1310f8992b9bc1e5e4b4c914a6b0be419f4418be3fe0e42c4917d4a7319e238d661096158fd308e6217071fa775285f43d9e6721e579052f8ff8399e714aa848a8b2a18574190f898cf16df625c20e26a10befb25819c38b3e32a10711ccbe974085f1ac7d91d8799f190b65094f2c87343d154acd72f5291341c569fa1ad2e95292a09175292e45d217d89795c65feb910a43df23fd2e43c8525e0e294cd25c52c1cee33c3119e98bf471236908cf2a8e27e98438a5d2a4847b1fe7ea8452931475fa613f88110a4bc168ad112115d9e1154a4c499a1ea55692145ce21e487bfc3c8c6af0fa712668795aa5b78fb242ff0ba52e5f2b1ff458a8ff1c467dcd2e4c4a1266898ba7fcbd0f14a2947b45d02a4d3d0a19c2154a4ba2a810a59795e7fa547d89721682849071725696972d17e931262ff43c95a6e87cbc7f93782d143586b9799e14acfb9a5ea2a7)
(br 65
(packet 9 9 15 0x670faa90b6730591d86e3306217da2195527b1ae1645f4e90a3f8631840c2ad3e86154c544e9ec6210ce64b10943c963ed9e40cd73d8733087b07239ab4fa2b443214288ca57e0e9d0be17d3a6313a4a942cfb59743ea043e92a1cc7d3e495568cf1ae84be44290e3750b24678e24785f1fa38c24a0a0a64b3e5610f138d8773241ccba1fd27b7d7c3fbfc7fa1c16cee38b3df641489a0e372331719e0e25d1edfe33d1740bed7246440bed4723282a967d9fdaeaf03e2599e15ccf408cf7f91522aff204206123fcfacf8c88f10ecf8184f42422afb7f95c649fe1644b2b97c870ff2785f3fcae7b6b86140cfb0c21247143917524f92fb248ca5a3991922a7da4bfd5a1f6570becf11e23c7b1cd9e8168a8c1aee25487190913848fb1fc56a447dabc9e8c9a4a42ff1230f2185d1847fa8c15b2d7f88587a4442ae47d9921425d7fabe0e244d71f6af15f7720e49e2a89b244887dc55521ac6596a04548ad4c5226b85d152612be360fed77dd1df244c33a1281c1c3e8767d8a22443ed160eff2b8471315799c2e9fc548ff070fe568ad7c8d721f030fe49e1e89a331515f072e944c612c3b21e8b85c3e8dc1255ea908e3f5fe4c47f9443eaa55e670ba6b8ff46c7c99d5ea30926ba14f64b433c6496b247ccc4328f95690afb1157d84f1ed0ab9067184f61ec917dabc7f9033fc318ae6b1fefb2e88c8866b3387b0f6fb5783391c7c88e7b519f59ea7)
(packet 10 9 17 0x12119e7120a7f29a1952aa90cd38a1e9d204308591849d2f80f4e6879752aa5102818e63e86520461528d11c53ad71ae2fa0612ce65288ba942f94b0f309921843097cfa1f6611927d9feda4aab4535a2528fb3c8fb27e839f6d14eae43b84f6b8d73087fc85f61ae73389170c30927e12c8184b5c399c51e294771fed74a8ff3ecd70d740a5440a3c3b873409c5a2484279fe5b2325127e7fc5c409337d8fb2d83ca04a568a3c5291e6b21650da2775ca5c3fd215682acc52a3fd4940d2725e9585f93d7c4a8553f42f9248196d2d9240d270c24ad360a51ca522a328c23b14432cb4528ba1752a1855aff7d882b446498c18a36d723294862a51928294a9086240c9c529a2134a2339844088147a0e205ae52c0cf221f0521e4a5f72128e7da1ef91057c8f92e8557d9dc3f5917d88abedae464adc3cf90ca3b8b94ac8c92c3d2e9acd733a050a1ad090f212cca358d71e4baa521e9590f4c46b7fc5c7f9a24ac7dbfe2eb94b8c922b0f3f552a707f7d90b4e90b3ec93a44fa1dc7d20a989ae3319245e4ec3a3249ca9242cf8385f19ca90be64d2c389843254745e9f31adc3c30854924ca388389847f2564f6524b50740894c56434b0fe258ae3b903272ebed4e41c8a91efb11e288963c8cea75cabc6b8959cc6616c7d2199e29c851cc99b3e6e23c95b5c3ca9d2e17c7329e9fd6c278b2a4b5ca8a6e4b51535e922848aa168f9f82d9e473578732bbe435d1e977d85f44c2f8e6d70e224f2d455137cc2435e2e613ec22af94247e318fb2129799843bec3c85f8b9855a8f107578657c95244d294c4f93c92d22e5786b278fb1ac318f32d2ebe48b85f6b95e45cfb25a5d7c914e2a722e17cd64285c5279ec548494f2d216938e7317c86b1d48aa32439f2610572bce217d0efb2ca85920d647be493b3c7cdac710716792740cf719232fb20e8d8f622e5723df6af26e2783f8aa0e4550507b2d679370cf8c9f4ce4ba441c6267d8970967d4794ed12124260a0aa35a3caf7d847becc983871192a58fb57a9cf64bb5c539f62a86b3e87d9388f11e484e3156692b0fd0b40c5791b44d1942d0333a3c6a0e27d29c8f67a85021845910a5f0811e8ba7d1054647a1ac30c64ba3ec3ecfa3b17c689026b47b5c3991909317308fd454478f32d848870c64cd0930a3cd73e92b35d137dab54a25ec912f13232fb1132fa847d93325e920be5b0f6fb4ccfa3ec8150b5c2e8be98883c84838c44b62a1f59e810f6a90ae1c42f9ec3f968acd6102d72d6508e2671991941c317d854a445f4ba9dfea3)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck2 : ClosedState 218 (0x6001008000000400000000000000000, 0x2000000000000000000000001ffe002292000000000000000000000) :=
(br 84
(packet 10 9 17 0x19a4b95e812444894d33662254b2b3642612424bd21308730c2958c8479bd2e1b49092acd57c5c1278bb34c24b4969133f4087f3f440a248cc14954bbec5192ec88af14681ccc4a922146430f20e2bc7fa8e6241e42d33090b3fc699121cd466122e3093f7c8a34ba45f6ad08f9b8ff838f94492121707106893788741d2b20eaf22644a8e2e43cf934c7f86f7ca8df6a11fe28cfd20e36a543fe0ead30883196ff0ff83986423fcfb32c1a89ef9197070a7cb5f23e521839950245cf92267dc1c7fa5f3122e89893828898c26f51893214fb83a848790f699078989751ab522284839318d93c9557a9c1a8d10c3394787da1e611bd5a1028925d720d44099c30ab4fa3fc8117268a4ce64647d21e7d9442e5028f21441c8f5c9a2930d244a2a7fb4c9e2e453b5c7320e2e4e66714ed511e689272366b5393c3e8ff8c8f90d17fc861ecb1a24ad4ed397825a895690aff11f2f439070e697224218fb7fc84408817c835a051222afb4bb5c4b8933ee0ed1518d10de3eb2c4797241d2d34506a1115308ff1bc909028f8b8813e9215c8b920d423fc8325da30f668833ec7d946658398d230a3ca70da239aca3498a128c95b2c5394629d972f10b2910b1d7fc1c5ca5c408a7498553ebe60a9f10314429ed34093459308909f2d310a698ca81378fd0843f4c2810c6511f697a7c8992119da6934482892efb3b833984973e881484611a61b89d4fbec578b2205f630c146635499a2f4d1f6fd1f63e8fb9ca0a6ac852a5ad0b44c3d91f3b2743d91f351474ed2a4ce421fc6d4b4438da1d1f40e48f5465a35948cb1973b2d72d11e89c3e3b390da32c9594894a5436c2e3632c7d8e91712fa889ca54cb9dc2e5a4ed1d1359bd460b4d1a6a486b658ee85688631847db44409a28f0d62049a89102475a2184d120ea30dea8a1d1e16c8da8c6b44b4c475a69b88951a4c4e89723c47d3da6cb0a37e8932762168a55ae2548746c8992afb10343c744289394c149c9051a50b2112e368852c30f8b8d31a51341482a7c977da0572a514646c51ca451a7256cc498c9df64b5318b94e1394ac2c7d22a858a335c5ca73ee0e25a329132ab5451ab5f245c8f41c7307a8b8facd1a84b34c83334af031bed9a2bcb28f214da334a31f41acd5498ff08e419bd46a11a64a5aa3ec6b14293899070d53292e6f51a9d224cd173ec99a7f391f719226538af9cc1c9abe47e8d66d1aa36897268fa3e5151b5426ba44c23f48392e4d20e3d9f6ff0ce4ba3c229f229d2ed720e39a847cab641daa4786f3d8fd0ad2622f0722af925c7b0ce4b84d6ba3d4628d432f2328a8697e8af22a479ab073e447a5c9a3e4fa1f4a350c4c3288dbed178a8931068f368a16bb3502c9)
(br 92
(packet 10 9 18 0x1fe8b21e6724c5f0de2d916831162f8d44299a335064bbec3d8d320acd3788ca4c334f6fb1f646526515193c885829199a9bce21ed090b2932882ec1d0b68a3ca593987893126972148799cf643cff4590f53cb5a6aa5c9da634cfd12f20b2b339ec2fa12458930da7b25e678c8671267169d3c544e25064217c8b82a6e1267169d96aa3fc9397c8b296adc3c8a8ba119214264e87b4ef24e55b20640c33d56333b0d252d5b416f2832664e53b4ce1e10a9ccee5e2ab2f2b705a79ec8e1748120c6724c368f241507909a23b12e419212049d20c97829ed1e3f50f1ff052568ca2a3fc7fcae0e4d61e3fc77211094e90f51cce7ec4df6a721624c8b44c97a1613a7783b4cb225519a190521e50ce34b0f23fe0a7b22a8b0f64a4ba44d051c52137a6a2444f19a90a0cbe9d1fe82a268790f454f61e516a719a20c19489419bd0245a55f6af02ea54de2743d24315242cd13a44c7a66974379c5f63ecb62746690a674789395f0526a2162682bec81863368e210d1e43cce1b50a6b5388724216d0efb25e7d93a8f0ce97840cda42cd428a04d6a7698cd1092c9ac668a0c845984a752621c950d643849ca52b3912acd0d6438874662a48493669c48aa728545a848e8e20aa3dbec97a9d2220c35a269726a3c9c494c868610f454d6d3282979ec8aae24cd1343c87c666afb28ab468889378509bd5e284fb286212d17db3ce62854321e37b34da2370f01cb3d3a3989d20ecf0cf4ecde53211022860f05388750df0721e669b43ec66c1cba10cde73478710e2af5687313aa2bed1912f3992f350de4ec149fa2a828cd838ff1ff155399c8383190ab5161bcd14e481a929ccbc4b99a93a3afd2724ed2e344ad1a240a069cc76b656e0f2127a668cd289218ec5494a2a49ca088b8ba5c4ba4f070dea0c5642fb097379164ae2a3fc7fced4145643191277f845a052f05658814bc954f4a1aaa858978bc249c99b21071484f23f52e29d9f3520e1fb17b88792067a176431d11642c95838a723c47c762aa125644a2a1facf4551e0de95a5d15658ff28499b3c2867341908cb2852b1914e3446729c3594e4893b272be56458a7256c542c488e21e5a253c9e0e1744e9166b0f3074bc15269f26a27628885499164a8cb43c2c8194f1b12a22e26fb94881a3ca71fe459ad3d2068590b47a1c53a96398698f42108f3d8e68911622c8e519cc3e3a22c2ea92848934b8f42ca6a9ea9285828790cf091a633ce434d2f150ce25c79658d44bcd64588b11b879f6a73d8fb0be7da5c35a2d9612a9747bf43c8da6986b32d1e1ad163ec9722c79a184f14e798ba150241c3ca9ccb10747a8650cf6658a70d5169d45447a0a15594db5f619c339ec8b53ce44e48f7d87d94e9d82dd445e3aad06f3ee52127611dc391e9054289e8f41ea7a8534912d10fb29e7229e2a1ac3c86b45a9c8f1f7431f71742a06421cc90bec4bc6742a9c538453585114efd1262a1ace60de45e266b29c368931942a2c908de45a4d42a5)
(br 86
(br 100
(packet 8 7 12 0xf7031161ec9e9712e35d0a9692da9a8c35c627ce4422a32424f21f65a5d08a7c8972e25c68a453e4ba4b5351aa593e4f23e47924d844572a3e88bd45557c9171f48a22c3d93c3ea96a70a7968cf54d0aa33ccc48b9f61e4de09e454b90e3544bca4795389716c5f4588b1167b24e972da1ec8b258d2a711667c4ec29514620c968e2a31fe4e49d0a8181acaa6f0de38bec3892f8982395d0a8b14a1c5f6d31161beea3ec42a2d0f852c90317d1349c3d2aaa1851a0e8289c5422c83a09419790720eeb2d0a5c6d4620e864b61628e4f317c8759aa84448a31ac7b1f4448de978af1f627752c90f56ccf29a466ea7eca483a2e7ea2715a4844c5c7d85fa4a12799a8591fa8cd2535388cf1c451915839ac8da2e22d4a33c8b8c914528a542cd54261)
(br 79
(packet 9 10 16 0x4b42fa770f22a7c99efb19eaf11e15ca719e8aca5f6d30fa308872d92740c4396cf218c69d155ecb20e69a2d1b21e7c9173f91646d031431722efbaf8f98e8974fc4599f0f45c6999703a190325c87b3e33351121cc890d65f8b90725daa22c5d10a6912e7d22a2babce2112611166b509bc4b8fb98881cd4971ab314563226628656af2627d93187b2e4e13c40cf2cb69bfc9a850c54fe22c8f14e3cbeda608616e06792142d9193fcd6610f29690b352065791640c872d8c596a510b6b9f6388fb909430e68f3ec7d9c447c84b6224a50de1e54a43a5c7f090a944b9a4c22bce25b6591525299b3c579fe5f2823a8fe890de679a506951fa9993152a2a12e8a9c65a4dc38a1d42454ff0e250b5e0e1ff152154e29426cd416e3685a127914a39a541bcf242ccf1e47d9b85299e734aa3c8a8a545a9da62249712e711a62169216cbc9162d8c64212b1521434d5e474632130a9422d0e6b8a793853b4e061c48742cd444a060e445c3d4e34e9eff65cbc698f97d88323e6a3e47d3c92b0fa39a3d4a3ec7da0e837f8d54d444bfc81a128da1646cb7a773595a3c98b5c3c8fa379fe4553526b211aaff44937254aac854afb22a1f6ff0be7da42a53e8553fdaad3308d70d26f0d6ff0ff6b97ccf2324192d22e977dcd46b86f22a897dbe4e2a3)
(br 82
(packet 9 8 15 0xa70fa53b2ca30d23e8fe454595787b5388f34d4689212538cb28ca73485194ea1a6a3d1965384f2dcb5f27912b3c8731e55e26a8198c972154e23c9a87d4795efb1493c912a7698ff1cc85465160ec87a5a8198c850d6970e6af0737d92e8712e3983ea5cd61f69712135a9cf2d324246d1710aa7978a7215ae8b989447e9a625c8b2ca923566a32c5950d0f2534b1167dcd4f24253305b4bb2c8789a8b266cf10f42487b2c7ad520f174a90b5d44cc6ba48be7d15e6b9157dc5d4629d0928650d5e8394349c5984bec53a6642cd48ca065c451a0f8d1eb5445a2e29c5d69c7642611f2164511fcaf29c8b968cb3ec7d9fc7d872af0d23fd0f23287944d669a9c7a1ac2f9e48b90b8c835b2df7794392d4546b90b6583a9aabc84a9c096593590945c83a2e84cb4f697117659175786353b270f10f2121d25c96a2cd6212970f2af2cb4e5e3fc9734c3790926933425a70726efb5191942487b145866afb26a5458b2b89a44288ba7d8876b8871490735cbe3f5152bc42cd457c84428de1ad093bcbc53cc27f8985f1f63f90a1fcbe8f2bda6a1)
(packet 10 8 17 0x285311467b2242e85d489312c874ad9125d48cd16620733138a546989738919286832114e2eb31019bccb522175270e73148542f90951ce4e284309e447a1e3894321262164be38a560e44ca3206710e6a17c87d9cc39b2c98a1f210cb7ca44908be439c52e1e42c984a1448950e2973e48da0625c4ab4e8b6d151839f222e168d87cbec44a854628450a26272d1063e62625c8930845c4ce3092f2a48d329c7a4a68a43c50a2f4b969454a50311f0943c5046f358a71451f2d4b845d0d377cc84bb6b0698be972252a224f223c87cc64221ca70f6950797ca24e20be898fb3c8791a88b2abe43d96522225421ec7d96498a6ef920649df3211a640d9632df32f12249e8249d4290c4c9623d490e211f2da487d21f3f90a5c2ca24659094de42a588dbed090cb97cb6daf92e84a9ec658fb23cf249e26f91cd1ca88fb545464a90b15138d2e7e908952132104f1c4694a90f9097e6222c37a3ca7236b0a6229ce2fb073898e21fca37d916a17c8611c4a11424a9bd1226281c84fb43c3e48f12e438d216263218491642481c85a64fdf74512221d165391e11f0b466964fd0f2824de12f990cb52f350975a66a44c89d06921a63ee4f1b1968b8959ac3e622547da5c4acc49a8a381d0498a86324ac538d33115b53a5c3f897a5eb61766625cd396c1e42ff12223e5a4b890c2496a9da641c8744ca5a274f7d884cb496a6653c8493871848a744c96c26432912a2851351c2daa244af2168994ea37c8d312d90c2449e331312a12a838ca1225626fb2062d9f605990c24fb1f70f6992d2544b61253c84f6d511e44df643cfb3dbe68e23c51a5a1851e2bd2d50c24388712f91ea72164661e2bca8cb5192330f419a62163da3ce64650f2549fc8490b4d2efb9a92d0ee4a8fb43abc4de66a30f24a8956ab4c7d94e28c6b3087b0f6a728ce215e69bed424b48f29efb11e3eca7a5b4c96a128190b69a8cf234c7d946af146714acd4254f25782f9e495538fb34cb62bc2fa550623ca70fefb0b67dd3e27471c839c844c4d628c69abcb39528a1ac95909a4538874b9c442d467da1e3ee269115e42d0351a8453889a44612424acad5e4c49594f2115f750831cd2b6f1c453a45a648471244f63b0fe4554625c8722a8386353a8c4fdf71348cb42c8a73ee260c67ca9d131a685dad461151514647388819f2a3509f4de284a714e27a8c5792e0f28ea8e0e5b487abc7d539ec4852d8c915699134b9453f527262909134bcb4a5a270f539ac8792d8987f908379852a4cc87398f61e5151f44855e835390f45443c84d34bbedfecf))))
(br 87
(packet 10 10 19 0x12f1294c60e95a130b2571b0ee5050b83845871499b5f241d2742489c6cfe29283cb47b0507189a6222e0e1f48120d2624ef924e4f509839754f0f0a7499461b663190ee41513418778487b0f70710651a444c5063e5213d9c54e4a53165a74950839b52acd2328590b4790f53841c6c45c3c419135187f4b516a77c92143c4a9cc3f8ee82b346687fa1a0c95a16d383a840ce73658a70d5753f4673c851be44ac3c53a2ad307365944399e64229d092362567a3e672fb12a3cc3c7d93543d2a21f1d9ce9421c8bb2d2a6d08732d2a475191fe8cc6d0f1194ace41b7521f1510b5f4f9ba88f314da4e4878786d8cb54a1a321f60a4a487a0b1d9c8d30b3391a68989e17596f91395393987c762b21308f9274651b4308613299c511243794e790be69905266d36b8d523d4e4f1f61f46a9dd9609230a16fb04d379f4e69522e4cd2aa34086d21c43a2c3cb2c3c85d658d71b4968db051e5164145d49a9d221dc1cdf64306f6b9848e9f6308fa3ba9c3f90e959133fd0f5385f3991930b5420e7326ad70fe84a668f4a90e53b4d42a51fe2188922e6638882916838389516c8b0de2f9214145e21ce2837d88326a5f10b46d2745df242517a89c43e94a9113f17a1c3fce24188119cfe8cc148c9fe6687f8287529452c15f72b14a458612950522cbf076288117c9129449a24829a6a112646d9a8308e2f94a9505d62a62274a540922a30578292a4d449b4c51a5b2f12624f0b7ca0f0562851a4c834e9c5ae1e48722e9518c21a2c38919459413e51d2b7174bd0e0fa8124e439c60ac50ba21cb69d0de1bd2a1bd3126a9eccc9541883318ff20c9d82b35969f1098987a0ce7d27c309fe1f4ba6f4a8ff668ff21c5d1192ec24b61ff13464218be2a8c220492951131450241cdecd0de7fa1c7ca525be2644d152272922b214a91343e325d0ea4f92b43e32717d83b8ce4ce0e87a5433a1c9790e5b216636983aa562f8de4be13130de7fc1c83c2d462548c9743fcfcff1fe858831c62a20d9a771061dc5f0be909652a48487254e2fb1061f72b50d2b0745890a8469906a31229312b7fa1e41c7f9bc898cd42fb10628c777fa1e43e5e3fd2a1dc3c9754a8b0e23c883867051e5f67b53b3c45902449334b41fa3c5e236fb4b42fc5cae2044ae128f0f67d1f2369125264e949e48b88947a8c3087b18469a0e793e8ec3da12834994a0f68b126459e48348895984fb0fb2bb5ccf1f6505510e72b35c83beeb60defb9c90b212d70e63e4b2fbb697c2d8f937a121bd358c90b479193f43b19c85a3df71319e22efb1127f99e45df775518871ff1510928e567db3e264545f224a36b847c54fe831aa518cd146fb146d7388ff33cd70be3fb35061754f43c96a571989a2c4785f0e28f20d4623c8343b4d420cc1c4613ec1c2ba9687a2cd322e2062a22e6f2f87645c238ce35517378765f2263646d1723c7120c22a0e7c883cccce6f7d89791cfb1f63edf267a047c99e834588399c95a5e4b64ed711696cc4f6a31fe4987cc9cff33c3e62ea37d9171f2571549792f7ca8d17131265186f0df4b7d90f41c38c9cf64584d224458f671309e54ec9)
(packet 9 10 14 0xf64732c4799632e1e35232a49a23465227468c3df24b5030c315467233922e8a891285312969ba1f1d9c8819969111e691acf4a5a6a8e88b878229ac6d21e8b1ecc243c6f34c3e515979ae8b509743d8616587b184489423b0c223d420d9c9031223d1a90f18c40a3ccb0c27b21e268c28b19831a3c48a4c9e1dc6b22c1e8da610a20626d18516a12ec1449996184f640c3dd846a32c81a04922e9e43e8f21b4610fbbca44491e45d6586b1a25d0c65f43d17131163e55120f2d7d8f90d398c9d2d878fb1030f8d91726335196ff0c30908f3fd0243d226d103072364c4cb8783d50be49394a8392726b0987942186325d9790f25a45a0445902a11430710fa0845a9542f98986d1fe9ea5249d2995c1c2863646cd3938934e461348faf98288baf29886f50be47c9ed46d50719693a0c28f81838a74d2294529b5261f506185160da1b5229320d424b493c5c96c54a29176ba2c36a0df622c45a84528fe7d10a1d87d10d16690da1c4529b65a15d3a1c4529b45299d264586d24e7fa2acb22e3222c368a245a45426b9784ea048199632e1ed31223ea4c368ba1b4c28b26a295f68788117c93cd49d0bf4d8d89d8ebe4a9a561229393c1e0a9f)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck3 : ClosedState 218 (0x400006001008002000000000000000000000, 0x2000000000000000000000001ffe002280000400000000000000000) :=
(br 83
(packet 10 10 16 0x1332cf2753493bfc96ac453d53979533544894220b064f05126448a12c445cbdab132aa3395b031aa3fd5a3d8a0d24d1112268832255a1a53b5525e9089f24caaa97211060aa1608811030521e1060a5d08182c941be0a13c651126987a14348a182b55662934f4ad1b1fead8a8a121e8198244a146a95a43cc113782a269d408a0b04d52b6937d1225892f2dea0a1e8bc0ca8a2f2742927182814ebfc4ea5e5a56560a6252e5a9994f81cd632550d740a26204a142889568898e649d3ac1285aa2ccd1589252533724eb308b4a542d72a2ada2a2b92d7f8d526aa59788dcbd671310ab1158c10de236d793a946095a35e4e6b0d268ac458836a854a3565f1323bf4a78d52937789a2a16f9c8d12b693137e86ad6c772f30124a496fafd8c86a9cc89aaaa50e62e9ab794652b8289ac0d150964d6be89a56fd166c495a5a54f1432f9a87325f4f7c8b325f13162a5cadfb2d1425992f5f5fa52e07198b89ec5d132929592f89a2f2d2271b1625a4d627294a94d52c5422931b98bf4be8733565a98c666e4154920af9162509053e53a812968c9198294d4648dc1742a50a17ccd417c6b4e9699ab2c609714854252dfa304a52a75582cdcaaa42595415a53d9acae4e10444a7a22e0aa52b44b95ab110a1bd4a40d5b0df134b8ad4f83c87749d0229b012b67b4b9274b522a52c4296faadbc9ac44982488814e9394bd2722a60cb423c154aa10da4295a4592f15a90cb54a34563317f9fc35c285f34f93a36304a18a891276064cd5310249881489bc8dd6d37878732929be049ba932709f93a57031821753b013c84092d3f9fb37115a7c9e9626b2b12240e9eb19af530de46d2b81881262a18acf48ac9c489024541fa9542454a56b974294ad39a4e52c9ecae061ccd7525317e9e65e2361cd3e35c9f93c044ae5f0314224ea54992f45c3e421a497196a7a1ea521e369029d1f24094b7911634822da2816091c910f2688674088ba7885236909e420a02814eb5e0ad30e6415023c9051827f9cc8b202a4927092697c92d1bce61cc60d25fa4d44523253404ba79498fd304304fe6921e9388c974d2414fd52913272a504f378ba44e8319609397ca053a0ae454ba8b05e45a4c207590bb3522d4a275f27913a4bd0f226552ea05420d2f927c2ea2d5a24c8b2845091328be4898f6d520227c2d7c9023043c87f35982810f21e4ca44ef2f94e8f927d5a691022862a45d157cb5d0ac5)
(br 69
(packet 8 7 12 0x243052163992f370fe4048550bfca58c5578c54862e858fe1fa8aa4c8a9fd0b1f24b90b52b44858fd4bcfead3bc4c8b8a145cfe3f462abc42bfe5627280d3d0f21f192336f2de8d9fe6e8310b6890220a5702fa1e2a829177cb15422147518a80a2ef9112974e93d1266d1fe80c5485115628ff7ea16772027ea42518f228d1562a254a34cfd42c528e64b9214490b9b8fd929d4f956b5c4569e6b8914546b9bc35e0a8989768915a7e0c8aa336f11b8995d4062a7f9788a876fd11b89b1444c8162dbc24eee456a6a1c2e1eb3)
(br 104
(packet 8 8 14 0x43c21e1f031f2544ba24250e068328291146a8a04f960c9c59a2644dfe226a1439ae2c46ba046592ba0c0c52d83272abf444a428194b968c1183551fb319b93d484f99393124293b2c7e8fdbcc4dfe4f46b0d6cb4383cc9c97cb4f9113599d5227f29e4c5fe3e54295843a0596d307b25d0e3fc6558aa47c8e644c5f3e5463e47f4f89ec3d053e451a62415f2d71126bcac5195146d0f4158243c3061f397cc4d421423dce47e86b89a56c10f289acc9cbe53a1ec499a50554b149c92e4d5424b60a9b8974de86285378590f494895493706730444e5cd70f12f5190f285832d6281ea8450c2ca925ac595887204a6a1642e0a7728480a167fa25ae21e25b4d20b2549aa490a4e1444335a24d36592f2034d2273913d48a0632d255485d629ae49454b2e4f0526221d059285d62c3d66a5)
(packet 10 8 18 0x7f4c481ab47eb149088949a0677242cb2924165a908cba7b5c519214182d69ec1582835093d1423dc154962a024b90122a80dac7f2d62149d31450a4e0b4f5993d14f59a74215668aa8490ab5af2729e2744193b356289ca9e5f20e4e3f5970f29295a424b8ad53cfd8a8c54d49eab77f2a64b53959a2b4f87c4c51a568990532d1313a60cf50b878c12d643e7a5ac87cf53a8335e4e20b2790cdc29481216022855234c52ad6c52a6a11425f9385498a49ca9202c582d3e6e5bd014642398b0526227489628c556bfc3e61e275525f5298c8a0b05012321a60244cac6094182a7b0f6287cb1498a32acc3d5b37418d318a8ccbc3c9a62ec9c908d349df31525698a2a2b65a5485f2953510aad69bfc9b90f0b6b857e17371a62944b90ac182c3c4492627d5e4294d21482d3d522a4ad69951183055753543e332f65ccc98a4e245358d8509dd5a17c57a94698a151a5ead0f683958a5035d05faad21e7ccbe265048953c4ea033d03fa1481a7c144390a4993a409352853154c3ca5a4e54d4b40e0a8790349d0f2f5987e91cd321e80a324060a2ccfd89aa4464aa43da6ad6584fa043c9a6a510e2167ca14aa3e415d0a5d23a849392f43aa45288750887859f2ad6b91b10620c93829052674d958871529320566414cb2ccbe29449b5ccb579355acfd4fc9c7e8b1569066593113e41b5c529196bc169f3726a405198297d3e47cc064e8995152caecdca59a69bd6d317ecbca0a6a506624d4fd568a50aaad8989d154d322640a82594c59625c33cbc2c9026a8852455a4e9542764e151a7c6d0e4be0aa959c3ca72505d6a8a1146a90ce930fe548a128d5f2b628fd4dd5a4d4a92b4568ad528a322582c51524054a60953146c556bf44dd0a3e55250d5b21898a79219893162cb44c4a9629211cc62a1d4aaf1223aa323f68248662629313f497b1512c16588720c5a66b131223594f43a274125e9ac643f92215a62a0d0e2b52e5f0ca938f6358a1a06874bcce4b891314bf0f598939fb19106465fea105f2148e2bc875496650a943e5422949a285012e843a94a8a25fac5142368e61b44f9cd0e2171b42ab5ae152d524c878a39688749b14ad22a1d5823fcfd568af6287f252c59ecac2f9522a65a2154a20c855692f1532d0be28c5f96a958a7c85d294f92b64313226428912a83dcb55219c890af97a7c9ea4d8a4f52d08924d8a85a1c44a5b2198b2c8d8ad4862693a9e275f21e61e4844e93454c4c49b2c53e5e4bd2d89c64a793d1968162c3d4a4bd0f22646e060ff0324caa29485628d5215534f438c112740d3a831428725cbeb315a508932a862c551b2369984ba5bfd0e49d31237374b65e455014de7a20250a5aa990b5cde3150b26e7fbf4578c59697d2122644ca9579272a5262bc7ec4d8a0af1356a0c2390f12d9092144aa487c2e623f48acb4a9d2c8aa1f3d26696a1f2f2167cc4d8acb2824b62a7c89f0e64fc9cd63e49ecbc07256af3fe664ad4b266a5cbc5496244abc42a2a4565a8cbfd262c616d71f24b5278c8a9a7a162a454a5c6f32c52d521266f314f34f8793d2174332c246b74f2facca717))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck4 : ClosedState 218 (0x1000006001008002000000000000000000000, 0x2000000000000000000400001ffe002280000400000000000000000) :=
(br 86
(packet 9 9 14 0x2cc3ed2b7f9152eac4848964551726e8990f6f37be465966d50f22848e2cc4ac3cafa9221515a0bfc4291d623fc7d983330d2d552c6484a928a898c3cfb45d292aa3062acd9138bc64456522859b435888722c878439170faa9ec238426ab3593a5daa17cd71ae29df69f0f32f16f9ba963eebf0f2d6213354f91345df629c9bbec7d94f1387c9c87d0df2710b1988c13588dbe49894f17418973e51513b034ad9626f178994b2cd4327c4e90e335672f0f8a74c453ac41bca7a38f99ad046a8d5a0a52106f92126acc66a4a48ca2494c4d4b37938a525c8307935a9c66a2cee1294fafa8c94b531074316252a36a72be50cb10baa54a4e6438a1e3e2e3054389cdc505f250d4a4a51314b179ac9df64d496a2e93ac435916939f6a57f9fc2862a06f3c92744884c9d2ecb24e4c65e8188922e1ea75292f1164a8a18087b22e1f310f21ed2e53a95aad3)
(br 102
(packet 8 7 13 0x24c75354929aa1a42fa04ba1a4d550d314bd96284b120a7db2d0ab306f195424ac5435566f91965091512ecb24eb3285f6252b168865c14508657c8ff82becd19c82cca140c1450cd495928774c4f912a21e2eb32568ba85aaa922e49d2e4256225e8b9627dcc53a4547cc1458c248b28626a6a82e05ae226d54a91544d424b4b1689c44f893549314e9591264e9bc2ea5e4bd628b5987127c13e673aaa444c84ab25f59925988b394a75a241513162812267da153124e94c55427f)
(br 150
(packet 8 7 14 0xcb1d4415313e4e6a123234da24488bb566259a54979354486b3ec209022ed442ea248b5394313d6645c7919d420d2d72bc82996ff11253a570908165c3da6204a161589142c10fe29d2e25eee44cc126b5632a514e29d82598d514ec10d753be53e354c125e3fe1ed314e7f658d72cc4954a2cdf2891fe416b698b2ca090144eb67ca863fc6bc15a63da58d513ecb344690d13e65e7f9353fdf6d714a2ccde1f6a55d465d7c8b8ffafd2d4e7f1fe6a8ff4be0ad34ba747c93135d96225313e53e2cc4b966b11f659c152a4a4ff414f91296883db2cd759d8432d667da26167177c937102cb1029d82c954a165174148bcc4f9284658cb8bacdaaa9)
(packet 10 10 19 0x20c6f35c828812866e3568620e2644c97a2ecb43b0442526425ab3122626681448894fbe44495b40881268c140c9793f0510232d0ab1aa86095f2789c64688d543c9f12f5b20a3e652fb53840cd50520a588b198c9cff65a264a4b14147f9f7310aa44be5ae1266a889285f327579c4ada6e659f629e4e35450be47cbecd1af90522693ac5fe0be7da84cb438790f6608ba6b26efb0ee93a0a7dacc7d912d1528d532d5e7f202829a227c4fc9c4c53793c3c3c879204d6a55387cc14658ee9720b276bb4c509666b9aa21d0f0e2810ca494d742a95121f242a2444b453e15f0528eb787769c3c87c5c988b16b85352bec1dd12d165aa435543878d1226ee1272598885414a17c897accc11830510a89ac434b563224ea71f331162828fb988797cb5ca3a861e53e182d51a2b11ae50be6be5f2b645d057c8a5cc5963e542af388a532cd10a5989966b2126892743a843b8c132cb324aa16a963191fe8c906182a12ccde45c14afade2bd3757ca2dbd43938d11f252a9c65163198b92b7fbecfe294598b3529ec4fa872b256599ae6f2562966e4d6322bcff898f92be1efb1fe328b135633170875886552b455220a52b5c98b2c40e5e2561e21ea59890f509592628dc05aea714ad169e3482aaa49c2e9dc794b8856084fcdcc17d84fa1479988fb4c4829177d974459f29f2695f24f0518241672f92b2829f2419acca1f241519528be41a9c419bc7da8258ebf174bd664d460a0a6aa9d9649d0921c7da26a56887c95e68ce5423ecd71ae7dccc6a8b165942899a24d50520a7da9cd2c1049b2eaa5087f9f6cb58cc4829422be261a4d74fbe4e21aa1e54a2072f12b0f358adc3d42a714a7c9318cb5c4c4ee4bd0f14b31202d7539a2cb699471f2344af3dc9482942d5226599ae35e6615e87be49b9ff057d88744da3390afada6244c87c9e2e0a2852047fc1459ac5f668b2c349a235d2e7ca7d535d06b3d913a99461fefb4b90125f5b59869224b360933226771f65d65eb3948a91a2770fe388ff7db04689598b90397acd6245cd306554c64539537d917598a33ec44a16aa690ce4ccd385069344fec114e6896680a2614ed3878872bcd319659c0d0145efb590a3295289f2254124a38c249c9ae1ac69b5c60a96fa34e82a72128b8a5878c12527fa0acc43e2628d5e21f391a6a330424d46712c6ca44a85f36d09f1f2608f63048749d95621ecc11f29f32d0232c696a858c250315e1e5aa9abe4ff286988af898a524e305125f8b858cc5fefb1024254a658b21128122ea5162d1182cb7d95f224c150cdcfe29cb1204d126b330ad94c609316aa9eaa690d5988ff50abce21aef914ec11f253a946594ed5698710fe3890ab115e34cf222e2644c7f598d321f1353b5434d825092a89041305f6599a222caf15f2969a94608ff152e887b54349ae448caf913a598cb275f2c10a7388f94e8b32ab316aac46a9629511219cd52ccfe40c45e6afb26ab310240d0f7c9aad332a949b3d))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck5 : ClosedState 218 (0x20006001008002000000000000000000000, 0x2000000000000000001400001ffe002280000400000000000000000) :=
(br 127
(packet 7 7 11 0x232316b32b18a64cb49692dacc5c688fb9692e8aca468a02464fd64a0a94a2b6510560a2a314fd20aa7d6d159e92d2b35d0da50c6cad8acee19b2b574528fd5dd1550a9d1619a3061f0568cbc7ea5a273432aaa7286b64e456c65922bb2d2329782a5223262ca55d8ad04539294aca79692d7e87dd04555435699b294be2a46495a2a50e5b492bd82b1)
(br 135
(packet 9 9 18 0x29d093e4335377cbec3ecd596860cd55a54460cd53722b2d2ac646a853ac62a355822bad5528c115e6a2924556252a6a336374719a96cddf624ca714f352a71b1262854f2f59bf426ac16a8f908b8d95d9697cae32c33a2c50c25263e4ad17d4e15a870a760a4c4990268a254ac525e455425984d4cd8dd1df62cc4aac496a95a2a9272466821f2b3232c19a8a4d045052f350d5305419ac643e6cabfc6e964d4a48f9a8c6ca4983195066e2ccd50b1a4cf49ace4355410ad1c5ab691926ab066a30460b166f19454528d514b3dae941a4a6b25a3e5c425aa1838dc28a9cd458d75419b8d1152b34548ad64a8b2468a94c0b54568a1115a9ac5fb411aaa08a0b54a5b4cd64a272fd060c25ab35968892b46698fa498fae8e22ceff0909758b4464a8315978a1073aecd465b14a9455f34318a27441b14a12a2ad0a154837a8613991834b7c89cbe525182aac25aa4e54958cb313d6725a2ce6a1dc59a726f68e0ea625cd11cc84881398fd7712e8a9bc4b87e25a4bc1442be462b54df97a08829fad1494398d1369de5e5748a915585637c9bc3e6d7534bc245f613ad52153d1c5420b69d689091b53d0b69d6295215a54be52e25d4b60cd48a87ca86123e5f63eedec92b8af52c58983151f63a8fb52dfa971a22ccaf296c1344b49bc834e9051bc66aa5221ba38a14549718a8ca2aa3acc8a85522b79658d559c9438982575424a90665966325511f262997359b8f912e0fb2c733bc25261aca9a94428be54cd5a58c5a3acc232d544b052f272355f62158af91622c58214a9d28884b05aa2b52f315f22aaa7c2497b44f906e4c37a2a7e8b3359153f50a20d054e8c11fa8520a215f29d62de54f27)
(br 87
(packet 8 8 11 0x2c52b1506f4ebe47c8fb609aa3e4d5379fc51aa2545291f3412a3357dc2c4b527608399fcd55294b505097c8c1294571f2334ff0908a418a0be4af27a7c5c609412834713af9858fe3e51525b251f296c251badcbc3e5123e5063e42e912c1a09154d4c1183412de8a982571f29a8814e90f0b7d87eb54a51825051250452c2454b569f5b1aa8092784be62e97b144a94a20494a95357d88751ca63ec52b04f98ba5ecb)
(br 151
(packet 10 10 17 0x11b42c939dc2394993905689ac598ce49cd6a71a225cd159867102629cd4e24434512fd0ef1b14e34482d3e372735882b4433ace164f20a466924662e415a235450cd445e4ea4d04525ab197e90523295d3c8b20ad18d9fc15a62a3285e2c8ccaeae4e4c53f6c655c82b463655cb18ad4bc2539286c5c9c32d262b6b222ca745e522c6a4a4dab2d11b51d4e2c4ad354ef190d14e6c658d2b5fe8f053f90b2565b14795c6c9e345092a295c14ae8c59ea0b4112759abb2d1aa64917391962b4c5a49a21fc774588b49ccb8ba1c8b8ad84a5a1fca751e0a29daa2848564a458245c3ba9c6290568882b44eea328651d8350d179396c3f6571b212ae94336949212d52564594384cdc59a872d7e811681539a3391a253c9d8a3f29e4594f58e2e3554fae8a122d6346c8dcac62a2e46d4e6b5fc8d9de6e50c45d2459a9e8da4f298c8a125c8da9c8da2c2cd09a4e6459dfe0a7f52ddc5749cd1d490d5a4c5d258c93906f5092a2733514717448a73158363a090b5c5412837d12e598b33698a5046d2f2775388594b39315a3352a225e821b8cd246fe51c5c2792212a58a84c512abade4beaf2575799ca7b6353dbc2b495538fd3167a284eeb186f0a5689dd4757969053145395a62b0450a2e44e0429d5a2b475368b32391938a5c144d52b566cd1123542758a50b04b3ae856d0459cb52e2c696acd9b571228295125b490fe628c596cf462a339327b6353dbe12254fd2932d272315518294996d3d091629c99a3360ad18dd6c629826a92915b25be90157466951bfd9c498c528b6d3fd3e6a2b4b329d9218a50cd44293a59c94294da66b443c93aa7828910de64ab53d0de4e88e97334568569427785d5c3067a356523155785c9c4f4a16293a2c59b05146224e6668a2a527754e8642c6f50cde1210aadaaab326e9d252ad8dbe43f54e5e53915a92ac4a194392ca63222d6f29c8dd6d5d9686695af90ad316ba24c56c258296c9e8315)
(packet 10 9 17 0x9112252b4459a566f2ae212d539a9ca9a6a4d57f689152ccde0a594d8d4f2d149425aa49453983395160a94c64a2896d242f8af43948d530549167632d2a289d7ea9c92b177fa3bec525623ecd11430b232d524e42e9258c8b11765ae8a129da377529054ac7e9058cd1c658d6939ab35608cd0e66d1495442b6a2a1c2652514a4c266b277ccdc2cca2b563227aacac64a3566a2c4f919ac51aa103455266b198484ecac949aa60d14a3ac6fb9394b296b0aa66942c9b99a388a52b49baa6fb2eca466ac4116c12854ad5060b554e35494cdd5a1aac1509cc568b36266a28450a94adcd5aa8996c5c6a89d6889d40866b54a990ea120ad1b48813544b6a6828a1a3da54a525292026692984d4d2d2c2a494996d062a2a5394f49ea6a8dbec509063558b411664e56b7ddbcb18c51b4a11384ea1566930e68d8ad27682a77c8c53544394241bec21cdf6719668d246a98213ac513ac13edf3351f2b19464544628cb6457063143696d0f4122a688ad20df2354c11f6448ad39a96f99a87ccd47c9976b22a344917c8c9246c783a095c6a8e2628f9159153e4e62cc39a4427542892ba9c355822c62a438730b650d045388759d958a21c489cca729258c54e3472f893236c5122498b196b44609063e512fb0fb63df28a89a90a669226b11b7ca0c4e20441a4c40c641d8a17db346a8817c88296ea641632a5599bcc1a0aa58d1a494b304a5be66a3e5732ca344be7de0e822145690a5b15b1b32cb3a9a1c7c92228566344911a2c12c2a0a96f99a8cd1a2cb2cd26570b12e95a28305c2919528a546e2a495831965b46c82a82414c19ae4eff473f96332c2b43f846a09bec6fb28a54b24bf993251064e9262c5ab191f6628d50fefb3153aa515ad093d2878f5cdf6286022b53d3264af926a2b55d8cb047d88927b2914741354cd628734d63210eb12c7692949a94ec1939252a495ac6934d44964e4959a5d26aad296d52b2565626ab046aa2452cb0ca55334a6a232a1142c16aa94fe3155727b4b49c64929938c9506c645997531358c8c549e82d50e256e6a505aa892925e462a85aaa537cb46693d93a6a50d2d4d4c518b573e4a1aae731925698251e5665c9e822825066a96af2a19cca18935892d50583278cc262e285094a454a1317202848cb93d4ca5a128d96129d0946cd6464ee51c68a1317257553ec51a36d52fddc568c5669518b9412827f2c6a724c4e5094989c56a1c4a55a0d6adb185397d3a3450943962a110e55d4937823d8cfefb93a36f926a93a8229445a9ca16a955588d13ed1746df229d4128f1bc994b4ad531ab1728e7cc6d09bb8a5cb52b1a26a84f1ad0f351469caef4118a7d8c584c5c398b1b1a37472fb066f4f)))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck6 : ClosedState 218 (0x6001008002800000000000000000000, 0x2000000000000000001420001ffe002280000400000000000000000) :=
(br 130
(packet 9 9 16 0x1dcc906d4b5f23e69a4b50125b45a99bc818b1496a7470f99392d4ac9cd1d8b3720269b5c4a64e6b93d35ca6aa727a7a7c7ca0252e5a2a67c9ada6272f924d8a2749f1264fb4c6e285551f2276aad3296c5272698c913a857cddc969a9791a2a69392a72d535f34f9389ece4a79799ca4f2d29a93c05af2f24e4b5331268093a8525a80b158220245d54a13ec6090249b154aff14a126959e8713553a2aa9d354588f6255967d8a1a9acc9718af92089514a4a92e285273d0d2408ba1f30325f339ea752dbc93d28fa919252966a19586493a6aacc68897938f94e9aa710a19aa4e294834e9aa7f1aed39292925e930c5a7a5e938bdd3d27038dc246a8694e895a68d52754212a9335497c0c3b8de53ecf5359893284d5305392926aa731b09d4f8c1968530e6a14989d4dd07276291b4b44988515496da458be4832709a7cb143c8b17ca84e22746acf5254b58b25e4ce9f271161bc52cb48b4eb15a70f1424d58a4a927324692554a25c489a43992e7b2023fd224ccc119c7b1a54a22cc12954285142268e269a5484926282c150b1492a124bd030ecd5939277d89317cfb4d537138adce5253ec649fe142ffa3c9c4a8c52868f0395d34da2454f35c6ba1293cbc5988135d33809aa9709a6a8671c44d4088148b0419d0219c2e8ca91348c13d933085135027bbea953b19)
(br 88
(packet 7 7 12 0xb30fe910f94a5027f9aa14460904ba3f9030a2a18c8791ec209cdfa851fe3e4f21e4d2232454295d21efd10a7e91c3c97d1635c94a32459143fbe4279f21a4fe79116854b845841a932923c6441a927c85d3c9fd22ad212988f613e7fa367b429224a52d424d11a23461297214e243ca690a2fcc49722e819497fca63222c4587da7ce67b24e398738788b7fa5cb322a988fb1dd094b8ff4597dfa95)
(br 74
(packet 8 7 12 0x35c7ea24a08d6d12846b9434d10f4bdfa3f542b322e9587a7e90a59897688d7232b34eca48085f1ce621cdf69483c9c44be123ecf259cab6f9391b0d3270d61a4f281a126f24e256971e46984cbc49d5a269414bc97c54d650c3da60ba44a443d9f68114298a0649df7298cb24a5a2a2ce5a1ed5a22c81286124bd1b7f953205f61b450a04790da459125d112ad08b1be0240502690f2409edfa1a21ad430f21e93912263030d70f4882ea25a24b4fd35d022048b0e70f50cbc448e63f48e3f52d0f333359156b9a5a6a506d809422244d10a6b15f52a8422cad9892794ab309143016989f28f0f22f011422861ed32323d93184ca4e225c8912d98a02691191168980a94459664648b52a85fad5)
(packet 10 8 16 0x9d424428caadb0450d3440d672922a1fd421cc50a158a2847127c969230f2062453f171412d7658b935879a53af90fe13a42a5a8d90440926c526a2065afd3496126f2745496a4e24d8b171264b6a624d8b0f7c8f922e205fefb18240b143b98287a5cf6a51153f8da4988bbe4d348b241343fa75f627c4f8a539be65a1229f998a514aa127dfa5263607ea14d29d18a24c8560a94418fd1cd0aa114a9187b54349422858a1c49f26a91568911a53a13e42a84911fa3f4916091722e911a5f23e6529d4088509e6d49c2455b093fc4992e304a11cbf47ea2e9a9f24d4f993a06284651a526c52322b5824894253c87b2c84a1e912850239b4c1d9fa3fc7c8ce1ecb496ab5221ec8c90456a448ba146d4b9094a4609b4939fe808ff969f28cce53a7f528b33e47c8daa51f280927574f94e89d608e2972327e8e623269528b327542850e6508c142a4c8090f25a84937279fd4a42652916a8c10ee7b1b4930daa10673f86d6aa44812b5923047f92d285397e8711a2b360a7480b1440d66275424649d62ca43b91644b24928ee34cde1a4453f92724e7f3f5661a445a249134c8b912fd6b8314648c9a41fa2c608d132a4c8c9265162839a148924e22d8a698891ac7e8d38aa14663f085225fa6288519cc5229bd42a51192373d8084ea961249c8b9cdfa4650908a0f58a7f0dc4893e2958a43d42731234fad89d22ca1182691223f54114b3db88892469301094a958b09bbb54bb2f1f284a3635cc549682142629cc7e98a4f8791b12ed718a7b10a2a8e2629cebe2b664c3c6bc6da60a58bc0cfe1ccc91ae43d0a0fd16c521e40e36d322e45e067f07ca141fa2d8a2448b10f6086b48ab481a75a609a997b46464c6c698ad536822b4f9968ad2cc56903a6d042cdf2a8cb62e24c56b2450a032d8d8814a6334f23684901202c99889332449b14649a662c25f2d71224e839a4c4087e81a1ed352b2e4e05d25d029d142188fd11b9390f81a4c8b628c11748cbfc35877273fa94969017e8c929512314508c565c3c5e56c25cd293c65fe733b89110a49cd34b87f9a6979aa74c11164e90121e98926cb2085d5090f40c8b25a2067ecc52d6093550a4d8a30440d8a5f2372712e53e532d1022e9094bbecfe2532f3f44bd42495fa98c3c2e88b24d42285030969a9425d0349cfe49c93cc58a244691c433881285a6a514ac584839a84c51c50914a9312714b7d62c5d2d87be4609161748922c973f93146c2ec25a6c99e8a124493a1e7e834bf6b69d12f40d6640d8a215432909362a664bdfa4be36112fd2929abfc97ade53d4d7fc5e5a4d49a90335cda96a4c8b29e8da4e56dfe1fe77819fc80916509122b652fd8c85f46497a32fd6992f30418cc4a102f4c42ecd52645b161ea512622c6b0d7173f8fd698a0916d70be1edae45c6c388d70f56b269679))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck7 : ClosedState 218 (0x6001008002000000000000000000000, 0x2000000000000000001420001ffe002280800400000000000000000) :=
(br 89
(br 135
(packet 9 10 15 0x414d10be41a44278849f65f4389554cde4309d6889537949254a49dd531259a9aa8bd2e9e254d565a866b09ea494958e128b883254de93192284ad10a8115ab13c89d13ab1aac646a8cd9aa5a284930f93545df6162933b891262adbec96ddcbe254a4b445b54da593b2528ecb24a3346f98a8efb93868cbca891b8ccd4508a13ba37050d125466be6623110250ce48ba126695b7d90352c43ce6ee5f2624c5a24c44d69751929476597b0ef477dc9c730b16241841a852649d3909350b552a49d2e2544ba247d9926a9746f0973c8da171025897549542304814bd9c4192677439174f5311429cb24b1997351168b89522ec74312a4ba9625c86354d150cd7272f885b2c8aa4a6592a811f64291692a844286d17c45a554217c95408ad4afd1aa1760a1a3034091640c892148b3489a90a3493940be505668d51aa6d0811067943a246aa2e41a752622c5120a8189d65a044588b4e912d152b14278cd2aa367e828a44815292f2050525f5d26232e5e2060b2d33466a62fda484e8894389d66a044d5faa13784092e3351b4389d58840d54374749c96a4f0b7d88519c3790e12c2f7f07b6689624c953791b4392d2544ed2d4b4f8b84b06d96a1c4399b051254eac5a2a9)
(packet 10 9 18 0x42c56a327dc6c52aa2a08d126a68a9526504fd1fa68c6d1595d2c60cf4495928a8850f30b8d91512b0b7db3452cfb9394b27afb58ccb2fc5c8a94b126c90f6a58b919192bfa6a52d192a64e8ac5e0249c2eb342252d93a2e11d4b4b85889335150554b4f266c5df2d71262852a10ea1102953c87c9aa4a9ac60a4d0a414cd102951a22ec953a24d4b12a2e8d74ec142054a0ae6d142d78291e3245c4ec6452a2a32d9af90854a90e2856793bec6690268c155227442526269e4a5a1c4e996cd0a919a8527507276287922c17502a5a069d26b190f64187b488489a22b43858a549109d4ad1c36204832aa87218b109536a1cd6324692045699a1acf691238790cd7c8cd4650522eb7be5029d62c9cbf4f13d81856a45624b4a910a65122a110a50a4d9a4250328f434646492e7e94a4b535295a35f14a9adbc40e9e51cb11adfc335223552e1fb4b46c84a074f6894b5bd1545cf48aa36524c54d4fd25ec6fb2f9294250314296b44268de2848bb690368cf5530854c53d17e36fb18a4d606a99150d63169e294c12fd2eb76f438cd3049290650a4c9129442893a588551e4b1719a828d5498ae24c52cf4cda494b15269419bc829094158241596d1162c489daa8b155c2b8dea3c6d062c4cda490945596fb27a828ad24d9a334d530449b2e9e1b5012573d8b93541482b0495c2c958912752d66983176884541482c2c1320a285924154a212cd2827cc145291467637d84ec5d193069ed8cfb14b2b14a2960a45cfb6691cdf6f2964f58bbf91b3e69e0fd4eac4a53044994a609970b29f1b6894f206791f28ab34de2744ebf51513b0b26295a2b3d24a689424953a344a124a9d85a2acd7dd7e4e7f126204da1b481214ad1029525aa51268ac644a8eea96b88519c8b2590345519103a792c52d2b25aa5d6dfa2a52d8a8498a952bf53125b158cb5ebe4392d1134b0871b10111c549137fa590542636772362155229a1e1604715289a5c2d1b09a52c84d762a52df3732a61a309212f9b195122b832a747a5e2ca0a2a25501202d128b2585a37670a9d1c84a56c612a9345e0624a8abe69634440d42938dd3e4e25460aa2545af271ae5464f1925a60c544b54b939278c86d8a88719ca09596b9b6021dc8c95193d2562505192a62a4576b8a943c04df25122588ad246524b54a11256a4456ac64a2b49126a8ca960215458bf4a51417e89332633754a8871dc4390cb9a2a82c6c35dfa5b299032031b10e274896bc2c448ce4737c24488a52a4794390535c4eb0496836cb9389d13ab12945b12e21d4a48c1612404f92450524e36d12794946515040c2dfa8a84ea956337c942b59246c40bf653091224b6128d9293f50946d3a52b443f50912a6f09784cac96a1251cded78c92d4262a4b1963f436cb48b19682c264a2a4c14248b11692d9c37a12d78a9431924488b8a8fd96c94a4a2b411166bc263241636871f81d126cb25a62a1249c5c4993a274d2204a1529bc969038d90354e2ed11965691248891bf8912949ab2e9e1974319632e0a8dd3da208592d3e2e40cf919a931a22685d2854752c94df271165091746e7a938cb1351b22aa2882c0e9245d034149a3450365cf481903269055450992884a4d9727a7a1cff2f))
(br 65
(br 107
(packet 9 7 14 0x14315f472240da4ab359258cc44e99217c9f1cca3358af49be44158a212b198c64398f99289f7d87b2ba7cc94fb578c51f2cd84c5494a8e4f66a224f9a08a12559227b27928c512ab127c27d099398b4f282578a958d742858a948cd28c949470993be62a3250925b158cccc988cd7c8be0ba66a54b10860f4f97513d93be64a1fb318ccdc15295648c57c931126b112619d52f9089498f951b148a8ea54962955790918b1525b4b2d6398c52569727127218c93e44aac526afa793322b754f49e8754e8def913a464bab10f6505025367b354fc5c99ab61ac7dc9f1e1ed7f4cd5e2a5514f50916b54e4e8c8a157b244f952b118a93c169f1b0fb3162a51d7318aa6d2e5a2752d9aa62314fd4d462c5c9a951a78fb688c98b8c563c2a5a357cb9ac4a915ab93541437478d8b1162a93144b4b15498b5d1629ac6ca090258c5e66ff)
(packet 10 9 19 0x1313e55f27c1bd35a79ad6f29f47149a387b219313e67a4c5493e59b43252648c5a48f95253d9accc428f9569413e4c59e848be59b1525a94a8e57d4f15f351629ad1d9a9ec6c51e66a4c6446582344c54cd1b4f5257cc146289689671282a1a36c50e237ab456a448a99a54d644d64e215424558b3d7c89d3051919aa926a66bf4508f94c44e8bb4366a32ad25ac56a92526249687270f7470af92d4c4289d7c8f9569a2712a5630f25298a1e8ca0a2a4cd43c2a512c5a4854ac493c6505ae86498b5d8abfc304fe325fa214fd508a9688b5962a091998d3d460fe54a1e85152d11823e5258795b9a8693f9437eab4ae8a18a9467cb16b21f2852747c86a9f2791f329388f92c4793fd3c57a2a19258d1e4e3f97c2c5fa4eb4494a2a4a5f2215aac59ec5c4d55e50cd64cd151033d629334c48a8d59eb165a05f9ea4a893047ca622be53150de06e43578a94fcb5f624e321534f13aa9b14579a343a593d0952a45499aaf4fd34388a94892a2444ecf49544943555252b28ccd51798b54629314b4f21bc932e2a915a48c559af91a28a8cd7c85f13aa3abdfa27c8b93e45344e2b118a92c161e4148c95996a6afb34496a960f24ad344aca5023ed2d1f64b5524b6333158c5dfe24448a544aa2462b0496a2a9a8c122a68ca696751fa465177f84ad1c2f95e7fcc4f63ed2519aaf127098a9093ed82b12662a52a164372c4fb345830593b2c1e55a689098c88aabc56982737e8d1548fd15efb212999527e95ec9519572a44aab4c51529acb454aa71b11550ce262c242559301ac9151fc3791cd132c3553e3f97c62ddc4c5aa8a9316598aaf9e82fabc54c6d15162306bec5bf69640ca4c5c62b04424578baa6c559a2a52a1fcfd0853fb355ac909d324fe4f8c91fa2bd558ca13155091740cb5c259668ac44f8a12453a27ccb42849b04929a31ba6c164e334911a29527228e827520238b247ea322569a49c45c6496a32a164a2456a2e46493a8c93a32a164cc422d5a22e32345fa32c7eb44f6b1152628fb8cc15ff2b22e293391facd6a90f1fb47589191fc4887f56a85924244890e4259a08787d2c3fb355a2a4549c58ad523246c9550b24da3244d53b0515ab11356a881ac55a274d5146a4bec42a2d8a275a31b0ad6484d0f2a182a9622d3132d631918a2859221c8527aa58fe3f43fd2e6aa16a9035654b4c4fb10ecb58c5c3150e4889d2676f24d1b4b60a27496a868c9315066aa16a848b2d630f608c554c629a49f2322e9a25652b4d1a252d0362b0493aaa378fe28c8750b24378fe254a31fcd2284712a50312a285522a52252e870f0da35a7a40cba9f43864a8c62cf462a12c10fe7e94962ce4bed5448c94153d50c4f96227d5f239ac94a867f13db58fe932529993d2b64f251a214691809278489d13ec518ad182866a7d652b6879ac6c5090a314cb24e0627e661fc934ce7a316971723610ecd45e862750528639a2ecb548fb4d498c5d8a50d092966f212a58c58289d548b5c2503330c1b5a1221d429393c3df337))
(br 101
(br 104
(packet 7 8 10 0x12f1742c49cd6c110e408a998ca43d8f2b10938296225b172c5f22a4438f61fcf29d25287952973bb349693a4b84bb349292e79a689f3fc7f8e6810e240a5a4b612979488727d621f61c61e9782a544393a8792d0ef0f4a92d1232f17c8e49d170514488996c3c7f92f3ec98a6b0f96a544aa1f05548369d46f13393c2cff25e4f527b386998c3c97933939271ce1225a6f0d6732b2a90be9d87a25a6a5)
(br 55
(packet 9 7 15 0x2443f92a1dce24891754a5c7e891669492553156c549690b4b6521c52e25d220ee94a5d52628c5448c560a04369521123ca4d8a1ae771153ba4c9f0f291668268f27dc2c42e6e7f22e406d27da7c26f0f4be1625f0b454fe9156be43b8ba3c879398be12cfb4384721f6721f3121f4b4893e0ef0f2623cc2d1910f488f2714a9310f31710e1c4fe17c472621e62e71252819fd224fab4489fa1ece295668578f62be2e24ceecd1fa8c83db34af388fb25b2948a55522bc368e254a4d8ad510f45d263fda625aaba971734caf3fd0e1e4818761ac865fd2e13c432398aad10235c814c5a620481a2ad3a99528914b40c15a6e4550e6d62952779788a9dc6521c8920421d8240d0f408d51588efd02ea448144b4e7a2a48783cc3e4ad32067fa1e43ece6b91934c6b12f859d48e35d4b0fbb38ea6d54a448c9196988bb5d717ea052aa521e1c4668e6971fe38a4d5225a40aa4426324650149b154a1a72d1c52b05)
(packet 10 10 17 0x3e4a0c9c9f10169c546a89d29502a0c3c5364e3e4a6a8327978d38a89a8a925c3f52a441534d93a061e0aa859dca6a668ad9c4164e9f0734888940c3ef26b14a9789bcbe1634d2d2b33515a96a441de5e512822452a5059a33559aeb561f311524e92b4554a454a0c2c9e2f95e1f24fc2cfd56b5c5482a9527b232a54a8d5294891fa4c512c52fe998b14f8c57f82c59b312ef2587e1cf22a4b1162f95044f56224df2494f952b5c4486e3564e2c4f22a53d52cc444889409294993d1128152b165a3f443a9496be41cc9f56ac5820a99887387a942fa1e489c44494a4f8a543a555e4cc808ab4f0a57ca162b697dfca38cdadd3e1e42ca893f339b90f4a458a544f91e823552725e7fac633310979feb198a2a12df2152a514af94485f162438d6ff1fe368ff42a7d5ad71822f8af6a92d29a6b9fe81528c108998b548a9020bc3d568d653d534be32a5438f93f456ca44a5026acb49e8bf0f10294c653e29e6b0cd52e9e15e4f0f25219d4aff49b14a71722a4c4fd6a93e6087121d2743d2f25e448ea9f568810e242cca8a9aa935889aab52226271252a085935d2e8107b4c4e2489faad25ab14a8c54dd0f16140a033d18112269a4f0f8c856c6448b4c8c8acafbc836ab6623e47921c8962cbd4a252c55bc2b8f614663171aa58882962d725282b16b249d3d0e24ac166a1acd73349540a7c698913e5ae24e624c444a4d8a34c49ade174e634d2f19131bfc9c7e2b49d26f3113ac5948ad12d731a61b633310ad4b602c5528c52053f2f12231462cd498a965e31462d6c8c98b338b88935c60cd49ea0aa512a5dd0f6f93abc698d3a7941204a094b052bb3d15a9ecb519aa8934bc56be44e9a63f67aa5988f914b2f24e8299a22f4fada4d8b0f2993d1e501126c108760b14819273f58249cd64cc3f26e4b6026b0ee28c3d2643d2ea5126b124460a6631479528594f86994b0110ec14b88708e95a94b148ab4499f2244af3154a5053735d0fac89152462be67a891bc248a8b1928d54149499b17938949124a9c44aa2ab10a91fd2e4bac91519a8ac5c4ea5282a6e7f13166925ae84ea549158c3e8e2544bd9c8b909488549c49112a48d34ac9179ecc61e1fa4c4c587cf487d653ed524a87be47cc166a4543fab245652b129b057f93d14457a7a9118a7ca0ac1528c12b4912542a52e2149760c143f4a93161e504bad5087a2b31306b23fe7aa524e49caf859fe5854126f312725067b2729a4cd69accb61e8c8a982cd4a7854ac63fc966f5315f4a66e2a456a453d2c452c561ef9040a24a54a85f26a2c4bf0b488af15c3590cf61aca7abc5f439470e7371e4c14b8670ae33ded3f172296f46460a9443a442b8a539c5ca0a6a62877a78c599862a9481938d5bc89aadf333587b1a5411413ca448107e40adea54a891314a0891a690b98897ac8bad51022a52ef966c3c6b857a7a4e2c4a6a4b0512e2fdbc4ba1e33cdec64151910f8c94d93d544b9f3291824dd279497442485d364e2561f3599a7c4d444dbe4e19af98788910e1528910d0fbd887456a75b8babca3a2a2961e0e6438ef4793bfca613a488915887321dfe10eb14fab46690f7f8ff438a94b9dc3f4a5314c19ea246efb)))
(br 125
(packet 10 8 18 0xaf3fc7ea8c9f2141bd92324a519252d9ccd8588aa4acd28c8554a442531542c3cb34459174254f66cc59225e0a7107142c38d35924e8fd52a047f8ff4b8af8a8348863fd2e5d10a4d22ac48b9522162062e9d7c849e2a954f4fd6488da32fd10a7caa45127a54a4454a054a8912d8ba8627dfa27e1649cfd3fc3ac243fc7b58c3d2e1feb1989092730f035c3e5aa9528f9304711f26f1fc2564e54c6c4a8a90d6958dd7c3d8cd458a94e962ff1524ac2c0e2975889d7c94a1ecb15484ebe45d14ac1938fd1faa98dc3cee46d4d22e9d05d24e873f90f27552a510e5188728d4af944b448290e40858cc52a4544293af91418ad9d05928875bd331f26f27cafc6cb79921b69a9ac3e6e2543c9b4589ab2d10a94a76324648cabc8cb042554a58c5457a0a1468b609292c62a2549f2bc4f9032b102b11ecb48795e989829d0f28ab34608da22482c9e5a668f9174c1689271b48524eaf9495616334a51125714a42912d519a225024d475224c16a9372e29542d4a455630f116449292952a2553d2264a22a5719b0b1352fc5d1b8789521c44dbc9caae98a4b0b93abc4d4952067a205629f7e89f2453916228a744290f4a895949b44a90a21457cad923364e22c854c495a32c97e8a1c5d531b48bcb44fbf47ea16531510a368d57eb0445d43085829622455f2910a794e8810d68536be4e2324cd14640a24255fa3f59b1513742e0a51be5520794ec146aac4cd1623459a334e6512128a96242440ac53a245156691b0be192cd274a53390b17182ffba839a149d334da6b2362a69e13ab13344294a68a6f4f938c157852cadfe773fa841c48d8f28b214578e642b047cc55423449f50c8726620a9f93c2ca7a7a84c3c8289f9ac6c8dc5c4091b4648d8be7f22e0a5190ac14e8939298dc14a3216829058da2e51b34508cd7cc555249d3d344938d654a7a8124e43d5240a1c8790f68a2c7e8f20e65d0e70f9b88141443e6e7345516a1528fd4e47ec5c509f31522e3554a4b51b9ca6a7c8a13e61228450a962b3d22eac9429a9f245d4a7fa8d12c514a3fd3343d2e8a8c96690b518a3489824cd7114728f2d87c2cfd5888dbe48db547ca846a94345df2970974e93185a360ff318b8aea6b31879153f59222a4d64e7f24e378854e86f48c3df2cd12e22c87232ff64893c5df2a32caa69193565a8a8ff1fe8b9888b0fe8c9197fa5c8a1fd5f2be45b88879338ab25f2b1388f92662c53a4bb342459a5bcb13f8b14f86f4d4939fe530b15fc7c5c7c858c5e622c64e4d4fd66c6c85a6a42c97969358d89110e1cd22f90ba399fa97668c9236969dd630f9b8730e21ad9a912247ea1246d62244cd14b0b45ce63264e439fc8d8f98b9751f2715185958a7c7ea364ce6a27498a4498a5cc96692719a48a2b5d58c3e4a3fc851aa9f0692173346c8dc55924a5aa1d4451bcd5669c484a164250b8786f42d4a9121e21d224590b13e45c64859337fca4fd3d90f12c94a32ff4bac52aad)
(br 107
(br 127
(packet 7 7 10 0x12d27c96cd44fcac4a50219ca95294d3360ad1266989fa8b29624cfd2a54a588671fa8b2c5924b4274c944bf6831715252a9227c205a652d75165065e22e364c454ac4a498b4113e588a162cb62f152968aa561dd2b8d8c9ae90118a98cae824aca6d2c648a152bf62f19)
(br 87
(packet 7 7 13 0x17482a04a9232459dc2e86f4e86d28c712828131438cc4f906d92a951622a8b07937a7522a12b66488b528c5212629c493324509f269a02a53c8fd13b09126316568b51a242868296895c256209ab198a0a4494a09640a946d0ec2254a1dc73509745265a40a0a71379050ee7ea951695)
(br 47
(packet 7 8 11 0x2830b4244243c9c52aad24ea4b3485889508cd1c523170cd93a328b903350ee568f61b5a634c2ea5cf24567aa51124b62e49e7a2168aa4468a5d9af926a8ca0a4e636245052061646c48be462c1425d62335f36b266848cd1230b7c8f91ee0b350a24ce8619a8dac62a274b119a359edf2819394950c7ccf4a324a58d65352b25ad6227b277ccb49e9022c4a398913374662e9f)
(packet 10 10 21 0x2a43d8fd20a66a514a295faad11229438a2546c514a8a8fd1fb2996880bf50b8da669527a96881668973c9317e91249cd3192fd568896285d26a9115a893146f090f9489434b881448f96283da9443a749890152b1499ab62e3f491266cd9294c44821c9d529f32d12a7cccc3e65b293b9054b64e0814ba623e5053bc947ca0b278485490236939296d33da543da44145374c454c054a898d8714f444a8c25aa54a99c409ac5059a7b8bb44699019299a19b272b52224e99ca52526e284fd96c5c93c144595b1924a8c9fa2851b80d9449d0168a67395292b24b2726a1c59b0934438a12ad4b89524e255fa5251b8088b25454c05a240666a5142a08a5bf51b46602c944897345090ee9685d34448ab4969ee13251224e4a952850a02a544a12426671b1532859252cf616d6352c9bc6d331fb2d52c5eb6334a0d9c69dcd1b27a8dc042559a56c24a0a2e8d86d849172aa6724e84a5e527513a8b92545e4e49602495faa5988ad1a32d283312724de8299ca45095a2b4e72515a2b4e644c245694b4cd090ad38cb512284cd24ead39c5df24655515afd24f172129ecac40a4e4c5197ea02a5212505278bca462a4e4067a15a7392be62a6f1f23e6524062a3248ac2e368c9372547ca63271421ed8a56a631920315a085293a274792950a1b9dc52a1c8a9cc8a8475290a3e53a6f25a369339a92d938fd8c8d38aab4989024c64e4ae2a9592840c95011923252a25456b4d2e2b52b15ab19891225b49495f27926e8d931a987319a4ea4c817cca42559a4e8ad64bf6124c4f90cd7c93999ca52b1054b5f298c9c41498b3466cce4a126f92a70593c2444a524b4c55654a588cd2960b1b688fc4088085d38a7444a54f249c8acacf99485192948c2496a2a959293d18b1525a62be47ca6b098b8f934c828d72712d809272460b1b2361f32d84c5da21eca09258db4c38a842152aa92333529a21552535174558aa525e504d38a89513a891a71540895142ad22a510d61ad227b64c24ad8a933454b4e4e34d152669e89366c9e1228444c54b1a828ab142271e22444a9a71499014b53db7c9e2ef910922c8db452a629471ad193154a13a628f7277cc14df4f2caa0a5e1e62e1b5170e67985871849311c4425a61e4e29556840b34951224292b315093125669c55172851212a4bb344aa047e89740c94449faa089d1ed4140c5c98c666a1e53726299a5b2f12d97a964ad3364c9c939522b43ca25fa4ce6e3f65b17262808859fa953388169c54568919693a4b496c9493c54ba3cc654a49499c5ca0c24448e32d14a4e92e44ab462a124892e3151542cf4808d14c53796a4a0e289214738b93d15a971ce1279102848855962e488d14bb35f228481202890aa228817c895649e4a68ad64bf44cd9a62e4e3e52785b4425ca149d2b9892bad8d32b497a16951accd8a92d5346b8c86b0952855b2b848cd2043d90325263199a92f0d697c548acccd15293719b8b09d35c949393d3589766c242b5222459b157c9bc7f5f127289421c468a5496a45313d8ad22c938a395c252e262a0ab43890ea18a9094547b1fa519e48a91538b14a112a2552e28495698c58c8d31c52522f3326f1badcd50222e24f0b42662ad0ad93cbc62cf48aa822729d449428125e4b468b364e2847127b2915a69c9613357c89726e7112f6b1f21ed154aa05624b51b2c4c521221542f916268a5e0a9f))))
(packet 8 8 15 0x409125f0da224bf4f1a62949d408a544abc7f10b2f8999a62f1aa3554a6fa78cd22cff3722a5483fa2d095286d12a9342d152af0956c7f398cd22e9e224370ae4494c6690b336a28b5786d10254abcdf2f25e2c45789545d0632ff1464492a28d4a46c9528cbe254a51464a97c58aaa154d737a788922cfe21301192fd2128a836c254a334e222cff4f22a5448ad64d514a448ff4f8484d15d0b459ce5e2c42947f45c65fead23224e0a42e6e7f8af26301a08828c13353a3f52d0ed4a9315e38a2612202aec648cc2442c6d1519a39cdd16c5))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck8 : ClosedState 218 (0x6001008000080000000000000000000, 0x2000000000000000000000001ffe002282000400000000000000000) :=
(br 80
(br 105
(packet 8 7 12 0x22ca511e2952e15d16ad1f635df23ed9e20d121067d40abc3a8890da8b568892055e216751b51e4d43ec24388fa4ed270ed271b0611cc535294f43d377c8730e33b1ab2b60a2d4f2f0be3f516485f622c399225f1f646452c3d1641a154e4746791ed51fe465f6a51fe22c5b5287547cbd5a16c732046ba0c398ad41bed5e792361d4be3fcc511e23d071d1067d9f5521cc671f47119e2da0d5e870f21b4fe34499a4dae232a524d4e16ccf1fc3f99e1ccbe750b6811fe90875409aa83086489025288138b5d5e95)
(packet 10 9 18 0x5b19a3053f829059d8631bce6305051bd5f0b19a0e70b2990f25b0121e66ab4d6c520a568b13fd5e7f15a2c4fe678ff16ece1fe3fe0e3fd5eb12627fa1efe15b353f4439fc3fa7e85c5c9095f0f14a57c1e4a42c7f3f4858fead20ac19b86d5c88112ed50f29ba9490a6a3154aad2e483b044b8d538881589728718236972ff3586d07d82abc42dfab126e3f5aa528c518a715786d5cdc4a6a2e7f8ffb6852a727d908b182c643598a2955e46452cf4da7eb04befb0fd66a0a484734154a1cc7c8be67a143c8e26aa04b93342f99e7e90b1a25139902a5588fb354b10c2448d618e4258a943c931454639097c58b355a8f0ba455224b421cdc7d88705369193f47ca5c8ca14f20c2809b479454fe1fd0107140bec368f242cfb0de8a97cbaa507182a02c520e40b355e25d150c21d8863fd153fc844b51b85899d4e4b2f0a54d64297be55ad70613685f19ca09b50a1adaa4846d22e9c8f239cd439b54c60c2d5388308d63c9b4fe0e66d112d57e8229843998d3133c2050a574fb4acfb1521e7d90a528a5189a2fd23a7e8a58a9fd623ec318f3190c71d0da40bf5722770f11b36b049b95314e1e731aa40863256739b9078785543cd72f0aa43c47409015347da7b1b43cda43c73968918ec158aa7103948c11e4af7c93729cfb318af9e99a1f50314ed7588af2aea1be41d9f203590984793eac458cf4579823e8fb95b54e22554114f0f24a254be971152152e4052914f1b6acf49b9aacd7e8af3e4cd6289727e22ac499a4af93548a96d575337c9256ac3c3e97256cdc5c87cabd0e668a7344f91a31d82b16b243cc3952fb46c9515f3d2825495e53c848191b87b348da028491b6a91d6288511611941145f6ad908c53546aabe7af92025691da092a2547dab6427508a2a4ea43d19266539b41855e8ca5439a14ba40c6babca966c166a4cca71167115d4fdf295c9d1907f3e9aa6b0fa2bdaa2e4d73d1166a8398aab93a90a2a48ca1ec5368750863fabcfb051191fe0a3f5076a8808d6551d4fd5ca54838a941daacd3792115a8b85f8d92a56c56cae42fb24f4125687c74908712b65a3ec7da66d74b92d49cd71318cbf4be4848510a5691549e5a7183ac42a51245d2e4b503486320fe9723658ab48daa5f65392d47495c860ed52667d871548fb49d1d8384aae436aa52f057f88cac41e99aa90da2bcf21f473116970dab92bc6aa9dfa254219f42199e8b02996c5766ae4a72a8668e68b19ab922aa7629744587333d5e15c6b5488b2bc909faa96a8733e45791b7cc1487629c47e8d61bc66a0a8b6292a1acd55387522d6206b669b5528f40a0c3990993a16414a63150b242458fe53809151fd2a22c7f1f21e9e442e5e2731d828a48286d4589740cf3010f21b4fe956b86f26e3094c4ac6b309164706d3cbf44e439a4f2f415221cd4ad52541d9370e70f4595b0ab37244398732ea941ccda1cdf24082b9ce726891b93cbcd63e4304aa71244418730e76520cd61cd166d82b154e2447510b2ec1d1511649c673586b217073aa942946b398a57ea543c91e18c8b25e0acd5c88b076399165123685a86f920e4662a344e641cf25d0d64bb54338671ad4e2425b6b8ff094689cc878e67921e1cd4ed53ea94858a59b8b619c6ba94fe950d720d021e52ecd588732e47eb541acda6ac152122a358ce23c97828816ab355293))
(br 75
(packet 10 9 17 0x82a1668b5c908d16bb4c409ae8c86b35c1d5022b7e8fb1d4d11bc3794da6cb069c860a1ecfd529170f6a568a8c4cd159886f1c6a22c3352544a9bece1fc838794ec264249ccb3ed15484908e309698cd0833f8a269c844849e2d9274e9c65a42c3c8c35921eff1a6519bc8c9016990f7f92f35cdf332168c907466a225ecb87c5c6b99e35cfd518d719e7f908999fad732e5e3f50732e1e3fc7fc84a31f45f0f651a0ccb699d63a43c7d9fc3c8cf4be127db4c4b44abece233d2740c39beda76b05f21e6e0be350e2939ad9610646517279c4a0aa243e4e8b9cdf624ecb21efb1f67f1f6733344f350fe1cdf61a65f659bc38a0e28df6ff6a9015b52545492a2aa09256788aa4afb51c2c6787322b432f6877d9fc358fb418a3858cb45490a6e85a8ce36b10b26f278488b32e1e50496c9c92a8293ccc388e63487321d2713c3c92937495470b7dcd499a1e43e4e35e5e42c3ebed463ec7da8cc64ecd732c3dadefb3f9bdf21e47b08d270f29ac844564e4b4614ac2c3c8c243bf43090a5a49292d85c9c42d3f9383cf645b4c8c8cb6987d5188a984464c33321c7fc851628c3f8fa4f1463ca428c9864ad708a3e863938793fa1f0712d4a9f28c87925a6921c8aa32929f21f4690c279aca8e624cc35c9c99a4e8ab4c308f2699fd1990bed4aad212998593f87b1fe3fcfefb428932127f668839fe71334a30fe87a0a49a15a213a7f9c4fd0fe3887168b5c7e9024fcff6ba0d2a495155f47924a8ac3c18c188f2697d8fb6bc2c1a67e1ae53968969cd067f05f08a15c90c55f6114d2714190b45dac459f66b91543d2d20e60df7271ae7d8fb2bc64e209e2985338bec1cdf6833f9177ebfc3f885cfca6184d64648ca4e639990b4b485a32fb6b92525461839070f2465ae1e4d6fb519194dc7dc1d16a556ac43ea0e96a322947c86b969f6421d493927aaa04948811f53a6921eac9f61d46d928de4046135a960a49d074148145c829f46f6688911243a74879fa3a8699c5fe7d25a53487cb46a82a95a21a4a524a7d0d61ac9d44cbc92b34465623488320435902f93e9c47d8734090111475184875287d66a8dae35c30c3d1921e46642fb0f94ed963d92f196228f93e9aa7b358cb668f91d4fb519bc69a5a2570735e3a33507146fb6abfd5aa912a0613dab4818e83d9e481276950f21e4814abf4a952840a54a91c4bfd544e903218c91d464a90b21651654a7454b3495829212549093b1d06b38ac420676458ff1c6560c6b1908b10e29daac641ac299feb11753a4ac150627466aa44a88b2fc160e22c791b4438da204b17e97c528a5848da204939ec6d858b110284c64529e5fa952320d679466421c4419e4465292328b38bfc349161acf2a558ab442519504a2548792a43d95305528791c490a32ff0f6a558a75f6b9)
(br 65
(br 140
(packet 8 8 14 0x813ec4eb5c152d598a2aff095939099b92726efda0a523563a35c9526ed51af1d15235e2b29c7856cfaa7182cb25660cdca90f64eb5d17ba8409f4cb1153e93a84b5c8aae4848cb2e52746e1f834984e9f70f49c98a5a2bc854b61e3ee3649cada9f29c1c544a8a7548fb2bd2d8a9edfeb10a733cc14e8ad13a42aa48795ecf305aa1f4d522b411831722ea0a048b8fb9da2aff58c844ed5115262df64e12ab92a5fe2e4852544e9aa81162909963157257a4c408cb46daf356085f49d9f05)
(packet 10 9 19 0x1171a33d276399f32110a5195e0d26b0e6a756895515150a6f93a8cb08a3e93a6b1aea714e6358c9c5399e10aa78a8d13a91b32daafd0af14e57c551722ed59eb146a93b0f242b4442b2d620cf909cd5a45d15125455626ada492a2e7920e282ad8b917183159f9fe8646c53983174544a97329355fa2c34f46d171a3293558b5907345460a0e8acb5625c8d71cc2be7e2bdf29d1722bdf2559388aa1257ac44599633da27d21294a729d236d57e83dac4f912790a2ecb20ed70d77c8d758a7465b55522366bc540daa994c5c53cf58a810da6292a2569a254999ae1ce4e2b62b213a91b2fab5c9c93a36a90755491545d8a68a8c1f47324f335389d1fd5f3d7c85f22e736a9bc34468d45318d9318a92756c54ad64b6664ce4f0715b15908b927ac518a29e42a9408af45c9dc9c9395b5bc53c9e2a7f0d6838fa2765aa95893f2631b6abfc2a4ad90a7a35ea6939654fd3d7e93f4849b9cc999722a2f956a7b278487eaa52d48496854d6e7e4f69a813562f351fa3fd524d43fd528db54999526acdce2608c12757223cb9688d54a8fb5bc7db3ca72bc18457276cf2761ae6a2bd9ef9569a2354c1539727115e182346873b126afb2e3a505372833b50c9b8f260a82a77cc9c409273463a29df22b47fb547d95e29d3af92893f13532c39a9df2fb96aa6423143c98a2763ab924e6098a31572af9e895224a0a7b3f33c26b3b939154c58a4d50757893cc4409f552f91fa18521548cb26a90aa55ad56692713ab92bc9fa2a7d12681cc44595e2bd822b24e9fa624556f1597cb79172f95e262c7d0e4e2be7e1e48b4fe76470813584eb2d1b49a3c305164e8c12b925679272832540bec42a2a6093b7da9c9d98245d65b5853b050249cdc2b62a4564a1ccaf2767990a5a48468cb5020dd3b2e4af49857c552d7f92d4951514e25b4f29dff317e8b93047fa1460d3d2109d305f783939c45785f2bdfa1f4af206cd938a74998c9087b9685b15dfe275260f72d3fc34a154e3f521475a2a958c3c8d93a1f67fc547d8e2d723ad1549820793083cc3ce6d521e21e98b555aaf4a9410f98abec7ea662a533a78c14fc577db5c2b6367e9f684cdc3e8a92b499a9f1b7dbfc6891b6a9fa455f62a4fb6b8c1152819b856bedff75518953448a84f0a4459e437b048aa661be52698e84a8e3310ba39b3daaad1aa43cd556a9c7fa36879290f6fb21e95b555aaf087878d52246abe45246c7dbfc7c8e643c3e5a43c871a2751aaad28aa64212a81354429aa62a9c93a3a1e4fd3e5ae22421a058aaf9eb4c939f64598a404811aed34a91b12b3fb2c46df2878fb1f6d73e502c51f6678f246c40bed82955790328d55242305f63eede808cb15471276608e321499077f9331f6cf3066a9d073478c17d8fb4ea54479f66687b1453ac55c868a6a46d4d8ea42d7242fb0de2e84d40a748da3a0f6813eb143ec6b1ec510e22e9e53ab9538659e465a1414cf69d13a2d907658f98d98c6b8d220f2765a36306567f20e3ed3b196bc9f7273fbfc2c8cf398499ecc132d3a81588c51f442b45251aaff18a314fa96bec428ff24f0f13b7fcac31962a73e83aae4d110257c3d9b4d23a5464e8789acccfb43e7e6d0b94e90a15ecb3ecea2bdaa266cb3ec92cec516665cabeb225a710c27da3cd50f69d24a53471aab2cb9408b92bd264ccd125a4ebedff0707b8e8e643daa242948ae478f68124e478c292ac4fa15d3a2747d24f0f14d3ea1e811268ec058a40c8ea430725a90c3c92a1eaf65be55305))
(br 105
(packet 10 8 16 0x7fa448912182a547f9278587928e66a527e4862a454fe1ec309e52a1f489174999167ea8c9987928cc260a54aea07215296f116ff174b791b7fa8c45a07218eab41c64a20612294c582848c147614a63212319fe362448914a950fa2d905629c40c6a597ab61642484c6c9283ea74a52b65f0b3dabc7c9022944496c8ea4d461c47328c5b43aa4488ff44881184d73552a243051331fd032d115174fe4147f3d946d7528a31f2890fe51a543c9461fc813e8a34aa944e92228c913891b49c4ea948744b155e314449b46b9f4409ae388f93ea16a313a3e4fa43da32102f24f0b388969c5a3055489522a84c84a690b456b26092d0f31921e8a8309bd47314a9151fc8aa2496a5642a507f3992746546d556bec19cff1852740875438791fe6725e68a1cb634435df61f66d1e64f0b0791b64e43cccf619c7b1e5262949d1fe2962a8b24e42916564c2608a594909295aa7910322a8b5288b6ac8444852cbdae214a6103379352b2c136a9490b54f63fa555a1bc9ebe438a4505242829051d4813e9129d21642cce4393335c43b14f6244969333dc8487298811026f0ba4394c633ea944c493c8512ad1aa0f26721c3cc8485a054a2253a0c284a32d5414439211d51219c8748a94a695578ff0faf91f68124c1ed5e2743d90b52a04fb0554b2c1f62a808d1498d1087770e211c633e8851eda2344674d24a1861ef92ee4964e4cc92b467f2b1a24ebee0a1bc1d9f492912d10d13ecb6d7518d11f6808d12196c7d9ed0e0a36b5448ac842e87b3e8a3243013786f4bc8a99f213ac743ee624bd01ae9524bcfbb79270e65b1ecfb67b5499a16465f64ccfb348fb3788c9852aa888c8defb22a8b0fb39b3e42a556a3c4c51e3e92f9e93d93890c9daa465591829087d4651d4f64ea5828a4c65fa4c60248555565278a851244a930454884d3cd797860c152125a8ecd46a94d82e4e4e6f112574993b35d152a43e91e9bc9c2e87cc85122b1379d8c12544a98a548a918f263b93a4e360bf0f122569532f0be4292a2566e6718a4ddae7f0c1448fa244fe0dea93046b9fe42485353f4913e4f22947f8298c4494a20ad74a8854158a43c714052154a4d960fa6087f3054b21183051823167a30642102aab052126b2b8292d15b218a9212436325b2b8c8952b4c59b895354c515aa9879cdf6304a50c584be4a0a324ee723722a29452c5583212127d91d5449bcee1e1cc39ab65e5111d0c6398e32f6b9f653e1e4b452c24969970f62c144bc82c642fc3d0a2322fc84879cc85569e516a7)
(br 60
(packet 10 9 18 0x2e4d52b4859fe4f11e53a9e25509102cfa1a762bb0b3fe66731622c46935ccf2555a46d173f54e85182102b9488b92528b9fe4d54aad908a72e4205721655aa52ba1fd3a96bfd62304a1b5e7b2726a9e890a9519b78d726ad1a48569f525838d54ac3918c94c6c4e95aff0f956cd4ae1fe7d466661f4b18589514a7d464fd162d108e4aae43591e29512ad30895162d10a57eae4529aa1ed0e3e51ead398d11026ba3c2c4f6379333fdae3e46f47ab50aa32328386bc2d193090b216a52173593881294528af0b41c60ac4529833d135b0c84478add78c17c986c6485192526a90b5294d42e6b2715a294c19e8a52c45692950667071630bb38711032730d8cf61833d1fe7f2426a9f26124f7b31885cdc7cc5cff0c153cfd8bdec3f8b185c9c6a895268a51aa895693f4a458a5317464568f7277e984b649d0713593c2c4952785a333316283a7a20e57909497e96c858ad7ea6a6342b2c4d62e8c93d26eb14661242d35466664cc8bcd499c664222e7fc6492a32466130bb78cf3fc5692d8bcd47f9353fe431921243c2c4d54f8ba6efd3987fc649eb044d6168c9198d87526af990ab456a92fd42a2c9689348440c742063b191c50a1b49125a90cd410a3b191167f0da3fa554a0e32d5193d1cc8191b93a16f921642e0e3e63a85196488f6cd20e9d0c26896c4999668a168c91953a044ad463070b6589319c3398c7f53a948ea066689d46d1d9389d14e7d8cbfd625052b28cfb14a8b0de4589d38b2c38893295461859695578a71265d2544390332cb224cd6485070de593ec85d64511feb138a747f9453fcd683820a043b404cf41d1ecd5cc145293a2c5a249c90a24589f28512a6b568669f6282fb5cc9e0e344cd20666a0a551c4858fd35502b12662425d26a928e4c242c95484b17da0ead47881c751946c4094b0714a4a9724cc56e06324b5fa464c114a3fd0ab12833d14a950ad296324a93d9d9cc58a7b3393bec81a3a215635b538ff19e7ca9cd5294b915e14ea58cab45c921568f94788f14a67c242b45d52cd54f6f1728394e2b4989728f10252872a78c8d2464bca9c5c95a8f7e9cc3fdf642d1e2b447c6467a3a56bf54e29c539a4c168a15161a4fd344a71c47d24283dac164d1669f23ec8b53a04988852bbfc4588b53a9482a321a5164a91922c8524e1847b1ca554a1c562c1135669f2184309f649e13215286f294390ff2b98c5b4287f98430c9c308a73d8e452b552a3e43ebec296327e98516ad1123fc61388c63343191c318476695cb646516af0953695a4d53f66895151928c193a9492ac5fa24e309339aa9452ac63240cc127ecd19b050b2688ba7fa0e56ac4aa3fd0538ae59649c278d660916334c18285d52a0eb907e458c6839f20d4ff3889d295075cac4348fa204fd2549d22482a3ab5c1d728f2bc5acc63f52a1750a32cfd10b1920e1cd0a71588fd5ca9d270f)
(packet 10 9 18 0x30a2c45a8c710beaf21e9d90143e66a90e2214fa49d2d28c7160b449510b4a86122cbe43c9994643d165f62ae44a8955790115483b3418b1d45a948ca55721d45ca04710759287f429f552cb081958a50aa7319acb3d9274cc2753393cac8b2728e9414ea670b8383e972a53e42149d10c42a946d95a4c368d14ce161549db140b54a3eb46567b19a8592b9b8b9878d1b48617cb2d528f127689214a8cb18a9108b6287f24d3a7114a295969557b5c548c5849821f454a3e361f4d64653b214b940c608a9497161f53540e5626ac5ad9cc4ed03959038d8733151b97b5c4e952484c1c38a9305732a28ea572f8191b1832f99bfca09a295a423fe67070c217d3b48436c6d820db1b7ca0e4648cb150714aa9c6c99925499571c52546e6b2bafc9c4ed211cc39a428da3cd15499793c3cf617c81b5c998c6a51ae95102a6a1e1b49360b148e88f1550a1ec633eaa596a722a1842aa754e4b4525533f14a54c9c2947f57c2493c648c895c2d5e14b273eb5c8db448f1222ba914eae48d8e62950923e661fd199d91b7f93383a9e0a0d2a9152890673e46b53a042e552a51a2579f48a9522a51e52ab48c912568a754a14529a2414ff13aa953925555812329690aa5569fe423f4409fc87b4417ce68283f9354aa7242608716aab41b54a1349d82ae52a35c52cf482aa42a67e7f152330ad0ae3fabc8ba32ff25a2966ed74a8af25a57cfc84cde4253d838296c608a51f4549027f10a5d9090b4642d98456a152a465070da42a833782d8c4a8be41dae2545735c8e35e164643eb14b920aa93585f2bc2a60a90dfd4f0a99090b4acfc294d54ac3cf733658f9544730fea546452b04398ea1fd4aaf15ab915f3d0335c87157c15162448510aad25a42881304689830b3da544894a2bc9a7d242548a52a572304304ea712e58a3555a14aad459ac4e8ea45516244e249ca54a89d1f55e22c22d4b175c97c528a57e8674e8b9548198b931a94f956a3d46fb))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck9 : ClosedState 218 (0x6001008010000000000000000000000, 0x2000000000000000000000001ffe002282080400000000000000000) :=
(br 75
(br 57
(packet 9 8 18 0x33c2b8fe38bfc67ae45c8dc969527e8cf5cb442b5fe530710dd5a34457878b929c1c348a61224d318fe4a8471c4a52557243d0707aa568a3c7d87160879189522949514b070ca5692a1949512eb6470a52e87156becfe174312049525a2b68e4b5477f9fafb678fb15a938c4649fa3ed0714c653f952950ba549c47947a9c3192a1a2951f663478a725466b44858a72564e3460e8f3f915464d112aa77fb5c45cad538a56893329c7118c7d8fb53dfe121c4f22841b266d7062328f21b952388c62a46353a3e5e2268f0ba258313d8916aa9cd1678871e4cd14e3c8a728626fd2a5fea3053c24964245693184c3c53c9d9e29cad7f8a12b460860b3d027fa54479821e450b255b19238a134444d9e44dfefb0594a9426b142689590968f23289a446922e229d55a3115a5099a35c2eab52223ca10a13e5f67518d442549da9b3735ede26264c9c2e8ea2448a6685d4acec81d6ebe49d4716c5d20f3b3ecae44cfb1f6913459f0905d4a8ea539aec13f8a10fe67b346519e649fe33d2b848eead38875354479fa9554a0c308d63fda243c6b5c8ff53838846ff14ea16a86b284d71fed166a4c498f241daa43c22bfd5a10e3dab52a25467bec94b2428502689e4898fb98a3a4b4cd68889d0c96a3c87bee2f5922e4c65e6788bd052f87c95fa28e909fb17071205070f21296a2b2f14a1c52acf0ff3c8691c52b8d8c90745c8ba826312a710ba525633b9151ec754148a8a12e686630c65c9c51f2f0d2359f70f33e168b)
(br 46
(packet 10 9 15 0x4ed711ae3ba9450a9245c3d8f52b29102508a5128ff0f32fbea52d50d23d8ee1dc5c9ecb3408a7164349dc2c9e54a28487bec47c0d0b4d1161e572295ae14c6b9ecc122c458d2d5408d72cc742451e7d8fb29e1e184879e51623cfb5182995d1729c53b5c9694e1e5f68322dfe1ec34a54a164ab47da2623cb6114be17c6b2586b6792743c5f4b48784efb0ee115823f599130a11f8d65f0ea2f8879e542a5458911a48389192be48385367a544fc850b2cd7da0eb935cf6245132264299ab91aa87a8442b5d270b0934dc53b5d061270743d6613741c246793b4b2d88b87753cb45393b0f206968a78789397cecd651c425aa3b86b29d0616c96a8dae8f14e5368e2450692c3df61847519307182fb09eb914aa70d65389ed73d84f0f243d26a104f3ca9c2c8593d87b5290a9114a4293a2844ea3c4ea4f13979432747b67ae48b966538854588b358a3bec6b102830858a94e214ad29ee68b8797c51df6d78c8911f67911e3c92243d07669ec478f2668be8b20e22d9e878591ac790f222a8cbe1e49352a8444e321e440a3df633c9dc64f641c4f49ae449e5e3089d1499695b94cfc9394b49e4b0f7d86110f66a042f9e49391e50e1fa78bacc5989e4251ed78598c3b89a22efb06e7b082855388322c75106458eecd5087b2a30b3ec879f6cd5c841204949e44190a3ca9c465064a59a1e612b9172a52289bca43c942a52c9091fe2fa84349727b0ea2fa2c35972b34a8cf49484c3c8493b1901b4a82f4194649893358833aa8420d0f7d9164985f3589522ceab30fb2cc7b4a8b91ed02a7158a5274669d45c88b4291411e5322ea75984f5c850c248494c7da2d9a8131bf45684a1a8952b53a15aa73194623c64a2c952321dc6b4a8532c8595188491506ad3485f2b67c9030911efb0a713cf6ad14e956b8cf0f49320e8b1165f12d20ef97d87fbeca63ed46114229a5060c65f3fd16ad25e11e7b1ae124243f0f7470f7437d9fe1ee16d766889bec49cf287d24526cb092cb210a29f9193d919848fb20cf2ad1f68c9260bea13eca63ecb29d5c9c43187112261358910b653478791f2410964b46221845389a4218564a5197fa45f61ac7fa12d52146a98d4e12596bed0940ca5b2442c64488b64298dae2149125e49c8f41d138b8c30b08329d13488cd45d4b20c4294f132f9170dbec6b96c85a0e53821beca719a5b898a76b8fc6694b58cbe21906334b6575986b94c4e9ac349c4208e28f0a6489ae951fa3ecc1208f2428a511e42a04d20c72d0a518c84a565b276ba9cf613a5b4249291385acd267f)
(br 178
(packet 8 8 14 0x29ca321e930c10967956b24478f64588b8e93a43d2664c642b5f629c4eab5fe454a70eacd648ad598fb3247d992a70ca953d87b16660a0d267f14e3f9163c8ad3a85ca75a2fd08a9d59a7e90545cff35c87a949514a6a9d4694eaa43c94e508a91ae5c8609ed4e3d8e9aa4a8fd20e3f61e07a4a9a48b966321ec7d9e43abf51645cfb51a94418611e64a08a7125479539192770f2321c61e5f45b24464952e5857d94e12a5cbec3b9e50617c95bf51945bfd5a1fa1448b38bfc3fcd13db5c458b2acacc35c9dc4c89a2f3743d261732133dfe651fa4850f7f88b64ab59a4719e45434a74a219453c3ca352829d8315212cd648538a73ed06459e44ab247d9926347445a069d8c88b88c9e4d21e522ad1a2ac9fe6ba7443acc688c9568d14a864a32792554e7b3f8329ae35d669d0d1194d53a9254eb355231)
(packet 10 9 17 0x831073314729d6641b5c67905346765b13a6095a2b46a93a812e651e7ec15994a29c99a9546fb25a839ae1ae8f539071aea7c49ec3ecbe478530a6d73d87b2e25c88f56bec3c87950973134590723cc91844e92d8791349d291aa4e8c2819fbed670b16653859a053a40cc956c640f64aa9daa23c688a76a8eaa320c9a23cd73563a494d73fc879ae8b9a275668830ea40a4ad50ea7b4eaa447a2653a3a35d3a42c8729d9249d494150307556c546ba26548ad7dd6483a2e34b250634429ab4968a6950692555aa73d9fc7c8f95688b11e45accd73a83c994755088b0d27b4a8a725489a1281a0cfe25a8eb447d92d9da543b91d2e6275d40dfa1ec6ba55522448b8be4d0f61ecd58b87b0f32568b34268ca458d7388651043097ca16a9d4538633ed463d826acd8245d193e5168509a0c2752e5fa304b918319418911fab935cf695409091166bb3441916509250ee66a0cc10be8bae88799a1d116751c6924ec84a17250d73ac55f2ad0f6205fa45d8215c47b35168508b1067514e268859f9a453b5d5a956484784f23cd27719e184be7910947a0a23df6b9232d70ee42952d10f209afb7c87f14d2a3f483c5d722a5a23f52d45c9dcbc3f6b28bd6c8bbed0f539191a24f1fdae7b04a9d43dc3c5f568538e843c8a4a8f2ad0b940c763245cc90f24551743d0b40dd450c75fa8b5283893b8cbec8ca0eb9232d722e8ca0a8e87f1ac8c9954a2b572103196ba9c549fad1117b08d55492b7e8d5216a244c89c3c93bec6a9af193c919232d720e7d9431723a48a9e5a8312d9d95532656204b98ca2dfe29c910f6508b93e47b1fe3aa51721fc91408a77ca1444e322e4a952bf4509aa3d89e345fe2ce1e43c8b42b35262a45288f328ad25efd1527ecfcc3250ca28cbe1965aa71520ff253f65ad10694a966295463f50a07a56c64ae9a2fd14a568f2313086320c7f53cec298a528da22b45f28e2e294d1554518cf4170e33cc33b219825b10a3fe2e415721fdae43c54933aabfc478ff3f50a5692a13431254475fe6552cac96a2a254513f856c65fed753933475173f4495530509dcce0f0f689ec959ae35d264ad2735d6635d2724ede23c5f0c62facc9314249cccc244c95a3c7b24e2f0b13f7e95235c5ca3295409271132a27f2bcfca58d11fc3ca5a0e9393f41e538f2c689a0e1833121642e633f87d65664651313d461a22d8d11dc868f529fefb0a787864bf47d9257ecfe56838a79d91d42c5388529e3afd898a7465fe455074f48c9f6fd0e22b871498bc831138e85928719252fb7ea943da544649641c8cbedfead5c86332464a0c5094e164c13ca9442d0f64907529fead2542b4c6712f8968bf3324c899267dbf41c4ee5c8b344cbf0b66a2ef647))))
(br 80
(br 57
(packet 8 8 14 0x4298c97a0e40cac8a885b891525b074a89522f070f91f88f254878bbed5e415434de5e254f90e2632773722ab8bee1f0b2567d88ea9e1e176123fc95b489529c5f9892d2b52f24220bec15c81a69654b4fa56c3e2b1921e43dfe3fd0f14e1f65a23d2f9b90b87c747f94e29df6af5295315e49682fb1025050b4752fa9c3e2afd11e214fd3a8ad0fafd1fc861f4810b2579fe0e2143f90aa72bdf2494879fefd07d7fa9cae1d433a54f943a0c4791342c8b8787d289371170f0ba689460e29c5b116338b641e1e3f07e165faff14e308d51645d3f52a8f0c26a9fd4a25f2524b0b1fc538d12e9f5f29324e2ca0e16483215924147920dfe23caf0c947bec2b51e57c2c539922d8d60c28f8597df2a3)
(br 73
(packet 8 8 12 0x41ca50a77e89d09d4abf4ce2750720f5f38c3c4e851358a57e895274cd38a3c4594a12a4b478e21966e254cd419fc4bd074de86474b345632274d17e84aa95070a5338a58cc3c52a3c2599a35cfd5289d21232a94cd4788f2cc66a0daa7fa786c0f42c9fa671aa1151d0ecfe169954a3446aa9484bf4529aa38a2d2a29c21c1c8b20e1448a4152a455f27f0f24590b2187908b839fca752b5485a8cfa0ee3ed35210e2909445c8ee3c81d9fccab36691c6ba7a426868990761f224ad210ce8b0ce4eacc25503158c8fd217073e4539023d3366e3e4b933442cee53a949d0a7308ce2ca2e1e1542ac0d0725485ae4cd2951e33493c1c3c8957ea95fe5d)
(packet 10 8 18 0xf92b45798c870a5849fc1f52a909774dd254cd0928eb8c86ba2bd092ba7d1ff1d678ff53c7dae75d98c643ed0e44d090fa4aabcba21f1a18c31ab4648a0c66668e976bb0b14ea395d1f68785d20a554afd0be33e5643e0e3f54e14c4b18ce218d1303e18bf489c2c8385f3f54e6714f1d2e90f21f1d12f41e167ea3325256839c55a07e438fead0fe671437ca427ea332524aa70c2464ba3e50f4655a1b0fd3ea054a17ca50be41d5e17e270b19e8c8b22f9c48c8772e81d0965d52bf452820a95fa3890f17c6133c7e8318c99cba7d4ac5483a26205173251e1c45b7f8a514aff1982bc4c87c1cc6344951448ea52a5c88252545129497a2a6489d83a3b0b0ff2f94d52c64ba21cae90e568ba44c9d1752a4093343d4b1914a232a58ebf69e8528e679173fccf4be664ae0e2570912140881959fe18e870708184a42cf2422427140c54fe15efb44c495f70719221442ae5024722a998c958c5f252a9c1d9e41c96bed5e33c9bc1e5e5d8580bf41154fb40c55facd13a42843274309028f6ba0623a8b2bca094f49caf7dca43ed5f317e87d0ccaf0be8da141c516814c6321a231564c90c983a068ab5c0d8623f52a6aabcfe10aa714eaf0ce478674309d578fa2bcc92385d29c7906722cfa22d3a7140c643e9aa20ad110d1e7f6785119c6a90a7f0fe8d87510a7f335a29d19a3ea2ea188ca0ad78dabcab8a67e840c5487a6ecf8c86486119c627d274fe8b0a2938512328b5788b49d9e3f8fd1fdaaa731895474319ff291ff310c67f90f3fe6267c6464a32569fa2b62a18c6715a790f2fd669fc7f8796785d23685939fa464fd5c9aea72b8671f67fcc45688a6315a7143a0caf88510a95649210c23393a952b843c7e852961747942a2d02214ad1aa568c50e4ed210fc551e464a0c43d0a7705752e5e0fe1e8b2394721c46d06610ba9d147879f64190e85318fb0fac910a689f641a1c44c31a0c42a1eb63465a22d933f13b53a2a84895263152764a8c6a752861215930f15a22d4e44ca73b90e22c8a9dc31a9e1f2f7e881b3416e4281ab443df6870ee21e83a394e20d9e46cfb43a14358850bb19318632b8fd18c3ecc635c3cee9d939251f6359742f8668c8cf7d85f49e1e184f914a89b448e8519e4ee1e22acf83a2c33c8cc3e3a87858831943ea54158fa19d294a8f93f50a750fa4298c4a95a3e90a254568c5f6870fd23a36485161f4fd4a8953441e4c618daa310c267895466eafb43a941d91b4b5532b4857d8d717ccf418634b43cae2590fa193159285f22cc996be5211137d8cf2d8a5232958d90b2954f96905908a581b5440c833e99c634711929c7a818a73f45f22c8e2946697ca70be4e9277d916276a249a79093f50335c8719e43b349d338d13ec8719a2a99e4742a04feb310635879539072cc9bb3e763e4b38d83ec54b30fad77d83ea0c4ea5e33c8f9d9ac979671b15e8396629daefbc7859da453c55371212b51e20c7d2cd02fb106568fa96a6ef91066886359c14428b229c4188553bed377c96629d054dcb340b5c67c0ed61545788610ca77dc5c35e1253cb42fb559233c8121c67a06569c5fe08521d9221442d6c42b24beb315a3a86b2143ba4e47bed03157e8cf3542fa145795f59833a0c598e28724e6b22d9e354cf64a0429e62204a722a7167bfe3233caf05238a325f03bcbd169d045344be4dd9e8510a309a28f0af2e8af34477668af1dd021d44eabcb9478c4344c92f94b4ad5e1748b2b51e465590be40916c94dd0a470be7c8cf598b37da1e16a3)))
(br 65
(br 140
(packet 10 10 19 0x598b354a743f95e59a543f51e3d87b35c96acd522e52a0f6b31aec14e867c845716646e92505039098c4abf55a3112a568ad21ca211ead25438a1d9e29cd7609cc4164a2670f267057db2c598912284295efd4a895a48348b34e8ad3c95c96a422cc8ad255a164c12b53a6313a5686915f4d4abf462354459ae1e4522548b92a743d982354c14e95efd07f4aa92ad658fd0fec115eb924460a9ce63925a4b6426a90a059c56e642dc51622a7f1f659896abacf3e87f31a3d5a575132126ba36458c1259fca49aeaf1828519e84831aceba19e8f19743116b31168d98e92ad4888b116cf1666bb04459966bd744798245c853a32c8aa06cf24a81ca4678cf7d8cf59c4c3d982579092bd72fd4a97433867398fd478630c66724e818821acfb23975221ac8b5192b1f7130e22b99f2724b0f8a832aa4f64ad41103a6a449ba8d8219c4798ca31fa16e36a887b8b8874761ea95987dabc871225d49dc0c99d762a8f6b8cf0c6388fd3e8fb1f5828b11651952b332daa23c95acc96a1219c7d5786086796a4566474a9474ad5b15219cfa45c3caf0c645b3d3a81236678cf0c51e22c851a52a2069518c15cfa548857e8850fe955688551c9c244c240cfd3f87da3cc623d0f17598453ec3facc6799c40b041f6cf2cd021ed528f1022bc8e304e68b0fe1fd663d952d511ead5385f06360abc53a3c51a15aec90d210e761f5092d83ed3d098d9096586924b2b10e84b2e2e0e29d2a4f619ca98a97124a2b06c849a442a4434b2ca5a0a8490965b5c179921f52595c5c2561240daf151ae486121ae7da8b04fe2743e9aec10ba35c958ac955e24460887adc5c4ac249d11747836a79f48d8b3102c14888f304f23051b2448e9950a6aa9c33a3a7ea363da2a46caf4a93ab92423c9821ecb92128f4a9aa4eb2e1e930fa4a87d32d5243d410a787c76962755522ecb908a32f8a72a49509319c8bae9ae7d12b2d12a174a345a5aad8a871116b91f64a4189e55a0e27d45a9d9eff)
(packet 10 10 20 0x1131e4fd10a459faa723633e6e950f6929fa0cb156690a6a8fd1ecb34aaa43492d54c56cccf69d8cf2a56615d160695695c938f61e4b9568f94e98c1e53a2e468d052a53bf47e92d4a9514b53aa91891514e5719e87398b0d0549153331fa6a89d10d1f17659290f95694e254ad488a7255fa2547b54c54489513f8d1255fb092823ca6e52c4a96e4e3e493c555b131331af1b8aa269d87f2a4b621515459674f14e96913455fa1a49511ea7938cd44d52732924f53b9f98249e66cb25d1c4595e5688b27496ad69ba8c458954e87b51cfc359465389d29c53c568e8f2363da2eaf053cb6268ab3dfa4943e55a53c252d1a23054efd19e42513459af4307a3caa2214713f4355fa8b5394117ccb3441959f434ad64fe2bc53a3c518a39f8a757bf45398c2555a3443c8a61f4c6ad7c87d1c4633d89532c4e85f32d22635984b15a4edae3da3d4f47939744e88729c57a7445d0ce223caf15e33caf4591333daaa70b3146c193a748a9252c9a22cd1b22646e52593465a957e8710e26521c5191475125479fad51f259a7552810814e913a184a99667c55512bc8aa2645a9cfe1227b29c53a8d52ff10918cca18c81a1283a2e7f3e8fb22c5f10319cae7d24d2a1e48711e49ceacd215461a4fd24a611f43a9fa214fa7f0cd4b62a3ec7d8393d521f44f2147ca0e41cfa42a3c3e87b48abc818af1fe124293b0f6af2763da3cfa9310a20eff23c8554a8c8d91e498599f552956b87b1e4730967f3f489a2e838f6a919e35d1e0ce4508a7c91e6092cfe18c31a3d529115e0d922931824a4c28b25a46c8a1ecb35052d115fa54b554e0f2218459247d0ea79215f23e4309e4627f3f47c87f3c87345a9c678fb438711a484d75faa30d623cea428cf39a555ac9081a454e195266092530449ae53a23d0a23c4ea4d961f4850873eb44b90f63988f42a9c7c8ff2bccb3e8ff42a4c7c8f9306124b5f65c933305969d3889121433cfa95196608429f5669d3341c54e2152a66b2453bfc839fe2792d95892a9e7d51c8528e51d379dbe4b610a7d0fa7cb46363452142495a5b0730596930338676498d4e23c7ca14429ae8391c83a4a42b2d264851313b93a2648596b32459a304cb0fa32cc6b3276215663046bc1d96932426bbfd3b513f8933fc32ea34d1262144787324592245fe7d538632549365c1c1ec733892224d0a2051d24d96f924a3292a428934e89d24cc93f8c90f9a5a3c49a5a4ec9d2183869344a39f44e87d46d92499fe7eb354c145387d4890a3ed4134505174854e8932144994768a76062747d2bc8b90a4eaccad22a9695aa76084b2e4258dc7d24293972af1fe8b22e9987d9688f9d9174b5fe2743eb064e205152149d5ca4cad2061e5263050a56a9ce215e2bcad2162a0f2319f5664b44759e6930516a714e579096685d164c12bcfa46d251731542a4ca99254290933d3193931212a9c9d82126630b3689e468a1cb981a745061215cb315e3d15e458fa7f9d4a6c9e624c6362743993a6b1165790e7510aad9288ba9b2796a55fa4cd070fa912542547daf84a86e2fa387d53499a06f940a3c7e99a9693a9324a4e887358770fa9123d0250c9692b15a38951fa4293b1749acc27a8e4ec7723c2593b4759a0e7fb448ba3a908b32689d8d31b3f50a3ec7b0e60d4851ee364b0c2318ce41d0a913ea9d530f))
(br 100
(packet 10 10 17 0x22c4d10a45445252413fcf44588b2c885c254f26cb43188da5b493f9251fd16439f443abe44c82fd1164384122c874088f3c8795290a1f64897d6f12584b3e4e46cfb0bf1722e81a36850be8b14a2051642bf445cb61605c11659969faa521632a31f63ec811fc7d9d522204989351e10b197e88f16c590fe47c5e5a076349fd4f0f6479f6913eaa47ca122a454d243e50a29092aa69313116489059a294857e9494fc3fc9c3f8a5130f63f49e13c530f3ea4c8d9278ba0e49c8f2b27f7d835a147f4591712593c1e7a217070aa4716c548b64d2169d89a465272da1f0927e4990f170fe44e168b9689e9fc42aa481c9c304ea0fe5b478cf42cf6fb206938fe5d3ea548d8639282dc94653f8fa16d2a3ec1c9f43f8639290b3ea455e52c60a967721c7c9191c5823dabc7ca3221737465096092d23284b04929f2348e4e27f0633e94a1d88519a999f6962167d21482acaa59b8a92152d1f27d38a3c528609c460a14839ccfa954989322aa91261f25b3195224c3d9e985461647d102548ba16cfa2cc944b4ba10a2e96cfa9512a424b62393c26a2e4383b1ec874a87b215465f27e4aa5a4551b45e9611c968773ed2c9f2f59b5c1fc5f1670722c45a44ba047549cc0ec2e98cfe43c7f54acc67982305027e8cf204fd30a2c2e982408c218c319f6c1093becfe0c6658c97566910aa0f70f3988b0f618516c123907328b30d2c11fa1ac3f8c91c3a46c57c4d0f4c51941c96acc8a1cd1b1edf2933e8730ee910e68da4c3ecfa29afb54522459fc22cfa1342883f499f48b190821a4791052618bf54a11c238a5bc8694a5664799c7dc5c1a54a898cf1fd1e24ca5136623054b1ec8b1fd672d1261ed091c4c1ae89e4a6062067311e87a4cb31e9f4608aa4b4ff9587d2532d25a55838829ae4bd5f83cb4fe0ba83cb43fa456608f2b1ed27270e22692523cb33eaa52aa70fa0fa7f3c8fb428471f6319cc4cc8a850821068efd10f2fc2c18a921ff498a9fd1642d191fa8d914929f6f910a7f9133fd4a1e48b9c41e4af4f3fcbe8b166226ff7d83145a1d4622b1922a7f2168aa3246516a30a614a124767ea2c8e1cc5f3f875174929cc3f59a3090b0f647a9a2cfa28c73349534bcfd1660f4f67f3c9648a8fe4547f08e28e4a61a491914cd20a67f3f46b8e641cfe1cc459fe5b493c8c443c7d8f3273d94917c858a82e9e4851c8531f43aa1439947273184919a8b22e459e485a4a459f4853fbe51e3e47c97c389827e8c27d0c2790f93e8f922cfd3ca3d4e252528be478fb838fb40d19232839c4fea70ff7d85f14afb3f93145c879831323c398fea521e2be7c238c13890b378c92f3ed3b44c5287b479cc9b8ee5f85a2c14c5b528532f90e0ec533d8453587b10e45e36694282fa270b0f7190f68545acd2aad)
(br 60
(packet 10 9 16 0x6797414cba7f22c8cbfc464b93d885be47ca6e3956666484b95ae0e8f116af1661f3473d90215c39bfc7f9fa850fe7fab5161ccc123c1e9fc60dac2ea52ff1f2ad48a9c2ccb98587d2b6327e8ff18c56c2cfd1a4e63fc56c2cfd428cb0e72d0c7330faaf438872b456be4af166a715a33d4e7348a945c8689c6660627b65ad60ff07294479727b578fd15c6793c8d90213c1dc4c8cb2cae83907529fc424fe33c9e1fccf839dc3fa0e8f59a7415d0a42d1e15e8b13385a16b23e5072bd02233491fa4590e4eae4d72bd4a26296c644393a8da523064e717fa8c3b90e45845accba7f8fd1f67e8c48c8f91f23e473473d9751e1f4b9578391963f5a241cf919a7ca0ed1389ec47921204f65cabc3451e8705d2063a174817e91d20e7b31acd3a2047d95a9110246cfb489ec8e8817e8671ecfb31a1c7f8723a8319ecff428b91d4e68b122458faaf528cd184529649094a48582304f98595d7e92129490b047cc2cfd3b8c13f4f92b9f4938fa1cc9d1827daf9c4a699a4e8391dc851f496c2df28f14a40d0b6690722887116d5274b216c8f21c928b2a784b164c13b90e2914b8392f3f4d630493c2d073b91ecb3eacc7e8e2439490d6309ed9a4e90952ae5262632523a52a04d12a24853b608e2484810fac1658b93d8fb2ba7d9f4aeab43195a554887c9ac7b47c9c8e8b3428e20bc5d1c4fa24c67294ad489161ed1e4c4b324c7e87da6a9498949a694aad84c654f0f24a499962431d429031ab21166f905765d1c68bfcfa2147b172653e59a1ae5c86540a8c5c94e7b0f61f50a470d729e769315e4e9136a982a3d942d9f62e4f67321e204f62430720e60c3d2621e7d538934389d57b2cc648496b446b8d716cca43c8553be47b30424ad77c98224c49a154e2e4cb4ed1c658679f54e68bfce22931d166538b34ed2629c83a7597212b67d8cb3ee43090499f6923e49329ecb1b1664888f32c92acd3a49492b5ca78ec0c81a0e33cb324b0989b34309025387d204a72956641c9ba762d8f6d702385cb689acd26204409670708e9b9213560e9329d97273f92124233a9c47b3c9394a18acca895140a567f8d5294575667d12652a9e4e29452ae6671d0ce8e8cb52893acccb23e062427d32daa428e29d8c842a8c214cd5992f6ba4c475665ca948e8fa458fb40d46204a31ed3a1f49d2bdae3349d5c9a23109a24d9a1ec40a8da220e42a3c66abdae730fa839333050712b4ce0e4acf93565a6691c599f24b6930f499372cc2ca5a425670f0faaf52b2e1705)
(packet 9 10 15 0x8124a7d117465524256982a74910fa610312a4d1969cc99a4a1f65a25aa952be44a9223887d548952a64a909179382392254a94671505d4a87d13a7721d4a4647f608a51227f298a52167d0ff3b8fe9514a8739abc44cff3f8a97c87f3fdaa4654a46430a04548a97c94a2a454be4e67d232d54785523d0a25b150d796b04a5464a94aa9c308fa68881344fe031bab452a4547ca052d24a7d25a4a8e2d15493142c7c92b271f25053168b3465aa4688636591949552a54e8811f485a94870fe216a952a74658813f9214eb5cb9578a90e640a32a50629395e495527d1823894b8c8d5107414d77fcb4fe54a5485539ec114ba30493a2641d1e5d4892d04f244ba7f9e87d2148c8ba32cee3f83f9750a9125a3fa329553893a9e83a76d525a90a168c9196792d232d533d1e5d10e7d24a4953185a0a91528348fea50cb928cb969f4929253eb348290a910f63fa55524646891f6f2a4586828c857928c49f92587b2cba8a94fc8ccb496a4b0f6592ca09f22552524b0f46e322a27f24b0b43c2bbe65a5d24a428ea1d4ba2a4cb10a548e45d3bdac57cfe41c912267f1f25d1e8691f4859ec899fd52a54eacc478e20d28f2be161f485ac9150fa53c1d191f31314e45d192eb5c35df2598fd4f21c839f26891741dae43a9e4f0f64388f66abd021ac5f4cc6ba9e2760a4b5318bc64438d14651e57c2c689253eaa54a0ba2a522a72428cae5fea3))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck10 : ClosedState 218 (0x6001008000500000000000000000000, 0x2000000000000000000000001ffe002292080400000000000000000) :=
(br 89
(packet 10 9 16 0x8125e9d87e8510246c13429126f125878be0c31d3791d2191321e475aa5f102af15e3f53a2c1f8433788aae61e1230f6786d2b6124bc6f0dd16770ee1dc3c8f445b565a1843ca5a3d8ea4c5699e43cce2050343c68835a14fa1ad5a4b3b8ad09633abc93a321e51b0f2429358dc9445ae61f1d4389157cb92552614c4b22a429bc4492289b441ad5b0910f2f8ce46433c250f11d2e86b56c5497912898896ba14de8b24e9a9724a8410b4de9323c2c8e8da0d64b878794a9124bc30b54354be578d587a9c96943878d78e95f0b45895c741fa245790a19c970b42452d0f85a2cee474949e52621c6ba9c4a8a76bd7c859aa42c33a4c953691b2251542897a2c3e94f45a4d4f0f23622e7e22c8d9170f4386b226a727e8b6a90f1dc87a1e165f08da170f4387744c891f687a2aa745abc5614e8b0f27723a2d913254f2930652a2b90fa45c4e3a2e49cc7616870ba7d91b3ed0e5383123287b55163f10e23ad542d165f10b40479438fb45487a9d16af1cbf47d90f3ec85c6c85a3b0521e689ac794295e10a848f2ad48856b3c5f07a7719c898de225f6829e47d90f45cfb8d8f2850c28785d3ba36af43891226678c27913b258792d99cd5498fd06b3ca4c448ee915398c438952d913474fb325fa1275f0be4abecda4892b3444991c498633e8934c5a25b12a8c89ac4cfd859f283bec7a22d0b3f43e91729c8e92545e166db6cb484af616c4991d9e44cee1dd13a39ae90c642bc5f21c92a5313859f2fb8a8fd1f443b244aa267c9fafb3083ea54874644a885a54db0581837a1c438de950f221e36fb0df190624c529207392063245c89a2f750309bd2b5f7dbf40f5029ac741690729f1720efb29e7dd5c89a0e7da9c7b2d6a92b4743a85314e7dc4c7e4112249632648fd3269e6b07d3ee728723a8911d4848cbec23c1482414d642cfd1bd0e67428912243e69efb01b48903378ea7906180822cb6260de93a24c66b0d63ec3d1e485318752fa1d5a7f)
(br 73
(packet 9 9 15 0x7722c878de43d164790f46c1761e8b0a5f26d1161cdaa91212818fd8e83f8d9f245873339e49b9034569a0d442545332431b2429a9fa82cde3a4b44abf47e9f55d6a87326e8799f090da96b447c8fa8487d345fe0e6fd1f99e8710967a5c3fdfa12cfe11d575aafd0da2466e7f4586d254679fe636890f3e4879b61277898ff4747fa2c9c9ab5122a7fa1e4b602c549c4562e4ccdf0b0967f93d62a164b89107962a1701254de6b23a226d193909958fe22ac5459de0e344459220d4f32d18a3b9a26d1a6464ba0826d0d4c67d1fa4a8731752233cd34646b3c8841ccc6699220e7593e88b414458ce3919e14e063986a213c8731a64586a790c267a327e86a7d248908f48190362d642ee850529e678730e66f2ea4467a32d09f6fb1d0ce1cd163f4c225c9ca3230a5487a3231c84fa1cd22d520e1a7399b8774b829a2c8b8f213a3a1f5a61f8787349cc537be54e3fc438b4648d47fb44539a24ae2e21232939274b5317e8610da7d12c4ba2d4e45c909213e8228b80c7434cb622a8b379151a66d3fbe449d2a45e022ce95406be3e47ea55050fa68ce4ff0b6bb04848b24aa7a29c3522a160c275256829e43ca33750ee29ce6575213c8ea3d8e90b4bc92a6f1323c3ca161e63b352722135f85a55fab9)
(packet 10 9 20 0x1926b1fe4252d879171ce6ea726e2193753b5c534d5878a59dd3329c53bfc7e10cff086d7378cf2272f1f6d51bc8e91729e5ed731c648d922415071ae432f91735e023ee26475770c313256d7238cf19cd719f0719e87c74730b2ba7c90b4860eba95d8e8632a23192c534a3194747c92a379f642da31b3690b1931920aa68fa4a889a7b2b9ac24c242d198a9fc4aa2a8995d45519538899b612405311ce1612b1943daa174611f4338733b9ae4c6e23c9b63afd12212cb3c4c8dbe4da1bd0f3f46512f25a2e42d2f8990fb89170df3d7c9b4c21f66f10e3b8df2f3990f3f4918a89b9842e9cc3997c7e9fc7cbec1822e99df2355023cc3c0b50230460be4da0fe309b60a1247c90f454be979b4ba4b2127ea361fc8dcbe727d8fd4ec510e4a8956aa3a4848598a890627723a24889859f4ba1126f1f6538c443d4e29c62d57e9190eea70ee952324add462cf4858661662621ea74781994c28a0e42e2647226c52e9134647d91e7f4a9b4259222268c9430525331974db1d12a10f19325aa2e9f4c222644a3c89a9c9591d5390b839337f91c839bc82a0e898839947ea169547c3c7e8c58388f8790b7cbece644cd70ee4388e9523635d4b44e17192867d9138cb1444e168ebf453a26254738598a21f0b464fa42d1d7eb047c8b2649fa1f285a324765e6d1dcba1b47f3f47ec2d2a8f8aabc18c8f2188ac844a4be3ecc66d3f8fd42cfa1fcde10c6ba0e630a23187264a5a226a30b10b95a0f0121e8d8724490f2567325c8db5c87370920d45330915164351825f2185f1dc724546122a8962c4c999151f4c7212e87c90f9787cc5512c51fe4bdfa512423144a7e9191f2c58a9220ee47429bc25c449fcc21127fa98911b430a5e87c54972145f4784862697a1f538383092e37c4cff11e897d98cd65740ee2daea4359243290fd9aa42266c5ac9f2730be7c919258ff318728505f2586b3fcc6973c9191cc39a147d2324297c358852d9dc8c8fe1e485898911bc7f9bbec1f52e42b5d0ead18a8d86f06362a3d138c8c518c3790f338d63167b131e48a096951e61644d1b11e3590153c6489a5e478c123df64d61e4e52962c2dfa1e4539948521e33886466161fefd33c63358f26d8eae47fa0e07e40d1d14c31c5507929cc8926e42ce675479821d4858a6735786310b214c28496c975c91923cc12144ac7e3192e7d15e479cd4e1f67522c0ed0f53853cbcff4b9f445a264248490cdc4f50b2fc1cb92364250324a47657073f8c149d1b116638786d23a45902b96788b25648ac64b49c23685259074ace67f43c938963e91621e6722d72cf978cf90a9c6792f18c818facf538d10c6a73fcbe1f6855ca5c53a12b0853bf44322e3a474424ae1624495a369397246e5e3f62a3c7d8d5478d54b89720685a3c3190967a4e3b97ab4d643d210ba532425cbec7fb5c4a642609fc7d9296b9292761b92921116d72f91d2b27c97d8233d075ca5c488e625c84a2c448ec399f47d8e6673182fa1502a70b639abcf21b436907309f4299cc878be398c243cda21ed542dfa8b0612325f3e9197ea5c17c7fa5ca7399193f464862450c233d2f0b3e9746b87f33e16751023f5164246122c45c2d1eb9102299fa3e9aa12d0b3ec7e9aa7da9ce616c83902d54799eaf4a91d23b0b0b333424859fafb1a23fc85cdc85a5516c124e3ec7da169547abd0ed3)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck11 : ClosedState 218 (0x6001008000400000000000000000000, 0x2000000000000000000000001ffe002292180400000000000000000) :=
(br 75
(br 84
(packet 9 8 16 0x43cff1f4950c32b12d9cbec1a67b3e86f416263992549c7324b133b9f6a321e1f4d307f369173e9ec359a52a1f490a4a0e72b829ee028f25a24e613693a0df0121ed182868a76421ace635465134614093f07b35a261b48129cb4ac9029d12783a4250d25899130653d9ae1e4b60ad104b1ce5a0f64a65ad14e83acb46d1029d82839cb468a764333035c3ca3a16879be2682becee16c5323c3e51e6121e49642496029d0f9298492691e87c4c4953a3aae23092549e02125a223c9390e421bc438993c3b84b096492170513393b4cf612cacb461e4c4d11dc298ee4b1d4de6b3e8911a35909126964379d4454f634435a44689ec489d5a66d09a4a642125a225b21829f496bf52acb1152d92a3b82d86335cb43190ed3278fb7f87dccc6b14635b4d1e27437cb4750c27d12d3b8379f4d64993525af992c8437bec3e9224b5212da5596d7151344ee3d90145d254090720f51204da195fa1a2931057d8fb328da7b21d3ab9)
(br 92
(packet 9 8 13 0x304515243c89649ca221529998f62527934ab43c9374e516204f6349b4408f224f019291351c7480861232465f6c14292f22c359ecda4fd2721f5122ec18e85f232fb41c8cd4465c055b0b116849091ed2a50cf21eca7a8897cd42fc5d821ec496274307b28e1245a3e3226b1328c36dc48cb05f642469286458f653a044a94d808cb24b13a1c648c89a994691eca740bec56fd10116513358f63044ce0f4d2761644c47a9b0b9a88b0d245d0c3c9153799e7f915424ee4548b47c4c349163d9091beaa2b47b47a9e321b479164465830b242204de4251e7fa8c8288b0a745c5dfe7b7d98c858931267b0851827b939ac40da2a18fe5e24c979acde22d513446893b2174732e0b5910268881829442188b6792f3dd0d1e4853d13b2912743256415163da3e0e22c465fa1455a415513450a459ac3986f18cd68f5381b517154643f5218c8c14862b772323788b7f9ec5f482c9d1960c2df6d3)
(packet 10 10 19 0x1073fc8588abe55b4dda7330f93f5079f9197fbec484f906f51a0622dff1d11622ca24d69b448791d3ee262268e90f4f48f2d0d2797e94708735a1642cfd37cfc2590e3d92720f1d68873267154249b9ae431f89308a6b37cbda6cb2667d8fb7e8fe28d133ec519056bcd47f6890922d0f22622b317d8f68ebf596770f61ec8232c8b10a45b547bb9827cbdae45c8cbecd715b6b95b7fcbd0f0d22e8e64649991c7ccb42d3ca4c6491d6b8cf25ed78ca2cc6226c91af2d0cf0d264a1e6794c8e1928b3ec3a3ed96792748ba260c7353c9353543a650f66483523b1324919324f2356927d1353ca05fa095c150935c9c1ae564ae0b0707d12ce63191649c2b18c9392632c963e50a3c93cd72f0e64266e9592d115379386b414964249dcad16455377db3da60d69ecb4ff45c64a0a2e8d11ff2d35cac3f5054064e7fb5c90a0afb0fa6ba0e24239a6eadcbc37a6e1ce5f2b359197db4cfea70f632e5e354979f46a8a1cbe132d25705909090d7969944594ec90ff7d9334fd967b8a8fb43c3f22c398912050597b4c7d8fb4d502cb8c86149d1724f0f0c28c9bc20f3397b5e1641c4ac6f35cbcd135c539ae35c68924ca3a8ff3ec53b5c912e9ecfe4bc6b233150fa308823ca2c2e8fa4bcff43c79359ec3ee2ad713b9f93b49e1e13c9fb4cf6cb7ea54539fe478f23ecd70b279608ff2568f21e47becd74887910c6b8fc3c83c8866909ec13dc3d9626a612423c89564c04368f7731fed74584ae660f8868f35cfb518610c2950c2428faa322e1f51e459965f04d488534a8fb879ec42b3e163fd0b0e6cb10f3fcfb3586d43d4e7b08f80879538a71ad172f07a8c8879e52d209174543aa1287cd582466029507e10d1e6b9f6a32623d8b28c8879f6513a8594a919254852027b12a42632cb3487b2267d2266922653c05922b7e8591844f0d6478cf3992d92a2f1310935842c5491122451824798617070d692b5c489213e437a451e1ddfefb11930a4242e0e6b890bfdf63e4614844786c465ae0c2914793e4a25b2121296c1e023f4fb1fe6b8fc34a3d4e7b192898c93590a29c64a62613692f0c4839ae4065e3edaaff1ec6ba9c8386cf28b31898a07070d70b1033ed4ecf24a7ecfc45bfc3d885679fe33ca7b28ada9c4b399331ec309bd9647496c25190f66923a9a9d48c98481a5a40d4e0b319848d741d251ff433da44ba26b094a430a171912941e13370d69393530923252123989d8da6f6585345a9cf32f2561752f839077f95b184913564a4bc35a3e120ea358de8f3fdf6a31f62c9160a70b3c86f1fe8b4cc3d1257ea8679308c94647b1438c9e582069a1c640defb859071a65f2d24e92ad22872f3fe327b23217e52349e522950f6104610d3593e85926a4d4cf18c24354d294c0c81a0e40d4f1d3c88f33c3ca6b253fcfb0fa308593cc1d15289035d47dcd63233c5f0f628cff8e9f42ca5447aa23a8fa23d511f4ba3ec839f67b399a65b21698a730427c849390b6b9011bd2a29cd67911e3e5ae9113b484c21e480984354c35b5392929daf191f24b4958c85d29d0b1864a3046b0d67920e6184b24908c10c3214d460bf67e304d5484757fbec8ea1629e06286612069114ec10f260d652a4b5091ccff12a838d68f25620e9592cd6a79784acac6ba0e7b33c83acafb90b4cfead)))
(br 100
(packet 10 9 16 0x34c7d916a88f980c147c8eea329a7e8a38b83da8c9a1fc51916fd80a24928f21e6a27d15e3592d3c8771a679498f94390b1a685c548587d3fa4c8da4e45a8d2ac10fb438339dc7ca1d264b54624a4b60222a4ca34a8faa90ba3f4e61e47f3f4d24b4d50c61ec6b329847336844e727c9843b9ccfa454730e6239f4699198aa2c464d71acba1ccda17c8e7b073699e52a1f26b1747f1f60da82cbe32731518d92f8a8f23987c9aa6319e319ccda8b488791273c8cf22da66d0d21b4796bbf44592f3f61e34d09292d58c8369a469be4f225e9ea926abf46ac66267d0da43c67414f2954981f5ab1919e39cd48aa02fd0f24588b4163223cc1355fa931ae479054988f1aa93959f6d31821cc9320e893c84d1f43992679829ed5ea723256ec210f276a845cbd599c90305b355594a91943ce4fa41c51a4f174665a41c9cc549a86b5398e7a0f2590f24522ea6867212d523c9a24c79539b443cb4a2216951f2851fa3eaa4288df5f1fa1bca3448fd3c8893eabc58449aa6f99387d5492d85c1c8d8348cd1e4587d174af4488b26a897e8d71ac358ccc61a47e9352564b2723a9c4a92b3f67a8a8939a6325652f11623cc68c9bf4e15e7f24c8a98c8a90a42cd7938851f315319bd121bc5f24c49cf32b42c93c6c95a4a54a4f1923c5c928d512a9321e4e21e070980834d34459277ccf495a0693c65352d649a6a22c9a9e5fa4643d9139abf5123ea9c3e88b2c3271f5f23f66b2526a5347d8cc24c222a3122422e861ec211a632951126b867429150613d8d34d272a8c9433a14fe1ec1a64e45d07a19fcbb3d20a5390b45849e730520a49e72952e90a1767a1ac6910ea90294595295a69b45493b49ca920f3920e84dc65e4247f9e90929a426e2951060a23cada4b6154492c4ca1aa282c2c8485db8917209174498c82a2ea9878930fe890c649e0a1258298e1ea7af9194e4a69135120ea6cc4348c6a721628a2a8b1f317a5cb522b320e3ec7b5983eda66f51869a54a312a13d4659478a3254d3458fb4d5170be631650e43d174488922c4787a771f6539661cc8dcbd16791fe27a1ca21751714e790ff31c4c52627150ee698d70ea7f1dc37dae2a17c7d9ec771f61c9a679518730e68b1b4699e54e9512a519174be268710e898732627935a158241d191073c8fa892bc455f2358734a87f44a3c872b25790a21cf24666a41c310de794a92f07e950da4d6264aa3c8da1e2e2547984acc21cc67e895448a718c5d3c8512250a174518aa2c3e4754285f4386f4a86f214953488544a8e020c69fbf45793f3aa3c8b0349099ba8c8b9a8c45793345885929144588f454ba42d1511735899b489831c4cda0b4f214e6b975130f67d8c90144e2a44c7942b04c2ad)
(br 60
(br 125
(packet 9 8 14 0x31483ab4998f93b90f3db2c6592a4e8ad1749d318fd17c989029d15398a24f6a72327c8ad3e525878cb1f29d2368c92da6a46c21a4146173523634d6487be6622251990acc699aa2427fc1cc5466661224a9bc4a9725f3593310e24495968b9304bf3f07223a66af85a8c3e5312b4f620a569ac48b2c909024152a485127b53895464f90b24394707b82ddca690584c2d236115a4d53a244f99ecc483a2e144ba5692a8cc856612ac112a44dbc5990f4f0ad4885f4a90e6f15a5cbfc8c89585abd4727182678752e9350fe2cc855a3049a953a4cc5fa14657a93190a3598b31a4fa1fc6f296751a55b3115b214a883d4d0b292513e47cc9c4967b21448f9354449725d15398bf50e611a63f4f6568613e4b94490f20e8b9fecb15af94887d1fed342c44d82c52e43a8c10b295378d57fab46090fa990f62bf51643d193f4cf21e44d5b0b14e69a7a34e42891fa1a6ad1fa3795ac185a555e18aad1126295aaf438af1fe630b22b582c50892fae546731ae3fd358c88c98c31a7442e6a9490ba4bf4599fe3e4458eeb321d96484f953ab6620fb1942cb92427cab58285)
(packet 10 9 19 0x590ba3d87b404c14a9166d1f4a794d9ba7622c60a04b999c7433916658d7608a8c9c6f22c4889f09598b324a60c757235c6bb043e91649e12b31cc2c9f95eb1a363e87b1f61241c40a3684acd721ec8b5386122c3d916a76b8438b6484deb357c7b0b343abc3e88759927090f949a9c30a2d962bc7d08b3ea9c2f94e2eae4e66312db09351ce9a1f50e4b5161f4c6a2cc222c9d409090f74d488cb26a40ae4839966b1842e820c75f20a67b236f93691d48a9c29e3a8d8da8b60b149f9012754e8489e4be0621245a469e22c48a02b3578809b49d628930a75989118a43033388e88b48acc30887809f453a4e30b14ba22d827f25a568a7608ad90860cb465916ad26e32eb69aaa260849abe974d14e498962cc4145c7444b54a2474b915a36a544756691348b318291182a69166d14e45c750229caf22c538e75115b929251a54e2b72507b59d36ee1ec8b1261a99e30a9e3b311174c526578a74f516c17e896a2ec1122af1222968ec9cd5498913d89106d4893c569861249d1b24e938b840a1516b38592d0f6ad0853d91657433d5b31598c152d9622c96a4c56d966a2ccad6adcc4992a22ca71855b2512597a6a11629e9eb38e8cb2887b296aea7ab314d3d94756ddc1895b1d3091310e65116cb13aa70f657a55022544bd279889381a9d1760bf42547b5795d40ca5a775b11d2b47d3088b4085f48c949d91649a543092f3b92f49d354992f8485f24e2ecb59c2c7222c488faaf24e238f945c7d6587d4586d4c4670d665488f91ec6112622e62651167d57a9c891221ccbe3e42e8c27b1fa8c8e68b0d27c91691538a74d50b0ea730f6915790ead14e174a39ed223552629d199d8cb858811ec911264085f48c5c8c8cb2bd2617522a7a58693e4511ac910892885148c94658f6224ad48c249e0ba33a9cc6927425fa890f687204c221d172050ab33194b224611f27312f56a5a18c318e6ada68814153aa72063e5965347d26b4b474a25794945c7d1b4a4bf414ccb539ff271964bcf90daa4a5e6b2271b538593e493a9e2e4f1720c66f53a1703608cb45caf29a358cb96a3aa748a4c8708b8a293658979f2cb538873088bd3443a2ead4889118502b30539ab19634a4bf5822bafd2b66210307102489d4e68b62c3c1fc952f8913044892a690ba4852a849bd4642c952455e4742f8e649d095188b49cdd8a224c514c2258aa324d7213b210da565213eb047ea1e9090924b0f1b5728b1297f8e63f50a184d52fab47c8b63e91949cac88948ab4f6224873f443c241f52a4387da89030b39abd9628c8b10a5192626721464ba22d03659f482a42950be42d197e919908592b2fd428890f68b49546ad0612b490893244da959286728e66af6b8950fd8ca432f18a93c743e89560889428691725125e849bc90abce69324e4e8f94493b2bca5a5e7ca3b270de5798d271b0a2608ce49d2a18a40d1b1b90746e4f2f06133b3d2624c56a449e86753236f9378692549a8dab0a1e3386767a4c87ac2485f219e373392a4e867145221bb287d114ad1a443e4e0fdae35cce931f28792f43d5a9120a6ba148e1a41a49556a448527a4164e8787e9248506e6767a4ce66b10f4890f3e67a54c893190f1073e50397a1e37a449287d43cd737a54d61f505263191132140c9889590c1c4aa4b0f0be4498ce641490c3c82c64938de22835c9cd27cb1526cb19656a7625efd6b85f1fa48b3ce61f5070fa56c3c30902fd42a2d4ed3))
(br 105
(br 83
(packet 10 9 18 0x3f4f9465670cac535c459ae9d2327ca4c1f4a249984398734587f579ae912121fcca96b4481919cc9fa4650a3f4fe41c8ca7467d9cd7214ad9cc8da627f4886d464732a27c8c28c92711c5108acf39851369f52632c7335d1643c39a4c4ea44328fe3990f1b5221cd166119643c65a9e91259ae39d4c498811f881478812769607e818dc9d8a213194b4429b48c9190e883a4451368d53f555958638da3c3f83f28a2d5a21e9d183191a28f0da810ce8b5c86522c7d13a0e8c236a448da526a86d22c9132a043690a4e9164086db48978818aa4ef9102d59688143c6ac6c6791587a2c45922245f29d32b04609a243d3a3691d40861b488132ae67a6b0e64d4848c23e45383abd9624e39b2d1e0fe4b32d3a2243195e7d49893274608967f25e8b1166592d7d9cc8c92644919224695688c8fd0f0a243d1693609f4ba41d396642f9fc679ae8b04b22cfa931024593ab90ba40ce61fd0f45ab4d7210e61fcd62771d49916474359cc8ea2cc21b4cb0d78ea2c9d4088153c631cc328e68b0ca188da674884d19c7f0ca35d2b2728cd2c9a8103f7c9b42ba8cce4d63f98c958c58c8818e9cc278be628a7934de4649d98cfe144359050a9d1ae33d2b35d078e8cf19e73909392161e8b19e22e5a4ae3a3331d1b4d11cc8b7ca4d8221f1d214810a2358d14750a93040b163a8b10a9d5c8cb1cc49dae81274931269157c1487a6a3e92d4c519a68968fd3f9248b12637d9c82916d7036a2eb28ccc490a327d9788c98490a0e73232464c28b0de8da1e9109991939bee5a0e6fb7ea047e9f5aa56d033ec84ac2250debc9f6c11272126f36a42d50734891233c89348174e691304df2d292524fe43c451fd222527320e879b65a4658209a73448f55a1f6478fa21ecb3ed123ed02730fa19c7344a4d5e95)
(br 87
(packet 8 10 13 0x10b4cc31a1c3d86343a448c87b48cc48ec8421d22548613287daa4872d8dc8285d999254c52b8590b5c47a2428f4e95523a31a050e7d20e8488f998a1a448cc84328b68f2e8479ec398bc0e77f97c2d0e890ea178b64644486f3ec843e87d1665e85a04e621c42cc28106521a163e9cd1e9520a8e8654867a32c51a066616c41636415073f9ed332995f5bd3342ca37d9210b631be440c2c32cfb40a427b14654a7492a4cfa4c52f0ea3e91ea30fa85a4d2a28c49ccc9a92a51bed12d710b4394632c4128c40d846594731478512a4478cb439843d93a32d0e813e89a8a36a98428daa9184887224a6a45f6c511b3ed199090923c7b1154b6425d0d73da8d124648f4842091990a252a1ae478de4752935d467b11e4a9fd22ad)
(packet 10 10 17 0x12f4251d2062763a97944849498ec14978d142a04429a35123a43c379f70507b194ec848c88c9adfa232fdb089d20e82c9447c744e9058ec3c4a4db09688732148e8cad11fe87a8821d969d476428b25e339271a27edbc7e11622d0933c666e41490a748cbf5f64748ea048ec847d9960ea31274e8de49e0a1d5fe8491d274ff426a21171d1169d908848f45120a4121651c749ba4a81a75511758e8d14ec851e3148ea424155128a3e0e931965c8cb1727b474c24651d1bcd72e64a195072630f25a83c2c308de8913a42c9c44b5da235cd120f33112398d18e9713e4329a27b4e9ae421f48ea0f4d2149db14938de30a42485f623b4d215a2cb2424bd0710f819cc8568c944293ab98286d0c67d0f6414e6d124a9093f4bc819f74f358511bc5b6293421a8e8792115185cccd19b90b7dae50e5653146432b542b2d182a334d0ca2687b9086b488a60b692c2c439ac1acde651a5a32d12537921344f635c4d349f52a10e6120e49e0ad10cb8290f4d12968b1432a32a68b4c1423e0ab4a4e98d75a29509649d12344de2b2cb1970541c6b89521cd7939bcdb2d1a21ad2121c855c92734485478439848292593b44db1d18a2151e1d6420da8f43883ae4de9d4989521c8f0fb3d90ed111e23d8a6f12a909058386f2148923e163ec318de8f21d8a3ecff2424291e6920ef96b9f424d8a216a4aa27d2a292ae48390ed147849c1cff6bc7546a919635c472f90e21cce1fa8102ec14d31d4acc217c698a85f398299fc979a219d963f33c979f64658a42d2f6b99e0ce319ad965d1fe4be6e3fd96873e8d110724a732112125efd25e6132c55194a91d286ff14f7f91d37cbc5665e4553b20a5f87ccc4e8ff4392b471fa8ca424860afb23a909054ac1d72244878de22a6f45b2c3a90e1cd173727a1bc81a1dae1fe378c2289ada211d7c8f9274d23d1bc7c8d64ec84849fe37a1ca79fe4e84b3688b2e9272ccb4476162570b29ea5c9e5a51659f430836b447d1647f9848599c3fcce47105464c26f6582cc5482c85ae952329e86f19c2eb448b8e9fa42c8b4e93d48519232fd4aa0eb9498a6bec93212379267504760e5f37a2c8ca0e979264384393c4397c8e902ff6b88b24c939f70927e939f70b689f41f6164160e4147fc5441da24f20a7f97dae951377e9194593a1d4932060eb951b0496a123d896a4459448611d4858eb09398731ec9294c6f0a18f72536984ba4647551c8493c309ac849f63e8fb34919309fe42484b90e6232fb1e8d70be2e9cc6b37a44219f61a48e2da923f93325e6aa926f1e9852a1fe6a9bc36a1e399448acb4878de6087f1bcc125260944c28a9748ca5a21e8fa392d3f9374d46ac65614b4d721296a1a421fc4b1cc6f488cb608c14bc6b091609bc565831596a551618485a2460a2c85891379172d08b12ac112a8491245a465a6b1122549192861236ff999073fd16d71223fd164290b3548388b1f6ca22c916ad3c8efb0fa4a83d44935474d519e938c6421f46ac840ec9298cfa3d308890c28548a3d46ad)))
(br 125
(packet 10 8 16 0x4b5212e24a89536a44b910a244c67e8fd608409ad8aa71525388920aa97c88741444a1e8b9ce16af0674088544819f12957e86d09a9512aad3f881629051a273244489a213a6b9085c9226d1ad2aa94786295217d2305579ec49d0709b3b3f8cb2362f8a987b550e4b54d829190d2a714f051193e51e17c96d2daa65a1c53a76c211ea90fa49d127f1194148c902953f895549ec82a764965a9aa4ef99092713f85952224ff131523dc14968a921a1da22331749c8c87f2a694d2e17152b2486323f4d54865a9598acc9490f999136a8f634529464838b357a7f051a3138587cb5c7f9226ac6489c2c85ae46aa16c131890a24c1232ad12ab31124a8950914aca633153f86121c43ab4af1194ab042e4d62cd0e817e8c1182204c18a8e72d0ba246271911396913308e70562a2c968857e8b9548c58385caa5fe10248cb51915594915acc2430905458d223da22b5225d2ba8ca2a2b2c5579594567e57d374fc3e2e4b32bd1943ce43e95a18491214be5790e1728cc251e73858fd42c871529515a2764260c66ca11684dc49510e4a885a4cc48b884a7522c512a3143598b2d48ab5aa344c121618d66274876297df2a30de3f572584d141d0f5994e0de44b1498bf465aa43e9fb6534851aa52b1fb0927ed712d9892d92c1c969332cd530f3d87b29cb911b609fc599a2a927259a4b131a24b56687a38408a9305fb2d09554cc496c8428d522a52d9091454a42698b9251af3310ecb21e32ca99fce4a48af899ae5c92d4ab0445966548c12a454cdc4ac3e72d11394fdfa448691852a4b4fd518a93051768836a2eaf1ec876bcc61656c7ed653d2a4c4a7a9115b96c8487a12d123254cc4848b92a5172e29ea5b3f908a31469512b3f4086d2a44ec9484bf6627b16644a7e48a623145d9e8a944d396265a4c5fa69166458b932c92d650e2e5462bc93acc87a9367488a924e87ce50968859bf47ed66630b9a8811726312a4e881b89a2a910268b142a68e6bc644cc99d2e32484a3cb64e49553770fa4e91927a8b2429d609a38909dad9a249d8244cb9226b320e4b4c14e9223d2428c9cc5c92a4092268aa6a646496a3290c9c90aa6ee69119494fa49c93ce457b2cc5968a319e83a124256793acd222549d0cb4acb5822cca916196c9da30b82905344928ba9128c1f52d8288f45e26439fc5661f3521249e5a8b909276c225b0f11ea398c2c1a93568b146894922b1b6292d8591724487a2d4e25b0b236c535d46c12e23e971969ae204969224159859cb546a97c88b1b44b632952b6a317924e8ba327f43b143f546a90c63f87f938299fc671fa8b1850e22d3d5183688b269193f927464c2876286b1847cacca354d841b6264b49528d52910c28c9094f44a8fefd0c289438691fa612164b62f5b51896c3d0753cc44a9023e90f7e9590fe8122cf61bc9ca325d0c637a8c9d8da9162b05aa65)
(packet 9 11 15 0x32c45b5c45996af0c1428cb494c111ed18eae43697249c8528da24592784acc5c485a7a4a5bc60b2e12254af938add3c3da9f2711e5396693c246b94e35d5e49d675d3693912665cbc24cb96095f278e8fb192124259629d01205661348097433984b9398b95185d1441354e29d66814e8ff23c47a8c68902b3438cb146770b27c9d48c9191d9b4398f91ecdaa72321d460be63a3e8c124e3d9b48ebe54f0110b2e87b2266d5392b42c538ee404eb1d60b45264cd3923229e731d0d6498f61ecaf29e729d2024787b29d266d48865c7465c3caf0594053ab90678794d8c92b24448c3d8d8e984479cd16c529632e126889153893ccca71725185b59e447321e62a3283b2d0226665c1e521a28b14ecb0d62bcc135d1629d96332071911e4390a5189bc6c1f278e8cb1967d11683996c124a289374fcc1182d18e9354eae44288710e51b44ca2149d27ace1622c81274689ae659dc3998a2049365a9c658cb538cb35cfaaf0654393a4296d2cacdf263212116d74a8811f4c55786d0c42984d35a04955392b4250110a33a029322c4a9162748b346022545b14f033388742a05667f0af2160212b2112a368b3010c24b47d202818c26d4790148526cb0b290a3ab99293912690a748089d122af25aa310892c50617ca6e338309b52657b2e662366d19621d66074911ec74438cb478cb21cfa1d47d5469a492026587320e7b2de87b2c339646591e43accda1444790e54cb3ac9b65b2524e3b8673ea15a2a9))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ck12 : ClosedState 218 (0x6001008000000000000000000000000, 0x2000000000000000000000001ffe002292480400000000000000000) :=
(br 100
(br 86
(br 67
(packet 8 7 14 0x4f18c1bd01368faa92361548ba6a93be5f646cfb47abc7f83eb3cb60dcd619e6b9ba5c4bc86254fd678531f43e9fc852968b8574bc969707f60906304a69535837aa4379fc3fa2485167a990915d5c2e9353586f49ca69523e3643c87a133521f271447c8752b8531f5523f90aa17dacc426023e88914cc61f5522525323d2a1fd2e7b2663d88f2ce3620c5161249e2a8cccc7e9fe45d3f3fce22922e27d6df646c3b96c34c64678fb1a5067337a8c7da6617cf91c4608ae73428fa117389d47ec542fa15463047d8aa3ec7f6b8ee304a67107b878de3fcd48096660a6e3ee53194a8a5c4c6bbfc3192d2e8b)
(br 61
(packet 9 8 14 0x4a47f22a890c222c4591c7f80a3c11dae094d33e90729c8aa7e13e1292b5ce297085838315392515223a9c5490b073e8776b8a9479126b0a2458c22690f49c615064a3e4af12b84a0e738091b15e3492930c2c96a165999efd0d38090185a0e7fa5849e02309fc238fd8785fab92f1f70f9a87f7ca247da1243cc28b53883b4c7114e29e1e6924e7c9278386985b5c6b835c1c38b5e161a61f4b4b9e4368f22266a2123488e35bf4459fe021b46b20e631fc80a2b41308fd49cff1aa14e2a7e9fe8307f8088b8aa1e8f04b3f8713e93f0fe4a6573127e93a5aa6c0613070a2087252165b64b2738a82d74b86140480a0e309f40ef0b43cfa37a5d52cd10683901929190cf34a0cb699e0fe5e4722a17c8ed7538ff0f983a7e7fd64465fed57d8693e48ccd4809850a3fccd0c2279fe830771e4ba398429bc939a49e505ff071fe268ba3fce61bd070c6693ca9c539094b49e455fed74b90b2172f3fc8c94b85acc57a4a7fbec34cbed71f68aa9d16a321217d1633d1e6b88f9992e25cfe2cc691142aa9d5222c5188b39bec228892a91b2266ad7698cd1fc6ad94278fe4529c538891fd29229541ccde368a734aa60e34d072a70b10a3560e53c9c429a71b0d32988f41cb310a5f10785b34de1554e6924a518b34594e890e6349354967ea98087735c6b8a63ba2c3ca0e49d096ba9c6b8a91bd464f0d63b8b61bd2e69127849462170946d163fd090e67953d844b45d25c458394f0138909166fb0a78c8a796a2429c93a1642e5ad78da1e790b6428b32151641909213156bcfd8295)
(packet 10 9 17 0xcd236831067f11b66abc359428d8d21a4a928506a329c9a8661069994f1b548678b67919ea369a3c28da61f66baccfe1a5060d65f29c7f20c69a8e0217d82951464a8c17e8d7698953fa2c669f2334fa46c5086166a0c6b34ca312f46e163f5461f467985a67947925216cd17c83a5ed319aa34b8cd0fe6099a17d0f4b9e51625c8a9ae7f28c34a0c8b093a372522d9a5488314e6d0f241146598ee66954d3010f2c14ad94304ee0f285acc6b3ec770f2f9518b988559b348a8429e56610a717da8d1622c7c88512cf218430a14d2a31f63ed0146d663f516cd47814914f9045309a4678f9579c48d91522b3b1671b50830bed1b478fd3fd0945516cd41881a8ca734c7d9ae7f0d28319a9a9a68b1a623c8b66835a8cb30a33c90a5f0b385b34d21dc35b3553010fe0527da14775185f459c445a0e539061e4b322daec14a91c304793f94628c3e9ada644cfb22a7ca8430a5c6ba26334772f9012a90144e326d06134d2e794586d1845f35c808b2d312e699f4668c2a14795d4b4f90c319055464f9509c46691e7d4184b916d70fe3896436906389a52a5d09899e593c82c9e52e1f6790963fa5c3c86954825b2b83c2c5b80a3d2a3eccd0cd549a68f29c34a55063ec8f2847d94e29d2e3ed1e79106479428551841b342090617cc65d2146b8f934d1e791a62a8b295459cc3f85f6b8d797835a32638985f0f21c59a7725e8cb5d2e334668be63478d50bf3f0be711fd194a86908224a9ab355e6ba84951ae334b61e4c20dacd509010b6d74a9fc3f9071ac5b35d2e1b47d4798d6618c36b34318e2a70d21fd169541893c2c47c6c458d641c7d1ac9ac94989351e53cbc6b85f35860856fb5390f4fd169569a244a85d4d53b4559a33c7faa463898cd44c5087d66b3cb618c84a5637286ff1527d22644cfacf3586b1ae35c2c12c6b9ccde9525635cbda646c7d2365310b451aa2987d1859a33d2a7f1420da972bacf2371534bf49f9411fe0e8d91549ccf1ac4d978cf1bd2ad34785b10c7db3d2f20e3e5f64bda68f578af24f1335c2d92e39a1417cd61c4a12ba0c42c6649d156994235c790c6734b8c157473418711ac3890350a0c8b0912a285062851e2bc3621450a0c8f399bc17dae1bd0a0aec1237030ae40c8b5d2a5064d4cf3542f92e95c2d1e610e6608ae1dc830ee4193cff448d70ff449c461428379c439b052a18ca120e6147bed4619e1f4f92bd82831f2818317e95217c679850aa30da3586f41820d5efb51a246690f448cd848d717c9792c20c5f518ba5b3085f0fe5d0d66ba24de3042d99a5d224fa97115898695187918857984ba1a48e33c3115e890de89944a48a63e985fa13c850fa6a9844b99e3e9a453318668ec1859afb3fa3c5192e14c593f85308e449bc2f9fe02548a321242cbe7f60a55661c47d2cc669a61acb39f9bc8ba26ff0e70f0b23183b858731a63f9742e945319a618a2602454578ba4734c4288f31289132267d5dd1506d6986d80b54c28f21660ada1a64b4b90b217011c4808e21c66a4b6690f2028f0ff80b4ce69508f4490b598ff44c85acc8f9783b9c52a0deb323c3796647cac89a2efb1662cc38cbd9b350e2505018abf55e3f4710eeff0c28f6ba8d1675)))
(br 84
(packet 10 9 16 0xa643a5445cfe5792b47a262730b7d8499c489994a22bc11d2f328aaa30af41a060e164834bb34379f2255a623c85c5c378e695499b49c90a252933686d4bbf4218c669863668d34386b21c85b4d2e7d2624a5022963fcfcca45c7f19cda4b87ca5a95c5d254790725c9c9268f519310c26b1f2fb0fba9c94404d20c26936c6d0623c4d0b649c1c498e620d1b9c9b439a5c94a0e5192e4519a51bed2a24c8da1c85a371710efb08749946fd4290719af91f2af2329704960e8f4a89743b4cfad70fe105a4ac26521e378caa140883205221fc871275ac8f3790f012452a4ac4d08f2ca54319d4499422859a4a8a1256726f968a1202857e883202950de8f1223f50a1eca12ca91b08969d44159a43a0442a86a220cf928663391063292a20d223e4872450a51c57a0c94a54f61fd1e27e418914a9ec378fe8f0dd3cfa10c3aa4449e328aa1c8cc1485a922a649989319289553c872bc3da2a23e27478d9250f911ed5a3c4d150fe1fd2b0b9384ac2c92cec98a4e495272be17158388da3c45531478bc4ac2e1ecd2aa44e4e42ca11d4509266220440943050c3659290b0cd85abc5964a4392b0fae9f43da1621d46214cd42d42fd7d8a12444a9ad133f41d48144daa7cb344fd2d438832544aa8c85378873f86692a8f0d27f12a31095519358792d3f9ae9625b2719a96bf65649d2f33497a630326296c3cb0942fd8d84a90643d1c3552a2550e7f7dd3e2eb311e0ce1f9dd264a5191060a24d4f11eb33f62645d053f4ca2cc47a4c809a4389ec1dd263d88f1aa3b9bda75d1ae2a8b336877499293d901244d32d06954e5a4d4a88f11e6312e6b226154e23e513113219c5220d30547a0c2852a0c70147acc2b8d63fce21c4af7c883914f91672f20f134892e2ccd31f689be52f47a0496a0e879254784b4e3294a9ecfaa7)
(br 87
(packet 9 10 15 0x938c25535c3f5163787ea2d263da9c408de11d165390b204479ec29c3c65599091b4698db4d12542e4ef91a6a89394b6170719e49d1b7c8c64588b49a9c2328331836216352092519e8ca0c750f635e1610c572aa04bab3828351c50b2164f1ae699bcf289a44378c23e50642e0a608f91cc3986333cd3419d44191618d0739a04ba34c0aafb5991641a050ea108a23c6f08f46d4e1cd168108723df220cde75182948b39390769cf4ba20c439068b10620d16c17e9132048d9bc39a2c6993922cf91663d40a1cfa20a8991320e567d23c9aa2c9390e3a8873088990ea31e88322cfaa148b542f85f7d9134065e2cca59f65f0c6a36b822b5c2fbece235cd53f87d19c7f24a3edfa8b05d33d16a3448369fc8998cd511644a8d1e49c2ad04d533c8941915216b3262fb10b59cbc7d9fca790b1f63fcc4e2d70fe1b5168908649cfe5bcfd1fc6b8fe8ba091b6aa0cde3f5174049a8af1b19e418531fc712bbec44a3d0ecd)
(packet 10 9 18 0x871d417c831fa6f9e974379173e5133acb43551b42d193792695137268938b93d7d85f45b5c4392743d3f45c7f3e88b2248aa624d1f50a4648711e42cbe2148a10b0b21c8992b35090ee498d67d488419f3130ea6b1f2870de4390240cda8925e25c7cc3c758990ec112e44e1625c8a4bd0b12f12a5d025d22e1ac754b8970de9299516404fe3f5190ee9720a899d43f8fd26a6145994be12f271830b07f828ba0f67a4510622d2e813eb54404fe4a50b12f2d94f7dbf5163f50604e1964a1b6028b11b7d87f45a0cde22c8322420d017e88b9c9b465498fb15c83438808ca8121c94a4c830be898fe4a5fa1ff164a494a5a7fba9068b21e3fa5daa0ee3e8c69714f2f99e8b25e4184ba5efd2ba1c3ed061b52e35d2f0da4be4b0b459bcbacd19a46e4e8c91b2366bbf66a46d357c860c9c66c2c60a16f98388b19a630fa891fcda19e5f1dc318aa7f408cf25e4be9a6d1066bbf4ea1fcf943a154225f1942c41bf44b8833787ea142b90a872163f606752fb5493a0e328cf05c1ad1637c0467a0d0208b4095c6b86f33cba8343b3467a7a45c67c9c3a88b6791722e5f0b66a444589e22c459bc379063f5165f50b05460d2850d2608f28119a335f63c90a1f66090a6f40a8c1f58214d2242a1c9d91225a6f21e7d6786f24acf2b9ec6690136882a126d5b5822047d42a4cb28fa23d3f8aa2e1f48ab5e7640c5f2968712294a068513bb2b5e362048523c4790b1b9589121440b02209bc9dc24f6244cd1824d12526885669bc4559a17c6f6aa04abaca8485d1aa859fa1c849076690e7b7d9291ae8b0f6959270be8f3062a21c9749ca0a9f2b96c2493a7624cfb0708744a0e8494f8192b93c5e863ec9ecec80c9493a06355f640cfb44c5c8494225f0522f099ea5b1b9a9fc49ede678cf8192719f033ea5a1f64324c1ed021ec65488fa7f4792f42493102284da6f1268b093c5cba92954458ce7d89c643789a158914792e4545f35d160f6d527e849170122e458bec111e3da447233cd73f8fb21213e6294b542794545e5249cfb89c942048b379f63ec3d90940c95461e4519bc98942fb6a86c879f61150219c7920e0e5227b0aa8192925262fb2630f142396a8c4939167da1480a4a4c5aa892a6262fb9f8a14951643e37396692f43c66c9c8797c899ae4b889c959a8b24e24e1f090de35e2e454458f691608989a5aa2464a8914312e97c4cd7276669af5d4589120f13928911bc2fa2cff3996905143253049398250bec971161bcfe25e5a5d12e498fb4fcde3ed0f22d1b1cce4fb0b4aacc28c691cc89bedfa3ecda147192e90544d2d10f4252d379752220c9350884c6c7f26226cbc3f887a5e45989e43188a18ccf4986aa4e7b1325622cf60c2fd0c643d1945a4e2622c96914f2891f2465133f4899f2cf1f30f35883174dea13e889112811266d0ee34d05408da550d624c7b368d33e9e42f902455051fe761fc799383da5b19518fb21e829e444a321e65e0d6731f5aa8169934389f611c2aa327d49c4d2a09740bf4878aa31c4c229e48185d4492e25c7ea0667408f925e7e9ad26a111e608ae0f54d2a863498fe910da4b4ba0aa8144cfa25c4b9f425cfa6f10f45a4d42d51461f5f61e5311f5013d87d2021f582449b5262443392b96a04488de4b91245c4c206674887b36ca43d87b409033ea5a24c93c3c6f2967d899563235c3c86b6b9bc8a8d64b4d71acbe7b3fa5566a7))))
(br 103
(br 86
(packet 9 8 14 0x4ac93c2c7f92b4787328d010fa96bfd4e13a38c8495242a594eff41c644854b8187d244486b249e168f83b4c48837a0c92a55664b89d2554f0f12d8c89787871232695045061e41d1e914a92d42c38c1c28a822553596935255670f66bec26a02404c214e9734d4625c69ccc9d9084bca383b4c4b94f0f1a64b92187bfcd31d0fa12f214548ac2c9294390c1df61bc85bec37c843c9f683abc7d90919a8359a447d8c62165ea726224271a1a5e1ef921e8c90935835935425f7373195e1226347919232ff65c7f0d76710b7d8c68f3d88f1fe8325d462247d9e4a30de5789091931d04f2a12541bd427f5988a92785acc9993b42507370a5a0e269726628f33928792833f12e57c24b3899478a9152ce16fb1314546b1ec7d8bbbee6e634190b24f13578fb072819e485226226129159c3df225c3dc2c2ccd61ccb3859bc7f8a32792e7d06f2ce1e7f9a43064e8993396a1ef98ea1c1c4a17d84b0e7350733f8692591449e2644ce27d4b87318c319bc4b9f51e1f6791068f0c17d90b25a5cf64d4893ec2996c791f6439fc20cf2851077d9032161e9d20e8f5986f21c8522b2d0fa96a5d4649c89a5a7cc2c34e42969277ccec4ba1e22497959014250f485a6226fb0e6a324a96b4e161dc879a66b1a6fb24e1c61f4d0fb34ca30bbe9bc5794640616484e24041bd1e1ce12879093fc84f234d0f05d90985435903da3da67d847c26061ecaf2ce1e49e274725687a26ff6a90745451cdc239064ec3c970e6d31fe28e6e878d32173737ccc418a15190b43e261bca31848953ca085160d74f9ac8fd2850f34dfe7d2662269725eada16a18784d5432f69c963a75)
(br 89
(packet 10 9 17 0x24e2697135527092813e881495474d47f2075b3d88529c409bc6ac2453c8434862496421bd023d9fc208f248cd65645a7410a813786f1f4fe45a5489890a74539ac504a7908c67b19a2bccd8089d90a132b93ae43e916848b926a40a74409395c9134b48b4acfca09a244d2b2565b0737c2c254de2429aa829d3554e2052f9289d688f935468d0e761bc979dc831067b14e9156cc61a26a9032bd027926244e6a9283da4a3ca053a951275392ab97e8475092e4f69d116951aa8288e92b314e9be170f106488eaa384c5ab718793f48440922486a220529a3c4d073f90507740c4c9dc1c92c3e1643d31495297e87922444902839fcfd1023d87d3f97291579214ac66a528a9151316acee0e49449662d587c2c92a524a662fd4a86ac3c5c9aafd53bec2e9273edaa4a91248429c9c9be4305348414d4791a522484830d2510ba458d2914986721ed524489067828ae43daa7d22c33a52355fa519bc348ba424a7819e5021f6fd4143c926a08419089cc84d29d5cc6496a8e3461e9792d226a5cbc6aa5e3cc3cd635490dc54710e356e30f7d8911aa930a749cbc42a544192624e5e5b1a2429aaa194396cec6aa7e216823545d90a123542e8896adc41bd029596cac4287a215a22054e978931bd2f2d98e4e1a27da262fa143795e891432f86f898af448d13ec5f44d0a8129610a4ece4de52c42a06969bceaa3172808be4bd5e8b08b28c6662cde15f137d845a0a7c8956a8ceaf8786f455271a240c92b566b0f8ea1e164853f41c4e8fb2722c9c9170b21641c3f16d5b20f0b3786f16c8345cb485a0efb24a45868a04931e91309d849172912585a26d56688b0df0b8a88b1164265622c8785b3495a1703828cd24a90a76a3cd49fa428acad0b0f22be57077d99c37882688ea1a28135893ce61641cf9455f6853f89540c8199c3f92ad529692844cd63a49c928f41964b1d2e83fc0c953e881c74859f60a870fb9c86b14cfb2e9034d44aa5f0b4e885c0c858bb293e8fb484338af3190f938fb1e9741fd2a1bd5e9d0b687a0640e9a7d6aa0632a1)
(packet 10 9 16 0x8e9f48e97c18616254de2249535c1c378d51c42a97c6f3ea0c1c4fa1850519e0e931fe49e1249d3741a1c4a93744d0b1069d5090b2860ad112721ed312285119269fa35692838d351a54d643d3912e3f52a22d3b190e234cd645516f93e93925b0525490c3d1521e89841cad133fe0b19232fd7d91d1b5794c498a241c6e222df2a111634d222275d5088b348894084e5431d455277c9f48787d389553e47cc550f698711f28792b97a0ad320a972583cb4d168520e46483b55021e60a44cfa954992b0e28e847399071912f8e921476330f0428f29535c141ccff829fafb3da9c388ba7f83e9d4c249c81839053e49a9fe839fd197d91d3543887d6aa06561c48ea5e3c96c3fa570b0f2fb0f23185d4247d418fe812520fb0f7c92542cb6876989512b1312a670ea43a0e354551bc1c4fa37a065683518d51746a9fc66bec31a32832167c90287458f920ad520a7da544a46f4a8d37d91545a84379054650643df61f50f1e43786f38c144b60a1f6727ebecf69d53abc4a5a626942126a14a88f304794e4608c4305a638a1659106296a725c608ff90a0e95a16fb3d9265d0e250493a0ea722e4243c49a1ed321e8b42cb22431944df6694e92915e7b0f72f25e848c24894492d04418d6958932bcf7270af3dc2c3da16696690715c8390b0b11e4aa0c228e245a4c87a124188f255265d2163889741835a2d0a6d0e24bd164982ebec7e8fd2ea0c934aabc698d32e88ab4cda3ed134a5faa74087db3466c1420d0a36a842572147849c9d0b508d315c47c2cde24c7b1433542e1220c7b1359092aaf7d87dc848521f3521f0b45a74ea4e45d216458c52111e23cde4588311e7b22cc62bc8b859d441d1616418a4f21479a4217051bd825548f202fd1ed4e34c8b50a163ab9)))
(br 73
(packet 9 9 17 0xff1fa8c9228d9bc48a2c464fa8492f3fc76c51372827729e3bbfd43131224a88da548288518e361ce564727249c8e5e5223f09ccee3649c4f3592723c3c4490f7e84a9ac44d5463938e66f698489f4908911f519698e2854b91b06baac4c9aa5af9233210fa7e9bd061bc33a248b0e2379cc2e90144eba0341bce6550de28c7a2a9164243c87b4df27d0de464a0bf4fa955090f10234cbc7c87189a0c1b46f4192b4246f0db0f6986d212a398837a0a4586b87b4e0e911f23e50241d22a162a9c4190f3e91b24eb09e50b668c119a6585b424824084f4244a8d281879e4609022060a8c87f66a0d3a44d19414892554e1f42e9094392743cfa8907f658404d2609fcfa9d4b95146d2112f052163f54e4bc3c2492a42cf24b9bca7a3253c830b69e8c2959c9fc40e164047f12e4e1ad2722c44e4f0525644d170b9691320d5b1fa3f69e7d24e859072587b341024ac3d161e466a2c2991637994aa46c831067d0d66f3188b18c669166f25cfe8750acc43891828f941d425192125c8912a48a7e6d21ecd11266a84c24c498d3d0525240a5c3090225d9a731354c496c2d9a899a691112439192d2cd30acc3291321e5a1029722440912550ca95668551c48710e6f4ea864a56d0720f0f3e4710f6c514641642414aa905031d08ca0c82898c29892a6d2928998a21e35a5e3a25cc54c4da910c228c555089512a479c461244828f6244c26f25cda7310f1b52e25ce6fd53aa4839f23e4f64a905255821f46d43c28da6a720a424a787a0c38a1e0fa714788291e7b21ef941a7425707236f944d4ea96287e9213cc3c3785b22cf305242cd2020c6669f5029d12a9090253881486320da8182aa566af)
(br 67
(packet 9 10 16 0x7f59c6b06b9b866a2eada330f3fce28325a1225325e6f358fa42df62128cc9c3d906fb38b2c3c90f44d421fc711f2369e4a1668713fc7f9accb4ba2c4491b2f8730899bc65064b86f3fc378ff508978ca0df6a306d2447313d8a2446d1acc60e62fa849984f1f512fb5191921629a4e629e44890631becf68f2161e4c534cf64246d10229a749515a4e8ad3dc647cc15962b46122ccb21620d8a6591b22e1ef989abc5788f11e834e8ff1f6752751228c7fa0d2e1a4af0de579b49721e7fa243a8757d87dbfd123fd2ea321e41ace3fd461a51e7b5688cb4c44a8c3da17430891f2a341c5c7ca33131fe379f2fb62aa42d885cdc770fa8310b9b91b4fd06c5898a310c83122c557b047da626088b9fc41a252e42cc508683106464f2fb0837da8c2b84f4492125f193ecfe975689710615d0b40bec988fa8c88b1ac8ba252ec10852126f2b5f63eccb0be6b4b9fd2a3ec20df77d085cfdf657dac41a1e204a9d050145cd47d8593e69e4488ea5e8129680887bed073528ea8a424bd517e90f81c648090f9d90f7dc9e8244c2cabc5f0be811023110289329548991217e32214838783595e17cae659295b2972f21f3ba088342c572b285c3df6630c24592e5787527efb1f6450a60f9ac668aa8b409031fb1310a22d5e95404de7f5094712b17297271023792e7f1430f07f7dcec2154228d031b07fa792e4d63228cacc4c98c6c2046f3fd3df7570c29091925c9da8f0f236617d93c2b9ed52b3)
(br 61
(packet 10 10 18 0x7732c65b4c3086124e6f839fc8590b45df61860e3347d0fe53242698fecb37cfc42c8e51ca3cecac98cba1ac7741c3cb2cdf0f2320fa4cc66d38383489b3126a9dc65f6ff24a30885b4e0210769c04d21fc83b4c41c3c3fa168790b43e6a41bed2213148bec1fd226b21e2448e1cc99c2c1cd0748beda68c9bd2a20e9112730927839474b4958bbec9893531c3d9a1f53152c698731feb3072332b90a3c83a1e378fb4b50f4785d488970e24d51e8c9843e4e64b9e64223c69a44710e2974a88f0e25122e378914786a79202242ff38a5d9a8b0794aa9e1064ad3e2e20c8ba4e479f91b4cdfe4c5594fc8bbfc971311ff019ac6656a30ca8ba0a24317224334aa2562e6b3787d9219fb34669b4c21cc378da34a441b52a41b344a8c32156865d458a4951723c85a2e1ad1efb0d63a8712053b0f0d21bce21d46948a5441d0f66838cb52a43c694ec8483a1e1844e8dd29929f7051074a48f8ba4a14c6f22e8f3fdf6144f98786d0ea43cd2a491e45cfb94cb5194a8cb1c43998466c948c88f96c5e42ad4b9171d47fc644192a9f917465fefb027f177d8ff82a4506c551aa44159a369216990523a90b4d0223cf2484cd1a69d5491623d2220cf910641cde810cb34d1e13d067928c8494622d0782a44246a2a96288f28c3e8f21bd523e5224591924a7942d1f0f20e1bd3a41d1e1f483a3e4251b4d5aaf04545d22ac9497f933565359588357b044487f2250241889425070ba42d0a41a04f21a48b9092f91b425fa276168110a3eb052a1fd0b0de348f29d0d2955688320e8f0d2955485f424596629c9318b830cd44aa566f9fc2d4626b4b2425f23caf2562a65afb077a3acf278c8378ea49483478af0829d40a42a91828c8c19d8812759a25551304f30b0fa8491217cc65481f582fd2a52a1fa1ca04c11029d3c9ae1e464c51fca0c04464aa3fc9426840becfe318816286f18c84b14d6790da8ca0c3c98a428fb2164ea30413f8f94058a3ec6f34a3c2f8fe4247da130b46582950b24a8a30829d7daa60ab31023f51b6091e152ad0fe710fe8110a448fe1fdfac14a9192b44093142c5c62aaaff5187f3e48518b3915e3ecfe428cc5d0e2628163ecc52a47119d547dab3290a942a8c8c8d294a541e8da4a8b30daa94ea3e0a46487bf46b0957fa8cc513587933478fd51aa44851d1b51e4a89560c14ca464770623b87723cba9d1cc1bc5d8c9f41c4d29508ea31274652d4e8ca2b63d0e29d1b60a23cfd4a87ebfd461c45690ce6a922e938957e86923305388fb3193b4147ecac348e66faf8471c44d4e2319a61e45c8bbecfec14b8fd1fa3695a87a5c890aa7e8da56a3c3798a3887e92f0f6089d28cc5569f44e8f941c87a3cc1828fd51abd06a7)
(packet 10 11 17 0x3350b3f4518b28c9fb4f22433a064e46b3787ec0cbe43d9a830be2b946418de106cd55c6f319e417c2f95d0b0be7da9cc69722e3ecbe3ec359648914e55378cb196224de6914e5f4b9fc22efd28e95c268225c9da0e8ba164edf645d132270b2f9fe5a46c431ac938df0b8792d20d2f10a3ca1615c6f418e47d8be7f4ea5411d2a20327af8fda7837c4c9510392a4f05979070df132161bd2a971fa838792727e90c4d010de44d0b2269cbed2a413f879094750de096539386f42d3c9393587a7a29c538e47f4ace48990f5393f4651625c2ba328b2362770f4592ea72387549d032a84b94c3ed2ea73197414cde7d8fb428218ae6311d2e14c633f81ca9e531fc7edd51621efd41b34be14f0f1172f1f63f2276b1394a94645ad6104a32547da1e8b858e41f9062245342c836685b1f66f5190b4bd165519a858d61ad4e418a71bd46633ea847d88b1ce0a4b51744d013690f2966f4e92745c459cd4220c8b665171163987f34d3aa17c8fb1f63f9e445e06831068959b148ca0e18cb629c89896f946636194f9106978fa7c9cc97a367e8fe25b0b07e7f83b35161fc45a9d1e2327eacc59c6c898a35087f4ac95c6c95c2d67390838385b18c33a8c2d9bc37a0d6634c83629f425c244184d37862ace0e28d0f147272ce36a71061454ecb4e86f22e8d9278c8a787bf4848ce47c2c379178da1629c37a860a7f14e41996414cb25b0b59c1d2a10653b2c93887b2c8b83b1522af14622d0a46c830d239a8c8d8d3459fc8b86f8c91925d16ff1fa9392b0f7d891484d308b1fa6f6992e2447313aff7da8c69a3a0c6d325d125d2321dcd31bd46953e8952441cc7d3f52b191f241ca5d8d271f92712a4f878f4489443f83f1fda621ed31e887b4cda1fc87b4cd23e99482b327ea72274269f52a27411c7d3298d2212469254424c691519bc7e9223f49137a0cd61f68294932a5c8186b3787f257054ba74214de1d485a1e2568792e4e474b9191346f4187da5c793fa542a8fe1752e17cb2428830ba970fe26a1265449a4418837d8972e8fd358834a9f4268f2878fd41abd6644d051f4268498c8c61226b289172263f4d67dc3d069d2324be1e1f48ca14ca245068b206414de1bc8553acc3eabd8ac124a1be0e8b9712761e26a92c3c39c5c8e0eecd276421f7558284b92c349127ca0b1311d48921669851e27434df28f5784ea26fb0e6970938c31d838f921e4e5f29104b3692239a5c8c88257a760a3e465a5c9d90b4c275f283897464479c4309f23ed2e652760a2764283538f923b072264b5a6af22620d0782a447c8a71f28332d1357a74896290541c7311e448ff4bb34d350885bf505127526263e61f2d4ac298a189a4f1b20e4b61e8288324e85a1e4b1b52e4e895bed121552b19543251253293a114478828911e23e4ecb4b91350c5c16cda908410b62a9b60a1847f668878cb8bb346d4b8531ac4d0535389a974e9a43a91b32c269bd3a29d1eaf59892c2c47bec41c143ec834b90a69089898892a8cd39a847d87da5d667c8f9488f942a9d46a9))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem closed : ClosedState 218 (redStart, blueStart) :=
(br 70
(br 85
(via 0x6001008002000400000000000000000 0x2000000000000000000000001ffe002280000000000000000000000 ck0)
(br 88
(via 0x6001008010000400000000000000000 0x2000000000000000000000001ffe002282000000000000000000000 ck1)
(via 0x6001008000000400000000000000000 0x2000000000000000000000001ffe002292000000000000000000000 ck2)))
(br 85
(br 142
(via 0x400006001008002000000000000000000000 0x2000000000000000000000001ffe002280000400000000000000000 ck3)
(br 144
(via 0x1000006001008002000000000000000000000 0x2000000000000000000400001ffe002280000400000000000000000 ck4)
(br 137
(via 0x20006001008002000000000000000000000 0x2000000000000000001400001ffe002280000400000000000000000 ck5)
(br 83
(via 0x6001008002800000000000000000000 0x2000000000000000001420001ffe002280000400000000000000000 ck6)
(via 0x6001008002000000000000000000000 0x2000000000000000001420001ffe002280800400000000000000000 ck7)))))
(br 79
(via 0x6001008000080000000000000000000 0x2000000000000000000000001ffe002282000400000000000000000 ck8)
(br 88
(via 0x6001008010000000000000000000000 0x2000000000000000000000001ffe002282080400000000000000000 ck9)
(br 82
(br 80
(via 0x6001008000500000000000000000000 0x2000000000000000000000001ffe002292080400000000000000000 ck10)
(via 0x6001008000400000000000000000000 0x2000000000000000000000001ffe002292180400000000000000000 ck11))
(via 0x6001008000000000000000000000000 0x2000000000000000000000001ffe002292480400000000000000000 ck12))))))

end W315_R1H2R1H3R1H4R1H1R2H1R1H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2_H1_R1.H3 :=
  W315_R1H2R1H3R1H4R1H1R2H1R1H3.finish W315_R1H2R1H3R1H4R1H1R2H1R1H3.closed
