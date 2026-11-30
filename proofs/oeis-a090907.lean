import OMAStatements.S_oeis_a090907
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace NaguraElementary

def upper (n : ℕ) : ℤ :=
  (n : ℤ) - (n/2 : ℕ) - (n/3 : ℕ) - (n/7 : ℕ) - (n/43 : ℕ) - (n/1806 : ℕ)

def lower (n : ℕ) : ℤ :=
  (n : ℤ) - (n/2 : ℕ) - (n/3 : ℕ) - (n/5 : ℕ) + (n/30 : ℕ)

theorem upper_periodic (n : ℕ) : upper n = upper (n % 1806) := by
  unfold upper
  omega

theorem lower_periodic (n : ℕ) : lower n = lower (n % 30) := by
  unfold lower
  omega

theorem lower_le_one (n : ℕ) : lower n ≤ 1 := by
  rw [lower_periodic]
  unfold lower
  have h := Nat.mod_lt n (show 0 < 30 by decide)
  interval_cases (n % 30) <;> decide

theorem upper_nonneg (n : ℕ) : 0 ≤ upper n := by
  unfold upper
  have h2 := Nat.div_mul_le_self n 2
  have h3 := Nat.div_mul_le_self n 3
  have h7 := Nat.div_mul_le_self n 7
  have h43 := Nat.div_mul_le_self n 43
  have h1806 := Nat.div_mul_le_self n 1806
  omega

theorem upper_positive (n : ℕ) (hn : n % 1806 ≠ 0) : 1 ≤ upper n := by
  rw [upper_periodic]
  unfold upper
  let r := n % 1806
  change r ≠ 0 at hn
  change 1 ≤ (r : ℤ) - (r/2 : ℕ) - (r/3 : ℕ) - (r/7 : ℕ) -
    (r/43 : ℕ) - (r/1806 : ℕ)
  have hr : r < 1806 := Nat.mod_lt _ (by decide)
  have hzero : r / 1806 = 0 := Nat.div_eq_of_lt hr
  have h2 := Nat.div_mul_le_self r 2
  have h3 := Nat.div_mul_le_self r 3
  have h7 := Nat.div_mul_le_self r 7
  have h43 := Nat.div_mul_le_self r 43
  omega

end NaguraElementary

namespace NaguraElementary
open ArithmeticFunction Finset

private theorem nat_log_factorial {n : ℕ} :
    Real.log ((Nat.factorial n : ℕ) : ℝ) = ∑ k ∈ Ico 1 (n+1), Real.log k := by
  rw [← Finset.prod_Ico_id_eq_factorial n, Nat.cast_prod, Real.log_prod]
  intro k hk
  have h := (Finset.mem_Ico.mp hk).1
  exact_mod_cast (show k ≠ 0 by omega)

theorem log_factorial_mangoldt (n : ℕ) :
    Real.log (Nat.factorial n : ℝ) =
      ∑ d ∈ range (n+1), (n/d : ℕ) * vonMangoldt d := by
  rw [nat_log_factorial]
  have hexpand (k : ℕ) (hk : k ∈ Ico 1 (n+1)) :
      Real.log (k : ℝ) =
        ∑ d ∈ range (n+1), if d ∣ k then vonMangoldt d else 0 := by
    rw [← vonMangoldt_sum, ← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_range, Nat.lt_succ_iff]
    have hb := mem_Ico.mp hk
    have hk0 : k ≠ 0 := by omega
    constructor
    · exact fun h => ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h.1).trans (by omega), h.1⟩
    · exact fun h => ⟨h.2, hk0⟩
  rw [sum_congr rfl hexpand, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  have hf : ((Ico 1 (n+1)).filter fun k => d ∣ k) =
      ((range (n+1)).filter fun k => k ≠ 0 ∧ d ∣ k) := by
    ext k
    simp only [mem_filter, mem_Ico, mem_range]
    omega
  rw [hf, Nat.card_multiples']

end NaguraElementary

namespace NaguraElementary
open ArithmeticFunction Finset
open scoped Chebyshev

private noncomputable def t (n : ℕ) : ℝ := Real.log (Nat.factorial n : ℝ)

private theorem extend_log {n d : ℕ} (hd : 0 < d) :
    t (n/d) = ∑ k ∈ range (n+1), ((n/k/d : ℕ) : ℝ) * vonMangoldt k := by
  rw [t, log_factorial_mangoldt]
  simp_rw [Nat.div_div_eq_div_mul]
  calc
    (∑ k ∈ range (n/d+1), ((n/(d*k) : ℕ) : ℝ) * vonMangoldt k) =
        ∑ k ∈ range (n+1), ((n/(d*k) : ℕ) : ℝ) * vonMangoldt k := by
      apply sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self _ _)))
      intro k hk hnk
      have hkn : n/d < k := by simpa using hnk
      have hn : n < d*k := by
        simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd).1 hkn
      simp [Nat.div_eq_of_lt hn]
    _ = _ := sum_congr rfl fun k _ => by rw [Nat.mul_comm d k]

private theorem upper_identity (n : ℕ) :
    t n - t (n/2) - t (n/3) - t (n/7) - t (n/43) - t (n/1806) =
      ∑ k ∈ range (n+1), (upper (n/k) : ℝ) * vonMangoldt k := by
  have h := extend_log (n:=n) (d:=1) (by decide)
  simp only [Nat.div_one] at h
  rw [h, extend_log (by decide : 0 < (2 : ℕ)), extend_log (by decide : 0 < (3 : ℕ)),
    extend_log (by decide : 0 < (7 : ℕ)), extend_log (by decide : 0 < (43 : ℕ)),
    extend_log (by decide : 0 < (1806 : ℕ))]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [upper, Int.cast_sub, Int.cast_natCast]
  ring

private theorem lower_identity (n : ℕ) :
    t n - t (n/2) - t (n/3) - t (n/5) + t (n/30) =
      ∑ k ∈ range (n+1), (lower (n/k) : ℝ) * vonMangoldt k := by
  have h := extend_log (n:=n) (d:=1) (by decide)
  simp only [Nat.div_one] at h
  rw [h, extend_log (by decide : 0 < (2 : ℕ)), extend_log (by decide : 0 < (3 : ℕ)),
    extend_log (by decide : 0 < (5 : ℕ)), extend_log (by decide : 0 < (30 : ℕ))]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [lower, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  ring

private theorem psi_range (n : ℕ) : ψ n = ∑ k ∈ range (n+1), vonMangoldt k := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← Ico_add_one_right_eq_Icc, Nat.Ico_zero_eq_range]

theorem cheb_lower_mangoldt (n : ℕ) :
    t n - t (n/2) - t (n/3) - t (n/5) + t (n/30) ≤ ψ n := by
  rw [lower_identity, psi_range]
  apply sum_le_sum
  intro k _
  have h : (lower (n/k) : ℝ) ≤ 1 := by exact_mod_cast lower_le_one (n/k)
  simpa using mul_le_mul_of_nonneg_right h (vonMangoldt_nonneg (n:=k))

theorem cheb_upper_mangoldt (n : ℕ) :
    ψ n ≤ t n - t (n/2) - t (n/3) - t (n/7) - t (n/43) - t (n/1806) + ψ (n/1806 : ℕ) := by
  rw [upper_identity, psi_range, psi_range]
  have hn : n/1806 ≤ n := Nat.div_le_self _ _
  have hsplit := Finset.sum_Ico_consecutive vonMangoldt (Nat.zero_le (n/1806+1))
    (Nat.succ_le_succ hn)
  simp only [Nat.Ico_zero_eq_range] at hsplit
  rw [← hsplit]
  suffices (∑ k ∈ Ico (n/1806+1) (n+1), vonMangoldt k) ≤
      ∑ k ∈ range (n+1), (upper (n/k) : ℝ) * vonMangoldt k by linarith
  calc
    _ ≤ ∑ k ∈ Ico (n/1806+1) (n+1), (upper (n/k) : ℝ) * vonMangoldt k := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_Ico.mp hk
      have hk0 : 0 < k := by omega
      have hk1 : 0 < n/k := Nat.div_pos (by omega) hk0
      have hk2 : n/k < 1806 := by
        apply (Nat.div_lt_iff_lt_mul hk0).2
        have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < (1806 : ℕ))).1
          (show n/1806 < k by omega)
        simpa [Nat.mul_comm] using h
      have hu : (1 : ℝ) ≤ (upper (n/k) : ℝ) := by
        exact_mod_cast upper_positive (n/k) (by omega)
      simpa using mul_le_mul_of_nonneg_right hu (vonMangoldt_nonneg (n:=k))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (by
        intro k hk
        exact mem_range.mpr (mem_Ico.mp hk).2)
      intro k _ _
      exact mul_nonneg (by exact_mod_cast upper_nonneg (n/k)) vonMangoldt_nonneg

end NaguraElementary

namespace NaguraElementary
open Real
private noncomputable def f (x : ℝ) : ℝ := x * log x - x

private theorem slopes {x : ℝ} (hx : 0 < x) :
    log x ≤ f (x+1)-f x ∧ f (x+1)-f x ≤ log (x+1) := by
  have hxp : 0 < x+1 := by positivity
  have hr : 0 < (x+1)/x := div_pos hxp hx
  have hlog : log ((x+1)/x) = log (x+1)-log x := log_div hxp.ne' hx.ne'
  have hU : x * log ((x+1)/x) ≤ 1 := by
    calc
      _ ≤ x * ((x+1)/x - 1) :=
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) hx.le
      _ = 1 := by field_simp; ring
  have hL : 1 ≤ (x+1) * log ((x+1)/x) := by
    calc
      _ = (x+1) * (1-((x+1)/x)⁻¹) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hr) hxp.le
  rw [hlog] at hU hL
  dsimp [f]
  constructor <;> nlinarith

/-- An elementary logarithmic error bound for Stirling's main term. -/
theorem factorial_log_error (n : ℕ) (hn : n > 0) :
    1 ≤ log (Nat.factorial n : ℝ) - f n ∧ log (Nat.factorial n : ℝ) - f n ≤ 1 + log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp [f, Nat.factorial]
    · have hn' : 0 < n := Nat.pos_of_ne_zero h
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
      have H := ih hn'
      have Hb := slopes hnR
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity)
        (by exact_mod_cast Nat.factorial_ne_zero n)]
      constructor <;> linarith

end NaguraElementary

namespace NaguraElementary
open Real

private theorem log_upper {a m n : ℕ} (ha : 0 < a) (hm : 0 < m)
    (h : a^m ≤ 2^n) : log a ≤ (n : ℝ)/m * log 2 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hc : (a : ℝ)^m ≤ (2 : ℝ)^n := by exact_mod_cast h
  have hl := log_le_log (pow_pos ha' m) hc
  rw [log_pow, log_pow] at hl
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hm').2 (by nlinarith)

private theorem log_lower {a m n : ℕ} (_ha : 0 < a) (hm : 0 < m)
    (h : 2^n ≤ a^m) : (n : ℝ)/m * log 2 ≤ log a := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hc : (2 : ℝ)^n ≤ (a : ℝ)^m := by exact_mod_cast h
  have hl := log_le_log (pow_pos (by norm_num : 0 < (2 : ℝ)) n) hc
  rw [log_pow, log_pow] at hl
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hm').2 (by nlinarith)

theorem upper_constant :
    log 2 / 2 + log 3 / 3 + log 7 / 7 + log 43 / 43 + log 1806 / 1806
      ≤ (25/16 : ℝ) * log 2 := by
  have h3 := log_upper (a:=3) (m:=200) (n:=317) (by decide) (by decide) (by decide +kernel)
  have h7 := log_upper (a:=7) (m:=100) (n:=281) (by decide) (by decide) (by decide +kernel)
  have h43 := log_upper (a:=43) (m:=100) (n:=543) (by decide) (by decide) (by decide +kernel)
  have h1806 := log_upper (a:=1806) (m:=50) (n:=541) (by decide) (by decide) (by decide +kernel)
  push_cast at h3 h7 h43 h1806
  linarith [Real.log_two_gt_d9]

theorem lower_constant :
    (53/40 : ℝ) * log 2 ≤ log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30 := by
  have h3 := log_lower (a:=3) (m:=50) (n:=79) (by decide) (by decide) (by decide +kernel)
  have h5 := log_lower (a:=5) (m:=25) (n:=58) (by decide) (by decide) (by decide +kernel)
  have h30 := log_upper (a:=30) (m:=100) (n:=491) (by decide) (by decide) (by decide +kernel)
  push_cast at h3 h5 h30
  linarith [Real.log_two_gt_d9]

end NaguraElementary

namespace NaguraElementary
open Real
open scoped Chebyshev

private theorem fdiv {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (h : d ∣ n) :
    f (n/d : ℕ) = (n : ℝ)/d * (log n - log d - 1) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [f, Nat.cast_div_charZero h, log_div hn'.ne' hd'.ne']
  ring

private theorem quot_error {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (h : d ∣ n) :
    f (n/d : ℕ) ≤ t (n/d) ∧ t (n/d) ≤ f (n/d : ℕ) + (1 + log n) := by
  have hdn : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn h) hd
  have H := factorial_log_error (n/d) hdn
  have Hlog : log ((n/d : ℕ) : ℝ) ≤ log n :=
    log_le_log (by exact_mod_cast hdn) (by exact_mod_cast Nat.div_le_self n d)
  dsimp [t]
  exact ⟨by linarith [H.1], by linarith [H.2]⟩

theorem psi_grid_upper {n : ℕ} (hn : 0 < n) (h : 1806 ∣ n) :
    ψ n ≤ (1.087 : ℝ) * (n : ℝ) + 1 + log n := by
  have hex (d : ℕ) (hd : 0<d) (hdiv : d ∣ 1806) :
      (n : ℝ)/d * (log n - log d - 1) ≤ t (n/d) :=
    by
      rw [← fdiv hn hd (hdiv.trans h)]
      exact (quot_error hn hd (hdiv.trans h)).1
  have h2 := hex 2 (by decide) (by decide)
  have h3 := hex 3 (by decide) (by decide)
  have h7 := hex 7 (by decide) (by decide)
  have h43 := hex 43 (by decide) (by decide)
  have h1806 := hex 1806 (by decide) dvd_rfl
  push_cast at h2 h3 h7 h43 h1806
  have h0 : t n ≤ f n + 1 + log n := by
    dsimp [t]
    linarith [(factorial_log_error n hn).2]
  have hdiv : ((n/1806 : ℕ) : ℝ) = (n : ℝ)/1806 := by
    rw [Nat.cast_div_charZero h]
    norm_num
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  have htail := Chebyshev.psi_le_const_mul_self (x:=((n/1806 : ℕ) : ℝ)) (by positivity)
  rw [hdiv, h4] at htail
  have hcoeff : log 2 / 2 + log 3 / 3 + log 7 / 7 + log 43 / 43 + log 1806 / 1806 +
      (2*log 2 + 4)/1806 ≤ (1.087 : ℝ) := by
    linarith [upper_constant, log_two_lt_d9]
  have hcoeff' := mul_le_mul_of_nonneg_left hcoeff (show (0:ℝ) ≤ n by positivity)
  have hb := cheb_upper_mangoldt n
  rw [hdiv] at hb
  dsimp [f] at h0
  nlinarith

theorem psi_grid_lower {n : ℕ} (hn : 0 < n) (h : 30 ∣ n) :
    (0.918 : ℝ) * n - 3 * (1 + log n) ≤ ψ n := by
  have hex (d : ℕ) (hd : 0<d) (hdiv : d ∣ 30) :
      t (n/d) ≤ (n : ℝ)/d * (log n - log d - 1) + (1+log n) := by
    rw [← fdiv hn hd (hdiv.trans h)]
    exact (quot_error hn hd (hdiv.trans h)).2
  have h2 := hex 2 (by decide) (by decide)
  have h3 := hex 3 (by decide) (by decide)
  have h5 := hex 5 (by decide) (by decide)
  have h30 := (quot_error hn (by decide : 0 < (30 : ℕ)) h).1
  rw [fdiv hn (by decide : 0 < (30 : ℕ)) h] at h30
  push_cast at h2 h3 h5 h30
  have h0 : f n ≤ t n := by
    dsimp [t]
    linarith [(factorial_log_error n hn).1]
  have hconst : (0.918 : ℝ) ≤ log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30 := by
    linarith [lower_constant, log_two_gt_d9]
  have hconst' := mul_le_mul_of_nonneg_left hconst (show (0:ℝ) ≤ n by positivity)
  have hb := cheb_lower_mangoldt n
  dsimp [f] at h0
  nlinarith

end NaguraElementary

namespace NaguraElementary
open Real
open scoped Chebyshev

private theorem log_le_twice_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * sqrt x := by
  have h := log_le_sub_one_of_pos (sqrt_pos.2 hx)
  have hl : log x = 2 * log (sqrt x) := by
    calc
      log x = log (sqrt x ^ 2) := by rw [sq_sqrt hx.le]
      _ = _ := by rw [log_pow]; norm_num
  linarith

private theorem large_log {x : ℝ} (hx : (10^8 : ℝ) ≤ x) :
    log x ≤ (21/10000 : ℝ) * sqrt x := by
  let z := sqrt x / 10000
  have hx0 : 0 ≤ x := by positivity
  have hs : 0 ≤ sqrt x := sqrt_nonneg _
  have hsq := sq_sqrt hx0
  have hbig : (10000 : ℝ) ≤ sqrt x := by nlinarith
  have hz : 1 ≤ z := by dsimp [z]; linarith
  have hp : 0 < z := by linarith
  have he : x = (10^8 : ℝ) * z ^ 2 := by dsimp [z]; nlinarith
  have hlog : log x = log (10^8 : ℝ) + 2 * log z := by
    rw [he, log_mul (by norm_num) (by positivity), log_pow]
    norm_num
  have hbase : log (10^8 : ℝ) ≤ 19 := by
    have hh : (10^8 : ℝ) ≤ (2^27 : ℝ) := by norm_num
    have hh' := log_le_log (by norm_num : (0:ℝ)<10^8) hh
    have hpow := log_pow (2 : ℝ) 27
    rw [hpow] at hh'
    norm_num at hh'
    norm_num at hpow
    norm_num at ⊢
    linarith [log_two_lt_d9]
  have hlogz := log_le_sub_one_of_pos hp
  suffices log x ≤ 21*z by dsimp [z] at this; linarith
  linarith

theorem theta_bounds_large {x : ℝ} (hx : (10^8 : ℝ) ≤ x) :
    (0.91 : ℝ) * x ≤ θ x ∧ θ x ≤ (1.09 : ℝ) * x := by
  have hx0 : 0 ≤ x := by positivity
  have hfloor := Nat.floor_le hx0
  have hceil := Nat.lt_floor_add_one x
  have hs := sqrt_nonneg x
  have hsq := sq_sqrt hx0
  have hbig : (10000 : ℝ) ≤ sqrt x := by nlinarith
  have hroot : (10000 : ℝ) * sqrt x ≤ x := by nlinarith
  let u := (⌊x⌋₊/1806+1)*1806
  let l := (⌊x⌋₊/30)*30
  have huN : ⌊x⌋₊ + 1 ≤ u ∧ u ≤ ⌊x⌋₊ + 1806 := by dsimp [u]; omega
  have hlN : l ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ < l + 30 := by dsimp [l]; omega
  have huN1 : (⌊x⌋₊ : ℝ) + 1 ≤ u := by exact_mod_cast huN.1
  have huN2 : (u : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1806 := by exact_mod_cast huN.2
  have hlN1 : (l : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hlN.1
  have hlN2 : (⌊x⌋₊ : ℝ) < (l : ℝ) + 30 := by exact_mod_cast hlN.2
  have hu : x ≤ (u : ℝ) := by linarith
  have hu' : (u : ℝ) ≤ x + 1806 := by linarith
  have hl : (l : ℝ) ≤ x := by linarith
  have hl' : x ≤ (l : ℝ) + 30 := by
    have h : ⌊x⌋₊ + 1 ≤ l+30 := by omega
    have h' : (⌊x⌋₊ : ℝ) + 1 ≤ (l : ℝ) + 30 := by exact_mod_cast h
    linarith
  have hu0 : 0 < u := by exact_mod_cast (show (0:ℝ)<u by linarith)
  have hl0 : 0 < l := by exact_mod_cast (show (0:ℝ)<l by linarith)
  have hud : 1806 ∣ u := by dsimp [u]; exact dvd_mul_left _ _
  have hld : 30 ∣ l := by dsimp [l]; exact dvd_mul_left _ _
  have hlogU := log_le_twice_sqrt (show (0:ℝ)<u by exact_mod_cast hu0)
  have hlogL := log_le_twice_sqrt (show (0:ℝ)<l by exact_mod_cast hl0)
  have hsU : sqrt (u : ℝ) ≤ 2 * sqrt x := by
    have hu4 : (u : ℝ) ≤ 4*x := by linarith
    have h := sqrt_le_sqrt hu4
    rw [sqrt_mul (by norm_num : (0:ℝ)≤4), show sqrt (4 : ℝ) = 2 by norm_num] at h
    exact h
  have hsL := sqrt_le_sqrt hl
  have hU := (Chebyshev.psi_mono hu).trans (psi_grid_upper hu0 hud)
  have hL := (psi_grid_lower hl0 hld).trans (Chebyshev.psi_mono hl)
  have hE := le_trans (le_abs_self _) (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    (show 1 ≤ x by linarith))
  have hEL := mul_le_mul_of_nonneg_left (large_log hx) (show 0 ≤ 2*sqrt x by positivity)
  constructor
  · nlinarith
  · have hθ := Chebyshev.theta_le_psi x
    linarith

end NaguraElementary

namespace NaguraElementary
open Real Finset
open scoped Chebyshev

theorem prime_backwards_large {B : ℕ} (hB : 120000000 ≤ B) :
    ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ 5*B ≤ 6*p := by
  let x : ℝ := (5 * (B : ℝ))/6
  have hBR : (120000000 : ℝ) ≤ B := by exact_mod_cast hB
  have hx : (10^8 : ℝ) ≤ x := by dsimp [x]; norm_num at ⊢; linarith
  have hBn : (10^8 : ℝ) ≤ B := by norm_num at ⊢; linarith
  have hθ : θ x < θ B := by
    have h1 := (theta_bounds_large hx).2
    have h2 := (theta_bounds_large hBn).1
    dsimp [x] at h1
    linarith
  by_contra! hc
  have hS : ((Ioc 0 ⌊x⌋₊).filter Nat.Prime) =
      ((Ioc 0 B).filter Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_Ioc]
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    rw [Nat.le_floor_iff hx0]
    constructor
    · rintro ⟨⟨hp0, hpx⟩, hpp⟩
      have hpBR : (p : ℝ) ≤ B := by dsimp [x] at hpx; linarith
      exact ⟨⟨hp0, by exact_mod_cast hpBR⟩, hpp⟩
    · rintro ⟨⟨hp0, hpB⟩, hpp⟩
      have hh : 6*p < 5*B := hc p hpp hpB
      have hreal : (6 : ℝ)*p < 5*B := by exact_mod_cast hh
      refine ⟨⟨hp0, ?_⟩, hpp⟩
      dsimp [x]
      linarith
  unfold Chebyshev.theta at hθ
  rw [Nat.floor_natCast, hS] at hθ
  exact (lt_irrefl _) hθ

end NaguraElementary

namespace NaguraElementary
open Nat

private def mp (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    let b := mp p a f (e/2)
    (b*b*(if e%2=0 then 1 else a)) % p

private theorem mp_spec (p a f e : ℕ) (he : e < 2^f) :
    ((mp p a f e : ℕ) : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simp at he; omega
    subst e
    simp [mp]
  | succ f ih =>
    have hhalf : e/2 < 2^f := by rw [pow_succ] at he; omega
    have hde : (a : ZMod p)^e = (a : ZMod p)^(e/2)*(a : ZMod p)^(e/2)*(a : ZMod p)^(e%2) := by
      conv_lhs => rw [show e = e/2+e/2+e%2 by omega]
      rw [pow_add, pow_add]
    rw [mp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ hhalf, hde]
    by_cases hz : e%2=0
    · simp [hz]
    · have ho : e%2=1 := by omega
      simp [ho]

private theorem mp_nonone {p a e c : ℕ} [NeZero p] (he : e < 2^32) (hp : 1 < p)
    (hc : mp p a 32 e = c) (hcn : c ≠ 1) (hcp : c < p) :
    (a : ZMod p)^e ≠ 1 := by
  rw [← mp_spec p a 32 e he, hc]
  intro hh
  have hh' := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt hcp, ZMod.val_one'' hp.ne'] at hh'
  exact hcn hh'

private theorem checked_one (p a : ℕ)
    (h : p-1 < 2^32 ∧ mp p a 32 (p-1) = 1) :
    (a : ZMod p)^(p-1) = 1 := by
  rw [← mp_spec p a 32 (p-1) h.1, h.2, Nat.cast_one]

private theorem checked_nonone (p a e : ℕ) [NeZero p]
    (h : e < 2^32 ∧ 1 < p ∧ mp p a 32 e ≠ 1 ∧ mp p a 32 e < p) :
    (a : ZMod p)^e ≠ 1 :=
  mp_nonone h.1 h.2.1 rfl h.2.2.1 h.2.2.2

private theorem dvd_checked_pow {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : 0 < e) : p ∣ q^e ↔ p = q := by
  refine ⟨prime_eq_prime_of_dvd_pow hp hq, ?_⟩
  intro h
  subst p
  exact dvd_pow_self _ he.ne'

end NaguraElementary

namespace NaguraElementary
private structure PrimeCert where
  p : ℕ
  a : ℕ
  factors : List ℕ

private def certOK (known : List ℕ) (c : PrimeCert) : Bool :=
  decide (1 < c.p ∧ c.p-1 < 2^32 ∧ c.factors.prod = c.p-1 ∧
    mp c.p c.a 32 (c.p-1) = 1) &&
  c.factors.all (fun q => known.contains q &&
    decide (mp c.p c.a 32 ((c.p-1)/q) ≠ 1 ∧ mp c.p c.a 32 ((c.p-1)/q) < c.p))

private theorem prime_of_checked {known : List ℕ} {c : PrimeCert}
    (hknown : ∀ p ∈ known, p.Prime) (hc : certOK known c = true) : c.p.Prime := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at hc
  obtain ⟨⟨hp, hsize, hprod, hone⟩, hfac⟩ := hc
  haveI : NeZero c.p := ⟨by omega⟩
  apply lucas_primality c.p (c.a : ZMod c.p) (checked_one c.p c.a ⟨hsize, hone⟩)
  intro q hq hd
  have aux {ys : List ℕ} (hr : ∀ d ∈ ys, d.Prime) (hd : q ∣ ys.prod) : q ∈ ys := by
    induction ys with
    | nil => simp only [List.prod_nil] at hd; exact (hq.not_dvd_one hd).elim
    | cons d ds ih =>
      simp only [List.prod_cons, hq.dvd_mul] at hd
      rcases hd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
          (hr d (by simp))).mp h))
      · exact List.mem_cons.mpr (Or.inr (ih (fun r hr' => hr r (by simp [hr'])) h))
  have hqmem : q ∈ c.factors := aux
    (fun d hd => hknown d (hfac d hd).1) (by rwa [hprod])
  have hh := (hfac q hqmem).2
  exact checked_nonone c.p c.a ((c.p-1)/q) ⟨
    (Nat.div_le_self _ _).trans_lt hsize, hp, hh.1, hh.2⟩

private def tableOK : List ℕ → List PrimeCert → Bool
  | _, [] => true
  | known, c :: cs => certOK known c && tableOK (c.p::known) cs

private theorem table_primes {known : List ℕ} {cs : List PrimeCert}
    (hknown : ∀ p ∈ known, p.Prime) (hcs : tableOK known cs = true) :
    ∀ p ∈ cs.map PrimeCert.p, p.Prime := by
  induction cs generalizing known with
  | nil => simp
  | cons c cs ih =>
    simp only [tableOK, Bool.and_eq_true] at hcs
    have hcp := prime_of_checked hknown hcs.1
    have htail : ∀ p ∈ c.p :: known, p.Prime := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hcp
      · exact hknown p hp
    intro p hp
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hcp
    · exact ih htail hcs.2 p hp


private def certificates : List PrimeCert := [
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨883, 2, [2, 3, 3, 7, 7]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨1259, 2, [2, 17, 37]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨1499, 2, [2, 7, 107]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨1789, 6, [2, 2, 3, 149]⟩,
  ⟨2143, 3, [2, 3, 3, 7, 17]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨2557, 2, [2, 2, 3, 3, 71]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨3067, 2, [2, 3, 7, 73]⟩,
  ⟨919, 7, [2, 3, 3, 3, 17]⟩,
  ⟨3677, 2, [2, 2, 919]⟩,
  ⟨4409, 3, [2, 2, 2, 19, 29]⟩,
  ⟨5281, 7, [2, 2, 2, 2, 2, 3, 5, 11]⟩,
  ⟨6337, 10, [2, 2, 2, 2, 2, 2, 3, 3, 11]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨7603, 2, [2, 3, 7, 181]⟩,
  ⟨9109, 10, [2, 2, 3, 3, 11, 23]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨10909, 2, [2, 2, 3, 3, 3, 101]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨13063, 5, [2, 3, 7, 311]⟩,
  ⟨1567, 3, [2, 3, 3, 3, 29]⟩,
  ⟨15671, 13, [2, 5, 1567]⟩,
  ⟨18803, 5, [2, 7, 17, 79]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨1879, 6, [2, 3, 313]⟩,
  ⟨22549, 2, [2, 2, 3, 1879]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩,
  ⟨4507, 2, [2, 3, 751]⟩,
  ⟨27043, 2, [2, 3, 4507]⟩,
  ⟨5407, 3, [2, 3, 17, 53]⟩,
  ⟨32443, 2, [2, 3, 5407]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨38923, 2, [2, 3, 13, 499]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨46703, 5, [2, 19, 1229]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨56041, 7, [2, 2, 2, 3, 5, 467]⟩,
  ⟨16811, 7, [2, 5, 41, 41]⟩,
  ⟨33623, 5, [2, 16811]⟩,
  ⟨67247, 5, [2, 33623]⟩,
  ⟨877, 2, [2, 2, 3, 73]⟩,
  ⟨40343, 5, [2, 23, 877]⟩,
  ⟨80687, 5, [2, 40343]⟩,
  ⟨96823, 5, [2, 3, 3, 3, 11, 163]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨116177, 3, [2, 2, 2, 2, 53, 137]⟩,
  ⟨8713, 5, [2, 2, 2, 3, 3, 11, 11]⟩,
  ⟨139409, 3, [2, 2, 2, 2, 8713]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨167269, 6, [2, 2, 3, 53, 263]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨8363, 2, [2, 37, 113]⟩,
  ⟨200713, 5, [2, 2, 2, 3, 8363]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨20071, 3, [2, 3, 3, 5, 223]⟩,
  ⟨240853, 2, [2, 2, 3, 20071]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨4817, 3, [2, 2, 2, 2, 7, 43]⟩,
  ⟨289021, 11, [2, 2, 3, 5, 4817]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨346793, 3, [2, 2, 2, 67, 647]⟩,
  ⟨2477, 2, [2, 2, 619]⟩,
  ⟨34679, 7, [2, 7, 2477]⟩,
  ⟨416149, 6, [2, 2, 3, 34679]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨83227, 5, [2, 3, 11, 13, 97]⟩,
  ⟨499363, 3, [2, 3, 83227]⟩,
  ⟨1933, 5, [2, 2, 3, 7, 23]⟩,
  ⟨599231, 19, [2, 5, 31, 1933]⟩,
  ⟨2179, 7, [2, 3, 3, 11, 11]⟩,
  ⟨719071, 6, [2, 3, 5, 11, 2179]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨143813, 2, [2, 2, 157, 229]⟩,
  ⟨862879, 3, [2, 3, 143813]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨1035451, 3, [2, 3, 3, 3, 5, 5, 13, 59]⟩,
  ⟨9413, 3, [2, 2, 13, 181]⟩,
  ⟨1242517, 2, [2, 2, 3, 11, 9413]⟩,
  ⟨1491013, 6, [2, 2, 3, 3, 83, 499]⟩,
  ⟨1789201, 13, [2, 2, 2, 2, 3, 3, 5, 5, 7, 71]⟩,
  ⟨56501, 3, [2, 2, 5, 5, 5, 113]⟩,
  ⟨2147039, 11, [2, 19, 56501]⟩,
  ⟨107351, 19, [2, 5, 5, 19, 113]⟩,
  ⟨644107, 2, [2, 3, 107351]⟩,
  ⟨2576429, 2, [2, 2, 644107]⟩,
  ⟨4861, 11, [2, 2, 3, 3, 3, 3, 3, 5]⟩,
  ⟨29167, 3, [2, 3, 4861]⟩,
  ⟨3091703, 5, [2, 53, 29167]⟩,
  ⟨11311, 3, [2, 3, 5, 13, 29]⟩,
  ⟨3710009, 3, [2, 2, 2, 41, 11311]⟩,
  ⟨4452001, 13, [2, 2, 2, 2, 2, 3, 5, 5, 5, 7, 53]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨2671199, 11, [2, 47, 157, 181]⟩,
  ⟨5342399, 19, [2, 2671199]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨6410869, 2, [2, 2, 3, 487, 1097]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨1663, 3, [2, 3, 277]⟩,
  ⟨7693039, 3, [2, 3, 3, 257, 1663]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨20981, 2, [2, 2, 5, 1049]⟩,
  ⟨9231641, 3, [2, 2, 2, 5, 11, 20981]⟩,
  ⟨11077949, 2, [2, 2, 7, 17, 17, 37, 37]⟩,
  ⟨33569, 3, [2, 2, 2, 2, 2, 1049]⟩,
  ⟨67139, 2, [2, 33569]⟩,
  ⟨13293523, 2, [2, 3, 3, 11, 67139]⟩,
  ⟨2357, 2, [2, 2, 19, 31]⟩,
  ⟨443117, 2, [2, 2, 47, 2357]⟩,
  ⟨2658703, 3, [2, 3, 443117]⟩,
  ⟨15952219, 2, [2, 3, 2658703]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨4597, 5, [2, 2, 3, 383]⟩,
  ⟨27583, 3, [2, 3, 4597]⟩,
  ⟨19142603, 2, [2, 347, 27583]⟩,
  ⟨997, 7, [2, 2, 3, 83]⟩,
  ⟨95713, 5, [2, 2, 2, 2, 2, 3, 997]⟩,
  ⟨22971121, 11, [2, 2, 2, 2, 3, 5, 95713]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩,
  ⟨27565327, 6, [2, 3, 3, 3, 457, 1117]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨2741, 2, [2, 2, 5, 137]⟩,
  ⟨33078389, 2, [2, 2, 7, 431, 2741]⟩,
  ⟨39694051, 2, [2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 11, 11]⟩,
  ⟨1667, 2, [2, 7, 7, 17]⟩,
  ⟨47632859, 2, [2, 7, 13, 157, 1667]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨28579709, 2, [2, 2, 23, 241, 1289]⟩,
  ⟨57159419, 2, [2, 28579709]⟩,
  ⟨149111, 7, [2, 5, 13, 31, 37]⟩,
  ⟨298223, 5, [2, 149111]⟩,
  ⟨68591291, 2, [2, 5, 23, 298223]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨82309541, 3, [2, 2, 5, 29, 191, 743]⟩,
  ⟨98771401, 17, [2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 13, 67]⟩,
  ⟨11353, 7, [2, 2, 2, 3, 11, 43]⟩,
  ⟨340591, 6, [2, 3, 5, 11353]⟩,
  ⟨118525669, 2, [2, 2, 3, 29, 340591]⟩,
  ⟨6491, 2, [2, 5, 11, 59]⟩,
  ⟨142230793, 5, [2, 2, 2, 3, 11, 83, 6491]⟩]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certs_ok : tableOK [2] certificates = true := by decide +kernel

private theorem certs_prime : ∀ p ∈ certificates.map PrimeCert.p, p.Prime :=
  table_primes (by simp [Nat.prime_two]) certs_ok

private def ChainTo (cutoff : ℕ) : ℕ → List ℕ → Prop
  | a, [] => cutoff ≤ a
  | a, b :: bs => a < b ∧ 5*b ≤ 6*a ∧ b.Prime ∧ ChainTo cutoff b bs

private theorem chain_covers {cutoff a B : ℕ} {xs : List ℕ}
    (hch : ChainTo cutoff a xs) (ha : a.Prime) (hAB : a ≤ B) (hc : B < cutoff) :
    ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ 5*B ≤ 6*p := by
  induction xs generalizing a with
  | nil =>
    have h : cutoff ≤ a := hch
    omega
  | cons b bs ih =>
    obtain ⟨_, hgap, hbp, htail⟩ := (show a < b ∧ 5*b ≤ 6*a ∧ b.Prime ∧ ChainTo cutoff b bs from hch)
    by_cases hb : B < b
    · exact ⟨a, ha, hAB, by omega⟩
    · exact ih htail hbp (by omega)

private def primeChain : List ℕ :=
  [163, 193, 229, 271, 317, 379, 449, 523,
   619, 739, 883, 1051, 1259, 1499, 1789, 2143,
   2557, 3067, 3677, 4409, 5281, 6337, 7603, 9109,
   10909, 13063, 15671, 18803, 22549, 27043, 32443, 38923,
   46703, 56041, 67247, 80687, 96823, 116177, 139409, 167269,
   200713, 240853, 289021, 346793, 416149, 499363, 599231, 719071,
   862879, 1035451, 1242517, 1491013, 1789201, 2147039, 2576429, 3091703,
   3710009, 4452001, 5342399, 6410869, 7693039, 9231641, 11077949, 13293523,
   15952219, 19142603, 22971121, 27565327, 33078389, 39694051, 47632859, 57159419,
   68591291, 82309541, 98771401, 118525669, 142230793]


private def chainBounds (cutoff : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (cutoff ≤ a)
  | a, b :: bs => decide (a < b ∧ 5*b ≤ 6*a) && chainBounds cutoff b bs

private theorem chainFromBounds {cutoff a : ℕ} {xs : List ℕ}
    (hc : chainBounds cutoff a xs = true) (hp : ∀ q ∈ xs, q.Prime) :
    ChainTo cutoff a xs := by
  induction xs generalizing a with
  | nil => simpa [chainBounds, ChainTo] using hc
  | cons b bs ih =>
    simp only [chainBounds, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.1, hc.1.2, hp b (by simp), ih hc.2 (fun r hr => hp r (by simp [hr]))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prime_chain_mem :
    (139 :: primeChain).all (fun p => (certificates.map PrimeCert.p).contains p) = true := by
  decide +kernel

private theorem chainOK : ChainTo 120000000 139 primeChain := by
  apply chainFromBounds (by decide +kernel)
  intro p hp
  apply certs_prime
  exact List.contains_iff_mem.mp (List.all_eq_true.mp prime_chain_mem p (by simp [hp]))

private theorem prime139 : Nat.Prime 139 := certs_prime _
  (List.contains_iff_mem.mp (List.all_eq_true.mp prime_chain_mem 139 (by simp)))

theorem prime_backwards {B : ℕ} (hB : 144 ≤ B) :
    ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ 5*B ≤ 6*p := by
  by_cases hc : B < 120000000
  · exact chain_covers chainOK prime139 (by omega) hc
  · exact prime_backwards_large (by omega)

end NaguraElementary

namespace BerkeleyFloor

/-- The model interval (B,5B/3] contains at least as many multiples as
    (A,B] if A ≥ B/2 and the period is at most B/2. -/
theorem domination {A B p d : ℕ} (hd : 0 < d) (hlarge : 2*d ≤ B)
    (hA : B ≤ 2*A) (hp : 5*B ≤ 6*p) :
    B/d - A/d ≤ (2*p)/d - B/d := by
  let k := B/d
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hd).2 hlarge
  have hkd : k*d ≤ B := Nat.div_mul_le_self B d
  have h1 : (k/2)*d ≤ A := by
    have h : 2*((k/2)*d) ≤ k*d := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right d (by omega)
    omega
  have h2 : (5*k/3)*d ≤ 2*p := by
    have h : 3*((5*k/3)*d) ≤ 5*(k*d) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right d (by omega)
    omega
  have hf1 := (Nat.le_div_iff_mul_le hd).2 h1
  have hf2 := (Nat.le_div_iff_mul_le hd).2 h2
  change k - A/d ≤ (2*p)/d - k
  omega

/-- At a sufficiently small period, there is a spare multiple. -/
theorem strictDomination {A B p d : ℕ} (hd : 0 < d) (hlarge : 12*d ≤ B)
    (hA : B ≤ 2*A) (hAB : A ≤ B) (hp : 5*B ≤ 6*p) :
    B/d - A/d + 1 ≤ (2*p)/d - B/d := by
  let k := B/d
  have hk : 12 ≤ k := (Nat.le_div_iff_mul_le hd).2 hlarge
  have hkd : k*d ≤ B := Nat.div_mul_le_self B d
  have h1 : (k/2)*d ≤ A := by
    have h : 2*((k/2)*d) ≤ k*d := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right d (by omega)
    omega
  have h2 : (5*k/3)*d ≤ 2*p := by
    have h : 3*((5*k/3)*d) ≤ 5*(k*d) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right d (by omega)
    omega
  have hf1 := (Nat.le_div_iff_mul_le hd).2 h1
  have hf2 := (Nat.le_div_iff_mul_le hd).2 h2
  have hm : A/d ≤ k := Nat.div_le_div_right hAB
  change k - A/d + 1 ≤ (2*p)/d - k
  omega

end BerkeleyFloor

namespace BerkeleyFloor

/-- Outside the narrow interval above the largest prime, each individual
    period contributes a nonnegative difference. -/
theorem favorable {A B p d : ℕ} (hd : 0 < d) (hA : B ≤ 2*A)
    (hp : 5*B ≤ 6*p) (hgood : d ≤ p ∨ B < d) :
    2 * (B/d) ≤ A/d + (2*p)/d := by
  by_cases hsmall : 2*d ≤ B
  · have h := domination hd hsmall hA hp
    have hc : B/d ≤ (2*p)/d := Nat.div_le_div_right (by omega)
    omega
  · obtain hgood | hgood := hgood
    · have h1 : B/d < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
      have h0 : 0 ≤ A/d := Nat.zero_le _
      have h2 : 2 ≤ (2*p)/d := (Nat.le_div_iff_mul_le hd).2 (by omega)
      omega
    · simp [Nat.div_eq_of_lt hgood]

/-- A period in the exceptional range can lose at most one multiple. -/
theorem adverse {A B p d : ℕ} (hd : 0 < d) (hp : 5*B ≤ 6*p)
    (hexc : p < d ∧ d ≤ B) :
    2 * (B/d) ≤ A/d + (2*p)/d + 1 := by
  have h1 : B/d < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have h0 : 0 ≤ A/d := Nat.zero_le _
  have h2 : 1 ≤ (2*p)/d := (Nat.le_div_iff_mul_le hd).2 (by omega)
  omega

/-- Two positive powers of the same prime cannot both lie in the
    exceptional interval. -/
theorem exceptional_unique {B p q i j : ℕ} (hq : 2 ≤ q) (hp : 5*B ≤ 6*p)
    (hi : p < q^i ∧ q^i ≤ B) (hj : p < q^j ∧ q^j ≤ B) : i = j := by
  have once {r s : ℕ} (hrs : r < s) (hr : p < q^r) (hs : q^s ≤ B) : False := by
    have hmono : q^(r+1) ≤ q^s := Nat.pow_le_pow_right (by omega) (by omega)
    have htwice : 2*q^r ≤ q^(r+1) := by
      rw [pow_succ, Nat.mul_comm (q^r) q]
      exact Nat.mul_le_mul_right _ hq
    omega
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact once hlt hi.1 hj.2
  · exact once hlt hj.1 hi.2

end BerkeleyFloor

namespace BerkeleyFloor
open Nat Finset

theorem fact_divisibility {A B p : ℕ} (hAB : A ≤ B) (hA : B ≤ 2*A)
    (hB : 144 ≤ B) (hp : 5*B ≤ 6*p)
    (hmax : ∀ q ≤ B, Nat.Prime q → q ≤ p) :
    B ! * B ! ∣ A ! * (2*p)! := by
  classical
  have hBC : B ≤ 2*p := by omega
  apply (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero B)
    (Nat.factorial_ne_zero B)) (Nat.mul_ne_zero (Nat.factorial_ne_zero A)
    (Nat.factorial_ne_zero (2*p)))).1
  rw [Finsupp.le_def]
  intro q
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply]
  by_cases hq : Nat.Prime q
  · let K := 2*p+2
    have hl {z : ℕ} (hz : z ≤ 2*p) : Nat.log q z < K :=
      lt_of_le_of_lt ((Nat.log_le_self q z).trans hz) (by dsimp [K]; omega)
    rw [Nat.factorization_factorial hq (hl hBC),
      Nat.factorization_factorial hq (hl (hAB.trans hBC)),
      Nat.factorization_factorial hq (hl le_rfl)]
    let S := Finset.Ico 1 K
    change (∑ i ∈ S, B/q^i) + (∑ i ∈ S, B/q^i) ≤
      (∑ i ∈ S, A/q^i) + (∑ i ∈ S, (2*p)/q^i)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpos (i : ℕ) : 0 < q^i := pow_pos hq.pos i
    have hnormal (i : ℕ) (hi : ¬ (p < q^i ∧ q^i ≤ B)) :
        B/q^i + B/q^i ≤ A/q^i + (2*p)/q^i := by
      have h := favorable (hpos i) hA hp (by omega)
      omega
    by_cases he : ∃ j ∈ S, p < q^j ∧ q^j ≤ B
    · obtain ⟨j, hj, hex⟩ := he
      have hj1 : j ≠ 1 := by
        intro h
        subst j
        simp only [pow_one] at hex
        exact (not_lt_of_ge (hmax q hex.2 hq)) hex.1
      have hj2 : 2 ≤ j := by
        have := (Finset.mem_Ico.mp hj).1
        omega
      have hqB : q^2 ≤ B :=
        (Nat.pow_le_pow_right hq.pos hj2).trans hex.2
      have h12 : 12*q ≤ B := by
        by_cases hq12 : q ≤ 12
        · omega
        · exact (show 12*q ≤ q^2 by
            rw [pow_two]
            exact Nat.mul_le_mul_right q (by omega)).trans hqB
      have hone : 1 ∈ S := Finset.mem_Ico.mpr ⟨le_rfl, by dsimp [K]; omega⟩
      have hsum :
          (∑ i ∈ S, ((B/q^i + B/q^i) + (if i = 1 then 1 else 0))) ≤
          (∑ i ∈ S, ((A/q^i + (2*p)/q^i) + (if i = j then 1 else 0))) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hi1 : i = 1
        · subst i
          have hs := strictDomination hq.pos h12 hA hAB hp
          have hm := Nat.div_le_div_right (c := q) hAB
          simp only [pow_one, if_true, if_neg (Ne.symm hj1), add_zero]
          omega
        · by_cases hij : i = j
          · subst i
            have ha := adverse (hpos j) hp hex (A := A)
            simp only [if_neg hj1, if_true, add_zero]
            omega
          · have hn := hnormal i (fun h => hij (exceptional_unique hq.two_le hp h hex))
            simpa only [if_neg hi1, if_neg hij, add_zero] using hn
      simp only [Finset.sum_add_distrib] at hsum
      have ha : (∑ i ∈ S, if i = 1 then (1 : ℕ) else 0) = 1 := by simp [hone]
      have hb : (∑ i ∈ S, if i = j then (1 : ℕ) else 0) = 1 := by simp [hj]
      simp only [ha, hb] at hsum
      simpa only [Finset.sum_add_distrib] using Nat.le_of_add_le_add_right hsum
    · exact Finset.sum_le_sum fun i hi => hnormal i (fun ex => he ⟨i, hi, ex⟩)
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hq, add_zero, le_refl]

end BerkeleyFloor

namespace BerkeleyFloor
open Nat Finset

def intervalProduct (a b : ℕ) : ℕ := ∏ k ∈ Icc (a+1) b, k

private theorem factorial_split {a b : ℕ} (h : a ≤ b) :
    a ! * intervalProduct a b = b ! := by
  calc
    _ = (∏ i ∈ Ico 1 (a+1), i) * ∏ i ∈ Ico (a+1) (b+1), i := by
      rw [intervalProduct, Finset.Ico_add_one_right_eq_Icc (a+1) b, Finset.prod_Ico_id_eq_factorial]
    _ = ∏ i ∈ Ico 1 (b+1), i :=
      Finset.prod_Ico_consecutive (fun i => i) (by omega) (by omega)
    _ = _ := Finset.prod_Ico_id_eq_factorial b

theorem interval_divisibility {A B p : ℕ} (hAB : A ≤ B) (hA : B ≤ 2*A)
    (hB : 144 ≤ B) (hp : 5*B ≤ 6*p)
    (hmax : ∀ q ≤ B, Nat.Prime q → q ≤ p) :
    intervalProduct A B ∣ intervalProduct B (2*p) := by
  have hBC : B < 2*p := by omega
  have h1 := factorial_split hAB
  have h2 := factorial_split hBC.le
  have hd := fact_divisibility hAB hA hB hp hmax
  rw [← h2, ← h1] at hd
  have hd' : (A ! * (A ! * intervalProduct A B)) * intervalProduct A B ∣
      (A ! * (A ! * intervalProduct A B)) * intervalProduct B (2*p) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hd
  exact Nat.dvd_of_mul_dvd_mul_left (by
    exact Nat.mul_pos (Nat.factorial_pos A) (by rw [h1]; exact Nat.factorial_pos B)) hd'

theorem least_of_prime {A B p : ℕ} (hBC : B < 2*p)
    (hpA : A < p) (hpB : p ≤ B) (hpp : p.Prime)
    (hd : intervalProduct A B ∣ intervalProduct B (2*p)) :
    IsLeast {C : ℕ | B < C ∧ intervalProduct A B ∣ intervalProduct B C} (2*p) := by
  refine ⟨⟨hBC, hd⟩, ?_⟩
  intro C hC
  change B < C ∧ intervalProduct A B ∣ intervalProduct B C at hC
  by_contra! hlt
  have hpd : p ∣ intervalProduct A B :=
    Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, hpB⟩)
  have hpd' := hpd.trans hC.2
  obtain ⟨k, hk, hdv⟩ := (hpp.prime.dvd_finsetProd_iff (fun k : ℕ => k)).mp hpd'
  rcases hdv with ⟨e, he⟩
  have hkr := Finset.mem_Icc.mp hk
  have hp0 := hpp.pos
  have hpe : 2 ≤ e := by
    by_contra! he'
    interval_cases e <;> simp_all
    omega
  have hl := Nat.mul_le_mul_left p hpe
  omega

end BerkeleyFloor

namespace BerkeleyFloor
open OMA.S_oeis_a090907

private theorem row_end_step (n : ℕ) :
    rowEnd (n+2) = sInf {C : ℕ | rowEnd (n+1) < C ∧
      intervalProduct (rowEnd n) (rowEnd (n+1)) ∣ intervalProduct (rowEnd (n+1)) C} := rfl

private theorem rowEnd_2 : rowEnd 2 = 2 := by
  rw [row_end_step 0]
  change sInf {C : ℕ | 1 < C ∧ intervalProduct 0 1 ∣ intervalProduct 1 C} = 2
  apply IsLeast.csInf_eq
  refine ⟨⟨by decide, by decide +kernel⟩, ?_⟩
  intro C h
  exact h.1

private theorem rowEnd_3 : rowEnd 3 = 4 := by
  rw [row_end_step 1, rowEnd_2]
  change sInf {C : ℕ | 2 < C ∧ intervalProduct 1 2 ∣ intervalProduct 2 C} = 4
  exact (least_of_prime (A:=1) (B:=2) (p:=2)
    (by decide) (by decide) (by decide) Nat.prime_two (by decide +kernel)).csInf_eq

private theorem rowEnd_4 : rowEnd 4 = 8 := by
  rw [row_end_step 2, rowEnd_3, rowEnd_2]
  apply IsLeast.csInf_eq
  refine ⟨⟨by decide, by decide +kernel⟩, ?_⟩
  intro C hc
  change 4 < C ∧ intervalProduct 2 4 ∣ intervalProduct 4 C at hc
  by_contra! h
  interval_cases C <;> exact (by decide +kernel : ¬ intervalProduct 2 4 ∣ _) hc.2

private theorem rowEnd_5 : rowEnd 5 = 14 := by
  rw [row_end_step 3, rowEnd_4, rowEnd_3]
  exact (least_of_prime (A:=4) (B:=8) (p:=7)
    (by decide) (by decide) (by decide) (by norm_num) (by decide +kernel)).csInf_eq

private theorem rowEnd_6 : rowEnd 6 = 26 := by
  rw [row_end_step 4, rowEnd_5, rowEnd_4]
  exact (least_of_prime (A:=8) (B:=14) (p:=13)
    (by decide) (by decide) (by decide) (by norm_num) (by decide +kernel)).csInf_eq

private theorem rowEnd_7 : rowEnd 7 = 46 := by
  rw [row_end_step 5, rowEnd_6, rowEnd_5]
  exact (least_of_prime (A:=14) (B:=26) (p:=23)
    (by decide) (by decide) (by decide) (by norm_num) (by decide +kernel)).csInf_eq

private theorem rowEnd_8 : rowEnd 8 = 86 := by
  rw [row_end_step 6, rowEnd_7, rowEnd_6]
  exact (least_of_prime (A:=26) (B:=46) (p:=43)
    (by decide) (by decide) (by decide) (by norm_num) (by decide +kernel)).csInf_eq

private theorem rowEnd_9 : rowEnd 9 = 166 := by
  rw [row_end_step 7, rowEnd_8, rowEnd_7]
  exact (least_of_prime (A:=46) (B:=86) (p:=83)
    (by decide) (by decide) (by decide) (by norm_num) (by decide +kernel)).csInf_eq

private theorem rowEnd_10 : rowEnd 10 = 326 := by
  rw [row_end_step 8, rowEnd_9, rowEnd_8]
  exact (least_of_prime (A:=86) (B:=166) (p:=163)
    (by decide) (by decide) (by decide) (by norm_num) (by decide +kernel)).csInf_eq

end BerkeleyFloor

namespace BerkeleyFloor
open OMA.S_oeis_a090907

private theorem maxPrime_eq {n p : ℕ}
    (hn : rowEnd (n-1) < p) (hp : p ≤ rowEnd n) (hpp : p.Prime)
    (hmax : ∀ q ≤ rowEnd n, Nat.Prime q → q ≤ p) : maxPrime n = p := by
  unfold maxPrime row
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    have h := Finset.mem_filter.mp hq
    exact hmax q (Finset.mem_Icc.mp h.1).2 h.2
  · exact Finset.le_sup (f:=id)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp⟩, hpp⟩)

private theorem bertrand_step {n : ℕ} (hn : 9 ≤ n)
    (hval : rowEnd n = 2*A006992 (n-1))
    (hsize : 144 ≤ rowEnd n)
    (hgrowth : 5*rowEnd (n-1) ≤ 3*rowEnd n)
    (hcap : rowEnd n ≤ 2*rowEnd (n-1)) :
    rowEnd (n+1) = 2*A006992 n ∧
    144 ≤ rowEnd (n+1) ∧
    5*rowEnd n ≤ 3*rowEnd (n+1) ∧
    rowEnd (n+1) ≤ 2*rowEnd n ∧
    maxPrime n = A006992 n := by
  let B := rowEnd n
  let A := rowEnd (n-1)
  let p := Nat.findGreatest Nat.Prime B
  have hpp : Nat.Prime p := Nat.findGreatest_spec (P:=Nat.Prime)
    (show 2 ≤ B by dsimp [B]; omega) Nat.prime_two
  have hpB : p ≤ B := Nat.findGreatest_le _
  have hpmax (q : ℕ) (hq : q ≤ B) (hpq : Nat.Prime q) : q ≤ p :=
    Nat.le_findGreatest hq hpq
  obtain ⟨q, hqp, hqB, hqgrowth⟩ := NaguraElementary.prime_backwards hsize
  have hqp' := hpmax q hqB hqp
  have hpg : 5*B ≤ 6*p := by dsimp [B] at *; omega
  have hpA : A < p := by dsimp [A, B] at *; omega
  have hAB : A ≤ B := by dsimp [A, B] at *; omega
  have hpstrict : p < B := by
    by_contra! hh
    have hEq : p = B := by omega
    have hev : 2 ∣ p := ⟨A006992 (n-1), by simpa [hEq, B] using hval⟩
    rcases (Nat.dvd_prime hpp).mp hev with h | h
    · omega
    · dsimp [B] at *; omega
  have hfind : Nat.findGreatest Nat.Prime (B-1) = p := by
    apply le_antisymm
    · exact Nat.findGreatest_mono_right Nat.Prime (Nat.sub_le _ _)
    · exact Nat.le_findGreatest (by omega) hpp
  have hin : A006992 n = p := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    change Nat.findGreatest Nat.Prime (2*A006992 (k+1)-1) = p
    have hval' : B = 2*A006992 (k+1) := by
      change rowEnd (k+2) = 2*A006992 (k+1)
      simpa using hval
    rwa [← hval']
  have hd := interval_divisibility hAB hcap hsize hpg hpmax
  have hleast := least_of_prime (by omega : B < 2*p) hpA hpB hpp hd
  have hend : rowEnd (n+1) = 2*p := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    rw [row_end_step k]
    exact hleast.csInf_eq
  have hm : maxPrime n = p := maxPrime_eq hpA hpB hpp hpmax
  refine ⟨by omega, by dsimp [B] at *; omega, by dsimp [B] at *; omega,
    by dsimp [B] at *; omega, by omega⟩

end BerkeleyFloor

namespace BerkeleyFloor
open OMA.S_oeis_a090907

private theorem row_invariant (n : ℕ) (hn : 9 ≤ n) :
    rowEnd n = 2*A006992 (n-1) ∧
    144 ≤ rowEnd n ∧ 5*rowEnd (n-1) ≤ 3*rowEnd n ∧
    rowEnd n ≤ 2*rowEnd (n-1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [rowEnd_9, show 9-1 = 8 by decide, rowEnd_8]
    decide +kernel
  | succ n hn ih =>
    obtain ⟨he, hs, hg, hc⟩ := ih
    obtain ⟨he', hs', hg', hc', _⟩ := bertrand_step hn he hs hg hc
    simpa using And.intro he' (And.intro hs' (And.intro hg' hc'))

theorem solve : type_of% @OMA.S_oeis_a090907.main := by
  intro n hn
  by_cases hlarge : 10 ≤ n
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    have hk : 9 ≤ k := by omega
    obtain ⟨he, hs, hg, hc⟩ := row_invariant k hk
    obtain ⟨he', _, _, _, hm⟩ := bertrand_step hk he hs hg hc
    simp only [Nat.add_sub_cancel]
    exact ⟨he'.trans (congrArg (2 * ·) hm.symm), hm⟩
  · interval_cases n <;>
      simp only [maxPrime, row, Nat.reduceSub, rowEnd_3, rowEnd_4, rowEnd_5,
        rowEnd_6, rowEnd_7, rowEnd_8, rowEnd_9] <;> decide +kernel

end BerkeleyFloor

theorem OMA.solution : type_of% @OMA.S_oeis_a090907.main := BerkeleyFloor.solve
