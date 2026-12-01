import OMAStatements.S_mo_282451
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-!
# Local Gaussian limit for equal-sum partitions of an arithmetic progression

Finite Fourier inversion expresses the proportion of equal-sum partitions as
a cosine product integral on one fundamental interval. A geometric sum and
a lag bound give exponential decay away from the zero arc; coprimality rules
out the other near-resonant arcs. After rescaling by m^(3/2), the zero arc
converges by a Gaussian domination argument.
-/

open scoped BigOperators
open Finset MeasureTheory

namespace APSubset

private noncomputable def freq (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))

private theorem integral_freq (k : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), freq k x) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else (0 : ℂ) := by
  by_cases hk : k = 0
  · simp [hk, freq]
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    unfold freq
    rw [integral_exp_mul_complex hc, if_neg hk]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [show (k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
    simp [Complex.exp_int_mul_two_pi_mul_I]

private theorem prod_freq {ι : Type} (s : Finset ι) (w : ι → ℤ) (x : ℝ) :
    ∏ j ∈ s, freq (w j) x = freq (∑ j ∈ s, w j) x := by
  unfold freq
  rw [← Complex.exp_sum]
  congr 1
  simp [Int.cast_sum, sum_mul]

private theorem sum_sdiff_int {ι : Type} [DecidableEq ι] (s A : Finset ι)
    (w : ι → ℤ) (hA : A ⊆ s) :
    ∑ j ∈ s \ A, w j = (∑ j ∈ s, w j) - ∑ j ∈ A, w j := by
  rw [eq_sub_iff_add_eq]
  exact sum_sdiff hA

private theorem product_exp_expand {ι : Type} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℤ) (x : ℝ) :
    (∏ j ∈ s, (freq (w j) x + freq (-w j) x)) =
      ∑ A ∈ s.powerset, freq (2 * (∑ j ∈ A, w j) - ∑ j ∈ s, w j) x := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro A hA
  rw [prod_freq, prod_freq, Finset.sum_neg_distrib,
      sum_sdiff_int s A w (Finset.mem_powerset.mp hA)]
  unfold freq
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integral_product_exp {ι : Type} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∏ j ∈ s, (freq (w j) x + freq (-w j) x)) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ((s.powerset.filter fun A => 2 * (∑ j ∈ A, w j) = ∑ j ∈ s, w j).card : ℂ) := by
  simp_rw [product_exp_expand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_freq, sub_eq_zero]
    rw [← sum_filter]
    simp [mul_comm]
  · intro A hA
    apply Continuous.intervalIntegrable
    unfold freq
    fun_prop

end APSubset
namespace APSubset

private theorem integral_freq_even (k : ℤ) (hk : Even k) :
    (∫ x in (-Real.pi/2)..(Real.pi/2), freq k x) =
      if k = 0 then (Real.pi : ℂ) else 0 := by
  by_cases hn : k = 0
  · simp [hn, freq, intervalIntegral.integral_const]
    ring
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    unfold freq
    rw [integral_exp_mul_complex hc, if_neg hn]
    obtain ⟨l, hl⟩ := hk
    have e : (k : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
        (k : ℂ) * Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) +
          (l : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hl]
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private theorem integral_product_exp_even {ι : Type} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℤ) (h : Even (∑ j ∈ s, w j)) :
    (∫ x in (-Real.pi / 2)..(Real.pi / 2), ∏ j ∈ s, (freq (w j) x + freq (-w j) x)) =
      (Real.pi : ℂ) *
        ((s.powerset.filter fun A => 2 * (∑ j ∈ A, w j) = ∑ j ∈ s, w j).card : ℂ) := by
  simp_rw [product_exp_expand]
  rw [intervalIntegral.integral_finsetSum]
  · have he (A : Finset ι) : Even (2 * (∑ j ∈ A, w j) - ∑ j ∈ s, w j) :=
      (even_two_mul _).sub h
    simp_rw [fun A => integral_freq_even _ (he A), sub_eq_zero]
    rw [← sum_filter]
    simp [mul_comm]
  · intro A hA
    apply Continuous.intervalIntegrable
    unfold freq
    fun_prop

end APSubset
namespace APSubset

private lemma freq_sum_cos (k : ℤ) (x : ℝ) :
    freq k x + freq (-k) x = 2 * (Real.cos ((k : ℝ) * x) : ℂ) := by
  unfold freq
  rw [Complex.ofReal_cos]
  have h1 : (k : ℂ) * Complex.I * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : ((-k : ℤ) : ℂ) * Complex.I * (x : ℂ) =
      -((((k : ℝ) * x : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [h1,h2,← Complex.cos_add_sin_I,← Complex.cos_sub_sin_I]
  ring

private theorem integral_product_cos_even {ι : Type} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℤ) (h : Even (∑ j ∈ s, w j)) :
    2 ^ s.card * (∫ x in (-Real.pi / 2)..(Real.pi / 2), ∏ j ∈ s, Real.cos ((w j : ℝ) * x)) =
      Real.pi * ((s.powerset.filter fun A => 2 * (∑ j ∈ A, w j) = ∑ j ∈ s, w j).card : ℝ) := by
  have hi := integral_product_exp_even s w h
  simp_rw [freq_sum_cos, Finset.prod_mul_distrib, Finset.prod_const, ← Complex.ofReal_prod] at hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hi
  exact_mod_cast hi

end APSubset
namespace APSubset

private theorem integral_prod_cos_nat {ι : Type} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℕ) (h : Even (∑ j ∈ s, w j)) :
    2 ^ s.card * (∫ x in (-Real.pi / 2)..(Real.pi / 2), ∏ j ∈ s, Real.cos ((w j : ℝ) * x)) =
      Real.pi * ((s.powerset.filter fun A => 2 * (∑ j ∈ A, w j) = ∑ j ∈ s, w j).card : ℝ) := by
  obtain ⟨l, hl⟩ := h
  have he : Even (∑ j ∈ s, (w j : ℤ)) := by
    refine ⟨(l : ℤ), ?_⟩
    exact_mod_cast hl
  have hf (A : Finset ι) :
      (2 * ∑ j ∈ A, (w j : ℤ)) = (∑ j ∈ s, (w j : ℤ)) ↔
      (2 * ∑ j ∈ A, w j) = ∑ j ∈ s, w j := by
    exact_mod_cast Iff.rfl
  have e := integral_product_cos_even s (fun j => (w j : ℤ)) he
  simp only [Int.cast_natCast, hf] at e
  exact e

end APSubset

namespace APSubset

open Finset

private theorem abs_cos_le_exp_neg_sin_sq (x : ℝ) :
    |Real.cos x| ≤ Real.exp (-(Real.sin x)^2/2) := by
  have hw := Real.add_one_le_exp (-(Real.sin x)^2)
  have he : |Real.cos x| ^ 2 ≤ Real.exp (-(Real.sin x)^2/2) ^ 2 := by
    rw [sq_abs, pow_two (Real.exp _), ← Real.exp_add]
    rw [show -(Real.sin x)^2 / 2 + -(Real.sin x)^2 / 2 =
        -(Real.sin x)^2 by ring]
    linarith [Real.sin_sq_add_cos_sq x]
  exact (sq_le_sq₀ (abs_nonneg _) (Real.exp_pos _).le).mp he

private theorem prod_abs_cos_le_exp_neg_sum_sin_sq {ι : Type} (s : Finset ι) (w : ι → ℝ) :
    |∏ j ∈ s, Real.cos (w j)| ≤ Real.exp (-(∑ j ∈ s, (Real.sin (w j))^2)/2) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ j ∈ s, Real.exp (-(Real.sin (w j))^2/2) :=
      Finset.prod_le_prod (by intro i hi; exact abs_nonneg _) (by intro i hi; exact abs_cos_le_exp_neg_sin_sq _)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_neg_distrib]

private theorem sin_pi_distance (x : ℝ) (k : ℤ) (h : |x - k| ≤ 1 / 2) :
    2 * |x - k| ≤ |Real.sin (Real.pi * x)| := by
  have he : Real.pi * x - (k : ℝ) * Real.pi = Real.pi * (x - k) := by ring
  have ht := Real.mul_abs_le_abs_sin (x := Real.pi * (x - k)) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
  rw [abs_mul, abs_of_pos Real.pi_pos] at ht
  have hp : (2 / Real.pi) * (Real.pi * |x - k|) = 2 * |x - k| := by
    field_simp
  rw [hp, ← he, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
    one_zpow, one_mul] at ht
  exact ht

private theorem sin_sub_abs_le (x y : ℝ) :
    |Real.sin (x-y)| ≤ |Real.sin x| + |Real.sin y| := by
  rw [Real.sin_sub]
  calc
    _ ≤ |Real.sin x * Real.cos y| + |Real.cos x * Real.sin y| := abs_sub _ _
    _ ≤ _ := by
      simp only [abs_mul]
      have h₁ := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (abs_nonneg (Real.sin x))
      have h₂ := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one x) (abs_nonneg (Real.sin y))
      simpa using add_le_add h₁ h₂

private theorem sin_sq_le_two_sq_add_of_sub (x y : ℝ) :
    Real.sin (x-y)^2 ≤ 2 * (Real.sin x ^2 + Real.sin y ^2) := by
  have h := sin_sub_abs_le x y
  have hs : |Real.sin (x-y)|^2 ≤ (|Real.sin x| + |Real.sin y|)^2 :=
    (sq_le_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mpr h
  nlinarith [sq_abs (Real.sin (x-y)), sq_abs (Real.sin x), sq_abs (Real.sin y),
    sq_nonneg (|Real.sin x| - |Real.sin y|)]

end APSubset

open scoped BigOperators
open Finset

namespace APSubset

private noncomputable def cis (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

private lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis, mul_add, Complex.exp_add]

private lemma cis_mul_nat (x : ℝ) (j : ℕ) : cis ((j:ℝ)*x) = cis x ^ j := by
  induction j with
  | zero => simp [cis]
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, cis_add, ih, pow_succ]

private lemma cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private lemma cis_re (x : ℝ) : (cis x).re = Real.cos x := by
  unfold cis
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma cis_sub_norm (x : ℝ) : ‖cis (2*x)-1‖ = 2 * |Real.sin x| := by
  rw [cis, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*x)/2=x by ring]
  simp [Real.norm_eq_abs]

private lemma geom_bound (s b : ℝ) (m : ℕ) :
    ‖∑ j ∈ range m, cis (b+(j:ℝ)*s)‖ * (2 * |Real.sin (s/2)|) ≤ 2 := by
  simp_rw [cis_add, cis_mul_nat]
  rw [← mul_sum, norm_mul, cis_norm, one_mul]
  have h := cis_sub_norm (s/2)
  rw [show 2*(s/2)=s by ring] at h
  rw [← h, ← norm_mul, geom_sum_mul]
  calc
    ‖cis s ^ m - 1‖ ≤ ‖cis s ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow, cis_norm]; norm_num

private lemma sin_sq_sum_from_geom (s b : ℝ) (m : ℕ) (h : 2 ≤ (m : ℝ) * |Real.sin s|) :
    (m:ℝ)/4 ≤ ∑ j ∈ range m, Real.sin (b+(j:ℝ)*s)^2 := by
  let z := ∑ j ∈ range m, cis (2*(b+(j:ℝ)*s))
  have hz : ‖z‖ * (2 * |Real.sin s|) ≤ 2 := by
    have hh := geom_bound (2*s) (2*b) m
    rw [show (2*s)/2=s by ring] at hh
    have he : z = ∑ j ∈ range m, cis (2*b+(j:ℝ)*(2*s)) := by
      unfold z
      apply sum_congr rfl
      intro j hj
      congr 1
      ring
    rw [he]
    exact hh
  have hs : 0 < |Real.sin s| := by
    by_contra! hns
    have e : |Real.sin s|=0 := le_antisymm hns (abs_nonneg _)
    norm_num [e] at h
  have hn : ‖z‖ ≤ (m:ℝ)/2 := by
    rw [← mul_le_mul_iff_left₀ (show 0 < 2 * |Real.sin s| by positivity)]
    calc
      _ ≤ 2 := hz
      _ ≤ _ := by nlinarith
  have hre : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have he : z.re = (m:ℝ) - 2*∑ j ∈ range m, Real.sin (b+(j:ℝ)*s)^2 := by
    unfold z
    simp only [Complex.re_sum, cis_re, Real.cos_two_mul_eq_one_sub, sum_sub_distrib,
      sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum]
  linarith

end APSubset

namespace APSubset

private lemma near_integer (t : ℝ) : ∃ k : ℤ, |t-(k:ℝ)| ≤ 1/2 := by
  let k := ⌊t+(1/2:ℝ)⌋
  have h₁ : (k : ℝ) ≤ t + 1/2 := Int.floor_le _
  have h₂ : t + 1/2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨k,abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma prime_fraction_distance {d r : ℕ} (hd : 0 < d) (hc : Nat.Coprime d r)
    (k : ℤ) (hk : k ≠ 0) (hkd : |k| < (d : ℤ)) (j : ℕ) (l : ℤ) :
    1/(d:ℝ) ≤ |(((d:ℝ)*(j:ℝ)-(r:ℝ))*(k:ℝ))/(d:ℝ) - (l:ℝ)| := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hval : ((d:ℤ)*(j:ℤ)-(r:ℤ))*k - l*(d:ℤ) ≠ 0 := by
    intro hz
    have H : (d:ℤ) ∣ k * (r:ℤ) := by
      refine ⟨(j:ℤ)*k-l,?_⟩
      linear_combination -hz
    have gcd : IsCoprime (d:ℤ) (r:ℤ) := by
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hc)
    have hdk : (d:ℤ) ∣ k := gcd.dvd_of_dvd_mul_right H
    have hh := Int.natAbs_le_of_dvd_ne_zero hdk hk
    have ha : Int.natAbs k < d := by
      rw [← Int.natCast_natAbs] at hkd
      exact_mod_cast hkd
    simpa using Nat.not_le_of_lt ha hh
  have hg : (1:ℤ) ≤ |((d:ℤ)*(j:ℤ)-(r:ℤ))*k-l*(d:ℤ)| := by
    have ha := abs_pos.mpr hval
    omega
  have hr : (1:ℝ) ≤ |((d:ℝ)*(j:ℝ)-(r:ℝ))*(k:ℝ)-(l:ℝ)*(d:ℝ)| := by
    exact_mod_cast hg
  rw [show (((d:ℝ)*(j:ℝ)-(r:ℝ))*(k:ℝ))/(d:ℝ) - (l:ℝ) =
    (((d:ℝ)*(j:ℝ)-(r:ℝ))*(k:ℝ)-(l:ℝ)*(d:ℝ))/(d:ℝ) by field_simp]
  rw [abs_div, abs_of_pos hdR]
  exact div_le_div_of_nonneg_right hr hdR.le

end APSubset
namespace APSubset

open Finset

private lemma sin_sq_sum_from_lag (b s : ℝ) (m lag : ℕ) (hlag : lag ≤ m) :
    ((m-lag:ℕ):ℝ) * Real.sin ((lag:ℝ)*s)^2 / 4 ≤
      ∑ j ∈ range m, Real.sin (b+(j:ℝ)*s)^2 := by
  let f (j : ℕ) := Real.sin (b+(j:ℝ)*s)^2
  have hn (j : ℕ) : 0 ≤ f j := sq_nonneg _
  have sub (j : ℕ) :
      Real.sin ((lag:ℝ)*s)^2 ≤ 2*(f j + f (lag+j)) := by
    have e : (b+((lag+j:ℕ):ℝ)*s) - (b+(j:ℝ)*s) = (lag:ℝ)*s := by
      push_cast
      ring
    rw [← e]
    simpa [f, add_comm] using sin_sq_le_two_sq_add_of_sub (b+((lag+j:ℕ):ℝ)*s) (b+(j:ℝ)*s)
  have ha := sum_le_sum (s := range (m-lag)) fun j _ => sub j
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at ha
  have hb : ∑ j ∈ range (m-lag), f j ≤ ∑ j ∈ range m, f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) (fun j hj hnj => hn j)
  have hc : ∑ j ∈ range (m-lag), f (lag+j) ≤ ∑ j ∈ range m, f j := by
    have e := sum_range_add f lag (m-lag)
    rw [Nat.add_sub_of_le hlag] at e
    have hnd := sum_nonneg (s := range lag) fun j _ => hn j
    change (∑ j ∈ range m, f j) = (∑ j ∈ range lag, f j) +
      (∑ j ∈ range (m-lag), f (lag+j)) at e
    linarith
  change _ ≤ ∑ j ∈ range m, f j
  linarith

end APSubset
namespace APSubset

open Finset

private noncomputable def delta (d : ℕ) : ℝ := 1/(4*(d:ℝ))
private noncomputable def weights (d r j : ℕ) : ℝ := (d:ℝ)*j + ((d:ℝ)-r)
private noncomputable def trigprod (d r m : ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ range m, Real.cos (Real.pi * weights d r j * t)

private lemma minor_arc_sin_bound {d r m : ℕ} (hdr : r < d) (hc : Nat.Coprime d r)
    (hm : 8 ≤ m) (t : ℝ) (ht : |t| ≤ 1/2) (hmn : delta d / ((d:ℝ)*m) ≤ |t|) :
    (m:ℝ) * (delta d)^2 / 128 ≤
      ∑ j ∈ range m, Real.sin (Real.pi * weights d r j * t)^2 := by
  have hd : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (r:ℝ) < d := by exact_mod_cast hdr
  have hmR : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have hδ : 0 < delta d := by unfold delta; positivity
  have hδ' : delta d ≤ 1/4 := by
    unfold delta
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  obtain ⟨k,hk⟩ := near_integer ((d:ℝ)*t)
  let u := (d:ℝ)*t-(k:ℝ)
  change |u| ≤ 1/2 at hk
  let s := Real.pi*((d:ℝ)*t)
  let b := Real.pi*((d:ℝ)-(r:ℝ))*t
  have harg (j : ℕ) : Real.pi * weights d r j * t = b + (j:ℝ)*s := by
    unfold weights s b
    ring
  simp_rw [harg]
  by_cases hf : 1/(m:ℝ) ≤ |u|
  · have hh : 2*|u| ≤ |Real.sin s| := sin_pi_distance _ k hk
    have H : 2 ≤ (m:ℝ)*|Real.sin s| := by
      have h := (div_le_iff₀ hmpos).mp hf
      nlinarith [mul_le_mul_of_nonneg_left hh hmpos.le]
    refine le_trans ?_ (sin_sq_sum_from_geom s b m H)
    have h : (delta d)^2/128 ≤ 1/4 := by nlinarith [sq_nonneg (delta d - 1/4)]
    simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left h hmpos.le
  by_cases hi : delta d/(m:ℝ) ≤ |u|
  · let L := m/4
    have hL : L ≤ m := Nat.div_le_self _ _
    have hL1 : (m:ℝ)/8 ≤ L := by
      have hh : m ≤ 8*L := by dsimp [L]; omega
      exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show m ≤ L*8 by omega))
    have hL2 : (L:ℝ) ≤ (m:ℝ)/4 := by
      apply (le_div_iff₀ (by norm_num)).mpr
      exact_mod_cast (show L*4 ≤ m by dsimp [L]; omega)
    have hL0 : 0 ≤ (L:ℝ) := by positivity
    have hU₁ : (L:ℝ)*|u| ≤ 1/2 := by
      have he := (lt_div_iff₀ hmpos).mp (lt_of_not_ge hf)
      have hd' := mul_le_mul_of_nonneg_right hL2 (abs_nonneg u)
      nlinarith
    have hU₂ : delta d/8 ≤ (L:ℝ)*|u| := by
      have hh := (div_le_iff₀ hmpos).mp hi
      have he := mul_le_mul_of_nonneg_right hL1 (abs_nonneg u)
      nlinarith
    have hku : |(L:ℝ)*((d:ℝ)*t)-((L:ℤ)*k:ℤ)| ≤ 1/2 := by
      push_cast
      rw [show (L:ℝ) * ((d:ℝ)*t) - (L:ℝ)*(k:ℝ) = (L:ℝ)*u by unfold u; ring,
        abs_mul, abs_of_nonneg hL0]
      exact hU₁
    have hsin := sin_pi_distance ((L:ℝ)*((d:ℝ)*t)) ((L:ℤ)*k) hku
    push_cast at hsin
    rw [show (L:ℝ)*((d:ℝ)*t) - (L:ℝ)*(k:ℝ) = (L:ℝ)*u by unfold u; ring,
      abs_mul,abs_of_nonneg hL0,show Real.pi*((L:ℝ)*((d:ℝ)*t)) = (L:ℝ)*s by unfold s; ring] at hsin
    have hbnd : (delta d)/4 ≤ |Real.sin ((L:ℝ)*s)| := by linarith
    have hbnd2 : (delta d)^2/16 ≤ Real.sin ((L:ℝ)*s)^2 := by
      have hh := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hbnd
      rw [sq_abs] at hh
      nlinarith
    have hdiff : (m:ℝ)/2 ≤ ((m-L:ℕ):ℝ) := by
      rw [Nat.cast_sub hL]
      linarith
    refine le_trans ?_ (sin_sq_sum_from_lag b s m L hL)
    have pos : 0 ≤ (delta d)^2/16 := by positivity
    calc
      _ = ((m:ℝ)/2) * ((delta d)^2/16)/4 := by ring
      _ ≤ _ := by gcongr
  · have hu_lt : |u| < delta d/(m:ℝ) := lt_of_not_ge hi
    have hkn : k ≠ 0 := by
      intro hk0
      have he : |u| = (d:ℝ)*|t| := by simp [u,hk0,abs_mul,abs_of_pos hdR]
      have hden : 0 < (d:ℝ)*(m:ℝ) := mul_pos hdR hmpos
      have hh := (div_le_iff₀ hden).mp hmn
      have hh' := (lt_div_iff₀ hmpos).mp hu_lt
      rw [he] at hh'
      nlinarith
    have hkR : |(k:ℝ)| < d := by
      have e : (k:ℝ)=(d:ℝ)*t-u := by unfold u; ring
      rw [e]
      have h₁ := abs_sub ((d:ℝ)*t) u
      rw [abs_mul, abs_of_pos hdR] at h₁
      have h₂ : delta d/(m:ℝ) ≤ 1/4 := by
        apply (div_le_iff₀ hmpos).mpr
        linarith
      nlinarith [mul_le_mul_of_nonneg_left ht hdR.le]
    have hkZ : |k| < (d:ℤ) := by exact_mod_cast hkR
    have per (j : ℕ) (hj : j ∈ range m) :
        2*delta d ≤ |Real.sin (b+(j:ℝ)*s)| := by
      let x := weights d r j*t
      let y := (weights d r j)*(k:ℝ)/(d:ℝ)
      obtain ⟨l,hl⟩ := near_integer x
      have hy : 1/(d:ℝ) ≤ |y-(l:ℝ)| := by
        have h := prime_fraction_distance hd hc k hkn hkZ (j+1) l
        convert h using 2 <;> unfold y weights <;> push_cast <;> ring
      have ew : x-y = (weights d r j)/(d:ℝ)*u := by
        unfold x y u
        field_simp
      have hw : 0 ≤ weights d r j := by unfold weights; positivity
      have hw' : weights d r j / (d:ℝ) ≤ (m:ℝ) := by
        apply (div_le_iff₀ hdR).mpr
        have hmj : (j:ℝ)+1 ≤ (m:ℝ) := by
          have hh : j+1 ≤ m := by simpa using mem_range.mp hj
          exact_mod_cast hh
        unfold weights
        nlinarith [mul_le_mul_of_nonneg_left hmj hdR.le, Nat.cast_nonneg (α := ℝ) r]
      have hxy : |x-y| ≤ delta d := by
        rw [ew,abs_mul,abs_of_nonneg (div_nonneg hw hdR.le)]
        have hh := mul_le_mul_of_nonneg_right hw' (abs_nonneg u)
        have hh' := (lt_div_iff₀ hmpos).mp hu_lt
        linarith
      have hs := sin_pi_distance x l hl
      rw [show Real.pi*x=b+(j:ℝ)*s by unfold x weights b s; ring] at hs
      have ht' := abs_sub (x-(l:ℝ)) (x-y)
      rw [show x-(l:ℝ)-(x-y)=y-(l:ℝ) by ring] at ht'
      have ee : 1/(d:ℝ)=4*delta d := by unfold delta; field_simp
      linarith
    have hh := sum_le_sum (s := range m) fun j hj =>
      (show (2*delta d)^2 ≤ Real.sin (b+(j:ℝ)*s)^2 by
        have hh := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (per j hj)
        simpa [sq_abs] using hh)
    simp only [sum_const,card_range,nsmul_eq_mul] at hh
    refine le_trans ?_ hh
    have H : (delta d)^2/128 ≤ (2*delta d)^2 := by nlinarith [sq_nonneg (delta d)]
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left H hmpos.le

end APSubset

open Filter Topology

namespace APSubset

private lemma tendsto_sin_div (c : ℝ) (_hc : c ≠ 0) :
    Tendsto (fun x : ℝ => Real.sin (c*x)/x) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
  have hd : HasDerivAt (fun x : ℝ => Real.sin (c*x)) c 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (c*0)).comp 0 ((hasDerivAt_id 0).const_mul c)
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero

private lemma tendsto_log_one_add_div :
    Tendsto (fun x : ℝ => Real.log (1+x)/x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ => Real.log (1+x)) 1 0 := by
    have hg : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have hlog : HasDerivAt Real.log (1 : ℝ) ((fun x : ℝ => 1+x) 0) := by
      simpa using Real.hasDerivAt_log (x := (1:ℝ)) one_ne_zero
    simpa [Function.comp_def] using hlog.comp (0:ℝ) hg
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero

private lemma tendsto_log_cos_div_sq :
    Tendsto (fun x : ℝ => Real.log (Real.cos x) / x^2) (𝓝[≠] (0 : ℝ)) (𝓝 (-1/2)) := by
  let u (x : ℝ) := -2 * Real.sin (x / 2)^2
  have hsmall : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ Set.Ioo (-Real.pi) Real.pi := by
    apply mem_nhdsWithin_of_mem_nhds
    exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  have hn : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := self_mem_nhdsWithin
  have hu0 : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hu : Continuous u := by unfold u; fun_prop
    have hh := hu.continuousAt (x := (0 : ℝ))
    simpa [u] using hh.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hue : ∀ᶠ x in 𝓝[≠] (0 : ℝ), u x ∈ ({0} : Set ℝ)ᶜ := by
    filter_upwards [hsmall, hn] with x hx hxn
    have hs : Real.sin (x / 2) ≠ 0 := fun h =>
      hxn (by
        have h1 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hx.1, Real.pi_pos])
          (by linarith [hx.2, Real.pi_pos])).mp h
        linarith)
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs)
  have hu : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0,hue⟩
  have hs : Tendsto (fun x : ℝ => Real.sin (x/2)/x) (𝓝[≠] (0 : ℝ)) (𝓝 (1/2)) := by
    simpa [one_div, div_eq_mul_inv, mul_comm] using tendsto_sin_div (1/2) (by norm_num)
  have hh := (tendsto_log_one_add_div.comp hu).mul ((tendsto_const_nhds (x := (-2:ℝ))).mul (hs.pow 2))
  have hl : (1 : ℝ) * (-2 * (1/2)^2) = -1/2 := by norm_num
  rw [hl] at hh
  apply hh.congr'
  filter_upwards [hue, hn] with x hux hxn
  change u x ≠ 0 at hux
  change Real.log (1 + u x) / u x * (-2 * (Real.sin (x / 2) / x)^2) =
    Real.log (Real.cos x) / x^2
  have hcos : Real.cos x = 1 + u x := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul_eq_one_sub]
    dsimp [u]
    ring
  rw [hcos]
  have he : -2 * (Real.sin (x/2)/x)^2 = u x / x^2 := by
    dsimp [u]
    rw [div_pow, mul_div_assoc]
  rw [he]
  field_simp

end APSubset

open Filter Topology Finset

namespace APSubset

private lemma sum_AP_square (d b : ℝ) (m : ℕ) :
    ∑ j ∈ range m, (d*(j:ℝ) + b)^2 =
      d^2 * (m:ℝ) * ((m:ℝ)-1) * (2*(m:ℝ)-1)/6 +
      d*b*(m:ℝ)*((m:ℝ)-1) + b^2 * (m:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring

private lemma sum_AP_square_normalized (d b : ℝ) :
    Tendsto (fun m : ℕ => (∑ j ∈ range m, (d*(j:ℝ) + b)^2)/(m:ℝ)^3)
      atTop (𝓝 (d^2/3)) := by
  have hh : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let f (z : ℝ) := d^2*(1-z)*(2-z)/6 + d*b*z*(1-z) + b^2*z^2
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 0 = d^2/3 := by unfold f; ring
  have hf := (hc.continuousAt (x := (0:ℝ))).tendsto.comp hh
  rw [he] at hf
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have h : (m:ℝ) ≠ 0 := by positivity
  change f ((m:ℝ)⁻¹) = _
  rw [sum_AP_square]
  unfold f
  field_simp

private noncomputable def scale (m : ℕ) : ℝ := (m:ℝ) * Real.sqrt m

private lemma scale_pos {m : ℕ} (hm : 0 < m) : 0 < scale m := by
  unfold scale
  positivity

private lemma scale_sq (m : ℕ) : scale m ^ 2 = (m:ℝ)^3 := by
  unfold scale
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma scale_rpow (m : ℕ) : scale m = (m:ℝ)^((3:ℝ)/2) := by
  unfold scale
  by_cases hm : m = 0
  · subst m
    norm_num [Real.zero_rpow]
  have hp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  rw [Real.sqrt_eq_rpow]
  calc
    _ = (m:ℝ)^(1:ℝ) * (m:ℝ)^((1:ℝ)/2) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

end APSubset
namespace APSubset

open Finset

private lemma log_cos_local (eps : ℝ) (he : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x : ℝ, |x| < delta →
      |Real.log (Real.cos x) + x^2/2| ≤ eps * x^2 := by
  have hx := (Metric.tendsto_nhds.mp tendsto_log_cos_div_sq) eps he
  obtain ⟨delta, hdelta, hd⟩ := Metric.mem_nhdsWithin_iff.mp hx
  refine ⟨delta,hdelta,?_⟩
  intro x hsmall
  by_cases hn : x = 0
  · simp [hn]
  have hmem : x ∈ Metric.ball 0 delta ∩ ({0} : Set ℝ)ᶜ :=
    ⟨by simpa [Real.dist_eq] using hsmall,by simpa using hn⟩
  have hh : |Real.log (Real.cos x) / x^2 - (-1/2)| < eps := by
    simpa [Real.dist_eq] using hd hmem
  have h := mul_le_mul_of_nonneg_right hh.le (sq_nonneg x)
  have heq : (Real.log (Real.cos x) / x^2 - (-1/2)) * x^2 =
      Real.log (Real.cos x) + x^2/2 := by
    field_simp
    ring
  calc
    _ = |(Real.log (Real.cos x) / x^2 - (-1/2)) * x^2| := by rw [heq]
    _ = |Real.log (Real.cos x) / x^2 - (-1/2)| * x^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    _ ≤ _ := h

private lemma tendsto_prod_cos_of_small_terms (arg : ℕ → ℕ → ℝ) (L : ℝ)
    (hu : ∀ eps > 0, ∀ᶠ m in atTop, ∀ j ∈ range m, |arg m j| < eps)
    (hv : Tendsto (fun m => ∑ j ∈ range m, arg m j ^ 2) atTop (𝓝 L)) :
    Tendsto (fun m => ∏ j ∈ range m, Real.cos (arg m j)) atTop (𝓝 (Real.exp (-L/2))) := by
  let V (m : ℕ) := ∑ j ∈ range m, (arg m j)^2
  let W (m : ℕ) := ∑ j ∈ range m, (Real.log (Real.cos (arg m j)) + (arg m j)^2/2)
  have hV : ∀ᶠ m in atTop, V m < |L| + 1 := hv.eventually_lt_const (by linarith [le_abs_self L])
  have hW : Tendsto W atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro eps he
    have hc : 0 < |L|+1 := by positivity
    obtain ⟨delta,hdelta,hd⟩ := log_cos_local (eps/(|L|+1)) (div_pos he hc)
    filter_upwards [hV,hu delta hdelta] with m hm harg
    rw [Real.dist_eq, sub_zero]
    calc
      |W m| ≤ ∑ j ∈ range m, |Real.log (Real.cos (arg m j)) + (arg m j)^2/2| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range m, (eps/(|L|+1)) * (arg m j)^2 :=
        sum_le_sum fun j hj => hd _ (harg j hj)
      _ = eps/(|L|+1) * V m := by rw [mul_sum]
      _ < eps/(|L|+1) * (|L|+1) := mul_lt_mul_of_pos_left hm (div_pos he hc)
      _ = eps := by field_simp
  have hneg : Tendsto (fun m => -(V m)/2) atTop (𝓝 (-L/2)) :=
    hv.neg.div_const 2
  have he : Tendsto (fun m => Real.exp (W m + (-(V m)/2))) atTop (𝓝 (Real.exp (-L/2))) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (hW.add hneg)
  apply he.congr'
  filter_upwards [hu (Real.pi/2) Real.pi_div_two_pos] with m hm
  have hw : W m + (-(V m)/2) = ∑ j ∈ range m, Real.log (Real.cos (arg m j)) := by
    dsimp [W, V]
    rw [sum_add_distrib]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    ring
  rw [hw, Real.exp_sum]
  apply prod_congr rfl
  intro j hj
  exact Real.exp_log (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hm j hj)))

end APSubset
namespace APSubset

open Filter Topology Finset

private noncomputable def radius (d m : ℕ) : ℝ := delta d / ((d:ℝ)*(m:ℝ))

private lemma weights_pos_le {d r m j : ℕ} (hdr : r < d) (hj : j < m) :
    0 < weights d r j ∧ weights d r j ≤ (d:ℝ)*(m:ℝ) := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr : (r:ℝ) < d := by exact_mod_cast hdr
  have hJ : (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show j+1 ≤ m by omega)
  unfold weights
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left hJ hd.le, Nat.cast_nonneg (α := ℝ) r]

private lemma sqrt_tendsto_atTop :
    Tendsto (fun m : ℕ => Real.sqrt (m:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_scaled_prod {d r : ℕ} (hdr : r < d) (x : ℝ) :
    Tendsto (fun m => trigprod d r m (x/scale m)) atTop
      (𝓝 (Real.exp (-(Real.pi^2*(d:ℝ)^2/6)*x^2))) := by
  let a (m j : ℕ) : ℝ := Real.pi*weights d r j*(x/scale m)
  have huv : Tendsto (fun m : ℕ => (Real.sqrt (m:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp sqrt_tendsto_atTop
  have hu : ∀ eps > 0, ∀ᶠ m in atTop, ∀ j ∈ range m, |a m j| < eps := by
    intro eps he
    have hh : Tendsto (fun m : ℕ => Real.pi*(d:ℝ)* |x| *(Real.sqrt (m:ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using huv.const_mul (Real.pi*(d:ℝ)*|x|)
    filter_upwards [hh.eventually_lt_const he,eventually_ge_atTop (1:ℕ)] with m hE hm j hj
    have hs := scale_pos (show 0 < m by omega)
    have hM : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hW := weights_pos_le hdr (mem_range.mp hj)
    have hh : |a m j| ≤ Real.pi*(d:ℝ)* |x| *(Real.sqrt (m:ℝ))⁻¹ := by
      unfold a
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hW.1,abs_div,abs_of_pos hs]
      calc
        _ ≤ Real.pi*((d:ℝ)*(m:ℝ))*(|x|/scale m) := by gcongr; exact hW.2
        _ = _ := by unfold scale; field_simp
    exact hh.trans_lt hE
  have hv : Tendsto (fun m => ∑ j ∈ range m, a m j ^2) atTop
      (𝓝 (Real.pi^2*x^2*((d:ℝ)^2/3))) := by
    have h := (sum_AP_square_normalized (d:ℝ) ((d:ℝ)-r)).const_mul (Real.pi^2*x^2)
    apply h.congr'
    apply Eventually.of_forall
    intro m
    unfold a weights
    simp_rw [mul_pow,div_pow,scale_sq]
    simp only [← mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
    ring
  have h := tendsto_prod_cos_of_small_terms a _ hu hv
  convert h using 2 <;> try rfl
  congr 1
  ring

private lemma major_arc_sin_bound {d r m : ℕ} (hdr : r < d) (hm : 0 < m)
    (t : ℝ) (ht : |t| ≤ radius d m) :
    4*t^2*(∑ j ∈ range m, weights d r j ^ 2) ≤
      ∑ j ∈ range m, Real.sin (Real.pi * weights d r j * t)^2 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hp : (0:ℝ) < d*m := by positivity
  have dh : delta d ≤ 1/2 := by
    unfold delta
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hh (j : ℕ) (hj : j ∈ range m) :
      4*t^2*(weights d r j)^2 ≤ Real.sin (Real.pi * weights d r j * t)^2 := by
    have hW := weights_pos_le hdr (mem_range.mp hj)
    have h₀ : |weights d r j*t - ((0 : ℤ):ℝ)| ≤ 1/2 := by
      simp only [Int.cast_zero,sub_zero,abs_mul,abs_of_pos hW.1]
      have h := (le_div_iff₀ hp).mp ht
      exact (mul_le_mul_of_nonneg_right hW.2 (abs_nonneg t)).trans (by nlinarith)
    have hs := sin_pi_distance (weights d r j*t) 0 h₀
    simp only [Int.cast_zero,sub_zero,abs_mul,abs_of_pos hW.1,← mul_assoc] at hs
    have pos : 0 ≤ 2 * (weights d r j * |t|) :=
      mul_nonneg (by norm_num) (mul_nonneg hW.1.le (abs_nonneg _))
    have he : (2 * (weights d r j * |t|))^2 = 4*t^2*(weights d r j)^2 := by
      rw [mul_pow,mul_pow,sq_abs]
      ring
    have h := (sq_le_sq₀ pos (abs_nonneg _)).mpr (by simpa [mul_assoc] using hs)
    rw [sq_abs,he] at h
    simpa [mul_assoc] using h
  rw [mul_sum]
  exact sum_le_sum hh

end APSubset

namespace APSubset

open Filter Topology Finset MeasureTheory Set

private noncomputable def trunc (d r m : ℕ) : ℝ → ℝ :=
  (Set.Icc (-(radius d m)) (radius d m)).indicator (trigprod d r m)

private lemma cont_trigprod (d r m : ℕ) : Continuous (trigprod d r m) := by
  unfold trigprod
  fun_prop

private lemma meas_trunc (d r m : ℕ) : Measurable (trunc d r m) :=
  (cont_trigprod d r m).measurable.indicator measurableSet_Icc

private lemma integral_trunc_dct {d r : ℕ} (hdr : r < d) :
    Tendsto (fun m => ∫ x : ℝ, trunc d r m (x/scale m)) atTop
      (𝓝 (Real.sqrt (6/Real.pi)/(d:ℝ))) := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let c : ℝ := (d:ℝ)^2/3
  have hc : 0 < c := by unfold c; positivity
  have hD : Tendsto (fun m => ∫ x : ℝ, trunc d r m (x/scale m)) atTop
      (𝓝 (∫ x : ℝ, Real.exp (-(Real.pi^2*(d:ℝ)^2/6)*x^2))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => Real.exp (-c*x^2))
    · exact Eventually.of_forall fun m =>
        ((meas_trunc d r m).comp (measurable_id.div_const _)).aestronglyMeasurable
    · have hV := (sum_AP_square_normalized (d:ℝ) ((d:ℝ)-r)).eventually_const_lt
          (show (d:ℝ)^2/6 < (d:ℝ)^2/3 by nlinarith [sq_pos_of_pos hd])
      filter_upwards [hV, eventually_ge_atTop (1:ℕ)] with m hvm hm
      apply Eventually.of_forall
      intro x
      by_cases hx : x/scale m ∈ Set.Icc (-(radius d m)) (radius d m)
      · rw [trunc, Set.indicator_of_mem hx, Real.norm_eq_abs]
        have hsm := scale_pos (show 0 < m by omega)
        have hX : |x/scale m| ≤ radius d m := abs_le.mpr hx
        have hS := major_arc_sin_bound hdr (show 0 < m by omega) _ hX
        have hP := prod_abs_cos_le_exp_neg_sum_sin_sq (range m)
          (fun j => Real.pi*weights d r j*(x/scale m))
        have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hV' : (d:ℝ)^2/6*(m:ℝ)^3 ≤ ∑ j ∈ range m, weights d r j ^ 2 := by
          exact ((lt_div_iff₀ (by positivity)).mp hvm).le
        have h0 := mul_le_mul_of_nonneg_left hV' (show 0 ≤ 4*(x/scale m)^2 by positivity)
        have he : 4*(x/scale m)^2*((d:ℝ)^2/6*(m:ℝ)^3) = 2*c*x^2 := by
          rw [div_pow, ← scale_sq]
          unfold c
          field_simp
          <;> ring
        rw [he] at h0
        refine hP.trans (Real.exp_le_exp.mpr ?_)
        have hh := h0.trans hS
        linarith
      · rw [trunc, Set.indicator_of_notMem hx, norm_zero]
        exact (Real.exp_pos _).le
    · exact integrable_exp_neg_mul_sq hc
    · apply Eventually.of_forall
      intro x
      apply (tendsto_scaled_prod hdr x).congr'
      have hδ : 0 < delta d := by unfold delta; positivity
      have hh := sqrt_tendsto_atTop.eventually_ge_atTop (|x| *(d:ℝ)/delta d)
      filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with m hx hm
      have hsm := scale_pos (show 0 < m by omega)
      have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hmem : x/scale m ∈ Set.Icc (-(radius d m)) (radius d m) := by
        apply abs_le.mp
        rw [abs_div, abs_of_pos hsm]
        apply (div_le_iff₀ hsm).mpr
        have he : radius d m * scale m = delta d * Real.sqrt (m:ℝ)/(d:ℝ) := by
          unfold radius scale
          field_simp
        rw [he]
        apply (le_div_iff₀ hd).mpr
        exact (div_le_iff₀ hδ).mp hx |>.trans_eq (mul_comm _ _)
      exact (Set.indicator_of_mem hmem _).symm
  have hval : (∫ x : ℝ, Real.exp (-(Real.pi^2*(d:ℝ)^2/6)*x^2)) =
      Real.sqrt (6/Real.pi)/(d:ℝ) := by
    rw [integral_gaussian]
    have e : Real.pi / (Real.pi^2*(d:ℝ)^2/6) = (6/Real.pi)/(d:ℝ)^2 := by
      field_simp
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
  rwa [hval] at hD

end APSubset

namespace APSubset

open Filter Topology MeasureTheory Set Finset

private lemma tendsto_integral_trigprod {d r : ℕ} (hdr : r < d) (hc : Nat.Coprime d r) :
    Tendsto (fun m => scale m * (∫ t in (-(1/2:ℝ))..(1/2:ℝ), trigprod d r m t))
      atTop (𝓝 (Real.sqrt (6/Real.pi)/(d:ℝ))) := by
  let c := (delta d)^2/256
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hδ : 0 < delta d := by unfold delta; positivity
  have hδ' : delta d ≤ 1/4 := by
    obtain hr : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    unfold delta
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hc' : 0 < c := by unfold c; positivity
  have htend : Tendsto (fun m : ℕ => scale m * Real.exp (-c*(m:ℝ))) atTop (𝓝 0) := by
    simp_rw [scale_rpow]
    exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) c hc').comp tendsto_natCast_atTop_atTop
  let E (m : ℕ) := scale m * (∫ t in (-(1/2:ℝ))..(1/2:ℝ), trigprod d r m t - trunc d r m t)
  have hE : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ htend
    filter_upwards [eventually_ge_atTop (8:ℕ)] with m hm
    have hsm := scale_pos (show 0 < m by omega)
    dsimp [E]
    rw [abs_mul, abs_of_pos hsm]
    apply mul_le_mul_of_nonneg_left _ hsm.le
    have hB := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -(1/2:ℝ)) (b := (1/2:ℝ)) (C := Real.exp (-c*(m:ℝ)))
      (f := fun t => trigprod d r m t - trunc d r m t) ?_
    · simpa only [Real.norm_eq_abs, show |(1/2:ℝ) - -(1/2:ℝ)| = 1 by norm_num, mul_one] using hB
    intro t ht
    have hti : |t| ≤ 1/2 := by
      rw [Set.uIoc_of_le (by norm_num)] at ht
      exact abs_le.mpr ⟨ht.1.le,ht.2⟩
    by_cases h : t ∈ Set.Icc (-(radius d m)) (radius d m)
    · rw [trunc, Set.indicator_of_mem h,sub_self,norm_zero]
      exact (Real.exp_pos _).le
    · have hM : radius d m ≤ |t| := le_of_lt (by
        by_contra! h'
        exact h (abs_le.mp h'))
      rw [trunc,Set.indicator_of_notMem h,sub_zero,Real.norm_eq_abs]
      have hB := prod_abs_cos_le_exp_neg_sum_sin_sq (range m)
        (fun j => Real.pi*weights d r j*t)
      apply hB.trans
      apply Real.exp_le_exp.mpr
      have hh := minor_arc_sin_bound hdr hc hm t hti hM
      unfold c
      linarith [show ((m:ℝ) * delta d ^ 2 / 128) / 2 = delta d ^ 2 / 256 * (m:ℝ) by ring]
  have hD := (integral_trunc_dct hdr).add hE
  simp only [add_zero] at hD
  apply hD.congr'
  filter_upwards [eventually_ge_atTop (8:ℕ)] with m hm
  have hsm := scale_pos (show 0 < m by omega)
  have hm₀ : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hrs : radius d m < 1/2 := by
    unfold radius
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hu : Integrable (trunc d r m) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact (cont_trigprod d r m).integrableOn_Icc
  have ih : (∫ x : ℝ, trunc d r m x) =
      ∫ x in (-(1/2:ℝ))..(1/2:ℝ), trunc d r m x := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_indicator measurableSet_Ioc]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Icc (-(radius d m)) (radius d m)
    · have hx' : x ∈ Set.Ioc (-(1/2:ℝ)) (1/2:ℝ) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [Set.indicator_of_mem hx']
    · by_cases hx' : x ∈ Set.Ioc (-(1/2:ℝ)) (1/2:ℝ)
      · rw [Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem hx', trunc, Set.indicator_of_notMem hx]
  rw [Measure.integral_comp_div,abs_of_pos hsm,smul_eq_mul,ih]
  dsimp [E]
  rw [intervalIntegral.integral_sub ((cont_trigprod d r m).intervalIntegrable _ _) hu.intervalIntegrable]
  ring

end APSubset
namespace APSubset

open Filter Topology MeasureTheory Finset OMA.S_mo_282451

private lemma finite_fourier {d r m : ℕ} (hdr : r < d) (he : Even (total d r m)) :
    (f d r m : ℝ) / 2^m = ∫ t in (-(1/2:ℝ))..(1/2:ℝ), trigprod d r m t := by
  let F (t : ℝ) := ∏ j ∈ Finset.Icc 1 m, Real.cos ((term d r j : ℝ) * t)
  have hc : (Finset.Icc 1 m).card = m := by simp
  have hh := integral_prod_cos_nat (Finset.Icc 1 m) (term d r) he
  change 2 ^ (Finset.Icc 1 m).card * (∫ t in (-Real.pi/2)..(Real.pi/2), F t) =
    Real.pi * (f d r m : ℝ) at hh
  rw [hc] at hh
  have hf (t : ℝ) : F (Real.pi*t) = trigprod d r m t := by
    unfold F trigprod
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.prod_congr rfl
    intro j hj
    have him : r ≤ (1+j)*d := by nlinarith
    unfold term weights
    rw [Nat.cast_sub him]
    push_cast
    congr 1
    ring
  have hchange := intervalIntegral.smul_integral_comp_mul_left
    (f := F) (a := -(1/2:ℝ)) (b := (1/2:ℝ)) Real.pi
  simp_rw [hf, smul_eq_mul] at hchange
  rw [show Real.pi * -(1/2) = -Real.pi/2 by ring,
      show Real.pi * (1/2) = Real.pi/2 by ring] at hchange
  rw [← hchange] at hh
  have hp := Real.pi_ne_zero
  have hn : (2:ℝ)^m ≠ 0 := by positivity
  apply (div_eq_iff hn).2
  apply (mul_left_cancel₀ hp)
  linarith [show (2:ℝ)^m * (Real.pi * (∫ x in (-(1/2:ℝ))..(1/2:ℝ), trigprod d r m x)) =
    Real.pi * ((∫ x in (-(1/2:ℝ))..(1/2:ℝ), trigprod d r m x) * 2^m) by ring]

end APSubset

open Filter Topology MeasureTheory APSubset OMA.S_mo_282451 in
theorem OMA.solution : type_of% @OMA.S_mo_282451.main := by
  intro d r hdr hc
  let C := Real.sqrt (6/Real.pi)/(d:ℝ)
  let L := atTop ⊓ 𝓟 {m | Even (total d r m)}
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hC : 0 < C := by unfold C; positivity
  have h := (tendsto_integral_trigprod hdr hc).div_const C
  have h1 : (Real.sqrt (6/Real.pi)/(d:ℝ))/C = 1 := div_self hC.ne'
  rw [h1] at h
  apply (h.mono_left (show L ≤ atTop from inf_le_left)).congr'
  have he : ∀ᶠ m in L, Even (total d r m) :=
    (show ∀ᶠ m in 𝓟 {m | Even (total d r m)}, Even (total d r m) by simp).filter_mono inf_le_right
  have hm : ∀ᶠ m in L, 1 ≤ m := (eventually_ge_atTop (1:ℕ)).filter_mono inf_le_left
  filter_upwards [he,hm] with m he hm
  have hs := scale_pos (show 0 < m by omega)
  rw [← finite_fourier hdr he, ← scale_rpow]
  have hCeq : Real.sqrt (6/Real.pi) * (1/(d:ℝ)) = C := by simp [C,div_eq_mul_inv]
  rw [hCeq]
  change scale m * ((f d r m : ℝ)/2^m) / C = (f d r m : ℝ) / (C * 2^m / scale m)
  have hn : (2:ℝ)^m ≠ 0 := by positivity
  field_simp
