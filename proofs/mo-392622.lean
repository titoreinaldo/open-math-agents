import OMAStatements.S_mo_392622
import Mathlib
/-!
# Density zero for signed sums of powers of two and three

Primes congruent to 1 modulo a highly composite modulus share a short common
period for powers. The Dirichlet-series pole for that residue class ensures
that their product can be made large relative to any fixed power of the
period. The representable integers then occupy an arbitrarily small
proportion of residue classes.
-/

open scoped BigOperators
open Finset Filter Topology MeasureTheory

open scoped BigOperators
open Finset Filter Topology

namespace SignedPowerDensity

private lemma finite_mod_count {M : ℕ} (hM : 0 < M) (S : Set ℤ)
    (R : Finset (ZMod M)) (hR : ∀ x ∈ S, (x : ZMod M) ∈ R) (k : ℕ) :
    (Set.Icc (-(k : ℤ)) k ∩ S).ncard ≤ R.card * (2*k/M + 1) := by
  classical
  let T : Finset ℤ := (Icc (-(k:ℤ)) k).filter (· ∈ S)
  have he : (↑T : Set ℤ) = Set.Icc (-(k:ℤ)) k ∩ S := by
    ext x; simp [T]
  rw [← he, Set.ncard_coe_finset]
  let f (x : ℤ) : ZMod M × ℕ := ((x : ZMod M), ((x + (k:ℤ)) / (M:ℤ)).toNat)
  have hf : ∀ x ∈ T, f x ∈ R ×ˢ range (2*k/M+1) := by
    intro x hx
    rw [mem_filter, mem_Icc] at hx
    rw [mem_product, mem_range]
    refine ⟨hR _ hx.2,?_⟩
    change ((x+(k:ℤ))/(M:ℤ)).toNat < 2*k/M+1
    have hh : (x+(k:ℤ))/(M:ℤ) ≤ ((2*k:ℕ):ℤ)/(M:ℤ) := by
      apply Int.ediv_le_ediv (by exact_mod_cast hM)
      push_cast
      omega
    exact Nat.lt_succ_of_le (by exact_mod_cast Int.toNat_le_toNat hh)
  have hinj : Set.InjOn f T := by
    intro x hx y hy hxy
    have hx' := ((Finset.mem_filter.mp (show x ∈ T from hx)).1)
    have hy' := ((Finset.mem_filter.mp (show y ∈ T from hy)).1)
    rw [mem_Icc] at hx' hy'
    have h₁ : (x : ZMod M) = (y : ZMod M) := congrArg Prod.fst hxy
    have h₂ : ((x+(k:ℤ))/(M:ℤ)).toNat = ((y+(k:ℤ))/(M:ℤ)).toNat := congrArg Prod.snd hxy
    have hx0 : 0 ≤ (x+(k:ℤ))/(M:ℤ) := Int.ediv_nonneg (by omega) (by exact_mod_cast hM.le)
    have hy0 : 0 ≤ (y+(k:ℤ))/(M:ℤ) := Int.ediv_nonneg (by omega) (by exact_mod_cast hM.le)
    have hd : (x+(k:ℤ))/(M:ℤ) = (y+(k:ℤ))/(M:ℤ) := by
      simpa only [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] using congrArg (fun z : ℕ => (z : ℤ)) h₂
    have hm : (x+(k:ℤ)) % (M:ℤ) = (y+(k:ℤ)) % (M:ℤ) := by
      have hh := (ZMod.intCast_eq_intCast_iff x y M).mp h₁
      change x % (M:ℤ) = y % (M:ℤ) at hh
      rw [Int.add_emod x, Int.add_emod y, hh]
    have hhx := Int.emod_add_mul_ediv (x+(k:ℤ)) (M:ℤ)
    have hhy := Int.emod_add_mul_ediv (y+(k:ℤ)) (M:ℤ)
    rw [hm, hd] at hhx
    omega
  calc
    T.card = (T.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ (R ×ˢ range (2*k/M+1)).card := card_le_card (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact hf x hx)
    _ = _ := by simp

end SignedPowerDensity

open scoped BigOperators
open Finset Filter Topology

namespace SignedPowerDensity

private def primesIn (q N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun p => p.Prime ∧ (p : ZMod q) = 1

private def modulus (q N : ℕ) : ℕ := ∏ p ∈ primesIn q N, p

private def period (q N : ℕ) : ℕ := q * Nat.lcmUpto (N/q)

private lemma modulus_pos (q N : ℕ) : 0 < modulus q N :=
  prod_pos fun p hp => (mem_filter.mp hp).2.1.pos

private lemma period_pos {q : ℕ} (hq : 0 < q) (N : ℕ) : 0 < period q N :=
  Nat.mul_pos hq (Nat.lcmUpto_pos _)

private lemma period_multiple {q N p : ℕ} (hq : 3 < q) (hp : p ∈ primesIn q N) :
    p-1 ∣ period q N := by
  obtain ⟨hb, hp, he⟩ := mem_filter.mp hp
  have hpN : p ≤ N := by simpa using hb
  have hdiv : q ∣ p-1 := by
    have hh := (ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using he)
    exact (Nat.modEq_iff_dvd' hp.one_le).mp hh.symm
  obtain ⟨a,ha⟩ := hdiv
  have ha0 : 1 ≤ a := by
    cases a with
    | zero => simp at ha; have := hp.one_lt; omega
    | succ => omega
  have haN : a ≤ N/q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
  rw [ha,period]
  exact Nat.mul_dvd_mul_left q (Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨ha0,haN⟩))

private lemma modulus_period {q : ℕ} (hq : 3 < q) (N a : ℕ) (ha : a = 2 ∨ a = 3) :
    (a : ZMod (modulus q N)) ^ period q N = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  apply Nat.ModEq.symm
  have hOne : 1 ≤ a ^ period q N := by
    have hp : 0 < a ^ period q N := pow_pos (by omega) _
    omega
  apply (Nat.modEq_iff_dvd' hOne).2
  unfold modulus
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (mem_filter.mp hp).2.1.prime
  · intro p hp
    have hpP := (mem_filter.mp hp).2.1
    have hpgt : 3 < p := by
      by_contra! h
      have hh := (mem_filter.mp hp).2.2
      have hh' := (ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using hh)
      change p%q=1%q at hh'
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh'
      have := hpP.one_lt
      omega
    have hac : a.Coprime p := (hpP.coprime_iff_not_dvd.mpr fun h => by
      have h' := Nat.le_of_dvd (show 0 < a by omega) h
      omega).symm
    obtain ⟨t,ht⟩ := period_multiple hq hp
    rw [ht, pow_mul]
    have h := (Nat.ModEq.pow_card_sub_one_eq_one hpP hac).pow t
    rw [one_pow] at h
    have hap : 0 < a := by omega
    have he : 1 ≤ (a ^ (p-1))^t := pow_pos (pow_pos hap _) _
    exact (Nat.modEq_iff_dvd' he).mp h.symm

end SignedPowerDensity

open scoped BigOperators
open Finset Filter Topology MeasureTheory

namespace SignedPowerDensity

private lemma weighted_prefix_bound (a g : ℕ → ℝ) (B C : ℝ)
    (hg : Antitone g) (hn : ∀ i, 0 ≤ g i)
    (h : ∀ n : ℕ, ∑ i ∈ range n, a i ≤ B * (n:ℝ) + C) (n : ℕ) :
    ∑ i ∈ range n, a i * g i ≤ B * ∑ i ∈ range n, g i + C*g 0 := by
  let v (i : ℕ) := a i - B
  let V (n : ℕ) := ∑ i ∈ range n, v i
  have hv (n : ℕ) : V n ≤ C := by
    unfold V v
    rw [sum_sub_distrib]
    simpa [sum_const, nsmul_eq_mul, mul_comm, add_comm, sub_le_iff_le_add] using h n
  have he (n : ℕ) : (∑ i ∈ range n, v i*g i) + (C-V n)*g n ≤ C*g 0 := by
    induction n with
    | zero => simp [V]
    | succ n ih =>
      have hV : V (n+1)=V n + v n := sum_range_succ _ _
      have hh := mul_le_mul_of_nonneg_left (hg (Nat.le_succ n)) (sub_nonneg.mpr (hv (n+1)))
      rw [sum_range_succ, hV] at *
      nlinarith
  have hh := he n
  have hpos := mul_nonneg (sub_nonneg.mpr (hv n)) (hn n)
  simp_rw [v,sub_mul,sum_sub_distrib,← mul_sum] at hh
  linarith

private lemma power_partial_bound {s : ℝ} (hs : 1 < s) (n : ℕ) :
    ∑ i ∈ range n, ((i:ℝ)+1)^(-s) ≤ 1 + (s-1)⁻¹ := by
  cases n with
  | zero =>
    simp only [range_zero,sum_empty]
    positivity
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_add,Real.one_rpow]
    let f (x : ℝ) := x ^ (-s)
    have ha : AntitoneOn f (Set.Icc (1:ℝ) (1+(n:ℝ))) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
    have hh := ha.sum_le_integral
    have hc : (∫ x in (1:ℝ)..1+(n:ℝ), f x) ≤ (s-1)⁻¹ := by
      unfold f
      rw [integral_rpow (Or.inr ⟨by linarith, by
        rw [Set.uIcc_of_le (show (1:ℝ) ≤ 1+(n:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])]
        exact fun h => (by linarith [h.1] : False)⟩)]
      rw [Real.one_rpow]
      have hp : (0:ℝ) < s-1 := by linarith
      have hh : (0:ℝ) ≤ (1+(n:ℝ))^(-s+1) := by positivity
      have he : (((1+(n:ℝ))^(-s+1))-1)/(-s+1) = (1-((1+(n:ℝ))^(-s+1)))/(s-1) := by
        have hN : -s + 1 = -(s-1) := by ring
        rw [hN, div_neg_eq_neg_div, ← neg_div, neg_sub]
      rw [he, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith) hp.le
    have he : (∑ i ∈ range n, ((↑(i+1):ℝ)+1)^(-s)) =
      ∑ i ∈ range n, f (1+↑(i+1)) := by
      apply sum_congr rfl
      intro i hi
      unfold f
      rw [add_comm]
    rw [he]
    linarith [hh.trans hc]

end SignedPowerDensity
namespace SignedPowerDensity

open ArithmeticFunction

private noncomputable def apCoeff (q : ℕ) (n : ℕ) : ℝ :=
  if n.Prime then vonMangoldt.residueClass (1 : ZMod q) n else 0

private lemma apCoeff_nonneg (q n : ℕ) : 0 ≤ apCoeff q n := by
  unfold apCoeff
  split_ifs
  · exact vonMangoldt.residueClass_nonneg _ _
  · rfl

private noncomputable def apTheta (q N : ℕ) : ℝ :=
  ∑ i ∈ range N, apCoeff q (i+1)

private lemma apTheta_frequently {q : ℕ} [NeZero q] :
    ∃ᶠ N : ℕ in atTop, ((q.totient:ℝ)⁻¹ / 2) * (N:ℝ) < apTheta q N := by
  let B := (q.totient:ℝ)⁻¹ / 2
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hB : 0 < B := by unfold B; positivity
  by_contra! hfail
  obtain ⟨K,hK⟩ := eventually_atTop.mp hfail
  let C := apTheta q K
  have hC : 0 ≤ C := sum_nonneg fun i hi => apCoeff_nonneg _ _
  have hb (N : ℕ) : apTheta q N ≤ B*(N:ℝ)+C := by
    by_cases hn : N ≤ K
    · have hmon : apTheta q N ≤ apTheta q K :=
        sum_le_sum_of_subset_of_nonneg (range_mono hn) fun i hi hnot => apCoeff_nonneg _ _
      exact hmon.trans (le_add_of_nonneg_left (mul_nonneg hB.le (Nat.cast_nonneg _)))
    · exact (hK N (by omega)).trans (le_add_of_nonneg_right hC)
  let a := (1 : ZMod q)
  obtain ⟨D,hD⟩ := vonMangoldt.LSeries_residueClass_lower_bound (a := a) isUnit_one
  let E := ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt.residueClass a n)/(n:ℝ)
  have Epos : 0 ≤ E := tsum_nonneg fun n => by
    split_ifs <;> positivity [vonMangoldt.residueClass_nonneg a n]
  have hbound {s : ℝ} (hs : 1 < s) :
      ∑' n : ℕ, vonMangoldt.residueClass a n/(n:ℝ)^s ≤ B*(1+(s-1)⁻¹)+C+E := by
    have H := LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hs))
    have hne (n : ℕ) : 0 ≤ vonMangoldt.residueClass a n / (n:ℝ)^s := by
      exact div_nonneg (vonMangoldt.residueClass_nonneg _ _) (by positivity)
    have hA : Summable (fun n : ℕ => apCoeff q n / (n:ℝ)^s) := H.of_nonneg_of_le
      (fun n => div_nonneg (apCoeff_nonneg _ _) (by positivity))
      (fun n => div_le_div_of_nonneg_right (by
        unfold apCoeff a
        split_ifs
        · rfl
        · exact vonMangoldt.residueClass_nonneg _ _) (by positivity))
    have hX : Summable (fun n : ℕ => (if n.Prime then 0 else vonMangoldt.residueClass a n) / (n:ℝ)^s) :=
      H.of_nonneg_of_le (fun n => by split_ifs <;> positivity [vonMangoldt.residueClass_nonneg a n])
        (fun n => by split_ifs <;> simp [hne])
    have hsplit : (fun n : ℕ => vonMangoldt.residueClass a n/(n:ℝ)^s) =
        (fun n : ℕ => apCoeff q n/(n:ℝ)^s + (if n.Prime then 0 else vonMangoldt.residueClass a n)/(n:ℝ)^s) := by
      funext n
      simp only [apCoeff, a]
      split_ifs <;> simp
    rw [hsplit, hA.tsum_add hX]
    have hR : (∑' n : ℕ, (if n.Prime then 0 else vonMangoldt.residueClass a n)/(n:ℝ)^s) ≤ E := by
      apply hX.tsum_le_tsum _ (vonMangoldt.summable_residueClass_non_primes_div a)
      intro n
      by_cases hn : n=0
      · simp [hn]
      apply div_le_div_of_nonneg_left (by split_ifs <;> positivity [vonMangoldt.residueClass_nonneg a n])
        (by exact_mod_cast Nat.pos_of_ne_zero hn)
      conv_lhs => rw [← Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hs.le
    have hP : (∑' n : ℕ, apCoeff q n / (n:ℝ)^s) ≤ B*(1+(s-1)⁻¹)+C := by
      have haShift : Summable (fun n : ℕ => apCoeff q (n+1)/(↑(n+1):ℝ)^s) :=
        (summable_nat_add_iff 1).2 hA
      rw [hA.tsum_eq_zero_add]
      simp only [apCoeff, Nat.not_prime_zero, if_false, zero_div, zero_add]
      apply le_of_tendsto haShift.hasSum.tendsto_sum_nat
      apply Eventually.of_forall
      intro N
      let g (i : ℕ) := ((i:ℝ)+1)^(-s)
      have hg : Antitone g := by
        intro i j hij
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (show i+1 ≤ j+1 by omega)) (by linarith)
      have hh := weighted_prefix_bound (fun i => apCoeff q (i+1)) g B C hg
        (fun i => by unfold g; positivity) hb N
      simp only [g, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hh
      have hconv (i : ℕ) : apCoeff q (i+1) / (↑(i+1):ℝ)^s =
          apCoeff q (i+1) * ((i:ℝ)+1)^(-s) := by
        push_cast
        rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
      simp_rw [hconv]
      exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left (power_partial_bound hs N) hB.le) C)
    linarith
  let u := min 1 (B / (2*(|D|+B+C+E+1)))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := min_le_left _ _
  have hgood : (1+u:ℝ) ∈ Set.Ioc 1 2 := ⟨by linarith, by linarith⟩
  have hlow := hD hgood
  have hup := hbound hgood.1
  have hbig : B ≤ (|D|+B+C+E) * u := by
    have he : (q.totient:ℝ)⁻¹ = 2*B := by unfold B; ring
    rw [he, show 1+u-1=u by ring] at hlow
    rw [show 1+u-1=u by ring] at hup
    have hh := hlow.trans hup
    rw [div_eq_mul_inv] at hh
    have hinv : B*u⁻¹ = B/u := by rw [div_eq_mul_inv]
    have hB' : B/u ≤ |D|+B+C+E := by
      linarith [le_abs_self D, (by ring : (B * (1+u⁻¹)) = B + B*u⁻¹)]
    exact (div_le_iff₀ hu).mp hB'
  have hu' : u ≤ B / (2*(|D|+B+C+E+1)) := min_le_right _ _
  have hZ : 0 < 2*(|D|+B+C+E+1) := by positivity
  have hh := (le_div_iff₀ hZ).mp hu'
  nlinarith [mul_pos (show 0 < |D|+B+C+E+1 by positivity) hu]

end SignedPowerDensity

open scoped BigOperators
open Finset Filter Topology

namespace SignedPowerDensity

private lemma one_add_sum_le_prod {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i) :
    1 + ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1+w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h₀ := h i (mem_insert_self ..)
    have H (j : ι) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    have hp := sum_nonneg H
    have hh := mul_le_mul_of_nonneg_left (ih H) (show 0 ≤ 1+w i by linarith)
    nlinarith [mul_nonneg h₀ hp]

private lemma exists_large_totient_ratio (A : ℝ) :
    ∃ q : ℕ, 3 < q ∧ A * (q.totient : ℝ) < q := by
  let w (p : ℕ) := if p.Prime then (1:ℝ)/(p:ℝ) else 0
  have hn : ¬ Summable w := by
    have heq : w = Set.indicator {p : ℕ | p.Prime} (fun p => (1:ℝ)/(p:ℝ)) := by
      funext p
      by_cases h : p.Prime <;> simp [w,h,Set.indicator_apply]
    rw [heq]
    exact not_summable_one_div_on_primes
  have h₀ (p : ℕ) : 0 ≤ w p := by unfold w; split_ifs <;> positivity
  have hu : ∃ n : ℕ, A < ∑ p ∈ range n, w p := by
    by_contra! h
    exact hn (summable_of_sum_range_le h₀ h)
  obtain ⟨n,hn⟩ := hu
  let N := max n 3
  let q := primorial N
  have hq : 3 < q := by
    have hp : primorial 3 ≤ q := primorial_mono (le_max_right _ _)
    have hh : primorial 3 = 6 := by decide
    omega
  have hsum : A < ∑ p ∈ q.primeFactors, (p:ℝ)⁻¹ := by
    have hh := sum_le_sum_of_subset_of_nonneg (range_mono (show n ≤ N+1 by dsimp [N]; omega)) (fun p _ _ => h₀ p)
    have he : (∑ p ∈ range (N+1), w p) = ∑ p ∈ q.primeFactors, (p:ℝ)⁻¹ := by
      unfold q
      rw [primeFactors_primorial, Nat.primesLE_eq_filter_range, sum_filter]
      simp [w,one_div]
    exact hn.trans_le (hh.trans_eq he)
  have ht : (q.totient:ℝ) = (q:ℝ) * ∏ p ∈ q.primeFactors, (1-(p:ℝ)⁻¹) := by
    have h := congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    push_cast at h
    exact h
  have H (p : ℕ) (hp : p ∈ q.primeFactors) : (1:ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hpos : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have T (p : ℕ) (hp : p ∈ q.primeFactors) : 0 < 1-(p:ℝ)⁻¹ := by
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (H p hp))
  have hprod :
      (∏ p ∈ q.primeFactors, (1+(p:ℝ)⁻¹)) ≤ ∏ p ∈ q.primeFactors, (1-(p:ℝ)⁻¹)⁻¹ := by
    apply Finset.prod_le_prod
    · intro p hp; positivity
    · intro p hp
      calc
        _ ≤ 1 / (1-(p:ℝ)⁻¹) := by
          apply (le_div_iff₀ (T p hp)).mpr
          nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
        _ = _ := one_div _
  have he : (q:ℝ) / q.totient = ∏ p ∈ q.primeFactors, (1-(p:ℝ)⁻¹)⁻¹ := by
    rw [Finset.prod_inv_distrib, ht, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have B := one_add_sum_le_prod q.primeFactors (fun p => (p:ℝ)⁻¹) (by intro i hi; positivity)
  have hf : A < (q:ℝ)/q.totient := by rw [he]; exact (by linarith : A < 1 + ∑ p ∈ q.primeFactors, (p:ℝ)⁻¹).trans_le (B.trans hprod)
  exact ⟨q,hq,(lt_div_iff₀ hpos).mp hf⟩

end SignedPowerDensity
namespace SignedPowerDensity

open ArithmeticFunction

private lemma apTheta_eq_log_modulus (q N : ℕ) :
    apTheta q N = Real.log (modulus q N) := by
  unfold apTheta
  have he : apCoeff q 0 = 0 := by simp [apCoeff]
  rw [← add_zero (∑ i ∈ range N, apCoeff q (i+1)), ← he, ← Finset.sum_range_succ']
  unfold modulus
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (mem_filter.mp hp).2.1.ne_zero)]
  unfold primesIn
  rw [sum_filter]
  apply sum_congr rfl
  intro i hi
  unfold apCoeff
  by_cases hp : i.Prime
  · have hh := vonMangoldt_apply_prime hp
    simp [hp, vonMangoldt.residueClass, Set.indicator_apply, hh]
  · simp [hp]

private lemma exists_small_ratio (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (M P : ℕ), 0 < M ∧ 0 < P ∧
      (2 : ZMod M)^P = 1 ∧ (3 : ZMod M)^P = 1 ∧ (P:ℝ)^m/(M:ℝ) < ε := by
  let C := Real.log 4 + 4
  have hC : 0 < C := by unfold C; have := Real.log_pos (show (1:ℝ) < 4 by norm_num); linarith
  obtain ⟨q,hq,hqr⟩ := exists_large_totient_ratio (4*C*(m:ℝ))
  haveI : NeZero q := ⟨by omega⟩
  have hqR : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  let B := (q.totient:ℝ)⁻¹ / 4
  have hB : 0 < B := by unfold B; positivity
  have hCq : (m:ℝ)*C/q < B := by
    apply (div_lt_iff₀ hqR).mpr
    have e : B*(q:ℝ) = (q:ℝ)/(4*(q.totient:ℝ)) := by unfold B; field_simp
    rw [e]
    apply (lt_div_iff₀ (by positivity)).mpr
    simpa [mul_assoc,mul_left_comm,mul_comm] using hqr
  have hPn (N : ℕ) : Real.log (period q N) ≤ Real.log q + C*((N:ℝ)/(q:ℝ)) := by
    unfold period
    rw [Nat.cast_mul, Real.log_mul hqR.ne' (by exact_mod_cast Nat.lcmUpto_ne_zero (N/q))]
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    apply add_le_add_right
    apply (Chebyshev.psi_le_const_mul_self (by positivity)).trans
    unfold C
    have hk : ((N/q:ℕ):ℝ) ≤ (N:ℝ)/(q:ℝ) := by
      apply (le_div_iff₀ hqR).mpr
      exact_mod_cast Nat.div_mul_le_self N q
    gcongr
  let target := (m:ℝ)*Real.log q-Real.log ε
  have hs : ∀ᶠ N : ℕ in atTop, target < B * (N:ℝ) := by
    have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hB
    exact hh.eventually_gt_atTop target
  obtain ⟨N,hN,hN'⟩ := (apTheta_frequently (q := q)).and_eventually hs |>.exists
  refine ⟨modulus q N, period q N, modulus_pos _ _, period_pos (by omega) _,
    modulus_period hq N 2 (Or.inl rfl), modulus_period hq N 3 (Or.inr rfl),?_⟩
  have hM : (0:ℝ) < modulus q N := by exact_mod_cast modulus_pos q N
  have hP : (0:ℝ) < period q N := by exact_mod_cast period_pos (q := q) (by omega) N
  apply (Real.log_lt_log_iff (div_pos (pow_pos hP m) hM) he).mp
  rw [Real.log_div (pow_ne_zero _ hP.ne') hM.ne', Real.log_pow, ← apTheta_eq_log_modulus]
  have h₁ := mul_le_mul_of_nonneg_left (hPn N) (Nat.cast_nonneg (α := ℝ) m)
  have h₂ := mul_le_mul_of_nonneg_right hCq.le (Nat.cast_nonneg (α := ℝ) N)
  have heq : (m:ℝ)*(Real.log q + C*((N:ℝ)/(q:ℝ))) =
      (m:ℝ)*Real.log q + ((m:ℝ)*C/(q:ℝ))*(N:ℝ) := by ring
  rw [heq] at h₁
  have h₃ : ((q.totient:ℝ)⁻¹ / 2)*(N:ℝ) = 2*(B*(N:ℝ)) := by unfold B; ring
  rw [h₃] at hN
  dsimp [target] at hN'
  linarith

end SignedPowerDensity
namespace SignedPowerDensity

open OMA.S_mo_392622

private lemma image_bound {n m M P : ℕ} (hM : 0 < M) (hP : 0 < P)
    (h2 : (2 : ZMod M)^P = 1) (h3 : (3 : ZMod M)^P = 1) (c : Fin m → ℤ) :
    ∃ R : Finset (ZMod M), R.card ≤ P^m ∧ ∀ x ∈ values n m c, (x : ZMod M) ∈ R := by
  classical
  let f (z : Fin m → Fin P) : ZMod M :=
    ∑ i, ((c i : ℤ) : ZMod M) * ((base n i : ℤ) : ZMod M) ^ (z i).val
  let R := Finset.univ.image f
  refine ⟨R,?_,?_⟩
  · have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin m → Fin P))) (f := f)
    simpa [R,Fintype.card_fun] using h
  · intro y hy
    obtain ⟨x,rfl⟩ := hy
    let z (i : Fin m) : Fin P := ⟨(x i)%P, Nat.mod_lt _ hP⟩
    refine mem_image.mpr ⟨z,mem_univ _,?_⟩
    simp only [f, Int.cast_sum, Int.cast_mul, Int.cast_pow]
    apply sum_congr rfl
    intro i hi
    have hr : ((base n i : ℤ) : ZMod M)^P = 1 := by
      unfold base
      split_ifs
      · simpa using h2
      · simpa using h3
    rw [pow_eq_pow_mod (x i) hr]

end SignedPowerDensity

open SignedPowerDensity OMA.S_mo_392622 in
theorem OMA.solution : type_of% @OMA.S_mo_392622.main := by
  intro n m hnm c
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun _ => hl.trans_le (by positivity)
  · intro ε hε
    obtain ⟨M,P,hM,hP,h2,h3,hε'⟩ := exists_small_ratio m (show 0 < ε/2 by positivity)
    obtain ⟨R,hR,hm⟩ := image_bound hM hP h2 h3 (n := n) c
    have hMR : (0:ℝ) < M := by exact_mod_cast hM
    have hR' : (R.card:ℝ)/(M:ℝ) < ε/2 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hR) hMR.le).trans_lt hε'
    have hlim : Tendsto (fun k : ℕ => (R.card:ℝ)/(2*(k:ℝ)+1)) atTop (𝓝 0) := by
      have hh : Tendsto (fun k : ℕ => 2 * (k:ℝ)+1) atTop atTop := by
        apply tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) (fun k : ℕ => by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hh).const_mul (R.card:ℝ)
    filter_upwards [hlim.eventually_lt_const (show 0 < ε/2 by positivity)] with k hlim'
    have hcount := finite_mod_count hM (values n m c) R hm k
    have hp : (0:ℝ) < 2*(k:ℝ)+1 := by positivity
    have hd : ((2*k/M:ℕ):ℝ) ≤ (2*(k:ℝ)+1)/(M:ℝ) := by
      apply (le_div_iff₀ hMR).mpr
      have hh : (2*k/M)*M ≤ 2*k := Nat.div_mul_le_self _ _
      exact (by exact_mod_cast hh : ((2*k/M:ℕ):ℝ)*(M:ℝ) ≤ 2*(k:ℝ)).trans (by linarith)
    have ht : (((Set.Icc (-(k:ℤ)) k ∩ values n m c).ncard:ℕ):ℝ) / (2*(k:ℝ)+1) ≤
        (R.card:ℝ)/(M:ℝ) + (R.card:ℝ)/(2*(k:ℝ)+1) := by
      have hu := mul_le_mul_of_nonneg_left (add_le_add_left hd 1) (Nat.cast_nonneg (α := ℝ) R.card)
      apply (div_le_iff₀ hp).mpr
      have hh : (((Set.Icc (-(k:ℤ)) k ∩ values n m c).ncard:ℕ):ℝ) ≤
          (R.card:ℝ)*(((2*k/M:ℕ):ℝ)+1) := by exact_mod_cast hcount
      refine hh.trans (hu.trans_eq ?_)
      field_simp
    exact ht.trans_lt (by linarith)
