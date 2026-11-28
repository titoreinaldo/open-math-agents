import OMAStatements.S_oeis_a002485

lemma OMA.pi_convergent_rational (n : ℕ) :
    ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧
      (GenContFract.of Real.pi).convs n = (p : ℝ) / (q : ℝ) := by
  obtain ⟨r, hr⟩ := GenContFract.exists_rat_eq_nth_conv Real.pi n
  exact ⟨r.num, r.den, r.den_pos, hr.trans (Rat.cast_def r)⟩


theorem OMA_integral2485 (i k : ℝ) :
    (∫ x in (0 : ℝ)..1, (k + (k + i) * x ^ 2) / (1 + x ^ 2)) =
      k + i - i * (Real.pi / 4) := by
  have hc : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    · intro x
      positivity
  have hfun : (fun x : ℝ => (k + (k + i) * x ^ 2) / (1 + x ^ 2)) =
      (fun x : ℝ => (k + i) - i * (1 + x ^ 2)⁻¹) := by
    funext x
    have hx : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring
  rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const
      ((hc.intervalIntegrable 0 1).const_mul i), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
  simp [Real.arctan_one, Real.arctan_zero]


/-! A single sign parameter gives both parities. Its absolute value is one,
so the integral normalization does not depend on the parity. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a002485.main := by
  intro n
  obtain ⟨p,q,hq,hconvs⟩ := OMA.pi_convergent_rational n
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let s : ℤ := (-1)^n
  have hs : (s : ℝ) = (-1:ℝ)^n := by simp [s]
  have ha : |(s : ℝ)| = 1 := by rw [hs,abs_pow]; simp
  refine ⟨-(4*(q:ℤ))*s,-2,(4*(q:ℤ)-p)*s,0,0,?_,?_⟩
  · exact mul_ne_zero (by omega) (pow_ne_zero _ (by norm_num))
  rw [hconvs,← hs]
  simp only [pow_zero,one_mul]
  push_cast
  rw [OMA_integral2485,abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ)<4*q),ha]
  norm_num
  field_simp
  <;> ring
