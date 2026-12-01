import OMAStatements.S_mo_447594

/-! The contact count is reduced to an angular lattice and a two-frequency secular equation. -/


open Set
namespace PolygonRolle

/-- A Rolle step on any subinterval of an open interval where the
derivative is prescribed. -/
theorem step (L U : ℝ) (f g : ℝ → ℝ)
    (hfg : ∀ x ∈ Ioo L U, HasDerivAt f (g x) x)
    {a b : ℝ} (ha : a ∈ Ioo L U) (hb : b ∈ Ioo L U)
    (hab : a < b) (hfa : f a = 0) (hfb : f b = 0) :
    ∃ t ∈ Ioo a b, g t = 0 := by
  have hc : ContinuousOn f (Icc a b) := by
    intro x hx
    exact (hfg x ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt
  apply exists_hasDerivAt_eq_zero hab hc (hfa.trans hfb.symm)
  intro x hx
  exact hfg x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩

/-- Two weighted Rolle steps; the intended f is the quotient by the
nonvanishing weight, and the intended h is the Sturm operator. -/
theorem five_to_three (L U : ℝ) (f g h w : ℝ → ℝ)
    (hw : ∀ x ∈ Ioo L U, w x ≠ 0)
    (hfg : ∀ x ∈ Ioo L U, HasDerivAt f (g x / (w x)^2) x)
    (hgh : ∀ x ∈ Ioo L U, HasDerivAt g (w x*h x) x)
    (a b c d e : ℝ) (ha : L < a) (he : e < U)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hfa : f a = 0) (hfb : f b = 0) (hfc : f c = 0) (hfd : f d = 0) (hfe : f e = 0) :
    ∃ x y z : ℝ, L < x ∧ x < y ∧ y < z ∧ z < U ∧ h x = 0 ∧ h y = 0 ∧ h z = 0 := by
  have Ha : a ∈ Ioo L U := ⟨ha, by linarith⟩
  have Hb : b ∈ Ioo L U := ⟨by linarith, by linarith⟩
  have Hc : c ∈ Ioo L U := ⟨by linarith, by linarith⟩
  have Hd : d ∈ Ioo L U := ⟨by linarith, by linarith⟩
  have He : e ∈ Ioo L U := ⟨by linarith, he⟩
  obtain ⟨p,hp,hgp⟩ := step L U f _ hfg Ha Hb hab hfa hfb
  obtain ⟨q,hq,hgq⟩ := step L U f _ hfg Hb Hc hbc hfb hfc
  obtain ⟨r,hr,hgr⟩ := step L U f _ hfg Hc Hd hcd hfc hfd
  obtain ⟨s,hs,hgs⟩ := step L U f _ hfg Hd He hde hfd hfe
  have Hp : p ∈ Ioo L U := ⟨Ha.1.trans hp.1, hp.2.trans Hb.2⟩
  have Hq : q ∈ Ioo L U := ⟨Hb.1.trans hq.1, hq.2.trans Hc.2⟩
  have Hr : r ∈ Ioo L U := ⟨Hc.1.trans hr.1, hr.2.trans Hd.2⟩
  have Hs : s ∈ Ioo L U := ⟨Hd.1.trans hs.1, hs.2.trans He.2⟩
  have gp : g p = 0 := (div_eq_zero_iff.mp hgp).resolve_right (pow_ne_zero _ (hw p Hp))
  have gq : g q = 0 := (div_eq_zero_iff.mp hgq).resolve_right (pow_ne_zero _ (hw q Hq))
  have gr : g r = 0 := (div_eq_zero_iff.mp hgr).resolve_right (pow_ne_zero _ (hw r Hr))
  have gs : g s = 0 := (div_eq_zero_iff.mp hgs).resolve_right (pow_ne_zero _ (hw s Hs))
  obtain ⟨x,hx,hx0⟩ := step L U g _ hgh Hp Hq (hp.2.trans hq.1) gp gq
  obtain ⟨y,hy,hy0⟩ := step L U g _ hgh Hq Hr (hq.2.trans hr.1) gq gr
  obtain ⟨z,hz,hz0⟩ := step L U g _ hgh Hr Hs (hr.2.trans hs.1) gr gs
  have Hx : x ∈ Ioo L U := ⟨Hp.1.trans hx.1, hx.2.trans Hq.2⟩
  have Hy : y ∈ Ioo L U := ⟨Hq.1.trans hy.1, hy.2.trans Hr.2⟩
  have Hz : z ∈ Ioo L U := ⟨Hr.1.trans hz.1, hz.2.trans Hs.2⟩
  exact ⟨x,y,z,Hx.1,hx.2.trans hy.1,hy.2.trans hz.1,Hz.2,
    (mul_eq_zero.mp hx0).resolve_left (hw x Hx),
    (mul_eq_zero.mp hy0).resolve_left (hw y Hy),
    (mul_eq_zero.mp hz0).resolve_left (hw z Hz)⟩

end PolygonRolle
namespace PolygonCircleLine

theorem no_three (A B D x₁ y₁ x₂ y₂ x₃ y₃ : ℝ)
    (hD : D ≠ 0)
    (p₁ : x₁^2+y₁^2=1) (p₂ : x₂^2+y₂^2=1) (p₃ : x₃^2+y₃^2=1)
    (l₁ : A*x₁+B*y₁=D) (l₂ : A*x₂+B*y₂=D) (l₃ : A*x₃+B*y₃=D)
    (n₁₂ : (x₁,y₁) ≠ (x₂,y₂)) (n₂₃ : (x₂,y₂) ≠ (x₃,y₃))
    (n₁₃ : (x₁,y₁) ≠ (x₃,y₃)) : False := by
  by_cases hB : B=0
  · have hA : A ≠ 0 := by
      intro hA
      simp [hA,hB] at l₁
      exact hD l₁.symm
    rw [hB,zero_mul,add_zero] at l₁ l₂ l₃
    have X12 : x₁=x₂ := mul_left_cancel₀ hA (l₁.trans l₂.symm)
    have X23 : x₂=x₃ := mul_left_cancel₀ hA (l₂.trans l₃.symm)
    have hy12 : (y₁-y₂)*(y₁+y₂)=0 := by rw [X12] at p₁; nlinarith only [p₁,p₂]
    have hy23 : (y₂-y₃)*(y₂+y₃)=0 := by rw [X23] at p₂; nlinarith only [p₂,p₃]
    rcases mul_eq_zero.mp hy12 with hy | hy
    · exact n₁₂ (Prod.ext X12 (sub_eq_zero.mp hy))
    rcases mul_eq_zero.mp hy23 with hy' | hy'
    · exact n₂₃ (Prod.ext X23 (sub_eq_zero.mp hy'))
    · exact n₁₃ (Prod.ext (X12.trans X23) (by linarith only [hy,hy']))
  · have xn12 : x₁ ≠ x₂ := by
      intro hh
      have hy : B*y₁ = B*y₂ := by rw [hh] at l₁; linarith only [l₁,l₂]
      exact n₁₂ (Prod.ext hh (mul_left_cancel₀ hB hy))
    have xn23 : x₂ ≠ x₃ := by
      intro hh
      have hy : B*y₂ = B*y₃ := by rw [hh] at l₂; linarith only [l₂,l₃]
      exact n₂₃ (Prod.ext hh (mul_left_cancel₀ hB hy))
    have xn13 : x₁ ≠ x₃ := by
      intro hh
      have hy : B*y₁ = B*y₃ := by rw [hh] at l₁; linarith only [l₁,l₃]
      exact n₁₃ (Prod.ext hh (mul_left_cancel₀ hB hy))
    have hj (x y : ℝ) (p : x^2+y^2=1) (l : A*x+B*y=D) :
        (A^2+B^2)*x^2-2*A*D*x+D^2-B^2=0 := by
      have h : B*y=D-A*x := by linarith only [l]
      have hsq := congrArg (fun z : ℝ => z^2) h
      linear_combination B^2 * p - hsq
    have q₁ := hj x₁ y₁ p₁ l₁
    have q₂ := hj x₂ y₂ p₂ l₂
    have q₃ := hj x₃ y₃ p₃ l₃
    have z12 : (x₁-x₂)*((A^2+B^2)*(x₁+x₂)-2*A*D)=0 := by linear_combination q₁-q₂
    have z23 : (x₂-x₃)*((A^2+B^2)*(x₂+x₃)-2*A*D)=0 := by linear_combination q₂-q₃
    have hp : (A^2+B^2)*(x₁-x₃)=0 := by
      linear_combination (mul_eq_zero.mp z12).resolve_left (sub_ne_zero.mpr xn12) -
        (mul_eq_zero.mp z23).resolve_left (sub_ne_zero.mpr xn23)
    have hn : A^2+B^2 ≠ 0 := ne_of_gt (by positivity)
    exact xn13 (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn))

end PolygonCircleLine
open Real Set
namespace PolygonTrigCore

noncomputable def f (a m X Y r θ t : ℝ) : ℝ :=
  X*cos (a*t)+Y*sin (a*t)+r*cos (t/m-θ)-1
noncomputable def f₁ (a m X Y r θ t : ℝ) : ℝ :=
  -X*a*sin (a*t)+Y*a*cos (a*t)-r/m*sin (t/m-θ)
noncomputable def f₂ (a m X Y r θ t : ℝ) : ℝ :=
  -X*a^2*cos (a*t)-Y*a^2*sin (a*t)-r/m^2*cos (t/m-θ)

lemma deriv_f (a m X Y r θ t : ℝ) :
    HasDerivAt (f a m X Y r θ) (f₁ a m X Y r θ t) t := by
  have ha := (hasDerivAt_id t).const_mul a
  have hm := ((hasDerivAt_id t).div_const m).sub_const θ
  have hh := (((ha.cos.const_mul X).add (ha.sin.const_mul Y)).add
    (hm.cos.const_mul r)).sub_const 1
  convert hh using 1 <;> try rfl
  simp only [f₁,id,mul_one,div_eq_mul_inv,inv_pow]
  ring

lemma deriv_f₁ (a m X Y r θ t : ℝ) :
    HasDerivAt (f₁ a m X Y r θ) (f₂ a m X Y r θ t) t := by
  have ha := (hasDerivAt_id t).const_mul a
  have hm := ((hasDerivAt_id t).div_const m).sub_const θ
  have hh := ((ha.sin.const_mul (-X*a)).add (ha.cos.const_mul (Y*a))).sub
    (hm.sin.const_mul (r/m))
  convert hh using 1 <;> try rfl
  simp only [f₂,id,mul_one,div_eq_mul_inv,inv_pow]
  ring

lemma ode (a m X Y r θ t : ℝ) :
    f₂ a m X Y r θ t + f a m X Y r θ t/m^2 =
      (1/m^2-a^2)*(X*cos (a*t)+Y*sin (a*t))-1/m^2 := by
  unfold f f₂
  ring

lemma positive_weight {L U m t : ℝ} (hm : 3 ≤ m)
    (hlen : U-L ≤ 2*π) (ht : t ∈ Ioo L U) :
    0 < cos ((t-(L+U)/2)/m) := by
  have hm0 : 0 < m := by linarith
  apply cos_pos_of_mem_Ioo
  constructor
  · apply (lt_div_iff₀ hm0).mpr
    nlinarith only [ht.1,ht.2,hlen,mul_nonneg (sub_nonneg.mpr hm) pi_pos.le,pi_pos]
  · apply (div_lt_iff₀ hm0).mpr
    nlinarith only [ht.1,ht.2,hlen,mul_nonneg (sub_nonneg.mpr hm) pi_pos.le,pi_pos]

lemma pair_injective {a L U x y : ℝ} (ha : 0 < a) (hlen : a*(U-L) ≤ 2*π)
    (hx : x ∈ Ioo L U) (hy : y ∈ Ioo L U)
    (heq : (cos (a*x),sin (a*x)) = (cos (a*y),sin (a*y))) : x=y := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  change cos (a*x)=cos (a*y) at h1
  change sin (a*x)=sin (a*y) at h2
  have hc : cos (a*x-a*y)=1 := by
    rw [cos_sub,h1,h2]
    nlinarith only [sin_sq_add_cos_sq (a*y)]
  have he : a*x-a*y=0 :=
    (cos_eq_one_iff_of_lt_of_lt
      (by nlinarith only [hlen,mul_lt_mul_of_pos_left hx.1 ha,mul_lt_mul_of_pos_left hy.2 ha])
      (by nlinarith only [hlen,mul_lt_mul_of_pos_left hx.2 ha,mul_lt_mul_of_pos_left hy.1 ha])).mp hc
  exact mul_left_cancel₀ ha.ne' (sub_eq_zero.mp he)

end PolygonTrigCore

open Real Set
namespace PolygonSinc

noncomputable def S (x : ℝ) := sin x / x

lemma anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π) :
    S y ≤ S x := by
  have hy0 : 0 < y := hx.trans_le hxy
  have h0 : 0 ≤ x / y := by positivity
  have h1 : 0 ≤ 1 - x / y := by
    exact sub_nonneg.mpr ((div_le_iff₀ hy0).mpr (by simpa using hxy))
  have hh : (x/y)*y = x := by field_simp
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show y ∈ Icc 0 π from ⟨hy0.le,hy⟩) h1 h0 (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, hh] at hc
  unfold S
  apply (le_div_iff₀ hx).mpr
  calc
    sin y / y * x = x/y * sin y := by ring
    _ ≤ sin x := hc

lemma lower {x : ℝ} (hx : 0 < x) : 1 - x^2/6 ≤ S x := by
  unfold S
  apply (le_div_iff₀ hx).mpr
  rw [show (1-x^2/6)*x=x-x^3/6 by ring]
  exact sin_ge_sub_cube hx.le

lemma upper {x : ℝ} (hx : 0 < x) : S x ≤ 1 := by
  unfold S
  exact (div_le_iff₀ hx).mpr (by simpa using (sin_lt hx).le)

lemma scaled_quarter : π/2 * S (π/4) = √2 := by
  unfold S
  rw [sin_pi_div_four]
  field_simp <;> norm_num

lemma pisq : π^2 < 10 := by
  have h1 := Real.pi_lt_d2
  nlinarith only [h1, pi_pos, mul_pos (sub_pos.mpr h1)
    (show 0 < (3.141593:ℝ)+π by linarith [pi_pos])]

/-- Comparison used to compress the contact set into one period. -/
theorem period_margin (n m a : ℝ)
    (hn : 3 ≤ n) (hm : 3 ≤ m) (ha : 1 ≤ a) (hmax : 2*a ≤ n-1) :
    2 * sin (π/(2*m*n)) <
      sin (π*a/n) * sin (π/(2*m*a)) := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := by linarith
  let x := π*a/n
  let t := π/(2*m*n)
  let z := π/(2*m*a)
  have hx : 0 < x := by dsimp [x]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hxhi : x ≤ π/2*(1-1/n) := by
    dsimp [x]
    apply (div_le_iff₀ hn0).mpr
    have H := mul_le_mul_of_nonneg_left hmax (show 0 ≤ π/2 by positivity)
    have hh : (π/2*(1-1/n))*n = π/2*(n-1) := by field_simp
    rw [hh]
    nlinarith only [H]
  have htop : π/2*(1-1/n) ≤ π := by
    have h : 0 ≤ 1/n := by positivity
    nlinarith only [h, pi_pos, mul_nonneg h pi_pos.le]
  have hzhi : z ≤ π/6 := by
    dsimp [z]
    apply (div_le_iff₀ (show 0 < 2*m*a by positivity)).mpr
    have hh : 3 ≤ m*a := by
      nlinarith only [hm,mul_nonneg hm0.le (sub_nonneg.mpr ha)]
    nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hh)]
  have hid : x*z = π*t := by dsimp [x,z,t]; field_simp
  have hp : 1 < (π/2 * S x)*S z := by
    by_cases h : x ≤ π/4
    · have h1 := anti hx h (by linarith [pi_pos] : π/4 ≤ π)
      have hs := mul_le_mul_of_nonneg_left h1 (show 0 ≤ π/2 by positivity)
      rw [scaled_quarter] at hs
      have ha2 : (7/5:ℝ) ≤ √2 := by
        have hsq := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
        have hnn := sqrt_nonneg (2:ℝ)
        nlinarith only [hsq,hnn]
      have hzs : z^2 ≤ π^2/36 := by
        nlinarith only [hzhi, mul_nonneg (sub_nonneg.mpr hzhi)
          (show 0 ≤ π/6+z by positivity)]
      have hs2 : (9/10:ℝ) ≤ S z := by
        linarith only [lower hz,hzs,pisq]
      have H := mul_le_mul (ha2.trans hs) hs2 (by norm_num : (0:ℝ) ≤ 9/10)
        (by linarith only [hs,ha2] : 0 ≤ π/2 * S x)
      linarith only [H]
    · have hz4 : z ≤ 4*t := by
        have H := mul_le_mul_of_nonneg_right (le_of_not_ge h) hz.le
        rw [hid] at H
        nlinarith only [H, pi_pos, show z ≤ 4*t from by
          apply (le_of_mul_le_mul_left ?_ pi_pos)
          nlinarith only [H]]
      have hzN : z*n ≤ 2*π/3 := by
        have H := mul_le_mul_of_nonneg_right hz4 hn0.le
        have hh : 4*t*n = 2*π/m := by dsimp [t]; field_simp <;> norm_num
        rw [hh] at H
        apply H.trans
        apply (div_le_iff₀ hm0).mpr
        nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hm)]
      have hzs : z^2/6 ≤ 1/n^2 := by
        have H := mul_nonneg (sub_nonneg.mpr hzN)
          (show 0 ≤ 2*π/3+z*n by positivity)
        apply (le_div_iff₀ (show 0 < n^2 by positivity)).mpr
        nlinarith only [H,pisq]
      have hzlow : 1 - 1/n^2 ≤ S z := (by linarith only [lower hz,hzs])
      have hA := anti hx hxhi htop
      have hB := mul_le_mul_of_nonneg_left hA (show 0 ≤ π/2 by positivity)
      have hn1 : 0 < 1-1/n := by
        apply sub_pos.mpr
        exact (div_lt_iff₀ hn0).mpr (by linarith)
      have hcos := one_sub_sq_div_two_le_cos (x := π/(2*n))
      have hC : 1+1/(2*n) ≤ π/2 * S (π/2*(1-1/n)) := by
        have hh : π/2*(1-1/n) = π/2-π/(2*n) := by ring
        unfold S
        rw [hh, sin_pi_div_two_sub]
        have hr : π/2 * (cos (π/(2*n))/(π/2-π/(2*n))) =
            cos (π/(2*n))/(1-1/n) := by
          rw [← hh]
          field_simp
        rw [hr]
        apply (le_div_iff₀ hn1).mpr
        have ha1 : (1+1/(2*n))*(1-1/n) ≤ 1 - (π/(2*n))^2/2 := by
          have hd : n ≠ 0 := hn0.ne'
          field_simp
          nlinarith only [hn,pisq]
        exact ha1.trans hcos
      have hzn : 0 ≤ 1-1/n^2 := by
        apply sub_nonneg.mpr
        exact (div_le_iff₀ (show 0 < n^2 by positivity)).mpr (by nlinarith)
      have hD := mul_le_mul (hC.trans hB) hzlow hzn
        (by linarith only [hC.trans hB,show 0 ≤ 1/(2*n) by positivity] : 0 ≤ π/2 * S x)
      apply lt_of_lt_of_le _ hD
      have hd : n ≠ 0 := hn0.ne'
      field_simp
      nlinarith only [hn, mul_nonneg (sub_nonneg.mpr hn)
        (show 0 ≤ n+1 by positivity)]
  have hU := upper ht
  have H := hU.trans_lt hp
  have J := mul_lt_mul_of_pos_right H (show 0 < 2*t by positivity)
  have hleft : S t * (2*t) = 2*sin t := by unfold S; field_simp
  have hright : ((π/2*S x)*S z)*(2*t) = sin x*sin z := by
    unfold S
    field_simp
    linear_combination sin x*sin z * (-hid)
  rw [hleft,hright] at J
  exact J

end PolygonSinc
open Real Set
namespace PolygonHalfAngle

/-- Concavity of the positive branch of the hyperbola, at the needed
midpoint. The squared comparison is exactly μ(a-b)² ≥ 0. -/
theorem hyperbola_mid (μ a b : ℝ) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : μ ≤ a^2) (hB : μ ≤ b^2) :
    (√(a^2-μ)+√(b^2-μ))/2 ≤ √(((a+b)/2)^2-μ) := by
  let u := √(a^2-μ)
  let v := √(b^2-μ)
  have hu : 0 ≤ u := sqrt_nonneg _
  have hv : 0 ≤ v := sqrt_nonneg _
  have hu2 : u^2 = a^2-μ := sq_sqrt (sub_nonneg.mpr hA)
  have hv2 : v^2 = b^2-μ := sq_sqrt (sub_nonneg.mpr hB)
  have hm : μ ≤ a*b := by
    rcases le_total a b with h | h
    · nlinarith only [hA, mul_le_mul_of_nonneg_left h ha]
    · nlinarith only [hB, mul_le_mul_of_nonneg_left h hb]
  have hmid : 0 ≤ ((a+b)/2)^2-μ := by nlinarith only [hA,hB,hm]
  have hX : (a*b-μ)^2-(u*v)^2=μ*(a-b)^2 := by
    rw [mul_pow,hu2,hv2]
    ring
  have huv : u*v ≤ a*b-μ := by
    have H := mul_nonneg hμ (sq_nonneg (a-b))
    have HS : (u*v)^2 ≤ (a*b-μ)^2 := by linarith only [hX,H]
    by_contra hn
    have hh := mul_pos (sub_pos.mpr (lt_of_not_ge hn))
      (show 0 < (u*v)+(a*b-μ) by
        have h1 : 0 ≤ a*b-μ := sub_nonneg.mpr hm
        linarith only [h1,lt_of_not_ge hn])
    nlinarith only [HS,hh]
  have h2 := sq_sqrt hmid
  have hfinal : ((u+v)/2)^2 ≤ (√(((a+b)/2)^2-μ))^2 := by
    rw [h2]
    nlinarith only [hu2,hv2,huv]
  change (u+v)/2 ≤ _
  by_contra hn
  have H := mul_pos (sub_pos.mpr (lt_of_not_ge hn))
    (show 0 < (u+v)/2+√(((a+b)/2)^2-μ) by
      have hN := sqrt_nonneg (((a+b)/2)^2-μ)
      linarith only [hN,lt_of_not_ge hn])
  nlinarith only [hfinal,H]

theorem halfAngle_mid (μ u v : ℝ) (hμ : 0 ≤ μ)
    (hu : u ∈ Icc 0 π) (hv : v ∈ Icc 0 π)
    (hU : μ ≤ sin u^2) (hV : μ ≤ sin v^2) :
    (√(sin u^2-μ)+√(sin v^2-μ))/2 ≤ √(sin ((u+v)/2)^2-μ) := by
  have h1 := hyperbola_mid μ (sin u) (sin v) hμ
    (sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2) (sin_nonneg_of_nonneg_of_le_pi hv.1 hv.2) hU hV
  refine h1.trans (sqrt_le_sqrt ?_)
  have hg := strictConcaveOn_sin_Icc.concaveOn.2 hu hv
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hg
  rw [show (1/2:ℝ)*u+(1/2)*v=(u+v)/2 by ring] at hg
  have hmid : (sin u+sin v)/2 ≤ sin ((u+v)/2) := by linarith only [hg]
  have hN : 0 ≤ (sin u+sin v)/2 := by
    linarith only [sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2,
      sin_nonneg_of_nonneg_of_le_pi hv.1 hv.2]
  have HH := mul_nonneg (sub_nonneg.mpr hmid)
    (show 0 ≤ sin ((u+v)/2)+(sin u+sin v)/2 by linarith only [hmid,hN])
  nlinarith only [HH]

end PolygonHalfAngle

namespace PolygonAnalytic
open Real Set
open PolygonTrigCore

noncomputable def wt (L U m t : ℝ) : ℝ := cos ((t-(L+U)/2)/m)
noncomputable def wt₁ (L U m t : ℝ) : ℝ := -sin ((t-(L+U)/2)/m)/m

lemma deriv_wt (L U m t : ℝ) :
    HasDerivAt (wt L U m) (wt₁ L U m t) t := by
  have H := (((hasDerivAt_id t).sub_const ((L+U)/2)).div_const m).cos
  convert H using 1 <;> try rfl
  simp only [wt₁, id, div_eq_mul_inv, neg_mul,one_mul]

lemma deriv_wt₁ (L U m t : ℝ) :
    HasDerivAt (wt₁ L U m) (-wt L U m t/m^2) t := by
  have H := ((((hasDerivAt_id t).sub_const ((L+U)/2)).div_const m).sin.neg).div_const m
  convert H using 1 <;> try rfl
  simp only [wt,id,div_eq_mul_inv]
  ring

/-- The secular equation has at most four roots in one open period of the
first sinusoid, provided the low-frequency weight is positive there. -/
theorem no_five_one_period (a m X Y r θ L U : ℝ)
    (ha : 0 < a) (hm : 3 ≤ m) (hwid : U-L ≤ 2*π) (hperiod : a*(U-L) ≤ 2*π)
    (p₁ p₂ p₃ p₄ p₅ : ℝ) (hL : L<p₁) (hU : p₅<U)
    (h12 : p₁<p₂) (h23 : p₂<p₃) (h34 : p₃<p₄) (h45 : p₄<p₅)
    (hz₁ : f a m X Y r θ p₁=0) (hz₂ : f a m X Y r θ p₂=0)
    (hz₃ : f a m X Y r θ p₃=0) (hz₄ : f a m X Y r θ p₄=0)
    (hz₅ : f a m X Y r θ p₅=0) : False := by
  let F := f a m X Y r θ
  let D := f₁ a m X Y r θ
  let DD := f₂ a m X Y r θ
  let W := wt L U m
  let DW := wt₁ L U m
  let UQ := fun t => F t/W t
  let V := fun t => W t*D t-DW t*F t
  let H := fun t => DD t+F t/m^2
  have hw (t) (ht : t∈Ioo L U) : W t ≠ 0 := (positive_weight hm hwid ht).ne'
  have hUV (t) (ht : t∈Ioo L U) :
      HasDerivAt UQ (V t/(W t)^2) t := by
    have H := (deriv_f a m X Y r θ t).div (deriv_wt L U m t) (hw t ht)
    convert H using 1 <;> try rfl
    dsimp [V,D,F,W,DW]
    ring
  have hVH (t) (_ : t∈Ioo L U) :
      HasDerivAt V (W t*H t) t := by
    have q := ((deriv_wt L U m t).mul (deriv_f₁ a m X Y r θ t)).sub
      ((deriv_wt₁ L U m t).mul (deriv_f a m X Y r θ t))
    convert q using 1 <;> try rfl
    dsimp [W,H,DD,F,D,DW]
    ring
  obtain ⟨s,t,u,hs,hst,htu,hu,hS,hT,hV⟩ :=
    PolygonRolle.five_to_three L U UQ V H W hw hUV hVH
      p₁ p₂ p₃ p₄ p₅ hL hU h12 h23 h34 h45
      (by simp [UQ,F,hz₁]) (by simp [UQ,F,hz₂]) (by simp [UQ,F,hz₃])
      (by simp [UQ,F,hz₄]) (by simp [UQ,F,hz₅])
  let P := fun z => (cos (a*z), sin (a*z))
  have hsI : s∈Ioo L U := ⟨hs, hst.trans (htu.trans hu)⟩
  have htI : t∈Ioo L U := ⟨hs.trans hst, htu.trans hu⟩
  have huI : u∈Ioo L U := ⟨hs.trans (hst.trans htu),hu⟩
  have neq (x y : ℝ) (hx : x∈Ioo L U) (hy : y∈Ioo L U) (hxy : x<y) :
      P x ≠ P y := fun he => hxy.ne (pair_injective ha hperiod hx hy he)
  have lin (z : ℝ) (hh : H z=0) :
      ((1/m^2-a^2)*X)*cos (a*z)+((1/m^2-a^2)*Y)*sin (a*z) = 1/m^2 := by
    change DD z+F z/m^2=0 at hh
    rw [ode] at hh
    linarith only [hh]
  exact PolygonCircleLine.no_three _ _ _ _ _ _ _ _ _
    (ne_of_gt (one_div_pos.mpr (sq_pos_of_pos (show 0 < m by linarith))))
    (by rw [add_comm]; exact sin_sq_add_cos_sq _)
    (by rw [add_comm]; exact sin_sq_add_cos_sq _)
    (by rw [add_comm]; exact sin_sq_add_cos_sq _)
    (lin s hS) (lin t hT) (lin u hV)
    (neq s t hsI htI hst) (neq t u htI huI htu) (neq s u hsI huI (hst.trans htu))

end PolygonAnalytic

namespace PolygonLargeRadius
open Real Set

/-- The two neighboring samples compress the angular support of all
contacts into one period of the fast trig term. -/
theorem compressed (n m a C μ u v A B y : ℝ)
    (hn : 3 ≤ n) (hm : 3 ≤ m) (ha : 1 ≤ a) (hmax : 2*a ≤ n-1)
    (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hUV : u+v = 2*π/(m*n)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hchord : sin (π*a/n)  ≤  A+B)
    (h₀ : μ+C*A^2 ≤ sin (u/2)^2) (h₁ : μ+C*B^2 ≤ sin (v/2)^2)
    (hy : |y| ≤ π/m) (hycontact : sin (y/2)^2 ≤ μ+C) :
    |y| < π/(m*a) := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := by linarith
  have hmn : 0 < m*n := mul_pos hm0 hn0
  let x := π*a/n
  let t := π/(2*m*n)
  let z := π/(2*m*a)
  have htform : (u/2+v/2)/2=t := by
    dsimp [t]
    linear_combination hUV/4
  have hX : 0 < x := by dsimp [x]; positivity
  have hXpi : x < π := by
    dsimp [x]
    apply (div_lt_iff₀ hn0).mpr
    have : a < n := by linarith
    nlinarith only [mul_lt_mul_of_pos_left this pi_pos]
  have hsinX : 0 < sin x := sin_pos_of_pos_of_lt_pi hX hXpi
  have hZ : 0 < z := by dsimp [z]; positivity
  have hZpi : z ≤ π/2 := by
    dsimp [z]
    have hMA : 1 ≤ m*a := by
      nlinarith only [hm,mul_nonneg hm0.le (sub_nonneg.mpr ha)]
    apply (div_le_iff₀ (show 0 < 2*m*a by positivity)).mpr
    nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hMA)]
  have hsinZ : 0 < sin z := sin_pos_of_pos_of_lt_pi hZ (by linarith [pi_pos])
  have huvpi : u+v  ≤  2*π := by
    rw [hUV]
    apply (div_le_iff₀ hmn).mpr
    have hmn1 : 1 ≤ m*n := by nlinarith only [hm,hn,mul_nonneg (show 0 ≤ m-3 by linarith) (show 0 ≤ n-3 by linarith)]
    nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hmn1)]
  have h₀' : μ ≤ sin (u/2)^2 := by nlinarith only [h₀,mul_nonneg hC (sq_nonneg A)]
  have h₁' : μ ≤ sin (v/2)^2 := by nlinarith only [h₁,mul_nonneg hC (sq_nonneg B)]
  have hga : √C*A ≤ √(sin (u/2)^2-μ) := by
    apply (le_sqrt (by positivity) (sub_nonneg.mpr h₀')).mpr
    rw [mul_pow,sq_sqrt hC]
    linarith only [h₀]
  have hgb : √C*B ≤ √(sin (v/2)^2-μ) := by
    apply (le_sqrt (by positivity) (sub_nonneg.mpr h₁')).mpr
    rw [mul_pow,sq_sqrt hC]
    linarith only [h₁]
  have hJ := PolygonHalfAngle.halfAngle_mid μ (u/2) (v/2) hμ
    ⟨by positivity,by linarith only [huvpi,hv]⟩ ⟨by positivity,by linarith only [huvpi,hu]⟩
    h₀' h₁'
  rw [htform] at hJ
  have hCh := mul_le_mul_of_nonneg_left hchord (sqrt_nonneg C)
  have hS : √C*sin x  ≤  2*√(sin t^2-μ) := by
    change √C*sin x ≤ √C*(A+B) at hCh
    linarith only [hCh,hga,hgb,hJ,mul_add (√C) A B]
  have hSn : 0 ≤ √C*sin x := by positivity
  have hSq : C*sin x^2 ≤ 4*(sin t^2-μ) := by
    have hRt : 0 ≤ 2*√(sin t^2-μ) := by positivity
    have hCar : 0 ≤ sin t^2-μ := by
      have hU : u/2∈Icc 0 π := ⟨by positivity,by linarith only [huvpi,hv]⟩
      have hV : v/2∈Icc 0 π := ⟨by positivity,by linarith only [huvpi,hu]⟩
      have hm0 := strictConcaveOn_sin_Icc.concaveOn.2 hU hV
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      simp only [smul_eq_mul] at hm0
      rw [show (1/2:ℝ)*(u/2)+(1/2)*(v/2) = t by linarith only [htform]] at hm0
      have hAu : √μ ≤ sin (u/2) := sqrt_le_iff.mpr
        ⟨sin_nonneg_of_nonneg_of_le_pi hU.1 hU.2,h₀'⟩
      have hAv : √μ ≤ sin (v/2) := sqrt_le_iff.mpr
        ⟨sin_nonneg_of_nonneg_of_le_pi hV.1 hV.2,h₁'⟩
      have hMid : √μ ≤ sin t := by linarith only [hm0,hAu,hAv]
      nlinarith only [sq_sqrt hμ,mul_nonneg (sub_nonneg.mpr hMid)
        (by linarith only [hMid,sqrt_nonneg μ] : 0 ≤ sin t+√μ)]
    have H := mul_nonneg (sub_nonneg.mpr hS) (add_nonneg hRt hSn)
    have hQ := sq_sqrt hCar
    have hC2 := sq_sqrt hC
    nlinarith only [H,hQ,hC2,mul_pow (√C) (sin x) 2]
  have hXs : sin x^2  ≤  4 := by
    nlinarith only [sin_sq_add_cos_sq x,sq_nonneg (cos x)]
  have hg : (μ+C)*sin x^2  ≤  4*sin t^2 := by
    nlinarith only [hSq,mul_le_mul_of_nonneg_left hXs hμ]
  have hp := PolygonSinc.period_margin n m a hn hm ha hmax
  change 2*sin t < sin x*sin z at hp
  have htpos : 0 ≤ sin t :=
    sin_nonneg_of_nonneg_of_le_pi (by dsimp [t]; positivity)
      (by rw [←htform]; linarith only [huvpi,pi_pos])
  have hp0 : 0 ≤ 2*sin t := by positivity
  have hP : 4*sin t^2 < sin x^2*sin z^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hp) (add_pos_of_nonneg_of_pos hp0 (mul_pos hsinX hsinZ))]
  have hF := lt_of_le_of_lt hg hP
  have hZY : sin (y/2)^2 < sin z^2 := by
    apply lt_of_not_ge
    intro hn'
    have H := mul_le_mul_of_nonneg_right (hn'.trans hycontact) (sq_nonneg (sin x))
    nlinarith only [H,hF]
  have hYhalf : |y|/2 ≤ π/2 := by
    have hP : π/m ≤ π := by apply (div_le_iff₀ hm0).mpr; nlinarith [mul_nonneg pi_pos.le (show 0 ≤ m-1 by linarith)]
    linarith only [hy,hP,pi_pos]
  have hEven : sin (|y|/2)^2=sin (y/2)^2 := by
    by_cases H : 0 ≤ y
    · rw [abs_of_nonneg H]
    · rw [abs_of_neg (lt_of_not_ge H),neg_div,sin_neg]; ring
  have hh : |y|/2 < z := by
    apply lt_of_not_ge
    intro hn'
    have hh := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hZ,pi_pos]) hYhalf hn'
    have H := mul_nonneg (sub_nonneg.mpr hh) (by linarith only [hh, hsinZ] :
      0 ≤ sin (|y|/2)+sin z)
    rw [← hEven] at hZY
    nlinarith only [H,hZY]
  dsimp [z] at hh
  have hD : π/(m*a) = 2*(π/(2*m*a)) := by field_simp
  linarith only [hh,hD]

end PolygonLargeRadius

open Real Set Filter
open scoped Topology
namespace PolygonArcBound

noncomputable def Z (r y : ℝ) := 1-r*cos y
noncomputable def A (c r y : ℝ) := arccos (Z r y/c)
noncomputable def V (c r y : ℝ) := r*sin y/c
noncomputable def Q (c r y : ℝ) := √(1-(Z r y/c)^2)
noncomputable def D (c r y : ℝ) := -V c r y / Q c r y

lemma zDeriv (c r y : ℝ) :
    HasDerivAt (fun y => Z r y/c) (V c r y) y := by
  simpa [Z,V] using (((hasDerivAt_cos y).const_mul r).const_sub 1).div_const c

lemma vDeriv (c r y : ℝ) :
    HasDerivAt (V c r) (r*cos y/c) y := by
  exact ((hasDerivAt_sin y).const_mul r).div_const c

lemma denom_pos (c r y : ℝ) (hc : 0<c) (h : |Z r y| < c) :
    0 < 1-(Z r y/c)^2 := by
  have hh : |Z r y/c| < 1 := by
    rw [abs_div,abs_of_pos hc]
    exact (div_lt_one hc).mpr h
  have t := abs_lt.mp hh
  nlinarith only [mul_pos (sub_pos.mpr t.2) (by linarith [t.1] : 0 < 1+Z r y/c)]

lemma dA (c r y : ℝ) (hc : 0<c) (h : |Z r y| < c) :
    HasDerivAt (A c r) (D c r y) y := by
  have hz := denom_pos c r y hc h
  have h₁ : Z r y/c ≠ -1 := by intro he; rw [he] at hz; norm_num at hz
  have h₂ : Z r y/c ≠ 1 := by intro he; rw [he] at hz; norm_num at hz
  have H := (hasDerivAt_arccos h₁ h₂).comp y (zDeriv c r y)
  convert H using 1 <;> try rfl
  simp only [D,Q,div_eq_mul_inv,one_mul,mul_neg,neg_mul]
  ring

lemma dq (c r y : ℝ) (hc : 0<c) (h : |Z r y| < c) :
    HasDerivAt (Q c r) (-(Z r y/c)*V c r y / Q c r y) y := by
  have hz := denom_pos c r y hc h
  have H := (hasDerivAt_sqrt hz.ne').comp y (((zDeriv c r y).pow 2).const_sub 1)
  convert H using 1 <;> try rfl
  dsimp [Q]
  field_simp [sqrt_pos.mpr hz |>.ne'] <;> ring

lemma quadratic_pos (c r z : ℝ) (hc : 0<c)
    (hT : |r^2-1-c^2| ≤ 2*c) (hz : |z|<c) :
    0 < z^2+(r^2-1-c^2)*z+c^2 := by
  have A := abs_le.mp hT
  by_cases hh : 0≤z
  · rw [abs_of_nonneg hh] at hz
    have h₁ := mul_le_mul_of_nonneg_right A.1 hh
    have h₂ := sq_pos_of_ne_zero (sub_ne_zero.mpr hz.ne)
    nlinarith only [h₁,h₂]
  · have hneg : z<0 := lt_of_not_ge hh
    rw [abs_of_neg hneg] at hz
    have h₁ := mul_le_mul_of_nonpos_right A.2 hneg.le
    have h₂ : 0 < (z+c)^2 := sq_pos_of_pos (by linarith only [hz])
    nlinarith only [h₁,h₂]

lemma identity (c r y : ℝ) :
    (1-Z r y)*(c^2-(Z r y)^2)+Z r y*(r*sin y)^2 =
      (Z r y)^2+(r^2-1-c^2)*Z r y+c^2 := by
  unfold Z
  linear_combination (r^2-r^3*cos y)*(sin_sq_add_cos_sq y)

lemma deriv₂_neg (c r y : ℝ) (hc : 0<c)
    (hT : |r^2-1-c^2| ≤ 2*c) (hz : |Z r y|<c) :
    deriv (deriv (A c r)) y < 0 := by
  have hpos := denom_pos c r y hc hz
  have hf : Continuous (fun t => |Z r t|) := by unfold Z; fun_prop
  have hE : ∀ᶠ t in 𝓝 y, |Z r t|<c :=
    (hf.continuousAt.eventually_lt continuousAt_const hz)
  have hEq : deriv (A c r) =ᶠ[𝓝 y] D c r :=
    hE.mono fun t ht => (dA c r t hc ht).deriv
  have hQ : 0 < Q c r y := sqrt_pos.mpr hpos
  have hQ2 : (Q c r y)^2 = 1-(Z r y/c)^2 :=
    sq_sqrt hpos.le
  have hD := ((vDeriv c r y).neg.div (dq c r y hc hz) hQ.ne')
  have hD' : deriv (D c r) y =
      ((-(r*cos y/c))*Q c r y - (-V c r y)*(-(Z r y/c)*V c r y / Q c r y)) /
        (Q c r y)^2 := hD.deriv
  rw [hEq.deriv_eq,hD']
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hQ)
  have hNum : (-(r*cos y/c))*Q c r y - (-V c r y)*(-(Z r y/c)*V c r y / Q c r y) =
      -(Z r y^2+(r^2-1-c^2)*Z r y+c^2)/(c^3*Q c r y) := by
    have he : r*cos y = 1-Z r y := by unfold Z; ring
    rw [he]
    unfold V
    field_simp [hc.ne',hQ.ne']
    have hh : c^2*(Q c r y)^2 = c^2-(Z r y)^2 := by
      rw [hQ2]
      field_simp
    linear_combination -(1-Z r y)*hh - identity c r y
  rw [hNum]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (quadratic_pos c r (Z r y) hc hT hz)) (by positivity)



lemma z_even (r y : ℝ) : Z r |y| = Z r y := by simp [Z,cos_abs]

lemma A_even (c r y : ℝ) : A c r |y| = A c r y := by rw [A,A,z_even]

lemma z_strict {r U : ℝ} (hr : 0<r) (hU : U≤π) :
    StrictMonoOn (Z r) (Icc 0 U) := by
  intro a ha b hb hab
  have H := strictAntiOn_cos ⟨ha.1,ha.2.trans hU⟩ ⟨hb.1,hb.2.trans hU⟩ hab
  unfold Z
  linarith only [mul_lt_mul_of_pos_left H hr]

lemma z_bounded {c r U : ℝ} (hr : 0<r) (hrc : r≤1+c) (hU : U≤π)
    (hzU : Z r U≤c) {x : ℝ} (hx : x∈Icc 0 U) : |Z r x|≤c := by
  have hmono := (z_strict hr hU).monotoneOn
  apply abs_le.mpr
  constructor
  · have H := hmono ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1
    have hZ0 : Z r 0=1-r := by simp [Z]
    rw [hZ0] at H
    linarith only [H,hrc]
  · exact (hmono hx ⟨hx.1.trans hx.2,le_rfl⟩ hx.2).trans hzU

theorem arc_strict {c r U : ℝ} (hc : 0<c) (hr : 0<r)
    (hrc : r≤1+c) (hT : |r^2-1-c^2|≤2*c)
    (hU : U≤π) (hzU : Z r U≤c) :
    StrictConcaveOn ℝ (Icc 0 U) (A c r) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
  · unfold A Z
    fun_prop
  · rw [interior_Icc]
    intro x hx
    have hm := z_strict hr hU
    have hL := hm (show (0:ℝ)∈Icc 0 U from ⟨le_rfl,hx.1.le.trans hx.2.le⟩)
      (Ioo_subset_Icc_self hx) hx.1
    have hR := hm (Ioo_subset_Icc_self hx) ⟨hx.1.le.trans hx.2.le,le_rfl⟩ hx.2
    have hZ0 : Z r 0=1-r := by simp [Z]
    rw [hZ0] at hL
    have H : |Z r x|<c := abs_lt.mpr ⟨by linarith only [hL,hrc],hR.trans_le hzU⟩
    exact deriv₂_neg c r x hc hT H

theorem arc_anti {c r U : ℝ} (hc : 0<c) (hr : 0<r) (hrc : r≤1+c)
    (hU : U≤π) (hzU : Z r U≤c) : StrictAntiOn (A c r) (Icc 0 U) := by
  intro a ha b hb hn
  unfold A
  have inside (x : ℝ) (hx : x∈Icc 0 U) : Z r x/c ∈ Icc (-1) 1 := by
    have h := z_bounded hr hrc hU hzU hx
    change -1 ≤ Z r x/c ∧ Z r x/c ≤ 1
    rwa [← abs_le, abs_div, abs_of_pos hc, div_le_one hc]
  exact strictAntiOn_arccos (inside a ha) (inside b hb) (div_lt_div_of_pos_right
    (z_strict hr hU ha hb hn) hc)

theorem arc_midpoint {c r U x y : ℝ} (hc : 0<c) (hr : 0<r)
    (hrc : r≤1+c) (hT : |r^2-1-c^2|≤2*c) (hU : U≤π) (hzU : Z r U≤c)
    (hx : |x|≤U) (hy : |y|≤U) (hxy : x≠y) :
    (A c r x + A c r y)/2 < A c r ((x+y)/2) := by
  have hX : |x|∈Icc 0 U := ⟨abs_nonneg _,hx⟩
  have hY : |y|∈Icc 0 U := ⟨abs_nonneg _,hy⟩
  have hM : (|x|+|y|)/2∈Icc 0 U := ⟨by positivity,by linarith⟩
  have hT2 : |(x+y)/2| ≤ (|x|+|y|)/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have hM' : |(x+y)/2|∈Icc 0 U := ⟨abs_nonneg _,hT2.trans hM.2⟩
  have han := arc_anti hc hr hrc hU hzU
  by_cases he : |x|=|y|
  · have hs : x+y=0 := by
      rcases abs_eq_abs.mp he with h | h
      · exact (hxy h).elim
      · linarith only [h]
    have hp : 0 < |x| := by
      apply abs_pos.mpr
      intro h
      exact hxy (by linarith only [hs,h])
    have hz : (0:ℝ)∈Icc 0 U := ⟨le_rfl,hp.le.trans hx⟩
    have hlt := han hz hX hp
    rw [A_even] at hlt
    have hEQ : A c r x=A c r y := by rw [← A_even c r x, ← A_even c r y,he]
    rw [hs,zero_div]
    linarith only [hlt,hEQ]
  · have hh := (arc_strict hc hr hrc hT hU hzU).2 hX hY he
      (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
    simp only [smul_eq_mul,A_even] at hh
    rw [show (1/2:ℝ)*|x|+(1/2)*|y|=(|x|+|y|)/2 by ring] at hh
    have hle := han.antitoneOn hM' hM hT2
    rw [A_even] at hle
    linarith only [hh,hle]

end PolygonArcBound

open Real Set
namespace PolygonGrid

/-- A real phase has an integer translate in one full turn. -/
theorem phase_lift (x : ℝ) :
    ∃ l : ℤ, x+2*π*(l:ℝ)∈Ico (-π) π := by
  let z := (x+π)/(2*π)
  refine ⟨-⌊z⌋, ?_⟩
  have h₁ := Int.floor_le z
  have h₂ := Int.lt_floor_add_one z
  have hπ : 0<2*π := by positivity
  have hmul₁ := mul_le_mul_of_nonneg_left h₁ hπ.le
  have hmul₂ := mul_lt_mul_of_pos_left h₂ hπ
  have hz : 2*π*z=x+π := by dsimp [z]; field_simp
  rw [hz] at hmul₁ hmul₂
  constructor <;> push_cast <;> nlinarith only [hmul₁,hmul₂]

/-- The samples on each side of zero have total absolute distance h. -/
theorem samples_straddle (θ h : ℝ) (hh : 0<h) :
    ∃ k : ℤ, let u := θ-h*(k:ℝ); let v := h*((k+1:ℤ):ℝ)-θ
      0≤u ∧ 0≤v ∧ u+v=h := by
  refine ⟨⌊θ/h⌋, ?_⟩
  have le := Int.floor_le (θ/h)
  have lt' := Int.lt_floor_add_one (θ/h)
  have A := (le_div_iff₀ hh).mp le
  have B := (div_lt_iff₀ hh).mp lt'
  dsimp
  push_cast
  constructor
  · nlinarith only [A]
  constructor
  · nlinarith only [B]
  · ring

/-- The chord triangle inequality used after translating to the
anti-center. A purely trigonometric proof avoids complex coercions. -/
theorem chord (x y : ℝ) : |sin ((x-y)/2)|≤|cos (x/2)|+|cos (y/2)| := by
  rw [show (x-y)/2=x/2-y/2 by ring, sin_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,add_comm (|cos (x/2)|)]
  apply add_le_add
  · exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  · exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

lemma cosine_half (x : ℝ) : 1+cos x = 2*cos (x/2)^2 := by
  have H := cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at H
  linarith only [H]

lemma sine_half (x : ℝ) : 1-cos x = 2*sin (x/2)^2 := by
  linarith only [cosine_half x,sin_sq_add_cos_sq (x/2)]

lemma half_mul (c r x : ℝ) (hr : 0 < r) :
    ((r-1-c)/(2*r)+(c/r)*|cos (x/2)|^2)*(2*r) =
      r-1-c+c*(1+cos x) := by
  rw [sq_abs,cosine_half]
  field_simp

lemma half_ineq (c r x y : ℝ) (hr : 0 < r)
    (h : c*cos x+r*cos y ≤ 1) :
    (r-1-c)/(2*r)+(c/r)*|cos (x/2)|^2 ≤ sin (y/2)^2 := by
  apply (mul_le_mul_iff_left₀ (show 0 < 2*r by positivity)).mp
  rw [half_mul c r x hr]
  nlinarith only [h, congrArg (fun z:ℝ=>r*z) (sine_half y)]

lemma half_eq (c r x y : ℝ) (hr : 0 < r)
    (h : c*cos x+r*cos y=1) :
    (r-1-c)/(2*r)+(c/r)*|cos (x/2)|^2=sin (y/2)^2 := by
  apply (mul_right_cancel₀ (show (2*r)≠0 by positivity))
  rw [half_mul c r x hr]
  nlinarith only [h,congrArg (fun z:ℝ=>r*z) (sine_half y)]

end PolygonGrid

open Real Set
namespace PolygonMidpoint
open PolygonArcBound

lemma midpoint_cos {x y : ℝ} (hx : |x|  ≤  π/2) (hy : |y|  ≤  π/2) :
    (cos x+cos y)/2  ≤  cos ((x+y)/2) := by
  have HH := strictConcaveOn_cos_Icc.concaveOn.2
    (show x∈Icc (-(π/2)) (π/2) from abs_le.mp hx)
    (show y∈Icc (-(π/2)) (π/2) from abs_le.mp hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at HH
  rw [show (1/2:ℝ)*x+(1/2)*y=(x+y)/2 by ring] at HH
  linarith only [HH]

lemma midpoint_cos_strict {x y : ℝ} (hx : |x|  ≤  π/2) (hy : |y|  ≤  π/2) (hne : x ≠ y) :
    (cos x+cos y)/2 < cos ((x+y)/2) := by
  have HH := strictConcaveOn_cos_Icc.2
    (show x∈Icc (-(π/2)) (π/2) from abs_le.mp hx)
    (show y∈Icc (-(π/2)) (π/2) from abs_le.mp hy) hne
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  simp only [smul_eq_mul] at HH
  rw [show (1/2:ℝ)*x+(1/2)*y=(x+y)/2 by ring] at HH
  linarith only [HH]

lemma abs_avg {x y U : ℝ} (hx : |x|  ≤  U) (hy : |y|  ≤  U) :
    |(x+y)/2|  ≤  U := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_add_le x y,hx,hy]

/-- Every angular midpoint of two distinct contacts lies strictly outside
the feasible region in the small-radius branch. -/
theorem above (c r x₁ x₂ y₁ y₂ : ℝ)
    (hc : 0  ≤  c) (hc2 : c  ≤  2) (hr : 0 < r) (hrc : r  ≤  1+c)
    (hX₁ : |x₁|  ≤  π) (hX₂ : |x₂|  ≤  π)
    (hY₁ : |y₁|  ≤  π/2) (hY₂ : |y₂|  ≤  π/2) (hYne : y₁≠y₂)
    (hg₁ : c*cos x₁+r*cos y₁=1) (hg₂ : c*cos x₂+r*cos y₂=1) :
    1 < c*cos ((x₁+x₂)/2)+r*cos ((y₁+y₂)/2) := by
  have hY := midpoint_cos_strict hY₁ hY₂ hYne
  have hY' := mul_lt_mul_of_pos_left hY hr
  by_cases hc0 : c=0
  · rw [hc0,zero_mul,zero_add] at hg₁ hg₂ ⊢
    linarith only [hY',hg₁,hg₂]
  have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  by_cases hr1 : r  ≤  1
  · have inner (x y : ℝ) (hX : |x|  ≤  π) (hh : c*cos x+r*cos y=1) :
      |x|  ≤  π/2 := by
      have hcos : 0  ≤  cos x := by
        by_contra hn
        nlinarith only [hh, mul_lt_mul_of_pos_left (lt_of_not_ge hn) hc',
          mul_le_mul_of_nonneg_left (cos_le_one y) hr.le,hr1]
      have hn : cos (π/2)  ≤  cos |x| := by rwa [cos_pi_div_two,cos_abs]
      exact (strictAntiOn_cos.le_iff_ge
        (show π/2∈Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩)
        (show |x|∈Icc 0 π from ⟨abs_nonneg _,hX⟩)).mp hn
    have hX' := mul_le_mul_of_nonneg_left (midpoint_cos (inner x₁ y₁ hX₁ hg₁)
      (inner x₂ y₂ hX₂ hg₂)) hc
    linarith only [hX',hY',hg₁,hg₂]
  · have hr1' : 1 < r := lt_of_not_ge hr1
    have hT : |r^2-1-c^2|  ≤  2*c := by
      apply abs_le.mpr
      constructor
      · nlinarith only [mul_nonneg (show 0 ≤ r+1-c by linarith only [hr1',hc2])
          (show 0 ≤ r-1+c by linarith only [hr1',hc])]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hrc) (by positivity : 0 ≤ 1+c+r)]
    let U := max |y₁| |y₂|
    have hU : U  ≤  π := (max_le hY₁ hY₂).trans (by linarith [pi_pos])
    have hZ (x y : ℝ) (hh : c*cos x+r*cos y=1) :
        Z r y  ≤  c := by unfold Z; nlinarith only [hh,mul_le_mul_of_nonneg_left (cos_le_one x) hc]
    have hZU : Z r U ≤ c := by
      dsimp [U]
      rcases le_total |y₁| |y₂| with H | H
      · rw [max_eq_right H,z_even]; exact hZ x₂ y₂ hg₂
      · rw [max_eq_left H,z_even]; exact hZ x₁ y₁ hg₁
    have hmid := arc_midpoint hc' hr hrc hT hU hZU (le_max_left _ _) (le_max_right _ _) hYne
    have q (x y : ℝ) (hh : c*cos x+r*cos y=1) (hp : |x| ≤ π) : A c r y=|x| := by
      have eq : Z r y/c=cos |x| := by rw [cos_abs]; apply (div_eq_iff hc0).mpr; unfold Z; linarith only [hh]
      unfold A
      rw [eq,arccos_cos (abs_nonneg _) hp]
    rw [q x₁ y₁ hg₁ hX₁,q x₂ y₂ hg₂ hX₂] at hmid
    have hAh : |(x₁+x₂)/2| < A c r ((y₁+y₂)/2) := by
      apply lt_of_le_of_lt _ hmid
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    have hC := strictAntiOn_cos
      (show |(x₁+x₂)/2|∈Icc 0 π from ⟨abs_nonneg _,abs_avg hX₁ hX₂⟩)
      (show A c r ((y₁+y₂)/2)∈Icc 0 π from ⟨arccos_nonneg _,arccos_le_pi _⟩) hAh
    have hS : |Z r ((y₁+y₂)/2)| ≤ c := by
      rw [← z_even r ((y₁+y₂)/2)]
      apply z_bounded hr hrc hU hZU
      exact ⟨abs_nonneg _,abs_avg (le_max_left _ _) (le_max_right _ _)⟩
    have hin : |Z r ((y₁+y₂)/2)/c| ≤ 1 := by rw [abs_div,abs_of_pos hc']; exact (div_le_one hc').mpr hS
    unfold A at hC
    rw [cos_arccos (abs_le.mp hin).1 (abs_le.mp hin).2,cos_abs] at hC
    have H := (div_lt_iff₀ hc').mp hC
    unfold Z at H
    linarith only [H]

end PolygonMidpoint

namespace PolygonParity

def cls (z : ℤ) : Fin 2 := ⟨(z % 2).toNat, by omega⟩

lemma even_sum_of_cls {z w : ℤ} (h : cls z = cls w) :
    2 * ((z+w)/2) = z+w := by
  have H := congrArg Fin.val h
  change (z % 2).toNat = (w % 2).toNat at H
  omega

/-- Among five points of a rank-two integer lattice, two have an integral midpoint. -/
theorem midpoint_of_five (p : Fin 5 → ℤ × ℤ) :
    ∃ i j : Fin 5, i ≠ j ∧
      2 * (((p i).1+(p j).1)/2) = (p i).1+(p j).1 ∧
      2 * (((p i).2+(p j).2)/2) = (p i).2+(p j).2 := by
  let f : Fin 5 → Fin 2 × Fin 2 := fun i => (cls (p i).1,cls (p i).2)
  have hn : ¬ Function.Injective f := by
    intro hi
    have hc := Fintype.card_le_of_injective f hi
    simpa using hc
  obtain ⟨i,j,h,hn⟩ := Function.not_injective_iff.mp hn
  exact ⟨i,j,hn,even_sum_of_cls (congrArg Prod.fst h),
    even_sum_of_cls (congrArg Prod.snd h)⟩

theorem affine_midpoint (u v : ℤ) (d b : ℝ)
    (h : 2*((u+v)/2) = u+v) :
    d * (((u+v)/2 : ℤ) : ℝ) + b =
      ((d*(u:ℝ)+b)+(d*(v:ℝ)+b))/2 := by
  have h' : (2:ℝ)*(((u+v)/2 : ℤ) : ℝ) = (u:ℝ)+(v:ℝ) := by exact_mod_cast h
  nlinarith only [h', congrArg (fun z : ℝ => d*z) h']

/-- If every pair of contact points has an inadmissible midpoint, at most
four contacts fit in an affine image of a rank-two lattice. -/
theorem no_five_affine_midpoints
    (p : Fin 5 → ℤ × ℤ)
    (X Y : ℤ × ℤ → ℝ)
    (hX : ∀ a b, 2 * ((a.1+b.1)/2) = a.1+b.1 →
      2 * ((a.2+b.2)/2) = a.2+b.2 →
        X (((a.1+b.1)/2),((a.2+b.2)/2)) = (X a+X b)/2)
    (hY : ∀ a b, 2 * ((a.1+b.1)/2) = a.1+b.1 →
      2 * ((a.2+b.2)/2) = a.2+b.2 →
        Y (((a.1+b.1)/2),((a.2+b.2)/2)) = (Y a+Y b)/2)
    (hb : ∀ i j : Fin 5, i ≠ j → ∀ w : ℤ × ℤ,
        X w = (X (p i)+X (p j))/2 →
        Y w = (Y (p i)+Y (p j))/2 → False) : False := by
  obtain ⟨i,j,h,h1,h2⟩ := midpoint_of_five p
  apply hb i j h (((p i).1+(p j).1)/2,((p i).2+(p j).2)/2)
  · exact hX (p i) (p j) h1 h2
  · exact hY (p i) (p j) h1 h2

end PolygonParity


open Real Set
namespace PolygonAngular

noncomputable def y (n m θ : ℝ) (k : ℤ) := (2*π/(m*n))*(k:ℝ)-θ
noncomputable def x (n a γ : ℝ) (k : ℤ) := 2*π*a/n*(k:ℝ)-γ

theorem no_five
    (n m a c r γ θ : ℝ)
    (hn : 3  ≤  n) (hm : 3  ≤  m) (ha : 1  ≤  |a|) (haa : 2*|a|  ≤  n-1)
    (hc : 0  ≤  c) (hc2 : c  ≤  2) (hr : 0 < r)
    (feas : ∀ k : ℤ, |y n m θ k|  ≤  π/m →
        c*cos (x n a γ k)+r*cos (y n m θ k)  ≤  1)
    (k : Fin 5 → ℤ) (hk : StrictMono k)
    (hY : ∀ i, |y n m θ (k i)| < π/m)
    (hE : ∀ i, c*cos (x n a γ (k i))+r*cos (y n m θ (k i)) = 1) :
    False := by
  have m0 : 0 < m := by linarith
  have n0 : 0 < n := by linarith
  by_cases hrc : r  ≤  1+c
  · have lifts : ∀ i : Fin 5, ∃ l : ℤ, x n a γ (k i)+2*π*(l:ℝ)∈Ico (-π) π :=
      fun i => PolygonGrid.phase_lift _
    choose l hl using lifts
    let X := fun p : ℤ × ℤ => x n a γ p.1+2*π*(p.2:ℝ)
    let Y := fun p : ℤ × ℤ => y n m θ p.1
    let p := fun i => (k i,l i)
    apply PolygonParity.no_five_affine_midpoints p X Y
    · intro u v h₁ h₂
      have h₁' : (2:ℝ)*(((u.1+v.1)/2 : ℤ):ℝ) = (u.1:ℝ)+(v.1:ℝ) := by exact_mod_cast h₁
      have h₂' : (2:ℝ)*(((u.2+v.2)/2 : ℤ):ℝ) = (u.2:ℝ)+(v.2:ℝ) := by exact_mod_cast h₂
      dsimp [X,x]
      linear_combination (π*a/n)*h₁'+π*h₂'
    · intro u v h₁ _
      dsimp [Y,y]
      exact PolygonParity.affine_midpoint u.1 v.1 _ _ h₁
    intro i j hij w heX heY
    have absX (t : Fin 5) : |X (p t)|  ≤  π := abs_le.mpr ⟨(hl t).1,(hl t).2.le⟩
    have Yi (t : Fin 5) : |Y (p t)|  ≤  π/m := (hY t).le
    have hiEq (t : Fin 5) : c*cos (X (p t))+r*cos (Y (p t))=1 := by
      dsimp [X,Y,p]
      rw [show x n a γ (k t)+2*π*(l t:ℝ) = x n a γ (k t)+(l t:ℝ)*(2*π) by ring,
        cos_add_int_mul_two_pi]
      exact hE t
    have yne : Y (p i) ≠ Y (p j) := by
      intro he
      apply hij
      apply hk.injective
      have heq : (k i:ℝ)=(k j:ℝ) := by
        apply mul_left_cancel₀ (show 2*π/(m*n) ≠ 0 by positivity)
        dsimp [p,Y,y] at he
        linarith only [he]
      exact_mod_cast heq
    have hM : π/m  ≤  π/2 := by
      apply (div_le_iff₀ m0).mpr
      nlinarith only [mul_nonneg pi_pos.le (show 0  ≤  m-2 by linarith)]
    have h := PolygonMidpoint.above c r _ _ _ _ hc hc2 hr hrc (absX i) (absX j)
      ((Yi i).trans hM) ((Yi j).trans hM) yne (hiEq i) (hiEq j)
    rw [← heX,← heY] at h
    have hW : |Y w|  ≤  π/m := by rw [heY]; exact PolygonMidpoint.abs_avg (Yi i) (Yi j)
    suffices H : c*cos (X w)+r*cos (Y w)  ≤  1 by linarith only [H,h]
    dsimp [X,Y] at hW ⊢
    rw [show x n a γ w.1+2*π*(w.2:ℝ) = x n a γ w.1+(w.2:ℝ)*(2*π) by ring,
      cos_add_int_mul_two_pi]
    exact feas w.1 hW
  · let h := 2*π/(m*n)
    have hh : 0 < h := by dsimp [h]; positivity
    obtain ⟨i,hi⟩ := PolygonGrid.samples_straddle θ h hh
    dsimp at hi
    rcases hi with ⟨hu,hv,huv⟩
    let u := θ-h*(i:ℝ)
    let v := h*((i+1:ℤ):ℝ)-θ
    have hys₀ : y n m θ i = -u := by dsimp [y,h,u]; ring
    have hys₁ : y n m θ (i+1)=v := rfl
    have hh' : h  ≤  π/m := by
      dsimp [h]
      apply (div_le_iff₀ (mul_pos m0 n0)).mpr
      have H : π/m*(m*n)=π*n := by field_simp
      rw [H]
      nlinarith only [mul_nonneg pi_pos.le (show 0  ≤  n-2 by linarith)]
    have hy₀ : |y n m θ i|  ≤  π/m := by
      rw [hys₀,abs_neg,abs_of_nonneg hu]
      exact (show u  ≤  h by linarith only [hv,huv]).trans hh'
    have hy₁ : |y n m θ (i+1)|  ≤  π/m := by
      rw [hys₁,abs_of_nonneg hv]
      exact (show v  ≤  h by linarith only [hu,huv]).trans hh'
    let X₀ := x n a γ i
    let X₁ := x n a γ (i+1)
    let C := c/r
    let μ := (r-1-c)/(2*r)
    have hC : 0  ≤  C := by dsimp [C]; positivity
    have hμ : 0  ≤  μ := by dsimp [μ]; exact div_nonneg (by linarith only [lt_of_not_ge hrc]) (by positivity)
    have h₀ := PolygonGrid.half_ineq c r X₀ (y n m θ i) hr (feas i hy₀)
    have h₁ := PolygonGrid.half_ineq c r X₁ (y n m θ (i+1)) hr (feas (i+1) hy₁)
    rw [hys₀,neg_div,sin_neg,neg_sq] at h₀
    rw [hys₁] at h₁
    have ch := PolygonGrid.chord X₁ X₀
    have hphase : (X₁-X₀)/2=π*a/n := by dsimp [X₁,X₀,x]; push_cast; ring
    rw [hphase] at ch
    have hap : π*|a|/n ∈ Icc 0 π := by
      constructor
      · positivity
      · apply (div_le_iff₀ n0).mpr
        nlinarith only [mul_nonneg pi_pos.le (show 0  ≤  n-|a| by linarith)]
    have hSin : |sin (π*a/n)| = sin (π*|a|/n) := by
      by_cases H : 0  ≤  a
      · rw [abs_of_nonneg H,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by simpa [abs_of_nonneg H] using hap.2))]
      · have H' : a < 0 := lt_of_not_ge H
        have Eq : π*a/n= -(π*|a|/n) := by rw [abs_of_neg H']; ring
        nth_rw 1 [Eq]
        rw [sin_neg,abs_neg,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hap.1 hap.2)]
    rw [hSin] at ch
    have hsmall (t : Fin 5) : |y n m θ (k t)| < π/(m*|a|) := by
      have hB := PolygonGrid.half_eq c r (x n a γ (k t)) (y n m θ (k t)) hr (hE t)
      have hyc : sin (y n m θ (k t)/2)^2  ≤  μ+C := by
        have hcs : |cos (x n a γ (k t)/2)|^2  ≤  1 := by
          have H := abs_cos_le_one (x n a γ (k t)/2)
          nlinarith only [mul_nonneg (sub_nonneg.mpr H) (show 0  ≤  1+|cos (x n a γ (k t)/2)| by positivity)]
        change μ+C*|cos (x n a γ (k t)/2)|^2 = _ at hB
        nlinarith only [hB,mul_le_mul_of_nonneg_left hcs hC]
      exact PolygonLargeRadius.compressed n m |a| C μ u v _ _ _ hn hm ha haa hC hμ
        hu hv huv (abs_nonneg _) (abs_nonneg _) (by simpa [add_comm] using ch) h₀ h₁ (hY t).le hyc
    let p := fun t : Fin 5 => 2*π/n*(k t:ℝ)
    let L := m*θ-π/|a|
    let U := m*θ+π/|a|
    have haf : 0 < |a| := by linarith
    have hp (t : Fin 5) : p t/m-θ=y n m θ (k t) := by dsimp [p,y]; ring
    have hIn (t : Fin 5) : p t∈Ioo L U := by
      have H := abs_lt.mp (hsmall t)
      have He : m*(π/(m*|a|))=π/|a| := by field_simp
      have hf : m*(p t/m-θ)=p t-m*θ := by field_simp
      rw [← hp t] at H
      have K1 := mul_lt_mul_of_pos_left H.1 m0
      have K2 := mul_lt_mul_of_pos_left H.2 m0
      dsimp [L,U]
      rw [hf,He] at K2
      rw [mul_neg,He,hf] at K1
      exact ⟨by linarith only [K1],by linarith only [K2]⟩
    have hw : U-L  ≤  2*π := by
      dsimp [L,U]
      have H : π/|a| ≤ π := by
        apply (div_le_iff₀ haf).mpr
        nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr ha)]
      linarith only [H]
    have hpw : |a| *(U-L)  ≤  2*π := by
      dsimp [L,U]
      rw [show (m*θ+π/|a|-(m*θ-π/|a|))=2*π/|a| by ring]
      field_simp <;> norm_num
    have pmono : StrictMono p := by
      intro j k' hj
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hk hj) (by positivity)
    let X := c*cos γ
    let Y := if 0  ≤  a then c*sin γ else -(c*sin γ)
    have hroot (t : Fin 5) : PolygonTrigCore.f |a| m X Y r θ (p t)=0 := by
      have hPx : x n a γ (k t)=a*p t-γ := by dsimp [x,p]; ring
      have H := hE t
      rw [hPx,cos_sub,← hp t] at H
      unfold PolygonTrigCore.f
      by_cases S : 0  ≤  a
      · simp only [X,Y,S,if_true,abs_of_nonneg S]
        linarith only [H]
      · have SA : |a| = -a := abs_of_neg (lt_of_not_ge S)
        simp only [X,Y,S,if_false,SA,neg_mul,cos_neg,sin_neg]
        linarith only [H]
    exact PolygonAnalytic.no_five_one_period |a| m X Y r θ L U haf hm hw hpw
      (p 0) (p 1) (p 2) (p 3) (p 4) (hIn 0).1 (hIn 4).2
      (pmono (by decide : (0:Fin 5)<1)) (pmono (by decide : (1:Fin 5)<2))
      (pmono (by decide : (2:Fin 5)<3)) (pmono (by decide : (3:Fin 5)<4))
      (hroot 0) (hroot 1) (hroot 2) (hroot 3) (hroot 4)

end PolygonAngular

open Set
open scoped BigOperators
namespace PolygonSupportHull

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear bound on the generating set extends to its convex hull. -/
theorem bound (S : Set E) (ℓ : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hb : ∀ x∈S, ℓ x  ≤  b) : ∀ x∈convexHull ℝ S, ℓ x  ≤  b := by
  intro x hx
  obtain ⟨ι, _, w,z,hw₀,hw₁,hz,hx⟩ := mem_convexHull_iff_exists_fintype.mp hx
  rw [←hx,map_sum]
  simp only [map_smul,smul_eq_mul]
  calc
    ∑ i,w i * ℓ (z i)  ≤  ∑ i,w i * b :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb _ (hz i)) (hw₀ i)
    _ = b := by rw [← Finset.sum_mul,hw₁,one_mul]

/-- The exposed face of a convex hull is generated by exactly the
generators attaining the exposed value. -/
theorem exposed (S : Set E) (ℓ : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hb : ∀ x∈S, ℓ x  ≤  b) {q : E}
    (hq : q∈convexHull ℝ S) (h : ℓ q=b) :
    q∈convexHull ℝ {x | x∈S ∧ ℓ x=b} := by
  classical
  obtain ⟨ι, _, w,z,hw₀,hw₁,hz,hx⟩ := mem_convexHull_iff_exists_fintype.mp hq
  have hsum : ∑ i, w i * (b-ℓ (z i))=0 := by
    have he : ℓ (∑ i, w i • z i)=b := by rw [hx,h]
    rw [map_sum] at he
    simp only [map_smul,smul_eq_mul] at he
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hw₁,one_mul,he,sub_self]
  have hnon : ∀ i, 0  ≤  w i * (b-ℓ (z i)) :=
    fun i => mul_nonneg (hw₀ i) (sub_nonneg.mpr (hb _ (hz i)))
  have hface : ∀ i, w i≠0 → ℓ (z i)=b := by
    intro i hi
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnon i)).mp hsum i (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hi)).symm
  have ex : ∃ i, w i≠0 := by
    by_contra hn
    push_neg at hn
    simp [hn] at hw₁
  obtain ⟨i,hi⟩ := ex
  let z' := fun j => if w j=0 then z i else z j
  have hz' (j) : z' j ∈ {x | x∈S ∧ ℓ x=b} := by
    by_cases hj : w j=0
    · simpa [z',hj] using And.intro (hz i) (hface i hi)
    · simpa [z',hj] using And.intro (hz j) (hface j hj)
  have hzEq (j) : w j • z' j = w j • z j := by
    by_cases hh : w j=0 <;> simp [z',hh]
  apply mem_convexHull_of_exists_fintype w z' hw₀ hw₁ hz'
  simpa only [hzEq] using hx

theorem exposed_pair (S : Set E) (ℓ : E →ₗ[ℝ] ℝ) (b : ℝ) (a d : E)
    (hb : ∀ x∈S, ℓ x  ≤  b)
    (hEq : ∀ x∈S, ℓ x=b → x=a ∨ x=d)
    {q : E} (hq : q∈convexHull ℝ S) (h : ℓ q=b) :
    q∈segment ℝ a d := by
  rw [←convexHull_pair]
  apply convexHull_mono _ (exposed S ℓ b hb hq h)
  rintro x ⟨hs,hb'⟩
  simpa using hEq x hs hb'

/-- On a segment whose endpoints obey the bound, an exposed interior point
forces both endpoints to be exposed. -/
theorem contact_endpoints (ℓ : E →ₗ[ℝ] ℝ) (b : ℝ) {p q z : E}
    (hp : ℓ p  ≤  b) (hq : ℓ q  ≤  b) (hz : z∈segment ℝ p q) (he : ℓ z=b) :
    z=p ∨ z=q ∨ (ℓ p=b ∧ ℓ q=b) := by
  rcases hz with ⟨a,d,ha,hd,had,hz⟩
  by_cases ha0 : a=0
  · right; left
    have hd1 : d=1 := by linarith only [had,ha0]
    simpa [ha0,hd1] using hz.symm
  by_cases hd0 : d=0
  · left
    have ha1 : a=1 := by linarith only [had,hd0]
    simpa [ha1,hd0] using hz.symm
  right; right
  have he' := congrArg ℓ hz
  simp only [map_add,map_smul,smul_eq_mul,he] at he'
  have hA : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hD : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  constructor <;> by_contra hne
  · have hh := lt_of_le_of_ne hp hne
    nlinarith only [he',had,mul_lt_mul_of_pos_left hh hA,mul_le_mul_of_nonneg_left hq hd,
      congrArg (fun t:ℝ=>t*b) had]
  · have hh := lt_of_le_of_ne hq hne
    nlinarith only [he',had,mul_lt_mul_of_pos_left hh hD,mul_le_mul_of_nonneg_left hp ha,
      congrArg (fun t:ℝ=>t*b) had]

end PolygonSupportHull

open Real Set
namespace PolygonGeometry

noncomputable def support (α : ℝ) : ℂ →ₗ[ℝ] ℝ :=
  cos α • Complex.reCLM.toLinearMap + sin α • Complex.imCLM.toLinearMap

noncomputable def ray (α : ℝ) : ℂ := Complex.exp ((α:ℂ)*Complex.I)

lemma ray_re (α : ℝ) : (ray α).re=cos α := by
  exact Complex.exp_ofReal_mul_I_re α

lemma ray_im (α : ℝ) : (ray α).im=sin α := by
  exact Complex.exp_ofReal_mul_I_im α

lemma support_apply (α : ℝ) (z : ℂ) :
    support α z = cos α*z.re+sin α*z.im := rfl

lemma support_ray (α t : ℝ) : support α (ray t)=cos (α-t) := by
  rw [support_apply,ray_re,ray_im,cos_sub]

lemma support_arg (α : ℝ) (z : ℂ) : support α z = ‖z‖*cos (α-z.arg) := by
  rw [support_apply,cos_sub,mul_add,←mul_assoc,←mul_assoc,mul_comm ‖z‖ (cos α),
    mul_comm ‖z‖ (sin α),mul_assoc,mul_assoc,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]

theorem ray_shift (x : ℝ) (k : ℤ) : ray (x+(k:ℝ)*(2*π))=ray x := by
  apply Complex.ext
  · simp [ray_re, cos_add_int_mul_two_pi]
  · simp [ray_im, sin_add_int_mul_two_pi]

/-- Short integer representative of a modular inverse. -/
theorem inverse_center (n m : ℕ) (hn : 3  ≤  n) (hcop : Nat.Coprime n m) :
    ∃ a b : ℤ, (m:ℤ)*a+(n:ℤ)*b=1 ∧ 1  ≤  |a| ∧ 2*|a|  ≤  (n:ℤ)-1 := by
  have hn' : (3:ℤ)  ≤  n := by exact_mod_cast hn
  have hn0 : (0:ℤ)<n := by omega
  let a₀ := Nat.gcdB n m
  let b₀ := Nat.gcdA n m
  let A := a₀ % (n:ℤ)
  let q := a₀ / (n:ℤ)
  let B := b₀+(m:ℤ)*q
  have hbez : (m:ℤ)*a₀+(n:ℤ)*b₀=1 := by
    have H := Nat.gcd_eq_gcd_ab n m
    rw [hcop.gcd_eq_one] at H
    simpa [a₀,b₀,add_comm] using H.symm
  have ha₀ : A+(n:ℤ)*q=a₀ := Int.emod_add_mul_ediv _ _
  have hAB : (m:ℤ)*A+(n:ℤ)*B=1 := by
    dsimp [B]
    linear_combination hbez+(m:ℤ)*ha₀
  have hA0 : 0  ≤  A := Int.emod_nonneg _ (ne_of_gt hn0)
  have hAN : A < (n:ℤ) := Int.emod_lt_of_pos _ hn0
  have hne : A≠0 := by
    intro H
    rw [H,mul_zero,zero_add] at hAB
    have hd : (n:ℤ) ∣ 1 := ⟨B,hAB.symm⟩
    have HH := Int.eq_one_of_dvd_one hn0.le hd
    omega
  have hMid : 2*A≠(n:ℤ) := by
    intro H
    rw [←H] at hAB
    have HD : A ∣ 1 := ⟨(m:ℤ)+2*B,by linear_combination -hAB⟩
    have HH := Int.eq_one_of_dvd_one hA0 HD
    omega
  by_cases h : 2*A  ≤  (n:ℤ)-1
  · refine ⟨A,B,hAB,?_,?_⟩ <;> rw [abs_of_nonneg hA0] <;> omega
  · refine ⟨A-(n:ℤ),B+(m:ℤ),?_,?_,?_⟩
    · linear_combination hAB
    · rw [abs_of_neg (by omega : A-(n:ℤ)<0)]; omega
    · rw [abs_of_neg (by omega : A-(n:ℤ)<0)]; omega

/-- Find the closest integer, with either tie allowed. -/
theorem nearest (t : ℝ) : ∃ j : ℤ, |t-(j:ℝ)|  ≤  1/2 := by
  refine ⟨⌊t+1/2⌋,?_⟩
  have h₁ := Int.floor_le (t+1/2)
  have h₂ := Int.lt_floor_add_one (t+1/2)
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

/-- Half spacing means the chosen integer is the unique closest unless
it is exactly a tie. -/
theorem closer_integer (t : ℝ) (a b : ℤ) (h : |t-(a:ℝ)|  ≤  1/2) :
    |t-(a:ℝ)|  ≤  |t-(b:ℝ)| := by
  by_cases hh : a=b
  · simp [hh]
  have h1 : (1:ℝ)  ≤  |(a:ℝ)-(b:ℝ)| := by
    rw [← Int.cast_sub,←Int.cast_abs]
    exact_mod_cast (show (1:ℤ)  ≤  |a-b| from by have H := abs_pos.mpr (sub_ne_zero.mpr hh); omega)
  have hx : |(a:ℝ)-(b:ℝ)|  ≤  |t-(a:ℝ)|+|t-(b:ℝ)| := by
    rw [show (a:ℝ)-(b:ℝ) = ((a:ℝ)-t)+(t-(b:ℝ)) by ring]
    simpa [abs_sub_comm] using abs_add_le ((a:ℝ)-t) (t-(b:ℝ))
  linarith only [h1,hx,h]


/-- Among the half-step angular differences, the extremal cosine comes
precisely from the two adjacent vertices. -/
theorem halfstep (n : ℕ) (hn : 0 < n) (d : ℤ) :
    cos (2*π/(n:ℝ)*((d:ℝ)+1/2))  ≤  cos (π/n) ∧
    (cos (2*π/(n:ℝ)*((d:ℝ)+1/2))=cos (π/n) →
      ∃ l : ℤ, d+(n:ℤ)*l=0 ∨ d+(n:ℤ)*l=-1) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let θ := 2*π/(n:ℝ)*((d:ℝ)+1/2)
  obtain ⟨l,hl⟩ := PolygonGrid.phase_lift θ
  let b := d+(n:ℤ)*l
  have hh : θ+2*π*(l:ℝ)=2*π/(n:ℝ)*((b:ℝ)+1/2) := by
    dsimp [θ,b]
    push_cast
    field_simp <;> ring
  have J : |θ+2*π*(l:ℝ)|  ≤  π := abs_le.mpr ⟨hl.1,hl.2.le⟩
  have hAbs : (1:ℝ)/2  ≤  |(b:ℝ)+1/2| := by
    by_cases hb : 0  ≤  b
    · have H : (0:ℝ) ≤ b := by exact_mod_cast hb
      rw [abs_of_nonneg (by linarith only [H])]
      linarith only [H]
    · have H : (b:ℝ) ≤  -1 := by exact_mod_cast (show b ≤ -1 by omega)
      rw [abs_of_nonpos (by linarith only [H])]
      linarith only [H]
  have ht : π/n  ≤  |θ+2*π*(l:ℝ)| := by
    rw [hh,abs_mul,abs_of_pos (show 0 < 2*π/(n:ℝ) by positivity)]
    have H := mul_le_mul_of_nonneg_left hAbs (show 0  ≤  2*π/(n:ℝ) by positivity)
    have hh0 : 2*π/(n:ℝ)*(1/2)=π/n := by ring
    rw [hh0] at H
    exact H
  have he : cos |θ+2*π*(l:ℝ)| = cos θ := by
    rw [cos_abs,show θ+2*π*(l:ℝ)=θ+(l:ℝ)*(2*π) by ring,cos_add_int_mul_two_pi]
  have ha : (π/(n:ℝ))∈Icc 0 π := ⟨by positivity, ht.trans J⟩
  have hb : |θ+2*π*(l:ℝ)|∈Icc 0 π := ⟨abs_nonneg _,J⟩
  refine ⟨by rw [← he]; exact strictAntiOn_cos.antitoneOn ha hb ht,?_⟩
  intro eqC
  have hE : |θ+2*π*(l:ℝ)| = π/n := strictAntiOn_cos.injOn hb ha (he.trans eqC)
  rw [hh,abs_mul,abs_of_pos (show 0 < 2*π/(n:ℝ) by positivity)] at hE
  have hB : |(b:ℝ)+1/2| = 1/2 := by
    apply mul_left_cancel₀ (show 2*π/(n:ℝ)≠0 by positivity)
    rw [hE]
    ring
  refine ⟨l,?_⟩
  change b=0 ∨ b=-1
  rcases abs_eq_abs.mp (by simpa using hB : |(b:ℝ)+1/2|=|(1:ℝ)/2|) with H | H
  · left; exact_mod_cast (by linarith only [H] : (b:ℝ)=0)
  · right; exact_mod_cast (by linarith only [H] : (b:ℝ)= -1)

end PolygonGeometry

namespace PolygonOuter
open Real Set
open OMA.S_mo_447594 PolygonGeometry

noncomputable def angle (θ : ℝ) (n j : ℕ) := θ+2*π/(n:ℝ)*((j:ℝ)+1/2)
noncomputable def cap (c : ℂ) (r θ : ℝ) (n j : ℕ) :=
  support (angle θ n j) c+r*cos (π/n)

lemma vertex_as_ray (c : ℂ) (r θ : ℝ) (n i : ℕ) :
    vertex c r θ n i=c+(r:ℂ)*ray (θ+2*π*(i:ℝ)/(n:ℝ)) := rfl

lemma vertex_shift_int (c : ℂ) (r θ : ℝ) (n i j : ℕ) (hn : 0 < n)
    (l : ℤ) (h : (i:ℤ)=(j:ℤ)+(n:ℤ)*l) :
    vertex c r θ n i=vertex c r θ n j := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have H : (i:ℝ)=(j:ℝ)+(n:ℝ)*(l:ℝ) := by exact_mod_cast h
  have hh : θ+2*π*(i:ℝ)/n=(θ+2*π*(j:ℝ)/n)+(l:ℝ)*(2*π) := by rw [H]; field_simp <;> ring
  rw [vertex_as_ray,vertex_as_ray,hh,ray_shift]

lemma support_vertex (c : ℂ) (r θ α : ℝ) (n i : ℕ) :
    support α (vertex c r θ n i) =
      support α c+r*cos (α-(θ+2*π*(i:ℝ)/(n:ℝ))) := by
  rw [vertex_as_ray,map_add]
  change support α c + support α (r • ray (θ+2*π*(i:ℝ)/(n:ℝ))) = _
  rw [map_smul,smul_eq_mul,support_ray]

lemma vertex_bound (c : ℂ) (r θ : ℝ) (n j i : ℕ) (hn : 0 < n) (hr : 0 ≤ r) :
    support (angle θ n j) (vertex c r θ n i) ≤ cap c r θ n j := by
  have hh : angle θ n j-(θ+2*π*(i:ℝ)/(n:ℝ)) =
      2*π/(n:ℝ)*((((j:ℤ)-(i:ℤ)):ℝ)+1/2) := by unfold angle; push_cast; ring
  rw [support_vertex,hh,cap]
  have h := (halfstep n hn ((j:ℤ)-(i:ℤ))).1
  simp only [Int.cast_sub] at h
  exact add_le_add_right (mul_le_mul_of_nonneg_left h hr) _

lemma vertex_exposed (c : ℂ) (r θ : ℝ) (n j i : ℕ) (hn : 0 < n) (hr : 0 < r)
    (he : support (angle θ n j) (vertex c r θ n i)=cap c r θ n j) :
    vertex c r θ n i=vertex c r θ n j ∨ vertex c r θ n i=vertex c r θ n (j+1) := by
  have hh : angle θ n j-(θ+2*π*(i:ℝ)/(n:ℝ)) =
      2*π/(n:ℝ)*((((j:ℤ)-(i:ℤ)):ℝ)+1/2) := by unfold angle; push_cast; ring
  rw [support_vertex,hh,cap] at he
  have he' := mul_left_cancel₀ hr.ne' (add_left_cancel he)
  have H := (halfstep n hn ((j:ℤ)-(i:ℤ))).2
  simp only [Int.cast_sub] at H
  obtain ⟨l,h | h⟩ := H he'
  · exact Or.inl (vertex_shift_int c r θ n i j hn l (by linarith only [h]))
  · exact Or.inr (vertex_shift_int c r θ n i (j+1) hn l (by push_cast; linarith only [h]))

lemma region_bound (c : ℂ) (r θ : ℝ) (n j : ℕ) (hn : 0 < n) (hr : 0 ≤ r)
    {z : ℂ} (hz : z∈region c r θ n) :
    support (angle θ n j) z ≤ cap c r θ n j := by
  apply PolygonSupportHull.bound _ _ _ _ z hz
  rintro u ⟨i,hi,rfl⟩
  exact vertex_bound c r θ n j i hn hr

lemma region_exposed (c : ℂ) (r θ : ℝ) (n j : ℕ) (hn : 0 < n) (hr : 0 < r)
    {z : ℂ} (hz : z∈region c r θ n)
    (he : support (angle θ n j) z=cap c r θ n j) :
    z∈side c r θ n j := by
  apply PolygonSupportHull.exposed_pair _ _ _ _ _ _ _ hz he
  · rintro u ⟨i,hi,rfl⟩
    exact vertex_bound c r θ n j i hn hr.le
  · rintro u ⟨i,hi,rfl⟩
    exact vertex_exposed c r θ n j i hn hr

lemma side_exposed (c : ℂ) (r θ : ℝ) (n j : ℕ) (hn : 0 < n)
    {z : ℂ} (hz : z∈side c r θ n j) :
    support (angle θ n j) z=cap c r θ n j := by
  have hj : support (angle θ n j) (vertex c r θ n j)=cap c r θ n j := by
    rw [support_vertex,cap]
    congr 2
    unfold angle
    ring
  have hk : support (angle θ n j) (vertex c r θ n (j+1))=cap c r θ n j := by
    rw [support_vertex,cap]
    congr 2
    rw [←cos_neg (π/(n:ℝ))]
    congr 1
    unfold angle
    push_cast
    ring
  rcases hz with ⟨a,b,ha,hb,hab,rfl⟩
  simp only [map_add,map_smul,smul_eq_mul,hj,hk]
  rw [←add_mul,hab,one_mul]

end PolygonOuter

open Real Set
namespace PolygonNearest

/-- Closest-vertex bound and the equality characterization after wrapping
the tested index by a whole turn. -/
theorem orient (n : ℕ) (hn : 1  ≤  n) (t : ℝ) (i j : ℤ)
    (hi : |t-(i:ℝ)|  ≤  1/2) :
    cos (2*π/(n:ℝ)*(t-(j:ℝ)))  ≤  cos (2*π/(n:ℝ)*(t-(i:ℝ))) ∧
    (cos (2*π/(n:ℝ)*(t-(j:ℝ))) = cos (2*π/(n:ℝ)*(t-(i:ℝ))) →
      ∃ l : ℤ, |t-((j+(n:ℤ)*l:ℤ):ℝ)|=|t-(i:ℝ)|) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
  let h := 2*π/(n:ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨l,hl⟩ := PolygonGrid.phase_lift (h*(t-(j:ℝ)))
  let J := j-(n:ℤ)*l
  have he : h*(t-(J:ℝ))=h*(t-(j:ℝ))+2*π*(l:ℝ) := by
    dsimp [J,h]
    push_cast
    field_simp <;> ring
  have A : |h*(t-(J:ℝ))| ≤ π := by rw [he]; exact abs_le.mpr ⟨hl.1,hl.2.le⟩
  have H := PolygonGeometry.closer_integer t i J hi
  have B : |h*(t-(i:ℝ))| ≤ |h*(t-(J:ℝ))| := by
    rw [abs_mul,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left H hh.le
  have hC : cos |h*(t-(J:ℝ))|=cos (h*(t-(j:ℝ))) := by
    rw [cos_abs,he,mul_comm (2*π) (l:ℝ),cos_add_int_mul_two_pi]
  have hI : |h*(t-(i:ℝ))|∈Icc 0 π := ⟨abs_nonneg _,B.trans A⟩
  have hJ : |h*(t-(J:ℝ))|∈Icc 0 π := ⟨abs_nonneg _,A⟩
  change cos (h*(t-(j:ℝ)))  ≤  cos (h*(t-(i:ℝ))) ∧ _
  refine ⟨?_,?_⟩
  · rw [← hC,← cos_abs (h*(t-(i:ℝ)))]
    exact strictAntiOn_cos.antitoneOn hI hJ B
  · intro heq
    change cos (h*(t-(j:ℝ))) = cos (h*(t-(i:ℝ))) at heq
    have H := strictAntiOn_cos.injOn hJ hI (by rw [hC,cos_abs,heq])
    rw [abs_mul,abs_mul,abs_of_pos hh] at H
    have H' := mul_left_cancel₀ hh.ne' H
    refine ⟨-l,?_⟩
    simpa [J,sub_eq_add_neg] using H'

lemma tie (t : ℝ) (i : ℤ) (h : |t-(i:ℝ)|=1/2) :
    ∃ j : ℤ, (j=i+1 ∨ j+1=i) ∧ |t-(j:ℝ)|=1/2 := by
  rcases abs_eq_abs.mp (by simpa using h : |t-(i:ℝ)|=|(1:ℝ)/2|) with h₁ | h₂
  · refine ⟨i+1,Or.inl rfl,?_⟩
    push_cast
    rw [show t-((i:ℝ)+1)= -(1/2) by linarith only [h₁],abs_neg]
    norm_num
  · refine ⟨i-1,Or.inr (by omega),?_⟩
    push_cast
    rw [show t-((i:ℝ)-1)=(1/2) by linarith only [h₂]]
    norm_num

end PolygonNearest

open Real Set
namespace PolygonLifts
open OMA.S_mo_447594 PolygonGeometry PolygonOuter

noncomputable def vertexZ (c : ℂ) (r θ : ℝ) (n : ℕ) (i : ℤ) : ℂ :=
  c+(r:ℂ)*ray (θ+2*π*(i:ℝ)/(n:ℝ))

lemma vertexZ_nat (c : ℂ) (r θ : ℝ) (n i : ℕ) :
    vertexZ c r θ n i=vertex c r θ n i := rfl

lemma vertexZ_period (c : ℂ) (r θ : ℝ) (n : ℕ) (hn : 0 < n) (i q : ℤ) :
    vertexZ c r θ n (i+(n:ℤ)*q)=vertexZ c r θ n i := by
  have H : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold vertexZ
  push_cast
  rw [show θ+2*π*((i:ℝ)+(n:ℝ)*(q:ℝ))/(n:ℝ)=
    θ+2*π*(i:ℝ)/(n:ℝ)+(q:ℝ)*(2*π) by field_simp <;> ring,ray_shift]

lemma vertexZ_pair (c : ℂ) (r θ : ℝ) (n : ℕ) (hn : 0 < n) (i : ℤ) :
    ∃ j : ℕ, j < n ∧ vertexZ c r θ n i=vertex c r θ n j ∧
      vertexZ c r θ n (i+1)=vertex c r θ n (j+1) := by
  let q := i/(n:ℤ)
  let j := (i%(n:ℤ)).toNat
  have hn' : (0:ℤ)<n := by exact_mod_cast hn
  have hj : (j:ℤ)=i%(n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  have hjn : j < n := by
    have H := Int.emod_lt_of_pos i hn'
    rw [←hj] at H
    exact_mod_cast H
  have h : (j:ℤ)+(n:ℤ)*q=i := by
    rw [hj]
    exact Int.emod_add_mul_ediv _ _
  refine ⟨j,hjn,?_,?_⟩
  · rw [←h,vertexZ_period c r θ n hn]
    exact vertexZ_nat c r θ n j
  · have he : i+1=(((j+1:ℕ):ℤ)+(n:ℤ)*q) := by push_cast; linarith only [h]
    rw [he,vertexZ_period c r θ n hn]
    exact vertexZ_nat c r θ n (j+1)

lemma vertexZ_in (c : ℂ) (r θ : ℝ) (n : ℕ) (hn : 0 < n) (i : ℤ) :
    vertexZ c r θ n i∈region c r θ n := by
  obtain ⟨j,hj,h,_⟩ := vertexZ_pair c r θ n hn i
  rw [h]
  apply subset_convexHull ℝ
  exact ⟨j,Finset.mem_range.mpr hj,rfl⟩

lemma support_vertexZ (c : ℂ) (r θ α : ℝ) (n : ℕ) (i : ℤ) :
    support α (vertexZ c r θ n i)=
      support α c+r*cos (α-(θ+2*π*(i:ℝ)/(n:ℝ))) := by
  rw [vertexZ,map_add]
  change support α c + support α (r • ray (θ+2*π*(i:ℝ)/(n:ℝ))) = _
  rw [map_smul,smul_eq_mul,support_ray]

noncomputable def angleZ (θ : ℝ) (n : ℕ) (i : ℤ) :=
  θ+2*π/(n:ℝ)*((i:ℝ)+1/2)

lemma support_shift (α : ℝ) (q : ℤ) :
    support (α+(q:ℝ)*(2*π))=support α := by
  rw [support, support,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

lemma angleZ_period (θ : ℝ) (n : ℕ) (hn : 0 < n) (i q : ℤ) :
    angleZ θ n (i+(n:ℤ)*q)=angleZ θ n i+(q:ℝ)*(2*π) := by
  unfold angleZ
  push_cast
  have H : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp <;> ring

lemma region_angleZ (c : ℂ) (r θ : ℝ) (n : ℕ) (hn : 0 < n) (hr : 0  ≤  r)
    (i : ℤ) {z : ℂ} (hz : z∈region c r θ n) :
    support (angleZ θ n i) z  ≤  support (angleZ θ n i) c+r*cos (π/n) := by
  let q := i/(n:ℤ)
  let j := (i%(n:ℤ)).toNat
  have hn' : (0:ℤ)<n := by exact_mod_cast hn
  have hj : (j:ℤ)=i%(n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  have h : (j:ℤ)+(n:ℤ)*q=i := by rw [hj]; exact Int.emod_add_mul_ediv _ _
  rw [←h,angleZ_period θ n hn,support_shift]
  exact region_bound c r θ n j hn hr hz

end PolygonLifts

open Real Set
namespace PolygonNormalize
open OMA.S_mo_447594 PolygonGeometry PolygonOuter PolygonLifts

noncomputable def d (n : ℕ) (r : ℝ) := r*cos (π/n)
noncomputable def base (n : ℕ) (θ : ℝ) := θ+π/n

lemma dpos (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) : 0 < d n r := by
  unfold d
  apply mul_pos hr
  have H : (3:ℝ) ≤ n := by exact_mod_cast hn
  have H0 : (0:ℝ) < n := by linarith
  apply cos_pos_of_mem_Ioo
  have Q : 0 < π/(n:ℝ) := by positivity
  refine ⟨(by linarith only [pi_pos] : - (π/2) < 0).trans Q,?_⟩
  apply (div_lt_iff₀ H0).mpr
  nlinarith only [mul_pos pi_pos (show 0 < (n:ℝ)-2 by linarith)]

lemma angleZ_base (θ : ℝ) (n : ℕ) (j : ℤ) :
    angleZ θ n j=base n θ+2*π*(j:ℝ)/(n:ℝ) := by unfold angleZ base; ring

lemma angle_relation (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (a b k : ℤ) (hs : (m:ℤ)*a+(n:ℤ)*b=1) (θ₁ θ₂ : ℝ) :
    angleZ θ₁ n (a*k)-(θ₂+2*π*((-b*k:ℤ):ℝ)/(m:ℝ)) =
      PolygonAngular.y n m (θ₂-base n θ₁) k := by
  have H : (m:ℝ)*(a:ℝ)+(n:ℝ)*(b:ℝ)=1 := by exact_mod_cast hs
  have Hn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have Hm : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  rw [angleZ_base]
  unfold PolygonAngular.y
  push_cast
  field_simp
  linear_combination 2*π*(k:ℝ)*H

/-- Every integer sample satisfies the angular feasibility inequality
because its test vertex is in the inner polygon. -/
theorem feasible (n m : ℕ) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (c₁ c₂ : ℂ) (r₁ r₂ θ₁ θ₂ : ℝ) (hr₁ : 0 < r₁)
    (hSub : region c₂ r₂ θ₂ m ⊆ region c₁ r₁ θ₁ n)
    (a b : ℤ) (hs : (m:ℤ)*a+(n:ℤ)*b=1) (k : ℤ) :
    (‖c₂-c₁‖/d n r₁)*cos (PolygonAngular.x n a ((c₂-c₁).arg-base n θ₁) k) +
      (r₂/d n r₁)*cos (PolygonAngular.y n m (θ₂-base n θ₁) k) ≤ 1 := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have hd := dpos n hn r₁ hr₁
  let α := angleZ θ₁ n (a*k)
  have hv := hSub (vertexZ_in c₂ r₂ θ₂ m hm0 (-b*k))
  have hb := region_angleZ c₁ r₁ θ₁ n hn0 hr₁.le (a*k) hv
  rw [support_vertexZ] at hb
  have hX : α-(c₂-c₁).arg = PolygonAngular.x n a ((c₂-c₁).arg-base n θ₁) k := by
    dsimp [α]; rw [angleZ_base]; unfold PolygonAngular.x; push_cast; ring
  have hY := angle_relation n m hn0 hm0 a b k hs θ₁ θ₂
  change support α c₂+r₂*cos (α-(θ₂+2*π*((-b*k:ℤ):ℝ)/(m:ℝ))) ≤ support α c₁+d n r₁ at hb
  rw [show α-(θ₂+2*π*((-b*k:ℤ):ℝ)/(m:ℝ)) = _ from hY] at hb
  have hS : support α c₂-support α c₁=‖c₂-c₁‖*cos (PolygonAngular.x n a ((c₂-c₁).arg-base n θ₁) k) := by
    rw [←map_sub,support_arg,hX]
  have hU : ‖c₂-c₁‖*cos (PolygonAngular.x n a ((c₂-c₁).arg-base n θ₁) k)
      +r₂*cos (PolygonAngular.y n m (θ₂-base n θ₁) k) ≤ d n r₁ := by linarith only [hb,hS]
  have H := (div_le_one hd).mpr hU
  exact (by
    simpa only [add_div,mul_div_right_comm] using H)

end PolygonNormalize

open Real Set
namespace PolygonInner
open OMA.S_mo_447594 PolygonGeometry PolygonOuter PolygonLifts

noncomputable def step (n : ℕ) : ℝ := 2*π/(n:ℝ)
noncomputable def idx (n : ℕ) (θ α : ℝ) : ℝ := (α-θ)/step n

set_option maxHeartbeats 800000 in
lemma step_pos (n : ℕ) (hn : 0 < n) : 0 < step n := by
  have H : (0:ℝ) < n := by exact_mod_cast hn
  unfold step
  positivity

set_option maxHeartbeats 800000 in
lemma diff_id (n : ℕ) (hn : 0 < n) (θ α : ℝ) (j : ℤ) :
    α-(θ+2*π*(j:ℝ)/(n:ℝ)) = step n*(idx n θ α-(j:ℝ)) := by
  unfold idx
  have H := step_pos n hn
  have h : step n*((α-θ)/step n-(j:ℝ)) = α-θ-step n*(j:ℝ) := by field_simp
  rw [h]
  unfold step
  ring

set_option maxHeartbeats 800000 in
lemma closest_bound (n : ℕ) (hn : 0 < n) (θ α : ℝ) (j : ℤ)
    (hh : |idx n θ α-(j:ℝ)|  ≤  1/2) :
    |α-(θ+2*π*(j:ℝ)/(n:ℝ))|  ≤  π/n := by
  rw [diff_id n hn, abs_mul,abs_of_pos (step_pos n hn)]
  have H := mul_le_mul_of_nonneg_left hh (step_pos n hn).le
  have he : step n*(1/2)=π/n := by unfold step; ring
  rwa [he] at H

set_option maxHeartbeats 800000 in
lemma closer_equal (t : ℝ) (u v : ℤ) (h : |t-(u:ℝ)| < 1/2)
    (he : |t-(u:ℝ)|=|t-(v:ℝ)|) : u=v := by
  by_contra hn
  have H : (1:ℝ)  ≤  |(u:ℝ)-(v:ℝ)| := by
    rw [← Int.cast_sub,←Int.cast_abs]
    have hp : (0:ℤ) < |u-v| := abs_pos.mpr (sub_ne_zero.mpr hn)
    exact_mod_cast (show (1:ℤ) ≤ |u-v| by omega)
  have hh : |(u:ℝ)-(v:ℝ)|  ≤  |t-(u:ℝ)|+|t-(v:ℝ)| := by
    rw [show (u:ℝ)-(v:ℝ)=((u:ℝ)-t)+(t-(v:ℝ)) by ring]
    simpa [abs_sub_comm] using abs_add_le ((u:ℝ)-t) (t-(v:ℝ))
  linarith only [H,hh,h,he]

set_option maxHeartbeats 800000 in
lemma upper_vertex (n : ℕ) (hn : 0 < n) (c : ℂ) (r θ α : ℝ) (hr : 0  ≤  r)
    (i j : ℤ) (hh : |idx n θ α-(i:ℝ)|  ≤  1/2) :
    support α (vertexZ c r θ n j)  ≤  support α (vertexZ c r θ n i) := by
  rw [support_vertexZ,support_vertexZ,diff_id n hn θ α j,diff_id n hn θ α i]
  have H := (PolygonNearest.orient n (by omega) (idx n θ α) i j hh).1
  exact add_le_add_right (mul_le_mul_of_nonneg_left H hr) _

set_option maxHeartbeats 800000 in
lemma exposed_vertex_unique (n : ℕ) (hn : 0 < n) (c : ℂ) (r θ α : ℝ) (hr : 0 < r)
    (i j : ℤ) (hh : |idx n θ α-(i:ℝ)| < 1/2)
    (he : support α (vertexZ c r θ n j)=support α (vertexZ c r θ n i)) :
    vertexZ c r θ n j=vertexZ c r θ n i := by
  rw [support_vertexZ,support_vertexZ,diff_id n hn θ α j,diff_id n hn θ α i] at he
  have H := mul_left_cancel₀ hr.ne' (add_left_cancel he)
  obtain ⟨l,hl⟩ := (PolygonNearest.orient n (by omega) (idx n θ α) i j hh.le).2 H
  have hEq := closer_equal (idx n θ α) i (j+(n:ℤ)*l) hh hl.symm
  rw [hEq,vertexZ_period c r θ n hn]

set_option maxHeartbeats 800000 in
lemma exposed_vertex_tie (n : ℕ) (hn : 0 < n) (c : ℂ) (r θ α : ℝ)
    (i j : ℤ) (hi : |idx n θ α-(i:ℝ)|=1/2) (hj : |idx n θ α-(j:ℝ)|=1/2) :
    support α (vertexZ c r θ n j)=support α (vertexZ c r θ n i) := by
  rw [support_vertexZ,support_vertexZ,diff_id n hn θ α j,diff_id n hn θ α i]
  congr 2
  rw [←cos_abs (step n*(idx n θ α-(j:ℝ))),←cos_abs (step n*(idx n θ α-(i:ℝ)))]
  rw [abs_mul,abs_mul,hi,hj]

set_option maxHeartbeats 800000 in
lemma vertexZ_adjacent_ne (n : ℕ) (hn : 3  ≤  n) (c : ℂ) (r θ : ℝ) (hr : 0 < r) (i : ℤ) :
    vertexZ c r θ n i ≠ vertexZ c r θ n (i+1) := by
  intro eq
  unfold vertexZ at eq
  have rz : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have ee := mul_left_cancel₀ rz (add_left_cancel eq)
  let u := θ+2*π*(i:ℝ)/(n:ℝ)
  let v := θ+2*π*((i+1:ℤ):ℝ)/(n:ℝ)
  let L := (u+v-2*π)/2
  let U := L+2*π
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hD : v-u=2*π/(n:ℝ) := by dsimp [u,v]; push_cast; ring
  have hD0 : 0 < v-u := by rw [hD]; positivity
  have hDP : v-u < 2*π := by
    rw [hD]
    apply (div_lt_iff₀ hn0).mpr
    nlinarith only [mul_pos pi_pos (show 0 < (n:ℝ)-1 by linarith)]
  have hu : u∈Ioo L U := by dsimp [L,U]; exact ⟨by linarith only [hDP],by linarith only [hD0,pi_pos]⟩
  have hv : v∈Ioo L U := by dsimp [L,U]; exact ⟨by linarith only [hD0,pi_pos],by linarith only [hDP]⟩
  have hpair : (cos (1*u),sin (1*u))=(cos (1*v),sin (1*v)) := by
    rw [one_mul,one_mul]
    exact Prod.ext (by simpa only [ray_re] using congrArg Complex.re ee)
      (by simpa only [ray_im] using congrArg Complex.im ee)
  have he := PolygonTrigCore.pair_injective (a:=1) (by norm_num)
    (by dsimp [U]; linarith) hu hv hpair
  linarith only [he,hD0]

set_option maxHeartbeats 800000 in
lemma side_in (n : ℕ) (hn : 0 < n) (c : ℂ) (r θ : ℝ) (j : ℕ) :
    side c r θ n j ⊆ region c r θ n := by
  have h1 : vertex c r θ n j∈region c r θ n := by simpa only [vertexZ_nat] using vertexZ_in c r θ n hn (j:ℤ)
  have h2 : vertex c r θ n (j+1)∈region c r θ n := by simpa only [vertexZ_nat] using vertexZ_in c r θ n hn ((j+1:ℕ):ℤ)
  exact (convex_convexHull ℝ _).segment_subset h1 h2

set_option maxHeartbeats 800000 in
lemma boundary_in (n : ℕ) (hn : 0 < n) (c : ℂ) (r θ : ℝ) :
    boundaryPoly c r θ n ⊆ region c r θ n := by
  intro z hz
  simp only [boundaryPoly,mem_iUnion] at hz
  obtain ⟨j,_,h⟩ := hz
  exact side_in n hn c r θ j h

end PolygonInner

open Set Real
namespace PolygonContact
open OMA.S_mo_447594 PolygonGeometry PolygonOuter PolygonLifts PolygonInner PolygonNormalize

def ContactOn (n m : ℕ) (c₁ c₂ : ℂ) (r₁ r₂ θ₁ θ₂ : ℝ) (j : ℕ) : Set ℂ :=
  side c₁ r₁ θ₁ n j ∩ boundaryPoly c₂ r₂ θ₂ m

/-- The closest inner vertex is the unique contact on a given outer side.
A half-step tie instead exhibits an excluded overlapping edge. -/
theorem describe (n m : ℕ) (hn : 3 ≤ n) (hm : 3 ≤ m) (c₁ c₂ : ℂ)
    (r₁ r₂ θ₁ θ₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hSub : region c₂ r₂ θ₂ m ⊆ region c₁ r₁ θ₁ n)
    (hNo : ∀ i∈Finset.range n, ∀ j∈Finset.range m,
      (side c₁ r₁ θ₁ n i ∩ side c₂ r₂ θ₂ m j).Subsingleton)
    (j : ℕ) (hj : j < n)
    (h : (ContactOn n m c₁ c₂ r₁ r₂ θ₁ θ₂ j).Nonempty) :
    ∃ i : ℤ, |idx m θ₂ (angle θ₁ n j)-(i:ℝ)| < 1/2 ∧
      support (angle θ₁ n j) (vertexZ c₂ r₂ θ₂ m i)=cap c₁ r₁ θ₁ n j ∧
      ∀ z∈ContactOn n m c₁ c₂ r₁ r₂ θ₁ θ₂ j, z=vertexZ c₂ r₂ θ₂ m i := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  let α := angle θ₁ n j
  let t := idx m θ₂ α
  let B := cap c₁ r₁ θ₁ n j
  obtain ⟨i,hi⟩ := nearest t
  let p := vertexZ c₂ r₂ θ₂ m i
  have hMax : ∀ z∈region c₂ r₂ θ₂ m, support α z ≤ support α p := by
    apply PolygonSupportHull.bound _ _ _ _
    rintro _ ⟨i',hi',rfl⟩
    change support α (vertex c₂ r₂ θ₂ m i') ≤ support α p
    rw [←vertexZ_nat]
    exact upper_vertex m hm0 c₂ r₂ θ₂ α hr₂.le i i' hi
  have hp : support α p = B := by
    refine le_antisymm (region_bound c₁ r₁ θ₁ n j hn0 hr₁.le (hSub (vertexZ_in c₂ r₂ θ₂ m hm0 i))) ?_
    obtain ⟨z,hz,hzi⟩ := h
    have hZ := side_exposed c₁ r₁ θ₁ n j hn0 hz
    have H := hMax z (boundary_in m hm0 c₂ r₂ θ₂ hzi)
    change support α z=B at hZ
    rwa [hZ] at H
  have noTwo (u : ℤ)
      (hu : support α (vertexZ c₂ r₂ θ₂ m u)=B)
      (hv : support α (vertexZ c₂ r₂ θ₂ m (u+1))=B) : False := by
    obtain ⟨v,hvR,huEq,hvEq⟩ := vertexZ_pair c₂ r₂ θ₂ m hm0 u
    have ha := region_exposed c₁ r₁ θ₁ n j hn0 hr₁
      (hSub (vertexZ_in c₂ r₂ θ₂ m hm0 u)) hu
    have hb := region_exposed c₁ r₁ θ₁ n j hn0 hr₁
      (hSub (vertexZ_in c₂ r₂ θ₂ m hm0 (u+1))) hv
    have hC := hNo j (Finset.mem_range.mpr hj) v (Finset.mem_range.mpr hvR)
    apply vertexZ_adjacent_ne m hm c₂ r₂ θ₂ hr₂ u
    exact hC ⟨ha,huEq ▸ left_mem_segment ℝ _ _⟩ ⟨hb,hvEq ▸ right_mem_segment ℝ _ _⟩
  have hstrict : |t-(i:ℝ)| < 1/2 := by
    apply lt_of_le_of_ne hi
    intro he
    obtain ⟨i',hAdj,hTie⟩ := PolygonNearest.tie t i he
    have H := exposed_vertex_tie m hm0 c₂ r₂ θ₂ α i i' he hTie
    have hi' : support α (vertexZ c₂ r₂ θ₂ m i')=B := H.trans hp
    rcases hAdj with h | h
    · exact noTwo i hp (h ▸ hi')
    · exact noTwo i' hi' (h.symm ▸ hp)
  refine ⟨i,hstrict,hp,?_⟩
  intro z hz
  have hcap := side_exposed c₁ r₁ θ₁ n j hn0 hz.1
  have hreg := boundary_in m hm0 c₂ r₂ θ₂ hz.2
  have He := hcap.trans hp.symm
  have hs := PolygonSupportHull.exposed _ (support α) (support α p)
    (fun x hx => hMax x (subset_convexHull ℝ _ hx)) hreg He
  change z ∈ ({p} : Set ℂ)
  rw [←convexHull_singleton (𝕜 := ℝ) p]
  apply convexHull_mono _ hs
  rintro x ⟨⟨i',hi',rfl⟩,he'⟩
  change vertex c₂ r₂ θ₂ m i'=p
  rw [←vertexZ_nat]
  exact exposed_vertex_unique m hm0 c₂ r₂ θ₂ α hr₂ i i' hstrict he'

end PolygonContact

open Real Set
namespace PolygonCenter
open OMA.S_mo_447594 PolygonGeometry PolygonOuter PolygonLifts PolygonInner PolygonNormalize

/-- The normalized translation is at most two. Pick the outer normal closest
to the center direction and an inner vertex facing that normal. -/
theorem bound (n m : ℕ) (hn : 3 ≤ n) (hm : 3 ≤ m) (c₁ c₂ : ℂ)
    (r₁ r₂ θ₁ θ₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hSub : region c₂ r₂ θ₂ m ⊆ region c₁ r₁ θ₁ n) :
    ‖c₂-c₁‖/d n r₁ ≤ 2 := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hnR0 : (0:ℝ) < n := by linarith
  have hmR0 : (0:ℝ) < m := by linarith
  let γ := (c₂-c₁).arg
  obtain ⟨j,hj⟩ := nearest (idx n (base n θ₁) γ)
  let α := angleZ θ₁ n j
  have hα : |α-γ| ≤ π/n := by
    rw [abs_sub_comm]
    rw [show α=base n θ₁+2*π*(j:ℝ)/(n:ℝ) from angleZ_base θ₁ n j]
    exact closest_bound n hn0 (base n θ₁) γ j hj
  have hnP : π/(n:ℝ) ≤ π/3 := by
    apply (div_le_iff₀ hnR0).mpr
    nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hnR)]
  have hmP : π/(m:ℝ) ≤ π/3 := by
    apply (div_le_iff₀ hmR0).mpr
    nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hmR)]
  have hπ3 : π/3 ≤ π := by linarith [pi_pos]
  have cα : (1:ℝ)/2 ≤ cos (α-γ) := by
    have H := strictAntiOn_cos.antitoneOn
      (show |α-γ|∈Icc 0 π from ⟨abs_nonneg _,hα.trans (hnP.trans hπ3)⟩)
      (show π/3∈Icc 0 π from ⟨by positivity,hπ3⟩) (hα.trans hnP)
    rwa [cos_abs,cos_pi_div_three] at H
  obtain ⟨i,hi⟩ := nearest (idx m θ₂ α)
  have HI := closest_bound m hm0 θ₂ α i hi
  have hα₂ : 0 ≤ cos (α-(θ₂+2*π*(i:ℝ)/(m:ℝ))) := by
    have H := strictAntiOn_cos.antitoneOn
      (show |α-(θ₂+2*π*(i:ℝ)/(m:ℝ))|∈Icc 0 π from
        ⟨abs_nonneg _,HI.trans (hmP.trans hπ3)⟩)
      (show π/2∈Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩)
      (HI.trans (hmP.trans (by linarith [pi_pos])))
    rwa [cos_abs,cos_pi_div_two] at H
  have H := region_angleZ c₁ r₁ θ₁ n hn0 hr₁.le j (hSub (vertexZ_in c₂ r₂ θ₂ m hm0 i))
  change support α (vertexZ c₂ r₂ θ₂ m i) ≤ support α c₁+d n r₁ at H
  rw [support_vertexZ] at H
  have H0 := mul_nonneg hr₂.le hα₂
  have hs : support α c₂-support α c₁ ≤ d n r₁ := by linarith only [H,H0]
  rw [←map_sub,support_arg] at hs
  have hs2 := mul_le_mul_of_nonneg_left cα (norm_nonneg (c₂-c₁))
  apply (div_le_iff₀ (dpos n hn r₁ hr₁)).mpr
  exact (by change ‖c₂-c₁‖ * cos (α-γ) ≤ d n r₁ at hs; linarith only [hs,hs2])

end PolygonCenter

open Real Set
namespace PolygonSamples
open OMA.S_mo_447594 PolygonGeometry PolygonOuter PolygonLifts PolygonInner PolygonNormalize

def sample (n m j : ℕ) (i : ℤ) : ℤ := (m:ℤ)*(j:ℤ)-(n:ℤ)*i

lemma sample_y (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (j : ℕ) (i : ℤ)
    (θ₁ θ₂ : ℝ) :
    PolygonAngular.y n m (θ₂-base n θ₁) (sample n m j i) =
      angle θ₁ n j-(θ₂+2*π*(i:ℝ)/(m:ℝ)) := by
  have Hn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have Hm : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  unfold PolygonAngular.y sample angle base
  push_cast
  field_simp <;> ring

lemma sample_x (n m : ℕ) (hn : 0 < n) (a b : ℤ) (hs : (m:ℤ)*a+(n:ℤ)*b=1)
    (j : ℕ) (i : ℤ) (θ₁ γ : ℝ) :
    cos (PolygonAngular.x n a (γ-base n θ₁) (sample n m j i))=
      cos (angle θ₁ n j-γ) := by
  have Hn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  let q := b*(j:ℤ)+a*i
  have H : (j:ℤ)-a*sample n m j i=(n:ℤ)*q := by
    unfold sample q
    linear_combination -(j:ℤ)*hs
  have HR : (j:ℝ)-(a:ℝ)*(sample n m j i:ℝ)=(n:ℝ)*(q:ℝ) := by exact_mod_cast H
  have hh : angle θ₁ n j-γ =
      PolygonAngular.x n a (γ-base n θ₁) (sample n m j i)+(q:ℝ)*(2*π) := by
    unfold angle PolygonAngular.x base
    field_simp
    linear_combination 2*π*HR
  rw [hh,cos_add_int_mul_two_pi]

theorem normalized_contact (n m : ℕ) (hn : 3  ≤  n) (hm : 3  ≤  m)
    (c₁ c₂ : ℂ) (r₁ r₂ θ₁ θ₂ : ℝ) (hr₁ : 0 < r₁)
    (a b : ℤ) (hs : (m:ℤ)*a+(n:ℤ)*b=1) (j : ℕ) (i : ℤ)
    (hnear : |idx m θ₂ (angle θ₁ n j)-(i:ℝ)| < 1/2)
    (he : support (angle θ₁ n j) (vertexZ c₂ r₂ θ₂ m i)=cap c₁ r₁ θ₁ n j) :
    |PolygonAngular.y n m (θ₂-base n θ₁) (sample n m j i)| < π/m ∧
      (‖c₂-c₁‖/d n r₁)*cos (PolygonAngular.x n a ((c₂-c₁).arg-base n θ₁) (sample n m j i)) +
      (r₂/d n r₁)*cos (PolygonAngular.y n m (θ₂-base n θ₁) (sample n m j i)) = 1 := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  let α := angle θ₁ n j
  have hy := sample_y n m hn0 hm0 j i θ₁ θ₂
  have hx := sample_x n m hn0 a b hs j i θ₁ (c₂-c₁).arg
  refine ⟨?_,?_⟩
  · rw [hy,diff_id m hm0,abs_mul,abs_of_pos (step_pos m hm0)]
    have K := mul_lt_mul_of_pos_left hnear (step_pos m hm0)
    have hH : step m*(1/2)=π/m := by unfold step; ring
    rwa [hH] at K
  · rw [hx,hy]
    rw [support_vertexZ,cap] at he
    have hC : support α c₂-support α c₁=‖c₂-c₁‖*cos (α-(c₂-c₁).arg) := by
      rw [←map_sub,support_arg]
    have H : ‖c₂-c₁‖*cos (angle θ₁ n j-(c₂-c₁).arg)+r₂*cos
        (angle θ₁ n j-(θ₂+2*π*(i:ℝ)/(m:ℝ)))=d n r₁ := by
      unfold d
      dsimp [α] at hC
      linarith only [hC,he]
    have HH := (div_eq_one_iff_eq (dpos n hn r₁ hr₁).ne').mpr H
    simpa only [add_div,mul_div_right_comm] using HH

lemma sample_inj_side (n m : ℕ) (hn : 0 < n) (a b : ℤ)
    (hs : (m:ℤ)*a+(n:ℤ)*b=1)
    (j j' : ℕ) (hj : j < n) (hj' : j' < n) (i i' : ℤ)
    (h : sample n m j i=sample n m j' i') : j=j' := by
  have H : (j:ℤ)-(j':ℤ)=(n:ℤ)*(a*(i-i')+b*((j:ℤ)-(j':ℤ))) := by
    unfold sample at h
    linear_combination a*h-((j:ℤ)-(j':ℤ))*hs
  have hn0 : (0:ℤ) < n := by exact_mod_cast hn
  have hjR : (j:ℤ) < n := by exact_mod_cast hj
  have hjR' : (j':ℤ) < n := by exact_mod_cast hj'
  let c := a*(i-i')+b*((j:ℤ)-(j':ℤ))
  have HC : (j:ℤ)-(j':ℤ)=(n:ℤ)*c := H
  have hZERO : c=0 := by
    rcases lt_trichotomy c 0 with hneg | h0 | hpos
    · have h2 : c ≤ -1 := by omega
      have T := mul_le_mul_of_nonneg_left h2 hn0.le
      nlinarith only [T,HC,hjR',show (0:ℤ) ≤ j by positivity]
    · exact h0
    · have h2 : 1 ≤ c := by omega
      have T := mul_le_mul_of_nonneg_left h2 hn0.le
      nlinarith only [T,HC,hjR,show (0:ℤ) ≤ j' by positivity]
  rw [hZERO,mul_zero] at HC
  exact_mod_cast (sub_eq_zero.mp HC)

end PolygonSamples

open Set Real
namespace PolygonUpper
open OMA.S_mo_447594 PolygonGeometry PolygonOuter PolygonLifts PolygonInner PolygonNormalize

/-- The exact geometric upper half of the registered conjecture. -/
theorem at_most_four (n m : ℕ) (hn : 3  ≤  n) (hm : 3  ≤  m) (hcop : Nat.Coprime n m)
    (c₁ c₂ : ℂ) (r₁ r₂ θ₁ θ₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hSub : region c₂ r₂ θ₂ m ⊆ region c₁ r₁ θ₁ n)
    (hNo : ∀ i∈Finset.range n, ∀ j∈Finset.range m,
      (side c₁ r₁ θ₁ n i ∩ side c₂ r₂ θ₂ m j).Subsingleton) :
    (boundaryPoly c₁ r₁ θ₁ n ∩ boundaryPoly c₂ r₂ θ₂ m).ncard  ≤  4 := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨a,b,hs,ha,haa⟩ := inverse_center n m hn hcop
  let contact := PolygonContact.ContactOn n m c₁ c₂ r₁ r₂ θ₁ θ₂
  let S : Finset ℕ := (Finset.range n).filter (fun j => (contact j).Nonempty)
  have hJ (j : S) : j.val < n :=
    Finset.mem_range.mp (Finset.mem_filter.mp j.property).1
  have hcJ (j : S) : (contact j.val).Nonempty := (Finset.mem_filter.mp j.property).2
  have facts (j : S) := PolygonContact.describe n m hn hm c₁ c₂ r₁ r₂ θ₁ θ₂ hr₁ hr₂ hSub hNo j.val (hJ j) (hcJ j)
  choose v hv vEq vOnly using facts
  let samples : S → ℤ := fun j => PolygonSamples.sample n m j.val (v j)
  have sinj : Function.Injective samples := by
    intro j j' he
    apply Subtype.ext
    exact PolygonSamples.sample_inj_side n m hn0 a b hs j.val j'.val (hJ j) (hJ j') (v j) (v j') he
  let A := Finset.univ.image samples
  have hAC : A.card=S.card := by
    unfold A
    rw [Finset.card_image_of_injective _ sinj]
    simp
  have hS : S.card  ≤  4 := by
    by_contra! hh
    obtain ⟨B,hB,hB5⟩ := Finset.exists_subset_card_eq (show 5 ≤ A.card by omega)
    let K := B.orderEmbOfFin hB5
    have belong (i : Fin 5) : ∃ j : S, samples j=K i := by
      have h := hB (B.orderEmbOfFin_mem hB5 i)
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact ⟨j,hj⟩
    have HR : (3:ℝ)  ≤  n := by exact_mod_cast hn
    have HM : (3:ℝ)  ≤  m := by exact_mod_cast hm
    have HA : (1:ℝ)  ≤  |(a:ℝ)| := by exact_mod_cast ha
    have HAB : (2:ℝ)*|(a:ℝ)|  ≤  (n:ℝ)-1 := by exact_mod_cast haa
    have hp : 0 < d n r₁ := dpos n hn r₁ hr₁
    have hC0 : 0  ≤  ‖c₂-c₁‖/d n r₁ := div_nonneg (norm_nonneg _) hp.le
    have hC2 := PolygonCenter.bound n m hn hm c₁ c₂ r₁ r₂ θ₁ θ₂ hr₁ hr₂ hSub
    have hr : 0 < r₂/d n r₁ := div_pos hr₂ hp
    refine PolygonAngular.no_five n m a (‖c₂-c₁‖/d n r₁) (r₂/d n r₁)
      ((c₂-c₁).arg-base n θ₁) (θ₂-base n θ₁) HR HM HA HAB hC0 hC2 hr
      (fun k _ => feasible n m hn hm c₁ c₂ r₁ r₂ θ₁ θ₂ hr₁ hSub a b hs k)
      K K.strictMono ?_ ?_
    · intro i
      obtain ⟨j,hj⟩ := belong i
      rw [←hj]
      exact (PolygonSamples.normalized_contact n m hn hm c₁ c₂ r₁ r₂ θ₁ θ₂ hr₁
        a b hs j.val (v j) (hv j) (vEq j)).1
    · intro i
      obtain ⟨j,hj⟩ := belong i
      rw [←hj]
      exact (PolygonSamples.normalized_contact n m hn hm c₁ c₂ r₁ r₂ θ₁ θ₂ hr₁
        a b hs j.val (v j) (hv j) (vEq j)).2
  let point : S → ℂ := fun j => vertexZ c₂ r₂ θ₂ m (v j)
  let F := Finset.univ.image point
  have hF : F.card  ≤  S.card := by
    unfold F
    exact Finset.card_image_le.trans (by simp)
  have cover : boundaryPoly c₁ r₁ θ₁ n ∩ boundaryPoly c₂ r₂ θ₂ m ⊆ (F : Set ℂ) := by
    rintro z ⟨hz₁,hz₂⟩
    simp only [boundaryPoly,mem_iUnion] at hz₁
    obtain ⟨j,hj,hz⟩ := hz₁
    have hSj : j∈S := Finset.mem_filter.mpr ⟨hj,⟨z,hz,hz₂⟩⟩
    let J : S := ⟨j,hSj⟩
    have zz : z=point J := vOnly J z ⟨hz,hz₂⟩
    exact Finset.mem_image.mpr ⟨J,Finset.mem_univ _,zz.symm⟩
  exact (Set.ncard_le_ncard cover (Finset.finite_toSet F)).trans
    (by simpa using hF.trans hS)

end PolygonUpper

open Real Set
namespace PolygonWitnessCore
open OMA.S_mo_447594 PolygonGeometry PolygonOuter PolygonLifts PolygonInner

noncomputable def pent (i : Fin 5) : ℂ := vertex 0 1 (π/4) 5 i.val
noncomputable def lo : ℝ := cos (19*π/20)
noncomputable def hi : ℝ := cos (3*π/20)
noncomputable def mid : ℝ := (lo+hi)/2
noncomputable def radius : ℝ := ((hi-lo)/2)*√2
noncomputable def center : ℂ := ⟨mid,mid⟩
noncomputable def square (i : ℕ) : ℂ := vertex center radius (π/4) 4 i
noncomputable def box : Set ℂ := {z | lo ≤ z.re ∧ z.re ≤ hi ∧ lo ≤ z.im ∧ z.im ≤ hi}

noncomputable def reCode (i : Fin 5) : ℝ :=
  if i.val=0 then 5 else if i.val=1 then 13 else if i.val=2 then 19 else if i.val=3 then 11 else 3
noncomputable def imCode (i : Fin 5) : ℝ :=
  if i.val=0 then 5 else if i.val=1 then 3 else if i.val=2 then 11 else if i.val=3 then 19 else 13

lemma coord_re (c : ℂ) (r θ : ℝ) (n i : ℕ) :
    (vertex c r θ n i).re=c.re+r*cos (θ+2*π*(i:ℝ)/(n:ℝ)) := by
  rw [vertex_as_ray,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ray_re]
lemma coord_im (c : ℂ) (r θ : ℝ) (n i : ℕ) :
    (vertex c r θ n i).im=c.im+r*sin (θ+2*π*(i:ℝ)/(n:ℝ)) := by
  rw [vertex_as_ray,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,ray_im]

lemma cos_code_strict {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 20) :
    cos (t*π/20) < cos (s*π/20) := by
  have hT : t*π/20 ≤ π := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) pi_pos.le]
  have hS : 0 ≤ s*π/20 := by positivity
  have H : s*π/20 < t*π/20 := by
    nlinarith only [mul_pos (sub_pos.mpr hst) pi_pos]
  exact strictAntiOn_cos ⟨hS,H.le.trans hT⟩ ⟨hS.trans H.le,hT⟩ H

lemma pent_re (i : Fin 5) : (pent i).re=cos (reCode i*π/20) := by
  unfold pent
  rw [coord_re,Complex.zero_re,one_mul,zero_add]
  fin_cases i <;> norm_num [reCode]
  · rw [show 5*π/20=π/4 by ring,cos_pi_div_four]
  · congr 1 <;> ring
  · rw [←cos_two_pi_sub (19*π/20)]; congr 1 <;> ring
  · rw [←cos_two_pi_sub (11*π/20)]; congr 1 <;> ring
  · rw [←cos_two_pi_sub (3*π/20)]; congr 1 <;> ring

lemma pent_im (i : Fin 5) : (pent i).im=cos (imCode i*π/20) := by
  unfold pent
  rw [coord_im,Complex.zero_im,one_mul,zero_add,←cos_pi_div_two_sub]
  fin_cases i <;> norm_num [imCode]
  · congr 1 <;> ring
  · rw [←cos_neg (3*π/20)]; congr 1 <;> ring
  · rw [←cos_neg (11*π/20)]; congr 1 <;> ring
  · rw [←cos_neg (19*π/20)]; congr 1 <;> ring
  · rw [←cos_two_pi_sub (13*π/20),←cos_neg (2*π-13*π/20)]; congr 1 <;> ring

lemma lo_lt_hi : lo < hi := cos_code_strict (by norm_num) (by norm_num) (by norm_num)
lemma radius_pos : 0 < radius := by
  unfold radius
  exact mul_pos (by linarith only [lo_lt_hi]) (sqrt_pos.mpr (by norm_num))

lemma cos_bounds {s : ℝ} (h₁ : 3 ≤ s) (h₂ : s ≤ 19) :
    lo ≤ cos (s*π/20) ∧ cos (s*π/20) ≤ hi := by
  constructor
  · rcases lt_or_eq_of_le h₂ with h | rfl
    · exact (cos_code_strict (by linarith only [h₁]) h (by norm_num)).le
    · exact le_rfl
  · rcases lt_or_eq_of_le h₁ with h | rfl
    · exact (cos_code_strict (by norm_num) h (by linarith only [h₂])).le
    · exact le_rfl

lemma pent_box (i : Fin 5) : pent i∈box := by
  unfold box
  simp only [mem_setOf_eq,pent_re,pent_im]
  obtain ⟨h₁,h₂⟩ := cos_bounds (s:=reCode i) (by fin_cases i <;> norm_num [reCode])
    (by fin_cases i <;> norm_num [reCode])
  obtain ⟨h₃,h₄⟩ := cos_bounds (s:=imCode i) (by fin_cases i <;> norm_num [imCode])
    (by fin_cases i <;> norm_num [imCode])
  exact ⟨h₁,h₂,h₃,h₄⟩

lemma at_hi {s : ℝ} (h₁ : 3 ≤ s) (h₂ : s ≤ 19) :
    cos (s*π/20)=hi ↔ s=3 := by
  rcases lt_or_eq_of_le h₁ with h | rfl
  · have H := cos_code_strict (by norm_num) h (by linarith only [h₂])
    unfold hi
    exact ⟨fun he => (H.ne he).elim,fun he => (h.ne he.symm).elim⟩
  · simp [hi]
lemma at_lo {s : ℝ} (h₁ : 3 ≤ s) (h₂ : s ≤ 19) :
    cos (s*π/20)=lo ↔ s=19 := by
  rcases lt_or_eq_of_le h₂ with h | rfl
  · have H := cos_code_strict (by linarith only [h₁]) h (by norm_num)
    unfold lo
    exact ⟨fun he => (H.ne he.symm).elim,fun he => (h.ne he).elim⟩
  · simp [lo]

lemma pent_re_hi (i : Fin 5) : (pent i).re=hi ↔ i=4 := by
  rw [pent_re,at_hi (by fin_cases i <;> norm_num [reCode]) (by fin_cases i <;> norm_num [reCode])]
  fin_cases i <;> norm_num [reCode,Fin.ext_iff]
lemma pent_re_lo (i : Fin 5) : (pent i).re=lo ↔ i=2 := by
  rw [pent_re,at_lo (by fin_cases i <;> norm_num [reCode]) (by fin_cases i <;> norm_num [reCode])]
  fin_cases i <;> norm_num [reCode,Fin.ext_iff]
lemma pent_im_hi (i : Fin 5) : (pent i).im=hi ↔ i=1 := by
  rw [pent_im,at_hi (by fin_cases i <;> norm_num [imCode]) (by fin_cases i <;> norm_num [imCode])]
  fin_cases i <;> norm_num [imCode,Fin.ext_iff]
lemma pent_im_lo (i : Fin 5) : (pent i).im=lo ↔ i=3 := by
  rw [pent_im,at_lo (by fin_cases i <;> norm_num [imCode]) (by fin_cases i <;> norm_num [imCode])]
  fin_cases i <;> norm_num [imCode,Fin.ext_iff]

lemma radius_times : radius*(√2/2)=(hi-lo)/2 := by
  unfold radius
  nlinarith only [congrArg (fun t:ℝ=>t*(hi-lo)) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

lemma sq0 : square 0=(⟨hi,hi⟩:ℂ) := by
  apply Complex.ext
  · rw [square,coord_re]
    simp [center,mid,cos_pi_div_four,radius_times] <;> ring
  · rw [square,coord_im]
    simp [center,mid,sin_pi_div_four,radius_times] <;> ring

lemma sq1 : square 1=(⟨lo,hi⟩:ℂ) := by
  have H : π/4+2*π*(1:ℕ)/(4:ℕ)=π/4+π/2 := by norm_num; ring
  apply Complex.ext
  · rw [square,coord_re]
    norm_num
    rw [show π/4+2*π/4=π/4+π/2 by ring,cos_add_pi_div_two,sin_pi_div_four,mul_neg,radius_times]
    simp [center,mid] <;> ring
  · rw [square,coord_im]
    norm_num
    rw [show π/4+2*π/4=π/4+π/2 by ring,sin_add_pi_div_two,cos_pi_div_four,radius_times]
    simp [center,mid] <;> ring

lemma sq2 : square 2=(⟨lo,lo⟩:ℂ) := by
  apply Complex.ext
  · rw [square,coord_re]
    norm_num
    rw [show π/4+2*π*2/4=π/4+π by ring,cos_add_pi,cos_pi_div_four,mul_neg,radius_times]
    simp [center,mid] <;> ring
  · rw [square,coord_im]
    norm_num
    rw [show π/4+2*π*2/4=π/4+π by ring,sin_add_pi,sin_pi_div_four,mul_neg,radius_times]
    simp [center,mid] <;> ring

lemma sq3 : square 3=(⟨hi,lo⟩:ℂ) := by
  apply Complex.ext
  · rw [square,coord_re]
    norm_num
    rw [show π/4+2*π*3/4=(π/4+π/2)+π by ring,cos_add_pi,cos_add_pi_div_two,neg_neg,
      sin_pi_div_four,radius_times]
    simp [center,mid] <;> ring
  · rw [square,coord_im]
    norm_num
    rw [show π/4+2*π*3/4=(π/4+π/2)+π by ring,sin_add_pi,sin_add_pi_div_two,cos_pi_div_four,mul_neg,radius_times]
    simp [center,mid] <;> ring

end PolygonWitnessCore

open Real Set
namespace PolygonWitness
open OMA.S_mo_447594 PolygonGeometry PolygonOuter PolygonLifts PolygonInner PolygonWitnessCore



set_option maxHeartbeats 800000 in
lemma between01 {t : ℝ} (hL : lo ≤ t) (hU : t ≤ hi) :
    0 ≤ (t-lo)/(hi-lo) ∧ (t-lo)/(hi-lo) ≤ 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hL) (sub_pos.mpr lo_lt_hi).le,
   (div_le_one (sub_pos.mpr lo_lt_hi)).mpr (by linarith only [hU])⟩

set_option maxHeartbeats 800000 in
lemma seg_horiz (t z : ℝ) (hL : lo ≤ t) (hU : t ≤ hi) :
    (⟨t,z⟩:ℂ)∈segment ℝ (⟨lo,z⟩:ℂ) (⟨hi,z⟩:ℂ) := by
  let q := (t-lo)/(hi-lo)
  have h := between01 hL hU
  have hq : q*(hi-lo)=t-lo := by dsimp [q]; field_simp [(sub_pos.mpr lo_lt_hi).ne']
  refine ⟨1-q,q,sub_nonneg.mpr h.2,h.1,by ring,?_⟩
  apply Complex.ext
  · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    change (1-q)*lo+q*hi=t
    nlinarith only [hq]
  · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    change (1-q)*z+q*z=z
    ring

set_option maxHeartbeats 800000 in
lemma seg_vert (t z : ℝ) (hL : lo ≤ z) (hU : z ≤ hi) :
    (⟨t,z⟩:ℂ)∈segment ℝ (⟨t,lo⟩:ℂ) (⟨t,hi⟩:ℂ) := by
  let q := (z-lo)/(hi-lo)
  have h := between01 hL hU
  have hq : q*(hi-lo)=z-lo := by dsimp [q]; field_simp [(sub_pos.mpr lo_lt_hi).ne']
  refine ⟨1-q,q,sub_nonneg.mpr h.2,h.1,by ring,?_⟩
  apply Complex.ext
  · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    change (1-q)*t+q*t=t
    ring
  · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    change (1-q)*lo+q*hi=z
    nlinarith only [hq]

set_option maxHeartbeats 800000 in
lemma sqMem (i : ℕ) : square i∈(region center radius (π/4) 4) := by
  simpa only [square,vertexZ_nat] using vertexZ_in center radius (π/4) 4 (by decide) (i:ℤ)

set_option maxHeartbeats 800000 in
lemma box_sub : box ⊆ (region center radius (π/4) 4) := by
  intro z hz
  have hC : Convex ℝ (region center radius (π/4) 4) := convex_convexHull ℝ _
  have hA : (⟨z.re,lo⟩:ℂ)∈(region center radius (π/4) 4) := by
    have H := hC.segment_subset (sqMem 2) (sqMem 3)
    rw [sq2,sq3] at H
    exact H (seg_horiz z.re lo hz.1 hz.2.1)
  have hB : (⟨z.re,hi⟩:ℂ)∈(region center radius (π/4) 4) := by
    have H := hC.segment_subset (sqMem 1) (sqMem 0)
    rw [sq1,sq0] at H
    exact H (seg_horiz z.re hi hz.1 hz.2.1)
  exact hC.segment_subset hA hB (seg_vert z.re z.im hz.2.2.1 hz.2.2.2)

set_option maxHeartbeats 800000 in
lemma contain : (region 0 1 (π/4) 5) ⊆ (region center radius (π/4) 4) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro z ⟨i,hi,rfl⟩
  apply box_sub
  exact pent_box ⟨i, Finset.mem_range.mp hi⟩

set_option maxHeartbeats 800000 in
lemma outer_support_0 (z : ℂ) : support (angle (π/4) 4 0) z=z.im := by
  rw [support_apply,show angle (π/4) 4 0=π/2 by unfold angle; norm_num; ring]
  simp
set_option maxHeartbeats 800000 in
lemma outer_support_1 (z : ℂ) : support (angle (π/4) 4 1) z= -z.re := by
  rw [support_apply,show angle (π/4) 4 1=π by unfold angle; norm_num; ring]
  simp
set_option maxHeartbeats 800000 in
lemma outer_support_2 (z : ℂ) : support (angle (π/4) 4 2) z= -z.im := by
  rw [support_apply,show angle (π/4) 4 2=π+π/2 by unfold angle; norm_num; ring]
  simp [cos_add_pi_div_two,sin_add_pi_div_two]
set_option maxHeartbeats 800000 in
lemma outer_support_3 (z : ℂ) : support (angle (π/4) 4 3) z=z.re := by
  rw [support_apply,show angle (π/4) 4 3=2*π by unfold angle; norm_num; ring]
  simp

set_option maxHeartbeats 800000 in
lemma cap_eq (j : ℕ) : cap center radius (π/4) 4 j =
    support (angle (π/4) 4 j) (square j) :=
  (side_exposed center radius (π/4) 4 j (by decide) (left_mem_segment ℝ _ _)).symm

set_option maxHeartbeats 800000 in
lemma unique (j : Fin 4) (i : Fin 5) :
    support (angle (π/4) 4 j.val) (pent i)=cap center radius (π/4) 4 j.val ↔ i=j.succ := by
  rw [cap_eq]
  fin_cases j
  · change support (angle (π/4) 4 0) (pent i)=support (angle (π/4) 4 0) (square 0) ↔ i=1
    rw [outer_support_0,outer_support_0,sq0]; exact pent_im_hi i
  · change support (angle (π/4) 4 1) (pent i)=support (angle (π/4) 4 1) (square 1) ↔ i=2
    rw [outer_support_1,outer_support_1,sq1,neg_inj]; exact pent_re_lo i
  · change support (angle (π/4) 4 2) (pent i)=support (angle (π/4) 4 2) (square 2) ↔ i=3
    rw [outer_support_2,outer_support_2,sq2,neg_inj]; exact pent_im_lo i
  · change support (angle (π/4) 4 3) (pent i)=support (angle (π/4) 4 3) (square 3) ↔ i=4
    rw [outer_support_3,outer_support_3,sq3]; exact pent_re_hi i

set_option maxHeartbeats 800000 in
lemma exposed_singleton (j : Fin 4) {z : ℂ} (hz : z∈(region 0 1 (π/4) 5))
    (he : support (angle (π/4) 4 j.val) z=cap center radius (π/4) 4 j.val) :
    z=pent j.succ := by
  have hx := PolygonSupportHull.exposed _ (support (angle (π/4) 4 j.val))
    (cap center radius (π/4) 4 j.val)
    (fun p hp => region_bound center radius (π/4) 4 j.val (by decide) radius_pos.le
      (contain (subset_convexHull ℝ _ hp))) hz he
  change z∈({pent j.succ}:Set ℂ)
  rw [←convexHull_singleton (𝕜 := ℝ) (pent j.succ)]
  apply convexHull_mono _ hx
  rintro _ ⟨⟨i,hi,rfl⟩,h⟩
  let I : Fin 5 := ⟨i, Finset.mem_range.mp hi⟩
  have heq := (unique j I).mp h
  change pent I=pent j.succ
  rw [heq]

set_option maxHeartbeats 800000 in
lemma no_overlap (i : ℕ) (hi : i∈Finset.range 4) (j : ℕ) (_ : j∈Finset.range 5) :
    (side center radius (π/4) 4 i ∩ side 0 1 (π/4) 5 j).Subsingleton := by
  intro a ha b hb
  let I : Fin 4 := ⟨i,Finset.mem_range.mp hi⟩
  exact (exposed_singleton I (side_in 5 (by decide) 0 1 (π/4) j ha.2)
      (side_exposed center radius (π/4) 4 i (by decide) ha.1)).trans
    (exposed_singleton I (side_in 5 (by decide) 0 1 (π/4) j hb.2)
      (side_exposed center radius (π/4) 4 i (by decide) hb.1)).symm

set_option maxHeartbeats 800000 in
lemma contact (j : Fin 4) : pent j.succ∈(boundaryPoly center radius (π/4) 4)∩(boundaryPoly 0 1 (π/4) 5) := by
  have hv : pent j.succ∈(region 0 1 (π/4) 5) := by
    apply subset_convexHull ℝ
    exact ⟨j.succ.val,Finset.mem_range.mpr j.succ.isLt,rfl⟩
  constructor
  · simp only [boundaryPoly,mem_iUnion]
    exact ⟨j.val,Finset.mem_range.mpr j.isLt,region_exposed center radius (π/4) 4 j.val
      (by decide) radius_pos (contain hv) ((unique j j.succ).mpr rfl)⟩
  · simp only [boundaryPoly,mem_iUnion]
    exact ⟨j.succ.val,Finset.mem_range.mpr j.succ.isLt,left_mem_segment ℝ _ _⟩

set_option maxHeartbeats 800000 in
lemma pent_inj : Function.Injective pent := by
  intro i j h
  have H := congrArg Complex.re h
  rw [pent_re,pent_re] at H
  have valid (k : Fin 5) : reCode k*π/20∈Icc 0 π := by
    have hl : 0 ≤ reCode k := by fin_cases k <;> norm_num [reCode]
    have hu : reCode k ≤ 20 := by fin_cases k <;> norm_num [reCode]
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) pi_pos.le]
  have H1 := valid i
  have H2 := valid j
  have hh := strictAntiOn_cos.injOn H1 H2 H
  have he : reCode i=reCode j := by
    apply mul_right_cancel₀ (show π/20≠0 by positivity)
    linarith only [hh]
  fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [reCode] at he)

set_option maxHeartbeats 800000 in
theorem four_contacts : ((boundaryPoly center radius (π/4) 4)∩(boundaryPoly 0 1 (π/4) 5)).ncard=4 := by
  classical
  let f : Fin 4 → ℂ := fun j => pent j.succ
  let F := Finset.univ.image f
  have hf : Function.Injective f := pent_inj.comp (Fin.succ_injective 4)
  have Hcard : F.card=4 := by unfold F; rw [Finset.card_image_of_injective _ hf]; simp
  have hs : (F : Set ℂ)⊆(boundaryPoly center radius (π/4) 4)∩(boundaryPoly 0 1 (π/4) 5) := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact contact j
  have cover : (boundaryPoly center radius (π/4) 4)∩(boundaryPoly 0 1 (π/4) 5) ⊆ (F : Set ℂ) := by
    rintro p ⟨hP,hQ⟩
    simp only [boundaryPoly,mem_iUnion] at hP
    obtain ⟨j,hj,hjP⟩ := hP
    let J : Fin 4 := ⟨j,Finset.mem_range.mp hj⟩
    have hP' : p=pent J.succ :=
      exposed_singleton J (boundary_in 5 (by decide) 0 1 (π/4) hQ)
        (side_exposed center radius (π/4) 4 j (by decide) hjP)
    exact Finset.mem_image.mpr ⟨J,Finset.mem_univ _,hP'.symm⟩
  rw [Set.Subset.antisymm cover hs,Set.ncard_coe_finset,Hcard]

end PolygonWitness


theorem OMA.solution : type_of% @OMA.S_mo_447594.main := by
  constructor
  · exact ⟨4,5,PolygonWitnessCore.center,0,PolygonWitnessCore.radius,1,
      Real.pi/4,Real.pi/4,by decide,by decide,by decide,
      PolygonWitnessCore.radius_pos,by norm_num,PolygonWitness.contain,
      PolygonWitness.no_overlap,PolygonWitness.four_contacts.symm⟩
  · intro N hN
    obtain ⟨n,m,c₁,c₂,r₁,r₂,θ₁,θ₂,hn,hm,hcop,hr₁,hr₂,hSub,hNo,heq⟩ := hN
    rw [heq]
    exact PolygonUpper.at_most_four n m hn hm hcop c₁ c₂ r₁ r₂ θ₁ θ₂ hr₁ hr₂ hSub hNo
