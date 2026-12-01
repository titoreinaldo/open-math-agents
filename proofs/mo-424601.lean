import OMAStatements.S_mo_424601
open Polynomial
namespace Scratch424601
noncomputable def qi (n : ℕ) : Polynomial ℂ := ∑ j ∈ Finset.range n, X ^ j

lemma qi_zero : qi 0 = 0 := by simp [qi]
lemma qi_succ (n : ℕ) : qi (n+1) = qi n + X^n := by simp [qi, Finset.sum_range_succ]
lemma qi_geom (n : ℕ) : (X-1) * qi n = X^n - 1 := by
  induction n with
  | zero => simp [qi_zero]
  | succ n ih =>
    rw [qi_succ, mul_add, ih, pow_succ]
    ring
lemma qi_eval_one (n : ℕ) : (qi n).eval 1 = n := by simp [qi]
lemma qi_add (a b : ℕ) : qi (a+b) = qi a + X^a * qi b := by
  induction b with
  | zero => simp [qi_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, qi_succ, ih, qi_succ, mul_add, ← pow_add]
    ring
lemma qi_expr (n : ℕ) :
    qi (2*n+1) * qi (2*n+2) - qi n * qi (n-1) - qi (n+2) * qi (3*n+1)
      = (X-1) * (qi n * qi (n-1) * qi (n+2)) := by
  cases n with
  | zero => simp [qi_zero, qi_succ]
  | succ n =>
    have hne : (X-1 : Polynomial ℂ) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℂ)
    apply mul_left_cancel₀ (pow_ne_zero 2 hne)
    have hP (a b : ℕ) : (X-1)^2 * (qi a * qi b) = (X^a-1) * (X^b-1) := by
      rw [pow_two, mul_mul_mul_comm, qi_geom, qi_geom]
    rw [mul_sub, mul_sub, hP, hP, hP]
    have hQ (a b c : ℕ) : (X-1)^2 * ((X-1) * (qi a * qi b * qi c))
        = (X^a-1) * (X^b-1) * (X^c-1) := by
      calc
        _ = ((X-1) * qi a) * ((X-1) * qi b) * ((X-1) * qi c) := by ring
        _ = _ := by simp only [qi_geom]
    rw [hQ, Nat.add_sub_cancel]
    simp only [Nat.mul_add, Nat.mul_one, pow_add, pow_mul]
    ring
lemma qi_eval_geom (z : ℂ) (n : ℕ) : (z-1) * (qi n).eval z = z^n-1 := by
  simpa using congrArg (Polynomial.eval z) (qi_geom n)

lemma qi_eval_eq_zero_iff (z : ℂ) (hz : z ≠ 1) (n : ℕ) :
    (qi n).eval z = 0 ↔ z^n = 1 := by
  have he := qi_eval_geom z n
  constructor
  · intro h
    rw [h, mul_zero] at he
    linear_combination -he
  · intro h
    rw [h, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz)

lemma qi_derivative_ne_zero (z : ℂ) (n : ℕ) (hn : 0 < n)
    (h : (qi n).eval z = 0) : (qi n).derivative.eval z ≠ 0 := by
  have h1 : z ≠ 1 := by
    intro k
    subst z
    rw [qi_eval_one, Nat.cast_eq_zero] at h
    omega
  have hz : z ≠ 0 := by
    intro k
    subst z
    have hh := (qi_eval_eq_zero_iff 0 h1 n).mp h
    simp [zero_pow (Nat.ne_of_gt hn)] at hh
  have he := congrArg (fun p : Polynomial ℂ => p.derivative.eval z) (qi_geom n)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_one,
    sub_zero, eval_add, eval_mul, eval_one, one_mul, eval_sub, eval_X, h,
    zero_add, derivative_X_pow, eval_C, eval_pow] at he
  intro hh
  rw [hh, mul_zero] at he
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) (pow_ne_zero _ hz)) he.symm

lemma pow_cancel_prefix {z : ℂ} {a b : ℕ} (h : z^(a+b) = 1) (ha : z^a = 1) :
    z^b = 1 := by simpa [pow_add, ha] using h

lemma qi_diff_zero {n : ℕ} (hn : 0 < n) {e Q : Polynomial ℂ}
    (h : qi (2*n+1) * qi (2*n+2) * e = (X-1) * (qi n * qi (n-1) * qi (n+2)) * Q)
    (z : ℂ) (hz : z^n = 1 ∨ z^(n+2) = 1) : e.eval z = 0 := by
  let A := qi (2*n+1)
  let B := qi (2*n+2)
  let C := qi n
  let D := qi (n-1)
  let E := qi (n+2)
  change A * B * e = (X-1) * (C * D * E) * Q at h
  have he := congrArg (Polynomial.eval z) h
  have hd := congrArg (fun p : Polynomial ℂ => p.derivative.eval z) h
  simp only [eval_mul, eval_sub, eval_X, eval_one] at he
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero,
    eval_add, eval_mul, eval_sub, eval_X, eval_one, one_mul] at hd
  by_cases z1 : z = 1
  · subst z
    dsimp [A, B] at he
    rw [qi_eval_one, qi_eval_one, sub_self, zero_mul, zero_mul] at he
    have ha : ((2*n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb : ((2*n+2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero ha hb)
  have pA : A.eval z = 0 ↔ z^(2*n+1) = 1 := qi_eval_eq_zero_iff z z1 _
  have pB : B.eval z = 0 ↔ z^(2*n+2) = 1 := qi_eval_eq_zero_iff z z1 _
  have pC : C.eval z = 0 ↔ z^n = 1 := qi_eval_eq_zero_iff z z1 _
  have pD : D.eval z = 0 ↔ z^(n-1) = 1 := qi_eval_eq_zero_iff z z1 _
  have pE : E.eval z = 0 ↔ z^(n+2) = 1 := qi_eval_eq_zero_iff z z1 _
  have hboth : A.eval z ≠ 0 ∨ B.eval z ≠ 0 := by
    by_contra! hab
    apply z1
    simpa using pow_cancel_prefix (a := 2*n+1) (b := 1) (pB.mp hab.2) (pA.mp hab.1)
  by_cases za : A.eval z = 0
  · have zb := hboth.resolve_left (not_not.mpr za)
    have ze : z^(n+2) = 1 := by
      rcases hz with hh | hh
      · exfalso
        apply z1
        have hx := pA.mp za
        simpa [show 2*n+1=n+(n+1) by omega, pow_add, hh, pow_succ] using hx
      · exact hh
    have zpow : z^((2*n+1)+3) = 1 := by
      rw [show (2*n+1)+3=(n+2)+(n+2) by omega, pow_add, ze, one_mul]
    have z3 : z^3 = 1 := pow_cancel_prefix zpow (pA.mp za)
    have zD : D.eval z = 0 := pD.mpr (pow_cancel_prefix (a:=3) (b:=n-1)
      (by rwa [show 3+(n-1)=n+2 by omega]) z3)
    have zE : E.eval z = 0 := pE.mpr ze
    have za' : A.derivative.eval z ≠ 0 := qi_derivative_ne_zero z _ (by omega) za
    simp [za, zD, zE] at hd
    exact hd.resolve_left (not_or.mpr ⟨za', zb⟩)
  by_cases zb : B.eval z = 0
  · have zC : C.eval z = 0 ∧ E.eval z = 0 := by
      have hb := pB.mp zb
      rcases hz with hh | hh
      · have hb' : z^(n+2) = 1 := pow_cancel_prefix (a:=n) (b:=n+2)
          (by rwa [show n+(n+2)=2*n+2 by omega]) hh
        exact ⟨pC.mpr hh, pE.mpr hb'⟩
      · have hb' : z^n = 1 := pow_cancel_prefix (a:=n+2) (b:=n)
          (by rwa [show (n+2)+n=2*n+2 by omega]) hh
        exact ⟨pC.mpr hb', pE.mpr hh⟩
    have zb' : B.derivative.eval z ≠ 0 := qi_derivative_ne_zero z _ (by omega) zb
    simp [zb, zC.1, zC.2] at hd
    exact hd.resolve_left (not_or.mpr ⟨za, zb'⟩)
  rcases hz with hh | hh
  · rw [pC.mpr hh] at he
    simp only [zero_mul, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero za zb)
  · rw [pE.mpr hh] at he
    simp only [mul_zero, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero za zb)
noncomputable def qfac (n : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range n, (1 - X^(i+1))

lemma qfac_zero : qfac 0 = 1 := by simp [qfac]
lemma qfac_succ (n : ℕ) : qfac (n+1) = qfac n * (1-X^(n+1)) := by
  simp [qfac, Finset.prod_range_succ]

lemma one_sub_pow_ne {k : ℕ} (hk : k ≠ 0) : (1 - X^k : Polynomial ℂ) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) h
  simp [coeff_X_pow, coeff_one, hk] at hc

lemma qfac_ne (n : ℕ) : qfac n ≠ 0 := by
  induction n with
  | zero => simp [qfac_zero]
  | succ n ih => rw [qfac_succ]; exact mul_ne_zero ih (one_sub_pow_ne (by omega))

lemma mult_one_sub_pow (z : ℂ) {k : ℕ} (hk : k ≠ 0) :
    (1-X^k : Polynomial ℂ).rootMultiplicity z = if z^k=1 then 1 else 0 := by
  split_ifs with h
  · have hf : (1-X^k : Polynomial ℂ).IsRoot z := by simp [Polynomial.IsRoot, h]
    have hz : z ≠ 0 := by intro hh; subst z; simp [zero_pow hk] at h
    have hder : ¬ (derivative (1-X^k : Polynomial ℂ)).IsRoot z := by
      have hh : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      simp [Polynomial.IsRoot, derivative_X_pow, hh, hz]
    have hp := (Polynomial.rootMultiplicity_pos (one_sub_pow_ne hk)).mpr hf
    have hq := mt ((Polynomial.one_lt_rootMultiplicity_iff_isRoot (one_sub_pow_ne hk)).mp)
      (fun he => hder he.2)
    omega
  · apply Polynomial.rootMultiplicity_eq_zero
    intro hh
    unfold Polynomial.IsRoot at hh
    apply h
    have hh' : 1 - z^k = 0 := by simpa only [eval_sub,eval_pow,eval_X,eval_one] using hh
    exact (sub_eq_zero.mp hh').symm

lemma mult_qfac (z : ℂ) (n : ℕ) : (qfac n).rootMultiplicity z = n / orderOf z := by
  induction n with
  | zero => simp [qfac_zero, rootMultiplicity_eq_zero_iff]
  | succ n ih =>
    rw [qfac_succ, rootMultiplicity_mul (mul_ne_zero (qfac_ne n) (one_sub_pow_ne (by omega))),
      ih, mult_one_sub_pow z (by omega), Nat.succ_div]
    simp only [orderOf_dvd_iff_pow_eq_one]

lemma mult_qc (z : ℂ) {n k : ℕ} {P : Polynomial ℂ}
    (h : P*qfac k*qfac (n-k)=qfac n) :
    P.rootMultiplicity z + k/orderOf z + (n-k)/orderOf z = n/orderOf z := by
  have hP : P ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_mul] at h
    exact qfac_ne n h.symm
  have h' := congrArg (rootMultiplicity z) h
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hP (qfac_ne k)) (qfac_ne (n-k))),
    rootMultiplicity_mul (mul_ne_zero hP (qfac_ne k)), mult_qfac, mult_qfac, mult_qfac] at h'
  exact h'
lemma mod_add_one_eq {m d : ℕ} (h : d ∣ m+1) : m%d+1=d := by
  have h₀ := Nat.mod_add_div (m+1) d
  rw [Nat.mod_eq_zero_of_dvd h,zero_add,Nat.succ_div_of_dvd h,Nat.mul_add,mul_one] at h₀
  have h₁ := Nat.mod_add_div m d
  omega

lemma qc_product_vanish {n : ℕ} (z : ℂ) (h0 : z^(2*n+2)=1)
    (h1 : z^(n+2)≠1) {P : Polynomial ℂ}
    (h : P*qfac n*qfac (2*n+1)=qfac (3*n+1)) : P.eval z=0 := by
  let d := orderOf z
  have hd : d ∣ 2*n+2 := orderOf_dvd_iff_pow_eq_one.mpr h0
  have hn : ¬d ∣ n := by
    intro hn
    have h2n : d ∣ 2*n := dvd_mul_of_dvd_right hn 2
    have h2 : d ∣ 2 := by
      have hh := Nat.dvd_sub hd h2n
      rwa [show 2*n+2-2*n=2 by omega] at hh
    exact h1 (orderOf_dvd_iff_pow_eq_one.mp (dvd_add hn h2))
  have hpos : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [e] at hd)
  have hrem : (2*n+1)%d+1=d := mod_add_one_eq (m:=2*n+1) hd
  have hnrem : n%d ≠ 0 := fun h => hn (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hcarry := Nat.add_div_eq_of_le_mod_add_mod (a:=n) (b:=2*n+1) (c:=d)
    (by omega) hpos
  have hm := mult_qc z (n:=3*n+1) (k:=n) (by rwa [show 3*n+1-n=2*n+1 by omega])
  change P.rootMultiplicity z + n/d + (3*n+1-n)/d = (3*n+1)/d at hm
  rw [show 3*n+1-n=2*n+1 by omega, show 3*n+1=n+(2*n+1) by omega, hcarry] at hm
  have hp : 0 < P.rootMultiplicity z := by omega
  exact (rootMultiplicity_pos'.mp hp).2

lemma qi_ne {n : ℕ} (hn : 0 < n) : qi n ≠ 0 := by
  intro h
  have h' := congrArg (Polynomial.eval (1:ℂ)) h
  rw [qi_eval_one, eval_zero, Nat.cast_eq_zero] at h'
  omega

lemma qi_mult_le_one {n : ℕ} (hn : 0 < n) (z : ℂ) :
    (qi n).rootMultiplicity z ≤ 1 := by
  by_contra! h
  obtain ⟨hz, hz'⟩ := (one_lt_rootMultiplicity_iff_isRoot (qi_ne hn)).mp h
  exact qi_derivative_ne_zero z n hn hz hz'

lemma forest_dvd (n : ℕ) {P : Polynomial ℂ}
    (h : P*qfac n*qfac (2*n+1)=qfac (3*n+1)) :
    qi (2*n+2) ∣ qi (n+2)*P := by
  have hp : P ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_mul] at h
    exact qfac_ne _ h.symm
  rw [IsAlgClosed.dvd_iff_roots_le_roots (qi_ne (by omega))
    (mul_ne_zero (qi_ne (by omega)) hp), Multiset.le_iff_count]
  intro z
  rw [count_roots, count_roots]
  by_cases hz : (qi (2*n+2)).eval z=0
  · have zz1 : z≠1 := by
      intro hh
      subst z
      rw [qi_eval_one, Nat.cast_eq_zero] at hz
      omega
    have h0 := (qi_eval_eq_zero_iff z zz1 _).mp hz
    have hf : (qi (n+2)*P).IsRoot z := by
      unfold Polynomial.IsRoot
      rw [eval_mul]
      by_cases h1 : z^(n+2)=1
      · rw [(qi_eval_eq_zero_iff z zz1 _).mpr h1, zero_mul]
      · rw [qc_product_vanish z h0 h1 h, mul_zero]
    have hm := (rootMultiplicity_pos (mul_ne_zero (qi_ne (by omega)) hp)).2 hf
    exact (qi_mult_le_one (by omega) z).trans (Nat.one_le_iff_ne_zero.mpr hm.ne')
  · change ¬ (qi (2*n+2)).IsRoot z at hz
    rw [rootMultiplicity_eq_zero hz]
    exact Nat.zero_le _

noncomputable def qc : ℕ → ℕ → Polynomial ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qc n (k + 1) + X ^ (n - k) * qc n k

lemma qc_k_zero (n : ℕ) : qc n 0 = 1 := by cases n <;> rfl
lemma qc_of_lt {n k : ℕ} (h : n < k) : qc n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rfl
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [qc, ih (by omega : n < j+1), ih (by omega : n < j), mul_zero, add_zero]

lemma qc_diag (n : ℕ) : qc n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qc, qc_of_lt (by omega : n < n+1), ih, Nat.sub_self, pow_zero, mul_one, zero_add]

lemma qc_fac (n k : ℕ) (h : k ≤ n) : qc n k * qfac k * qfac (n-k) = qfac n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simp [qc_k_zero, qfac_zero]
  | succ n ih =>
    cases k with
    | zero => simp [qc_k_zero, qfac_zero]
    | succ k =>
      by_cases hk : k = n
      · subst k
        simp [qc_diag, qfac_zero]
      have hkn : k+1 ≤ n := by omega
      have hks : k ≤ n := by omega
      have hi := ih (k+1) hkn
      have hj := ih k hks
      have hn : n-k = (n-(k+1))+1 := by omega
      rw [qc, show n+1-(k+1)=n-k by omega, add_mul, add_mul]
      have h1 : qc n (k+1) * qfac (k+1) * qfac (n-k) =
          qfac n * (1-X^(n-k)) := by
        have hs : qfac (n-k) = qfac (n-(k+1)) * (1-X^(n-k)) := by
          conv_lhs => rw [hn, qfac_succ]
          rw [←hn]
        rw [hs, ←mul_assoc, hi]
      have h2 : (X^(n-k)*qc n k)*qfac (k+1)*qfac (n-k) =
          X^(n-k) * ((1-X^(k+1))*qfac n) := by
        rw [qfac_succ]
        calc
          _ = X^(n-k) * ((1-X^(k+1))*(qc n k*qfac k*qfac (n-k))) := by ring
          _ = _ := by rw [hj]
      rw [h1,h2,qfac_succ, show n+1=(n-k)+(k+1) by omega,pow_add]
      ring
lemma qi_geom_pos (n : ℕ) : (1-X)*qi n = 1-X^n := by
  calc
    _ = -((X-1)*qi n) := by ring
    _ = _ := by rw [qi_geom]; ring

lemma qc_shift_top (n k : ℕ) (h : k ≤ n) :
    qi (n+1-k) * qc (n+1) k = qi (n+1) * qc n k := by
  have he : n+1-k=(n-k)+1 := by omega
  have hb : qfac (n+1-k) = qfac (n-k)*(1-X^(n+1-k)) := by
    conv_lhs => rw [he,qfac_succ]
    rw [←he]
  have hc := qc_fac (n+1) k (by omega)
  have hc₀ := qc_fac n k h
  apply mul_left_cancel₀ (one_sub_pow_ne (k:=1) (by decide))
  simp only [pow_one] 
  rw [← mul_assoc, ← mul_assoc, qi_geom_pos, qi_geom_pos]
  apply mul_left_cancel₀ (mul_ne_zero (qfac_ne k) (qfac_ne (n-k)))
  calc
    _ = qc (n+1) k * qfac k * (qfac (n-k)*(1-X^(n+1-k))) := by ring
    _ = qfac (n+1) := by rw [←hb,hc]
    _ = qfac n*(1-X^(n+1)) := qfac_succ n
    _ = (qfac k * qfac (n-k)) * ((1-X^(n+1))*qc n k) := by rw [←hc₀]; ring

lemma qc_shift_bottom (n k : ℕ) (h : k+1 ≤ n) :
    qi (k+1) * qc n (k+1) = qi (n-k) * qc n k := by
  have he : n-k=(n-(k+1))+1 := by omega
  have hb : qfac (n-k) = qfac (n-(k+1))*(1-X^(n-k)) := by
    conv_lhs => rw [he,qfac_succ]
    rw [←he]
  have hc := qc_fac n (k+1) h
  have hc₀ := qc_fac n k (by omega)
  apply mul_left_cancel₀ (one_sub_pow_ne (k:=1) (by decide))
  simp only [pow_one]
  rw [← mul_assoc, ← mul_assoc, qi_geom_pos, qi_geom_pos]
  apply mul_left_cancel₀ (mul_ne_zero (qfac_ne k) (qfac_ne (n-(k+1))))
  calc
    _ = qc n (k+1) * (qfac k*(1-X^(k+1))) * qfac (n-(k+1)) := by ring
    _ = qfac n := by rw [←qfac_succ,hc]
    _ = qc n k * qfac k * qfac (n-k) := hc₀.symm
    _ = _ := by rw [hb]; ring

lemma qc_shift_bottom₂ (n k : ℕ) (h : k+2 ≤ n) :
    qi (k+1) * qi (k+2) * qc n (k+2) =
    qi (n-k) * qi (n-(k+1)) * qc n k := by
  have hs := qc_shift_bottom n (k+1) (by omega)
  have ht := qc_shift_bottom n k (by omega)
  calc
    _ = qi (k+1) * (qi (k+2) * qc n (k+2)) := by ring
    _ = qi (k+1) * (qi (n-(k+1)) * qc n (k+1)) := by rw [hs]
    _ = qi (n-(k+1)) * (qi (k+1) * qc n (k+1)) := by ring
    _ = _ := by rw [ht]; ring

lemma forest_match_qchoose (n : ℕ) (hn : 2 ≤ n) (F : Polynomial ℂ)
    (hF : qi (2*n+2)*F=qi (n+2)*qc (3*n+1) n)
    (z : ℂ) (hz : z^n = 1 ∨ z^(n+2)=1) :
    (qc (3*n) n - qc (3*n) (n-2)).eval z = F.eval z := by
  have hB := qc_shift_bottom₂ (3*n) (n-2) (by omega)
  have hB' :
      qi (2*n+1)*qi (2*n+2)*qc (3*n) (n-2) =
      qi n*qi (n-1)*qc (3*n) n := by
    rw [show (n-2)+2=n by omega, show 3*n-(n-2)=2*n+2 by omega,
      show 3*n-((n-2)+1)=2*n+1 by omega, show (n-2)+1=n-1 by omega] at hB
    linear_combination -hB
  have hA := qc_shift_top (3*n) n (by omega)
  rw [show 3*n+1-n=2*n+1 by omega] at hA
  have hA' :
      qi (2*n+1)*qi (2*n+2)*F=qi (n+2)*qi (3*n+1)*qc (3*n) n := by
    calc
      _ = qi (2*n+1)*(qi (2*n+2)*F) := by ring
      _ = qi (n+2)*(qi (2*n+1)*qc (3*n+1) n) := by rw [hF]; ring
      _ = _ := by rw [hA]; ring
  have he :
      qi (2*n+1)*qi (2*n+2)*(qc (3*n) n-qc (3*n) (n-2)-F) =
      (X-1)*(qi n*qi (n-1)*qi (n+2))*qc (3*n) n := by
    rw [mul_sub,mul_sub,hB',hA']
    calc
      _ = (qi (2*n+1)*qi (2*n+2)-qi n*qi (n-1)-qi (n+2)*qi (3*n+1))*qc (3*n) n := by ring
      _ = _ := by rw [qi_expr]
  have hx := qi_diff_zero (by omega : 0<n) he z hz
  rw [eval_sub,eval_sub] at hx
  simpa only [eval_sub] using sub_eq_zero.mp hx

lemma forest_match_one (F : Polynomial ℂ) (hF : qi 4*F=qi 3*qc 4 1) :
    qc 3 1 = F := by
  have hc : qc 4 1 = qi 4 := by
    simp [qc,qi_zero,qi_succ,pow_zero]
  have hc' : qc 3 1 = qi 3 := by
    simp [qc,qi_zero,qi_succ,pow_zero]
  have hne : qi 4 ≠ 0 := by
    intro q0
    have h := congrArg (Polynomial.eval (1:ℂ)) q0
    simp [qi_eval_one] at h
  rw [hc, mul_comm (qi 3)] at hF
  rw [hc']
  exact (mul_left_cancel₀ hne hF).symm

end Scratch424601

namespace Target424601
open Polynomial

abbrev Cells (n : ℕ) :=
  {p : Fin 2 × Fin (2 * n + 1) //
    (p.1.val = 0 ∧ 0 < p.2.val) ∨ (p.1.val = 1 ∧ p.2.val < n)}

def isStandard {n : ℕ} (T : Cells n ≃ Fin (3 * n)) : Prop :=
  ∀ a b : Cells n,
    ((a.val.1 = b.val.1 ∧ a.val.2 < b.val.2) ∨
      (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1)) → T a < T b

def majorIndex {n : ℕ} (T : Cells n ≃ Fin (3 * n)) : ℕ :=
  ∑ i : Fin (3 * n),
    if 0 < i.val ∧
      (T.symm ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val.1 <
        (T.symm i).val.1 then i.val else 0

open Classical in
noncomputable def tableauPolynomial (n : ℕ) : Polynomial ℂ :=
  ∑ T ∈ Finset.univ.filter isStandard, X ^ majorIndex (n := n) T

noncomputable def qInteger (n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range n, X ^ j

noncomputable def qChoose : ℕ → ℕ → Polynomial ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qChoose n (k + 1) + X ^ (n - k) * qChoose n k

set_option maxHeartbeats 1500000 in
theorem transfer_to_target 
    (h : ∀ n : ℕ, 0 < n →
        ∃ forest, qInteger (2*n+2)*forest = qInteger (n+2)*qChoose (3*n+1) n ∧
          ∀ z : ℂ, (z^n=1 ∨ z^(n+2)=1) → (tableauPolynomial n).eval z = forest.eval z) :
    type_of% @OMA.S_mo_424601.main := by
  intro n hn
  obtain ⟨F,hF,hZ⟩ := h n hn
  refine ⟨F, ?_, ?_⟩
  · convert hF using 2
    · rfl
    · rfl
    · generalize hM : 3*n+1 = m
      generalize hN : n = k
      clear hM hN hF hZ hn
      induction m generalizing k with
      | zero => cases k <;> rfl
      | succ m ih =>
        cases k with
        | zero => rfl
        | succ k =>
          change (_ + X^(m-k) * _) = (_ + X^(m-k) * _)
          congr 1
          · exact ih (k+1)
          · exact congrArg (fun x : Polynomial ℂ => X^(m-k)*x) (ih k)
  · exact hZ
end Target424601

namespace Target424601
open Scratch424601
lemma qc_bridge (m k : ℕ) : qChoose m k = qc m k := by
  induction m generalizing k with
  | zero => cases k <;> rfl
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [qChoose,qc,ih (k+1),ih k]

lemma qi_bridge (n : ℕ) : qInteger n = qi n := rfl

theorem solve_if_tableau_formula
    (co : ∀ n : ℕ, 0 < n →
      tableauPolynomial n =
        if 2 ≤ n then qc (3*n) n - qc (3*n) (n-2) else qc (3*n) n) :
    type_of% @OMA.S_mo_424601.main := by
  apply transfer_to_target
  intro n hn
  have fac := qc_fac (3*n+1) n (by omega)
  rw [show 3*n+1-n=2*n+1 by omega] at fac
  obtain ⟨F,hF⟩ := forest_dvd n fac
  refine ⟨F, ?_, ?_⟩
  · rw [qi_bridge,qi_bridge,qc_bridge]
    exact hF.symm
  · intro z hz
    rw [co n hn]
    by_cases h : 2≤n
    · rw [if_pos h]
      exact forest_match_qchoose n h F hF.symm z hz
    have H : n=1 := by omega
    subst n
    rw [if_neg (by decide : ¬ 2≤(1:ℕ))]
    exact congrArg (Polynomial.eval z) (forest_match_one F hF.symm)
end Target424601
open scoped BigOperators
namespace Weight424601
abbrev Fiber {α : Type*} (w : α → ℕ) (k : ℕ) := {x : α // w x = k}
noncomputable def series {α : Type*} (w : α → ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => (Nat.card (Fiber w k) : ℂ)

def fiberCongr {α β : Type*} {w : α → ℕ} {v : β → ℕ}
    (e : α ≃ β) (h : ∀ a, v (e a) = w a) (k : ℕ) : Fiber w k ≃ Fiber v k where
  toFun x := ⟨e x.val, (h x.val).trans x.property⟩
  invFun y := ⟨e.symm y.val, by rw [← h, e.apply_symm_apply, y.property]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

lemma series_congr {α β : Type*} {w : α → ℕ} {v : β → ℕ}
    (e : α ≃ β) (h : ∀ a, v (e a) = w a) : series w = series v := by
  ext k
  simp only [series,PowerSeries.coeff_mk]
  exact_mod_cast Nat.card_congr (fiberCongr e h k)

def prodFiber {α β : Type*} (w : α → ℕ) (v : β → ℕ) (k : ℕ) :
    Fiber (fun p : α × β => w p.1 + v p.2) k ≃
      Σ e : ↥(Finset.HasAntidiagonal.antidiagonal k), Fiber w e.val.1 × Fiber v e.val.2 where
  toFun p := ⟨⟨(w p.val.1,v p.val.2),Finset.HasAntidiagonal.mem_antidiagonal.mpr p.property⟩,
                ⟨⟨p.val.1,rfl⟩,⟨p.val.2,rfl⟩⟩⟩
  invFun p := ⟨(p.2.1.val,p.2.2.val),by
    simp only [p.2.1.property,p.2.2.property]
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp p.1.property⟩
  left_inv p := rfl
  right_inv p := by
    rcases p with ⟨⟨⟨i,j⟩,h⟩,⟨⟨a,ha⟩,⟨b,hb⟩⟩⟩
    change w a=i at ha
    change v b=j at hb
    subst i
    subst j
    rfl

lemma series_prod {α β : Type*} (w : α → ℕ) (v : β → ℕ)
    (hw : ∀ k, Finite (Fiber w k)) (hv : ∀ k, Finite (Fiber v k)) :
    series (fun p : α × β => w p.1 + v p.2) = series w * series v := by
  classical
  ext k
  let (e : ↥(Finset.HasAntidiagonal.antidiagonal k)) : Finite (Fiber w e.val.1) := hw _
  let (e : ↥(Finset.HasAntidiagonal.antidiagonal k)) : Finite (Fiber v e.val.2) := hv _
  let (e : ↥(Finset.HasAntidiagonal.antidiagonal k)) : Finite (Fiber w e.val.1 × Fiber v e.val.2) := inferInstance
  simp only [PowerSeries.coeff_mul,series,PowerSeries.coeff_mk]
  rw [Nat.card_congr (prodFiber w v k),Nat.card_sigma]
  simp only [Nat.cast_sum,Nat.card_prod,Nat.cast_mul]
  exact Finset.sum_coe_sort _ (fun e : ℕ×ℕ => (Nat.card (Fiber w e.1) : ℂ) * (Nat.card (Fiber v e.2) : ℂ))

lemma prodFinite {α β : Type*} (w : α → ℕ) (v : β → ℕ)
    (hw : ∀ k, Finite (Fiber w k)) (hv : ∀ k, Finite (Fiber v k)) (k : ℕ) :
    Finite (Fiber (fun p : α × β => w p.1 + v p.2) k) := by
  classical
  let (e : ↥(Finset.HasAntidiagonal.antidiagonal k)) : Finite (Fiber w e.val.1) := hw _
  let (e : ↥(Finset.HasAntidiagonal.antidiagonal k)) : Finite (Fiber v e.val.2) := hv _
  let (e : ↥(Finset.HasAntidiagonal.antidiagonal k)) : Finite (Fiber w e.val.1 × Fiber v e.val.2) := inferInstance
  exact Finite.of_injective _ (prodFiber w v k).injective

def sumFiber {α β : Type*} (w : α → ℕ) (v : β → ℕ) (k : ℕ) :
    Fiber (Sum.elim w v) k ≃ Fiber w k ⊕ Fiber v k where
  toFun
  | ⟨.inl a,ha⟩ => .inl ⟨a,ha⟩
  | ⟨.inr b,hb⟩ => .inr ⟨b,hb⟩
  invFun
  | .inl ⟨a,ha⟩ => ⟨.inl a,ha⟩
  | .inr ⟨b,hb⟩ => ⟨.inr b,hb⟩
  left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
  right_inv := by rintro (⟨_,_⟩|⟨_,_⟩) <;> rfl

lemma series_sum {α β : Type*} (w : α → ℕ) (v : β → ℕ)
    (hw : ∀ k, Finite (Fiber w k)) (hv : ∀ k, Finite (Fiber v k)) :
    series (Sum.elim w v) = series w + series v := by
  ext k
  let : Finite (Fiber w k) := hw k
  let : Finite (Fiber v k) := hv k
  simp only [map_add,series,PowerSeries.coeff_mk]
  rw [Nat.card_congr (sumFiber w v k),Nat.card_sum]
  push_cast
  rfl

noncomputable def geom (i : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k : ℕ => if i ∣ k then 1 else 0)

lemma geom_mul (i : ℕ) (hi : 0 < i) :
    (1-PowerSeries.X^i)*geom i = 1 := by
  ext d
  simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul',geom,PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  by_cases hd : d=0
  · subst d
    simp [show ¬i ≤ 0 by omega]
  rw [if_neg hd]
  by_cases h : i ≤ d
  · rw [if_pos h]
    simp [Nat.dvd_sub_iff_left h (dvd_refl i)]
  · rw [if_neg h,sub_zero]
    apply if_neg
    intro hh
    exact h (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hh)


abbrev Part (m : ℕ) := {v : Fin m → ℕ // Antitone v}

def partWeight {m : ℕ} (p : Part m) : ℕ := ∑ i, p.val i

def trimPart {m : ℕ} (p : Part (m+1)) : Part m :=
  ⟨fun i => p.val i.castSucc - p.val (Fin.last m),fun i j hij =>
    Nat.sub_le_sub_right (p.property (by exact hij)) _⟩

def addPart {m : ℕ} (p : Part m) (k : ℕ) : Part (m+1) :=
  ⟨Fin.snoc (fun i => p.val i+k) k,by
    intro i j hij
    induction j using Fin.lastCases with
    | last => 
      induction i using Fin.lastCases with
      | last => rfl
      | cast i => simp
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (by
          change m ≤ j.val at hij
          omega)
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact Nat.add_le_add_right (p.property hij) _⟩

def partSplit (m : ℕ) : Part (m+1) ≃ Part m × ℕ where
  toFun p := (trimPart p,p.val (Fin.last m))
  invFun q := addPart q.1 q.2
  left_inv p := by
    apply Subtype.ext
    funext i
    induction i using Fin.lastCases with
    | last => simp [addPart]
    | cast i =>
      have hi := p.property (Fin.le_last i.castSucc)
      simp [addPart,trimPart,Nat.sub_add_cancel hi]
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [addPart,trimPart]
    · simp [addPart]

lemma partSplit_weight (m : ℕ) (p : Part (m+1)) :
    partWeight (partSplit m p).1 + (m+1)*(partSplit m p).2 = partWeight p := by
  let k := p.val (Fin.last m)
  have he (i : Fin m) : p.val i.castSucc - k+k = p.val i.castSucc :=
    Nat.sub_add_cancel (p.property (Fin.le_last i.castSucc))
  change partWeight (trimPart p) + (m+1)*k = partWeight p
  unfold partWeight trimPart
  rw [Fin.sum_univ_castSucc p.val]
  change (∑ i : Fin m, (p.val i.castSucc-k))+(m+1)*k=(∑ i : Fin m, p.val i.castSucc)+k
  rw [show (m+1)*k=m*k+k by ring, ←add_assoc]
  congr 1
  calc
    _ = (∑ i : Fin m, (p.val i.castSucc-k))+(∑ _i : Fin m, k) := by simp
    _ = ∑ i : Fin m, (p.val i.castSucc-k+k) := by rw [Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl fun i _ => he i

def listsToPart (m : ℕ) (a : {a : List ℕ // a.length=m ∧ a.Pairwise (· ≥ ·)}) :
    Part m :=
  ⟨fun i=>a.val[i.val]'(by rw [a.property.1]; exact i.isLt),by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp a.property.2 i.val j.val
        (by rw [a.property.1]; exact i.isLt) (by rw [a.property.1]; exact j.isLt) hij⟩

def partToLists (m : ℕ) (p : Part m) :
    {a : List ℕ // a.length=m ∧ a.Pairwise (· ≥ ·)} :=
  ⟨List.ofFn p.val,by
    refine ⟨List.length_ofFn,?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact p.property (by exact Nat.le_of_lt hij)⟩

def partListEquiv (m : ℕ) :
    {a : List ℕ // a.length=m ∧ a.Pairwise (· ≥ ·)} ≃ Part m where
  toFun := listsToPart m
  invFun := partToLists m
  left_inv a := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [partToLists,a.property.1]
    · intro i h₁ h₂
      simp [partToLists,listsToPart]
  right_inv p := by
    apply Subtype.ext
    funext i
    simp [partToLists,listsToPart]

lemma partListEquiv_weight {m : ℕ} (a : {a : List ℕ // a.length=m ∧ a.Pairwise (· ≥ ·)}) :
    partWeight (partListEquiv m a) = a.val.sum := by
  have ha := congrArg Subtype.val ((partListEquiv m).symm_apply_apply a)
  change List.ofFn ((partListEquiv m a).val) = a.val at ha
  simpa [partWeight,List.sum_ofFn] using congrArg List.sum ha



lemma scalar_nonempty (i : ℕ) (k : ℕ) :
    Nonempty (Fiber (fun x : ℕ => i*x) k) ↔ i∣k := by
  constructor
  · rintro ⟨⟨a,ha⟩⟩
    exact ⟨a,ha.symm⟩
  · rintro ⟨a,ha⟩
    exact ⟨⟨a,ha.symm⟩⟩

lemma scalar_subsingleton (i : ℕ) (hi : 0 < i) (k : ℕ) :
    Subsingleton (Fiber (fun x : ℕ => i*x) k) := by
  refine ⟨fun a b => Subtype.ext (?_ : a.val=b.val)⟩
  apply Nat.eq_of_mul_eq_mul_left hi
  exact a.property.trans b.property.symm

lemma scalar_finite (i : ℕ) (hi : 0 < i) (k : ℕ) :
    Finite (Fiber (fun x : ℕ => i*x) k) := by
  let : Subsingleton (Fiber (fun x : ℕ => i*x) k) := scalar_subsingleton i hi k
  infer_instance

lemma series_scalar (i : ℕ) (hi : 0 < i) :
    series (fun x : ℕ => i*x) = geom i := by
  ext k
  simp only [series,geom,PowerSeries.coeff_mk]
  by_cases hk : i∣k
  · let : Nonempty (Fiber (fun x : ℕ => i*x) k) := (scalar_nonempty i k).2 hk
    let : Subsingleton (Fiber (fun x : ℕ => i*x) k) := scalar_subsingleton i hi k
    simp [hk,Nat.card_unique]
  · let : IsEmpty (Fiber (fun x : ℕ => i*x) k) :=
      not_nonempty_iff.mp (mt (scalar_nonempty i k).1 hk)
    simp [hk]

lemma part_finite (m k : ℕ) : Finite (Fiber (@partWeight m) k) := by
  classical
  apply Finite.of_injective (f:=fun a i => (⟨a.val.val i,by
    have hg : a.val.val i ≤ partWeight a.val := Finset.single_le_sum (f:=a.val.val)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ _)
    rw [a.property] at hg
    omega⟩ : Fin (k+1)))
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

lemma series_part_zero : series (@partWeight 0) = 1 := by
  ext k
  simp only [series,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  have h (x : Part 0) : partWeight x=0 := by simp [partWeight]
  by_cases hk : k=0
  · subst k
    let x : Part 0 := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
    let : Nonempty (Fiber (@partWeight 0) 0) := ⟨⟨x,h x⟩⟩
    let : Subsingleton (Fiber (@partWeight 0) 0) := ⟨fun a b => by
      apply Subtype.ext; apply Subtype.ext; funext i; exact Fin.elim0 i⟩
    rw [Nat.card_unique, Nat.cast_one, if_pos rfl]
  · let : IsEmpty (Fiber (@partWeight 0) k) := ⟨fun x => hk (x.property.symm.trans (h x.val))⟩
    simp [hk]

lemma series_part_succ (m : ℕ) :
    series (@partWeight (m+1)) = series (@partWeight m)*geom (m+1) := by
  rw [series_congr (v:=fun p : Part m × ℕ => partWeight p.1 + (m+1)*p.2)
      (partSplit m) (partSplit_weight m),
      series_prod _ _ (part_finite m) (scalar_finite (m+1) (by omega)),
      series_scalar (m+1) (by omega)]

noncomputable def denom (m : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range m, (1-PowerSeries.X^(i+1))

lemma denom_series_part (m : ℕ) : denom m * series (@partWeight m) = 1 := by
  induction m with
  | zero => simp [denom,series_part_zero]
  | succ m ih =>
    have hd : denom (m+1)=denom m*(1-PowerSeries.X^(m+1)) := by
      simp [denom,Finset.prod_range_succ]
    rw [hd,series_part_succ]
    rw [mul_mul_mul_comm,ih,geom_mul (m+1) (by omega),one_mul]
end Weight424601

namespace Weight424601
open Polynomial
lemma series_finite_poly {α : Type*} [Fintype α] (w : α → ℕ) :
    series w = ((∑ a : α, X^(w a) : Polynomial ℂ) : PowerSeries ℂ) := by
  classical
  ext k
  simp only [series,PowerSeries.coeff_mk,Polynomial.coeff_coe,finsetSum_coeff,
    Polynomial.coeff_X_pow, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype, Finset.sum_ite, Finset.sum_const_zero,add_zero,Finset.sum_const]
  simp [eq_comm]

lemma denom_coe (m : ℕ) : (Scratch424601.qfac m : PowerSeries ℂ) = denom m := by
  induction m with
  | zero => simp [Scratch424601.qfac_zero,denom]
  | succ m ih =>
    rw [Scratch424601.qfac_succ, Polynomial.coe_mul,ih]
    simp [denom,Finset.prod_range_succ]

lemma qcount_of_product (a b : ℕ) (S : PowerSeries ℂ)
    (h : denom a * denom b * S = 1) :
    denom (a+b)*S = (Scratch424601.qc (a+b) b : PowerSeries ℂ) := by
  have hh := Scratch424601.qc_fac (a+b) b (by omega)
  rw [show a+b-b=a by omega] at hh
  have he := congrArg (fun x : Polynomial ℂ => (x : PowerSeries ℂ)) hh
  simp only [Polynomial.coe_mul,denom_coe] at he
  rw [←he]
  calc
    _ = (Scratch424601.qc (a+b) b : PowerSeries ℂ) * (denom a*denom b*S) := by ring
    _ = _ := by rw [h,mul_one]

end Weight424601
namespace Scratch424601
def switchRows (a b : List ℕ) (i : ℕ) : List ℕ × List ℕ :=
  (b.take (i+2) ++ a.drop i, a.take i ++ b.drop (i+2))

lemma switchRows_length (a b : List ℕ) {i : ℕ} (ha : i ≤ a.length) (hb : i+2 ≤ b.length) :
    (switchRows a b i).1.length = a.length+2 ∧
    (switchRows a b i).2.length = b.length-2 := by
  simp only [switchRows, List.length_append, List.length_take, List.length_drop,
    min_eq_left ha, min_eq_left hb]
  omega

lemma switchRows_sum (a b : List ℕ) (i : ℕ) :
    (switchRows a b i).1.sum + (switchRows a b i).2.sum = a.sum + b.sum := by
  have ha := congrArg List.sum (List.take_append_drop i a)
  have hb := congrArg List.sum (List.take_append_drop (i+2) b)
  simp only [switchRows, List.sum_append] at *
  omega

lemma switchRows_involution (a b : List ℕ) {i : ℕ} (ha : i ≤ a.length) (hb : i+2 ≤ b.length) :
    let (a',b') := switchRows a b i
    (b'.take i ++ a'.drop (i+2), a'.take (i+2) ++ b'.drop i) = (a,b) := by
  simp only [switchRows]
  have hA : (a.take i).length = i := by simp [Nat.min_eq_left ha]
  have hB : (b.take (i+2)).length = i+2 := by simp [Nat.min_eq_left hb]
  rw [List.take_left' hA, List.drop_left' hB, List.take_left' hB, List.drop_left' hA,
    List.take_append_drop, List.take_append_drop]
def DecRow (a : List ℕ) : Prop := a.Pairwise (· ≥ ·)

lemma decRow_get {a : List ℕ} (h : DecRow a) {i j : ℕ}
    (hij : i ≤ j) (hj : j < a.length) : a[j] ≤ a[i]'(lt_of_le_of_lt hij hj) := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp h i j (by omega) hj hij

lemma head_le_take {a : List ℕ} (h : DecRow a) {i : ℕ} (hi : i < a.length)
    {j : ℕ} (hj : j ≤ i) : a[i] ≤ a[j]'(lt_of_le_of_lt hj hi) :=
  decRow_get h hj hi

lemma switchRows_sorted (a b : List ℕ) {i : ℕ} (ha : i < a.length) (hb : i+2 ≤ b.length)
    (hA : DecRow a) (hB : DecRow b)
    (hbad : a[i] ≤ b[i+1]'(by omega))
    (hfirst : ∀ j (hj : j < i), b[j+1]'(by omega) < a[j]'(by omega)) :
    DecRow (switchRows a b i).1 ∧ DecRow (switchRows a b i).2 := by
  constructor
  · refine List.pairwise_append.mpr ⟨hB.take, hA.drop, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.getElem_take, List.getElem_drop]
    have hu' : u ≤ i+1 := by rw [List.length_take] at hu; omega
    have hv' : i+v < a.length := by rw [List.length_drop] at hv; omega
    exact (decRow_get hA (by omega : i ≤ i+v) hv').trans
      (hbad.trans (decRow_get hB hu' (by omega)))
  · refine List.pairwise_append.mpr ⟨hA.take, hB.drop, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.getElem_take, List.getElem_drop]
    have hu' : u < i := by rw [List.length_take] at hu; omega
    have hv' : i+2+v < b.length := by rw [List.length_drop] at hv; omega
    exact (decRow_get hB (by omega : u+1 ≤ i+2+v) hv').trans (le_of_lt (hfirst u hu'))

def undoRows (l s : List ℕ) (i : ℕ) : List ℕ × List ℕ :=
  (s.take i ++ l.drop (i+2), l.take (i+2) ++ s.drop i)

lemma undoRows_sorted (l s : List ℕ) {i : ℕ} (hl : i+2 ≤ l.length)
    (hL : DecRow l) (hS : DecRow s) (hs : i ≤ s.length)
    (hstop : ∀ hi : i < s.length, s[i]'hi ≤ l[i+1]'(by omega))
    (hfirst : ∀ j (hj : j < i), l[j+1]'(by omega) < s[j]'(by omega)) :
    DecRow (undoRows l s i).1 ∧ DecRow (undoRows l s i).2 := by
  constructor
  · refine List.pairwise_append.mpr ⟨hS.take, hL.drop, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.getElem_take,List.getElem_drop]
    have hu' : u < i := by rw [List.length_take] at hu; omega
    have hv' : i+2+v < l.length := by rw [List.length_drop] at hv; omega
    exact (decRow_get hL (by omega : u+1 ≤ i+2+v) hv').trans (le_of_lt (hfirst u hu'))
  · refine List.pairwise_append.mpr ⟨hL.take, hS.drop, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.getElem_take,List.getElem_drop]
    have hu' : u ≤ i+1 := by rw [List.length_take] at hu; omega
    have hv' : i+v < s.length := by rw [List.length_drop] at hv; omega
    exact (decRow_get hS (by omega : i ≤ i+v) hv').trans
      ((hstop (by omega)).trans (decRow_get hL hu' (by omega)))

lemma undoRows_lengths (l s : List ℕ) {i : ℕ} (hl : i+2 ≤ l.length) (hs : i ≤ s.length) :
    (undoRows l s i).1.length = l.length-2 ∧
    (undoRows l s i).2.length = s.length+2 := by
  simpa [undoRows,switchRows,Prod.swap] using
    And.symm (switchRows_length s l hs hl)

lemma switchRows_prefix (a b : List ℕ) {i j : ℕ} (ha : i ≤ a.length) (hb : i+2 ≤ b.length)
    (hj : j < i) (hL : j+1 < (switchRows a b i).1.length)
    (hS : j < (switchRows a b i).2.length) :
    (switchRows a b i).1[j+1] = b[j+1]'(by omega) ∧
    (switchRows a b i).2[j] = a[j]'(by omega) := by
  constructor
  · simp only [switchRows]
    rw [List.getElem_append_left, List.getElem_take]
    simp only [List.length_take, min_eq_left hb]
    omega
  · simp only [switchRows]
    rw [List.getElem_append_left, List.getElem_take]
    simp only [List.length_take, min_eq_left ha]
    exact hj

lemma switchRows_cut (a b : List ℕ) {i : ℕ} (ha : i < a.length) (hb : i+2 < b.length)
    (hL : i+1 < (switchRows a b i).1.length)
    (hS : i < (switchRows a b i).2.length) :
    (switchRows a b i).1[i+1] = b[i+1]'(by omega) ∧
    (switchRows a b i).2[i] = b[i+2] := by
  constructor
  · simp only [switchRows]
    rw [List.getElem_append_left, List.getElem_take]
    simp [Nat.min_eq_left (by omega : i+2 ≤ b.length)]
  · simp only [switchRows]
    have hlen : (a.take i).length = i := by simp [Nat.min_eq_left ha.le]
    rw [List.getElem_append_right (by rw [hlen]), List.getElem_drop]
    simp [hlen]

lemma undoRows_bad (l s : List ℕ) {i : ℕ} (hl : i+2 < l.length) (hs : i ≤ s.length)
    (hA : i < (undoRows l s i).1.length)
    (hB : i+1 < (undoRows l s i).2.length)
    (hL : DecRow l) :
    (undoRows l s i).1[i] ≤ (undoRows l s i).2[i+1] := by
  simp only [undoRows]
  have hlenS : (s.take i).length = i := by simp [Nat.min_eq_left hs]
  have hlenL : (l.take (i+2)).length = i+2 := by simp [Nat.min_eq_left hl.le]
  rw [List.getElem_append_right (by rw [hlenS]), List.getElem_append_left (by rw [hlenL]; omega),
    List.getElem_take,List.getElem_drop]
  simpa [hlenS] using decRow_get hL (by omega : i+1 ≤ i+2) hl

def BadAt (a b : List ℕ) (i : ℕ) : Prop :=
  ∃ (ha : i < a.length) (hb : i+1 < b.length), a[i] ≤ b[i+1]

def CutAt (l s : List ℕ) (i : ℕ) : Prop :=
  i = s.length ∨ ∃ (hl : i+1 < l.length) (hs : i < s.length), s[i] ≤ l[i+1]

lemma cut_le_length {l s : List ℕ} {i : ℕ} (h : CutAt l s i) : i ≤ s.length := by
  rcases h with h | ⟨_,h,_⟩ <;> omega

lemma switchRows_firstCut (a b : List ℕ) {i : ℕ} (hB : DecRow b) (hbad : BadAt a b i)
    (hfirst : ∀ j < i, ¬ BadAt a b j) :
    let (l,s) := switchRows a b i
    CutAt l s i ∧ ∀ j < i, ¬ CutAt l s j := by
  obtain ⟨ha,hb,hv⟩ := hbad
  have lens := switchRows_length a b ha.le (by omega : i+2 ≤ b.length)
  dsimp only
  constructor
  · by_cases hi : i+2=b.length
    · exact Or.inl (by omega)
    have hL : i+1 < (switchRows a b i).1.length := by omega
    have hS : i < (switchRows a b i).2.length := by omega
    have hh := switchRows_cut a b ha (by omega : i+2 < b.length) hL hS
    refine Or.inr ⟨hL,hS,?_⟩
    rw [hh.1,hh.2]
    exact decRow_get hB (by omega : i+1 ≤ i+2) (by omega)
  · intro j hj hcut
    rcases hcut with he | ⟨hL,hS,hineq⟩
    · omega
    have hp := switchRows_prefix a b ha.le (by omega : i+2 ≤ b.length) hj hL hS
    rw [hp.1,hp.2] at hineq
    exact hfirst j hj ⟨by omega,by omega,hineq⟩
lemma undoRows_involution (l s : List ℕ) {i : ℕ} (hl : i+2 ≤ l.length) (hs : i ≤ s.length) :
    switchRows (undoRows l s i).1 (undoRows l s i).2 i = (l,s) := by
  simpa [undoRows,switchRows,Prod.swap] using congrArg Prod.swap (switchRows_involution s l hs hl)

lemma undoRows_prefix (l s : List ℕ) {i j : ℕ} (hl : i+2 ≤ l.length) (hs : i ≤ s.length)
    (hj : j < i) (hA : j < (undoRows l s i).1.length)
    (hB : j+1 < (undoRows l s i).2.length) :
    (undoRows l s i).1[j] = s[j]'(by omega) ∧
    (undoRows l s i).2[j+1] = l[j+1]'(by omega) := by
  simpa [undoRows,switchRows] using
    And.symm (switchRows_prefix s l hs hl hj
      (show j+1 < (switchRows s l i).1.length from hB)
      (show j < (switchRows s l i).2.length from hA))

lemma undoRows_firstBad (l s : List ℕ) {i : ℕ} (hl : i+2 < l.length)
    (hL : DecRow l) (hc : CutAt l s i) (hfirst : ∀ j < i, ¬ CutAt l s j) :
    let (a,b) := undoRows l s i
    BadAt a b i ∧ ∀ j < i, ¬ BadAt a b j := by
  have hs := cut_le_length hc
  have hlen := undoRows_lengths l s hl.le hs
  dsimp only
  constructor
  · have hA : i < (undoRows l s i).1.length := by omega
    have hB : i+1 < (undoRows l s i).2.length := by omega
    exact ⟨hA,hB,undoRows_bad l s hl hs hA hB hL⟩
  · intro j hj hbad
    obtain ⟨hA,hB,hineq⟩ := hbad
    have he := undoRows_prefix l s hl.le hs hj hA hB
    rw [he.1,he.2] at hineq
    exact hfirst j hj (Or.inr ⟨by omega,by omega,hineq⟩)

structure Rows (m n : ℕ) where
  a : List ℕ
  b : List ℕ
  a_len : a.length = m
  b_len : b.length = n
  a_dec : DecRow a
  b_dec : DecRow b

def BadRows (m n : ℕ) := {p : Rows m n // ∃ i, BadAt p.a p.b i}

lemma rows_ext {m n : ℕ} {u v : Rows m n} (h : (u.a,u.b) = (v.a,v.b)) : u=v := by
  cases u
  cases v
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
  subst_vars
  rfl

lemma find_eq_first {P : ℕ → Prop} [DecidablePred P] (h : ∃ i, P i) {i : ℕ}
    (hi : P i) (hprior : ∀ j < i, ¬ P j) : Nat.find h = i := by
  refine le_antisymm (Nat.find_min' h hi) (le_of_not_gt ?_)
  intro hin
  exact hprior _ hin (Nat.find_spec h)

lemma cut_exists (l s : List ℕ) : ∃ i, CutAt l s i := ⟨s.length,Or.inl rfl⟩

noncomputable def reflect {m n : ℕ} (p : BadRows m n) : Rows (m+2) (n-2) := by
  classical
  let i := Nat.find p.property
  have hbad : BadAt p.val.a p.val.b i := Nat.find_spec p.property
  have ha : i < p.val.a.length := by obtain ⟨h,_,_⟩ := hbad; exact h
  have hb : i+1 < p.val.b.length := by obtain ⟨_,h,_⟩ := hbad; exact h
  have hv : p.val.a[i] ≤ p.val.b[i+1] := by obtain ⟨_,_,h⟩ := hbad; exact h
  have hLen := switchRows_length p.val.a p.val.b ha.le (by omega : i+2 ≤ p.val.b.length)
  have hSort := switchRows_sorted p.val.a p.val.b ha (by omega : i+2 ≤ p.val.b.length)
    p.val.a_dec p.val.b_dec hv (fun j hj => by
      exact lt_of_not_ge (fun hh => Nat.find_min p.property hj ⟨by omega,by omega,hh⟩))
  exact ⟨(switchRows p.val.a p.val.b i).1,(switchRows p.val.a p.val.b i).2,
    hLen.1.trans (congrArg (fun x : ℕ => x+2) p.val.a_len),
    hLen.2.trans (congrArg (fun x : ℕ => x-2) p.val.b_len),hSort.1,hSort.2⟩

noncomputable def unreflect {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m+1)
    (p : Rows (m+2) (n-2)) : BadRows m n := by
  classical
  let he := cut_exists p.a p.b
  let i := Nat.find he
  have hcut : CutAt p.a p.b i := Nat.find_spec he
  have hs : i ≤ p.b.length := cut_le_length hcut
  have hpa := p.a_len
  have hpb := p.b_len
  have hl : i+2 < p.a.length := by omega
  have hLen := undoRows_lengths p.a p.b hl.le hs
  have hfirst : ∀ j < i, ¬ CutAt p.a p.b j := fun _ h => Nat.find_min he h
  have hSort := undoRows_sorted p.a p.b hl.le p.a_dec p.b_dec hs
    (fun hi => by
      rcases hcut with he | ⟨_,_,h⟩
      · omega
      · exact h)
    (fun j hj => lt_of_not_ge (fun hh => hfirst j hj (Or.inr ⟨by omega,by omega,hh⟩)))
  have hb := (undoRows_firstBad p.a p.b hl p.a_dec hcut hfirst).1
  exact ⟨⟨(undoRows p.a p.b i).1,(undoRows p.a p.b i).2,
    by omega,by omega,hSort.1,hSort.2⟩,⟨i,hb⟩⟩

noncomputable def reflectedEquiv (m n : ℕ) (hn : 2 ≤ n) (hm : n ≤ m+1) :
    BadRows m n ≃ Rows (m+2) (n-2) := by
  classical
  refine ⟨reflect, unreflect hn hm, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply rows_ext
    let i := Nat.find p.property
    have hi : BadAt p.val.a p.val.b i := Nat.find_spec p.property
    have hF := switchRows_firstCut p.val.a p.val.b p.val.b_dec hi
      (fun j hj => Nat.find_min p.property hj)
    let L := (reflect p).a
    let S := (reflect p).b
    have hF' : CutAt L S i ∧ ∀ j < i, ¬ CutAt L S j := hF
    have hfind := find_eq_first (cut_exists L S) hF'.1 hF'.2
    change undoRows L S (Nat.find (cut_exists L S)) = (p.val.a,p.val.b)
    rw [hfind]
    obtain ⟨ha,hb,_⟩ := hi
    exact switchRows_involution p.val.a p.val.b ha.le (by omega)
  · intro p
    apply rows_ext
    let i := Nat.find (cut_exists p.a p.b)
    have hc : CutAt p.a p.b i := Nat.find_spec (cut_exists p.a p.b)
    have hs := cut_le_length hc
    have hap := p.a_len
    have hbp := p.b_len
    have hl : i+2 < p.a.length := by omega
    let A := (unreflect hn hm p).val.a
    let B := (unreflect hn hm p).val.b
    have hF : BadAt A B i ∧ ∀ j < i, ¬ BadAt A B j :=
      undoRows_firstBad p.a p.b hl p.a_dec hc (fun j hj => Nat.find_min (cut_exists p.a p.b) hj)
    have hfind := find_eq_first (unreflect hn hm p).property hF.1 hF.2
    change switchRows A B (Nat.find (unreflect hn hm p).property) = (p.a,p.b)
    rw [hfind]
    exact undoRows_involution p.a p.b hl.le hs

lemma reflectedEquiv_weight {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m+1) (p : BadRows m n) :
    (reflectedEquiv m n hn hm p).a.sum + (reflectedEquiv m n hn hm p).b.sum =
      p.val.a.sum+p.val.b.sum := by
  classical
  exact switchRows_sum p.val.a p.val.b (Nat.find p.property)

end Scratch424601
namespace Weight424601
open Scratch424601

def rowsPartsEquiv (m n : ℕ) : Rows m n ≃ Part m × Part n where
  toFun p := (partListEquiv m ⟨p.a,p.a_len,p.a_dec⟩,partListEquiv n ⟨p.b,p.b_len,p.b_dec⟩)
  invFun q :=
    let a := (partListEquiv m).symm q.1
    let b := (partListEquiv n).symm q.2
    ⟨a.val,b.val,a.property.1,b.property.1,a.property.2,b.property.2⟩
  left_inv p := by
    apply rows_ext
    simp [Equiv.symm_apply_apply]
  right_inv q := by
    apply Prod.ext <;> simp [Equiv.apply_symm_apply]

def rowsWeight {m n : ℕ} (p : Rows m n) : ℕ := p.a.sum+p.b.sum

lemma rowsPartsWeight {m n : ℕ} (p : Rows m n) :
    partWeight (rowsPartsEquiv m n p).1 + partWeight (rowsPartsEquiv m n p).2 =
      rowsWeight p := by
  change partWeight (partListEquiv m ⟨p.a,p.a_len,p.a_dec⟩) +
    partWeight (partListEquiv n ⟨p.b,p.b_len,p.b_dec⟩) = _
  rw [partListEquiv_weight,partListEquiv_weight]
  rfl

lemma rowsFinite (m n k : ℕ) : Finite (Fiber (@rowsWeight m n) k) := by
  let : Finite (Fiber (fun p : Part m × Part n => partWeight p.1 + partWeight p.2) k) :=
    prodFinite _ _ (part_finite m) (part_finite n) k
  exact Finite.of_injective _ (fiberCongr (v:=fun p : Part m × Part n => partWeight p.1 + partWeight p.2) (rowsPartsEquiv m n) rowsPartsWeight k).injective

lemma rowsSeries (m n : ℕ) :
    series (@rowsWeight m n) = series (@partWeight m)*series (@partWeight n) := by
  rw [series_congr (v:=fun p : Part m × Part n => partWeight p.1+partWeight p.2)
      (rowsPartsEquiv m n) rowsPartsWeight,
    series_prod _ _ (part_finite _) (part_finite _)]

lemma denom_rows (m n : ℕ) : denom m * denom n * series (@rowsWeight m n) = 1 := by
  rw [rowsSeries, mul_mul_mul_comm,denom_series_part,denom_series_part,one_mul]

def GoodRows (m n : ℕ) := {p : Rows m n // ¬∃ i, BadAt p.a p.b i}

lemma goodFinite (m n k : ℕ) :
    Finite (Fiber (fun p : GoodRows m n => rowsWeight p.val) k) := by
  let : Finite (Fiber (@rowsWeight m n) k) := rowsFinite m n k
  exact Finite.of_injective
    (fun p : Fiber (fun p : GoodRows m n => rowsWeight p.val) k =>
      (⟨p.val.val,p.property⟩ : Fiber (@rowsWeight m n) k))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : Fiber (@rowsWeight m n) k => z.val) h)))

lemma badFinite (m n k : ℕ) :
    Finite (Fiber (fun p : BadRows m n => rowsWeight p.val) k) := by
  let : Finite (Fiber (@rowsWeight m n) k) := rowsFinite m n k
  exact Finite.of_injective
    (fun p : Fiber (fun p : BadRows m n => rowsWeight p.val) k =>
      (⟨p.val.val,p.property⟩ : Fiber (@rowsWeight m n) k))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : Fiber (@rowsWeight m n) k => z.val) h)))

lemma goodBadSeries (m n : ℕ) :
    series (@rowsWeight m n) =
      series (fun p : BadRows m n => rowsWeight p.val) +
      series (fun p : GoodRows m n => rowsWeight p.val) := by
  classical
  let e : BadRows m n ⊕ GoodRows m n ≃ Rows m n := Equiv.sumCompl (fun p : Rows m n => ∃ i,BadAt p.a p.b i)
  have he (p : BadRows m n ⊕ GoodRows m n) :
      rowsWeight (e p) = (Sum.elim (fun t : BadRows m n => rowsWeight t.val)
        (fun t : GoodRows m n => rowsWeight t.val)) p := by cases p <;> rfl
  rw [← series_congr e he,series_sum _ _ (badFinite m n) (goodFinite m n)]

lemma reflectedSeries (m n : ℕ) (hn : 2 ≤ n) (hm : n ≤ m+1) :
    series (fun p : BadRows m n => rowsWeight p.val) = series (@rowsWeight (m+2) (n-2)) :=
  series_congr (reflectedEquiv m n hn hm) (reflectedEquiv_weight hn hm)

lemma good_oneSeries (m : ℕ) :
    series (fun p : GoodRows m 1 => rowsWeight p.val) = series (@rowsWeight m 1) := by
  have hb (p : Rows m 1) : ¬∃ i,BadAt p.a p.b i := by
    rintro ⟨i,_,hi,_⟩
    rw [p.b_len] at hi
    omega
  let e : GoodRows m 1 ≃ Rows m 1 :=
    ⟨Subtype.val, fun p => ⟨p,hb p⟩, fun p => Subtype.ext rfl, fun p => rfl⟩
  exact series_congr e (fun _ => rfl)
end Weight424601
namespace Scratch424601
lemma binary_crossing (r : ℕ → Bool) {i j : ℕ} (hij : i < j)
    (hi : r i = false) (hj : r j = true) :
    ∃ t, i ≤ t ∧ t < j ∧ r t = false ∧ r (t+1) = true := by
  let L := j-i
  have hh : j-i ≤ L := le_rfl
  clear_value L
  induction L generalizing i j with
  | zero => omega
  | succ L ih =>
    cases ht : r (i+1) with
    | true => exact ⟨i, le_rfl, hij, hi, ht⟩
    | false =>
      have hnext : i+1 < j := by
        by_contra! h
        have hEq : i+1=j := by omega
        rw [hEq,hj] at ht
        contradiction
      obtain ⟨t,ht₁,ht₂,ht₃,ht₄⟩ := ih hnext ht hj (by omega)
      exact ⟨t,by omega,ht₂,ht₃,ht₄⟩

lemma crossing_label_lt (r : ℕ → Bool) (c : ℕ → ℕ) {i j : ℕ}
    (hij : i < j) (hi : r i = false) (hj : r j = true)
    (hmono : Antitone c)
    (hstrict : ∀ t, i ≤ t → t < j → r t=false → r (t+1)=true → c (t+1)<c t) :
    c j < c i := by
  obtain ⟨t,hti,htj,hf,ht⟩ := binary_crossing r hij hi hj
  exact lt_of_le_of_lt (hmono (by omega : t+1≤j)) (lt_of_lt_of_le (hstrict t hti htj hf ht) (hmono hti))

lemma sum_labels_eq (c : ℕ → ℕ) (hc : Antitone c) (m : ℕ) :
    ∑ i ∈ Finset.range m, c i
    = (∑ i ∈ Finset.range m, (i+1)*(c i-c (i+1))) + m*c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h : c m=(c m-c (m+1))+c (m+1) :=
      (Nat.sub_add_cancel (hc (by omega : m ≤ m+1))).symm
    calc
      _ = (∑ i ∈ Finset.range m, (i+1)*(c i-c (i+1))) + (m+1)*c m := by ring
      _ = (∑ i ∈ Finset.range m, (i+1)*(c i-c (i+1))) + (m+1)*((c m-c (m+1))+c (m+1)) :=
        congrArg (fun x => (∑ i ∈ Finset.range m, (i+1)*(c i-c (i+1))) + (m+1)*x) h
      _ = _ := by ring
end Scratch424601
namespace Target424601
def cellTop {n : ℕ} (i : Fin (2*n)) : Cells n :=
  ⟨(0,⟨i.val+1,by omega⟩),Or.inl ⟨rfl,by change 0 < i.val+1; omega⟩⟩

def cellBot {n : ℕ} (i : Fin n) : Cells n :=
  ⟨(1,⟨i.val,by omega⟩),Or.inr ⟨rfl,i.isLt⟩⟩

lemma top_row {n : ℕ} (i : Fin (2*n)) : (cellTop i).val.1 = 0 := rfl
lemma bot_row {n : ℕ} (i : Fin n) : (cellBot i).val.1 = 1 := rfl
lemma top_col {n : ℕ} (i : Fin (2*n)) : (cellTop i).val.2.val = i.val+1 := rfl
lemma bot_col {n : ℕ} (i : Fin n) : (cellBot i).val.2.val = i.val := rfl

def splitCell {n : ℕ} (c : Cells n) : Fin (2*n) ⊕ Fin n :=
  if h : c.val.1.val = 0 then
    .inl ⟨c.val.2.val-1,by omega⟩
  else
    .inr ⟨c.val.2.val,by
      rcases c.property with ⟨h0,_⟩ | ⟨_,h1⟩
      · exact (h h0).elim
      · exact h1⟩

def cellsEquiv (n : ℕ) : (Fin (2*n) ⊕ Fin n) ≃ Cells n where
  toFun := Sum.elim cellTop cellBot
  invFun := splitCell
  left_inv := by
    rintro (i|i)
    · simp [cellTop,splitCell]
    · simp [cellBot,splitCell]
  right_inv := by
    intro c
    by_cases h : c.val.1.val = 0
    · simp only [splitCell,dif_pos h,Sum.elim_inl]
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        exact h.symm
      · apply Fin.ext
        have hpos : 0 < c.val.2.val := by
          rcases c.property with ⟨_,hp⟩ | ⟨h1,_⟩
          · exact hp
          · omega
        change c.val.2.val-1+1=c.val.2.val
        omega
    · simp only [splitCell,dif_neg h,Sum.elim_inr]
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        have h1 : c.val.1.val = 1 := by
          rcases c.property with ⟨h0,_⟩|⟨hh,_⟩
          · contradiction
          · exact hh
        exact h1.symm
      · rfl

lemma cardCells (n : ℕ) : Fintype.card (Cells n) = 3*n := by
  classical
  rw [←Fintype.card_congr (cellsEquiv n),Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega


abbrev CellKey (n : ℕ) := ℕᵒᵈ ×ₗ ((Fin 2)ᵒᵈ ×ₗ Fin (2*n+1))

def key {n : ℕ} (f : Cells n → ℕ) (c : Cells n) : CellKey n :=
  toLex (OrderDual.toDual (f c),toLex (OrderDual.toDual c.val.1,c.val.2))

lemma key_inj {n : ℕ} (f : Cells n → ℕ) : Function.Injective (key f) := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun z : CellKey n => (OrderDual.ofDual (ofLex (ofLex z).2).1,(ofLex (ofLex z).2).2)) h

lemma key_lt {n : ℕ} (f : Cells n → ℕ) (a b : Cells n) :
    key f a < key f b ↔ f b < f a ∨ (f a=f b ∧
      (b.val.1<a.val.1 ∨ (a.val.1=b.val.1 ∧ a.val.2<b.val.2))) := by
  change toLex (_,toLex (_,_)) < toLex (_,toLex (_,_)) ↔ _
  rw [Prod.Lex.toLex_lt_toLex,Prod.Lex.toLex_lt_toLex]
  rfl

noncomputable def keyRangeEquiv {n : ℕ} (f : Cells n → ℕ) :
    Cells n ≃ Set.range (key f) := Equiv.ofInjective (key f) (key_inj f)

noncomputable def rangeSort {n : ℕ} (f : Cells n → ℕ) :
    (Set.range (key f)) ≃o Fin (3*n) := by
  classical
  let e := keyRangeEquiv f
  letI : Fintype (Set.range (key f)) := Fintype.ofEquiv (Cells n) e
  exact (Fintype.orderIsoFinOfCardEq _ ((Fintype.card_congr e).symm.trans (cardCells n))).symm

noncomputable def standardize {n : ℕ} (f : Cells n → ℕ) : Cells n ≃ Fin (3*n) :=
  (keyRangeEquiv f).trans (rangeSort f).toEquiv

lemma standardize_lt {n : ℕ} (f : Cells n → ℕ) (a b : Cells n) :
    standardize f a < standardize f b ↔ key f a < key f b :=
  (rangeSort f).lt_iff_lt

def IsStd {n : ℕ} (T : Cells n ≃ Fin (3*n)) : Prop :=
  ∀ a b : Cells n,
    ((a.val.1 = b.val.1 ∧ a.val.2 < b.val.2) ∨
      (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1)) → T a < T b

def IsGood {n : ℕ} (f : Cells n → ℕ) : Prop :=
  (∀ a b : Cells n, a.val.1 = b.val.1 → a.val.2 < b.val.2 → f b ≤ f a) ∧
  (∀ a b : Cells n, a.val.2 = b.val.2 → a.val.1 < b.val.1 → f b < f a)

lemma standardize_std {n : ℕ} {f : Cells n → ℕ} (h : IsGood f) :
    IsStd (standardize f) := by
  intro a b hab
  rw [standardize_lt, key_lt]
  rcases hab with ⟨hr,hc⟩ | ⟨hc,hr⟩
  · rcases lt_or_eq_of_le (h.1 a b hr hc) with hh | hh
    · exact Or.inl hh
    · exact Or.inr ⟨hh.symm,Or.inr ⟨hr,hc⟩⟩
  · exact Or.inl (h.2 a b hc hr)

lemma standardize_value {n : ℕ} (f : Cells n → ℕ) (a b : Cells n)
    (h : standardize f a < standardize f b) : f b ≤ f a := by
  rcases (key_lt f a b).mp ((standardize_lt f a b).mp h) with h | ⟨h,_⟩
  · exact h.le
  · exact h.ge

lemma standardize_descent_strict {n : ℕ} (f : Cells n → ℕ) {a b : Cells n}
    (h : standardize f a < standardize f b) (hrow : a.val.1 < b.val.1) :
    f b < f a := by
  rcases (key_lt f a b).mp ((standardize_lt f a b).mp h) with h | ⟨_,h⟩
  · exact h
  · rcases h with hh | ⟨hh,_⟩
    · exact (not_lt_of_ge hrow.le hh).elim
    · exact (ne_of_lt hrow hh).elim


structure Labelled (n : ℕ) where
  tab : Cells n ≃ Fin (3*n)
  std : IsStd tab
  v : Fin (3*n) → ℕ
  dec : Antitone v
  strict : ∀ i j : Fin (3*n), j.val=i.val+1 →
    (tab.symm i).val.1 < (tab.symm j).val.1 → v j < v i

def GoodFill (n : ℕ) := {f : Cells n → ℕ // IsGood f}

noncomputable def standardizeLabels {n : ℕ} (f : GoodFill n) : Labelled n := by
  let T := standardize f.val
  refine ⟨T,standardize_std f.property,fun i => f.val (T.symm i),?_,?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · apply standardize_value
      change T (T.symm i) < T (T.symm j)
      simpa only [Equiv.apply_symm_apply] using hij
  · intro i j hij hr
    apply standardize_descent_strict _ _ hr
    change T (T.symm i) < T (T.symm j)
    simp only [Equiv.apply_symm_apply]
    exact Fin.lt_def.mpr (by omega)

lemma labels_cross {n : ℕ} (p : Labelled n) {i j : Fin (3*n)} (hij : i < j)
    (hrow : (p.tab.symm i).val.1 < (p.tab.symm j).val.1) : p.v j < p.v i := by
  let r (k : ℕ) := if h : k < 3*n then decide ((p.tab.symm ⟨k,h⟩).val.1.val = 1) else false
  have ha : (p.tab.symm i).val.1.val = 0 := by
    have h₀ := (p.tab.symm i).val.1.isLt
    have h₁ := (p.tab.symm j).val.1.isLt
    have hr := Fin.lt_def.mp hrow
    omega
  have hb : (p.tab.symm j).val.1.val = 1 := by
    have h₀ := (p.tab.symm i).val.1.isLt
    have h₁ := (p.tab.symm j).val.1.isLt
    have hr := Fin.lt_def.mp hrow
    omega
  have hi : r i.val = false := by simp [r,i.isLt,ha]
  have hj : r j.val = true := by simp [r,j.isLt,hb]
  obtain ⟨t,hti,htj,htf,htt⟩ := Scratch424601.binary_crossing r (Fin.lt_def.mp hij) hi hj
  let t₀ : Fin (3*n) := ⟨t,lt_of_lt_of_le htj j.isLt.le⟩
  let t₁ : Fin (3*n) := ⟨t+1,by have := j.isLt; omega⟩
  have htf' : (p.tab.symm t₀).val.1.val ≠ 1 := by simpa [r,t₀.isLt,t₀] using htf
  have htt' : (p.tab.symm t₁).val.1.val = 1 := by
    have ht₁ : t+1 < 3*n := t₁.isLt
    dsimp only [r] at htt
    rw [dif_pos ht₁] at htt
    exact of_decide_eq_true htt
  have hrow' : (p.tab.symm t₀).val.1 < (p.tab.symm t₁).val.1 := by
    have h₀ := (p.tab.symm t₀).val.1.isLt
    exact Fin.lt_def.mpr (by omega)
  exact lt_of_le_of_lt (p.dec (b:=j) (a:=t₁) (by change t+1≤j.val; omega))
    (lt_of_lt_of_le (p.strict t₀ t₁ rfl hrow') (p.dec (a:=i) (b:=t₀) (by exact hti)))

def unstandardizeLabels {n : ℕ} (p : Labelled n) : GoodFill n :=
  ⟨fun c => p.v (p.tab c),by
    constructor
    · intro a b hr hc
      exact p.dec (p.std a b (Or.inl ⟨hr,hc⟩)).le
    · intro a b hc hr
      have hh := p.std a b (Or.inr ⟨hc,hr⟩)
      apply labels_cross p hh
      simpa only [Equiv.symm_apply_apply] using hr⟩
lemma labelled_ext {n : ℕ} {a b : Labelled n} (h : a.tab=b.tab) (hv : a.v=b.v) : a=b := by
  cases a
  cases b
  cases h
  cases hv
  rfl

lemma std_recovers_tab {n : ℕ} (p : Labelled n) :
    standardize (unstandardizeLabels p).val = p.tab := by
  let f := (unstandardizeLabels p).val
  have hm : StrictMono (fun i => standardize f (p.tab.symm i)) := by
    intro i j hij
    rw [standardize_lt, key_lt]
    simp only [f,unstandardizeLabels,Equiv.apply_symm_apply]
    change p.v j < p.v i ∨ (p.v i=p.v j ∧
      ((p.tab.symm j).val.1 < (p.tab.symm i).val.1 ∨
       ((p.tab.symm i).val.1 = (p.tab.symm j).val.1 ∧
        (p.tab.symm i).val.2 < (p.tab.symm j).val.2)))
    rcases lt_or_eq_of_le (p.dec hij.le) with h | h
    · exact Or.inl h
    right
    refine ⟨h.symm,?_⟩
    let a := p.tab.symm i
    let b := p.tab.symm j
    rcases lt_trichotomy a.val.1 b.val.1 with hrow | hrow | hrow
    · have hlt := labels_cross p hij hrow
      exact False.elim ((ne_of_lt hlt) h)
    · right
      refine ⟨hrow,?_⟩
      rcases lt_trichotomy a.val.2 b.val.2 with hc | hc | hc
      · exact hc
      · have hb : a=b := Subtype.ext (Prod.ext hrow hc)
        exact False.elim ((ne_of_lt hij) (p.tab.symm.injective hb))
      · have hlt := p.std b a (Or.inl ⟨hrow.symm,hc⟩)
        have hji : j < i := by simpa [a,b] using hlt
        exact False.elim ((not_lt_of_ge hij.le) hji)
    · exact Or.inl hrow
  apply Equiv.ext
  intro c
  have h := congrFun hm.eq_id (p.tab c)
  simpa only [Equiv.symm_apply_apply,id_eq] using h

noncomputable def standardizeEquiv (n : ℕ) : GoodFill n ≃ Labelled n where
  toFun := standardizeLabels
  invFun := unstandardizeLabels
  left_inv f := by
    apply Subtype.ext
    funext c
    change f.val ((standardize f.val).symm (standardize f.val c)) = f.val c
    rw [Equiv.symm_apply_apply]
  right_inv p := by
    apply labelled_ext (std_recovers_tab p)
    funext i
    change p.v (p.tab ((standardize (unstandardizeLabels p).val).symm i)) = p.v i
    rw [std_recovers_tab, Equiv.apply_symm_apply]

lemma standardizeEquiv_weight {n : ℕ} (f : GoodFill n) :
    (∑ i, (standardizeEquiv n f).v i) = ∑ c, f.val c := by
  change (∑ i, f.val ((standardize f.val).symm i)) = ∑ c, f.val c
  exact Equiv.sum_comp _ _

end Target424601
open scoped BigOperators
namespace Weight424601

def stairs {m : ℕ} (d : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin m, if i ≤ j then d j else 0

lemma stairs_step {m : ℕ} (d : Fin m → ℕ) (i j : Fin m) (h : j.val=i.val+1) :
    stairs d i = stairs d j + d i := by
  classical
  unfold stairs
  calc
    _ = ∑ u : Fin m, ((if j ≤ u then d u else 0)+(if u=i then d i else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u=i
      · subst u
        simp [show ¬ (j ≤ i) by change ¬ (j.val ≤ i.val); omega]
      · have hb : i ≤ u ↔ j ≤ u := by
          change i.val≤u.val ↔ j.val≤u.val
          have hneq : u.val≠i.val := fun h => hu (Fin.ext h)
          omega
        simp [hu,hb]
    _ = _ := by simp [Finset.sum_add_distrib]

lemma stairs_last {m : ℕ} (d : Fin m → ℕ) (i : Fin m) (h : ¬ i.val+1 < m) (hd : d i=0) :
    stairs d i=0 := by
  unfold stairs
  apply Finset.sum_eq_zero
  intro u _
  by_cases hu : i ≤ u
  · have hh : u=i := Fin.ext (by
      have h₀ := i.isLt
      have h₁ := u.isLt
      change i.val≤u.val at hu
      omega)
    simp [hh,hd]
  · simp [hu]

lemma stairs_sum {m : ℕ} (d : Fin m → ℕ) : (∑ i : Fin m, stairs d i) =
    ∑ i : Fin m, (i.val+1)*d i := by
  unfold stairs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun j : Fin m => j ≤ i) = Finset.Iic i := by ext j; simp
  rw [h]
  simp [Fin.card_Iic]

lemma fin_antitone_adj {m : ℕ} {u : Fin m → ℕ}
    (hu : ∀ i j : Fin m, j.val=i.val+1 → u j≤u i) : Antitone u := by
  cases m with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    have hh : Monotone (fun i => (OrderDual.toDual (u i))) :=
      Fin.monotone_iff_le_succ.mpr (fun i => hu i.castSucc i.succ rfl)
    exact hh

def StepPart {m : ℕ} (d : Fin m → ℕ) :=
  {u : Fin m → ℕ // ∀ i j : Fin m, j.val=i.val+1 → u j + d i ≤ u i}

lemma stairs_le_stepPart {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i : Fin m, ¬i.val+1 < m → d i=0) (p : StepPart d) (i : Fin m) :
    stairs d i ≤ p.val i := by
  let L := m-i.val
  have hh : m-i.val ≤ L := le_rfl
  clear_value L
  induction L generalizing i with
  | zero => have := i.isLt; omega
  | succ L ih =>
    by_cases h : i.val+1 < m
    · let j : Fin m := ⟨i.val+1,h⟩
      have hj : m-j.val≤L := by change m-(i.val+1)≤L; omega
      rw [stairs_step d i j rfl]
      exact (Nat.add_le_add_right (ih j hj) (d i)).trans (p.property i j rfl)
    · rw [stairs_last d i h (hd i h)]
      exact Nat.zero_le _

def trimStairs {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i : Fin m, ¬i.val+1 < m → d i=0) (p : StepPart d) : Part m :=
  ⟨fun i => p.val i-stairs d i,fin_antitone_adj (fun i j h => by
    have hu := p.property i j h
    have hs := stairs_step d i j h
    have hj := stairs_le_stepPart d hd p j
    have hi := stairs_le_stepPart d hd p i
    omega)⟩

def addStairs {m : ℕ} (d : Fin m → ℕ) (p : Part m) : StepPart d :=
  ⟨fun i => p.val i+stairs d i,fun i j h => by
    have h₀ := p.property (show i≤j by change i.val≤j.val; omega)
    have h₁ := stairs_step d i j h
    change p.val j + stairs d j + d i ≤ p.val i + stairs d i
    omega⟩

def stairsEquiv {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i : Fin m, ¬i.val+1 < m → d i=0) : StepPart d ≃ Part m where
  toFun := trimStairs d hd
  invFun := addStairs d
  left_inv p := by
    apply Subtype.ext; funext i
    exact Nat.sub_add_cancel (stairs_le_stepPart d hd p i)
  right_inv p := by
    apply Subtype.ext; funext i
    exact Nat.add_sub_cancel _ _

lemma stairsEquiv_weight {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i : Fin m, ¬i.val+1 < m → d i=0) (p : StepPart d) :
    (∑ i : Fin m, (stairsEquiv d hd p).val i) +
      (∑ i : Fin m, (i.val+1)*d i) = ∑ i : Fin m, p.val i := by
  rw [← stairs_sum d,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (stairs_le_stepPart d hd p i)
def stepDelta {m : ℕ} (r : Fin m → Fin 2) (i : Fin m) : ℕ :=
  if h : i.val+1 < m then if r i < r ⟨i.val+1,h⟩ then 1 else 0 else 0

def rowMaj {m : ℕ} (r : Fin m → Fin 2) : ℕ :=
  ∑ i : Fin m,
    if 0 < i.val ∧ r ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ < r i
    then i.val else 0

lemma stepDelta_last {m : ℕ} (r : Fin m → Fin 2) (i : Fin m) (h : ¬ i.val+1 < m) :
    stepDelta r i=0 := by simp [stepDelta,h]

lemma stepDelta_adj {m : ℕ} (r : Fin m → Fin 2) (i j : Fin m) (h : j.val=i.val+1) :
    stepDelta r i=if r i < r j then 1 else 0 := by
  have hj : i.val+1 < m := h ▸ j.isLt
  have hEq : (⟨i.val+1,hj⟩ : Fin m)=j := Fin.ext h.symm
  simp [stepDelta,hj,hEq]

lemma stepDelta_sum {m : ℕ} (r : Fin m → Fin 2) :
    (∑ i : Fin m, (i.val+1)*stepDelta r i)=rowMaj r := by
  cases m with
  | zero => simp [rowMaj]
  | succ m =>
    unfold rowMaj
    rw [Fin.sum_univ_castSucc (fun i : Fin (m+1) => (i.val+1)*stepDelta r i),
      Fin.sum_univ_succ (fun i : Fin (m+1) =>
        if 0 < i.val ∧ r ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ < r i then i.val else 0)]
    have hL : stepDelta r (Fin.last m)=0 := stepDelta_last r _ (by simp)
    rw [hL,mul_zero,add_zero]
    simp only [Fin.val_zero,lt_self_iff_false,false_and,if_false,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [stepDelta_adj r i.castSucc i.succ rfl]
    have hi : 0 < i.succ.val := by simp
    have hEq : (⟨i.succ.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.succ.isLt⟩ : Fin (m+1)) =
      i.castSucc := Fin.ext (by simp)
    rw [hEq]
    by_cases h : r i.castSucc < r i.succ <;> simp [h,hi]

end Weight424601

namespace Target424601
open Weight424601
abbrev StdTab (n : ℕ) := {T : Cells n ≃ Fin (3*n) // IsStd T}
def rowSequence {n : ℕ} (T : Cells n ≃ Fin (3*n)) (i : Fin (3*n)) : Fin 2 :=
  (T.symm i).val.1

def labelStep {n : ℕ} (p : Labelled n) : StepPart (stepDelta (rowSequence p.tab)) :=
  ⟨p.v,by
    intro i j h
    rw [stepDelta_adj _ _ _ h]
    by_cases hr : rowSequence p.tab i < rowSequence p.tab j
    · rw [if_pos hr]
      exact Nat.succ_le_of_lt (p.strict i j h hr)
    · rw [if_neg hr,Nat.add_zero]
      exact p.dec (by change i.val ≤ j.val; omega)⟩

def stepLabel {n : ℕ} (T : StdTab n) (p : StepPart (stepDelta (rowSequence T.val))) : Labelled n :=
  ⟨T.val,T.property,p.val,
    fin_antitone_adj (fun i j h => le_trans (Nat.le_add_right _ _) (p.property i j h)),
    fun i j h hr => by
      have hh := p.property i j h
      rw [stepDelta_adj _ _ _ h,if_pos (show rowSequence T.val i < rowSequence T.val j from hr)] at hh
      exact Nat.lt_of_succ_le hh⟩

def labelSplit (n : ℕ) : Labelled n ≃ StdTab n × Weight424601.Part (3*n) where
  toFun p := (⟨p.tab,p.std⟩,(stairsEquiv _ (stepDelta_last _)) (labelStep p))
  invFun q := stepLabel q.1 ((stairsEquiv _ (stepDelta_last _)).symm q.2)
  left_inv p := by
    apply labelled_ext
    · rfl
    · exact congrArg Subtype.val ((stairsEquiv _ (stepDelta_last _)).symm_apply_apply (labelStep p))
  right_inv q := by
    apply Prod.ext
    · rfl
    · exact (stairsEquiv (stepDelta (rowSequence q.1.val)) (stepDelta_last _)).apply_symm_apply q.2

lemma labelSplit_weight {n : ℕ} (p : Labelled n) :
    rowMaj (rowSequence (labelSplit n p).1.val) + (∑ i : Fin (3*n), (labelSplit n p).2.val i)
      = ∑ i, p.v i := by
  change rowMaj (rowSequence p.tab) + (∑ i : Fin (3*n), ((stairsEquiv _ (stepDelta_last _)) (labelStep p)).val i)
      = ∑ i, p.v i
  rw [←stepDelta_sum, add_comm]
  exact stairsEquiv_weight _ (stepDelta_last _) (labelStep p)
end Target424601

namespace Target424601
def makeFill {n : ℕ} (a : Fin (2*n) → ℕ) (b : Fin n → ℕ) (c : Cells n) : ℕ :=
  Sum.elim a b (splitCell c)

lemma makeFill_top {n : ℕ} (a : Fin (2*n)→ℕ) (b : Fin n→ℕ) (i : Fin (2*n)) :
    makeFill a b (cellTop i)=a i := by
  change Sum.elim a b ((cellsEquiv n).symm ((cellsEquiv n) (.inl i))) = a i
  rw [Equiv.symm_apply_apply,Sum.elim_inl]

lemma makeFill_bot {n : ℕ} (a : Fin (2*n)→ℕ) (b : Fin n→ℕ) (i : Fin n) :
    makeFill a b (cellBot i)=b i := by
  change Sum.elim a b ((cellsEquiv n).symm ((cellsEquiv n) (.inr i))) = b i
  rw [Equiv.symm_apply_apply,Sum.elim_inr]

lemma makeFill_good {n : ℕ} (a : Fin (2*n)→ℕ) (b : Fin n→ℕ)
    (ha : Antitone a) (hb : Antitone b)
    (hc : ∀ (i : Fin (2*n)) (j : Fin n), j.val=i.val+1 → b j < a i) :
    IsGood (makeFill a b) := by
  constructor
  · intro c d hrow hcol
    obtain ⟨i,rfl⟩ := (cellsEquiv n).surjective c
    obtain ⟨j,rfl⟩ := (cellsEquiv n).surjective d
    rcases i with i|i <;> rcases j with j|j
    · change (cellTop i).val.2 < (cellTop j).val.2 at hcol
      have hh := Fin.lt_def.mp hcol
      rw [top_col,top_col] at hh
      simp only [cellsEquiv,Equiv.coe_fn_mk,Sum.elim_inl,makeFill_top]
      exact ha (by exact Nat.le_of_lt (by omega : i.val < j.val))
    · change (cellTop i).val.1 = (cellBot j).val.1 at hrow
      exact False.elim (by simp [top_row,bot_row] at hrow)
    · change (cellBot i).val.1 = (cellTop j).val.1 at hrow
      exact False.elim (by simp [top_row,bot_row] at hrow)
    · change (cellBot i).val.2 < (cellBot j).val.2 at hcol
      have hh := Fin.lt_def.mp hcol
      rw [bot_col,bot_col] at hh
      simp only [cellsEquiv,Equiv.coe_fn_mk,Sum.elim_inr,makeFill_bot]
      exact hb (by exact Nat.le_of_lt hh)
  · intro c d hcol hrow
    obtain ⟨i,rfl⟩ := (cellsEquiv n).surjective c
    obtain ⟨j,rfl⟩ := (cellsEquiv n).surjective d
    rcases i with i|i <;> rcases j with j|j
    · change (cellTop i).val.1 < (cellTop j).val.1 at hrow
      simp [top_row] at hrow
    · change (cellTop i).val.2 = (cellBot j).val.2 at hcol
      have hh := congrArg Fin.val hcol
      rw [top_col,bot_col] at hh
      simp only [cellsEquiv,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,makeFill_top,makeFill_bot]
      exact hc i j hh.symm
    · change (cellBot i).val.1 < (cellTop j).val.1 at hrow
      simp [top_row,bot_row] at hrow
    · change (cellBot i).val.1 < (cellBot j).val.1 at hrow
      simp [bot_row] at hrow

lemma makeFill_weight {n : ℕ} (a : Fin (2*n)→ℕ) (b : Fin n→ℕ) :
    (∑ c, makeFill a b c) = (∑ i, a i)+(∑ i, b i) := by
  rw [← Equiv.sum_comp (cellsEquiv n)]
  rw [Fintype.sum_sum_type]
  simp [cellsEquiv,makeFill_top,makeFill_bot]

lemma makeFill_extract {n : ℕ} (f : Cells n → ℕ) :
    makeFill (fun i => f (cellTop i)) (fun j => f (cellBot j)) = f := by
  funext c
  obtain ⟨i,rfl⟩ := (cellsEquiv n).surjective c
  rcases i with i|i
  · exact makeFill_top _ _ i
  · exact makeFill_bot _ _ i

end Target424601
namespace Target424601
open Weight424601 Scratch424601

def partsOfFill {n : ℕ} (f : GoodFill n) : Weight424601.Part (2*n) × Weight424601.Part n :=
  (⟨fun i => f.val (cellTop i),by
    intro i j h
    rcases eq_or_lt_of_le h with rfl|h
    · exact le_rfl
    · apply f.property.1 _ _ (by simp [top_row])
      apply Fin.lt_def.mpr
      rw [top_col,top_col]
      exact Nat.add_lt_add_right h _⟩,
   ⟨fun i => f.val (cellBot i),by
    intro i j h
    rcases eq_or_lt_of_le h with rfl|h
    · exact le_rfl
    · apply f.property.1 _ _ (by simp [bot_row])
      apply Fin.lt_def.mpr
      rw [bot_col,bot_col]
      exact h⟩)

def goodRowsFill {n : ℕ} (p : GoodRows (2*n) n) : GoodFill n := by
  let q := rowsPartsEquiv (2*n) n p.val
  refine ⟨makeFill q.1.val q.2.val, makeFill_good _ _ q.1.property q.2.property ?_⟩
  intro i j hij
  obtain ⟨j,hj₀⟩ := j
  change j=i.val+1 at hij
  subst j
  have ha := p.val.a_len
  have hb := p.val.b_len
  have hi := i.isLt
  have hj := hj₀
  change p.val.b[i.val+1]'(by omega) < p.val.a[i.val]'(by omega)
  apply lt_of_not_ge
  intro h
  apply p.property
  exact ⟨i.val,by omega,by omega,h⟩

def goodFillRows {n : ℕ} (f : GoodFill n) : GoodRows (2*n) n := by
  let q := partsOfFill f
  let p := (rowsPartsEquiv (2*n) n).symm q
  refine ⟨p,?_⟩
  rintro ⟨i,hi,hb,hh⟩
  have ha₀ : i < 2*n := by rw [←p.a_len]; exact hi
  have hb₀ : i+1 < n := by rw [←p.b_len]; exact hb
  let a := cellTop ⟨i,ha₀⟩
  let b := cellBot ⟨i+1,hb₀⟩
  have hlt : f.val b < f.val a := by
    apply f.property.2
    · apply Fin.ext
      change ((cellTop ⟨i,ha₀⟩).val.2).val = ((cellBot ⟨i+1,hb₀⟩).val.2).val
      rw [top_col,bot_col]
    · change (cellTop ⟨i,ha₀⟩).val.1 < (cellBot ⟨i+1,hb₀⟩).val.1
      simp [top_row,bot_row]
  have hh' : (List.ofFn q.1.val)[i]'(by simpa using ha₀) ≤
      (List.ofFn q.2.val)[i+1]'(by simpa using hb₀) := by
    exact hh
  simp only [List.getElem_ofFn] at hh'
  exact (not_le_of_gt hlt) hh' 

def rowsFillEquiv (n : ℕ) : GoodRows (2*n) n ≃ GoodFill n where
  toFun := goodRowsFill
  invFun := goodFillRows
  left_inv p := by
    apply Subtype.ext
    apply (rowsPartsEquiv (2*n) n).injective
    rw [show (goodFillRows (goodRowsFill p)).val =
      (rowsPartsEquiv (2*n) n).symm (partsOfFill (goodRowsFill p)) from rfl, Equiv.apply_symm_apply]
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact makeFill_top ((rowsPartsEquiv (2*n) n p.val).1.val) ((rowsPartsEquiv (2*n) n p.val).2.val) i
    · apply Subtype.ext
      funext i
      exact makeFill_bot ((rowsPartsEquiv (2*n) n p.val).1.val) ((rowsPartsEquiv (2*n) n p.val).2.val) i
  right_inv f := by
    apply Subtype.ext
    with_unfolding_all
      change (makeFill ((rowsPartsEquiv (2*n) n) ((rowsPartsEquiv (2*n) n).symm (partsOfFill f))).1.val
        ((rowsPartsEquiv (2*n) n) ((rowsPartsEquiv (2*n) n).symm (partsOfFill f))).2.val = f.val)
    rw [Equiv.apply_symm_apply]
    exact makeFill_extract f.val

lemma rowsFillEquiv_weight {n : ℕ} (p : GoodRows (2*n) n) :
    (∑ c, (rowsFillEquiv n p).val c) = rowsWeight p.val := by
  change (∑ c, makeFill ((rowsPartsEquiv (2*n) n) p.val).1.val
      ((rowsPartsEquiv (2*n) n) p.val).2.val c) = _
  rw [makeFill_weight]
  exact rowsPartsWeight p.val

end Target424601
namespace Target424601
open Weight424601 Scratch424601 Polynomial
def tabWeight {n : ℕ} (T : StdTab n) : ℕ := rowMaj (rowSequence T.val)

lemma tabWeight_series (n : ℕ) :
    series (@tabWeight n) = (tableauPolynomial n : PowerSeries ℂ) := by
  classical
  rw [series_finite_poly]
  congr 1
  unfold tableauPolynomial
  have P : IsStd (n:=n) = isStandard (n:=n) := rfl
  change (∑ T : {q : Cells n ≃ Fin (3*n) // IsStd q}, X^majorIndex T.val) =
    ∑ T ∈ Finset.univ.filter isStandard, X^majorIndex T
  rw [P]
  exact (Finset.sum_subtype (Finset.univ.filter isStandard) (by intro T; simp) (fun T => X^majorIndex T)).symm

lemma good_tableau_series (n : ℕ) :
    series (fun p : GoodRows (2*n) n => rowsWeight p.val) =
      (tableauPolynomial n : PowerSeries ℂ) * series (@partWeight (3*n)) := by
  rw [series_congr (v:=fun f : GoodFill n => ∑ c, f.val c)
      (rowsFillEquiv n) rowsFillEquiv_weight,
      series_congr (v:=fun p : Labelled n => ∑ i, p.v i)
      (standardizeEquiv n) standardizeEquiv_weight,
      series_congr (v:=fun p : StdTab n × Weight424601.Part (3*n) => tabWeight p.1 + partWeight p.2)
      (labelSplit n) labelSplit_weight,
      series_prod _ _ (fun k => inferInstance) (part_finite _),
      tabWeight_series]

lemma good_tableau_poly (n : ℕ) :
    denom (3*n) * series (fun p : GoodRows (2*n) n => rowsWeight p.val) =
      (tableauPolynomial n : PowerSeries ℂ) := by
  rw [good_tableau_series]
  calc
    _ = (tableauPolynomial n : PowerSeries ℂ) * (denom (3*n)*series (@partWeight (3*n))) := by ring
    _ = _ := by rw [denom_series_part,mul_one]

lemma tableau_formula :
    ∀ n : ℕ, 0 < n →
      tableauPolynomial n =
        if 2 ≤ n then qc (3*n) n - qc (3*n) (n-2) else qc (3*n) n := by
  intro n hn
  have hA := qcount_of_product (2*n) n _ (denom_rows (2*n) n)
  rw [show 2*n+n=3*n by omega] at hA
  have hG := good_tableau_poly n
  apply Polynomial.coe_injective ℂ
  by_cases hn' : 2 ≤ n
  · rw [if_pos hn',Polynomial.coe_sub]
    have hR := goodBadSeries (2*n) n
    rw [reflectedSeries _ _ hn' (by omega)] at hR
    have hB := qcount_of_product (2*n+2) (n-2) _ (denom_rows (2*n+2) (n-2))
    rw [show (2*n+2)+(n-2)=3*n by omega] at hB
    rw [hR,mul_add,hB,hG] at hA
    linear_combination hA
  · rw [if_neg hn']
    have h : n=1 := by omega
    subst n
    rw [good_oneSeries] at hG
    exact hG.symm.trans hA

end Target424601

theorem OMA.solution : type_of% @OMA.S_mo_424601.main :=
  Target424601.solve_if_tableau_formula Target424601.tableau_formula
