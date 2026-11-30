import OMAStatements.S_oeis_a381949

namespace OMA.S_oeis_a381949

private instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

def diff (m b : ℕ) := tet m (b+1) - tet m b

theorem tet_pos {m : ℕ} (hm : 0 < m) (b : ℕ) : 0 < tet m b := by
  cases b <;> simp [tet, pow_pos hm]

theorem tet_step_lt {m : ℕ} (hm : 1 < m) (b : ℕ) :
    tet m b < tet m (b + 1) := by
  induction b with
  | zero => simpa [tet]
  | succ b hb =>
    simp only [tet]
    exact Nat.pow_lt_pow_right hm hb

theorem diff_pos {m : ℕ} (hm : 1 < m) (b : ℕ) : 0 < diff m b :=
  Nat.sub_pos_of_lt (tet_step_lt hm b)

theorem diff_formula {m : ℕ} (hm : 1 < m) (b : ℕ) :
    diff m (b+1) = m ^ tet m b * (m ^ diff m b - 1) := by
  unfold diff
  simp only [tet]
  rw [Nat.mul_sub, mul_one, ← pow_add]
  have h : tet m b ≤ m ^ tet m b := (tet_step_lt hm b).le
  rw [Nat.add_sub_of_le h]

theorem pow_sub_pos {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    0 < m^n-1 := by
  refine Nat.sub_pos_of_lt ?_
  simpa using Nat.pow_lt_pow_right hm (show 0 < n by exact hn)

theorem padic_diff {p m : ℕ} [Fact p.Prime] (hm : 1 < m) (b : ℕ) :
    padicValNat p (diff m (b+1)) =
    tet m b * padicValNat p m + padicValNat p (m ^ diff m b - 1) := by
  rw [diff_formula hm, padicValNat.mul (pow_ne_zero _ (by omega))
    (pow_sub_pos hm (diff_pos hm b)).ne', padicValNat.pow]

theorem tet_odd {m : ℕ} (hm : Odd m) (b : ℕ) : Odd (tet m b) := by
  cases b with
  | zero => simp [tet]
  | succ b => exact hm.pow

theorem diff_even {m : ℕ} (hm : Odd m) (b : ℕ) : Even (diff m b) :=
  (tet_odd hm (b+1)).tsub_odd (tet_odd hm b)

theorem val2_diff_succ {m : ℕ} (hm : 1 < m) (hodd : Odd m) (b : ℕ) :
    padicValNat 2 (diff m (b+1)) =
    padicValNat 2 (diff m b) + (padicValNat 2 (m+1) + padicValNat 2 (m-1) - 1) := by
  have hn : ¬2 ∣ m := by rcases hodd with ⟨j, rfl⟩; omega
  have hd : 2 ∣ m+1 := by
    rw [← even_iff_two_dvd]
    exact hodd.add_odd odd_one
  rw [padic_diff hm, padicValNat.eq_zero_of_not_dvd hn, mul_zero, zero_add]
  have h := padicValNat.pow_two_sub_one hm hn (diff_pos hm b).ne' (diff_even hodd b)
  have hh := (padicValNat_dvd_iff_le (show m+1 ≠ 0 by omega)).mp
    (show 2^1 ∣ m+1 by simpa using hd)
  omega



theorem five_dvd_fourth_sub {m : ℕ} (hm : 1 < m) (h5 : ¬5 ∣ m) : 5 ∣ m^4-1 := by
  have hmod : (m^4) % 5 = 1 := by
    exact (Nat.ModEq.pow_card_sub_one_eq_one (by decide : Nat.Prime 5)
      ((Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm))
  apply (Nat.modEq_iff_dvd' (show 1 ≤ m^4 by
    have := pow_sub_pos hm (show 0 < 4 by decide); omega)).mp
  exact hmod.symm

theorem fifth_pow_lte {m n : ℕ} (hm : 1 < m) (h5 : ¬5 ∣ m) (hn : n ≠ 0) :
    padicValNat 5 ((m^4)^n-1) = padicValNat 5 (m^4-1) + padicValNat 5 n := by
  have hm4 : 1 < m^4 := by have := pow_sub_pos hm (show 0 < 4 by decide); omega
  have hdiv := five_dvd_fourth_sub hm h5
  have hnd : ¬5 ∣ m^4 := fun hd => h5 (Nat.Prime.dvd_of_dvd_pow (by decide) hd)
  simpa using padicValNat.pow_sub_pow (by decide : Odd 5) hm4 hdiv hnd hn

theorem val5_diff_succ_le {m : ℕ} (hm : 1 < m) (h5 : ¬5 ∣ m) (b : ℕ) :
    padicValNat 5 (diff m (b+1)) ≤ padicValNat 5 (diff m b) + padicValNat 5 (m^4-1) := by
  rw [padic_diff hm, padicValNat.eq_zero_of_not_dvd h5, mul_zero, zero_add, add_comm]
  rw [← fifth_pow_lte hm h5 (diff_pos hm b).ne']
  have hp : 0 < diff m b := diff_pos hm b
  have hn : 0 < (m^4)^diff m b - 1 := by
    rw [← pow_mul]
    exact pow_sub_pos hm (by positivity)
  apply (padicValNat_dvd_iff_le hn.ne').mp
  have hv := (padicValNat_dvd_iff_le (pow_sub_pos hm hp).ne').mpr
    (le_refl (padicValNat 5 (m ^ diff m b - 1)))
  apply dvd_trans hv
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.sub_one_dvd_pow_sub_one _ _

theorem val5_diff_succ_eq {m : ℕ} (hm : 1 < m) (h5 : 5 ∣ m) (b : ℕ) :
    padicValNat 5 (diff m (b+1)) = tet m b * padicValNat 5 m := by
  have hq : 5 ∣ m ^ diff m b := dvd_pow h5 (diff_pos hm b).ne'
  have hn : ¬5 ∣ m ^ diff m b - 1 := by
    intro h
    have hh := Nat.dvd_sub hq h
    have h1 : m^diff m b - (m^diff m b - 1) = 1 := by
      have := pow_sub_pos hm (diff_pos hm b)
      omega
    rw [h1] at hh
    norm_num at hh
  rw [padic_diff hm, padicValNat.eq_zero_of_not_dvd hn, add_zero]



theorem speed_le_fifth {m V : ℕ} (hm : 1 < m) (h5 : ¬5 ∣ m) (hs : HasSpeed m V) :
    V ≤ padicValNat 5 (m^4-1) := by
  obtain ⟨_, B, hB⟩ := hs
  let c := padicValNat 5 (m^4-1)
  have hU (x : ℕ) : padicValNat 5 (diff m (B+x)) ≤ padicValNat 5 (diff m B) + x*c := by
    induction x with
    | zero => simp
    | succ x ih =>
      have hh := val5_diff_succ_le hm h5 (B+x)
      change padicValNat 5 (diff m (B+x+1)) ≤ padicValNat 5 (diff m B) + x.succ*c
      rw [Nat.succ_mul]
      change _ ≤ _ + c at hh
      omega
  have hL (x : ℕ) : x*V ≤ nu10 (diff m (B+x)) := by
    induction x with
    | zero => simp
    | succ x ih =>
      have h := hB (B+x) (by omega)
      change nu10 (diff m ((B+x)+1)) = nu10 (diff m (B+x)) + V at h
      change x.succ*V ≤ nu10 (diff m (B+x+1))
      rw [Nat.succ_mul, h]
      omega
  by_contra h
  have hc : c+1 ≤ V := by simpa [c, Nat.succ_le_iff] using Nat.lt_of_not_ge h
  let x := padicValNat 5 (diff m B)+1
  have hmul : x*(c+1) ≤ x*V := Nat.mul_le_mul_left x hc
  have hmin : nu10 (diff m (B+x)) ≤ padicValNat 5 (diff m (B+x)) := min_le_right _ _
  have := hU x
  have := hL x
  rw [Nat.mul_succ] at hmul
  omega

theorem two_mul_le_pow (b : ℕ) : 2*b ≤ 2^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ]
    have h : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
    omega

theorem tet_ge_pow {m : ℕ} (hm : 1 < m) (b : ℕ) : 2^b ≤ tet m b := by
  induction b with
  | zero => simp [tet]
  | succ b ih =>
    rw [tet,pow_succ]
    have hh : 2* (tet m b) ≤ 2^(tet m b) := two_mul_le_pow _
    have hhh : 2^(tet m b) ≤ m^(tet m b) := Nat.pow_le_pow_left (by omega) _
    omega

theorem sq_le_two_pow {b : ℕ} (hb : 4 ≤ b) : b*b ≤ 2^b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ,pow_succ]
    have he := ih (by omega)
    nlinarith

theorem hasSpeed_of_five {m : ℕ} (hm : 1 < m) (hodd : Odd m) (h5 : 5 ∣ m) :
    HasSpeed m (padicValNat 2 (m+1) + padicValNat 2 (m-1)-1) := by
  have hnot : ¬ 10 ∣ m := by rcases hodd with ⟨j,rfl⟩; omega
  refine ⟨hnot, ?_⟩
  let V := padicValNat 2 (m+1) + padicValNat 2 (m-1)-1
  let c := padicValNat 2 (diff m 0)
  have hv (b : ℕ) : padicValNat 2 (diff m b) = c + b*V := by
    induction b with
    | zero => simp [c]
    | succ b ih => rw [val2_diff_succ hm hodd, ih, Nat.succ_mul]; change _ + V = _; omega
  have h5pos : 1 ≤ padicValNat 5 m := by
    apply (padicValNat_dvd_iff_le (show m ≠ 0 by omega)).mp
    simpa using h5
  have hswitch (b : ℕ) (hb : 4 + c + 2*V ≤ b) :
      nu10 (diff m (b+1)) = padicValNat 2 (diff m (b+1)) := by
    unfold nu10
    apply min_eq_left
    rw [hv, val5_diff_succ_eq hm h5]
    have hs := sq_le_two_pow (show 4 ≤ b by omega)
    have ht := tet_ge_pow hm b
    have hu : tet m b ≤ tet m b * padicValNat 5 m := by
      simpa using Nat.mul_le_mul_left (tet m b) h5pos
    have hvv : (b+1)*V + c ≤ b*b := by
      have hh : (b+1)*V ≤ (b+1)*(b/2) := Nat.mul_le_mul_left _ (by omega)
      have hbb : 2*(b/2) ≤ b := by omega
      nlinarith [Nat.zero_le V, Nat.zero_le c, Nat.zero_le (b/2)]
    omega
  use 5+c+2*V
  intro b hb
  cases b with
  | zero => omega
  | succ b =>
    change nu10 (diff m ((b+1)+1)) = nu10 (diff m (b+1)) + V
    rw [hswitch b (by omega), hswitch (b+1) (by omega), val2_diff_succ hm hodd]


end OMA.S_oeis_a381949


namespace OMA.S_oeis_a381949

private instance prime_two' : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance prime_five' : Fact (Nat.Prime 5) := ⟨by decide⟩

def speedTwo (k : ℕ) := padicValNat 2 (k+1)+padicValNat 2 (k-1)-1

theorem val_sq {k : ℕ} (hk : 1 < k) :
    padicValNat 2 (k^2-1) = padicValNat 2 (k+1)+padicValNat 2 (k-1) := by
  have he : k^2-1 = (k+1)*(k-1) := by simpa using Nat.pow_two_sub_pow_two k 1
  rw [he]
  exact padicValNat.mul (by omega) (by omega)

theorem speedTwo_pow {k n : ℕ} (hk : 1 < k) (hodd : Odd k) (hn : 0 < n) :
   speedTwo (k^n) = speedTwo k + padicValNat 2 n := by
  have hnot : ¬2 ∣ k := by rcases hodd with ⟨j,hj⟩; omega
  have hp : 1 < k^n := by simpa using Nat.pow_lt_pow_right hk hn
  have he : Even (2*n) := ⟨n,by omega⟩
  have h := padicValNat.pow_two_sub_one hk hnot (show 2*n ≠ 0 by positivity) he
  rw [mul_comm 2 n, pow_mul, val_sq hp] at h
  have hh : padicValNat 2 (2*n) = 1 + padicValNat 2 n := by
    rw [padicValNat.mul (by decide) hn.ne', padicValNat_self]
  rw [mul_comm n 2, hh] at h
  have h1 : 1 ≤ padicValNat 2 (k+1) := by
    apply (padicValNat_dvd_iff_le (show k+1 ≠ 0 by omega)).mp
    rcases hodd with ⟨j,hj⟩
    simp only [pow_one]
    omega
  unfold speedTwo
  omega

theorem val_exact {p j a : ℕ} [Fact p.Prime] (hj : j ≠ 0) (hnd : ¬p ∣ j) :
    padicValNat p (p^a*j) = a := by
  rw [padicValNat.mul (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero) hj,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

theorem two_spec {a j k : ℕ} (ha : 2 ≤ a) (hj : Odd j) (hk : 1 < k)
    (he : k+1 = 2^a*j ∨ k = 2^a*j+1) : speedTwo k = a ∧ Odd k := by
  have hj0 := hj.pos
  have hjn : ¬2 ∣ j := by rcases hj with ⟨q,hq⟩; omega
  have hv : padicValNat 2 (2^a*j) = a := val_exact hj0.ne' hjn
  have h4 : 4 ∣ 2^a*j := by
    apply dvd_mul_of_dvd_left
    exact pow_dvd_pow _ ha
  have hodd : Odd k := by
    rw [Nat.odd_iff]
    omega
  have exact_one (x : ℕ) (hx : x % 4 = 2) : padicValNat 2 x = 1 := by
    have hx0 : x ≠ 0 := by omega
    have h1 := (padicValNat_dvd_iff_le hx0).1 (show 2^1 ∣ x by norm_num; omega)
    have h2 : ¬2 ≤ padicValNat 2 x := fun h =>
      (show ¬4 ∣ x by omega) ((padicValNat_dvd_iff_le hx0).2 h)
    omega
  refine ⟨?_,hodd⟩
  rcases he with e | e
  · have hother : padicValNat 2 (k-1) = 1 := exact_one _ (by omega)
    unfold speedTwo
    rw [e, hv, hother]
    omega
  · have e' : k-1 = 2^a*j := by omega
    have hother : padicValNat 2 (k+1) = 1 := exact_one _ (by omega)
    unfold speedTwo
    rw [e', hv, hother]
    omega

theorem le_five_valuation {x : ℕ} (h0 : x ≠ 0) (h1 : 5 ∣ x) (h2 : ¬25 ∣ x) :
    padicValNat 5 x = 1 := by
  have hv := (padicValNat_dvd_iff_le h0).1 (show 5^1 ∣ x by simpa using h1)
  have hu : ¬2 ≤ padicValNat 5 x := fun hh => h2 ((padicValNat_dvd_iff_le h0).2 hh)
  omega

theorem raw_five {Q : ℕ} (hq : 4 ≤ Q) (h5 : ¬5 ∣ Q) :
    ∃ j k : ℕ, (j=1 ∨ j=3) ∧ 1 < k ∧ 5 ∣ k ∧
      (k+1 = Q*j ∨ k = Q*j+1) := by
  have hmod : Q % 5 < 5 := Nat.mod_lt _ (by decide)
  have h0 : Q % 5 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using h5
  interval_cases h : Q % 5
  · contradiction
  · refine ⟨1,Q-1,Or.inl rfl,?_,?_,Or.inl ?_⟩ <;> omega
  · refine ⟨3,3*Q-1,Or.inr rfl,?_,?_,Or.inl ?_⟩ <;> omega
  · refine ⟨3,3*Q+1,Or.inr rfl,?_,?_,Or.inr ?_⟩ <;> omega
  · refine ⟨1,Q+1,Or.inl rfl,?_,?_,Or.inr ?_⟩ <;> omega

theorem finite_candidate {a : ℕ} (ha : 2 ≤ a) :
    ∃ k : ℕ, 1 < k ∧ Odd k ∧ padicValNat 5 k = 1 ∧ speedTwo k = a ∧ k ≤ 14*2^a := by
  let Q := 2^a
  have hQ : 4 ≤ Q := Nat.pow_le_pow_right (show 0 < 2 by decide) ha
  have h5 : ¬5 ∣ Q := fun h => (by decide : ¬5 ∣ 2)
    (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h)
  have h5' : ¬25 ∣ 10*Q := by
    intro h
    have hv := (padicValNat_dvd_iff_le (show 10*Q ≠ 0 by positivity)).1 (show 5^2 ∣ 10*Q from h)
    rw [padicValNat.mul (by decide) (by omega), padicValNat.eq_zero_of_not_dvd h5] at hv
    rw [le_five_valuation (show 10 ≠ 0 by decide) (by decide) (by decide)] at hv
    omega
  obtain ⟨j,k,hj,hk,hkd,he⟩ := raw_five hQ h5
  let t := if 25 ∣ k then k+10*Q else k
  let u := if 25 ∣ k then j+10 else j
  have hu : Odd u := by unfold u; split <;> rcases hj with h|h <;> rw [h] <;> decide
  have ht : 1 < t := by unfold t; split <;> omega
  have htd : 5 ∣ t := by
    unfold t
    split
    · exact dvd_add hkd ⟨2*Q, by ring⟩
    · exact hkd
  have htn : ¬25 ∣ t := by
    unfold t
    split
    · rename_i h
      intro hh
      apply h5'
      have hhh := Nat.dvd_sub hh h
      rwa [Nat.add_sub_cancel_left] at hhh
    · assumption
  have he' : t+1 = Q*u ∨ t = Q*u+1 := by
    unfold t u
    by_cases h : 25 ∣ k
    · rw [if_pos h,if_pos h]
      rw [mul_add]
      rcases he with e|e <;> omega
    · simpa only [if_neg h] using he
  obtain ⟨hv,ho⟩ := two_spec ha hu ht he'
  refine ⟨t,ht,ho,le_five_valuation (by omega) htd htn,hv,?_⟩
  have hu13 : u ≤ 13 := by unfold u; split <;> omega
  have hup := Nat.mul_le_mul_left Q hu13
  change t ≤ 14*Q
  omega


end OMA.S_oeis_a381949


namespace OMA.S_oeis_a381949

def smallC : List Nat := [0, 0, 0, 55, 5, 95, 95, 385, 95, 1535, 1535, 6145, 9215, 57345, 57345, 98305, 4095, 393215, 393215, 1572865, 262145, 6291455, 6291455, 58720255, 6291455, 100663295, 100663295, 402653185, 67108865, 1610612735, 1610612735, 6442450945, 402653185, 60129542145, 60129542145, 103079215105, 17179869185, 412316860415, 412316860415, 1649267441665, 412316860415, 6597069766655, 6597069766655, 61572651155455, 4398046511105, 105553116266495, 105553116266495, 422212465065985, 17592186044415, 1688849860263935]

def roots5 : Nat → List Nat
  | 0 => [0]
  | b+1 => ((roots5 b).flatMap (fun r =>
      (List.range 5).map (fun j => r + 5^b*j))).filter
        (fun r => r^4 % 5^(b+1) = 1 % 5^(b+1))

theorem root_mem (b k : ℕ) (hk : k < 5^b) (hr : k^4 ≡ 1 [MOD 5^b]) :
    k ∈ roots5 b := by
  induction b generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    have : k = 0 := by omega
    simp [this, roots5]
  | succ b ih =>
    rw [roots5, List.mem_filter]
    refine ⟨?_, of_decide_eq_true (by simpa [Nat.ModEq] using hr)⟩
    have hdiv : 5^b ∣ 5^b.succ := by simp [pow_succ]
    have hr' : (k % 5^b)^4 ≡ 1 [MOD 5^b] := by
      change (k % 5^b)^4 % 5^b = 1 % 5^b
      rw [← Nat.pow_mod]
      exact hr.of_dvd hdiv
    have hin := ih _ (Nat.mod_lt _ (by positivity)) hr'
    have hq : k / 5^b < 5 := (Nat.div_lt_iff_lt_mul (by positivity)).2
      (by simpa [pow_succ, mul_comm] using hk)
    apply List.mem_flatMap.mpr
    refine ⟨_,hin, List.mem_map.mpr ⟨_,List.mem_range.mpr hq,?_⟩⟩
    exact Nat.mod_add_div _ _

def smallOK (n : Fin 50) : Prop :=
  let c := smallC[n.val]?.getD 0
  let b := n.val - padicValNat 5 n.val
  c % 2 = 1 ∧ 1 < c ∧ padicValNat 5 c = 1 ∧
  padicValNat 2 (c+1) + padicValNat 2 (c-1)-1 + padicValNat 2 n.val = n.val ∧
  c < 5^b ∧ (roots5 b).all (fun r => r ≤ 1 || c < r) = true

instance (n : Fin 50) : Decidable (smallOK n) := by unfold smallOK; infer_instance

theorem small_check : ∀ n : Fin 50, 3 ≤ n.val → smallOK n := by
  decide +kernel


end OMA.S_oeis_a381949

namespace OMA.S_oeis_a381949

theorem pval_pow_le {p x : ℕ} [Fact p.Prime] (hx : 0 < x) :
    p ^ padicValNat p x ≤ x :=
  Nat.le_of_dvd hx ((padicValNat_dvd_iff_le hx.ne').2 le_rfl)

theorem power_comp {n : ℕ} (hn : 50 ≤ n) : n * (197*4^n) < 5^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hi := ih (by omega)
    rw [Nat.add_succ, pow_succ 4, pow_succ 5]
    have ht : (50+k).succ * (197*(4^(50+k)*4)) ≤ ((50+k)*(197*4^(50+k)))*5 := by
      have hh : 4*((50+k)+1) ≤ 5*(50+k) := by omega
      have ht' := Nat.mul_le_mul_right (197*4^(50+k)) hh
      convert ht' using 1 <;> (try simp only [Nat.succ_eq_add_one]) <;> ring
    exact ht.trans_lt (Nat.mul_lt_mul_of_pos_right hi (by decide))

theorem bign_lower {n : ℕ} (hn : 50 ≤ n) (k : ℕ) (hk : k ≤ 14*2^(n-padicValNat 2 n)) :
    k^2+1 < 5^(n-padicValNat 5 n) := by
  have h2 : 14*2^(n-padicValNat 2 n) ≤ 14*2^n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le ..))
  have hh := Nat.pow_le_pow_left (hk.trans h2) 2
  have he : (14*2^n)^2 = 196*4^n := by
    rw [mul_pow, ←pow_mul, mul_comm n 2, pow_mul]
    rfl
  rw [he] at hh
  have ht : 1 ≤ 4^n := Nat.one_le_pow _ _ (by decide)
  have hL : k^2+1 ≤ 197*4^n := by omega
  have hv := pval_pow_le (p:=5) (show 0 < n by omega)
  have hvr : padicValNat 5 n ≤ n := by
    have hx := two_mul_le_pow (padicValNat 5 n)
    have hy := Nat.pow_le_pow_left (show 2 ≤ 5 by decide) (padicValNat 5 n)
    omega
  by_contra h
  have hP : 5^(n-padicValNat 5 n) ≤ 197*4^n := (Nat.le_of_not_gt h).trans hL
  have hp := Nat.mul_le_mul hP hv
  rw [←pow_add, Nat.sub_add_cancel hvr, mul_comm (197*4^n) n] at hp
  exact (Nat.not_lt_of_ge hp) (power_comp hn)

theorem fifth_bound {k b : ℕ} (hk : 1 < k) (hn : ¬5 ∣ k) (h : 5^b ∣ k^4-1) :
    5^b ≤ k^2+1 := by
  have he (a : ℕ) : a^2-1 = (a+1)*(a-1) := by
    simpa using Nat.pow_two_sub_pow_two a 1
  have hf : k^4-1 = (k^2+1)*((k+1)*(k-1)) := by
    rw [show 4 = 2*2 by decide, pow_mul, he (k^2), he k]
  have v : b ≤ padicValNat 5 (k^4-1) := (padicValNat_dvd_iff_le
     (pow_sub_pos hk (show 0<4 by decide)).ne').1 h
  rw [hf, padicValNat.mul (by omega) (Nat.mul_ne_zero (by omega) (by omega)),
    padicValNat.mul (by omega) (by omega)] at v
  have h0 : k%5 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn
  have hlt : k%5 < 5 := Nat.mod_lt _ (by decide)
  have hp : (k+1)%5 = (k%5+1)%5 := by rw [Nat.add_mod k 1]
  have hm : (k-1)%5 = k%5-1 := by omega
  have hs : (k^2+1)%5 = ((k%5)^2+1)%5 := by
    conv_lhs => rw [Nat.add_mod, Nat.pow_mod]
    conv_rhs => rw [Nat.add_mod ((k%5)^2) 1]
  have hb : b ≤ padicValNat 5 (k^2+1) ∨ b ≤ padicValNat 5 (k+1) ∨ b ≤ padicValNat 5 (k-1) := by
    interval_cases hr : k%5
    · contradiction
    · right; right
      rw [padicValNat.eq_zero_of_not_dvd (show ¬ 5 ∣ k^2+1 by simp [Nat.dvd_iff_mod_eq_zero,hs]),
          padicValNat.eq_zero_of_not_dvd (show ¬ 5 ∣ k+1 by simp [Nat.dvd_iff_mod_eq_zero,hp])] at v
      omega
    · left
      rw [padicValNat.eq_zero_of_not_dvd (show ¬ 5 ∣ k+1 by simp [Nat.dvd_iff_mod_eq_zero,hp]),
          padicValNat.eq_zero_of_not_dvd (show ¬ 5 ∣ k-1 by simp [Nat.dvd_iff_mod_eq_zero,hm])] at v
      omega
    · left
      rw [padicValNat.eq_zero_of_not_dvd (show ¬ 5 ∣ k+1 by simp [Nat.dvd_iff_mod_eq_zero,hp]),
          padicValNat.eq_zero_of_not_dvd (show ¬ 5 ∣ k-1 by simp [Nat.dvd_iff_mod_eq_zero,hm])] at v
      omega
    · right; left
      rw [padicValNat.eq_zero_of_not_dvd (show ¬ 5 ∣ k^2+1 by simp [Nat.dvd_iff_mod_eq_zero,hs]),
          padicValNat.eq_zero_of_not_dvd (show ¬ 5 ∣ k-1 by simp [Nat.dvd_iff_mod_eq_zero,hm])] at v
      omega
  rcases hb with h | h | h
  · exact Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (by omega)).2 h)
  · have hh := Nat.le_of_dvd (show 0 < k+1 by omega)
        ((padicValNat_dvd_iff_le (by omega : k+1 ≠ 0)).2 h)
    have hs2 := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 2 by decide)
    rw [pow_one] at hs2
    omega
  · have hh := Nat.le_of_dvd (show 0 < k-1 by omega)
        ((padicValNat_dvd_iff_le (by omega : k-1 ≠ 0)).2 h)
    have hs2 := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 2 by decide)
    rw [pow_one] at hs2
    omega

theorem speed_root {k n : ℕ} (hk : 1 < k) (hn : 0 < n) (hc : ¬5 ∣ k)
    (hs : HasSpeed (k^n) n) : 5^(n-padicValNat 5 n) ∣ k^4-1 := by
  have hk' : 1 < k^n := by simpa using Nat.pow_lt_pow_right hk hn
  have hc' : ¬5 ∣ k^n := fun h => hc (Nat.Prime.dvd_of_dvd_pow (by decide) h)
  have h := speed_le_fifth hk' hc' hs
  rw [←pow_mul, mul_comm n 4, pow_mul, fifth_pow_lte hk hc hn.ne'] at h
  apply (padicValNat_dvd_iff_le (pow_sub_pos hk (show 0<4 by decide)).ne').2
  omega

theorem candidate_valid {n k : ℕ} (hn : 0 < n) (hk : 1 < k) (ho : Odd k)
    (hv : padicValNat 5 k = 1) (hs : speedTwo k + padicValNat 2 n = n) :
    k ∈ {r : ℕ | 1 < r ∧ ¬ IsPerfectPower r ∧ HasSpeed (r^n) n} := by
  refine ⟨hk,?_,?_⟩
  · rintro ⟨j,e,he,hj⟩
    rw [←hj,padicValNat.pow] at hv
    have : 0 < padicValNat 5 j := by
      by_contra h
      have h0 : padicValNat 5 j = 0 := by omega
      simp [h0] at hv
    have hmul := Nat.mul_le_mul_left e (show 1 ≤ padicValNat 5 j by omega)
    omega
  · have hk' : 1 < k^n := by simpa using Nat.pow_lt_pow_right hk hn
    have hd : 5 ∣ k^n := dvd_pow (dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 5 k)) hn.ne'
    have hh := hasSpeed_of_five hk' ho.pow hd
    change HasSpeed (k^n) (speedTwo (k^n)) at hh
    rwa [speedTwo_pow hk ho hn, hs] at hh

end OMA.S_oeis_a381949

open OMA.S_oeis_a381949 in
theorem OMA.solution : type_of% @OMA.S_oeis_a381949.main := by
  intro n hn k hk
  by_contra h5
  have hnpos : 0 < n := by omega
  have hkpos : 1 < k := hk.1.1
  have hroot := speed_root hk.1.1 hnpos h5 hk.1.2.2
  by_cases hlarge : 50 ≤ n
  · have ha : 2 ≤ n-padicValNat 2 n := by
      have h := two_mul_le_pow (padicValNat 2 n)
      have hh := pval_pow_le (p:=2) hnpos
      omega
    obtain ⟨c,hc,ho,hv,hs,hbound⟩ := finite_candidate ha
    have hv2 : padicValNat 2 n ≤ n := by omega
    have hsum : speedTwo c + padicValNat 2 n = n := by omega
    have hkc : k ≤ c := hk.2 (candidate_valid hnpos hc ho hv hsum)
    exact (Nat.not_lt_of_ge (fifth_bound hk.1.1 h5 hroot))
      (bign_lower hlarge k (hkc.trans hbound))
  · let j : Fin 50 := ⟨n, by omega⟩
    obtain ⟨ho,hc,hv,hs,hcb,hall⟩ := small_check j (by exact hn)
    let c := smallC[n]?.getD 0
    change c%2=1 at ho
    change 1<c at hc
    change padicValNat 5 c=1 at hv
    change speedTwo c + padicValNat 2 n = n at hs
    change c < 5^(n-padicValNat 5 n) at hcb
    have hkc : k ≤ c := hk.2 (candidate_valid hnpos hc (Nat.odd_iff.mpr ho) hv hs)
    have hmod : k^4 ≡ 1 [MOD 5^(n-padicValNat 5 n)] := by
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (by
        have := pow_sub_pos hk.1.1 (show 0<4 by decide)
        omega)).2
      exact hroot
    have hmem := root_mem _ k (hkc.trans_lt hcb) hmod
    have hfail := List.all_eq_true.mp hall k hmem
    change (decide (k≤1) || decide (c<k)) = true at hfail
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hfail
    omega

