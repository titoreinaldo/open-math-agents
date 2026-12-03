import OMAStatements.S_mo_393617

/-!
# A finite arrangement with four points, planes and lines at each required incidence

Label planar lines by four digits from 0 to 3. On the line with label b the
ordinate at x is the sum of bⱼ 20ʲ (x − j). At x = i only digit i can change
without changing the ordinate. At x = 4 the ordinates distinguish all labels.

For each assignment s of a digit to every planar line, take the plane whose
height at (x,y) is the sum of sᵦ wᵦ (y − rowᵦ(x)). Take distinct powers of
100000 for the weights. The selected points then have integer coordinates and the
plane equations have integer coefficients. Changing digit sᵦ preserves the line
over b. At x = 4 the ordinates lie between 0 and 26592. Differences between
the coefficients of two lifted heights have absolute value at most 79776.
Uniqueness of the resulting bounded base expansion forces all other digits to agree.

Select the lifted points at x = 0, 1, 2, 3. These give four points per line.
Varying one sheet digit gives four planes per line. Inside each plane, varying
one planar digit gives the four lines through any selected point of that plane.
-/

namespace SebaldArrangement

open OMA.S_mo_393617 Finset
noncomputable section

abbrev Digit := Fin 4
abbrev Label := Digit → Digit
abbrev Sheet := Label → Digit

private theorem base_unique {B : ℤ} (hB : 0 < B) {n : ℕ} (a : Fin n → ℤ) (small : ∀ i, |a i| < B)
    (zero : ∑ i, a i * B ^ i.val = 0) : ∀ i, a i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail := ∑ i : Fin n, a i.succ * B ^ i.val
    have eq : a 0 + tail * B = 0 := by
      simpa [tail, Fin.sum_univ_succ, Finset.sum_mul, pow_succ, mul_assoc] using zero
    have first : a 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-tail, by linear_combination eq⟩ (small 0)
    have rest : tail = 0 := by
      rw [first, zero_add] at eq
      exact (mul_eq_zero.mp eq).resolve_right (ne_of_gt hB)
    exact Fin.cases first (ih (fun i => a i.succ) (fun i => small i.succ) rest)

private def slope (b : Label) : ℤ := ∑ j : Digit, (b j : ℤ) * 20 ^ j.val
private def offset (b : Label) : ℤ := -∑ j : Digit, ((b j : ℤ) * 20 ^ j.val) * j.val
private def value (b : Label) (x : ℤ) : ℤ := slope b * x + offset b
private def row (b : Label) (x : ℝ) : ℝ := (slope b : ℝ) * x + offset b

private theorem value_sum (b : Label) (x : ℤ) :
    value b x = ∑ j : Digit, ((b j : ℤ) * (x - (j.val : ℤ))) * 20 ^ j.val := by
  simp only [value, slope, offset, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem value_eq {b c : Label} {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ 4) :
    value b x = value c x ↔ ∀ j : Digit, (j.val : ℤ) ≠ x → b j = c j := by
  rw [value_sum, value_sum]
  constructor
  · intro eq
    let a (j : Digit) : ℤ := ((b j : ℤ) - (c j : ℤ)) * (x - (j.val : ℤ))
    have ha (j : Digit) : |a j| < 20 := by
      have hb := (b j).isLt
      have hc := (c j).isLt
      have hj := j.isLt
      have h₁ : |(b j : ℤ) - (c j : ℤ)| ≤ 3 := by rw [abs_le]; omega
      have h₂ : |x - (j.val : ℤ)| ≤ 4 := by rw [abs_le]; omega
      dsimp [a]
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul h₁ h₂ (abs_nonneg _) (by decide)) (by decide)
    have hz : ∑ j : Digit, a j * 20 ^ j.val = 0 := by
      convert sub_eq_zero.mpr eq using 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intros
      dsimp [a]
      ring
    intro j h
    have hj := base_unique (by decide : (0 : ℤ) < 20) a ha hz j
    have hne : x - (j.val : ℤ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hb : (b j : ℤ) = (c j : ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right hne)
    exact Fin.ext (by exact_mod_cast hb)
  · intro h
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (j.val : ℤ) = x
    · simp [hj]
    · rw [h j hj]

private theorem at_four {b c : Label} (eq : value b 4 = value c 4) : b = c := by
  funext j
  exact (value_eq (by decide) (by decide)).mp eq j (by have := j.isLt; omega)

private theorem row_int (b : Label) (x : ℤ) : row b x = (value b x : ℝ) := by
  simp [row, value]

private def exponent (b : Label) : ℕ := (Fintype.equivFin Label b).val
private def weight (b : Label) : ℝ := (100000 : ℝ) ^ exponent b

private theorem separate {a c : Label → ℤ} (small : ∀ b, |a b - c b| < 100000)
    (h : ∑ b, (a b : ℝ) * weight b = ∑ b, (c b : ℝ) * weight b) : a = c := by
  classical
  let e := Fintype.equivFin Label
  let d (i : Fin (Fintype.card Label)) : ℤ := a (e.symm i) - c (e.symm i)
  unfold weight at h
  have eqZ : ∑ b, a b * (100000 : ℤ) ^ exponent b = ∑ b, c b * (100000 : ℤ) ^ exponent b := by
    exact_mod_cast h
  have hz : ∑ b, (a b - c b) * (100000 : ℤ) ^ exponent b = 0 := by
    simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr eqZ
  have hz' : ∑ i, d i * (100000 : ℤ) ^ i.val = 0 := by
    rw [← hz]
    exact Fintype.sum_equiv e.symm _ _ (by intro i; simp [d, exponent, e])
  have all := base_unique (by decide : (0 : ℤ) < 100000) d (fun i => small (e.symm i)) hz'
  funext b
  exact sub_eq_zero.mp (by simpa [d] using all (e b))

private theorem value_four_bounds (b : Label) : 0 ≤ value b 4 ∧ value b 4 ≤ 26592 := by
  have h0 := (b (0 : Digit)).isLt
  have h1 := (b (1 : Digit)).isLt
  have h2 := (b (2 : Digit)).isLt
  have h3 := (b (3 : Digit)).isLt
  norm_num [value_sum, Fin.sum_univ_succ, Fin.succ]
  omega

end
end SebaldArrangement

namespace SebaldArrangement

open OMA.S_mo_393617
noncomputable section

private def vec (x y z : ℝ) : Point := WithLp.toLp 2 ![x, y, z]

private theorem vec_ext {p q : Point} (hx : p 0 = q 0) (hy : p 1 = q 1)
    (hz : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private def lineMap (a c : ℝ) : ℝ →ₗ[ℝ] Point where
  toFun x := vec x (a*x) (c*x)
  map_add' x y := by
    apply vec_ext
    · rfl
    · exact mul_add a x y
    · exact mul_add c x y
  map_smul' r x := by
    apply vec_ext
    · rfl
    · change a * (r*x) = r*(a*x)
      ring
    · change c * (r*x) = r*(c*x)
      ring

private def planeMap (u v : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Point where
  toFun x := vec (x 0) (x 1) (u*x 0 + v*x 1)
  map_add' x y := by
    apply vec_ext
    · rfl
    · rfl
    · change u*(x 0 + y 0) + v*(x 1 + y 1) = (u*x 0 + v*x 1) + (u*y 0 + v*y 1)
      ring
  map_smul' r x := by
    apply vec_ext
    · rfl
    · rfl
    · change u*(r*x 0) + v*(r*x 1) = r*(u*x 0 + v*x 1)
      ring

private def graphLine (a b c d : ℝ) : Flat :=
  AffineSubspace.mk' (vec 0 b d) (lineMap a c).range
private def graphPlane (u v w : ℝ) : Flat :=
  AffineSubspace.mk' (vec 0 0 w) (planeMap u v).range

private theorem line_rank (a b c d : ℝ) : Module.finrank ℝ (graphLine a b c d).direction = 1 := by
  have inj : Function.Injective (lineMap a c) := fun _ _ h => congrArg (fun p : Point => p 0) h
  rw [graphLine, AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj inj]
  exact Module.finrank_self ℝ

private theorem plane_rank (u v w : ℝ) : Module.finrank ℝ (graphPlane u v w).direction = 2 := by
  have inj : Function.Injective (planeMap u v) := by
    intro x y h
    funext i
    fin_cases i
    · exact congrArg (fun p : Point => p 0) h
    · exact congrArg (fun p : Point => p 1) h
  rw [graphPlane, AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj inj]
  exact Module.finrank_fin_fun ℝ

private theorem mem_graphLine (p : Point) (a b c d : ℝ) :
    p ∈ graphLine a b c d ↔ p 1 = a*p 0 + b ∧ p 2 = c*p 0 + d := by
  rw [graphLine, AffineSubspace.mem_mk']
  constructor
  · rintro ⟨t, h⟩
    have hx : t = p 0 - 0 := congrArg (fun q : Point => q 0) h
    have hy : a*t = p 1 - b := congrArg (fun q : Point => q 1) h
    have hz : c*t = p 2 - d := congrArg (fun q : Point => q 2) h
    rw [sub_zero] at hx
    subst t
    constructor <;> linarith
  · rintro ⟨hy,hz⟩
    refine ⟨p 0, vec_ext ?_ ?_ ?_⟩
    · exact (sub_zero _).symm
    · change a*p 0 = p 1 - b
      linarith
    · change c*p 0 = p 2 - d
      linarith

private theorem mem_graphPlane (p : Point) (u v w : ℝ) :
    p ∈ graphPlane u v w ↔ p 2 = u*p 0 + v*p 1 + w := by
  rw [graphPlane, AffineSubspace.mem_mk']
  constructor
  · rintro ⟨t,h⟩
    have hx : t 0 = p 0 - 0 := congrArg (fun q : Point => q 0) h
    have hy : t 1 = p 1 - 0 := congrArg (fun q : Point => q 1) h
    have hz : u*t 0 + v*t 1 = p 2 - w := congrArg (fun q : Point => q 2) h
    rw [sub_zero] at hx hy
    rw [hx,hy] at hz
    linarith
  · intro h
    refine ⟨![p 0,p 1], vec_ext ?_ ?_ ?_⟩
    · exact (sub_zero _).symm
    · exact (sub_zero _).symm
    · change u*p 0 + v*p 1 = p 2 - w
      linarith

end
end SebaldArrangement

namespace SebaldArrangement

open OMA.S_mo_393617 Finset
noncomputable section

private def coeff (s : Sheet) (b : Label) : ℝ := (s b : ℝ) * weight b
private def xCoeff (s : Sheet) : ℝ := ∑ b, -(coeff s b * (slope b : ℝ))
private def yCoeff (s : Sheet) : ℝ := ∑ b, coeff s b
private def constant (s : Sheet) : ℝ := ∑ b, -(coeff s b * (offset b : ℝ))
private def height (s : Sheet) (x y : ℝ) : ℝ := xCoeff s*x + yCoeff s*y + constant s

private theorem height_sum (s : Sheet) (x y : ℝ) :
    height s x y = ∑ b, coeff s b * (y - row b x) := by
  simp only [height, xCoeff, yCoeff, constant, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  dsimp [row]
  ring

private def sheet (s : Sheet) : Flat := graphPlane (xCoeff s) (yCoeff s) (constant s)
private def lift (s : Sheet) (b : Label) : Flat :=
  graphLine (slope b) (offset b) (xCoeff s + yCoeff s * slope b) (yCoeff s * offset b + constant s)
private def site (s : Sheet) (b : Label) (x : ℝ) : Point := vec x (row b x) (height s x (row b x))

private theorem mem_sheet (p : Point) (s : Sheet) : p ∈ sheet s ↔ p 2 = height s (p 0) (p 1) :=
  mem_graphPlane ..

private theorem mem_lift (p : Point) (s : Sheet) (b : Label) :
    p ∈ lift s b ↔ p 1 = row b (p 0) ∧ p 2 = height s (p 0) (row b (p 0)) := by
  rw [lift, mem_graphLine]
  dsimp [height,row]
  constructor <;> rintro ⟨hy,hz⟩ <;> refine ⟨hy, ?_⟩ <;> rw [hz] <;> ring

private theorem site_mem (s : Sheet) (b : Label) (x : ℝ) : site s b x ∈ lift s b :=
  (mem_lift ..).mpr ⟨rfl,rfl⟩

private theorem agree_on_row {s r : Sheet} {b : Label} (h : ∀ c, c ≠ b → s c = r c) (x : ℝ) :
    height s x (row b x) = height r x (row b x) := by
  rw [height_sum,height_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases e : c = b
  · subst c
    simp
  · simp only [coeff,h c e]

private theorem row_four (b : Label) : row b 4 = (value b 4 : ℝ) := by
  simpa using row_int b 4

private def profile (s : Sheet) (b c : Label) : ℤ := (s c : ℤ) * (value b 4 - value c 4)

private theorem profile_small (s r : Sheet) (b c : Label) :
    |profile s b c - profile r b c| < 100000 := by
  have bd := value_four_bounds b
  have cd := value_four_bounds c
  have hs := (s c).isLt
  have hr := (r c).isLt
  have h₁ : |(s c : ℤ) - (r c : ℤ)| ≤ 3 := by rw [abs_le]; omega
  have h₂ : |value b 4 - value c 4| ≤ 26592 := by rw [abs_le]; omega
  unfold profile
  rw [← sub_mul, abs_mul]
  exact lt_of_le_of_lt (mul_le_mul h₁ h₂ (abs_nonneg _) (by decide)) (by decide)

private theorem height_four (s : Sheet) (b : Label) :
    height s 4 (row b 4) = ∑ c, (profile s b c : ℝ) * weight c := by
  rw [height_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [coeff, profile, row_four, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  ring

private theorem lift_le_iff (s r : Sheet) (b : Label) :
    lift s b ≤ sheet r ↔ ∀ c, c ≠ b → s c = r c := by
  constructor
  · intro h c hc
    have atPoint := (mem_sheet _ r).mp (h (site_mem s b 4))
    change height s 4 (row b 4) = height r 4 (row b 4) at atPoint
    rw [height_four,height_four] at atPoint
    have eq := congrFun (separate (profile_small s r b) atPoint) c
    have hn : value b 4 - value c 4 ≠ 0 := sub_ne_zero.mpr (fun e => hc (at_four e).symm)
    have digit : (s c : ℤ) = (r c : ℤ) := mul_right_cancel₀ hn eq
    exact Fin.ext (by exact_mod_cast digit)
  · intro h p hp
    obtain ⟨hy,hz⟩ := (mem_lift ..).mp hp
    exact (mem_sheet ..).mpr (by rw [hy,hz,agree_on_row h])

private theorem lift_le (s : Sheet) (b : Label) : lift s b ≤ sheet s :=
  (lift_le_iff ..).mpr (fun _ _ => rfl)

private theorem lift_same {s r : Sheet} {b : Label} (h : lift s b ≤ sheet r) :
    lift s b = lift r b := by
  apply AffineSubspace.ext
  intro p
  rw [mem_lift,mem_lift,agree_on_row ((lift_le_iff ..).mp h)]

private theorem sheet_inj : Function.Injective sheet := by
  intro s r h
  funext c
  obtain ⟨b,hb⟩ := exists_ne c
  have hl := lift_le s b
  rw [h] at hl
  exact (lift_le_iff ..).mp hl c hb.symm

private theorem label_of_lift {s r : Sheet} {b c : Label} (h : lift s b = lift r c) : b = c := by
  have hp := site_mem s b 4
  rw [h] at hp
  have hr := ((mem_lift ..).mp hp).1
  change row b 4 = row c 4 at hr
  rw [row_four,row_four] at hr
  exact at_four (by exact_mod_cast hr)

private theorem row_digit (b c : Label) (i : Digit) :
    row b (i.val : ℝ) = row c (i.val : ℝ) ↔ ∀ j, j ≠ i → b j = c j := by
  have castRow (d : Label) : row d (i.val : ℝ) = (value d i.val : ℝ) := by
    simpa using row_int d (i.val : ℤ)
  rw [castRow,castRow,Int.cast_inj,value_eq (by positivity) (by have := i.isLt; omega)]
  have same (j : Digit) : ((j.val : ℤ) ≠ (i.val : ℤ)) ↔ j ≠ i := by
    apply not_congr
    constructor
    · intro h
      exact Fin.ext (by exact_mod_cast h)
    · rintro rfl
      rfl
  simp only [same]

end
end SebaldArrangement

namespace SebaldArrangement

open OMA.S_mo_393617 Finset
noncomputable section

private def points : Finset Point := by
  classical
  exact univ.image (fun t : Sheet × Label × Digit => site t.1 t.2.1 (t.2.2.val : ℝ))
private def lines : Finset Flat := by
  classical
  exact univ.image (fun t : Sheet × Label => lift t.1 t.2)
private def planes : Finset Flat := by
  classical
  exact univ.image sheet

private theorem mem_points (p : Point) :
    p ∈ points ↔ ∃ (s : Sheet) (b : Label) (i : Digit), site s b (i.val : ℝ) = p := by
  classical
  simp [points]
private theorem mem_lines (l : Flat) : l ∈ lines ↔ ∃ (s : Sheet) (b : Label), lift s b = l := by
  classical
  simp [lines]
private theorem mem_planes (H : Flat) : H ∈ planes ↔ ∃ s : Sheet, sheet s = H := by
  classical
  simp [planes]

private theorem update_eq {α : Type*} [DecidableEq α] (s r : α → Digit) (b : α)
    (h : ∀ c, c ≠ b → s c = r c) : Function.update s b (r b) = r := by
  funext c
  by_cases e : c = b
  · subst c
    simp
  · simp [Function.update_of_ne e,h c e]

private theorem count_four {α : Type*} (S : Set α) (f : Digit → α) (inj : Function.Injective f)
    (mem : ∀ a, a ∈ S ↔ a ∈ Set.range f) : S.ncard = 4 := by
  rw [Set.ext mem,Set.ncard_range_of_injective inj]
  simp [Digit]

private abbrev PointList (P : Finset Point) := ∀ p, p ∈ P ↔
  ∃ (s : Sheet) (b : Label) (i : Digit), site s b (i.val : ℝ) = p
private abbrev LineList (L : Finset Flat) := ∀ l, l ∈ L ↔ ∃ (s : Sheet) (b : Label), lift s b = l
private abbrev PlaneList (F : Finset Flat) := ∀ H, H ∈ F ↔ ∃ s : Sheet, sheet s = H

private theorem lists : ∃ P L F, PointList P ∧ LineList L ∧ PlaneList F :=
  ⟨points,lines,planes,mem_points,mem_lines,mem_planes⟩

private theorem points_on {P : Finset Point} (hP : PointList P) (s : Sheet) (b : Label) :
    {p | p ∈ P ∧ p ∈ lift s b}.ncard = 4 := by
  apply count_four _ (fun i : Digit => site s b (i.val : ℝ))
  · intro i j h
    have eq : (i.val : ℝ) = (j.val : ℝ) := congrArg (fun p : Point => p 0) h
    exact Fin.ext (by exact_mod_cast eq)
  · intro p
    constructor
    · rintro ⟨hp,hl⟩
      obtain ⟨r,c,i,rfl⟩ := (hP p).mp hp
      obtain ⟨hy,hz⟩ := (mem_lift ..).mp hl
      exact ⟨i,vec_ext rfl hy.symm hz.symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(hP _).mpr ⟨s,b,i,rfl⟩,site_mem ..⟩

private theorem planes_on {F : Finset Flat} (hF : PlaneList F) (s : Sheet) (b : Label) :
    {H | H ∈ F ∧ lift s b ≤ H}.ncard = 4 := by
  apply count_four _ (fun d : Digit => sheet (Function.update s b d))
  · intro i j h
    simpa using congrFun (sheet_inj h) b
  · intro H
    constructor
    · rintro ⟨hH,hl⟩
      obtain ⟨r,rfl⟩ := (hF H).mp hH
      exact ⟨r b,congrArg sheet (update_eq s r b ((lift_le_iff ..).mp hl))⟩
    · rintro ⟨d,rfl⟩
      refine ⟨(hF _).mpr ⟨_,rfl⟩,(lift_le_iff ..).mpr ?_⟩
      intro c hc
      simp [Function.update_of_ne hc]

private theorem lines_at {L : Finset Flat} (hL : LineList L) (t s : Sheet) (c : Label) (i : Digit)
    (hp : site t c (i.val : ℝ) ∈ sheet s) :
    {l | l ∈ L ∧ site t c (i.val : ℝ) ∈ l ∧ l ≤ sheet s}.ncard = 4 := by
  apply count_four _ (fun d : Digit => lift s (Function.update c i d))
  · intro j k h
    simpa using congrFun (label_of_lift h) i
  · intro l
    constructor
    · rintro ⟨hl,hm,hle⟩
      obtain ⟨r,b,rfl⟩ := (hL l).mp hl
      have hy : row c (i.val : ℝ) = row b (i.val : ℝ) := ((mem_lift ..).mp hm).1
      have ub := update_eq c b i ((row_digit c b i).mp hy)
      exact ⟨b i,(congrArg (lift s) ub).trans (lift_same hle).symm⟩
    · rintro ⟨d,rfl⟩
      let b := Function.update c i d
      have hy : row c (i.val : ℝ) = row b (i.val : ℝ) := by
        apply (row_digit ..).mpr
        intro j hj
        simp [b,Function.update_of_ne hj]
      have hz := (mem_sheet ..).mp hp
      change (site t c (i.val : ℝ)) 2 = height s (i.val : ℝ) (row c (i.val : ℝ)) at hz
      exact ⟨(hL _).mpr ⟨s,b,rfl⟩,(mem_lift ..).mpr ⟨hy,hz.trans (congrArg _ hy)⟩,lift_le ..⟩

end
end SebaldArrangement

open SebaldArrangement

theorem OMA.solution : type_of% @OMA.S_mo_393617.main := by
  obtain ⟨P,L,F,hP,hL,hF⟩ := lists
  refine ⟨P,L,F,?_,?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨s,b,rfl⟩ := (hL l).mp hl
    exact line_rank ..
  · intro H hH
    obtain ⟨s,rfl⟩ := (hF H).mp hH
    exact plane_rank ..
  · let s : Sheet := fun _ => 0
    let b : Label := fun _ => 0
    let i : Digit := 0
    exact ⟨_,(hP _).mpr ⟨s,b,i,rfl⟩,_,(hF _).mpr ⟨s,rfl⟩,lift_le s b (site_mem ..)⟩
  · intro l hl
    obtain ⟨s,b,rfl⟩ := (hL l).mp hl
    exact ⟨points_on hP s b,planes_on hF s b⟩
  · intro p hp H hH hm
    obtain ⟨s,b,i,rfl⟩ := (hP p).mp hp
    obtain ⟨r,rfl⟩ := (hF H).mp hH
    exact lines_at hL s r b i hm
