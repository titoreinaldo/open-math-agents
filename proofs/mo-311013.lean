import OMAStatements.S_mo_311013

/-! A barycentric coordinate formula for arbitrary prescribed inradius ratios,
using successive normalized homogeneous perimeters. -/

namespace ElkiesCoordinates
open OMA.S_mo_311013
noncomputable section

private theorem diag_symm (k s t : ℝ) : diagonal k s t = diagonal k t s := by
  unfold diagonal
  congr 1
  ring

private theorem diag_sq {k s t : ℝ} (hk : -1 ≤ k) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    diagonal k s t ^ 2 = s ^ 2 + t ^ 2 + 2 * k * s * t := by
  apply Real.sq_sqrt
  nlinarith [sq_nonneg (s-t), mul_nonneg (mul_nonneg (by linarith : 0 ≤ k+1) hs) ht]

private theorem diag_nn (k s t : ℝ) : 0 ≤ diagonal k s t := Real.sqrt_nonneg _

/-- Adding length to one summand changes the resultant length by an amount
between the projected increment and the full increment. -/
private theorem diag_add {k s t d : ℝ} (hl : -1 ≤ k) (hh : k ≤ 1) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hd : 0 ≤ d) :
    diagonal k s t + k*d ≤ diagonal k s (t+d) ∧
    diagonal k s (t+d) ≤ diagonal k s t + d := by
  have H := diag_sq hl hs ht
  have H' := diag_sq hl hs (add_nonneg ht hd)
  have hn := diag_nn k s t
  have hn' := diag_nn k s (t+d)
  have hkk : 0 ≤ 1-k^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+k) (by linarith : 0 ≤ 1-k)]
  have sum : diagonal k s t ≤ s+t := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1-k) hs) ht,
      sq_nonneg (diagonal k s t - (s+t))]
  have proj1 : s+k*t ≤ diagonal k s t := by
    by_contra! h
    nlinarith [sq_lt_sq' (by linarith : -(s+k*t) < diagonal k s t) h,
      mul_nonneg hkk (sq_nonneg t)]
  have proj2 : t+k*s ≤ diagonal k s t := by
    by_contra! h
    nlinarith [sq_lt_sq' (by linarith : -(t+k*s) < diagonal k s t) h,
      mul_nonneg hkk (sq_nonneg s)]
  have low : k*diagonal k s t ≤ t+k*s := by
    rcases le_total 0 k with hk | hk
    · nlinarith [mul_le_mul_of_nonneg_left sum hk,
        mul_nonneg (by linarith : 0 ≤ 1-k) ht]
    · nlinarith [mul_le_mul_of_nonpos_left proj1 hk, mul_nonneg hkk ht]
  constructor
  · by_contra! h
    have hh' : diagonal k s (t+d)^2 < (diagonal k s t+k*d)^2 :=
      sq_lt_sq' (by linarith) h
    nlinarith [mul_nonneg (sub_nonneg.mpr low) hd, mul_nonneg hkk (sq_nonneg d)]
  · by_contra! h
    have hh' : (diagonal k s t+d)^2 < diagonal k s (t+d)^2 :=
      sq_lt_sq' (by linarith) h
    nlinarith [mul_nonneg (sub_nonneg.mpr proj2) hd]

private theorem diag_growth {k s t S T : ℝ} (hl : -1 ≤ k) (hh : k ≤ 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hS : s ≤ S) (hT : t ≤ T) :
    k*((S-s)+(T-t)) ≤ diagonal k S T - diagonal k s t ∧
    diagonal k S T - diagonal k s t ≤ (S-s)+(T-t) := by
  have A := diag_add hl hh ht hs (sub_nonneg.mpr hS)
  rw [show s + (S-s) = S by ring, diag_symm k t s, diag_symm k t S] at A
  have B := diag_add hl hh (hs.trans hS) ht (sub_nonneg.mpr hT)
  rw [show t + (T-t) = T by ring] at B
  constructor <;> nlinarith [A.1,A.2,B.1,B.2]

private theorem cos_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : a < b+c) (hB : b < a+c) (hC : c < a+b) :
    -1 < cosine a b c ∧ cosine a b c < 1 := by
  have den : 0 < 2*b*c := by positivity
  unfold cosine
  constructor
  · apply (lt_div_iff₀ den).2
    nlinarith [mul_pos (by linarith : 0 < b+c-a) (by linarith : 0 < b+c+a)]
  · apply (div_lt_iff₀ den).2
    nlinarith [mul_pos (by linarith : 0 < a-b+c) (by linarith : 0 < a+b-c)]

/-- In a nondegenerate triangle every coordinate strictly increases the
homogeneous perimeter. The identity `c * cos B + b * cos C = a` gives the
coefficient of the barycentric coordinate at the opposite vertex. -/
theorem face_growth {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : a<b+c) (hB : b<a+c) (hC : c<a+b) :
    ∃ m : ℝ, 0 < m ∧ ∀ u v w U V W : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u ≤ U → v ≤ V → w ≤ W →
      m*((U-u)+(V-v)+(W-w)) ≤ face a b c U V W - face a b c u v w ∧
      face a b c U V W - face a b c u v w ≤ (a+b+c)*((U-u)+(V-v)+(W-w)) := by
  have B := cos_bounds hb ha hc hB hA (by linarith)
  have C := cos_bounds hc ha hb hC (by linarith) (by linarith)
  have proj : c*cosine b a c + b*cosine c a b = a := by
    unfold cosine
    field_simp
    ring
  let m := min (2*a) (min (a*(1+cosine c a b)) (a*(1+cosine b a c)))
  refine ⟨m, lt_min (by positivity) (lt_min (mul_pos ha (by linarith [C.1])) (mul_pos ha (by linarith [B.1]))), ?_⟩
  intro u v w U V W hu hv hw hU hV hW
  have qb := diag_growth B.1.le B.2.le (mul_nonneg hc.le hu) (mul_nonneg ha.le hw)
    (mul_le_mul_of_nonneg_left hU hc.le) (mul_le_mul_of_nonneg_left hW ha.le)
  have qc := diag_growth C.1.le C.2.le (mul_nonneg hb.le hu) (mul_nonneg ha.le hv)
    (mul_le_mul_of_nonneg_left hU hb.le) (mul_le_mul_of_nonneg_left hV ha.le)
  have mA : m≤2*a := min_le_left _ _
  have mB : m≤a*(1+cosine c a b) := (min_le_right _ _).trans (min_le_left _ _)
  have mC : m≤a*(1+cosine b a c) := (min_le_right _ _).trans (min_le_right _ _)
  change _ ≤ (a*(U+V+W)+_+_)-(a*(u+v+w)+_+_) ∧ _ ≤ _
  constructor
  · nlinarith [qb.1,qc.1, congrArg (fun z : ℝ => z*(U-u)) proj,
      mul_nonneg (sub_nonneg.mpr mA) (sub_nonneg.mpr hU),
      mul_nonneg (sub_nonneg.mpr mB) (sub_nonneg.mpr hV),
      mul_nonneg (sub_nonneg.mpr mC) (sub_nonneg.mpr hW)]
  · unfold face
    nlinarith [qb.2,qc.2,mul_nonneg (by linarith : 0≤b+c-a) (sub_nonneg.mpr hV),
      mul_nonneg (by linarith : 0≤b+c-a) (sub_nonneg.mpr hW)]

end
end ElkiesCoordinates

namespace ElkiesCoordinates
open OMA.S_mo_311013
noncomputable section

def scale (c : ℝ) (v : Triple) : Triple := fun i => c * v i
def positive (v : Triple) : Prop := ∀ i, 0 < v i

theorem mass_scale (c : ℝ) (v : Triple) : mass (scale c v) = c * mass v := by
  simp only [mass, scale]
  ring

theorem mass_pos {v : Triple} (hv : positive v) : 0 < mass v := by
  unfold mass
  linarith [hv 0, hv 1, hv 2]

theorem mass_le {u v : Triple} (hu : ∀ i, u i ≤ v i) : mass u ≤ mass v := by
  unfold mass
  linarith [hu 0, hu 1, hu 2]

theorem coord_le_mass {u : Triple} (hu : positive u) (i : Fin 3) : u i ≤ mass u := by
  unfold mass
  fin_cases i <;> dsimp <;> linarith [hu 0, hu 1, hu 2]

theorem normal_mass {u : Triple} (hu : positive u) : mass (normal u) = 1 := by
  have H := (mass_pos hu).ne'
  simp only [mass, normal] at *
  field_simp

theorem normal_pos {u : Triple} (hu : positive u) : positive (normal u) :=
  fun i => div_pos (hu i) (mass_pos hu)

theorem normal_scale {u : Triple} {c : ℝ} (hc : 0 < c) : normal (scale c u) = normal u := by
  funext i
  simp only [normal, scale, mass_scale]
  rw [mul_div_mul_left _ _ hc.ne']

structure ConeMap (F : Triple → Triple) where
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  ordered : lo ≤ hi
  hom : ∀ c v, 0 ≤ c → F (scale c v) = scale c (F v)
  inc : ∀ {u v : Triple}, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → ∀ i,
    lo * (mass v - mass u) ≤ F v i - F u i ∧
    F v i - F u i ≤ hi * (mass v - mass u)

namespace ConeMap
variable {F : Triple → Triple} (K : ConeMap F)
include K

theorem hi_pos : 0 < K.hi := K.lo_pos.trans_le K.ordered

theorem base_bounds {u : Triple} (hu : ∀ i, 0 ≤ u i) (i : Fin 3) :
    K.lo * mass u ≤ F u i ∧ F u i ≤ K.hi * mass u := by
  have zero : F (fun _ => 0) i = 0 := by
    have h : scale 0 u = (fun _ => 0) := by funext j; exact zero_mul _
    have z := congrFun (K.hom 0 u le_rfl) i
    rw [h] at z
    exact z.trans (zero_mul _)
  have b := K.inc (u := fun _ => 0) (v := u) (fun _ => le_rfl) hu i
  rw [zero] at b
  simpa only [mass, add_zero, sub_zero] using b

theorem preserves {u : Triple} (hu : positive u) : positive (F u) :=
  fun i => (mul_pos K.lo_pos (mass_pos hu)).trans_le (K.base_bounds (fun j => (hu j).le) i).1

def rate := 1 - K.lo / K.hi

theorem rate_nonneg : 0 ≤ K.rate :=
  sub_nonneg.mpr ((div_le_one K.hi_pos).2 K.ordered)

theorem rate_lt : K.rate < 1 := by
  unfold rate
  linarith [div_pos K.lo_pos K.hi_pos]

theorem positive_iter {v : Triple} (hv : positive v) (n : ℕ) : positive (F^[n] v) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact K.preserves ih

/-- An interval enclosing all component ratios loses a fixed fraction of its
length under one homogeneous update. -/
theorem step {a b : Triple} (ha : positive a) (hb : positive b) {l u : ℝ} (hl : 0 ≤ l)
    (low : ∀ i, l*b i ≤ a i) (high : ∀ i, a i ≤ u*b i) :
    ∃ L U : ℝ, l ≤ L ∧ U ≤ u ∧ U-L = K.rate*(u-l) ∧
      (∀ i, L*F b i ≤ F a i) ∧ (∀ i, F a i ≤ U*F b i) := by
  let t := mass a / mass b
  let c := K.lo / K.hi
  have cpos : 0 ≤ c := (div_pos K.lo_pos K.hi_pos).le
  have bm := mass_pos hb
  have lt0 := mass_le (u := scale l b) (v := a) low
  have ut0 := mass_le (u := a) (v := scale u b) high
  rw [mass_scale] at lt0 ut0
  have lt' : l ≤ t := (le_div_iff₀ bm).2 lt0
  have ut' : t ≤ u := (div_le_iff₀ bm).2 ut0
  have tmb : t * mass b = mass a := div_mul_cancel₀ _ bm.ne'
  have chi : c*K.hi = K.lo := div_mul_cancel₀ _ K.hi_pos.ne'
  have hu : 0 ≤ u := hl.trans (lt'.trans ut')
  refine ⟨l + c*(t-l), u - c*(u-t), ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg cpos (sub_nonneg.mpr lt')]
  · linarith [mul_nonneg cpos (sub_nonneg.mpr ut')]
  · dsimp [rate, c]
    ring
  · intro i
    have e := (K.inc (u := scale l b) (v := a) (fun j => mul_nonneg hl (hb j).le) low i).1
    rw [K.hom l b hl, mass_scale] at e
    change _ ≤ F a i - l * F b i at e
    have z := (K.base_bounds (fun j => (hb j).le) i).2
    have tbound : c*(t-l)*F b i ≤ K.lo * (mass a-l*mass b) := calc
      _ ≤ c*(t-l)*(K.hi*mass b) := mul_le_mul_of_nonneg_left z (mul_nonneg cpos (sub_nonneg.mpr lt'))
      _ = (c*K.hi)*(t*mass b-l*mass b) := by ring
      _ = _ := by rw [chi,tmb]
    linarith only [e,tbound]
  · intro i
    have e := (K.inc (u := a) (v := scale u b) (fun j => (ha j).le) high i).1
    rw [K.hom u b hu, mass_scale] at e
    change _ ≤ u * F b i - F a i at e
    have z := (K.base_bounds (fun j => (hb j).le) i).2
    have tbound : c*(u-t)*F b i ≤ K.lo * (u*mass b-mass a) := calc
      _ ≤ c*(u-t)*(K.hi*mass b) := mul_le_mul_of_nonneg_left z (mul_nonneg cpos (sub_nonneg.mpr ut'))
      _ = (c*K.hi)*(u*mass b-t*mass b) := by ring
      _ = _ := by rw [chi,tmb]
    linarith only [e,tbound]

theorem orbit_bounds {a b : Triple} (ha : positive a) (hb : positive b) {l u : ℝ} (hl : 0 ≤ l)
    (low : ∀ i, l*b i ≤ a i) (high : ∀ i, a i ≤ u*b i) (n : ℕ) :
    ∃ L U : ℝ, l ≤ L ∧ U-L = K.rate^n*(u-l) ∧
      (∀ i, L*F^[n] b i ≤ F^[n] a i) ∧ (∀ i, F^[n] a i ≤ U*F^[n] b i) := by
  induction n with
  | zero => exact ⟨l,u,le_rfl,by simp,low,high⟩
  | succ n ih =>
    obtain ⟨L,U,hL,gap,le,ge⟩ := ih
    obtain ⟨L',U',hL',_,gap',le',ge'⟩ := K.step (K.positive_iter ha n) (K.positive_iter hb n)
      (hl.trans hL) le ge
    refine ⟨L',U',hL.trans hL', ?_, ?_, ?_⟩
    · rw [gap',gap,pow_succ]
      ring
    · simpa only [Function.iterate_succ_apply'] using le'
    · simpa only [Function.iterate_succ_apply'] using ge'

end ConeMap
end
end ElkiesCoordinates

namespace ElkiesCoordinates
open OMA.S_mo_311013 Filter
noncomputable section

private theorem bracket {a b : Triple} (ha : positive a) (hb : positive b) :
    ∃ l u : ℝ, 0 < l ∧ (∀ i, l*b i ≤ a i) ∧ (∀ i, a i ≤ u*b i) := by
  let t (i : Fin 3) := a i / b i
  let l := min (t 0) (min (t 1) (t 2))
  let u := max (t 0) (max (t 1) (t 2))
  have pos (i : Fin 3) : 0 < t i := div_pos (ha i) (hb i)
  refine ⟨l,u,lt_min (pos 0) (lt_min (pos 1) (pos 2)),?_,?_⟩
  · intro i
    apply (le_div_iff₀ (hb i)).1
    change l ≤ t i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · intro i
    apply (div_le_iff₀ (hb i)).1
    change t i ≤ u
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem normalize_bracket {a b : Triple} (ha : positive a) (hb : positive b)
    {l u : ℝ} (hl : 0 < l) (low : ∀ i, l*b i ≤ a i) (high : ∀ i, a i ≤ u*b i)
    (i : Fin 3) : dist (normal a i) (normal b i) ≤ (u-l)/l := by
  have am := mass_pos ha
  have bm := mass_pos hb
  let t := mass a / mass b
  have lo := mass_le (u := scale l b) (v := a) low
  have hi := mass_le (u := a) (v := scale u b) high
  rw [mass_scale] at lo hi
  have lt0 : l ≤ t := (le_div_iff₀ bm).2 lo
  have ut0 : t ≤ u := (div_le_iff₀ bm).2 hi
  have gap := sub_nonneg.mpr (lt0.trans ut0)
  have coord : |a i-t*b i| ≤ (u-l)*b i := by
    apply abs_le.mpr
    constructor
    · nlinarith only [low i, mul_nonneg (sub_nonneg.mpr ut0) (hb i).le]
    · nlinarith only [high i, mul_nonneg (sub_nonneg.mpr lt0) (hb i).le]
  have eqn : normal a i - normal b i = (a i-t*b i)/mass a := by
    dsimp [t,normal]
    field_simp [am.ne',bm.ne']
  rw [Real.dist_eq,eqn,abs_div,abs_of_pos am]
  apply (div_le_div_iff₀ am hl).2
  calc
    _ ≤ ((u-l)*b i)*l := mul_le_mul_of_nonneg_right coord hl.le
    _ ≤ ((u-l)*mass b)*l := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (coord_le_mass hb i) gap) hl.le
    _ = (u-l)*(l*mass b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo gap

namespace ConeMap
variable {F : Triple → Triple} (K : ConeMap F)
include K

/-- The normalized iterates from any two positive starting triples approach
each other at a geometric rate. -/
theorem compare {a b : Triple} (ha : positive a) (hb : positive b) :
    ∃ C : ℝ, ∀ n i, dist (normal (F^[n] a) i) (normal (F^[n] b) i) ≤ C*K.rate^n := by
  obtain ⟨l,u,hl,lo,hi⟩ := bracket ha hb
  refine ⟨(u-l)/l, ?_⟩
  intro n i
  obtain ⟨L,U,hL,gap,le,ge⟩ := K.orbit_bounds ha hb hl.le lo hi n
  have hLpos := hl.trans_le hL
  have dg : 0 ≤ U-L := by
    have H := (le 0).trans (ge 0)
    have pos := K.positive_iter hb n 0
    exact sub_nonneg.mpr ((le_of_mul_le_mul_right H pos))
  calc
    _ ≤ (U-L)/L := normalize_bracket (K.positive_iter ha n) (K.positive_iter hb n) hLpos le ge i
    _ ≤ (U-L)/l := div_le_div_of_nonneg_left dg hl hL
    _ = _ := by rw [gap]; ring

theorem normal_update {u : Triple} (hu : positive u) :
    normal (F (normal u)) = normal (F u) := by
  have p := one_div_pos.mpr (mass_pos hu)
  have e : normal u = scale (1/mass u) u := by
    funext i
    simp [normal,scale,div_eq_mul_inv,mul_comm]
  rw [e,K.hom _ _ p.le,normal_scale p]

/-- Starting the second orbit one update later bounds successive differences
by a summable geometric series. -/
theorem orbit_limit {a : Triple} (ha : positive a) :
    ∃ p : Triple, ∀ i, Tendsto (fun n => normal (F^[n] a) i) atTop (nhds (p i)) := by
  obtain ⟨C,h⟩ := K.compare ha (K.preserves ha)
  have cv (i : Fin 3) : CauchySeq (fun n => normal (F^[n] a) i) := by
    apply cauchySeq_of_le_geometric K.rate C K.rate_lt
    intro n
    simpa only [Function.iterate_succ_apply] using h n i
  choose p hp using fun i => cauchySeq_tendsto_of_complete (cv i)
  exact ⟨p,hp⟩

theorem floor {a : Triple} (ha : positive a) (i : Fin 3) :
    K.lo/(3*K.hi) ≤ normal (F a) i := by
  have am := mass_pos ha
  have fm := mass_pos (K.preserves ha)
  have h0 := K.base_bounds (fun j => (ha j).le) 0
  have h1 := K.base_bounds (fun j => (ha j).le) 1
  have h2 := K.base_bounds (fun j => (ha j).le) 2
  have hsum : mass (F a) ≤ 3*K.hi*mass a := by
    change F a 0 + F a 1 + F a 2 ≤ 3 * K.hi * mass a
    linarith only [h0.2,h1.2,h2.2]
  have hp := K.hi_pos
  apply (div_le_div_iff₀ (by positivity : 0 < 3*K.hi) fm).2
  calc
    _ ≤ K.lo * (3*K.hi*mass a) := mul_le_mul_of_nonneg_left hsum K.lo_pos.le
    _ = (K.lo*mass a) * (3*K.hi) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (K.base_bounds (fun j => (ha j).le) i).1 (by positivity)

theorem orbit_fixed {w : Triple} (hw : positive w) (hm : mass w = 1)
    (hf : normal (F w) = w) (n : ℕ) : normal (F^[n] w) = w := by
  induction n with
  | zero =>
    funext i
    change w i / mass w = w i
    rw [hm,div_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply',← K.normal_update (K.positive_iter hw n),ih,hf]

theorem fixed_limit {a w : Triple} (ha : positive a) (hw : positive w) (hm : mass w = 1)
    (hf : normal (F w) = w) (i : Fin 3) :
    Tendsto (fun n => normal (F^[n] a) i) atTop (nhds (w i)) := by
  obtain ⟨C,h⟩ := K.compare ha hw
  apply tendsto_iff_dist_tendsto_zero.mpr
  have z : Tendsto (fun n : ℕ => C * K.rate^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.rate_nonneg K.rate_lt).const_mul C
  apply squeeze_zero (fun n => dist_nonneg) _ z
  intro n
  simpa only [K.orbit_fixed hw hm hf n] using h n i

end ConeMap
end
end ElkiesCoordinates

namespace ElkiesCoordinates
open OMA.S_mo_311013
noncomputable section

private theorem cyclic_mass (s : Triple) (i : Fin 3) :
    s i + s (i+1) + s (i+2) = mass s := by
  fin_cases i
  · rfl
  · change s 1 + s 2 + s 0 = s 0 + s 1 + s 2
    ring
  · change s 2 + s 0 + s 1 = s 0 + s 1 + s 2
    ring

private theorem diag_scale {t : ℝ} (ht : 0 ≤ t) (k x y : ℝ) :
    diagonal k (t*x) (t*y) = t * diagonal k x y := by
  unfold diagonal
  rw [show (t*x)^2 + (t*y)^2 + 2*k*(t*x)*(t*y) = t^2*(x^2+y^2+2*k*x*y) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

private theorem face_scale {t : ℝ} (ht : 0 ≤ t) (a b c u v w : ℝ) :
    face a b c (t*u) (t*v) (t*w) = t * face a b c u v w := by
  unfold face
  rw [show c*(t*u) = t*(c*u) by ring, show b*(t*u) = t*(b*u) by ring,
    show a*(t*v) = t*(a*v) by ring, show a*(t*w) = t*(a*w) by ring,
    diag_scale ht, diag_scale ht]
  ring

private theorem minimum_le (t : Triple) (i : Fin 3) : min (t 0) (min (t 1) (t 2)) ≤ t i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- A common positive lower bound and finite upper bound apply to all three
weighted perimeters, including those of an obtuse reference triangle. -/
noncomputable def perimeterCone (s r : Triple) (hs : isTriangle s) (hr : positive r) :
    ConeMap (update s r) := by
  have hrow (i : Fin 3) := face_growth (hs.1 i) (hs.1 (i+1)) (hs.1 (i+2)) (hs.2 i)
    (by have b := hs.2 (i+1)
        rw [show i+1+1 = i+2 by fin_cases i <;> decide,
          show i+1+2 = i by fin_cases i <;> decide] at b
        linarith)
    (by have c := hs.2 (i+2)
        rw [show i+2+1 = i by fin_cases i <;> decide,
          show i+2+2 = i+1 by fin_cases i <;> decide] at c
        linarith)
  choose m hm row using hrow
  let t : Triple := fun i => r i * m i
  let low := min (t 0) (min (t 1) (t 2))
  let high := mass r * mass s
  have lt0 (i : Fin 3) : 0 < t i := mul_pos (hr i) (hm i)
  refine { lo := low, hi := max low high, lo_pos := lt_min (lt0 0) (lt_min (lt0 1) (lt0 2)),
           ordered := le_max_left _ _, hom := ?_, inc := ?_ }
  · intro c v hc
    funext i
    change r i * face _ _ _ (c*v i) (c*v (i+1)) (c*v (i+2)) = c*(r i*face _ _ _ _ _ _)
    rw [face_scale hc]
    ring
  · intro u v hu huv i
    have d := sub_nonneg.mpr (mass_le huv)
    have E := row i (u i) (u (i+1)) (u (i+2)) (v i) (v (i+1)) (v (i+2))
      (hu i) (hu _) (hu _) (huv i) (huv _) (huv _)
    have z : (v i-u i)+(v (i+1)-u (i+1))+(v (i+2)-u (i+2)) = mass v-mass u := by
      rw [← cyclic_mass v i, ← cyclic_mass u i]
      ring
    rw [z,cyclic_mass s i] at E
    change _ ≤ r i * _ - r i * _ ∧ r i * _ - r i * _ ≤ _
    rw [← mul_sub]
    constructor
    · calc
        _ ≤ t i*(mass v-mass u) := mul_le_mul_of_nonneg_right (minimum_le t i) d
        _ = r i*(m i*(mass v-mass u)) := by dsimp [t]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left E.1 (hr i).le
    · calc
        _ ≤ r i*(mass s*(mass v-mass u)) := mul_le_mul_of_nonneg_left E.2 (hr i).le
        _ = (r i*mass s)*(mass v-mass u) := by ring
        _ ≤ high*(mass v-mass u) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (coord_le_mass hr i) (mass_pos hs.1).le) d
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) d

theorem area_pos {s : Triple} (hs : isTriangle s) : 0 < twiceArea s := by
  have t0 := hs.2 0
  have t1 := hs.2 1
  have t2 := hs.2 2
  change s 0 < s 1 + s 2 at t0
  change s 1 < s 2 + s 0 at t1
  change s 2 < s 0 + s 1 at t2
  have h0 := hs.1 0
  have h1 := hs.1 1
  have h2 := hs.1 2
  unfold twiceArea
  apply div_pos _ (by norm_num)
  apply Real.sqrt_pos.mpr
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem update_cont (s r : Triple) : Continuous (update s r) := by
  apply continuous_pi
  intro i
  dsimp [update,perimeter,face,diagonal]
  fun_prop

end
end ElkiesCoordinates

open OMA.S_mo_311013 ElkiesCoordinates Filter

namespace ElkiesCoordinates
noncomputable section

private def centroid : Triple := fun _ => 1/3
private theorem centroid_pos : positive centroid := by intro i; norm_num [centroid]
private theorem centroid_mass : mass centroid = 1 := by norm_num [mass,centroid]

private theorem bary_orbit {s r : Triple} (K : ConeMap (update s r)) (n : ℕ) :
    bary s r n = normal ((update s r)^[n] centroid) := by
  induction n with
  | zero =>
    funext i
    change 1/3 = centroid i / mass centroid
    rw [centroid_mass,div_one]
    rfl
  | succ n ih =>
    rw [bary,ih,Function.iterate_succ_apply', K.normal_update (K.positive_iter centroid_pos n)]

private theorem perimeter_pos {s r w : Triple} (K : ConeMap (update s r))
    (hr : positive r) (hw : positive w) (i : Fin 3) : 0 < perimeter s w i := by
  have p := K.preserves hw i
  change 0 < r i * perimeter s w i at p
  exact pos_of_mul_pos_right p (hr i).le

/-- At a normalized fixed point, twice the area divided by the sum of the
weighted perimeters is the common factor between actual and target radii. -/
private theorem fixed_represents {s r w : Triple} (hs : isTriangle s) (hr : positive r)
    (K : ConeMap (update s r)) (hw : positive w) (hm : mass w = 1)
    (fixed : normal (update s r w) = w) : represents s r w := by
  let T := mass (update s r w)
  have hp : 0 < T := mass_pos (K.preserves hw)
  refine ⟨hw,hm,twiceArea s/T,div_pos (area_pos hs) hp,?_⟩
  intro i
  have h := congrFun fixed i
  change r i * perimeter s w i / T = w i at h
  have key := (div_eq_iff hp.ne').mp h
  have p := perimeter_pos K hr hw i
  unfold inradii
  field_simp [hp.ne',p.ne']
  nlinarith only [congrArg (fun z : ℝ => twiceArea s*z) key]

private theorem represents_fixed {s r w : Triple} (hs : isTriangle s) (hr : positive r)
    (K : ConeMap (update s r)) (hw : represents s r w) : normal (update s r w) = w := by
  obtain ⟨pos,hm,c,hc,val⟩ := hw
  have raw : update s r w = scale (twiceArea s/c) w := by
    funext i
    have h := val i
    change twiceArea s*w i/perimeter s w i = c*r i at h
    have key := (div_eq_iff (perimeter_pos K hr pos i).ne').1 h
    change r i*perimeter s w i = (twiceArea s/c)*w i
    field_simp [hc.ne']
    linarith only [key]
  rw [raw,normal_scale (div_pos (area_pos hs) hc)]
  funext i
  simp [normal,hm]

theorem coordinates (s r : Triple) (hs : isTriangle s) (hr : positive r) :
    ∃ p : Triple, (∀ i, Tendsto (fun n => bary s r n i) atTop (nhds (p i))) ∧
      represents s r p ∧ ∀ w, represents s r w → w = p := by
  let K := perimeterCone s r hs hr
  obtain ⟨p,ho⟩ := K.orbit_limit centroid_pos
  have hp (i : Fin 3) : Tendsto (fun n => bary s r n i) atTop (nhds (p i)) := by
    simpa only [bary_orbit K] using ho i
  have bp (n : ℕ) : positive (bary s r n) := by
    rw [bary_orbit K]
    exact normal_pos (K.positive_iter centroid_pos n)
  have bm (n : ℕ) : mass (bary s r n) = 1 := by
    rw [bary_orbit K]
    exact normal_mass (K.positive_iter centroid_pos n)
  have hmass : mass p = 1 := by
    have z : Tendsto (fun n => mass (bary s r n)) atTop (nhds (mass p)) :=
      ((hp 0).add (hp 1)).add (hp 2)
    simp only [bm] at z
    exact tendsto_nhds_unique z tendsto_const_nhds
  have ps (i : Fin 3) : Tendsto (fun n => bary s r (n+1) i) atTop (nhds (p i)) :=
    (hp i).comp (tendsto_add_atTop_nat 1)
  have pp : positive p := by
    intro i
    have bound : K.lo/(3*K.hi) ≤ p i := le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := K.lo/(3*K.hi))) (ps i) (Eventually.of_forall fun n => K.floor (bp n) i)
    exact (div_pos K.lo_pos (mul_pos (by norm_num) K.hi_pos)).trans_le bound
  have yseq : Tendsto (fun n => update s r (bary s r n)) atTop (nhds (update s r p)) :=
    (update_cont s r).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hp)
  have yc := tendsto_pi_nhds.mp yseq
  have ym : Tendsto (fun n => mass (update s r (bary s r n))) atTop (nhds (mass (update s r p))) :=
    ((yc 0).add (yc 1)).add (yc 2)
  have fixed : normal (update s r p) = p := by
    funext i
    have out : Tendsto (fun n => bary s r (n+1) i) atTop (nhds (normal (update s r p) i)) :=
      (yc i).div ym (mass_pos (K.preserves pp)).ne'
    exact tendsto_nhds_unique out (ps i)
  refine ⟨p,hp,fixed_represents hs hr K pp hmass fixed,?_⟩
  intro w hw
  funext i
  exact tendsto_nhds_unique
    (K.fixed_limit centroid_pos hw.1 hw.2.1 (represents_fixed hs hr K hw) i) (ho i)

end
end ElkiesCoordinates

theorem OMA.solution : type_of% @OMA.S_mo_311013.main := ElkiesCoordinates.coordinates
