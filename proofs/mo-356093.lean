import OMAStatements.S_mo_356093

open scoped BigOperators

private def variance01 (x : ℝ) : ℝ := x * (1-x)

theorem mixing_variance_bound (N p q x y : ℝ) (hN : 1 ≤ N)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hx : x^2 ≤ 2*N*variance01 p) (hy : y^2 ≤ 2*(N-1)*variance01 q) :
    ((x+y+(q-p))/2)^2 ≤ 2*N*variance01 ((p+q)/2) := by
  let u : Fin 3 → ℝ := ![2*N, 2*(N-1), 2]
  let v : Fin 3 → ℝ := ![variance01 p, variance01 q, (q-p)^2/2]
  let w : Fin 3 → ℝ := ![x,y,q-p]
  have hu : ∀ i : Fin 3, 0 ≤ u i := by
    intro i
    fin_cases i <;> simp [u] <;> linarith
  have hv : ∀ i : Fin 3, 0 ≤ v i := by
    intro i
    fin_cases i
    · simpa [v, variance01] using mul_nonneg hp (sub_nonneg.mpr hp')
    · simpa [v, variance01] using mul_nonneg hq (sub_nonneg.mpr hq')
    · simpa [v] using div_nonneg (sq_nonneg (q-p)) (by norm_num : (0:ℝ) ≤ 2)
  have hw : ∀ i : Fin 3, w i ^ 2 ≤ u i * v i := by
    intro i
    fin_cases i
    · simpa [u,v,w] using hx
    · simpa [u,v,w] using hy
    · simp [u,v,w] <;> ring_nf <;> exact le_rfl
  have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin 3))
     (fun i _ => hu i) (fun i _ => hv i) (fun i _ => hw i)
  simp [Fin.sum_univ_succ,u,v,w] at H
  unfold variance01 at H ⊢
  ring_nf at H ⊢
  linarith

namespace BridgePrivate

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def adj (F : E → V × V) (S : Finset E) (u v : V) : Prop :=
  ∃ e ∈ S, F e = (u,v) ∨ F e = (v,u)

def touch (F : E → V × V) (R : Finset V) (S : Finset E) (b : V) : Prop :=
  ∃ a ∈ R, Relation.ReflTransGen (adj F S) a b

theorem touch_mono (F : E → V × V) (R : Finset V) (S T : Finset E) (h : S ⊆ T) (b : V) :
    touch F R S b → touch F R T b := by
  rintro ⟨a,ha,hp⟩
  refine ⟨a,ha, ?_⟩
  exact Relation.ReflTransGen.mono (fun _ _ ⟨e,he,he'⟩ => ⟨e,h he,he'⟩) _ _ hp

theorem touch_insert (F : E → V × V) (R : Finset V) (S : Finset E)
    (e : E) (u v b : V) (hu : u ∈ R) (h : F e = (u,v) ∨ F e = (v,u)) :
    touch F R (insert e S) b ↔ touch F (insert v R) S b := by
  constructor
  · rintro ⟨a, ha, path⟩
    induction path with
    | refl => exact ⟨a, Finset.mem_insert_of_mem ha, .refl⟩
    | @tail x y path step ih =>
      rcases step with ⟨g,hg,hw⟩
      rcases Finset.mem_insert.mp hg with rfl | hg
      · have hx : y = u ∨ y = v := by
          rcases h with h | h <;> rw [h] at hw
          · rcases hw with h₁ | h₂
            · exact Or.inr (congrArg Prod.snd h₁).symm
            · exact Or.inl (congrArg Prod.fst h₂).symm
          · rcases hw with h₁ | h₂
            · exact Or.inl (congrArg Prod.snd h₁).symm
            · exact Or.inr (congrArg Prod.fst h₂).symm
        rcases hx with heq | heq
        · rw [heq]
          exact ⟨u, Finset.mem_insert_of_mem hu,.refl⟩
        · rw [heq]
          exact ⟨v,Finset.mem_insert_self v R,.refl⟩
      · obtain ⟨a',ha',path'⟩ := ih
        exact ⟨a',ha',path'.tail ⟨g,hg,hw⟩⟩
  · rintro ⟨a,ha,path⟩
    rcases Finset.mem_insert.mp ha with heq | ha
    · rw [heq] at path
      refine ⟨u,hu,?_⟩
      have hEdge : adj F (insert e S) u v := ⟨e,Finset.mem_insert_self e S,h⟩
      exact (.single hEdge : Relation.ReflTransGen (adj F (insert e S)) u v).trans
        (Relation.ReflTransGen.mono (fun _ _ ⟨g,hg,hw⟩ => ⟨g,Finset.mem_insert_of_mem hg,hw⟩) _ _ path)
    · exact touch_mono F R S (insert e S) (Finset.subset_insert e S) b ⟨a,ha,path⟩

theorem touch_of_no_crossing (F : E → V × V) (R : Finset V) (S : Finset E)
    (h : ∀ e ∈ S, (F e).1 ∈ R ↔ (F e).2 ∈ R) (b : V) :
    touch F R S b ↔ b ∈ R := by
  constructor
  · rintro ⟨a,ha,path⟩
    induction path with
    | refl => exact ha
    | @tail x y path step ih =>
      obtain ⟨e,he,hw⟩ := step
      specialize h e he
      rcases hw with hw | hw
      · rw [hw] at h
        exact h.mp ih
      · rw [hw] at h
        exact h.mpr ih
  · intro hb
    exact ⟨b,hb,.refl⟩

end BridgePrivate

namespace BridgeAverage
open scoped BigOperators

variable {E : Type*} [DecidableEq E]

noncomputable def avg (S : Finset E) (f : Finset E → ℝ) : ℝ :=
  (∑ T ∈ S.powerset, f T) / 2 ^ S.card

def delta (f : Finset E → ℝ) (T : Finset E) : ℝ :=
  ∑ e ∈ T, (f T - f (T.erase e))

theorem avg_congr (S : Finset E) (f g : Finset E → ℝ)
    (h : ∀ T ⊆ S, f T = g T) : avg S f = avg S g := by
  unfold avg
  congr 1
  exact Finset.sum_congr rfl fun T hT => h T (Finset.mem_powerset.mp hT)

theorem avg_add (S : Finset E) (f g : Finset E → ℝ) :
    avg S (fun T => f T + g T) = avg S f + avg S g := by
  simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (S : Finset E) (f g : Finset E → ℝ) :
    avg S (fun T => f T - g T) = avg S f - avg S g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_const (S : Finset E) (c : ℝ) : avg S (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp

theorem avg_insert (S : Finset E) (f : Finset E → ℝ) (e : E) (he : e ∉ S) :
    avg (insert e S) f = (avg S f + avg S (fun T => f (insert e T))) / 2 := by
  simp only [avg, Finset.sum_powerset_insert he, Finset.card_insert_of_notMem he, pow_succ]
  ring

theorem delta_insert (f : Finset E → ℝ) (T : Finset E) (e : E) (he : e ∉ T) :
    delta f (insert e T) =
      delta (fun U => f (insert e U)) T + (f (insert e T) - f T) := by
  unfold delta
  rw [Finset.sum_insert he, Finset.erase_insert he, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun g hg => ?_
  have hge : g ≠ e := by intro h; exact he (h ▸ hg)
  rw [Finset.erase_insert_of_ne hge.symm]

theorem avg_delta_insert (S : Finset E) (f : Finset E → ℝ) (e : E) (he : e ∉ S) :
    avg (insert e S) (delta f) =
      (avg S (delta f) + avg S (delta fun T => f (insert e T)) +
        (avg S (fun T => f (insert e T)) - avg S f)) / 2 := by
  rw [avg_insert S (delta f) e he]
  have hf : avg S (fun T => delta f (insert e T)) =
      avg S (fun T => delta (fun U => f (insert e U)) T + (f (insert e T) - f T)) :=
    avg_congr S _ _ fun T hT => delta_insert f T e (fun h => he (hT h))
  rw [hf, avg_add, avg_sub]
  ring

end BridgeAverage
namespace BridgePrivate
open BridgeAverage

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]

noncomputable def ind (F : E → V × V) (R : Finset V) (b : V) (T : Finset E) : ℝ := by
  classical
  exact if touch F R T b then 1 else 0

theorem avg_mono (S : Finset E) (f g : Finset E → ℝ)
    (h : ∀ T ⊆ S, f T ≤ g T) : avg S f ≤ avg S g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun T ht => h T (Finset.mem_powerset.mp ht))
    (by positivity)

theorem ind_avg_unit (F : E → V × V) (S : Finset E) (R : Finset V) (b : V) :
    0 ≤ avg S (ind F R b) ∧ avg S (ind F R b) ≤ 1 := by
  classical
  constructor
  · rw [← avg_const S 0]
    apply avg_mono
    intro T ht
    unfold ind
    split <;> norm_num
  · rw [← avg_const S 1]
    apply avg_mono
    intro T ht
    unfold ind
    split <;> norm_num

theorem delta_congr (f g : Finset E → ℝ) (T : Finset E)
    (h : ∀ U ⊆ T, f U = g U) : delta f T = delta g T := by
  unfold delta
  exact Finset.sum_congr rfl fun e _ => by
    rw [h T (by rfl),h (T.erase e) (Finset.erase_subset ..)]

theorem bound_delta (F : E → V × V) (S : Finset E) (R : Finset V) (b : V) :
    let p := avg S (ind F R b)
    (avg S (delta (ind F R b)))^2 ≤ 2*((Fintype.card V : ℝ) - R.card) * variance01 p := by
  classical
  dsimp
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_cases hc : ∀ e ∈ S, (F e).1 ∈ R ↔ (F e).2 ∈ R
    · have hzero : avg S (delta (ind F R b)) = 0 := by
        rw [← avg_const S 0]
        apply avg_congr
        intro T hT
        unfold delta
        apply Finset.sum_eq_zero
        intro e he
        have h₁ := touch_of_no_crossing F R T (fun g hg => hc g (hT hg)) b
        have h₂ := touch_of_no_crossing F R (T.erase e)
          (fun g hg => hc g (hT (Finset.erase_subset _ _ hg))) b
        simp only [ind,h₁,h₂,sub_self]
      have hcard : R.card ≤ Fintype.card V := Finset.card_le_univ R
      obtain ⟨h₀,h₁⟩ := ind_avg_unit F S R b
      rw [hzero]
      unfold variance01
      have : (0:ℝ) ≤ (Fintype.card V : ℝ) - R.card := sub_nonneg.mpr (by exact_mod_cast hcard)
      simpa using (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) this)
        (mul_nonneg h₀ (sub_nonneg.mpr h₁)))
    · push Not at hc
      obtain ⟨e,he,he'⟩ := hc
      have hchoose : ∃ u ∈ R, ∃ v ∉ R, F e = (u,v) ∨ F e = (v,u) := by
        rcases he' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact ⟨(F e).1,h₁,(F e).2,h₂,Or.inl (Prod.eta _).symm⟩
        · exact ⟨(F e).2,h₂,(F e).1,h₁,Or.inr (Prod.eta _).symm⟩
      obtain ⟨u,hu,v,hv,hF⟩ := hchoose
      let T := S.erase e
      have hne : e ∉ T := Finset.notMem_erase _ _
      have hss : T ⊂ S := Finset.erase_ssubset he
      let p := avg T (ind F R b)
      let q := avg T (ind F (insert v R) b)
      have hpoint : ∀ U : Finset E, ind F R b (insert e U) = ind F (insert v R) b U := by
        intro U
        simp only [ind,touch_insert F R U e u v b hu hF]
      have hpq : avg S (ind F R b) = (p+q)/2 := by
        rw [← Finset.insert_erase he,avg_insert T _ e hne]
        simp [hpoint,p,q]
      have hb : avg S (delta (ind F R b)) =
          (avg T (delta (ind F R b)) + avg T (delta (ind F (insert v R) b)) + (q-p))/2 := by
        rw [← Finset.insert_erase he,avg_delta_insert T _ e hne]
        simp [hpoint,p,q]
      have hp := ih T hss R
      have hq := ih T hss (insert v R)
      rw [Finset.card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one] at hq
      have hcard : (insert v R).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem hv] at hcard
      have hN : (1:ℝ) ≤ (Fintype.card V : ℝ) - R.card := by
        have hh : (R.card:ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
        linarith
      obtain ⟨hp₀,hp₁⟩ := ind_avg_unit F T R b
      obtain ⟨hq₀,hq₁⟩ := ind_avg_unit F T (insert v R) b
      rw [hb,hpq]
      apply mixing_variance_bound _ _ _ _ _ hN hp₀ hp₁ hq₀ hq₁ hp
      simpa only [sub_add_eq_sub_sub] using hq

end BridgePrivate
namespace OMA.S_mo_356093
open BridgePrivate BridgeAverage Filter
open scoped Topology

private theorem point_bridge_delta {n m : ℕ} (F : Fin m → Fin n × Fin n)
    (a b : Fin n) (T : Finset (Fin m)) :
    (bridgeCount F T a b : ℝ) = delta (ind F {a} b) T := by
  classical
  have ht (U : Finset (Fin m)) : touch F {a} U b ↔ ConnectedBy F U a b := by
    simp [touch,ConnectedBy]
    rfl
  unfold bridgeCount delta
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro e he
  simp only [ind,ht]
  by_cases h₁ : ConnectedBy F T a b <;> by_cases h₂ : ConnectedBy F (T.erase e) a b
  · simp [h₁,h₂]
  · simp [h₁,h₂]
  · exfalso
    apply h₁
    have h₂' := (ht (T.erase e)).mpr h₂
    exact (ht T).mp (touch_mono F {a} (T.erase e) T (Finset.erase_subset _ _) b h₂')
  · simp [h₁,h₂]

private theorem bridge_le_sqrt {n m : ℕ} (F : Fin m → Fin n × Fin n)
    (a b : Fin n) : expectedBridgeCount F a b ≤ Real.sqrt n := by
  classical
  let S : Finset (Fin m) := Finset.univ
  have h := bound_delta F S ({a} : Finset (Fin n)) b
  simp only [Fintype.card_fin,Finset.card_singleton,Nat.cast_one] at h
  have heq : expectedBridgeCount F a b = avg S (delta (ind F {a} b)) := by
    unfold expectedBridgeCount avg
    simp [S,point_bridge_delta]
  let p := avg S (ind F {a} b)
  obtain ⟨h₀,h₁⟩ := ind_avg_unit F S {a} b
  have hvar0 : 0 ≤ variance01 p := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have hvar : variance01 p ≤ 1/4 := by
    unfold variance01
    nlinarith [sq_nonneg (p - 1/2)]
  have hb : (avg S (delta (ind F {a} b)))^2 ≤ (n:ℝ) := by
    calc
      _ ≤ 2*((n:ℝ)-1)*variance01 p := h
      _ ≤ 2*(n:ℝ)*variance01 p := by gcongr; linarith
      _ ≤ 2*(n:ℝ)*(1/4) := by gcongr
      _ ≤ _ := by have : (0:ℝ) ≤ n := by positivity
                  linarith
  rw [heq]
  apply le_of_not_gt
  intro hgt
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hsn := Real.sqrt_nonneg (n:ℝ)
  nlinarith [sq_nonneg (avg S (delta (ind F {a} b)) - Real.sqrt (n:ℝ)),
    mul_pos (sub_pos.mpr hgt) (show 0 < avg S (delta (ind F {a} b)) + Real.sqrt (n:ℝ) by linarith)]

end OMA.S_mo_356093

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_356093.main := by
  refine ⟨fun n => ⌈Real.sqrt (n:ℝ)⌉₊, ?_, ?_⟩
  · have hg : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 (0:ℝ)) :=
      tendsto_inv_atTop_zero.comp hg
    have hinv' : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 (0:ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have htop : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ)+1) / n) atTop (𝓝 (0:ℝ)) := by
      convert hinv.add hinv' using 1
      · ext n
        rw [add_div,Real.sqrt_div_self',one_div,one_div]
      · simp
    apply squeeze_zero (fun n => by positivity) (fun n => ?_) htop
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le (by positivity)
  · intro n m F a b
    exact (OMA.S_mo_356093.bridge_le_sqrt F a b).trans (Nat.le_ceil _)

