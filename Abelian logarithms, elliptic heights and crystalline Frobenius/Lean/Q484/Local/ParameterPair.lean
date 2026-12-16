import Q484.Local.ParameterSeparation

namespace Q484.Local
open Filter Topology
variable {K R T ι κ : Type*} [NontriviallyNormedField K] [CommRing R] [Algebra K R]
  [Fintype ι] [Fintype κ] {l : Filter T}

/-- Finite algebra generators control every regular function along two curves. -/
theorem generatorLipschitz (g : ι → R) (gen : Algebra.adjoin K (Set.range g) = ⊤)
    (e : R →ₐ[K] K) (x y : T → R →ₐ[K] K)
    (hx : ∀ f, Tendsto (fun t => x t f) l (𝓝 (e f)))
    (hy : ∀ f, Tendsto (fun t => y t f) l (𝓝 (e f))) (f : R) :
    ∃ C : ℝ, ∀ᶠ t in l, ‖x t f - y t f‖ ≤ C * ‖fun i => x t (g i) - y t (g i)‖ := by
  have hf : f ∈ Algebra.adjoin K (Set.range g) := by rw [gen]; trivial
  induction hf using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact ⟨1, Eventually.of_forall fun t => by
      rw [one_mul]; exact norm_le_pi_norm (fun j => x t (g j) - y t (g j)) i⟩
  | algebraMap a => exact ⟨0, Eventually.of_forall fun t => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨A+B, ?_⟩
    filter_upwards [hA,hB] with t h₁ h₂
    rw [map_add, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  | mul a b _ _ ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨(‖e a‖+1)*B + A*(‖e b‖+1), ?_⟩
    filter_upwards [hA,hB, (hx a).norm.eventually (gt_mem_nhds
      (show ‖e a‖ < ‖e a‖ + 1 by linarith)), (hy b).norm.eventually (gt_mem_nhds
      (show ‖e b‖ < ‖e b‖ + 1 by linarith))] with t h₁ h₂ h₃ h₄
    rw [map_mul, map_mul, show x t a * x t b - y t a * y t b =
      x t a * (x t b - y t b) + (x t a - y t a) * y t b by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h := add_le_add (mul_le_mul h₃.le h₂ (norm_nonneg _) (by positivity))
      (mul_le_mul h₁ h₄.le (norm_nonneg _) ((norm_nonneg _).trans h₁))
    exact h.trans (le_of_eq (by ring))

/-- A function with zero first jet has arbitrarily small Lipschitz cost. -/
def smallDifference (l : Filter T) (g : ι → R) (x y : T → R →ₐ[K] K) (f : R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l,
    ‖x t f - y t f‖ ≤ ε * ‖fun i => x t (g i) - y t (g i)‖

lemma smallDifference_sum {g : ι → R} {x y : T → R →ₐ[K] K}
    {α : Type*} (s : Finset α) (f : α → R)
    (h : ∀ j, smallDifference l g x y (f j)) :
    smallDifference l g x y (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro ε hε; exact Eventually.of_forall fun t => by simp only [Finset.sum_empty, map_zero, sub_self, norm_zero]; positivity
  | @insert j s hj ih =>
    intro ε hε
    rw [Finset.sum_insert hj]
    filter_upwards [h j (ε/2) (by positivity), ih (ε/2) (by positivity)] with t h₁ h₂
    rw [map_add, map_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))



theorem parameterPair (g : ι → R) (p : κ → R) (e : R →ₐ[K] K)
    (gen : Algebra.adjoin K (Set.range g) = ⊤)
    (x y : T → R →ₐ[K] K)
    (hx : ∀ f, Tendsto (fun t => x t f) l (𝓝 (e f)))
    (hy : ∀ f, Tendsto (fun t => y t f) l (𝓝 (e f)))
    (relations : ∀ i, ∃ d : R, e d ≠ 0 ∧ ∃ b : κ → R, ∃ c : ι → ι → R,
      d * (g i - algebraMap K R (e (g i))) =
        (∑ j, b j * (p j - algebraMap K R (e (p j)))) +
        ∑ j, ∑ k, c j k * (g j - algebraMap K R (e (g j))) *
          (g k - algebraMap K R (e (g k)))) :
    ∀ᶠ t in l, (∀ j, x t (p j) = y t (p j)) → x t = y t := by
  let u := fun t i => x t (g i) - y t (g i)
  have prod (a b : R) (ha : e a = 0) (hb : e b = 0) : smallDifference l g x y (a*b) := by
    obtain ⟨A,hA⟩ := generatorLipschitz g gen e x y hx hy a
    obtain ⟨B,hB⟩ := generatorLipschitz g gen e x y hx hy b
    intro ε hε
    have h := (((hx a).norm.mul_const B).add ((hy b).norm.const_mul A))
    rw [ha,hb,norm_zero,zero_mul,mul_zero,add_zero] at h
    filter_upwards [hA,hB,h.eventually (gt_mem_nhds hε)] with t h₁ h₂ h₃
    rw [map_mul, map_mul, show x t a * x t b - y t a * y t b =
      x t a * (x t b - y t b) + (x t a - y t a) * y t b by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))).trans ?_
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₃.le (norm_nonneg (u t)))
  have each (i : ι) : ∀ᶠ t in l, (∀ j, x t (p j) = y t (p j)) →
      ‖u t i‖ ≤ (1/2 : ℝ) * ‖u t‖ := by
    obtain ⟨d,hd,b,c,h⟩ := relations i
    let G := fun i => g i - algebraMap K R (e (g i))
    let P := fun j => p j - algebraMap K R (e (p j))
    have heG (j) : e (G j) = 0 := by simp [G]
    have heP (j) : e (P j) = 0 := by simp [P]
    have hs := smallDifference_sum (l := l) Finset.univ
      (fun j => ∑ k, c j k * G j * G k) (fun j =>
        smallDifference_sum Finset.univ (fun k => c j k * G j * G k)
          (fun k => prod _ _ (by simp [heG]) (heG k)))
    have hb := smallDifference_sum (l := l) Finset.univ
      (fun j => (b j - algebraMap K R (e (b j))) * P j)
      (fun j => prod _ _ (by simp) (heP j))
    have hd' := prod (d - algebraMap K R (e d)) (G i) (by simp) (heG i)
    have hpos := norm_pos_iff.mpr hd
    filter_upwards [hs (‖e d‖/6) (by positivity), hb (‖e d‖/6) (by positivity),
      hd' (‖e d‖/6) (by positivity)] with t h₁ h₂ h₃
    intro hp
    let B := ∑ j, (b j - algebraMap K R (e (b j))) * P j
    let C := ∑ j, ∑ k, c j k * G j * G k
    let D := (d - algebraMap K R (e d)) * G i
    have he : B + C - D = algebraMap K R (e d) * G i -
        ∑ j, algebraMap K R (e (b j)) * P j := by
      change d * G i = (∑ j, b j * P j) + C at h
      simp only [B,D,sub_mul,Finset.sum_sub_distrib,h]
      abel
    have ht := congrArg (fun a => x t a - y t a) he
    simp only [map_sub,map_add,map_mul,AlgHom.commutes,map_sum,P,hp,G] at ht
    have eq : e d * u t i = (x t B - y t B) + (x t C - y t C) - (x t D - y t D) := by
      unfold u
      simp only [Algebra.algebraMap_self_apply] at ht
      linear_combination -ht
    apply le_of_mul_le_mul_left _ hpos
    rw [← norm_mul, eq]
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add h₂ h₁)) h₃).trans (le_of_eq (by unfold u; ring))
  filter_upwards [eventually_all.mpr each] with t ht
  intro hp
  have hu : ‖u t‖ ≤ (1/2 : ℝ) * ‖u t‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ht i hp
  have hz : u t = 0 := norm_le_zero_iff.mp (by linarith)
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro _ ⟨i,rfl⟩
  exact sub_eq_zero.mp (congrFun hz i)

end Q484.Local
