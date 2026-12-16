import Mathlib

namespace Q484.Tensor

section Places
variable {K G V : Type*} [Field K]

-- Lines 766–774. The place map identifies at most conjugate embeddings.
theorem conjugate_place_injective
    (σ : K →+* ℂ) (γ : G → K ≃+* K) (hγ : Function.Injective γ)
    (i : K) (hi : ∀ a, σ (γ a i) = Complex.I)
    (place : (K →+* ℂ) → V)
    (hp : ∀ f g, place f = place g → f = g ∨ ∀ x, f x = star (g x)) :
    Function.Injective (fun a => place (σ.comp (γ a).toRingHom)) := by
  intro a b h
  rcases hp _ _ h with he | hc
  · apply hγ
    ext x
    apply σ.injective
    exact DFunLike.congr_fun he x
  · have e : σ (γ a i) = star (σ (γ b i)) := hc i
    rw [hi, hi] at e
    have him := congrArg Complex.im e
    norm_num at him

theorem conjugate_weight [DecidableEq V]
    (σ : K →+* ℂ) (γ : G → K ≃+* K) (hγ : Function.Injective γ)
    (i : K) (hi : ∀ a, σ (γ a i) = Complex.I)
    (place : (K →+* ℂ) → V)
    (hp : ∀ f g, place f = place g → f = g ∨ ∀ x, f x = star (g x))
    (s : Finset G) (d : ℝ) :
    (∑ _v ∈ s.image (fun a => place (σ.comp (γ a).toRingHom)), (2 : ℝ) / d) =
      (s.card : ℝ) * (2 / d) := by
  rw [Finset.sum_const, Finset.card_image_of_injective s
    (conjugate_place_injective σ γ hγ i hi place hp), nsmul_eq_mul]

end Places

section Perturbation
variable {K ι J : Type*} [NormedField K]

-- Lines 778–789. Using B^n rather than B^(n-1) includes empty paths.
theorem conjugate_path_error
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset ι) (f g : ι → K) {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B)
    (he : ∀ i ∈ s, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ δ * B ^ s.card := by
  classical
  have hb : 0 ≤ B := le_trans zero_le_one hB
  have product_bound : ∀ t : Finset ι, (∀ i ∈ t, ‖g i‖ ≤ B) →
      ‖∏ i ∈ t, g i‖ ≤ B ^ t.card := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx iht =>
      intro h
      rw [Finset.prod_insert hx, norm_mul, Finset.card_insert_of_notMem hx, pow_succ']
      exact mul_le_mul (h x (Finset.mem_insert_self _ _))
        (iht (fun i hi => h i (Finset.mem_insert_of_mem hi))) (norm_nonneg _) hb
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | @insert a s ha ih =>
    have mem : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have eg := ih (fun i hi => hf i (mem i hi)) (fun i hi => hg i (mem i hi))
      (fun i hi => he i (mem i hi))
    have pg := product_bound s (fun i hi => hg i (mem i hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      pow_succ, ← mul_assoc]
    rw [show f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
      ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) * f a +
      (f a - g a) * (∏ i ∈ s, g i) by ring]
    refine (ultra _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul eg (hf a (Finset.mem_insert_self _ _)) (norm_nonneg _)
        (mul_nonneg hd (pow_nonneg hb _))
    · rw [norm_mul]
      exact (mul_le_mul (he a (Finset.mem_insert_self _ _)) pg (norm_nonneg _) hd).trans
        (le_mul_of_one_le_right (mul_nonneg hd (pow_nonneg hb _)) hB)

theorem conjugate_paths_error
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (paths : Finset J) (s : J → Finset ι) (f g : J → ι → K)
    {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ) {n : ℕ}
    (hn : ∀ j ∈ paths, (s j).card ≤ n)
    (hf : ∀ j ∈ paths, ∀ i ∈ s j, ‖f j i‖ ≤ B)
    (hg : ∀ j ∈ paths, ∀ i ∈ s j, ‖g j i‖ ≤ B)
    (he : ∀ j ∈ paths, ∀ i ∈ s j, ‖f j i - g j i‖ ≤ δ) :
    ‖(∑ j ∈ paths, ∏ i ∈ s j, f j i) - ∑ j ∈ paths, ∏ i ∈ s j, g j i‖ ≤ δ * B ^ n := by
  classical
  rw [← Finset.sum_sub_distrib]
  induction paths using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero]
    exact mul_nonneg hd (pow_nonneg (zero_le_one.trans hB) _)
  | @insert a t ha ih =>
    have mem : ∀ j ∈ t, j ∈ insert a t := fun j hj => Finset.mem_insert_of_mem hj
    have ma := Finset.mem_insert_self a t
    rw [Finset.sum_insert ha]
    refine (ultra _ _).trans (max_le ?_ ?_)
    · exact (conjugate_path_error ultra (s a) (f a) (g a) hB hd
        (hf a ma) (hg a ma) (he a ma)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (hn a ma)) hd)
    · exact ih (fun j hj => hn j (mem j hj)) (fun j hj => hf j (mem j hj))
        (fun j hj => hg j (mem j hj)) (fun j hj => he j (mem j hj))

end Perturbation
end Q484.Tensor
