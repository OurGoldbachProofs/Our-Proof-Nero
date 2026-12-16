import Q484.Tensor.Comparison
import Q484.Tensor.Conjugate
import Q484.Tensor.Samples

namespace Q484.Tensor

theorem moving_count {K G V : Type*} [Field K] [DecidableEq V]
    (σ : K →+* ℂ) (γ : G → K ≃+* K) (hγ : Function.Injective γ)
    (i : K) (hi : ∀ a, σ (γ a i) = Complex.I)
    (place : (K →+* ℂ) → V)
    (hp : ∀ f g, place f = place g → f = g ∨ ∀ x, f x = star (g x))
    (s : Finset G) (d δ : ℝ) (hd : 0 < d)
    (htrace : (∑ _v ∈ s.image (fun a => place (σ.comp (γ a).toRingHom)),
      (2 : ℝ) / d) < δ) : (s.card : ℝ) < δ * d :=
  conjugate_count_lt s _ d δ hd (conjugate_weight σ γ hγ i hi place hp s d) htrace

-- Lines 778–809. Specialize to one entry of the tensor power. The
-- expansion into bounded paths and the degree estimate are inputs.
theorem moving_sample {K I J M P A : Type*} [NormedField K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (paths : Finset P) (s : P → Finset A) (f g : P → A → K)
    {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ) {l : ℕ}
    (hl : ∀ j ∈ paths, (s j).card ≤ l)
    (hf : ∀ j ∈ paths, ∀ i ∈ s j, ‖f j i‖ ≤ B)
    (hg : ∀ j ∈ paths, ∀ i ∈ s j, ‖g j i‖ ≤ B)
    (he : ∀ j ∈ paths, ∀ i ∈ s j, ‖f j i - g j i‖ ≤ δ)
    (v : J → K) (hv : Function.Injective v) (x : I → K)
    (support : Finset M) (c : M → K) (n : M → I → ℕ)
    (hn : ∀ m ∈ support, ∀ i, n m i < Fintype.card J)
    (hexp : (∑ j ∈ paths, ∏ i ∈ s j, g j i) =
      ∑ m ∈ support, c m * ∏ i, x i ^ n m i) :
    ‖(∑ j ∈ paths, ∏ i ∈ s j, f j i) -
      ∑ j : I → J, (∑ m ∈ support, c m * ∏ i, v (j i) ^ n m i) *
        ∏ i, (Lagrange.basis Finset.univ v (j i)).eval (x i)‖ ≤ δ * B ^ l := by
  rw [← samplePolynomial v hv x support c n hn, ← hexp]
  exact conjugate_paths_error ultra paths s f g hB hd hl hf hg he

end Q484.Tensor
