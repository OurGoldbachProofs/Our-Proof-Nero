import Q473Plus.Volume.GenericBasis
import Q473Plus.Volume.TwistCost

open Filter Topology Module
namespace Q473Plus.Volume

/-- Use the same generic basis for all degrees of a fixed finite map.
The two polynomial errors live on the two fixed hyperplane restrictions. -/
theorem finite_volume_formula {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] {d r : ℕ}
    (b : Basis (Fin d) K L)
    (lower sections upper : ℕ → Submodule ℂ K) (pull : ℕ → Submodule ℂ L)
    [∀ k, FiniteDimensional ℂ (lower k)] [∀ k, FiniteDimensional ℂ (sections k)]
    [∀ k, FiniteDimensional ℂ (upper k)] [∀ k, FiniteDimensional ℂ (pull k)]
    (hb : ∀ k i, ∀ f ∈ lower k, f • b i ∈ pull k)
    (hd : ∀ k, ∀ f ∈ pull k, ∀ i, b.equivFun f i ∈ upper k)
    {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) (hp : ∀ k, 0 < m k)
    (p q : Polynomial ℝ) (hdeg : p.natDegree ≤ r) (hdeg' : q.natDegree ≤ r)
    (lo : ∀ᶠ k in atTop, (finrank ℂ (lower k) : ℝ) ≤ finrank ℂ (sections k) ∧
      (finrank ℂ (sections k) : ℝ) ≤ finrank ℂ (lower k) + p.eval (m k))
    (hi : ∀ᶠ k in atTop, (finrank ℂ (sections k) : ℝ) ≤ finrank ℂ (upper k) ∧
      (finrank ℂ (upper k) : ℝ) ≤ finrank ℂ (sections k) + q.eval (m k))
    {base : ℝ}
    (hs : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k) ^ (r+1) *
      finrank ℂ (sections k)) atTop (𝓝 base)) :
    Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k) ^ (r+1) *
      finrank ℂ (pull k)) atTop (𝓝 ((d : ℝ) * base)) := by
  have hscale (k : ℕ) : 0 ≤ (Nat.factorial (r+1) : ℝ) / (m k) ^ (r+1) := by
    have := hp k
    positivity
  have h := fixed_twist_limits (a := fun k => (finrank ℂ (lower k) : ℝ))
    (b := fun k => (finrank ℂ (sections k) : ℝ))
    (c := fun k => (finrank ℂ (upper k) : ℝ))
    (scale := fun k => (Nat.factorial (r+1) : ℝ) / (m k) ^ (r+1))
    (e := fun k => p.eval (m k)) (f := fun k => q.eval (m k)) hs hscale
    (fixed_member_error p hdeg hm hp _) (fixed_member_error q hdeg' hm hp _) lo hi
  exact volume_of_rank_embeddings d (fun k => ↥(lower k)) (fun k => ↥(upper k))
    (fun k => ↥(pull k)) (fun k => lowerEmbedding b _ _ (hb k))
    (fun k => upperEmbedding b _ _ (hd k))
    (fun k => lowerEmbedding_injective b _ _ (hb k))
    (fun k => upperEmbedding_injective b _ _ (hd k)) hscale h.1 h.2

theorem normalized_finite_volume {d : ℕ} (hd : 0 < d)
    {a m : ℕ → ℝ} {factor base : ℝ}
    (h : Tendsto (fun k => factor / m k * a k) atTop (𝓝 ((d : ℝ) * base))) :
    Tendsto (fun k => factor / (d * m k) * a k) atTop (𝓝 base) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have ht := h.div_const (d : ℝ)
  rw [mul_div_cancel_left₀ _ hd'] at ht
  apply ht.congr'
  filter_upwards with k
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Q473Plus.Volume
