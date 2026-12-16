import Q484.Stopping.GraphProbability
import Q484.Stopping.MovedCoordinates
import Q484.Stopping.Independent

namespace Q484.Stopping
open scoped Classical
open Finset

theorem complement_probability {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] [FiniteDimensional K V]
    {W B : Submodule K V} [Fintype (B →ₗ[K] W)]
    (h : IsCompl W B) (γ : V ≃ₗ[K] V) (hm : W.map γ.toLinearMap ≠ W) :
    1 / (Fintype.card K : ℝ) ≤
      ((univ.filter fun f : B →ₗ[K] W => ∃ x : W, x ≠ 0 ∧
        x.val ∈ (pulledGraph h f).map γ.toLinearMap).card : ℝ) /
          Fintype.card (B →ₗ[K] W) := by
  obtain ⟨u,v,hi,hv,_,ht⟩ := moved_coordinates h γ hm
  have hg := graph_probability u v hi rfl hv
  simp_rw [ht] at hg
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ (Fintype.card K : ℝ)]
  exact_mod_cast hg

theorem complement_threshold {I : Type} [Fintype I] [DecidableEq I]
    {K V : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)] [∀ i, Finite (V i)]
    [∀ i, FiniteDimensional (K i) (V i)]
    (W B : ∀ i, Submodule (K i) (V i)) [∀ i, Fintype (B i →ₗ[K i] W i)]
    (h : ∀ i, IsCompl (W i) (B i)) (γ : ∀ i, V i ≃ₗ[K i] V i)
    (t : Finset I) (hm : ∀ i ∈ t, (W i).map (γ i).toLinearMap ≠ W i)
    {r k : ℕ} {b x c a D : ℝ} (size : r * k ≤ t.card)
    (low : ∀ i ∈ t, b ≤ 1 / (Fintype.card (K i) : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r) :
    successThreshold c a D (Fintype.card (∀ i, B i →ₗ[K i] W i)) ≤
      (univ.filter (fun z : ∀ i, B i →ₗ[K i] W i =>
        r ≤ (t.filter fun i => ∃ v : W i, v ≠ 0 ∧
          v.val ∈ (pulledGraph (h i) (z i)).map (γ i).toLinearMap).card)).card :=
  independent_success_threshold (fun i => B i →ₗ[K i] W i) t
    (fun i f => ∃ v : W i, v ≠ 0 ∧ v.val ∈ (pulledGraph (h i) f).map (γ i).toLinearMap)
    (fun i => Fintype.card (K i)) size low
    (fun i hi => complement_probability (h i) (γ i) (hm i hi)) h0 h1 hx budget

end Q484.Stopping
