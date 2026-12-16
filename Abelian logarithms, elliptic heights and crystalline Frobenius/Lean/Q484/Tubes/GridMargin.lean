import Q484.Tubes.GridCompact
import Q484.Tubes.LogLipschitz

open CategoryTheory AlgebraicGeometry Metric
open scoped CategoryTheory.MonObj NNReal
namespace Q484.Tubes
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Projection.ProjectiveChart
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {Idx : Type} [Fintype Idx] {n : ℕ}

set_option maxHeartbeats 2600000 in
theorem grid_margin
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {N : ℕ} [NeZero N] (x : FullGrid (Fin n) N)
      (a : Option (Fin n)) (eps : ℝ), 0 < eps → eps ≤ 1 →
      8 * eps ≤ projectiveNorm (projectPoint E f (exp (t.symm (gridLog e t mark x a)))) i →
      ∀ w : Fin n → ℂ, ‖w‖ < eps / B →
      4 * eps ≤ projectiveNorm (projectPoint E f
        (exp (t.symm (gridLog e t mark x a)) + exp (t.symm w))) i := by
  obtain ⟨R,hR,hgrid⟩ := gridLog_compact e t mark
  obtain ⟨L,hL⟩ := log_lipschitz hexp t f i (isCompact_closedBall (0 : Fin n → ℂ) (R+1))
  refine ⟨(L : ℝ)+1, by simp, ?_⟩
  intro N _ x a eps he h1 hc w hw
  let z := gridLog e t mark x a
  have hz : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hgrid N x a
  have hw' := (lt_div_iff₀ (by positivity : 0 < (L : ℝ)+1)).mp hw
  have hl : (L : ℝ) * ‖w‖ ≤ eps := by nlinarith [norm_nonneg w]
  have hw1 : ‖w‖ ≤ 1 := by nlinarith [show 0 ≤ (L : ℝ) * ‖w‖ by positivity]
  have hm : z ∈ closedBall (0 : Fin n → ℂ) (R+1) := by
    rw [mem_closedBall, dist_zero_right]; linarith
  have hm' : z + w ∈ closedBall (0 : Fin n → ℂ) (R+1) := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add hz hw1)
  have hd := hL.dist_le_mul z hm (z+w) hm'
  rw [Real.dist_eq, dist_self_add_right] at hd
  have hsub := (le_abs_self _).trans (hd.trans hl)
  rw [← map_add, ← map_add]
  unfold z at hsub
  linarith

theorem projective_open_of_margin (E : VectorExtension A)
    (f : A.variety.left ⟶ space Idx K) (i : Idx) {V : A.variety.left.Opens}
    (hf : f ⁻¹ᵁ U K i = V) (p : fieldRows E.total ℂ)
    {eps : ℝ} (he : 0 < eps) (hp : 4 * eps ≤ projectiveNorm (projectPoint E f p) i) :
    p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ V := by
  rw [← hf]
  exact (projectiveNorm_pos _ i).mp ((by positivity : 0 < 4 * eps).trans_le hp)

end Q484.Tubes
