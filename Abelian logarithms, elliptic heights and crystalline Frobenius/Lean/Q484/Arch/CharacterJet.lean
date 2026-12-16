import Q484.Arch.Series
import Q484.Arch.Approximation

namespace Q484.Arch

variable {d : ℕ}

def circlePoints (d : ℕ) := {z : Fin d → ℂ // ∀ i, ‖z i‖ = 1}

/-- Only the series of the individual monomials and the actual
character enter. The same rounded coefficients work on every row. -/
theorem character_jet_family {F X ι : Type*} [Field F]
    (σ : F →+* ℂ) (i : F) (hi : σ i = Complex.I) (bits M J : ℕ)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (s : Finset ι) (c : ι → ℂ) (w : X × circlePoints d → ι → ℂ)
    (f h u z : X × circlePoints d → ℂ) {η C ε r : ℝ}
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (hh : ∀ x, 4 * η ≤ ‖h x‖) (hu : ∀ x, ‖u x‖ ≤ C * (2 * η) ^ M)
    (hz : ∀ x, 8 * ‖z x‖ ≤ (M : ℝ))
    (heval : ∀ x, ∑ j ∈ s, c j * w x j =
      (f x * h x ^ M - u x) / h x ^ M *
        (∑ k ∈ Finset.range M, z x ^ k / (k.factorial : ℂ)))
    (budget : ∀ x, 2 / (2 : ℝ) ^ bits * (∑ j ∈ s, ‖w x j‖) +
      (C * Real.exp ‖z x‖ + 2 * ‖f x‖) * (1 / 2 : ℝ) ^ M ≤ ε)
    (a : X → ι → (Fin d → ℕ) → ℂ) (b : X → (Fin d → ℕ) → ℂ)
    (ha : ∀ (x : X) (v : Fin d → ℂ) (hv : ∀ l, ‖v l‖ = 1) j,
      HasSum (fun k => a x j k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (w (x, ⟨v, hv⟩) j))
    (hb : ∀ (x : X) (v : Fin d → ℂ) (hv : ∀ l, ‖v l‖ = 1),
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f (x, ⟨v, hv⟩) * Complex.exp (z (x, ⟨v, hv⟩)))) :
    ∃ (p : ι → F) (m n : ι → ℤ),
      (∀ j, (2 : F) ^ bits * p j = (m j : F) + (n j : F) * i) ∧
      (∀ τ : F →+* ℂ, ∑ j ∈ s, ‖τ (p j)‖ ≤
        (∑ j ∈ s, ‖c j‖) + s.card * (2 / (2 : ℝ) ^ bits)) ∧
      ∀ x, let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S)
           ‖T (jetMulMatrix S (fun k => ∑ j ∈ s, σ (p j) * a x j k)) -
             T (jetMulMatrix S (b x))‖ ≤ S.card * (ε / r ^ J) := by
  classical
  obtain ⟨p, m, n, hp, hm, herr⟩ := character_polynomial_family σ i hi bits M s c
    w f h u z hη hh hu hz heval budget
  refine ⟨p, m, n, hp, hm, ?_⟩
  intro x
  let e := fun v : Fin d → ℂ => if hv : ∀ l, ‖v l‖ = 1 then
    (∑ j ∈ s, σ (p j) * w (x, ⟨v, hv⟩) j) -
      f (x, ⟨v, hv⟩) * Complex.exp (z (x, ⟨v, hv⟩)) else 0
  have hs (v : Fin d → ℂ) (hv : ∀ l, ‖v l‖ = 1) :
      HasSum (fun k => ((∑ j ∈ s, σ (p j) * a x j k) - b x k) *
        (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l) (e v) := by
    simp only [e, dif_pos hv]
    have hs' := (hasSum_sum (s := s) (fun j _ => (ha x v hv j).mul_left (σ (p j)))).sub
      (hb x v hv)
    simpa only [sub_mul, Finset.sum_mul, mul_assoc] using hs'
  apply jet_series_error S _ _ e J hj r hr hr' hε _ hs
  · intro v hv
    simpa only [e, dif_pos hv] using herr (x, ⟨v, hv⟩)
  · simpa using (hs (fun _ => 1) (by simp)).summable.norm

end Q484.Arch
