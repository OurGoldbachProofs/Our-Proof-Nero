import Q484.Criterion.Correction
import Q484.Criterion.Adjugate

namespace Q484.Criterion

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field K]

/-- Section 4, after the adjugate transformation. -/
noncomputable def transformedSample (d f : I → ℂ) (Z : I → E) (a i : I) : E :=
  d i • (Z i - (f i / f a) • Z a)

theorem transformedSample_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (P : (ι → ℂ) → E) (D : Matrix ι ι ℂ) (B : I → Matrix ι ι ℂ)
    (e : ι → ℂ) (f : I → ℂ) (a i : I) (L : E →ₗ[ℂ] E)
    (hP : ∀ (c : ℂ) (x : ι → ℂ), P (c • x) = c ^ k • P x)
    (hL : ∀ x, L (P x) = P (D.mulVec ((B i).mulVec x))) :
    L (polyH k P (B i) (B a) e (f i) (f a)) =
      transformedSample (fun j => (B j).det ^ k) f
        (fun j => P (D.mulVec ((B j).mulVec e))) a i :=
  polyH_transformed k P D (B i) (B a) e (f i) (f a) L hP hL

/-- The finite-level part of the one-equation argument. The comparison
exclusion and the stopping estimates are separate obligations. -/
theorem nonvanishing (fTrue : K) (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ)
    (d f : I → ℂ) (Z Y : I → E) (a : I) (c : ℂ) (δ : ℝ)
    (hf : f a ≠ 0) (read : ∀ i, Φ (Z i) = c * f i)
    (hY : ∀ i, Y i ∈ W)
    (anchor : ‖Φ‖ * ‖Z a - Y a‖ < ‖Φ (Z a)‖ / 2)
    (budget : ∀ i, (1 + ‖Φ‖ / ‖Φ (Y a)‖ * ‖Y a‖) *
        (‖d i‖ * (‖Z i - Y i‖ + ‖f i / f a‖ * ‖Z a - Y a‖)) ≤ δ)
    (exclude : fTrue = 0 → W ⊓ LinearMap.ker Φ.toLinearMap < W →
      (∀ i, ∃ z ∈ W ⊓ LinearMap.ker Φ.toLinearMap,
        ‖transformedSample d f Z a i - z‖ ≤ δ) → False) :
    fTrue ≠ 0 := by
  intro hzero
  have hn := (anchorBounds Φ anchor).1
  apply exclude hzero
  · refine lt_of_le_not_ge inf_le_left ?_
    intro h
    exact hn (h (hY a)).2
  intro i
  have hx : Φ (transformedSample d f Z a i) = 0 := by
    simp only [transformedSample, map_smul, map_sub, read, smul_eq_mul]
    field_simp
    <;> ring
  have hy : transformedSample d f Y a i ∈ W :=
    W.smul_mem _ (W.sub_mem (hY i) (W.smul_mem _ (hY a)))
  obtain ⟨z, hz, hz0, he⟩ := kernelApprox W Φ hx hy (hY a) hn
  refine ⟨z, ⟨hz, hz0⟩, he.trans (le_trans ?_ (budget i))⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold transformedSample
  rw [← smul_sub, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show Z i - (f i / f a) • Z a - (Y i - (f i / f a) • Y a) =
      Z i - Y i - (f i / f a) • (Z a - Y a) by rw [smul_sub]; abel]
  simpa only [norm_smul] using norm_sub_le (Z i - Y i) ((f i / f a) • (Z a - Y a))

/-- Two evaluations of the same polynomial tensor. The comparison interface
uses the receiving value and the actual transformed samples. -/
theorem polyH_nonvanishing {ι V : Type*} [DecidableEq ι] [Fintype ι]
    [AddCommGroup V] [Module K V] (k : ℕ)
    (Pp : (ι → K) → V) (Bp Ba : Matrix ι ι K) (ep : ι → K)
    (fp fa : K) (hdet : Bp.det = 1)
    (P : (ι → ℂ) → E) (D : Matrix ι ι ℂ) (B : I → Matrix ι ι ℂ)
    (e : ι → ℂ) (f : I → ℂ) (a : I) (L : I → E →ₗ[ℂ] E)
    (hP : ∀ (c : ℂ) (x : ι → ℂ), P (c • x) = c ^ k • P x)
    (hL : ∀ i x, L i (P x) = P (D.mulVec ((B i).mulVec x)))
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z Y : I → E)
    (hZ : ∀ i, Z i = P (D.mulVec ((B i).mulVec e)))
    (c : ℂ) (δ : ℝ) (hf : f a ≠ 0) (read : ∀ i, Φ (Z i) = c * f i)
    (hY : ∀ i, Y i ∈ W)
    (anchor : ‖Φ‖ * ‖Z a - Y a‖ < ‖Φ (Z a)‖ / 2)
    (budget : ∀ i, (1 + ‖Φ‖ / ‖Φ (Y a)‖ * ‖Y a‖) *
        (‖(B i).det ^ k‖ * (‖Z i - Y i‖ + ‖f i / f a‖ * ‖Z a - Y a‖)) ≤ δ)
    (exclude : polyH k Pp Bp Ba ep fp fa = Pp ep →
      W ⊓ LinearMap.ker Φ.toLinearMap < W →
      (∀ i, ∃ z ∈ W ⊓ LinearMap.ker Φ.toLinearMap,
        ‖L i (polyH k P (B i) (B a) e (f i) (f a)) - z‖ ≤ δ) → False) :
    fp ≠ 0 := by
  refine nonvanishing fp W Φ (fun i => (B i).det ^ k) f Z Y a c δ hf read
    hY anchor budget ?_
  intro hzero hlt hclose
  apply exclude (polyH_true k Pp Bp Ba ep fp fa hdet hzero) hlt
  intro i
  rw [transformedSample_eq k P D B e f a i (L i) hP (hL i), ← funext hZ]
  exact hclose i

end Q484.Criterion
