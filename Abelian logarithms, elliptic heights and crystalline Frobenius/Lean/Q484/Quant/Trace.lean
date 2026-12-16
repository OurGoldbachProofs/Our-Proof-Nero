import Q484.Main.Level
import Q484.Readout.JetBridge
import Q484.Criterion.LocalData
import Q484.Tensor.LocalPath

namespace Q484.Quant

open NumberField Q484.Spectral Q484.Criterion Q484.Readout Q484.Main
open MvPolynomial Matrix

noncomputable section

section Local
variable {K : Type*} [Field K] {fp : K} {F J : Type} [Field F] [NumberField F]
    {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F}

/-- In SelectedGrid the proof of the residual is already unconditional.
Keep the actual entries, locations and lifts while making this explicit. -/
def localAtZero (B : LocalData fp F J q R)
    (res : ∀ M : Ideal (RingOfIntegers F), M ∈ B.s → M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (R M : Set F)
        (B.ξ * (B.A j - ∑ i ∈ B.samples M, B.c M i * B.T M i j))) :
    LocalData (0 : K) F J q R :=
  { B with hres := fun _ => res }

/-- BuildTrace needs this at every coordinate in order to use ATG. -/
theorem local_congruences (B : LocalData fp F J q R)
    (res : ∀ M : Ideal (RingOfIntegers F), M ∈ B.s → M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (R M : Set F)
        (B.ξ * (B.A j - ∑ i ∈ B.samples M, B.c M i * B.T M i j))) (j : J) :
    ∀ M : Ideal (RingOfIntegers F), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set F) (B.X j) :=
  (localAtZero B res).congruent j rfl
end Local

section Trace
variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field K]
    {fp : K} {W : Submodule ℂ E} {Φ : E →L[ℂ] ℂ}
    {d f : I → ℂ} {Z : I → E} {a : I} {radius : ℝ}

def TraceCongruences (D : TraceData fp W Φ d f Z a radius) : Prop :=
  letI := D.fieldF
  letI := D.numberF
  ∀ M : Ideal (RingOfIntegers D.F), M.IsMaximal →
    localMultiple (2 ^ D.q) (D.R M : Set D.F) (D.X D.j)

/-- The zero index discharges the logical guard. No trace entry changes. -/
def traceAtZero (D : TraceData fp W Φ d f Z a radius)
    (congruent : TraceCongruences D) : TraceData (0 : K) W Φ d f Z a radius :=
  { D with congruent := fun _ => congruent }
end Trace

section Grid
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {b : ι → ℂ}
    {f : MvPolynomial ι ℚ} {a : ι → ℤ} {fp : K}
    {Φ : PowerSpace ι k →L[ℂ] ℂ}

def gridAtZero (L : GridLevel k τ U b f a fp Φ)
    (congruent : TraceCongruences L.traceData) : GridLevel k τ U b f a (0 : K) Φ :=
  { L with traceData := traceAtZero L.traceData congruent }

theorem grid_excludes_congruences (hτ : τ ≠ 0) {c : ℂ}
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (read : ∀ z, Φ (sample k τ U z) = c * aeval z f)
    (L : GridLevel k τ U b f a fp Φ) : ¬ TraceCongruences L.traceData := by
  intro hc
  exact grid_nonzero hτ ha read (gridAtZero L hc) rfl
end Grid

/-- The quantitative replacement of jetTensor_true. The evaluated
polynomial and the anchor are retained in the exact norm formula. -/
theorem jetTensor_error {ι K : Type} [Fintype ι] [DecidableEq ι]
    [NormedField K] [CharZero K] (k : ℕ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (z : ι → K) (w : Fin k → Letter ι) :
    ‖pureCoordinates k (jetDirection ι K) w -
      aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w)‖ =
      ‖aeval z f / aeval (fun i => (a i : K)) f‖ *
        ‖pureCoordinates k ((jetMatrix z).adjugate *ᵥ
          (jetMatrix (fun i => (a i : K)) *ᵥ jetDirection ι K)) w‖ := by
  have hw := congrFun (jetTensor_evaluate k a f z) w
  simp only [polyH, jetMatrix_det, one_pow, one_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at hw
  rw [hw, sub_sub_cancel, norm_mul]

/-- Entrywise approximation for the genuine jet used in PathLifts.
Only the anchor vector after applying the adjugate is charged k times. -/
theorem jetTensor_localPair {ι K : Type} [Fintype ι] [DecidableEq ι]
    [NormedField K] [CharZero K] (k : ℕ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (z : ι → K) (w : Fin k → Letter ι)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {B C δ : ℝ} (hb : 1 ≤ B) (hd : δ ≤ B)
    (hc : ∀ j, ‖((jetMatrix z).adjugate *ᵥ
        (jetMatrix (fun i => (a i : K)) *ᵥ jetDirection ι K)) j‖ ≤ C)
    (hf : ‖aeval z f / aeval (fun i => (a i : K)) f‖ * C ^ k ≤ δ) :
    Q484.Tensor.localPair B δ (pureCoordinates k (jetDirection ι K) w)
      (aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w)) := by
  have hdir : ∀ j, ‖jetDirection ι K j‖ ≤ 1 := by
    intro j
    rcases j with (_ | i | ⟨i,j⟩)
    · change ‖(1 : K)‖ ≤ 1
      simp
    · change ‖(0 : K)‖ ≤ 1
      simp
    · change ‖(1 : Matrix ι ι K) i j‖ ≤ 1
      simp only [Matrix.one_apply]
      split <;> simp
  have hpow : ∀ (v : Letter ι → K) (r : ℝ), (∀ j, ‖v j‖ ≤ r) →
      ‖pureCoordinates k v w‖ ≤ r ^ k := by
    intro v r hv
    rw [pureCoordinates, norm_prod]
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin k => r)
      (fun i _ => norm_nonneg (v (w i))) (fun i _ => hv (w i)))
  have hmain : ‖pureCoordinates k (jetDirection ι K) w‖ ≤ B := by
    exact (show ‖pureCoordinates k (jetDirection ι K) w‖ ≤ 1 by
      simpa using hpow _ 1 hdir).trans hb
  have herr : ‖pureCoordinates k (jetDirection ι K) w -
      aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w)‖ ≤ δ := by
    rw [jetTensor_error]
    exact (mul_le_mul_of_nonneg_left (hpow _ C hc) (norm_nonneg _)).trans hf
  refine ⟨hmain, ?_, herr⟩
  have h := ultra (pureCoordinates k (jetDirection ι K) w)
    (-(pureCoordinates k (jetDirection ι K) w -
      aeval z (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w)))
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at h
  exact h.trans (max_le hmain (herr.trans hd))

end
end Q484.Quant
