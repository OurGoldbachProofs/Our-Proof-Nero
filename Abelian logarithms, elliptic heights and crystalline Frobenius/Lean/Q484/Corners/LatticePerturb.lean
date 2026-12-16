import Q484.Corners.LatticeBoxes
import Q484.Compression.PhysicalPhaseError
import Q484.Compression.PhaseLinear

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

private theorem latticeSum {ι : Type} [Fintype ι] (r f : ι → ℂ) {U H : ℝ}
    (hr : ∀ i, ‖r i‖ ≤ U) (hf : ∀ i, ‖f i‖ ≤ H) :
    ‖∑ i, r i * f i‖ ≤ (Fintype.card ι : ℝ) * (U * H) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, U * H := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hr i) (hf i) (norm_nonneg _) ((norm_nonneg _).trans (hr i))
    _ = _ := by simp

variable {α β γ I X : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
  [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
local notation "S" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F" => (collapsedFull P₁ (α → β))
local notation "G" => (α × (β × γ))
local notation "Σ₁" => (P₁ ⊕ (α → β))

private theorem latticeDirection (h h' : (α → γ) → ℂ) {H ε : ℝ}
    (hH : 1 ≤ H) (hε : 0 ≤ ε) (hh : ∀ g, ‖h g‖ ≤ H)
    (he : ∀ g, ‖h' g - h g‖ ≤ ε) (q : ↥S) (j : Σ₁) :
    let E := fun f => expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β f)
    ‖E h q j‖ ≤ H ∧ ‖E h' q j - E h q j‖ ≤ ε := by
  intro E
  obtain ⟨x,rfl⟩ := (splitCornerEquiv (fullSelectionIndices α (β × γ))).surjective q
  unfold E
  rw [expandMatrix_apply, expandMatrix_apply]
  have h0 : 0 ≤ H := zero_le_one.trans hH
  cases x with
  | inl a =>
    cases j with
    | inl b =>
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab, hH, h0, hε]
    | inr b => simp [h0, hε]
  | inr a =>
    cases j with
    | inl b => simp [h0, hε]
    | inr b =>
      simp only [Matrix.fromBlocks_apply₂₂, fullDirectionMatrix, Matrix.of_apply]
      split
      · exact ⟨hh _, he _⟩
      · simp [h0, hε]

theorem latticePerturb (m J : ℕ) (s : ℤ) (c : I → ZMod N)
    (r : I → G → ℂ) (h h' : (α → γ) → ℂ)
    (A : Matrix X (RetainedBox F m J × I) ℂ) (D : Matrix (RetainedBox F m J × I) X ℂ)
    (a b U H ε : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ a) (hD : ∀ i j, ‖D i j‖ ≤ b)
    (hU : 0 ≤ U) (hH : 1 ≤ H) (hε : 0 ≤ ε)
    (hr : ∀ i (q : ↥S), ‖∏ j ∈ q.val, r i j‖ ≤ U)
    (hh : ∀ g, ‖h g‖ ≤ H) (hh' : ∀ g, ‖h' g‖ ≤ H)
    (he : ∀ g, ‖h' g - h g‖ ≤ ε) (x y : X) :
    let E := fun f => expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β f)
    let n := J + (F).card * (m-1)
    let M := fun f => Matrix.blockDiagonal (fun i : I => retainedMatrix F m J (polyMul
      (phaseCoupling n (fun j => ZMod.stdAddChar (c i) ^ s * expWeight j * (s : ℂ)^j)
        (phase S (rowForm (E f)) (r i)))))
    let L := max 1 (‖(s : ℂ)‖ * (Fintype.card ↥S * (U * H)))
    let δ := ‖(s : ℂ)‖ * (Fintype.card ↥S * (U * ε))
    ‖(A * M h' * D) x y - (A * M h * D) x y‖ ≤
      (Fintype.card (RetainedBox F m J × I) : ℝ)^2 * a * b *
        (1 * n * (max 1 ((Fintype.card Σ₁ : ℝ) * L))^n * δ) := by
  intro E n M L δ
  let u := fun i => ZMod.stdAddChar (c i) ^ s
  have hu (i : I) : ‖u i‖ = 1 := by
    unfold u
    rw [norm_zpow, ZMod.stdAddChar_apply, Circle.norm_coe, one_zpow]
  let z := fun f i => (Complex.log (u i), fun j =>
    (s : ℂ) * phaseCoordinates S (E f) (r i) j)
  have hc (i : I) : Complex.exp (Complex.log (u i)) = u i :=
    Complex.exp_log (norm_pos_iff.mp (by rw [hu]; exact zero_lt_one))
  have hz (f : (α → γ) → ℂ) (hf : ∀ g, ‖f g‖ ≤ H) (i : I) (j : Σ₁) :
      ‖(z f i).2 j‖ ≤ L := by
    change ‖(s : ℂ) * phaseCoordinates S (E f) (r i) j‖ ≤ L
    rw [norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (le_max_right _ _)
    exact latticeSum (fun q : ↥S => ∏ t ∈ q.val, r i t) (fun q => E f q j) (hr i)
      (fun q => (latticeDirection f f hH hε hf (fun _ => by simpa using hε) q j).1)
  have hd (i : I) (j : Σ₁) : ‖(z h' i).2 j - (z h i).2 j‖ ≤ δ := by
    change ‖(s : ℂ) * phaseCoordinates S (E h') (r i) j -
      (s : ℂ) * phaseCoordinates S (E h) (r i) j‖ ≤ δ
    rw [← mul_sub, norm_mul]
    unfold phaseCoordinates
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact mul_le_mul_of_nonneg_left (latticeSum (fun q : ↥S => ∏ t ∈ q.val, r i t)
      (fun q => E h' q j - E h q j)
      (hr i) (fun q => (latticeDirection h h' hH hε hh he q j).2)) (norm_nonneg _)
  have hm (f : (α → γ) → ℂ) : M f =
      Matrix.blockDiagonal (fun i => retainedMatrix F m J (polyMul
        (phaseCoupling n (fun j => Complex.exp (z f i).1 * expWeight j)
          (phaseLinear (z f i).2)))) := by
    unfold M
    apply congrArg Matrix.blockDiagonal
    funext i
    apply congrArg (fun p => retainedMatrix F m J (polyMul p))
    have hp : phaseLinear (z f i).2 = C (s : ℂ) * phase S (rowForm (E f)) (r i) := by
      rw [phase_linear]
      simp only [z, phaseLinear, map_mul, Finset.mul_sum, mul_assoc]
    rw [hp, show Complex.exp (z f i).1 = u i from hc i]
    simp only [u, phaseCoupling, map_mul, map_pow, mul_pow, mul_assoc]
  rw [hm h', hm h]
  exact physical_phase_error F m J A D (z h) (z h') a b 1 L δ hA hD zero_le_one
    (le_max_left _ _) (by unfold δ; positivity)
    (fun i => by
      change ‖Complex.exp (Complex.log (u i))‖ ≤ 1
      rw [hc, hu])
    (fun _ => rfl) (hz h hh) (hz h' hh') hd x y

end Q484.Corners
