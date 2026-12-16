import Q484.Criterion.SingleEmbedding

namespace Q484.Readout
open Q484.Criterion
noncomputable section

variable {F L I J : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra L F] [Algebra L ℂ]

private def pairIndex : ((F →ₐ[L] ℂ) ⊕ (F →ₐ[L] ℂ)) → (F →ₐ[ℚ] ℂ) :=
  Sum.elim (fun φ => φ.restrictScalars ℚ) (fun φ => conjEmbedding (φ.restrictScalars ℚ))

private theorem pairIndex_injective (imag : L) (hi : imag ^ 2 = -1) :
    Function.Injective (pairIndex (F := F) (L := L)) := by
  have sep (φ ψ : F →ₐ[L] ℂ) :
      conjEmbedding (φ.restrictScalars ℚ) ≠ ψ.restrictScalars ℚ := by
    intro h
    apply Q484.Local.prolongations_not_conjugate imag hi φ ψ
    exact RingHom.ext fun x => DFunLike.congr_fun h x
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (AlgHom.ext fun x => DFunLike.congr_fun h x)
  · exact (sep b a h.symm).elim
  · exact (sep a b h).elim
  · change conjEmbedding (a.restrictScalars ℚ) = conjEmbedding (b.restrictScalars ℚ) at h
    have e := congrArg conjEmbedding h
    rw [conjEmbedding_twice, conjEmbedding_twice] at e
    exact congrArg Sum.inr (AlgHom.ext fun x => DFunLike.congr_fun e x)

def embeddedCoordinates (X : I → J → F) (τ : F →ₐ[ℚ] ℂ) : I × J → ℂ :=
  fun ij => τ (X ij.1 ij.2)

def pairedCoordinates (Y : (F →ₐ[L] ℂ) → I → J → ℂ) : (F →ₐ[ℚ] ℂ) → I × J → ℂ :=
  Function.extend pairIndex
    (Sum.elim (fun φ ij => Y φ ij.1 ij.2) (fun φ ij => star (Y φ ij.1 ij.2))) 0

variable (imag : L) (hi : imag ^ 2 = -1) (Y : (F →ₐ[L] ℂ) → I → J → ℂ)

include imag hi in
theorem pairedCoordinates_apply (φ : F →ₐ[L] ℂ) (i : I) (j : J) :
    pairedCoordinates Y (φ.restrictScalars ℚ) (i,j) = Y φ i j := by
  unfold pairedCoordinates
  exact congrFun ((pairIndex_injective (F := F) imag hi).extend_apply _ _ (.inl φ)) (i,j)

include imag hi in
theorem pairedCoordinates_star (φ : F →ₐ[L] ℂ) (i : I) (j : J) :
    pairedCoordinates Y (conjEmbedding (φ.restrictScalars ℚ)) (i,j) = star (Y φ i j) := by
  unfold pairedCoordinates
  exact congrFun ((pairIndex_injective (F := F) imag hi).extend_apply _ _ (.inr φ)) (i,j)

variable [Fintype I] [Fintype J]

def pairCoord (i : I) (j : J) : (I × J → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (i,j)

theorem pairCoord_norm (i : I) (j : J) : ‖pairCoord i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact norm_le_pi_norm x (i,j)

omit [Fintype I] [Fintype J] in
include imag hi in
theorem pairCoord_conj (φ : F →ₐ[L] ℂ) (i : I) (j : J) :
    pairCoord i j (pairedCoordinates Y (conjEmbedding (φ.restrictScalars ℚ))) =
      star (pairCoord i j (pairedCoordinates Y (φ.restrictScalars ℚ))) :=
  (pairedCoordinates_star imag hi Y φ i j).trans
    (congrArg star (pairedCoordinates_apply imag hi Y φ i j)).symm

include imag hi in
theorem pairCoord_error (X : I → J → F) {err : ℝ} (herr : 0 ≤ err)
    (h : ∀ (φ : F →ₐ[L] ℂ) i j, ‖φ (X i j) - Y φ i j‖ ≤ err)
    (τ : F →ₐ[ℚ] ℂ) (hτ : pairedProlongation L τ) :
    ‖embeddedCoordinates X τ - pairedCoordinates Y τ‖ ≤ err := by
  apply (pi_norm_le_iff_of_nonneg herr).mpr
  rintro ⟨i,j⟩
  obtain ⟨φ, rfl | rfl⟩ := hτ
  · rw [Pi.sub_apply, pairedCoordinates_apply imag hi]
    exact h φ i j
  · rw [Pi.sub_apply, pairedCoordinates_star imag hi]
    change ‖star (φ (X i j)) - star (Y φ i j)‖ ≤ err
    rw [← star_sub, norm_star]
    exact h φ i j

include imag hi in
theorem paired_models (X : I → J → F) {err : ℝ} (herr : 0 ≤ err)
    (h : ∀ (φ : F →ₐ[L] ℂ) i j, ‖φ (X i j) - Y φ i j‖ ≤ err)
    [DecidablePred (pairedProlongation (F := F) L)] :
    (∀ i j, ‖pairCoord (I := I) (J := J) i j‖ ≤ 1) ∧
    (∀ (τ : F →ₐ[ℚ] ℂ) i j, τ (X i j) = pairCoord i j (embeddedCoordinates X τ)) ∧
    (∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
      ‖embeddedCoordinates X τ - pairedCoordinates Y τ‖ ≤ err) ∧
    (∀ (φ : F →ₐ[L] ℂ) i j,
      pairCoord i j (pairedCoordinates Y (conjEmbedding (φ.restrictScalars ℚ))) =
        star (pairCoord i j (pairedCoordinates Y (φ.restrictScalars ℚ)))) :=
  ⟨pairCoord_norm, fun _ _ _ => rfl,
    fun τ hτ => pairCoord_error imag hi Y X herr h τ (Finset.mem_filter.mp hτ).2,
    pairCoord_conj imag hi Y⟩

end
end Q484.Readout
