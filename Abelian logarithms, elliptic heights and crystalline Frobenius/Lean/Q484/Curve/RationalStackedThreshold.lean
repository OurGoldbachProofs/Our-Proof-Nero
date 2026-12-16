import Q484.Curve.ModelMultiplicity
import Q484.Curve.StackedPositive
import Q484.Curve.SimpleStackedBound

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj TensorProduct Matrix

set_option maxHeartbeats 2600000 in
theorem rational_stacked_threshold {F : Type} {K : Type*} [Field F] [Field K] [Algebra F K]
    [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    (B : AbelianVariety ℚ) (ff : (modelBaseObject B F).MilneFiniteFlat)
    (D : Unit → Type) [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, FiniteDimensional ℚ (D i)] (m n d : Unit → ℕ) (σ : Unit → Type)
    [∀ i, Fintype (σ i)]
    (C : (modelBaseObject B F).parameters (Fin (d ())))
    (hc : (modelBaseObject B F).goodParameters C)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D ())
    (W : (F ⊗[ℚ] D ()) ≃ₐ[F] (σ () → Matrix (Fin (n ())) (Fin (n ())) F))
    (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F))
    (hT : ∀ (j : σ ()) (b : Fin (a ⟨(),j⟩)) (g : B.variety ⟶ B.variety) [IsMonHom g],
      (Matrix.of fun v k => T () (Pi.single k 1) ⟨j,v,b⟩) *
        (modelBaseObject B F).trivialExtension.coordinateMatrix C
          ((modelBaseObject B F).trivial_goodParameters C hc)
          (C.pull (fieldEndLift (modelBaseObject B F) B (modelBaseIso B F) g)
            (MonObj.one_comp (X := fieldSource F)
              (fieldEndLift (modelBaseObject B F) B (modelBaseIso B F) g))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F) (fieldEnd B F g))) j *
        (Matrix.of fun v k => T () (Pi.single k 1) ⟨j,v,b⟩))
    {g : ℕ} (hd : ∀ i, d i = ∑ v, n i * a ⟨i,v⟩)
    (hg : g = ∑ i, 1 * d i)
    (hr : finrank ℚ (ℚ ⊗[ℤ] B.points) = m () * finrank ℚ (D ()))
    (hdim : finrank ℚ (D ()) = Fintype.card (σ ()) * n () ^ 2)
    (hgap : finrank ℚ (ℚ ⊗[ℤ] B.points) + 2 ≤ g)
    (J : (Fin g → F) ≃ₗ[F] (∀ i, Fin 1 → Fin (d i) → F))
    (pull : Module.Dual F (Fin g → F) →ₗ[F] Module.Dual K (Derivation F K K))
    (hinj : Function.Injective pull) :
    2 ≤ ∑ j, finrank K (Submodule.span K (Set.range (fun b p =>
      pull ((LinearMap.proj p).comp (stackedProjection n d (fun _ => 1) σ a T J j b))))) *
        (a j - m j.1 * n j.1) := by
  obtain ⟨b,hb⟩ := modelMultiplicity B ff C hc R W (fun s => a ⟨(),s⟩) (T ()) hT
  rw [hdim] at hr
  refine simple_stacked_bound m n d (fun _ => 1) σ a _ b g _ rfl ?_ hd hg hr hgap ?_
  · rintro ⟨⟨⟩,j⟩
    exact hb j
  · intro j
    exact stacked_positive n d (fun _ => 1) σ a T J pull hinj j (by decide)

end Q484.Curve
