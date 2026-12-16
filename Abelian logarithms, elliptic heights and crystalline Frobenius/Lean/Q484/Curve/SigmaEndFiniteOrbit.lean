import Q484.Curve.SigmaFieldInclusion
import Q484.Curve.MixedModelOrbit

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

variable {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Countable F]
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom]

local notation "E" => ℚ ⊗[ℤ] fieldEndRing A F
local notation "G" => F ≃ₐ[k] F

theorem sigmaEndFiniteOrbit (act : G →* (E ≃ₐ[ℚ] E)) :
    letI := modelAction A B iso
    (∀ (σ : G) (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g],
      mapPoints A A g = conjugateAdd σ (mapPoints A A f) →
      act σ (rationalTensor _ (fieldEnd A F f)) = rationalTensor _ (fieldEnd A F g)) →
    ∀ e : E, (Set.range fun σ : G => act σ e).Finite := by
  classical
  letI := modelAction A B iso
  intro hact e
  obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator e
  obtain ⟨f,hf,rfl⟩ := fieldEnd_surjective A F y
  let c := fun σ : G => conjugateAdd σ (mapPoints A A f)
  obtain ⟨fin,geo⟩ := mixedModel_orbit (fun _ : Unit => A) (fun _ => B)
    (fun _ => iso) () () f
  have eq (σ τ : G) (h : c σ = c τ) : act σ e = act τ e := by
    obtain ⟨g,hg,eg⟩ := geo σ
    have he : a • act σ e = a • act τ e := by
      rw [← map_zsmul,← map_zsmul,hy,hact σ f g eg,hact τ f g (eg.trans h)]
    rw [← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ] at he
    exact smul_right_injective _ (Int.cast_ne_zero.mpr ha : (a : ℚ) ≠ 0) he
  letI : Finite (Set.range c) := fin
  have hfin : (Set.range (fun z : Set.range c => act z.property.choose e)).Finite := Set.finite_range _
  apply Set.Finite.subset hfin
  rintro _ ⟨σ,rfl⟩
  let z : Set.range c := ⟨c σ,σ,rfl⟩
  exact ⟨z,eq _ σ z.property.choose_spec⟩

end Q484.Curve
