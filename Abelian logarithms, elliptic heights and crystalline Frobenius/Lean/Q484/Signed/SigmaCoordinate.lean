import Q484.Crystal.PrimeToPChart
import Q484.Crystal.TraceTranscendental
import Q484.Crystal.TraceDedekindEquiv

namespace Q484.Signed
open WeierstrassCurve.Affine

variable {K U : Type*} [Field K] [Field U] [Algebra K U]

theorem sigma_adjoin_fraction {s : Set U}
    (gen : IntermediateField.adjoin K s = ⊤) :
    IsFractionRing (Algebra.adjoin K s) U := by
  let R := Algebra.adjoin K s
  have hinj : Function.Injective (algebraMap R U) := fun _ _ h => Subtype.ext h
  letI : FaithfulSMul R U := (faithfulSMul_iff_algebraMap_injective R U).mpr hinj
  let j : FractionRing R →+* U := IsFractionRing.lift hinj
  have hj (x : R) : j (algebraMap R (FractionRing R) x) = (x : U) :=
    IsFractionRing.lift_algebraMap hinj x
  apply IsFractionRing.of_field R U
  intro z
  have hz : z ∈ IntermediateField.adjoin K s := by rw [gen]; trivial
  have hs : ∃ x, j x = z := by
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact ⟨_, hj ⟨x, Algebra.subset_adjoin hx⟩⟩
    | algebraMap x => exact ⟨_, hj ⟨_, R.algebraMap_mem x⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨_, map_add j a b⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨_, map_mul j a b⟩
    | inv x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨_, map_inv₀ j a⟩
  obtain ⟨t, rfl⟩ := hs
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective R t
  refine ⟨a, b, ?_⟩
  exact (congrArg j he.symm).trans (by rw [map_div₀, hj, hj] <;> rfl)

theorem sigma_coordinate_equiv (V : WeierstrassCurve.Affine K)
    (F : U →ₐ[K] LaurentSeries K) (u w : U) (ou : (F u).order = -2)
    (src : w^2 + algebraMap K U V.a₁*u*w + algebraMap K U V.a₃*w =
      u^3 + algebraMap K U V.a₂*u^2 + algebraMap K U V.a₄*u + algebraMap K U V.a₆) :
    ∃ e : V.CoordinateRing ≃ₐ[K] Algebra.adjoin K ({u,w} : Set U),
      (e (AdjoinRoot.of V.polynomial Polynomial.X) : U) = u ∧
      (e (AdjoinRoot.root V.polynomial) : U) = w :=
  Q484.Crystal.primeToPChartEquiv V u w (Q484.Crystal.trace_transcendental F u ou) src

end Q484.Signed
