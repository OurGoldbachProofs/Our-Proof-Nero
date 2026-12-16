import Q484.JointCrystal.CurveLocalizedChart
import Q484.JointCrystal.CurvePivotCover
import Q484.JointCrystal.CurveChartRefine

open NumberField MvPolynomial CategoryTheory
namespace Q484.JointCrystal
open Q484.Local
set_option maxHeartbeats 1600000

theorem curve_refined_pivot {I J K B : Type} [Field K] [NumberField K] [Fintype J]
    [CommRing B] [Algebra K B] (x : I → B)
    (hx : Function.Surjective (aeval (R := K) x)) (f g : J → B)
    (h : ∑ j, g j * f j = 1) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v],
          ∀ φ : B →ₐ[K] F, (∀ i, ∃ z, curveFrameInclusion w z = φ (x i)) →
            ∃ (j : J) (ψ : Localization.Away (f j) →ₐ[K] F),
              chartPull ψ ≫ curveChartRefine K (f j) = chartPull φ ∧
              ∀ i, ∃ z, curveFrameInclusion w z = ψ (curveLocalizedChart x (f j) i) := by
  obtain ⟨S,hS,good⟩ := curve_pivot_cover x hx f g h
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq F hF nF aF w hw hwv φ hφ
  obtain ⟨j,u,hu⟩ := good q hq hn v hv hvq F w φ hφ
  have hf : φ (f j) ≠ 0 := by
    rw [hu]
    exact (u.isUnit.map (curveFrameInclusion w)).ne_zero
  obtain ⟨ψ,⟨hψ,comm⟩,_⟩ := curveChartRefine_lift (f j) φ hf
  refine ⟨j,ψ,comm,?_⟩
  rintro (_ | i)
  · refine ⟨(↑u⁻¹ : Localization.AtPrime w), ?_⟩
    change curveFrameInclusion w _ = ψ (IsLocalization.Away.invSelf (f j))
    apply mul_left_cancel₀ hf
    have eq := congrArg ψ (show algebraMap B (Localization.Away (f j)) (f j) *
        IsLocalization.Away.invSelf (f j) = 1 from IsLocalization.Away.mul_invSelf (f j))
    rw [map_mul, hψ, map_one] at eq
    rw [eq, hu, ← map_mul, Units.mul_inv, map_one]
  · change ∃ z, curveFrameInclusion w z = ψ (algebraMap B (Localization.Away (f j)) (x i))
    rw [hψ]
    exact hφ i

end Q484.JointCrystal
