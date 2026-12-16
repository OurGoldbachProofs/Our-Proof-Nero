import Q484.Local.JetEnvelope
import Q484.Projection.GGKEnvelope
import Q484.Projection.GGKScale
import Q484.Projection.GGKCoefficients

namespace Q484.AddChange
open MvPolynomial Q484.Local Q484.Projection

theorem ggk_polynomial {I J K : Type} [Fintype I] [Fintype J] [Field K] [NumberField K]
    (P : Option J → MvPolynomial I K) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (x : I → F),
        aeval x (P none) ≠ 0 →
        affineHeight (fun j => aeval x (P (some j)) / aeval x (P none)) ≤
          D * affineHeight x + B := by
  classical
  obtain ⟨C, hC, hc⟩ := ggkCoefficients P
  let d := Finset.univ.sup fun j => (P j).totalDegree
  have hlog : 0 ≤ Real.log (((d : ℝ) + 1) ^ Fintype.card I) :=
    Real.log_nonneg (one_le_pow₀ (by simp))
  refine ⟨C + Real.log (((d : ℝ) + 1) ^ Fintype.card I), d, add_nonneg hC hlog,
    Nat.cast_nonneg d, ?_⟩
  intro F _ _ _ x hx
  let z : Option J → F := fun j => aeval x (P j)
  let Q : Option J → MvPolynomial I F := fun j => MvPolynomial.map (algebraMap K F) (P j)
  have hd (j : Option J) : (Q j).totalDegree ≤ d := by
    have h : (P j).totalDegree ≤ d :=
      Finset.le_sup (f := fun j => (P j).totalDegree) (Finset.mem_univ j)
    simpa only [Q, totalDegree, support_map_of_injective _ (algebraMap K F).injective] using h
  have he : ∀ a, (∃ j, z j = a) → ∃ j, eval x (Q j) = a := by
    rintro _ ⟨j,rfl⟩
    exact ⟨j, (eval₂_eq_eval_map (algebraMap K F) x (P j)).symm⟩
  have h := jetEnvelope Q x (fun a => ∃ j, z j = a) d C (affineHeight x)
    hd (hc F) (joint_of_affine x) he
  refine (affine_scale_le z hx).trans ((affine_of_joint z h).trans ?_)
  apply le_of_eq
  ring

end Q484.AddChange
