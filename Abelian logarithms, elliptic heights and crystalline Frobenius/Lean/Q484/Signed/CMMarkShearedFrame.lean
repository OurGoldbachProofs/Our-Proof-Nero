import Q484.Signed.CMMarkShearedMVCut
import Q484.Signed.CMMarkShearPolynomial
import Q484.Signed.CMMarkShearFixedBound

namespace Q484.Signed
open Q484.Crystal

variable {K I T : Type} [NormedField K] [IsUltrametricDist K]
    [Fintype (Col I T)] [DecidableEq (Col I T)]

theorem cm_mark_sheared_frame (i : T → I) (n : K) (l : I → Fin 2 → K)
    (g χ q : T → K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (S : Finset (Col I T → ℕ)) (a : ℕ → (Col I T → ℕ) → K)
      (J L : ℕ) (A r : ℝ), 0 ≤ A → 0 ≤ r → r ≤ 1 →
      (∀ t ∈ S, ∑ j, t j ≤ J) → (∀ h t, t ∈ S → ‖a h t‖ ≤ A*r^h) →
      ∀ u ∈ S, ∀ v : K, HasSum (fun h => a h u) v →
        ‖v - cmShearedCut (fun h k => ∑ t ∈ S, a h t *
          cmShearEntry (cmShearPolynomial i n l g χ q) t u k) J L‖ ≤
          A * B^J * r^(L+1-2*J) := by
  obtain ⟨B,hB,hn⟩ := cm_shear_fixed_bound (cmShearPolynomial i n l g χ q)
  refine ⟨B,hB,?_⟩
  intro S a J L A r hA hr hr' hS ha u hu v hs
  exact cm_sheared_mv_cut _ S a J L hA hB hr hr' hS
    (cm_shear_polynomial_degree i n l g χ q) (cm_shear_polynomial_one i n l g χ q)
    hn ha u hu v hs

end Q484.Signed
