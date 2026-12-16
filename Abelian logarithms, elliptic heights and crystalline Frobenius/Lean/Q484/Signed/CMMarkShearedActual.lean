import Q484.Signed.CMMarkShearCoordinates
import Q484.Signed.CMMarkShearActualDegree
import Q484.Signed.CMMarkShearedGlobal

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial
variable {K F I T : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Field F] [NumberField F] {c : I → F} {φ : MvPolynomial (MarkParam I T) F →+* K}
    {R : MarkParam I T → ℝ} {base N factor cut d j m : ℕ}

theorem cm_mark_sheared_actual
    (e : Col I T ≃ Fin m) (i row : T → I) (n : ℕ)
    (S : Finset (Fin m → ℕ)) (h0 : 0 ∈ S)
    (hS : ∀ t ∈ S, ∀ u, u ≤ t → u ∈ S) (J α β : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (A D : ℝ) (a : (Fin m → ℕ) → K) (M : Matrix ↥S ↥S K),
      0 ≤ A → 1 ≤ D → (∀ t ∈ S, ∑ k, t k ≤ J) →
      CMMarkWeighted c φ R base N factor cut (fun t : ↥S => ∑ k, t.val k) d j A α β D M →
      CMJetError (fun t : ↥S => ∑ k, t.val k) A D ((1/2 : ℝ)^(cut+1)) (cmJetMatrix S a) M →
      ∃ Q : (Fin m → ℕ) → MvPolynomial (MarkParam I T) F,
        (∀ u, clearsGrid (jetDenominator base N factor cut (d+α*J) (j+β*J)) (Q u)) ∧
        (∀ u, (Q u).totalDegree ≤ cut+(d+α*J)+2*J) ∧
        ∀ u v, ‖cmJetMatrix S a u v - cmJetMatrix S (φ ∘ Q) u v‖ ≤
          A * D^J * B^J * (1/2 : ℝ)^(cut+1-2*J) := by
  let P := cmShearCoordinates F e i row n
  have hg : ∀ t u k, (cmShearCoeff P t u k).totalDegree ≤ 2 * ∑ a, t a := by
    intro t u k
    exact cm_shear_fin_coeff_totalDegree i (n : F)
      (fun a b => X (.inl (.inl (a,b)) : MarkParam I T))
      (fun a => X (.inl (.inr a))) (fun a => X (.inr (row a)))
      (fun a => X (.inl (.inl (row a,0))))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) e t u k
  exact cm_mark_sheared_global P (cm_shear_fin_degree _ _ _ _ _ _ _)
    (cm_shear_fin_one _ _ _ _ _ _ _) (cm_shear_coordinates_integral F e i row n)
    hg S h0 hS J α β

end Q484.Signed
