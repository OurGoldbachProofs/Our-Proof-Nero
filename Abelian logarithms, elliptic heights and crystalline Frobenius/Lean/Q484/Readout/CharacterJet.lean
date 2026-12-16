import Q484.PositiveSection.Period
import Q484.Readout.StationSeries

namespace Q484.Readout
open Q484.PositiveSection Q484.Smooth Matrix
noncomputable section

variable {I V G : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup G] {N d : ℕ} [NeZero N]

def characterDirection (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ)
    (δ : ℂ) (i : Fin d) (p : Option I → I → Fin d) : (Fin d → ℂ) →ₗ[ℂ] ℂ where
  toFun v := -v i * δ + ∑ j, H j (fun l => v (p j l))
  map_add' v w := by
    simp only [Pi.add_apply, show ∀ j, (fun l => v (p j l) + w (p j l)) =
      (fun l => v (p j l)) + (fun l => w (p j l)) from fun _ => rfl,
      map_add, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    change -(c * v i) * δ + (∑ j, H j (c • (fun l => v (p j l)))) =
      c * (-v i * δ + ∑ j, H j (fun l => v (p j l)))
    simp only [map_smul, smul_eq_mul, ← Finset.mul_sum]
    ring

theorem characterDirection_sum (L : (Fin d → ℂ) →ₗ[ℂ] ℂ) (v : Fin d → ℂ) :
    (∑ j, L (Pi.single j 1) * v j) = L v := by
  have h : (∑ j, v j • (Pi.single j 1 : Fin d → ℂ)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← h, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

set_option maxHeartbeats 1000000 in
theorem characterJet (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V)
    (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ) (m : Option I → I → ℤ) (a : ℤ) (δ : ℂ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (hu : H none (t u) = 2 * Real.pi * Complex.I * a + δ)
    (i : Fin d) (p : Option I → I → Fin d) (x : FullGrid I N) (r : ℝ) (v : Fin d → ℂ) :
    let ψ := fun y : FullGrid I N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m y).val / N)
    let w := fun _ : FullGrid I N => fun j => characterDirection H δ i p (Pi.single j 1)
    HasSum (fun k => stationJetCoeff ψ w x k * (r : ℂ) ^ (∑ j, k j) * ∏ j, v j ^ k j)
      (Complex.exp (-(x.1.val : ℂ) * δ / N - ((r : ℂ) * v i) * δ) *
        ∏ j, character e exp (m j) (exp (t.symm (gridLog e t u x j)) +
          exp (t.symm (fun l => (r : ℂ) * v (p j l))))) := by
  intro ψ w
  have hs := stationSeries ψ w x r v
  have hw : (∑ j, w x j * ((r : ℂ) * v j)) =
      characterDirection H δ i p (fun j => (r : ℂ) * v j) :=
    characterDirection_sum _ _
  rw [hw] at hs
  have hψ : ψ x = _ := (grid_value e exp ker t u H m a δ hp hu x).symm
  rw [hψ] at hs
  convert hs using 1
  simp only [fibre_value e exp ker t _ _ (hp _) , Finset.prod_mul_distrib,
    ← Complex.exp_sum, characterDirection, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.exp_add, sub_eq_add_neg, neg_mul, Complex.exp_neg]
  ring

end
end Q484.Readout
