import Q484.MixedFull.PhysicalColumn
import Q484.Smooth.FourierApprox

namespace Q484.Mixed
open Q484.Smooth Q484.Arch Q484.FourierCut

variable {d J : ℕ} {F G : Type} [Field F] [DecidableEq G]
local notation "X" => JetIndex d J × G

theorem physicalize_map_register (hJ : 0 < J) (A : Matrix X X F) (τ : F →+* ℂ)
    (c : G → (Fin d → ℕ) → ℂ)
    (hc : ∀ x i, jetDegree i < J → τ (physicalColumn hJ A x i) = c x i) :
    (physicalize hJ A).map τ = physicalRegister J c := by
  apply Matrix.ext
  intro i j
  exact physicalRegister_pair J (physicalColumn hJ A) c i j
    (fun a b => τ a = b) (map_zero τ) (hc i.2)

/-- The matrix only reads orders below J. Set every higher coefficient
to the derivative at the corresponding point before applying Fourier estimates. -/
theorem physical_fourier_extension (hJ : 0 < J) (A : Matrix X X F) (τ : F →+* ℂ)
    (point : G → Fin d → ℝ) (v : Fin d → Fin d → ℂ) (bad : Finset G)
    (f : (Fin d → ℂ) → ℂ)
    (hgood : ∀ x ∉ bad, ∀ i : Fin d → ℕ, jetDegree i < J →
      τ (physicalColumn hJ A x i) = holoMultiDeriv v i f (fun j => (point x j : ℂ)) /
        ∏ j, ((i j).factorial : ℂ)) :
    ∃ coeff : G → (Fin d → ℕ) → ℂ,
      (physicalize hJ A).map τ =
        shiftedJet (jetIndices d J) (globalJetOrder G d J) (Equiv.refl G) coeff ∧
      ∀ x ∉ bad, ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        (RingHom.id ℂ) (coeff x i) = holoMultiDeriv v i f (fun j => (point x j : ℂ)) /
          ∏ j, ((i j).factorial : ℂ) := by
  let coeff := fun (x : G) (i : Fin d → ℕ) =>
    if jetDegree i < J then τ (physicalColumn hJ A x i)
    else holoMultiDeriv v i f (fun j => (point x j : ℂ)) / ∏ j, ((i j).factorial : ℂ)
  refine ⟨coeff, physicalize_map_register hJ A τ coeff ?_, ?_⟩
  · intro x i hi
    simp [coeff, hi]
  · intro x hx i _
    by_cases hi : jetDegree i < J
    · simpa [coeff, hi] using hgood x hx i hi
    · simp [coeff, hi]

end Q484.Mixed
