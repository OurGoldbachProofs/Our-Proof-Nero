import Q484.Readout.JetBridge

namespace Q484.Criterion
open Q484.Main Q484.Readout

variable {F K γ : Type} [Field F] [Field K] {n : ℕ}

theorem discPure_comp (K : Type) [Field K] (k : ℕ) (y : γ → Letter (Fin n))
    (w : Fin k → γ) :
    pureCoordinates k (jetDirection (Fin n) K ∘ y) w =
      pureCoordinates k (jetDirection (Fin n) K) (y ∘ w) := rfl

theorem discJet_map (τ : F →+* K) (j : Letter (Fin n)) :
    τ (jetDirection (Fin n) F j) = jetDirection (Fin n) K j := by
  rcases j with (_ | i | ij)
  · exact map_one τ
  · exact map_zero τ
  · change τ ((1 : Matrix (Fin n) (Fin n) F) ij.1 ij.2) =
      (1 : Matrix (Fin n) (Fin n) K) ij.1 ij.2
    simp [Matrix.one_apply, apply_ite τ]

theorem discPure_map (τ : F →+* K) (k : ℕ) (y : γ → Letter (Fin n)) :
    (fun w => τ (pureCoordinates k (jetDirection (Fin n) F ∘ y) w)) =
      pureCoordinates k (jetDirection (Fin n) K ∘ y) := by
  funext w
  simp only [pureCoordinates, Function.comp_apply, map_prod, discJet_map]

end Q484.Criterion
