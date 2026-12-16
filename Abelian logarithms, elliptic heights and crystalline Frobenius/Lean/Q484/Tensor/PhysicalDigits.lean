import Q484.Tensor.PhysicalGauge

namespace Q484.Tensor
open Q484.Upper Q484.Spectral Q484.Compression Q484.Smooth Polynomial
open scoped Matrix.Norms.Operator
variable {X H A I L : Type}
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

theorem compressed_physical_digits {s d ρ : ℕ}
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ) (hp : p * i = 1)
    (B : L → Matrix X X ℂ) (M : L → A → Matrix H H ℂ)
    (terms : (Fin s × Bool) → List (ℂ × List L)) (C : (Fin s × Bool) → Matrix X X ℂ)
    (out : Matrix (ChainEnd s d) X ℂ) (input : Matrix X (ChainEnd s d) ℂ)
    (b k : ℕ) (U V R T : ℝ) (hi : ∀ x y, ‖i x y‖ ≤ U) (hq : ∀ x y, ‖p x y‖ ≤ V)
    (hb : ∀ a x y, ‖(station B (terms a) + C a) x y‖ ≤ R)
    (ht : ∀ a x y, ‖(repeatedBlock I (Matrix.blockDiagonal
      (fun b => station (fun l => M l b) (terms a)))) x y‖ ≤ T)
    (hc : ∀ a u x y, ‖station (fun l => M l u) (terms a) x y‖ ≤ 2^k)
    (hk : (Fintype.card X : ℝ)^2 * U * R * V + T ≤ 2^k)
    (hr : ∀ a, (C a).rank + (((terms a).map fun t => if t.2.isEmpty then
        Fintype.card ((H × A) × I) - Fintype.card X else 0).sum +
      ((terms a).map fun t => (t.2.map fun l =>
        (i * B l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank).sum).sum) ≤ ρ) :
    let J := inclusion (assignedEquiv H A I).toEmbedding
    let c := fun a (j : Fin (Fintype.card A)) =>
      station (fun l => M l ((Fintype.equivFin A).symm j)) (terms a)
    ∃ (P : (Fin s × Bool) → Matrix (Fin (Fintype.card A) × (I × H)) (Fin ρ) ℂ)
      (Q : (Fin s × Bool) → Matrix (Fin ρ) (Fin (Fintype.card A) × (I × H)) ℂ),
      (∀ a x k, ‖P a x k‖ ≤ 1) ∧
      (∀ a k y, ‖Q a k y‖ ≤ (Fintype.card X : ℝ)^2 * U * R * V + T) ∧
      ∃ (c' : Fin s → Fin 2 → Fin (Fintype.card A) → Matrix H H GaussianInt[X])
        (P' : Fin s → Fin 2 → Matrix (Fin (Fintype.card A) × (I × H)) (Fin ρ) GaussianInt[X])
        (Q' : Fin s → Fin 2 → Matrix (Fin ρ) (Fin (Fintype.card A) × (I × H)) GaussianInt[X]),
      (∀ x : Entry s d,
        orbitSlice (fun a => station B (terms a) + C a) (fun w => word (reversedBits s w)) out input x =
        (physicalRow (out * p * J.transpose) x * (gaugeProduct (assignedComplex (physicalBits c)
          (physicalBits P) (physicalBits Q) (x.1 0)) s * physicalCol (J * (i * input)) x)) () ()) ∧
      ∀ w n, n < s →
        let Z := assignedComplex (physicalBits c) (physicalBits P) (physicalBits Q) w n
        let G := assignedStation c' P' Q' w n
        let W := G.map (gaussianEval gaussianPlus (b+b) 2)
        let E := (Fintype.card (Fin (Fintype.card A) × (I × H)) : ℝ) *
          (2^k + ρ * ((2:ℝ)^k * 2^k) + assignedDigitError ρ b k)
        ‖Z‖ ≤ E ∧ ‖W‖ ≤ E ∧
        (∀ u v, ‖Z u v - W u v‖ ≤ assignedDigitError ρ b k) ∧
        entryDegreeLE G ((b+k+1)+(b+k+1)) ∧
        ∀ u v, gaussianMass (G u v) ≤ assignedDigitMass ρ b k := by
  intro J c
  obtain ⟨P,Q,hP,hQ,he⟩ := assigned_compressed_factors i p hp B M terms C out input
    (fun w => word (reversedBits s w)) U V R T hi hq hb ht hr
  obtain ⟨c',P',Q',hw⟩ := assignedDigits (physicalBits c) (physicalBits P) (physicalBits Q)
    b k (fun _ _ _ _ _ => hc _ _ _ _)
    (fun _ _ _ _ => (hP _ _ _).trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
    (fun _ _ _ _ => (hQ _ _ _).trans hk)
  refine ⟨P,Q,hP,hQ,c',P',Q',?_,hw⟩
  intro x
  exact (congrFun he x).trans (physical_gauge c P Q _ _ x)

end Q484.Tensor
