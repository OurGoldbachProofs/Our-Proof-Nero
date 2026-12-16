import Q484.MovingCompare.OrbitRegisterCard
import Q484.MovingCompare.OrbitBoxStage
import Q484.Scales.CoordinateRank
namespace Q484.Upper
open Q484.MovingCompare Q484.Smooth Q484.Scales Q484.Quant Q484.Tensor Q484.Spectral
open scoped Classical

theorem liftCorrectionRank {K Y : Type} [Field K] [Fintype Y]
    (T : Matrix Y Y K) (x y : ℝ) {d₁ d₂ : DecidableEq Y}
    (h : letI : DecidableEq Y := d₁; ((1-T).rank : ℝ)*x ≤ y) :
    letI : DecidableEq Y := d₂
    ((1-T).rank : ℝ)*x ≤ y := by
  obtain rfl := Subsingleton.elim d₁ d₂
  exact h

theorem liftOrbitLetters {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K] (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) {m s : ℕ} (H N b₀ u : ℕ) (x R budget prec height : ℝ) {Y Ξ : Type} [Fintype Y] (Z' : Ξ → Matrix Y Y K) (c : Matrix Y Y K) (ds : Fin (m*s) × Bool → ℤ → List Ξ)
      {d₁ d₂ : DecidableEq Y}
      (hh : letI : DecidableEq Y := d₁
            let rank := coordinateRank H m N s x ((Fintype.card Y : ℝ)/R^10)
            ∃ cap : ℕ, ∃ v : OrbitLetters τ g x (fun a => Z' a * c) ds,
              0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
              0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
              v.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
              (∀ t z, ((ds t z).map fun a => (v.error a).rank).sum ≤ cap ∧
                (if (ds t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card Y else 0) +
                ((ds t z).map v.cost).sum ≤ cap) ∧
              LetterVolume (m*s) b₀ u (Fintype.card v.A) (Fintype.card v.I)
                (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap))) :
      letI : DecidableEq Y := d₂
      let rank := coordinateRank H m N s x ((Fintype.card Y : ℝ)/R^10)
      ∃ cap : ℕ, ∃ v : OrbitLetters τ g x (fun a => Z' a * c) ds,
        0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
        0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
        v.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
        (∀ t z, ((ds t z).map fun a => (v.error a).rank).sum ≤ cap ∧
          (if (ds t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card Y else 0) +
          ((ds t z).map v.cost).sum ≤ cap) ∧
        LetterVolume (m*s) b₀ u (Fintype.card v.A) (Fintype.card v.I)
          (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by
    obtain rfl := Subsingleton.elim d₁ d₂
    exact hh

end Q484.Upper

