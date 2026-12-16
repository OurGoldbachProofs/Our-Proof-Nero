import Q484.JointCrystal.CurveModelWord
import Q484.Quant.Galois

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.Upper Q484.Quant MvPolynomial
noncomputable section

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [IsScalarTower ℚ F K] {ι X : Type}

/-- Numerator and denominator are both defined over the ground field. -/
def curveModelLetters (num den : X → X → MvPolynomial ι F) (v : ι → K) : Matrix X X K :=
  Matrix.of fun i j => aeval v (num i j) / aeval v (den i j)

theorem curveModelLetters_orbit (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (num den : X → X → MvPolynomial ι F) (v w : ι → K) (hw : ∀ i, g (v i) = w i) :
    (curveModelLetters num den v).map (orbitEmbedding τ g) =
      (curveModelLetters num den w).map τ := by
  have eq : g.toAlgHom.comp (aeval v) = (aeval w : MvPolynomial ι F →ₐ[F] K) := by
    ext i
    simp [hw]
  have he (p : MvPolynomial ι F) : g (aeval v p) = aeval w p := DFunLike.congr_fun eq p
  ext i j
  change τ (g (aeval v (num i j) / aeval v (den i j))) =
    τ (aeval w (num i j) / aeval w (den i j))
  rw [map_div₀, he, he]

variable {I A D Y : Type} [LinearOrder I] [AddCommGroup A] [AddCommGroup D]
  [AddCommGroup Y] [DistribMulAction (K ≃ₐ[F] K) A] [DistribMulAction (K ≃ₐ[F] K) D]
  [DistribMulAction (K ≃ₐ[F] K) Y] (N : ℕ) [NeZero N]
  (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : K ≃ₐ[F] K, g • P = P)
  (b : killedBy N Y ≃+ TorsionCoords I N)
  (β₀ : killedBy N D ≃+ (ZMod N × ZMod N))
  (β : killedBy N A ≃+ (ZMod N × ZMod N))

theorem curveModelLetters_column (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (num den : X → X → MvPolynomial ι F)
    (value : ι → CurveModelPoints N P D A → K)
    (equivariance : ∀ i y, g (value i y) = value i (curveModelTranslate N P fixed g y))
    (x : ι → Col I (PairIndex I) → ZMod N) :
    let C := curveModelDecode N P Q hQ b β₀ β
    let action := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    (curveModelLetters num den (fun i => value i (C (x i)))).map (orbitEmbedding τ g) =
      (curveModelLetters num den (fun i => value i (C (action g (x i))))).map τ := by
  intro C action
  apply curveModelLetters_orbit
  intro i
  exact (equivariance i (C (x i))).trans
    (congrArg (value i) (curveModelDecode_act N P Q hQ fixed b β₀ β g (x i)).symm)

end
end Q484.JointCrystal
