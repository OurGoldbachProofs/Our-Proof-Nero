import Q484.Criterion.JetCoefficients

namespace Q484.Tensor
open MvPolynomial Q484.Criterion Q484.Readout Q484.Main NumberField
noncomputable section
variable {V I T F K : Type} [Fintype V] [DecidableEq V] [Field F] [CharZero F]
    [Field K] [CharZero K] {k : ℕ}

def jetStationDegree (k : ℕ) (a : V → ℤ) (f : MvPolynomial V ℚ) : ℕ :=
  Finset.univ.sup fun w : Fin k → Letter V =>
    (jetTensor k (fun i => (a i : ℚ)) (jetDirection V ℚ) f w).totalDegree

def jetStation (F : Type) [Field F] [CharZero F] (a : V → ℤ) (f : MvPolynomial V ℚ)
    (idx : I → I → Fin k → Letter V) : Matrix I I (MvPolynomial V F) :=
  Matrix.of fun i j => jetCoefficients F k a f (idx i j)

theorem jetStation_degree (σ : F →+* K) (a : V → ℤ) (f : MvPolynomial V ℚ)
    (idx : I → I → Fin k → Letter V) (i j : I) :
    (MvPolynomial.map σ (jetStation F a f idx i j)).totalDegree ≤ jetStationDegree k a f := by
  unfold jetStation jetCoefficients jetStationDegree
  simp only [Matrix.of_apply, map_map, totalDegree, support_map_of_injective _
    (σ.comp (algebraMap ℚ F)).injective]
  exact Finset.le_sup (f := fun w => (jetTensor k (fun l => (a l : ℚ))
    (jetDirection V ℚ) f w).totalDegree) (Finset.mem_univ (idx i j))

theorem jetStation_true (σ : F →+* K) (a : V → ℤ) (f : MvPolynomial V ℚ)
    (idx : I → I → Fin k → Letter V) (z : V → K) (hf : aeval z f = 0) :
    ((jetStation F a f idx).map (MvPolynomial.map σ)).map (eval z) =
      Matrix.of fun i j => pureCoordinates k (jetDirection V K) (idx i j) := by
  ext i j : 1
  exact congrFun (jetCoefficients_true σ.toRatAlgHom k a f z hf) (idx i j)

theorem jetStation_grid (σ : F →ₐ[ℚ] ℂ) (a : V → ℤ) (f : MvPolynomial V ℚ)
    (idx : I → I → Fin k → Letter V) {L : ℕ} (x : V → Fin L) :
    ((jetStation F a f idx).map (eval (fun i => gridNode F (x i)))).map σ =
      Matrix.of fun i j => aeval (gridPoint a (some x))
        (jetTensor k (fun l => (a l : ℚ)) (jetDirection V ℚ) f (idx i j)) := by
  have he : σ.comp (aeval (fun i => gridNode F (x i))) = aeval (gridPoint a (some x)) := by
    ext i
    simp [gridPoint, gridNode]
  ext i j : 1
  simp only [jetStation, Matrix.map_apply, Matrix.of_apply, jetCoefficients]
  rw [← eval₂_eq_eval_map, ← aeval_def]
  exact DFunLike.congr_fun he _

theorem jetStation_local [Fintype I] (σ : F →+* K) (a : V → ℤ) (f : MvPolynomial V ℚ)
    (idx : I → I → Fin k → Letter V) (z : V → K) (hf : aeval z f = 0)
    (corr lift : Matrix I I F) :
    ((jetStation F a f idx).map (MvPolynomial.map σ) *
        (corr.map σ).map C + (lift.map σ).map C).map (eval z) =
      (Matrix.of fun i j => pureCoordinates k (jetDirection V K) (idx i j)) *
        corr.map σ + lift.map σ := by
  rw [← jetStation_true σ a f idx z hf]
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum,
    map_mul, eval_C]

theorem jetStation_hdeg [NumberField F] (s : Finset (Ideal (𝓞 F)))
    (L : ↥s → Type) [∀ v, Field (L v)] [∀ v, CharZero (L v)] (σ : ∀ v, F →+* L v)
    (a : V → ℤ) (f : MvPolynomial V ℚ)
    (idx : Ideal (𝓞 F) → T → ℤ → I → I → Fin k → Letter V)
    (bound : T → ℤ) :
    ∀ v t z, |z| ≤ bound t → ∀ i j,
      (MvPolynomial.map (σ v) (jetStation F a f (idx v.val t z) i j)).totalDegree ≤
        jetStationDegree k a f :=
  fun v t z _ i j => jetStation_degree (σ v) a f (idx v.val t z) i j

end
end Q484.Tensor
