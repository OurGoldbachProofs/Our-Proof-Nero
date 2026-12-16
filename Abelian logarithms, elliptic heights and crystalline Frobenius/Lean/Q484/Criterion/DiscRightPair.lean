import Q484.Tensor.LocalPath
namespace Q484.Criterion
open Q484.Tensor MvPolynomial

theorem discRightPair {F K I V : Type} [Field F] [NormedField K] [Fintype I] [DecidableEq I]
    (σ : F →+* K) (x : V → K) (A : Matrix I I F) (P : Matrix I I (MvPolynomial V F))
    (corr : Matrix I I F) (he : P.map (eval₂Hom σ x) = A.map σ)
    {B δ : ℝ} (hd : 0 ≤ δ) (hb : ∀ i j, ‖σ ((A * corr) i j)‖ ≤ B) :
    ∀ i j, localPair B δ (σ ((A * corr) i j))
      (eval x (MvPolynomial.map σ ((P * corr.map (C (σ := V))) i j))) := by
  have hm : (P * corr.map C : Matrix I I (MvPolynomial V F)).map (eval₂Hom σ x) =
      (A * corr).map σ := by
    have hc : (corr.map (C : F →+* MvPolynomial V F)).map (eval₂Hom σ x) = corr.map σ := by
      ext i j
      change eval₂ σ x (C (corr i j)) = σ (corr i j)
      rw [eval₂_C]
    change (eval₂Hom σ x).mapMatrix (P * corr.map C) = σ.mapMatrix (A * corr)
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) he hc
  intro i j
  rw [← eval₂_eq_eval_map]
  have hh : eval₂ σ x ((P * corr.map (C (σ := V))) i j) = σ ((A * corr) i j) :=
    congrFun (congrFun hm i) j
  rw [hh]
  exact ⟨hb i j,hb i j,by simpa using hd⟩

end Q484.Criterion
