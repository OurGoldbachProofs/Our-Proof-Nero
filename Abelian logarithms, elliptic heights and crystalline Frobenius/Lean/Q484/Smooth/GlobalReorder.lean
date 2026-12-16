import Q484.Spectral.ReindexGauge

namespace Q484.Smooth
open Matrix
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq W]

theorem globalReorder (e : W ≃ Y) (C : Matrix X Y ℂ) (R : Matrix Y X ℂ)
    (hC : C * R = 1) (hR : R * C = 1) (T : Matrix Y Y ℂ) (B : Matrix W W ℂ)
    (h : T.submatrix e e = B) :
    C.submatrix id e * R.submatrix e id = 1 ∧
    R.submatrix e id * C.submatrix id e = 1 ∧
    C.submatrix id e * B * R.submatrix e id = C * T * R := by
  refine ⟨(Spectral.gaugeSubmatrixMul id e id C R).symm.trans hC, ?_, ?_⟩
  · have hh := Spectral.gaugeSubmatrixMul e (Equiv.refl X) e R C
    rw [hR] at hh
    change (1 : Matrix Y Y ℂ).submatrix e e = R.submatrix e id * C.submatrix id e at hh
    rw [← hh]
    ext i j : 1
    simp [Matrix.one_apply]
  · rw [← h, ← Spectral.gaugeSubmatrixMul id e e C T,
      ← Spectral.gaugeSubmatrixMul id e id (C * T) R]
    rfl

end Q484.Smooth
