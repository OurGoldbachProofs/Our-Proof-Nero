import Q484.Smooth.GlobalBlocks

namespace Q484.Smooth
open Matrix
variable {Λ Λ' X Y K : Type*} [Field K] [DecidableEq Λ] [DecidableEq Λ']

theorem globalBlocks_relabel (e : Λ ≃ Λ') (A : Λ → Matrix X X K)
    (A' : Λ' → Matrix X X K) (h : ∀ l, A l = A' (e l)) :
    globalBlocks A = (globalBlocks A').submatrix (e.prodCongr (Equiv.refl X))
      (e.prodCongr (Equiv.refl X)) := by
  ext ⟨l,i⟩ ⟨k,j⟩ : 1
  simp [globalBlocks, Matrix.blockDiagonal_apply, h]

variable [Fintype Λ] [Fintype Λ'] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem globalReindex (e : Λ ≃ Λ') (A : Λ → Matrix X X K)
    (A' : Λ' → Matrix X X K) (h : ∀ l, A l = A' (e l))
    (τ : K →+* ℂ) (C : Matrix (Λ' × X) Y ℂ) (D : Matrix Y (Λ' × X) ℂ)
    (hC : C * D = 1) (hD : D * C = 1) (W : Matrix Y Y ℂ) :
    let f := e.prodCongr (Equiv.refl X)
    let P := C.submatrix f id
    let Q := D.submatrix id f
    P * Q = 1 ∧ Q * P = 1 ∧
      ((globalBlocks A).map τ - P * W * Q).rank =
        ((globalBlocks A').map τ - C * W * D).rank := by
  intro f P Q
  unfold P Q
  refine ⟨?_, ?_, ?_⟩
  · have hh := Spectral.gaugeSubmatrixMul f (Equiv.refl Y) f C D
    rw [hC] at hh
    change (1 : Matrix (Λ' × X) (Λ' × X) ℂ).submatrix f f =
      C.submatrix f id * D.submatrix id f at hh
    rw [← hh]
    ext i j : 1
    simp [Matrix.one_apply]
  · exact (Spectral.gaugeSubmatrixMul id f id D C).symm.trans hD
  · rw [← Spectral.gaugeRank_reindex f ((globalBlocks A').map τ - C * W * D)]
    have hm : (C * W * D).submatrix f f = C.submatrix f id * W * D.submatrix id f := by
      rw [Spectral.gaugeSubmatrixMul f (Equiv.refl Y) f,
        Spectral.gaugeSubmatrixMul f (Equiv.refl Y) (Equiv.refl Y)]
      rfl
    rw [globalBlocks_relabel e A A' h, ← hm]
    rfl

end Q484.Smooth
