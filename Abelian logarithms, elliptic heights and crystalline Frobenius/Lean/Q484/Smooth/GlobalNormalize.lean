import Q484.Compression.ExpandMatrix
import Q484.Compression.PhaseSub

namespace Q484.Smooth
open Q484.Compression Matrix MvPolynomial

variable {σ U ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype U] [DecidableEq U]

theorem global_normalize (full : Finset σ) (H : Matrix ↥full U ℂ)
    (B : Matrix σ σ ℂ)
    (hpf : ∀ i : ↥(fullᶜ), ∀ j : ↥full, B i.val j.val = 0)
    (hfp : ∀ i : ↥full, ∀ j : ↥(fullᶜ), B i.val j.val = 0) :
    B * expandMatrix full H =
      expandMatrix full ((B.submatrix (fun i : ↥full => i.val)
        (fun j : ↥full => j.val)) * H) *
      fromBlocks (B.submatrix (fun i : ↥(fullᶜ) => i.val)
        (fun j : ↥(fullᶜ) => j.val)) 0 0 (1 : Matrix U U ℂ) := by
  let e := splitCornerEquiv full
  let P := B.submatrix (fun i : ↥(fullᶜ) => i.val) (fun j : ↥(fullᶜ) => j.val)
  let F := B.submatrix (fun i : ↥full => i.val) (fun j : ↥full => j.val)
  let D := fromBlocks (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) ℂ) 0 0 H
  let D' := fromBlocks (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) ℂ) 0 0 (F * H)
  let Q := fromBlocks P 0 0 (1 : Matrix U U ℂ)
  have hs : B.submatrix e e = fromBlocks P 0 0 F := by
    ext (i | i) (j | j) : 1
    · rfl
    · exact hpf i j
    · exact hfp i j
    · rfl
  have he : B.submatrix e e * D = D' * Q := by
    rw [hs]
    simp [D, D', Q, Matrix.fromBlocks_multiply]
  ext i j : 1
  obtain ⟨x,rfl⟩ := e.surjective i
  calc
    _ = (B.submatrix e e * D) x j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      symm
      apply Fintype.sum_equiv e
      intro k
      change B (e x) (e k) * D k j =
        B (e x) (e k) * expandMatrix full H (splitCornerEquiv full k) j
      rw [expandMatrix_apply]
    _ = (D' * Q) x j := by rw [he]
    _ = _ := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold e
      rw [expandMatrix_apply]

theorem global_phase_normalize [DecidableEq ι] (S : Finset (Finset ι))
    (full : Finset ↥S) (H : Matrix ↥full U ℂ) (B : Matrix ↥S ↥S ℂ)
    (hpf : ∀ i : ↥(fullᶜ), ∀ j : ↥full, B i.val j.val = 0)
    (hfp : ∀ i : ↥full, ∀ j : ↥(fullᶜ), B i.val j.val = 0) (Δ : ι → ℂ) :
    aeval (linearFormSub (fromBlocks (B.submatrix (fun i : ↥(fullᶜ) => i.val)
      (fun j : ↥(fullᶜ) => j.val)) 0 0 (1 : Matrix U U ℂ)))
      (phase S (rowForm (expandMatrix full ((B.submatrix (fun i : ↥full => i.val)
        (fun j : ↥full => j.val)) * H))) Δ) =
      phase S (rowForm (B * expandMatrix full H)) Δ := by
  rw [global_normalize full H B hpf hfp]
  simp only [phase, map_sum, map_mul, aeval_C, rowForm_sub]
  rfl

end Q484.Smooth
