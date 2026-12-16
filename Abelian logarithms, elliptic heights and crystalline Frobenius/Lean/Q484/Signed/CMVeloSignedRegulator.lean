import Q484.Signed.CMVeloRegulator
import Q484.Signed.CMVeloSlope

namespace Q484.Signed
open Q484.Rank Module
open scoped TensorProduct

variable {G H K ι : Type*} [AddCommGroup G] [AddCommGroup H] [Field K] [CharZero K]
  [Fintype ι] [DecidableEq ι]

theorem cm_velo_signed_regulator (u : G →+ K) (v : H →+ K) (f : G →+ H)
    (h : G → K) (g : H → K) (l μ n : K)
    (pull : ∀ P, v (f P) = l*u P ∧ g (f P) = n*h P + l*μ*(u P)^2)
    (gp : ∀ x y, g (x+y) + g (x-y) = 2*g x + 2*g y)
    (dual : H →+ G) (d : ℕ) (hd : 0 < d)
    (df : ∀ x, dual (f x) = d • x) (fd : ∀ y, f (dual y) = d • y)
    (P : ι → G) (Q : ι → H)
    (b : Basis ι ℚ (ℚ ⊗[ℤ] G)) (b' : Basis ι ℚ (ℚ ⊗[ℤ] H))
    (hb : ∀ i, b i = rationalTensor G (P i)) (hb' : ∀ i, b' i = rationalTensor H (Q i))
    {A B C D Ai Bi Ci Di ν : K} (hc : l * ν = n) (hB : B ≠ 0) (hBi : Bi ≠ 0)
    (hf : !![l, μ; 0, ν] * !![A, C; B, D] = !![Ai, Ci; Bi, Di] * !![l, μ; 0, ν]) :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ a b : K,
      (r : K)^2 * (Matrix.of (fun i j => cmVeloForm g v (signedSlope A B a b) (Q i) (Q j))).det =
        n ^ Fintype.card ι *
          (Matrix.of (fun i j => cmVeloForm h u (signedSlope Ai Bi a b) (P i) (P j))).det := by
  have g0 : g 0 = 0 := by
    have eq := gp 0 0
    rw [zero_add,sub_zero] at eq
    linear_combination -eq / 2
  obtain ⟨r,nr,eq⟩ := cm_velo_regulator u v f h g l μ n pull g0 gp dual d hd df fd P Q b b' hb hb'
  exact ⟨r,nr,fun a b => eq _ _ (cm_velo_slope hc hB hBi hf a b)⟩
end Q484.Signed
