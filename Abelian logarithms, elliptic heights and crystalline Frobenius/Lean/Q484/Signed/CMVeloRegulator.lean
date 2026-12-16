import Q484.Signed.CMVeloForms
import Q484.Signed.CMVeloLattice

namespace Q484.Signed
open Q484.Rank Module
open scoped TensorProduct

variable {G H K ι : Type*} [AddCommGroup G] [AddCommGroup H] [Field K] [CharZero K]
  [Fintype ι] [DecidableEq ι]

theorem cm_velo_regulator (u : G →+ K) (v : H →+ K) (f : G →+ H)
    (h : G → K) (g : H → K) (l μ n : K)
    (pull : ∀ P, v (f P) = l*u P ∧ g (f P) = n*h P + l*μ*(u P)^2)
    (g0 : g 0 = 0) (gp : ∀ x y, g (x+y) + g (x-y) = 2*g x + 2*g y)
    (dual : H →+ G) (d : ℕ) (hd : 0 < d)
    (df : ∀ x, dual (f x) = d • x) (fd : ∀ y, f (dual y) = d • y)
    (P : ι → G) (Q : ι → H)
    (b : Basis ι ℚ (ℚ ⊗[ℤ] G)) (b' : Basis ι ℚ (ℚ ⊗[ℤ] H))
    (hb : ∀ i, b i = rationalTensor G (P i)) (hb' : ∀ i, b' i = rationalTensor H (Q i)) :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ c ci : K, l*μ + l^2*c = n*ci →
      (r : K)^2 * (Matrix.of (fun i j => cmVeloForm g v c (Q i) (Q j))).det =
        n ^ Fintype.card ι * (Matrix.of (fun i j => cmVeloForm h u ci (P i) (P j))).det := by
  obtain ⟨U,nu,e⟩ := cm_velo_points f dual d hd df fd P Q b b' hb hb'
  refine ⟨U.det,nu,?_⟩
  intro c ci line
  have eq := cm_velo_matrix (cmVeloBilinear g v c g0 gp) (f ∘ P) Q U e
  have det : (U.det : K) = (U.map (algebraMap ℚ K)).det := by
    change algebraMap ℚ K U.det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
  rw [det]
  refine iso_regulator _ _ _ _ ?_
  exact eq.symm.trans (cm_velo_forms u v f h g l μ n c ci pull line P)

end Q484.Signed
