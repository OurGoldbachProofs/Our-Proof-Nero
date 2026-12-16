import Q484.SignedFull.RationalTripleIsogeny
namespace Q484.Signed
open Q484.Rank Module Matrix
open scoped TensorProduct
variable {G H K ι : Type} [AddCommGroup G] [AddCommGroup H] [Field K] [CharZero K]
  [Fintype ι] [DecidableEq ι]

theorem rational_isogeny_subspace (u : G →+ K) (v : H →+ K) (f : G →+ H)
    (h : G → K) (g : H → K) (l μ n : K) (hn : n ≠ 0)
    (pull : ∀ P, v (f P) = l*u P ∧ g (f P) = n*h P + l*μ*(u P)^2)
    (gp : ∀ x y, g (x+y) + g (x-y) = 2*g x + 2*g y)
    (inj : Function.Injective (f.toIntLinearMap.baseChange ℚ))
    (P : ι → G) (Q : ι → H)
    {U : Submodule ℚ (ℚ ⊗[ℤ] G)}
    (b : Basis ι ℚ U) (b' : Basis ι ℚ (U.map (f.toIntLinearMap.baseChange ℚ)))
    (hb : ∀ i, (b i).val = rationalTensor G (P i))
    (hb' : ∀ i, (b' i).val = rationalTensor H (Q i))
    {A B C D Ai Bi Ci Di ν : K} (hc : l * ν = n) (hB : B ≠ 0) (hBi : Bi ≠ 0)
    (hf : !![l, μ; 0, ν] * !![A, C; B, D] = !![Ai, Ci; Bi, Di] * !![l, μ; 0, ν])
    (p : ℕ) (a : ℤ) (s : Bool) :
    (Matrix.of (fun i j => cmVeloForm g v (rationalSignedSlope p a A B s) (Q i) (Q j))).det = 0 ↔
      (Matrix.of (fun i j => cmVeloForm h u (rationalSignedSlope p a Ai Bi s) (P i) (P j))).det = 0 := by
  obtain ⟨R,S,e,_,change⟩ := regulator_basis_change b'
    (b.map (U.equivMapOfInjective (f.toIntLinearMap.baseChange ℚ) inj))
  have nr : R.det ≠ 0 := by
    have he := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_one] at he
    exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)
  have matrix (j : ι) : rationalTensor H (f (P j)) = ∑ i, R i j • rationalTensor H (Q i) := by
    have eq := congrArg (U.map (f.toIntLinearMap.baseChange ℚ)).subtype (change j)
    rw [Basis.map_apply,map_sum] at eq
    change (f.toIntLinearMap.baseChange ℚ) (b j).val = _ at eq
    simp only [hb, map_smul, Submodule.subtype_apply,hb'] at eq
    exact eq
  have g0 : g 0 = 0 := by
    have eq := gp 0 0
    rw [zero_add,sub_zero] at eq
    linear_combination -eq / 2
  have line : l*μ + l^2*rationalSignedSlope p a A B s = n*rationalSignedSlope p a Ai Bi s := by
    cases s
    · exact (cm_velo_slopes hc hB hBi hf (p : K) (a : K)).1
    · exact (cm_velo_slopes hc hB hBi hf (p : K) (a : K)).2
  refine rational_isogeny_det n hn _ _ R.det nr ?_
  have det : (R.det : K) = (R.map (algebraMap ℚ K)).det := by
    change algebraMap ℚ K R.det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
  rw [det]
  refine iso_regulator _ _ _ _ ?_
  exact (cm_velo_matrix (cmVeloBilinear g v (rationalSignedSlope p a A B s) g0 gp)
    (f ∘ P) Q R matrix).symm.trans (cm_velo_forms u v f h g l μ n _ _ pull line P)
end Q484.Signed
