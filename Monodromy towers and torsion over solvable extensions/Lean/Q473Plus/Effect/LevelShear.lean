import Q473.Polar.Marking
import Q473Plus.Effect.Frame

namespace Q473Plus.Effect.Coleman
open Q473.Polar
variable {G Γ : Type*} [AddCommGroup G] {u P : ℕ}

theorem level_shear (s : PolarPrime P) (Z : G →+ G)
    (hN : ∀ x : G, (3:ℕ)^u • x = 0)
    (σ : Γ → G ≃+ G) (hg : ∀ γ x, σ γ (Z x) = Z (σ γ x)) :
    ∃ (r v : ℤ) (T : G × G ≃+ G × G), r * s.p + v * 3^u = 1 ∧
      (∀ x, T x = r • polarNum s.p s.a s.c Z x) ∧
      (∀ x, T.symm x = r • polarInvNum s.p s.a s.c Z x) ∧
      ∀ γ x, ((σ γ).prodCongr (σ γ)) (T x) = T (((σ γ).prodCongr (σ γ)) x) := by
  have hN' : ∀ x : G × G, (3:ℕ)^u • x = 0 := fun x => Prod.ext (hN x.1) (hN x.2)
  obtain ⟨r,v,T,hv,ht,hi⟩ := exists_polar_level_equiv_nat s.prime s.mod_four hN'
    (polarNum s.p s.a s.c Z) (polarInvNum s.p s.a s.c Z)
    (polarInvNum_num s.p s.a s.c Z) (polarNum_invNum s.p s.a s.c Z)
  refine ⟨r,v,T,hv,ht,hi,?_⟩
  intro γ x
  refine polar_level_equivariance _ _ _ r ht ?_ x
  intro y
  change (σ γ (polarMix s.a s.c (polarCore s.p Z y)).1,
    σ γ (polarMix s.a s.c (polarCore s.p Z y)).2) =
    polarMix s.a s.c (polarCore s.p Z (σ γ y.1,σ γ y.2))
  simp only [polarMix_apply, polarCore_apply, map_add, map_zsmul, map_nsmul, hg]

end Q473Plus.Effect.Coleman

