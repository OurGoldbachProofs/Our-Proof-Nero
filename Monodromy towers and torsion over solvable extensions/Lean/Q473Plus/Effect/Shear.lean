import Q473Plus.Effect.MarkedMatch
import Q473Plus.Effect.Frame

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
variable {i P : ℕ} {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℚ V] [AddCommGroup X]

theorem energy_scale (n : ℕ) (x : Fin 4 → V) :
    energy (n • x) = (n : ℝ)^2 * energy x := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, norm_smul, mul_pow, ← Rat.norm_cast_real]
  simp

theorem polar_scale (n : ℕ) (x y : Fin 4 → V) :
    polarForm (n • x) (n • y) = (n : ℝ)^2 * polarForm x y := by
  unfold polarForm
  rw [← smul_add, energy_scale, energy_scale, energy_scale]
  ring

def shear (s : PolarPrime P) : FourLattice i ≃+ FourLattice i where
  toFun := polarMix s.a s.c
  invFun := polarUnmix s.a s.c
  left_inv := polarUnmix_mix s.a s.c
  right_inv := polarMix_unmix s.a s.c
  map_add' := map_add _

theorem pairing_shear (b : Basis (Fin (4*i)) ℤ (FourLattice i))
    (G : Matrix (Fin (4*i)) (Fin (4*i)) ℝ) (s : PolarPrime P) (x y : FourLattice i) :
    pairing (b.map (shear s).symm.toIntLinearEquiv) G x y =
      pairing b G (shear s x) (shear s y) := by
  simp only [pairing, Basis.map_repr]
  rfl

theorem shear_natural (β : (Fin (2*i) → ℤ) →+ X) (s : PolarPrime P) (x : FourLattice i) :
    (β.prodMap β) (shear s x) = polarMix s.a s.c (β x.1, β x.2) := by
  change (β (polarMix s.a s.c x).1, β (polarMix s.a s.c x).2) = _
  simp only [polarMix_apply, map_add, map_zsmul]

end Q473Plus.Effect.Coleman

