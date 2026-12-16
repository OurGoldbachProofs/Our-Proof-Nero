import Mathlib

namespace Q484.Signed
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]

theorem finiteTensorZero {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (hm : Finite M) (x : ℚ_[p] ⊗[ℤ_[p]] M) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul a m =>
    have hn : (Nat.card M : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    apply (smul_right_injective _ hn)
    dsimp only
    rw [smul_zero, Nat.cast_smul_eq_nsmul]
    have he := congrArg (TensorProduct.mk ℤ_[p] ℚ_[p] M a)
      (show Nat.card M • m = 0 from card_nsmul_eq_zero')
    rw [map_nsmul, map_zero] at he
    exact he

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ_[p] A] [Module ℤ_[p] B]
    (f : A →ₗ[ℤ_[p]] B) (hk : Finite (LinearMap.ker f))
    (hc : Finite (B ⧸ LinearMap.range f))

include hk hc in
theorem pseudoIsoBijective : Function.Bijective (f.baseChange ℚ_[p]) := by
  constructor
  · have hi : Function.Exact (LinearMap.ker f).subtype f := by
      intro x
      exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
    have he : Function.Exact ((LinearMap.ker f).subtype.baseChange ℚ_[p])
        (f.baseChange ℚ_[p]) := Module.Flat.lTensor_exact (M := ℚ_[p]) hi
    intro x y h
    obtain ⟨z, hz⟩ := (he (x - y)).mp (by rw [map_sub, h, sub_self])
    rw [finiteTensorZero p hk z, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · have hq : Function.Exact f (LinearMap.range f).mkQ := by
      intro y
      exact Submodule.Quotient.mk_eq_zero _
    have he : Function.Exact (f.baseChange ℚ_[p])
        ((LinearMap.range f).mkQ.baseChange ℚ_[p]) :=
      Module.Flat.lTensor_exact (M := ℚ_[p]) hq
    intro y
    exact (he y).mp (finiteTensorZero p hc _)

noncomputable def pseudoIsoEquiv (hk' : Finite (LinearMap.ker f))
    (hc' : Finite (B ⧸ LinearMap.range f)) :
    (ℚ_[p] ⊗[ℤ_[p]] A) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] B) :=
  LinearEquiv.ofBijective _ (pseudoIsoBijective p f hk' hc')

theorem pseudoIsoIntertwine (E : A →ₗ[ℤ_[p]] A) (F : B →ₗ[ℤ_[p]] B)
    (h : f.comp E = F.comp f) (x : ℚ_[p] ⊗[ℤ_[p]] A) :
    pseudoIsoEquiv p f hk hc (E.baseChange ℚ_[p] x) =
      F.baseChange ℚ_[p] (pseudoIsoEquiv p f hk hc x) := by
  change ((f.baseChange ℚ_[p]).comp (E.baseChange ℚ_[p])) x =
    ((F.baseChange ℚ_[p]).comp (f.baseChange ℚ_[p])) x
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, h]

end Q484.Signed
