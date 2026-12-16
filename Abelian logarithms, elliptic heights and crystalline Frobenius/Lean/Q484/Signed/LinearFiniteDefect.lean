import Q484.Signed.ShaFinite

namespace Q484.Signed
open scoped TensorProduct

/-- The rationalized kernel injects into the source, and the rationalized
cokernel is still a quotient of the target. Both therefore vanish. -/
theorem linearFiniteDefect (p : ℕ) [Fact p.Prime] {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Module ℤ_[p] A] [Module ℤ_[p] B]
    [Module.Finite ℤ_[p] A] [Module.Finite ℤ_[p] B]
    (f : A →ₗ[ℤ_[p]] B) (hf : Function.Bijective (f.baseChange ℚ_[p])) :
    Finite (LinearMap.ker f) ∧ Finite (B ⧸ LinearMap.range f) := by
  constructor
  · let i := (LinearMap.ker f).subtype
    have hi : Function.Injective (i.baseChange ℚ_[p]) :=
      Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective
    have hz : f.comp i = 0 := by
      ext x
      exact x.property
    have he : (f.baseChange ℚ_[p]).comp (i.baseChange ℚ_[p]) = 0 := by
      rw [← LinearMap.baseChange_comp, hz, LinearMap.baseChange_zero]
    let _ : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] (LinearMap.ker f)) :=
      ⟨fun x y => (hf.1.comp hi) (by
        change ((f.baseChange ℚ_[p]).comp (i.baseChange ℚ_[p])) x =
          ((f.baseChange ℚ_[p]).comp (i.baseChange ℚ_[p])) y
        rw [he]
        rfl)⟩
    exact shaFiniteOfRationalization (p := p) (Module.finrank_zero_of_subsingleton)
  · let q := (LinearMap.range f).mkQ
    have hq : Function.Surjective (q.baseChange ℚ_[p]) :=
      LinearMap.baseChange_surjective ℚ_[p] (LinearMap.range f).mkQ_surjective
    have hz : q.comp f = 0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    have he : (q.baseChange ℚ_[p]).comp (f.baseChange ℚ_[p]) = 0 := by
      rw [← LinearMap.baseChange_comp, hz, LinearMap.baseChange_zero]
    have hs : Function.Surjective
        ((q.baseChange ℚ_[p]).comp (f.baseChange ℚ_[p])) := hq.comp hf.2
    rw [he] at hs
    let _ : Subsingleton (ℚ_[p] ⊗[ℤ_[p]] (B ⧸ LinearMap.range f)) := by
      constructor
      intro x y
      obtain ⟨a, rfl⟩ := hs x
      obtain ⟨b, rfl⟩ := hs y
      rfl
    exact shaFiniteOfRationalization (p := p) (Module.finrank_zero_of_subsingleton)

end Q484.Signed
