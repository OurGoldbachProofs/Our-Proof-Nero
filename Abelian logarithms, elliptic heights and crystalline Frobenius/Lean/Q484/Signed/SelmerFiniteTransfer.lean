import Mathlib

namespace Q484.Signed

variable {R X X₀ X' T : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup X₀] [Module R X₀]
    [AddCommGroup X'] [Module R X'] [AddCommGroup T] [Module R T]

theorem selmerFiniteOfKerRange (f : X →ₗ[R] X₀)
    [Module.Finite R (LinearMap.ker f)] [Module.Finite R (LinearMap.range f)] :
    Module.Finite R X := by
  have he : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := by
    intro x
    constructor
    · intro h
      exact ⟨⟨x,LinearMap.mem_ker.mpr (congrArg Subtype.val h)⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (LinearMap.mem_ker.mp y.property)
  refine Module.Finite.of_exact he ?_
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

/-- Both signed modules surject onto the same strict dual. A finite
presentation of the kernel is unnecessary: a finite set of generators suffices. -/
theorem selmerFiniteTransfer_exact (f : X →ₗ[R] X₀) (g : X' →ₗ[R] X₀)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (q : T →ₗ[R] X) (hq : Function.Exact q f)
    [Module.Finite R X'] [Module.Finite R T] : Module.Finite R X := by
  haveI : Module.Finite R X₀ := Module.Finite.of_surjective g hg
  exact Module.Finite.of_exact hq hf

theorem selmerFiniteTransfer (f : X →ₗ[R] X₀) (g : X' →ₗ[R] X₀)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (q : R →ₗ[R] LinearMap.ker f) (hq : Function.Surjective q)
    [Module.Finite R X'] : Module.Finite R X := by
  haveI : Module.Finite R (LinearMap.ker f) := Module.Finite.of_surjective q hq
  refine selmerFiniteTransfer_exact f g hf hg (LinearMap.ker f).subtype ?_
  intro x
  constructor
  · intro h
    exact ⟨⟨x,LinearMap.mem_ker.mpr h⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact LinearMap.mem_ker.mp y.property

end Q484.Signed
