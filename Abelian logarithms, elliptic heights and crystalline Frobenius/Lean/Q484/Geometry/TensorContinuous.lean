import Mathlib

namespace Q484.Geometry
open scoped TensorProduct

variable {X K L R S : Type*} [TopologicalSpace X] [Field K] [NormedField L]
  [Algebra K L] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem continuousAt_tensor_lift (x : X) (f : X → R →ₐ[K] L) (g : X → S →ₐ[K] L)
    (hf : ∀ r, ContinuousAt (fun y => f y r) x)
    (hg : ∀ s, ContinuousAt (fun y => g y s) x) (z : R ⊗[K] S) :
    ContinuousAt (fun y => Algebra.TensorProduct.lift (f y) (g y)
      (fun _ _ => Commute.all _ _) z) x := by
  induction z using TensorProduct.inductionOn with
  | tmul r s =>
    simp only [Algebra.TensorProduct.lift_tmul]
    exact (hf r).mul (hg s)
  | add u v hu hv =>
    simp only [map_add]
    exact hu.add hv

end Q484.Geometry
