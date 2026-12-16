import Q473Plus.Cad.GenericPoint

open Set

namespace Q473Plus.Cad

theorem dominant_fiber {R A K k X S : Type*} [CommRing R] [CommRing A]
    [Field K] [Field k] [Algebra R A] [Algebra R K] [Module.Flat R K]
    [TopologicalSpace S] (pt : X → S) (dense : DenseRange pt)
    (f : S → R →+* k) (g : X → A →+* k)
    (compatible : ∀ x r, g x (algebraMap R A r) = f (pt x) r)
    (closed : ∀ r, IsClosed {s | f s r = 0})
    (reduced : ∀ r, (∀ s, f s r = 0) → r = 0) :
    Nontrivial (TensorProduct R K A) := by
  have inj : Function.Injective (algebraMap R A) := by
    intro a b h
    apply sub_eq_zero.mp
    apply reduced
    intro s
    have hs : range pt ⊆ {s | f s (a - b) = 0} := by
      rintro _ ⟨x,rfl⟩
      change f (pt x) (a - b) = 0
      rw [← compatible, map_sub, h, sub_self, map_zero]
    exact closure_minimal hs (closed _) (dense s)
  exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    (R := R) (A := K) (B := A) inj

end Q473Plus.Cad
