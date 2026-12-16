import Q484.Crystal.GraphExtension

namespace Q484.Crystal
open Filter

variable {O S : Type*} [Ring O] [Ring S]

theorem cm_action_lift {M : Type*} [AddCommGroup M]
    (r : O →+* S) (act : O →+* AddMonoid.End M) (hinj : Function.Injective act)
    (G : AddMonoid.End M) (b c : ℤ)
    (rel : G^2 + (b : AddMonoid.End M) * G + (c : AddMonoid.End M) = 0)
    (hg : G ∈ Set.range act) :
    ∃ y : S, y^2 + (b : S) * y + (c : S) = 0 := by
  obtain ⟨u,rfl⟩ := hg
  have hu : u^2 + (b : O) * u + (c : O) = 0 := by
    apply hinj
    simpa only [map_add, map_pow, map_mul, map_intCast, map_zero] using rel
  refine ⟨r u, ?_⟩
  simpa only [map_add, map_pow, map_mul, map_intCast, map_zero] using congrArg r hu

theorem cm_graph_lift {k : Type*} [Field k] [DecidableEq k]
    (E : WeierstrassCurve.Affine k) [E.IsElliptic]
    (r : O →+* S) (act : O →+* AddMonoid.End E.Point) (hinj : Function.Injective act)
    (realize : ∀ (P Q : Bool → MvPolynomial Bool k) (G : AddMonoid.End E.Point),
      (∀ᶠ x in cofinite, onGraph E P Q x (G x)) → G ∈ Set.range act)
    (P Q : Bool → MvPolynomial Bool k) (G : AddMonoid.End E.Point)
    (good : ∀ᶠ x in cofinite, onGraph E P Q x (G x)) (b c : ℤ)
    (rel : G^2 + (b : AddMonoid.End _) * G + (c : AddMonoid.End _) = 0) :
    ∃ y : S, y^2 + (b : S) * y + (c : S) = 0 :=
  cm_action_lift r act hinj G b c rel (realize P Q G good)

end Q484.Crystal
