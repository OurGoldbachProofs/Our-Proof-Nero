import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.VectorExtension
noncomputable section

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {T S : Over (Spec (.of K))} (a b : T ⟶ E.total)
    (hab : a ≫ E.projection = b ≫ E.projection)

include hab in
theorem existsUnique_torsorDifference :
    ∃! v, E.kernel T v = Additive.ofMul a - Additive.ofMul b := by
  have hk : Additive.ofMul a - Additive.ofMul b ∈ (E.project T).ker := by
    rw [AddMonoidHom.mem_ker, map_sub]
    change Additive.ofMul (a ≫ E.projection) - Additive.ofMul (b ≫ E.projection) = 0
    rw [hab, sub_self]
  rw [E.project_kernel] at hk
  obtain ⟨v, hv⟩ := hk
  exact ⟨v, hv, fun w hw => E.faithful T (hw.trans hv.symm)⟩

/-- The vector translating the second lift into the first. -/
def torsorDifference : Fin E.degree → Γ(T.left, ⊤) :=
  (E.existsUnique_torsorDifference a b hab).exists.choose

theorem torsorDifference_spec :
    E.kernel T (E.torsorDifference a b hab) = Additive.ofMul a - Additive.ofMul b :=
  (E.existsUnique_torsorDifference a b hab).exists.choose_spec

theorem torsorDifference_unique (v : Fin E.degree → Γ(T.left, ⊤))
    (hv : E.kernel T v = Additive.ofMul a - Additive.ofMul b) :
    v = E.torsorDifference a b hab :=
  E.faithful T (hv.trans (E.torsorDifference_spec a b hab).symm)

theorem torsorDifference_natural (u : S ⟶ T) :
    E.torsorDifference (u ≫ a) (u ≫ b) (by rw [Category.assoc, Category.assoc, hab]) =
      fun i => u.left.appTop (E.torsorDifference a b hab i) := by
  apply E.faithful S
  rw [E.torsorDifference_spec, ← E.natural u (E.torsorDifference a b hab),
    E.torsorDifference_spec]
  exact (map_sub (restrictPoints E.total u) (Additive.ofMul a) (Additive.ofMul b)).symm

theorem torsorDifference_add (c : T ⟶ E.total) (hbc : b ≫ E.projection = c ≫ E.projection) :
    E.torsorDifference a b hab + E.torsorDifference b c hbc =
      E.torsorDifference a c (hab.trans hbc) := by
  apply E.faithful T
  rw [map_add, E.torsorDifference_spec, E.torsorDifference_spec,
    E.torsorDifference_spec, sub_add_sub_cancel]

end
end Q484.Geometry.VectorExtension
