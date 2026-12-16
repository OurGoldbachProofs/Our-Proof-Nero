import Q484.AddFibre.Quotient
import Q484.AddFibre.Generators
import Q484.AddFibre.Zero

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.AddFibre
noncomputable section

attribute [local instance] sectionAlgebra
variable {K I : Type} [Field K] {T U : Over (Spec (.of K))}
    (y : T ⟶ U) (e : fieldSource K ⟶ U) (g : I → Γ(U.left, ⊤))

def fibreIdeal : Ideal Γ(T.left, ⊤) :=
  Ideal.span (Set.range fun k => y.left.appTop (g k) -
    algebraMap K Γ(T.left, ⊤) ((Scheme.ΓSpecIso (.of K)).hom (e.left.appTop (g k))))

set_option backward.isDefEq.respectTransparency false in
theorem fibreIdeal_le_ker [IsAffine U.left]
    (hg : Function.Surjective (MvPolynomial.aeval (R := K) g))
    {Q : Over (Spec (.of K))} (q : Q ⟶ T) :
    fibreIdeal y e g ≤ RingHom.ker q.left.appTop.hom ↔ q ≫ y = zeroMap Q ≫ e := by
  rw [fibreIdeal, Ideal.span_le, Set.range_subset_iff]
  have hc (k : I) : (zeroMap Q ≫ e).left.appTop (g k) =
      algebraMap K Γ(Q.left, ⊤) ((Scheme.ΓSpecIso (.of K)).hom (e.left.appTop (g k))) := by
    have hh := zero_fibre_section (y := 𝟙 U) (e := e) (zeroMap Q ≫ e) (Category.comp_id _) (g k)
    change (zeroMap Q ≫ e).left.appTop (Scheme.Hom.appTop (𝟙 U.left) (g k)) = _ at hh
    rw [Scheme.Hom.id_appTop] at hh
    exact hh
  have hev (k : I) : y.left.appTop (g k) -
      algebraMap K Γ(T.left, ⊤) ((Scheme.ΓSpecIso (.of K)).hom (e.left.appTop (g k))) ∈
        RingHom.ker q.left.appTop.hom ↔
      (q ≫ y).left.appTop (g k) = (zeroMap Q ≫ e).left.appTop (g k) := by
    rw [RingHom.mem_ker, hc]
    change topPull q (_ - _) = 0 ↔ (q.left ≫ y.left).appTop (g k) = _
    rw [map_sub, AlgHom.commutes, sub_eq_zero, Scheme.Hom.comp_appTop]
    rfl
  constructor
  · intro h
    exact hom_ext_generators g hg _ _ (fun k => (hev k).mp (h k))
  · intro h k
    exact (hev k).mpr (by rw [h])

theorem fibreIdeal_mem_iff [IsAffine T.left] [IsAffine U.left]
    (hg : Function.Surjective (MvPolynomial.aeval (R := K) g))
    (s : Γ(T.left, ⊤)) :
    s ∈ fibreIdeal y e g ↔ ∀ (Q : Over (Spec (.of K))) (q : Q ⟶ T),
      q ≫ y = zeroMap Q ≫ e → q.left.appTop s = 0 := by
  constructor
  · intro hs Q q hq
    exact (fibreIdeal_le_ker y e g hg q).mpr hq hs
  · intro h
    apply (quotientMap_zero_iff T (fibreIdeal y e g) s).mp
    apply h
    apply (fibreIdeal_le_ker y e g hg _).mp
    intro a ha
    exact (quotientMap_zero_iff T (fibreIdeal y e g) a).mpr ha

end
end Q484.AddFibre

