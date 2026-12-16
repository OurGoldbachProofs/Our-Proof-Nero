import Q484.Crystal.TraceClosedRestriction
import Q484.Crystal.TraceKernelLocal
import Q484.Crystal.TraceAwayCotangent

open AlgebraicGeometry CategoryTheory MvPolynomial
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2300000

theorem trace_closed_cotangent {k D : Type u} [Field k] [CommRing D]
    [Algebra k D] [Module.Finite k D] {X : Scheme.{u}} (b : X ⟶ Spec (.of k))
    (E : WeierstrassCurve.Affine k)
    (ι : Spec (.of D) ⟶ X) [IsClosedImmersion ι]
    (j : Spec (.of (pdInfinityRing E)) ⟶ X) [IsOpenImmersion j]
    (hι : ι ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k D)))
    (hj : j ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (pdInfinityRing E))))
    (η : D →ₐ[k] k) (o : pdInfinityRing E →ₐ[k] k)
    (ox : o (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X) = 0)
    (oz : o (AdjoinRoot.root (pdInfinityPolynomial E)) = 0)
    (unit : Spec.map (CommRingCat.ofHom η.toRingHom) ≫ ι =
      Spec.map (CommRingCat.ofHom o.toRingHom) ≫ j)
    (F : MvPolynomial Bool k) (h0 : eval (fun _ => 0) F = 0)
    (hd : eval (fun _ => 0) (pderiv false F) ≠ 0)
    (hf : ∀ (A : Type u) [CommRing A] [Algebra k A] (φ : pdInfinityRing E →ₐ[k] A)
      (g : Spec (.of A) ⟶ Spec (.of D)), Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = g ≫ ι →
      aeval (fun i : Bool => if i then φ (AdjoinRoot.root (pdInfinityPolynomial E))
        else φ (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X)) F = 0) :
    RingHom.ker η = (RingHom.ker η)^2 := by
  obtain ⟨s,hs,φ,origin,ho,orig,square⟩ := trace_kernel_local b ι j hι hj η o unit
  have surj : Function.Surjective φ := by
    have p := trace_closed_restriction k ι j s _ square
    rw [Spec.preimage_map] at p
    exact p
  exact trace_away_cotangent η s hs (Localization.Away s) E φ surj origin ho
    ((orig _).trans ox) ((orig _).trans oz) F h0 hd (hf _ φ _ square)

end Q484.Crystal
