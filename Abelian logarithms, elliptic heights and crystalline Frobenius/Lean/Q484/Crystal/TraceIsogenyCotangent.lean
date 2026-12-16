import Q484.Crystal.TraceClosedCotangent
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2300000

theorem trace_isogeny_cotangent {k D : Type u} [Field k] [CommRing D]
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
    (δ : X ⟶ X)
    (kernel : ι ≫ δ = ι ≫ b ≫ Spec.map (CommRingCat.ofHom o.toRingHom) ≫ j)
    (G : MvPolynomial Bool k)
    (formula : ∀ (A : Type u) [CommRing A] [Algebra k A] (φ ψ : pdInfinityRing E →ₐ[k] A),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j ≫ δ =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j →
      aeval (fun i : Bool => if i then φ (AdjoinRoot.root (pdInfinityPolynomial E))
        else φ (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X)) F =
      aeval (fun i : Bool => if i then φ (AdjoinRoot.root (pdInfinityPolynomial E))
        else φ (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X)) G *
        ψ (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X)) :
    RingHom.ker η = (RingHom.ker η)^2 := by
  apply trace_closed_cotangent b E ι j hι hj η o ox oz unit F h0 hd
  intro A _ _ φ g square
  let ψ := (Algebra.ofId k A).comp o
  have base : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j ≫ b =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [hj,← Spec.map_comp]
    apply congrArg Spec.map
    ext r
    exact φ.commutes r
  have hδ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j ≫ δ =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j := by
    change _ = Spec.map (CommRingCat.ofHom o.toRingHom ≫
      CommRingCat.ofHom (algebraMap k A)) ≫ j
    rw [Spec.map_comp,← base]
    simp only [← Category.assoc,square]
    simp only [Category.assoc,kernel]
  rw [formula A φ ψ hδ]
  change _ * algebraMap k A (o _) = 0
  rw [ox,map_zero,mul_zero]

end Q484.Crystal

