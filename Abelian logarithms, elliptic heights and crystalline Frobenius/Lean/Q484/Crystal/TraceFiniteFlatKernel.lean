import Q484.Crystal.TraceGeometricKernel
import Q484.Crystal.TraceIntegralKernelIso
import Q484.Crystal.TraceBranchOps
open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
open IsLocalRing
universe u
open scoped TensorProduct
set_option maxHeartbeats 4500000

theorem trace_finite_flat_kernel (B : Type u) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    {R : Type u} [CommRing R] [Algebra B R] [Module.Finite B R] [Module.Free B R]
    (ε : R →ₐ[B] B) (S : R →ₐ[B] R) (Δ : R →ₐ[B] R ⊗[B] R)
    {k : Type u} [Field k] {D H : Type u} [CommRing D] [CommRing H]
    [Algebra k D] [Algebra k H] [Module.Finite k D]
    (η : D →ₐ[k] k) {X : Scheme.{u}} (b : X ⟶ Spec (.of k)) (O : Spec (.of k) ⟶ X)
    (ι : Spec (.of D) ⟶ X) [Mono ι]
    (hι : ι ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k D)))
    (unit : Spec.map (CommRingCat.ofHom η.toRingHom) ≫ ι = O)
    (β δ n : X ⟶ X) (comp : β ≫ δ = n)
    (ker : IsPullback ι (Spec.map (CommRingCat.ofHom (algebraMap k D))) δ O)
    (tors : Spec (.of H) ⟶ X)
    [Mono tors] (zero : O ≫ δ = O)
    (kt : IsPullback tors (Spec.map (CommRingCat.ofHom (algebraMap k H))) n O)
    {A : Type u} [CommRing A] [Algebra k A] (ιβ : Spec (.of A) ⟶ X) [Mono ιβ]
    (kerβ : IsPullback ιβ (Spec.map (CommRingCat.ofHom (algebraMap k A))) β O)
    (tangent : ∀ P : Spec (.of (DualNumber k)) ⟶ X,
      P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
      Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O →
      P ≫ δ = P ≫ b ≫ O → P = P ≫ b ≫ O)
    (o : H →ₐ[k] k) (i : D →ₐ[k] D) (j : H →ₐ[k] H)
    (d : D →ₐ[k] D ⊗[k] D) (m : H →ₐ[k] H ⊗[k] H)
    (N : X ⟶ X)
    (ho : Spec.map (CommRingCat.ofHom o.toRingHom) ≫ tors = O)
    (hi : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ ι = ι ≫ N)
    (hj : Spec.map (CommRingCat.ofHom j.toRingHom) ≫ tors = tors ≫ N)
    (hO : O ≫ β = O) (hN : N ≫ β = β ≫ N)
    (hON : O ≫ N = O) (hNN : N ≫ N = 𝟙 X)
    (add : ∀ (T : Type u) [CommRing T] [Algebra k T],
      (Spec (.of T) ⟶ X) → (Spec (.of T) ⟶ X) → (Spec (.of T) ⟶ X))
    (hm : ∀ (T : Type u) [CommRing T] [Algebra k T] (x y : H →ₐ[k] T),
      Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _)).comp m).toRingHom) ≫ tors =
        add T (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors)
          (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors))
    (hd : ∀ (T : Type u) [CommRing T] [Algebra k T] (a b : D →ₐ[k] T),
      Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.lift a b (fun _ _ => mul_comm _ _)).comp d).toRingHom) ≫ ι =
        add T (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ ι)
          (Spec.map (CommRingCat.ofHom b.toRingHom) ≫ ι))
    (hβ : ∀ (T : Type u) [CommRing T] [Algebra k T] (x y : H →ₐ[k] T),
      add T (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors)
        (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors) ≫ β =
      add T (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors ≫ β)
        (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors ≫ β))
    (hOO : add k O O = O)
    (c : k →+* B ⧸ (maximalIdeal B).map (algebraMap B B))
    (q : H ≃+* R ⧸ (maximalIdeal B).map (algebraMap B R))
    (sc : ∀ a : k, ∃ b : B, q (algebraMap k H a) = traceClosedMap B R (algebraMap B R b))
    (unitRed : ∀ y, traceClosedInduced B ε (q y) = c (o y))
    (invRed : ∀ y, traceClosedInduced B S (q y) = q (j y))
    (mulRed : ∀ y, traceClosedInduced B Δ (q y) = traceClosedTensor B q sc (m y))
    {Y : Scheme.{u}} (π : X ⟶ Y) (t : Spec (.of R) ⟶ Y)
    (ht : tors ≫ π = Spec.map (CommRingCat.ofHom
      (q.symm.toRingHom.comp (traceClosedMap B R))) ≫ t) :
    ∃ a : R, IsIdempotentElem a ∧
      let Q := R ⧸ Ideal.span ({1-a} : Set R)
      let h := Ideal.Quotient.mkₐ B (Ideal.span ({1-a} : Set R))
      Module.Finite B Q ∧ Module.Free B Q ∧ IsClosedImmersion (traceBranchSpec a) ∧
      (∃ (ε' : Q →ₐ[B] B) (S' : Q →ₐ[B] Q) (Δ' : Q →ₐ[B] Q ⊗[B] Q),
        ε'.comp h = ε ∧ S'.comp h = h.comp S ∧
        Δ'.comp h = (Algebra.TensorProduct.map h h).comp Δ) ∧
      ∃ g : Spec (.of (Q ⧸ (maximalIdeal B).map (algebraMap B Q))) ≅ Spec (.of A),
        g.hom ≫ ιβ ≫ π =
          Spec.map (CommRingCat.ofHom (traceClosedMap B Q)) ≫ traceBranchSpec a ≫ t := by
  obtain ⟨a,ha,finite,free,points,cut⟩ :=
    trace_geometric_kernel B ε S Δ η b O ι hι unit β δ n comp ker tors kt.w tangent
      o i j d m N ho hi hj hO hN hON hNN add hm hd hβ hOO c q sc unitRed invRed mulRed
  refine ⟨a,ha,finite,free,inferInstance,trace_branch_ops B a ε S Δ points,?_⟩
  exact trace_integral_kernel_iso tors O β δ n comp zero kt ιβ kerβ q a cut π t ht

end Q484.Crystal
