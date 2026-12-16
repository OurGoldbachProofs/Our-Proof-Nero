import Q484.Crystal.TraceRelativeTangent
import Q484.Crystal.TraceKernelNatural
import Q484.Crystal.TraceKernelTensor
open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
open IsLocalRing
universe u
open scoped TensorProduct
set_option maxHeartbeats 3000000

theorem trace_geometric_kernel (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    {R : Type*} [CommRing R] [Algebra B R] [Module.Finite B R] [Module.Free B R]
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
    (kill : tors ≫ n = Spec.map (CommRingCat.ofHom (algebraMap k H)) ≫ O)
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
    (mulRed : ∀ y, traceClosedInduced B Δ (q y) = traceClosedTensor B q sc (m y)) :
    ∃ a : R, IsIdempotentElem a ∧
      Module.Finite B (R ⧸ Ideal.span ({1-a} : Set R)) ∧
      Module.Free B (R ⧸ Ideal.span ({1-a} : Set R)) ∧
      (∀ (T : Type*) [CommRing T] [Algebra B T],
        algebraMap B T (ε a) = 1 ∧
        (∀ x : R →ₐ[B] T, x a = 1 → x (S a) = 1) ∧
        (∀ x y : R →ₐ[B] T, x a = 1 → y a = 1 →
          Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) (Δ a) = 1) ∧
        (∀ x : R →ₐ[B] T, x a = 1 ↔ ∃! y : (R ⧸ Ideal.span ({1-a} : Set R)) →ₐ[B] T,
          y.comp (Ideal.Quotient.mkₐ B (Ideal.span ({1-a} : Set R))) = x)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T] (v : H →ₐ[k] T),
        v (q.symm (traceClosedMap B R a)) = 1 ↔
        Spec.map (CommRingCat.ofHom v.toRingHom) ≫ tors ≫ β =
          Spec.map (CommRingCat.ofHom (algebraMap k T)) ≫ O := by
  obtain ⟨f,hf,_⟩ := trace_kernel_factor ι O β δ n comp ker tors kill
  have kernel : ι ≫ δ = ι ≫ b ≫ O := by rw [← Category.assoc,hι,ker.w]
  obtain ⟨counit,inv⟩ := trace_kernel_natural ι tors O β N f hf η o i j unit ho hi hj hO hN
  obtain ⟨invol,inv_unit⟩ := trace_kernel_inverse ι O N η i unit hi hON hNN
  have comul := trace_kernel_tensor ι tors β f hf d m add hm hd hβ
  have mul_unit : ∀ r, Algebra.TensorProduct.lift η η (fun _ _ => mul_comm _ _) (d r) = η r := by
    have h := hd k η η
    rw [unit,hOO,← unit] at h
    have e := Spec.map_injective ((cancel_mono ι).mp h)
    exact fun r => ConcreteCategory.congr_hom e r
  obtain ⟨a,ha,finite,free,subgroup,hv⟩ := trace_relative_kernel_of_tangent B ε S Δ η f
    b O ι hι unit δ kernel tangent o i j d m counit inv invol inv_unit comul mul_unit
    c q sc unitRed invRed mulRed
  refine ⟨a,ha,finite,free,subgroup,?_⟩
  intro T _ _ v
  exact (hv T v).trans (trace_kernel_factor_point ι O β tors η unit f hf v)

end Q484.Crystal
