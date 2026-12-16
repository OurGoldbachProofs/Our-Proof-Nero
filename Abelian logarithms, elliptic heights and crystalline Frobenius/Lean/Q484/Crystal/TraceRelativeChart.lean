import Q484.Crystal.TraceLiftKernel
import Q484.Crystal.TraceIdempotentSubgroup
import Q484.Crystal.TraceAwayCotangent
namespace Q484.Crystal
open IsLocalRing MvPolynomial
open scoped TensorProduct
set_option maxHeartbeats 1200000

theorem trace_relative_kernel_of_chart (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    {R : Type*} [CommRing R] [Algebra B R] [Module.Finite B R] [Module.Free B R]
    (ε : R →ₐ[B] B) (S : R →ₐ[B] R) (Δ : R →ₐ[B] R ⊗[B] R)
    {k : Type*} [Field k] {D H : Type*} [CommRing D] [CommRing H]
    [Algebra k D] [Algebra k H] [Module.Finite k D]
    (η : D →ₐ[k] k) (β : D →ₐ[k] H) (E : WeierstrassCurve.Affine k)     (s : D) (hs : η s ≠ 0) (A : Type*) [CommRing A] [Algebra k A] [Algebra D A]
    [IsScalarTower k D A] [IsLocalization.Away s A]
    (φ : pdInfinityRing E →ₐ[k] A) (hφ : Function.Surjective φ)
    (origin : A →+* k) (ho : ∀ r, origin (algebraMap D A r) = η r)
    (ox : origin (φ (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X)) = 0)
    (oz : origin (φ (AdjoinRoot.root (pdInfinityPolynomial E))) = 0)
    (F : MvPolynomial Bool k) (h0 : eval (fun _ => 0) F = 0)
    (hd : eval (fun _ => 0) (pderiv false F) ≠ 0)
    (hf : aeval (fun i : Bool => if i then φ (AdjoinRoot.root (pdInfinityPolynomial E))
      else φ (AdjoinRoot.of (pdInfinityPolynomial E) Polynomial.X)) F = 0)
    (o : H →ₐ[k] k) (i : D →ₐ[k] D) (j : H →ₐ[k] H)
    (d : D →ₐ[k] D ⊗[k] D) (m : H →ₐ[k] H ⊗[k] H)
    (counit : ∀ r, o (β r) = η r)
    (inv : ∀ r, j (β r) = β (i r)) (invol : ∀ r, i (i r) = r)
    (inv_unit : ∀ r, η (i r) = η r)
    (comul : ∀ r, m (β r) = Algebra.TensorProduct.map β β (d r))
    (mul_unit : ∀ r, Algebra.TensorProduct.lift η η (fun _ _ => mul_comm _ _) (d r) = η r)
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
      ∀ (T : Type*) [CommRing T] [Algebra k T] (v : H →ₐ[k] T),
        v (q.symm (traceClosedMap B R a)) = 1 ↔ v.comp β = (Algebra.ofId k T).comp η := by
  have hm := trace_away_cotangent η s hs A E φ hφ origin ho ox oz F h0 hd hf
  obtain ⟨a,ha,hε,hS,hΔ,hv⟩ := trace_lift_kernel B ε S Δ η β hm o i j d m
    counit inv invol inv_unit comul mul_unit c q sc unitRed invRed mulRed
  obtain ⟨finite,free,subgroup⟩ := trace_idempotent_subgroup B a ha ε S Δ hε hS hΔ
  exact ⟨a,ha,finite,free,subgroup,hv⟩

end Q484.Crystal

