import Q484.Geometry.FlowExp
import Q484.Local.AffineParameters

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Geometry
attribute [local instance] pointAnalyticTopology

set_option maxHeartbeats 700000 in
/-- Pass from an arbitrary regular system of parameters at the identity
to a local additive exponential by restricting the parameters to an affine open. -/
theorem regularExpAll (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {d : ℕ}
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d)) (he : e = 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx)
    (good : (∀ i, C.evalK e C.he i = 0) ∧ Function.Bijective
      (fun D : lieSpace A e => fun i => Lie.eval A e D (C.germ i))) :
    ∃ exp : (Fin d → K) → schemePoints A (fieldSource K),
      ContinuousAt exp 0 ∧ exp 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : (Fin d → K) × (Fin d → K)), exp (z.1 + z.2) = exp z.1 + exp z.2) ∧
      HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id K (Fin d → K)) 0 ∧
      ∀ {b : ℕ} (B : RegularChart A e (Fin b)) (u : schemePoints A (fieldSource K) → Fin b → K),
        (∀ x hx, u (Additive.ofMul x) = B.evalK x hx) → AnalyticAt K (u ∘ exp) 0 := by
  obtain ⟨V, hle, hV, hgerm, heval⟩ := affineParameters C
  have hb : Function.Bijective (fun D : lieSpace A e =>
      fun i => Lie.eval A e D (V.germ i)) := by simpa only [hgerm] using good.2
  choose v hv using fun i : Fin d => hb.2 (Pi.single i 1)
  exact flowExpAll p V hV he v hv ultra t
    (fun x hx => (ht x (hle hx)).trans (heval x hx).symm)
    ((heval e V.he).trans (funext good.1))

set_option maxHeartbeats 700000 in
theorem regularExp (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {d : ℕ}
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d)) (he : e = 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx)
    (good : (∀ i, C.evalK e C.he i = 0) ∧ Function.Bijective
      (fun D : lieSpace A e => fun i => Lie.eval A e D (C.germ i))) :
    ∃ exp : (Fin d → K) → schemePoints A (fieldSource K),
      ContinuousAt exp 0 ∧ exp 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : (Fin d → K) × (Fin d → K)), exp (z.1 + z.2) = exp z.1 + exp z.2) ∧
      HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id K (Fin d → K)) 0 ∧
      ∀ (B : RegularChart A e (Fin d)) (u : schemePoints A (fieldSource K) → Fin d → K),
        (∀ x hx, u (Additive.ofMul x) = B.evalK x hx) → AnalyticAt K (u ∘ exp) 0 := by
  obtain ⟨exp, hc, hz, ha, hd, h⟩ := regularExpAll p C he ultra t ht good
  exact ⟨exp, hc, hz, ha, hd, fun B u hu => h B u hu⟩

end Q484.Geometry
