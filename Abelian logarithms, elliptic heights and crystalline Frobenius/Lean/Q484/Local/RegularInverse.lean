import Q484.Local.GoodParameters
import Q484.Local.FlowInverse
import Q484.Local.AffineParameters

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] pointAnalyticTopology

set_option maxHeartbeats 700000 in
theorem regularInverse (p : ℕ) [Fact p.Prime]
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
    ∃ s : (Fin d → K) → schemePoints A (fieldSource K), ContinuousAt s 0 ∧ s 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : schemePoints A (fieldSource K)), s (t x) = x) ∧
      (∀ᶠ x in 𝓝 (0 : Fin d → K), t (s x) = x) ∧
      AnalyticAt K (fun z : (Fin d → K) × (Fin d → K) => t (s z.1 + s z.2)) 0 ∧
      AnalyticAt K (fun x : Fin d → K => t (-s x)) 0 := by
  obtain ⟨V, hle, hV, hgerm, heval⟩ := affineParameters C
  have hb : Function.Bijective (fun D : lieSpace A e =>
      fun i => Lie.eval A e D (V.germ i)) := by simpa only [hgerm] using good.2
  choose v hv using fun i : Fin d => hb.2 (Pi.single i 1)
  exact flowInverse p V hV he v hv ultra t
    (fun x hx => (ht x (hle hx)).trans (heval x hx).symm)
    ((heval e V.he).trans (funext good.1)) (parameterIdeal_of_lie V hV hb.1)

end Q484.Local
