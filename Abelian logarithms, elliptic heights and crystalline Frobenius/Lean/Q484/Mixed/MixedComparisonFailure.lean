import Q484.Mixed.MixedStableSelection
import Q484.Projection.Integral
import Q484.Mixed.TraceObstruction
import Q484.Mixed.MixedPeriodSelection
import Q484.Mixed.BoundedStability
import Q484.Mixed.OrientedRoot
import Q484.Mixed.ReduceOrdered
import Q484.Mixed.SelectedAdjusted
import Q484.Mixed.StableWindow
import Q484.Upper.NodeGalois
import Q484.Mixed.Selected
import Q484.Mixed.BoundedSequence
import Q484.Main.SelectedGrid

namespace Q484.Mixed
open Q484.Division NumberField
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] 
  [NumberField K] [IsAlgClosure K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

open Q484.Upper
open scoped Classical TensorProduct
open MvPolynomial Matrix

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
theorem mixed_mark_selection (milne : A.MilneFiniteFlat) (hI : ∃ i : K, i^2 = -1)
    {c : ℕ} (hc : 0 < c) (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b : T → Kˣ) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k : ℕ) (hk : 0 < k) (units : R.2.toMul = fun i => (a i / b i) ^ k)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) L (E.project _ R.1) S)
    (hFW : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] (T : Finset ℕ),
      fwDifferentBound K M T)
    (cd : SchemeRemond E T R c L)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ex : V →+ fieldRows E.total ℂ) (onto : Function.Surjective ex)
    (basis : Module.Basis I ℤ ex.ker)
    (comparison : (ℂ ⊗[ℤ] ex.ker) ≃ₗ[ℂ] V)
    (inclusion : ∀ x : ex.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V))
    (t : V ≃ₗ[ℂ] (I → ℂ)) (f : MvPolynomial (I ⊕ T) ℚ) (hf : f ≠ 0)
    {p : ℕ} (hp : p.Prime) :
    SelectedComparison (L := L) E T I R ex basis t f p := by
  letI : IsGalois K L := { }
  letI : AlgebraicGeometry.IsIntegral A.variety.left := Q484.Projection.abelian_integral A
  exact mixed_stable_selection E T I milne hI hc R dense tors powers a b hb hind k hk units
    S hS hgood hFW cd ex onto basis comparison inclusion t f hf hp

end Q484.Mixed
