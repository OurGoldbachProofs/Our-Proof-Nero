import Q484.Quant.MixedGridResult
import Q484.Quant.MixedLabelledGeneric
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Quant
open Q484.Mixed
open Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left] {T : Type} [Fintype T]
    {I : Type} [Fintype I] [DecidableEq I] [DecidableEq T] [Nonempty (I ⊕ T)]

open Q484.Division
open Q484.Criterion Q484.Tensor MvPolynomial

variable {M : Type} [NormedField M] [CharZero M] {d u : ℕ} {E₀ : ℝ} {z : (I ⊕ T) → M}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
include ac nf in
theorem QuantitativeInput.mixed_labelled_grid [IsGalois K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] (x : QuantitativeInput d u E₀ z)
    (small : x.SmallValue)
    (E : VectorExtension A) (R : E.points × Additive (T → Kˣ))
    (milne : A.MilneFiniteFlat) (S₀ : Finset ℕ) (hS : ∀ q ∈ S₀, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R.1) S₀)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R.1).toMul))
    (hind : ∀ z : T → ℤ, (∏ i, (R.2.toMul i : K)^z i) = 1 → z = 0)
    {c : ℕ} (cd : SchemeRemond E T R c Ω) (hc : 0 < c)
    (p : ℕ) (hp : p.Prime) (hu₀ : 0 < u) (hu₁ : u = stoppingDimension (Fintype.card (I ⊕ T)) d)
    (b D : ℕ) (hf₀ : Fintype.card (Fin (Fintype.card (I ⊕ T) * d) → Letter (I ⊕ T)) ≤ b) (hb : 1 ≤ b) (hd : 1 ≤ D) (hr : 0 < d)
    {A₀ : ℝ} (hA : 1 ≤ A₀)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (hu : IsUnit U.det) (v : (I ⊕ T) → ℂ)
    (hv : complexProductExp expE v = vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T R)) :
    x.MixedGridResult (Ω := Ω) E R expE p b D A₀ τ U v := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have labels := mixed_adjusted_labels Ω E R milne S₀ hS hgood hFW expE onto ker v hv
  have result := x.mixed_labelled_generic (Ω := Ω) small E R (complexProductExp expE)
    (Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T)
    hdense hind cd hc p hp hu₀ hu₁ b D hf₀ hb hd hr hA hτ U hu v
    labels
  exact result

end Q484.Quant
