import Q484.Local.OtherRowLocal
import Q484.Local.OtherPivot
import Q484.Local.OtherBaseCost
import Q484.Division.ReceivingGrid
import Q484.Projection.HeightBlock
import Q484.Readout.ChartKeep

open CategoryTheory AlgebraicGeometry NumberField Q484.Main
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Readout
open Q484.Projection.ProjectiveChart
open Q484.Division Finset Module
open scoped CategoryTheory.MonObj Fin.CommRing Classical

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

include he hU in
theorem otherGridCertificate [Fintype I] (R : E.points) :
    ∃ (M : ℕ) (d : ℝ), 0 < M ∧ 0 ≤ d ∧
    ∀ {F P : Type} [Field F] [NumberField F] [Algebra K F] [Fintype P] [DecidableEq P]
      {n N : ℕ} [NeZero N] (Q : fieldRows E.total F)
      (label : (Fin n → ZMod N) →+ fieldRows E.total F),
      N • Q = restrictPoints E.total (fieldPointArrow K F) R →
    ∀ (recv : Finset (FinitePlace F)) (g : ℕ) (f : P → Option (Fin n) → Fin n → ZMod N)
      (G : ℝ) (height : FinitePlace F → Option (Fin n) → Finset P → ℝ),
      (∀ v j (S : Finset P), S.card = g+1 → 0 ≤ height v j S) →
      (∀ j (S : Finset P), S.card = g+1 → ∀ q : Finset (FinitePlace F),
        ∑ v ∈ q, height v j S / finrank ℚ F ≤ G) →
      (∀ v ∉ recv, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset P),
        S.card = g+1 →
        let Y := fun a => E.project _ (gridBlock Q label (x + gridTorsionEmbed (Fin n) N (f a)) j)
        ∀ (k : P → I) (h : ∀ a, (Y a).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k a)),
        (∀ a l, v (pivotRatios e (k a) (Y a) (h a) l) ≤ 1) →
        ∃ coeff : P → F, (1 : F) = ∑ a ∈ S, coeff a * pivotRatios e (k a) (Y a) (h a) i ∧
          ∀ a ∈ S, v (coeff a) ≤ Real.exp (height v j S)) →
      ∃ (base : FinitePlace F → ℝ) (cost : FinitePlace F → Option (Fin n) → Finset P → ℝ),
        (∀ v, 0 ≤ base v) ∧ (∀ q, coefficientCost q base (fun _ => 0) ≤
          (Real.log M + d * (Real.log M + 1)) * (1 + Real.log N)) ∧
        (∀ v j (S : Finset P), S.card = g+1 → 0 ≤ cost v j S) ∧
        (∀ j (S : Finset P), S.card = g+1 → ∀ q : Finset (FinitePlace F),
          ∑ v ∈ q, cost v j S / finrank ℚ F ≤ d * G) ∧
        ∀ v ∉ recv, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset P),
          S.card = g+1 → ∃ i ∈ S,
          let y := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep C Q label y) t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
              Real.exp (base v + cost v j S) := by
  obtain ⟨M,d,hM,hd,loc⟩ := otherRowLocal E e he i C hU R
  refine ⟨M,d,hM,hd,?_⟩
  intro F P _ _ _ _ _ n N _ Q label hQ recv g f G height hn hc cert
  refine ⟨otherBase M N d,fun v j S => d * height v j S,otherBase_nonneg M N d hd,
    ?_,fun v j S hS => mul_nonneg hd (hn v j S hS),?_,?_⟩
  · intro q
    refine (otherBaseCost M N d hM (NeZero.pos N) hd q).trans ?_
    have hm := Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM)
    have hN := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast NeZero.pos N)
    nlinarith only [hd, mul_nonneg hm hN, mul_nonneg hd (mul_nonneg hm hN)]
  · intro j S hS q
    simpa only [Finset.mul_sum, mul_div_assoc] using mul_le_mul_of_nonneg_left (hc j S hS q) hd
  intro v hv x j S hS
  let Y := fun a => E.project _ (gridBlock Q label (x + gridTorsionEmbed (Fin n) N (f a)) j)
  obtain ⟨k,h,hm⟩ := otherPivotCoordinates e v Y
  obtain ⟨coeff,hc₀,hc₁⟩ := cert v hv x j S hS k h hm
  obtain ⟨a,ha,_,ha₀,hbound⟩ := otherPivot e i v S Y k h (fun t _ => hm t)
    coeff (height v j S) hc₀ hc₁
  refine ⟨a,ha,?_⟩
  intro y hy t
  refine (loc F Q label hQ y hy j v t).trans (Real.exp_le_exp.mpr ?_)
  have hh : logSize (pivotRatios e i (E.project _ (gridBlock Q label y j))
      (otherRowMem E e i C hU Q label y hy j)) v.1 ≤ height v j S := hbound
  unfold otherBase
  linarith only [mul_le_mul_of_nonneg_left hh hd]

end Q484.Local
