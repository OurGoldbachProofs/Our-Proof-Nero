import Q484.Local.OtherGridCertificate
import Q484.Local.OtherShiftUniform
import Q484.Local.OtherShiftAvoid
import Q484.Local.OtherShiftReindex
open Q484.Projection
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
theorem otherShiftGrid [Fintype I] (R : E.points)
    {D : Over (Spec (.of K))} (j : D ⟶ A.variety) (g : ℕ)
    (hggk : GGKComparison (K := K) A)
    (cert : ∀ k l : Fin (g+1) → I, ShiftCertificate (A := A) e i j k l) :
    ∃ H G : ℝ, 0 ≤ H ∧ 0 ≤ G ∧
    ∀ {F P : Type} [Field F] [NumberField F] [Algebra K F] [Fintype P] [DecidableEq P]
      {n N : ℕ} [NeZero N] (Q : fieldRows E.total F)
      (label : (Fin n → ZMod N) →+ fieldRows E.total F),
      N • Q = restrictPoints E.total (fieldPointArrow K F) R →
    ∀ (recv : Finset (FinitePlace F)),
      let loci := relativeSchemeLoci (Lab := P) (fieldSpecMap K F) j
        (fun (_ : Option (Fin n)) z => (E.project _ (label z)).toMul) g
      ∀ f ∉ (powersetCard (g+1) (univ : Finset P)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S))), Function.Injective f →
      ∃ (base : FinitePlace F → ℝ) (cost : FinitePlace F → Option (Fin n) → Finset P → ℝ),
        (∀ v, 0 ≤ base v) ∧ (∀ q, coefficientCost q base (fun _ => 0) ≤
          H * (1 + Real.log N)) ∧
        (∀ v j (S : Finset P), S.card = g+1 → 0 ≤ cost v j S) ∧
        (∀ j (S : Finset P), S.card = g+1 → ∀ q : Finset (FinitePlace F),
          ∑ v ∈ q, cost v j S / finrank ℚ F ≤ G) ∧
        ∀ v ∉ recv, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset P),
          S.card = g+1 → ∃ i ∈ S,
          let y := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep C Q label y) t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
              Real.exp (base v + cost v j S) := by
  obtain ⟨M,d,hM,hd,run⟩ := otherGridCertificate E e he i C hU R
  obtain ⟨G,hG,uniform⟩ := otherShiftUniform (A := A) e i j he hggk cert
  have hm := Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM)
  refine ⟨Real.log M + d * (Real.log M + 1),d*G,by positivity,by positivity,?_⟩
  intro F P _ _ _ _ _ n N _ Q label hQ recv loci f avoid _
  have fixed (a : Option (Fin n)) (S : Finset P) (hS : S.card = g+1) :
      ∃ height : FinitePlace F → ℝ, (∀ v, 0 ≤ height v) ∧
        (∀ q : Finset (FinitePlace F), (∑ v ∈ q, height v / finrank ℚ F) ≤ G) ∧
        ∀ (v : FinitePlace F) (x : FullGrid (Fin n) N),
          let Y := fun b => E.project _ (gridBlock Q label (x + gridTorsionEmbed (Fin n) N (f b)) a)
          ∀ (k : P → I) (h : ∀ b, (Y b).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k b)),
          (∀ b l, v (pivotRatios e (k b) (Y b) (h b) l) ≤ 1) →
          ∃ c : P → F, (1 : F) = ∑ b ∈ S, c b * pivotRatios e (k b) (Y b) (h b) i ∧
            ∀ b ∈ S, v (c b) ≤ Real.exp (height v) := by
    obtain ⟨eS,hn⟩ := otherShiftAvoid (fieldSpecMap K F) j
      (fun (_ : Option (Fin n)) z => (E.project _ (label z)).toMul) g f avoid a S
      (mem_powersetCard.mpr ⟨subset_univ _,hS⟩)
    let t := fun r => E.project _ (label (f (eS r).val a))
    obtain ⟨height,hpos,hbudget,hpivot⟩ := uniform F N (NeZero.pos N) t
      (fun r => otherShiftTorsion E label f a (eS r).val) hn
    refine ⟨height,hpos,hbudget,?_⟩
    intro v x Y k h hmax
    let X := E.project _ (gridBlock Q label x a)
    have bound : ∀ Z : Fin (g+1) → A.pointsOver F, Z = (fun r => t r + X) →
        ∀ (k' : Fin (g+1) → I) (h' : ∀ r, (Z r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (k' r)),
          (∀ r l, v (pivotRatios e (k' r) (Z r) (h' r) l) ≤ 1) →
          ∃ c : Fin (g+1) → F, (1 : F) = ∑ r, c r * pivotRatios e (k' r) (Z r) (h' r) i ∧
            ∀ r, v (c r) ≤ Real.exp (height v) := by
      rintro _ rfl k' h' hm'
      exact hpivot v X k' h' (fun p => hm' p.1 p.2)
    exact otherShiftReindex S eS v (height v) (fun b => pivotRatios e (k b) (Y b) (h b) i)
      (bound (fun r => Y (eS r).val)
        (funext fun r => otherShiftTranslate E label f Q x a (eS r).val)
        (fun r => k (eS r).val) (fun r => h (eS r).val) (fun r => hmax (eS r).val))
  choose! height hn hb hs using fixed
  exact run Q label hQ recv g f G (fun v a S => height a S v)
    (fun v a S hS => hn a S hS v) (fun a S hS => hb a S hS)
    (fun v _ x a S hS => hs a S hS v x)

end Q484.Local
