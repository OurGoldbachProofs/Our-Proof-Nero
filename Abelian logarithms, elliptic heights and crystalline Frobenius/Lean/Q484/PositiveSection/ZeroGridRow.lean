import Q484.PositiveSection.ZeroTupleEnvelope
import Q484.Local.JetEnvelope

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.Local
set_option maxHeartbeats 2000000

variable {K F : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    {J : Type*} (P : J → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (d : ℕ) (H : ℝ) (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) H)
    (family : FullGrid (Fin n) N → F → Prop)
    (he : ∀ x z, family x z → z = 0 ∨
      ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z)
    {Hpoint : ℝ} (hH : 0 ≤ Hpoint)

include hd hc he hH in
theorem zeroGridRow
    (hg : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) Hpoint)
    (x : FullGrid (Fin n) N) :
    jointEnvelope (family x) (H + (Hpoint + Real.log N) * d +
      Real.log (((d : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))) := by
  have hx := zeroTupleCoordEnvelope C label x hH (hg x)
  obtain ⟨f,a,hf,ha,hfin,harch,cost⟩ := jetEnvelope P (zeroTupleCoord C label x)
    (fun z => ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z)
    d H _ hd hc hx (fun _ h => h)
  refine ⟨f,a,hf,ha,?_,?_,cost⟩
  · intro v z hz
    rcases he x z hz with rfl | h
    · rw [map_zero]
      exact (Real.exp_pos _).le
    · exact hfin v z h
  · intro w z hz
    rcases he x z hz with rfl | h
    · rw [map_zero, norm_zero]
      exact (Real.exp_pos _).le
    · exact harch w z h

include hd hc he hH in
theorem zeroGridRowFromMarked
    (hg : ∀ x (hx : chartKeep C Q label x), jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock Q label x j).toMul.left (hx j) = z) Hpoint)
    (x : FullGrid (Fin n) N) :
    jointEnvelope (family x) (H + (Hpoint + Real.log N) * d +
      Real.log (((d : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))) := by
  refine zeroGridRow C label P d H hd hc family he hH ?_ x
  intro y
  have hb : gridBlock Q label (0,y.2) = gridBlock 0 label y := by
    funext j
    cases j <;> simp [gridBlock]
  simpa only [chartKeep, hb] using hg (0,y.2)

#print axioms zeroGridRowFromMarked
end Q484.PositiveSection
