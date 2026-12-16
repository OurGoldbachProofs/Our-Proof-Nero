import Q484.PositiveSection.ZeroTuple
import Q484.PositiveSection.LetterGoodFiniteRatio
import Q484.Readout.GridChart
import Q484.Readout.RowHeightEquiv
import Q484.Local.ReceiveRatio

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.Local Q484.Division
set_option maxHeartbeats 1600000

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)

noncomputable def zeroTupleCoord (x : FullGrid (Fin n) N) :
    Unit ⊕ (Option (Fin n) × ρ) → F :=
  if hx : chartKeep C 0 label x then
    gridChartCoordinates C ((x.1.val : F) / N) (gridBlock 0 label x) hx
  else 0

theorem zeroTupleCoordArch (x : FullGrid (Fin n) N) (ψ : F →+* ℂ)
    (j : Unit ⊕ (Option (Fin n) × ρ)) :
    ‖ψ (zeroTupleCoord C label x j)‖ ≤ rowHeight C 0 label x ψ := by
  have h := two_le_rowHeight C 0 label x ψ
  by_cases hx : chartKeep C 0 label x
  · rw [zeroTupleCoord, dif_pos hx]
    rcases j with _ | ⟨j,u⟩
    · change ‖ψ ((x.1.val : F) / N)‖ ≤ _
      rw [map_div₀, map_natCast, map_natCast, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
      refine le_trans ((div_le_one hN).mpr (Nat.cast_le.mpr x.1.isLt.le)) ?_
      exact le_trans (by norm_num : (1 : ℝ) ≤ 2) h
    · exact rowHeight_bound C 0 label x ψ hx j u
  · rw [zeroTupleCoord, dif_neg hx, Pi.zero_apply, map_zero, norm_zero]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 2) h

theorem zeroTupleCoordReceive [NumberField K] [NumberField F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F)))
    (hn : ¬p ∣ N) (x : FullGrid (Fin n) N) {B : ℝ} (hB : 1 ≤ B)
    (hz : ∀ (h : chartKeep C 0 label x) j u,
      ‖algebraMap F (receiveField F p place v)
        (sectionValue C.U (C.coord u) (gridBlock 0 label x j).toMul.left (h j))‖ ≤ B)
    (j : Unit ⊕ (Option (Fin n) × ρ)) :
    ‖algebraMap F (receiveField F p place v) (zeroTupleCoord C label x j)‖ ≤ B := by
  by_cases hx : chartKeep C 0 label x
  · rw [zeroTupleCoord, dif_pos hx]
    rcases j with _ | ⟨j,u⟩
    · exact (receiveRatio F p place v x.1.val N hn).trans hB
    · exact hz hx j u
  · rw [zeroTupleCoord, dif_neg hx, Pi.zero_apply, map_zero, norm_zero]
    exact zero_le_one.trans hB

theorem zeroTupleCoordFinite [NumberField F] (x : FullGrid (Fin n) N) (v : FinitePlace F)
    {B : ℝ} (hB : 0 ≤ B) (ht : v ((x.1.val : F) / N) ≤ B)
    (hz : ∀ (h : chartKeep C 0 label x) j u,
      v (sectionValue C.U (C.coord u) (gridBlock 0 label x j).toMul.left (h j)) ≤ B)
    (j : Unit ⊕ (Option (Fin n) × ρ)) :
    v (zeroTupleCoord C label x j) ≤ B := by
  by_cases hx : chartKeep C 0 label x
  · rw [zeroTupleCoord, dif_pos hx]
    rcases j with _ | ⟨j,u⟩
    · exact ht
    · exact hz hx j u
  · rw [zeroTupleCoord, dif_neg hx, Pi.zero_apply, map_zero]
    exact hB

theorem zeroTupleCoordOther [NumberField F] (recv : Finset (FinitePlace F))
    (good : FinitePlace F → FullGrid (Fin n) N → Prop) (weight : FinitePlace F → ℝ)
    (G : ℝ) (hg : ∀ v, 0 ≤ weight v)
    (hc : ∀ q, coefficientCost q weight (fun _ => 0) ≤ G)
    (hz : ∀ v ∉ recv, ∀ x, good v x → ∀ (h : chartKeep C 0 label x) j u,
      v (sectionValue C.U (C.coord u) (gridBlock 0 label x j).toMul.left (h j)) ≤
        Real.exp (weight v)) :
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ q, coefficientCost q f (fun _ => 0) ≤ G + Real.log N) ∧
      ∀ v ∉ recv, ∀ x, good v x → ∀ j, v (zeroTupleCoord C label x j) ≤ Real.exp (f v) := by
  obtain ⟨f,hf,hcost,hle,ht⟩ := letterGoodFiniteRatio N weight G hg hc
  refine ⟨f,hf,hcost,?_⟩
  intro v hv x hx
  exact zeroTupleCoordFinite C label x v (Real.exp_pos _).le (ht v x.1.val)
    (fun h j u => (hz v hv x hx h j u).trans (Real.exp_le_exp.mpr (hle v)))

end Q484.PositiveSection
