import Q484.PositiveSection.ZeroTupleCoord

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.Local
set_option maxHeartbeats 1800000

variable {K F : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)

theorem zeroTupleCoordEnvelope (x : FullGrid (Fin n) N) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ hx : chartKeep C 0 label x, jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) H) :
    jointEnvelope (fun z => ∃ j, zeroTupleCoord C label x j = z) (H + Real.log N) := by
  by_cases hx : chartKeep C 0 label x
  · obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := h hx
    have hc (s) : coefficientCost s f (fun _ => 0) ≤ H - coefficientCost ∅ (fun _ => 0) a := by
      rw [le_sub_iff_add_le]
      simpa [coefficientCost] using hcost s
    obtain ⟨g,hg,hs,hle,ht⟩ := letterGoodFiniteRatio N f _ hf hc
    refine ⟨g,a,hg,ha,?_,?_,?_⟩
    · rintro v _ ⟨j,rfl⟩
      exact zeroTupleCoordFinite C label x v (Real.exp_pos _).le (ht v x.1.val)
        (fun _ j u => (hfin v _ ⟨j,u,rfl⟩).trans (Real.exp_le_exp.mpr (hle v))) j
    · rintro w _ ⟨j,rfl⟩
      rw [zeroTupleCoord, dif_pos hx]
      rcases j with _ | ⟨j,u⟩
      · change ‖w.embedding ((x.1.val : F) / N)‖ ≤ _
        rw [map_div₀, map_natCast, map_natCast, norm_div, Complex.norm_natCast,
          Complex.norm_natCast]
        have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
        exact ((div_le_one hN).mpr (Nat.cast_le.mpr x.1.isLt.le)).trans
          (Real.one_le_exp (ha w))
      · exact harch w _ ⟨j,u,rfl⟩
    · intro s
      have hc' := hs s
      simp only [coefficientCost, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero] at hc' ⊢
      linarith only [hc']
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩
    · rintro v _ ⟨j,rfl⟩
      simp [zeroTupleCoord, hx]
    · rintro w _ ⟨j,rfl⟩
      simp [zeroTupleCoord, hx]
    · intro s
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
      simpa [coefficientCost] using add_nonneg hH (Real.log_nonneg hN)

theorem zeroTupleGridEnvelope {R : Type} [Fintype R] {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) H)
    (i : R → FullGrid (Fin n) N) :
    jointEnvelope (fun z => ∃ r j, zeroTupleCoord C label (i r) j = z)
      (Fintype.card R * (H + Real.log N)) :=
  zeroTupleEnvelope _ (fun x => zeroTupleCoordEnvelope C label x hH (h x)) i

end Q484.PositiveSection
