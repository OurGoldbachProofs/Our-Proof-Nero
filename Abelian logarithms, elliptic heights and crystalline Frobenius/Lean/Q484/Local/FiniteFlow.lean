import Q484.Local.TangentFlow

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

theorem finiteFlowRadius {κ : Type*} [Fintype κ] (r : κ → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ < r i := by
  classical
  suffices h : ∀ s : Finset κ, ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ < r i by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    refine ⟨min δ (r a / 2), lt_min hδ (half_pos (hr a)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (min_le_right _ _).trans_lt (half_lt_self (hr _))
    · exact (min_le_left _ _).trans_lt (h i hi)

/-- A common closed disk for every basis direction and every bounded
point. Each map lands back in the bounded chart, so the same radius
works at every intermediate step in a finite composition. -/
theorem finiteTangentFlow (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    {ρ κ : Type*} [Fintype ρ] [Fintype κ] {A : Over (Spec (.of K))} [GrpObj A]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) (hU : IsAffineOpen C.U)
    (he : e = 1) (v : κ → lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : ρ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f) :
    ∃ (δ : ℝ) (F : κ → Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U)),
      0 < δ ∧ ∀ i, (Spec.map (CommRingCat.ofHom (F i).toRingHom) ≫ hU.fromSpec =
        (dualTranslate (affineChartPoint C hU) (tangentOver (v i))).left) ∧
      (∀ a, (F i a).fst = a) ∧
      ∀ (t : fieldSource K ⟶ A) (ht : pointSupport A t ∈ C.U),
        (∀ j, ‖C.evalK t ht j‖ ≤ w j) → ∀ y : K, ‖y‖ ≤ δ →
        ∃ u : {u : fieldSource K ⟶ A // pointSupport A u ∈ C.U},
          (∀ j, ‖C.evalK u.val u.property j‖ ≤ w j) ∧
          ∀ f, chartEvaluation C u.val u.property f =
            ∑' n : ℕ, chartEvaluation C t ht ((fun a => (F i a).snd)^[n] f) *
              (n.factorial : K)⁻¹ * y ^ n := by
  choose F hF hz h using fun i => tangentFlow C hU p he (v i) ultra w hw gen
  choose r hr flow using h
  obtain ⟨δ, hδ, hd⟩ := finiteFlowRadius r hr
  exact ⟨δ, F, hδ, fun i => ⟨hF i, hz i,
    fun t ht hb y hy => flow i t ht hb y (hy.trans_lt (hd i))⟩⟩

end Q484.Local


