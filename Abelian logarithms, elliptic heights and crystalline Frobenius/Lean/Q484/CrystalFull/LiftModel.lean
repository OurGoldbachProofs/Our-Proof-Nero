import Mathlib

namespace Q484.CrystalFull

/-- Descend a good model and the two rational coordinate functions of a graph
without changing the coordinate system, even at residue characteristic two. -/
theorem model_and_graph {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic]
    (T : Bool × Bool → MvPolynomial Bool R) :
    ∃ s : Finset R, ∀ B : Subring R, (∀ x ∈ s, x ∈ B) →
      ∃ (V : WeierstrassCurve B) (U : Bool × Bool → MvPolynomial Bool B),
        V.IsElliptic ∧ V.map B.subtype = W ∧
        ∀ i, MvPolynomial.map B.subtype (U i) = T i := by
  classical
  obtain ⟨u,hu⟩ := W.isUnit_Δ
  let s : Finset R := {W.a₁,W.a₂,W.a₃,W.a₄,W.a₆,↑(u⁻¹)}
  refine ⟨s ∪ Finset.univ.biUnion (fun i => (T i).coeffs), ?_⟩
  intro B h
  have inc : ∀ x ∈ s, x ∈ B := fun x hx => h x (Finset.mem_union_left _ hx)
  let V : WeierstrassCurve B :=
    ⟨⟨W.a₁,inc _ (by simp [s])⟩,⟨W.a₂,inc _ (by simp [s])⟩,
      ⟨W.a₃,inc _ (by simp [s])⟩,⟨W.a₄,inc _ (by simp [s])⟩,
      ⟨W.a₆,inc _ (by simp [s])⟩⟩
  have hv : V.map B.subtype = W := rfl
  let t : B := ⟨↑(u⁻¹),inc _ (by simp [s])⟩
  have he : V.Δ * t = 1 := by
    apply Subtype.ext
    change B.subtype V.Δ * ↑(u⁻¹) = 1
    rw [← WeierstrassCurve.map_Δ, hv, ← hu, Units.mul_inv]
  have mem (i : Bool × Bool) (d : Bool →₀ ℕ) (hd : d ∈ (T i).support) :
      (T i).coeff d ∈ B := by
    apply h
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩
  let U (i : Bool × Bool) := ∑ d ∈ (T i).support.attach,
    MvPolynomial.monomial d.val (⟨(T i).coeff d.val, mem i d.val d.property⟩ : B)
  refine ⟨V,U,⟨⟨⟨V.Δ,t,he,(mul_comm t V.Δ).trans he⟩,rfl⟩⟩,hv,fun i => ?_⟩
  unfold U
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  exact (Finset.sum_attach (T i).support
    (fun d => MvPolynomial.monomial d ((T i).coeff d))).trans
      (MvPolynomial.as_sum (T i)).symm

end Q484.CrystalFull
