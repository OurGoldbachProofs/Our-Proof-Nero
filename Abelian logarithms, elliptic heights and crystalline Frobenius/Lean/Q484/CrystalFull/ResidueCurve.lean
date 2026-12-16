import Q484.CrystalFull.ResidueFamily

namespace Q484.CrystalFull

open scoped Pointwise
attribute [local instance] Ideal.Quotient.field
set_option backward.isDefEq.respectTransparency false

/-- Changing the embedding of the integral coefficients transports the
entire reduced graph, including all four numerators and denominators. -/
theorem correct_model_graph {B k L : Type*} [CommRing B] [Field k] [Field L]
    (s : B →+* L) (u v : k →+* L) (g : B →+* B)
    (hg : ∀ x a, s a = u x → s (g a) = v x)
    (W : WeierstrassCurve B) (C : WeierstrassCurve k)
    (T : Bool × Bool → MvPolynomial Bool B) (D : Bool × Bool → MvPolynomial Bool k)
    (hW : W.map s = C.map u) (hT : ∀ j, MvPolynomial.map s (T j) = MvPolynomial.map u (D j)) :
    (W.map g).map s = C.map v ∧
      ∀ j, MvPolynomial.map s (MvPolynomial.map g (T j)) = MvPolynomial.map v (D j) := by
  constructor
  · have h₁ : s (g W.a₁) = v C.a₁ := hg _ _ (congrArg WeierstrassCurve.a₁ hW)
    have h₂ : s (g W.a₂) = v C.a₂ := hg _ _ (congrArg WeierstrassCurve.a₂ hW)
    have h₃ : s (g W.a₃) = v C.a₃ := hg _ _ (congrArg WeierstrassCurve.a₃ hW)
    have h₄ : s (g W.a₄) = v C.a₄ := hg _ _ (congrArg WeierstrassCurve.a₄ hW)
    have h₆ : s (g W.a₆) = v C.a₆ := hg _ _ (congrArg WeierstrassCurve.a₆ hW)
    change WeierstrassCurve.mk (s (g W.a₁)) (s (g W.a₂)) (s (g W.a₃))
      (s (g W.a₄)) (s (g W.a₆)) = _
    rw [h₁,h₂,h₃,h₄,h₆]
    <;> rfl
  · intro j
    ext m
    have hm := congrArg (fun p : MvPolynomial Bool L => p.coeff m) (hT j)
    simp only [MvPolynomial.coeff_map] at hm ⊢
    exact hg _ _ hm

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G]
    (P : Ideal A) (Q : Ideal B) [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P]
    {ι k : Type*} [Field k] [Algebra (A ⧸ P) k]

/-- The action is chosen once for each lift, independently of all its
coefficients and of the graph. -/
theorem align_residue_curves [Finite G]
    (u : ι → (k →ₐ[A ⧸ P] B ⧸ Q)) (v : k →ₐ[A ⧸ P] B ⧸ Q)
    (W : ι → WeierstrassCurve B) (C : WeierstrassCurve k)
    (T : ι → Bool × Bool → MvPolynomial Bool B)
    (D : ι → Bool × Bool → MvPolynomial Bool k)
    (hW : ∀ i, (W i).map (Ideal.Quotient.mk Q) = C.map (u i).toRingHom)
    (hT : ∀ i j, MvPolynomial.map (Ideal.Quotient.mk Q) (T i j) =
      MvPolynomial.map (u i).toRingHom (D i j)) :
    ∃ σ : ι → G, ∀ i, σ i • Q = Q ∧
      let g := (MulSemiringAction.toAlgHom A B (σ i)).toRingHom
      ((W i).map g).map (Ideal.Quotient.mk Q) = C.map v.toRingHom ∧
      ∀ j, MvPolynomial.map (Ideal.Quotient.mk Q) (MvPolynomial.map g (T i j)) =
        MvPolynomial.map v.toRingHom (D i j) := by
  obtain ⟨σ,hσ⟩ := align_residue_family G P Q u v
  refine ⟨σ,fun i => ⟨(hσ i).1,?_⟩⟩
  exact correct_model_graph (Ideal.Quotient.mk Q) (u i).toRingHom v.toRingHom
    (MulSemiringAction.toAlgHom A B (σ i)).toRingHom (hσ i).2
    (W i) C (T i) (D i) (hW i) (hT i)

theorem align_residue_curves_profinite [Normal (A ⧸ P) (B ⧸ Q)]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    (u : ι → (k →ₐ[A ⧸ P] B ⧸ Q)) (v : k →ₐ[A ⧸ P] B ⧸ Q)
    (W : ι → WeierstrassCurve B) (C : WeierstrassCurve k)
    (T : ι → Bool × Bool → MvPolynomial Bool B)
    (D : ι → Bool × Bool → MvPolynomial Bool k)
    (hW : ∀ i, (W i).map (Ideal.Quotient.mk Q) = C.map (u i).toRingHom)
    (hT : ∀ i j, MvPolynomial.map (Ideal.Quotient.mk Q) (T i j) =
      MvPolynomial.map (u i).toRingHom (D i j)) :
    ∃ σ : ι → G, ∀ i, σ i • Q = Q ∧
      let g := (MulSemiringAction.toAlgHom A B (σ i)).toRingHom
      ((W i).map g).map (Ideal.Quotient.mk Q) = C.map v.toRingHom ∧
      ∀ j, MvPolynomial.map (Ideal.Quotient.mk Q) (MvPolynomial.map g (T i j)) =
        MvPolynomial.map v.toRingHom (D i j) := by
  obtain ⟨σ,hσ⟩ := align_residue_family_profinite G P Q u v
  refine ⟨σ,fun i => ⟨(hσ i).1,?_⟩⟩
  exact correct_model_graph (Ideal.Quotient.mk Q) (u i).toRingHom v.toRingHom
    (MulSemiringAction.toAlgHom A B (σ i)).toRingHom (hσ i).2
    (W i) C (T i) (D i) (hW i) (hT i)

end Q484.CrystalFull

