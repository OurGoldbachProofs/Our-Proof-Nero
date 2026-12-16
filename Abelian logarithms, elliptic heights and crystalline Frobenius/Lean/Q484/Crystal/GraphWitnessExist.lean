import Q484.Crystal.GraphExtension
import Q484.Crystal.PairFinite

namespace Q484.Crystal
open MvPolynomial Filter

variable {k : Type*} [Field k] [DecidableEq k]

private theorem fixed_abscissa (E : WeierstrassCurve.Affine k) (b : k) :
    {z | z ∈ affineOpen E ∧ affineCoords E z false = b}.Finite := by
  apply Set.Finite.of_finite_image (f := fun z => affineCoords E z true)
  · apply (plane_finite_fibre (affineLinear E) (affineCubic E) b).subset
    rintro _ ⟨z,⟨hz,he⟩,rfl⟩
    rw [← he]
    exact affineCoords_curve E z hz
  · intro x hx y hy h
    apply affineCoords_inj E hx.1 hy.1
    funext i
    cases i
    · exact hx.2.trans hy.2.symm
    · exact h

theorem graph_witness_exist (W : WeierstrassCurve k)
    (P Q : Bool → MvPolynomial Bool k) (F : AddMonoid.End W.toAffine.Point)
    (inf : (Set.range F).Infinite)
    (nz : ∀ i, ∃ z ∈ affineOpen W.toAffine, eval (affineCoords W.toAffine z) (Q i) ≠ 0)
    (formula : ∀ z ∈ affineOpen W.toAffine, (∀ i, eval (affineCoords W.toAffine z) (Q i) ≠ 0) →
      onGraph W.toAffine P Q z (F z)) :
    ∃ p q : Bool → k, W.toAffine.Equation (p false) (p true) ∧
      W.toAffine.Equation (q false) (q true) ∧
      (∀ i, eval p (Q i) ≠ 0) ∧ (∀ i, eval q (Q i) ≠ 0) ∧
      eval p (P false) * eval q (Q false) - eval q (P false) * eval p (Q false) ≠ 0 := by
  let E := W.toAffine
  have ev (i : Bool) : ∀ᶠ z in cofinite, z ∈ affineOpen E ∧ eval (affineCoords E z) (Q i) ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := nz i
    exact affine_polynomial_cofinite E _ z hz hn
  have good : ∀ᶠ z in cofinite, onGraph E P Q z (F z) := by
    filter_upwards [ev false,ev true] with z h₀ h₁
    exact formula z h₀.1 (fun i => by cases i; exact h₀.2; exact h₁.2)
  have bad : {z | ¬ onGraph E P Q z (F z)}.Finite := good
  have avoid (s : Set E.Point) (hs : s.Finite) :
      ∃ z, onGraph E P Q z (F z) ∧ F z ∉ s := by
    by_contra! h
    apply inf
    apply (hs.union (bad.image F)).subset
    rintro _ ⟨z,rfl⟩
    by_cases hz : onGraph E P Q z (F z)
    · exact Or.inl (h z hz)
    · exact Or.inr ⟨z,hz,rfl⟩
  obtain ⟨x,hx,_⟩ := avoid ∅ Set.finite_empty
  obtain ⟨y,hy,hne⟩ := avoid _ (fixed_abscissa E (affineCoords E (F x) false))
  have eq (z : E.Point) (hz : z ∈ affineOpen E) :
      E.Equation (affineCoords E z false) (affineCoords E z true) := by
    cases z with
    | zero => exact (hz rfl).elim
    | some _ _ h => exact h.1
  refine ⟨affineCoords E x,affineCoords E y,eq x hx.1,eq y hy.1,hx.2.1,hy.2.1,?_⟩
  intro he
  apply hne
  refine ⟨hy.2.2.1, Eq.symm ?_⟩
  rw [hx.2.2.2 false,hy.2.2.2 false,div_eq_div_iff (hx.2.1 false) (hy.2.1 false)]
  exact sub_eq_zero.mp he

end Q484.Crystal
