import Q484.Spectral.PlanarTheorem

namespace Q484.Spectral
open scoped Classical
noncomputable section

private def hullValue (δ : Set (ℝ × ℝ) → ℝ) (K : Set (ℝ × ℝ)) : ℝ :=
  if h : ∃ A : Set (ℝ × ℝ), A.Finite ∧ A.Nonempty ∧ convexHull ℝ A = K then
    δ h.choose
  else 0

/-- Only values on nonempty finite sets enter the extension. -/
def finiteHullExtension (δ : Set (ℝ × ℝ) → ℝ) (A : Set (ℝ × ℝ)) : ℝ :=
  hullValue δ (convexHull ℝ A)

theorem finiteHullExtension_eq (δ : Set (ℝ × ℝ) → ℝ)
    (hull : ∀ A B : Set (ℝ × ℝ), A.Finite → A.Nonempty → B.Finite → B.Nonempty →
      convexHull ℝ A = convexHull ℝ B → δ A = δ B)
    (A : Set (ℝ × ℝ)) (hf : A.Finite) (hn : A.Nonempty) :
    finiteHullExtension δ A = δ A := by
  have h : ∃ B : Set (ℝ × ℝ), B.Finite ∧ B.Nonempty ∧ convexHull ℝ B = convexHull ℝ A :=
    ⟨A, hf, hn, rfl⟩
  unfold finiteHullExtension hullValue
  rw [dif_pos h]
  exact hull _ A h.choose_spec.1 h.choose_spec.2.1 hf hn h.choose_spec.2.2

theorem finiteHullExtension_empty (δ : Set (ℝ × ℝ) → ℝ) :
    finiteHullExtension δ ∅ = 0 := by
  unfold finiteHullExtension hullValue
  apply dif_neg
  rintro ⟨A, _, ⟨x, hx⟩, he⟩
  have hm := subset_convexHull ℝ A hx
  rw [he, convexHull_empty] at hm
  exact hm

theorem positivePlacement_nonempty {S : Type} (δ : Set (ℝ × ℝ) → ℝ)
    (p : S → ℝ × ℝ) (hp : 0 < finiteHullExtension δ (Set.range p)) : Nonempty S := by
  by_contra h
  have hr : Set.range p = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨x, rfl⟩
    exact h ⟨x⟩
  rw [hr, finiteHullExtension_empty] at hp
  exact lt_irrefl _ hp

def PlanarInput.ofFiniteATG {Γ : Type*} [Nonempty Γ]
    (δ : Set (ℝ × ℝ) → ℝ)
    (hull : ∀ A B : Set (ℝ × ℝ), A.Finite → A.Nonempty → B.Finite → B.Nonempty →
      convexHull ℝ A = convexHull ℝ B → δ A = δ B)
    (pair : ∀ p q, δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2)
    (triple : ∀ p q r, δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2)
    (lower : ∀ p q r v, cartesianLength q r ≤ δ {p,q,r,v})
    (tree : ∀ p q r v, δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (system : Γ → WholePlane (finiteHullExtension δ))
    (shared : ∀ γ, (system γ).diagonals)
    (support : ∀ γ, (system γ).supportLaw)
    (comparison : fullComparison system) : PlanarInput Γ := by
  refine PlanarInput.ofATG (finiteHullExtension δ)
    (fun _ _ e => congrArg (hullValue δ) e) ?_ ?_ ?_ ?_ system shared support comparison
  · intro p q
    rw [finiteHullExtension_eq δ hull {p,q} (by simp) (by simp), pair]
  · intro p q r
    rw [finiteHullExtension_eq δ hull {p,q,r} (by simp) (by simp), triple]
  · intro p q r v
    rw [finiteHullExtension_eq δ hull {p,q,r,v} (by simp) (by simp)]
    exact lower p q r v
  · intro p q r v
    rw [finiteHullExtension_eq δ hull {p,q,r,v} (by simp) (by simp)]
    exact tree p q r v

end
end Q484.Spectral

