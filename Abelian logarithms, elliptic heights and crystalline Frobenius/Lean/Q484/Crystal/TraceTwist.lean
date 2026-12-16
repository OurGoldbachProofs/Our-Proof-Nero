import Q484.Crystal.TraceFree
import Q484.Crystal.TraceFormalCoordinates
import Q484.Crystal.SliceInseparable

namespace Q484.Crystal
open WeierstrassCurve
variable {L U : Type*} [Field L] [Infinite L] [Field U] [Algebra L U]
theorem trace_twist_obstruction {k : Type*} [Field k] [Algebra k L] {p : ℕ} [Fact p.Prime] [CharP k p] {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H U] [SMulCommClass H L U]
    (K : Subfield L) (W : WeierstrassCurve L) [W.IsElliptic]
    (j : L) (hj : Transcendental k j) {n : ℕ} (hn : 0 < n) (tw : W.j ^ (p ^ n) = j)
    (sep : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b)
    (f : U →ₐ[L] LaurentSeries L) (R : Subalgebra L U)

    (regular : ∀ z ∈ R, (∀ a : H, a • z = z) →
      (∀ i : ℤ, i < 0 → (f z).coeff i = 0) → ∃ b : L, z = algebraMap L U b)
    (T : WeierstrassCurve K) (V : WeierstrassCurve L) (hV : V = T.map K.subtype)
    (x y u v : U)
    (hx : x ∈ invariantPart H R.toSubmodule) (hy : y ∈ invariantPart H R.toSubmodule)
    (hu : ∀ a : H, a • u ∈ R) (hv : ∀ a : H, a • v ∈ R)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (ou : (f u).order = -2) (ov : (f v).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)

    (z : -f u / f v = algebraMap (PowerSeries L) (LaurentSeries L) PowerSeries.X)
    (shift : ∀ a : H, a ≠ 1 → ∃ i j : L, i ∈ K ∧ j ∈ K ∧
      chordEquations (V.map (algebraMap L U)) u v (algebraMap L U i) (algebraMap L U j)
        (a • u) (a • v)) :
    False := by
  obtain ⟨cu,cv⟩ := trace_formal_coordinates K T V hV f u v ov src z
  have h₁ : V.a₁ ∈ K := by rw [hV]; exact T.a₁.property
  have h₂ : V.a₂ ∈ K := by rw [hV]; exact T.a₂.property
  have h₃ : V.a₃ ∈ K := by rw [hV]; exact T.a₃.property
  obtain ⟨B,hB,e,he⟩ := trace_free_quotient K W f R regular V x y u v hx hy hu hv
    ox oy ou ov h src h₁ h₂ h₃ cu cv shift
  apply transcendental_root_inseparable j hj hn tw
  rw [← j_eq_of_change _ _ e he,map_j]
  exact sep _ B.j.property

end Q484.Crystal
