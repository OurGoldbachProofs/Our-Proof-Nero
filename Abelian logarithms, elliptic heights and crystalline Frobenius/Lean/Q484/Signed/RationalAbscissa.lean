import Q484.Height.BernardiCoordinates

namespace Q484.Signed
open Q484.Height WeierstrassCurve.Affine

theorem rational_abscissa (W : WeierstrassCurve.Affine ℚ) (P : W.Point)
    (hp : ∀ n : ℕ, 0 < n → n • P ≠ 0) {s : Set W.Point} (hs : s.Finite) :
    Set.Infinite (bernardiX '' sᶜ) := by
  have same (A B : W.Point) (ha : A ≠ 0) (hb : B ≠ 0)
      (h : bernardiX A = bernardiX B) : A = B ∨ A = -B := by
    cases A with
    | zero => exact (ha rfl).elim
    | some x y f =>
      cases B with
      | zero => exact (hb rfl).elim
      | some u v g => exact (Point.X_eq_iff (h₁ := f) (h₂ := g)).mp h
  have strict (m n : ℕ) (lt : m < n) (e : m • P = n • P) : False := by
    apply hp (n-m) (by omega)
    have h : (n-m) • P + m • P = 0 + m • P := by
      rw [← add_smul,Nat.sub_add_cancel lt.le,zero_add,e]
    exact add_right_cancel h
  have inj : Function.Injective (fun n : ℕ => bernardiX ((n+1) • P)) := by
    intro m n e
    rcases same _ _ (hp (m+1) (by omega)) (hp (n+1) (by omega)) e with h | h
    · rcases lt_trichotomy m n with lt | eq | gt
      · exact (strict _ _ (by omega) h).elim
      · exact eq
      · exact (strict _ _ (by omega) h.symm).elim
    · exfalso
      apply hp ((m+1)+(n+1)) (by omega)
      rw [add_smul,h,neg_add_cancel]
  intro hf
  apply Set.infinite_range_of_injective inj
  apply ((hs.image bernardiX).union hf).subset
  rintro _ ⟨n,rfl⟩
  by_cases h : (n+1) • P ∈ s
  · exact Or.inl ⟨_,h,rfl⟩
  · exact Or.inr ⟨_,h,rfl⟩

open Filter

theorem rational_abscissa_cofinite (W : WeierstrassCurve.Affine ℚ) (P : W.Point)
    (hp : ∀ n : ℕ, 0 < n → n • P ≠ 0) {R : ℚ → Prop}
    (h : ∀ᶠ Q : W.Point in cofinite, R (bernardiX Q)) : Set.Infinite {x | R x} := by
  change Set.Finite {Q : W.Point | ¬ R (bernardiX Q)} at h
  apply (rational_abscissa W P hp h).mono
  rintro _ ⟨Q,hQ,rfl⟩
  exact not_not.mp hQ

end Q484.Signed
