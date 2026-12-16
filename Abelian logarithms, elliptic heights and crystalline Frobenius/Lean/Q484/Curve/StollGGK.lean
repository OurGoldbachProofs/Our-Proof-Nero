import Q484.Curve.StollPolarization
import Q484.Rank.Tensor

namespace Q484.Curve
open Module Q484.Rank

/-- GGK, Theorem 1.1 and (1.1), specialized to the projected curve.
The rank in the external input is measured by rationalization in Y. -/
theorem stoll_apply_ggk {k K A X Y V I : Type*} [Field k] [Field K]
    [AddCommGroup A] [AddCommGroup Y] [AddCommGroup V] [Module K V]
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace Y] [T1Space Y]
    (Γ : AddSubgroup A) (L : A →+ V) (f : X → A) (q : A →+ Y)
    (hf : Continuous f) (hq : Continuous q) (surj : Function.Surjective q)
    (curve : ∀ S : Set X, IsClosed S → S ≠ Set.univ → S.Finite)
    (dim : ∃ S : Set Y, IsClosed S ∧ S ≠ Set.univ ∧ S.Infinite)
    (generate : ∀ H : AddSubgroup A, IsClosed (H : Set A) →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (translate : ∀ z, Continuous (fun y : Y => y - z))
    (v : Y → I → k) (nonzero : ∀ y, v y ≠ 0)
    (separate : ∀ y z, ∀ a : k, v z = a • v y → y = z)
    (degree homRank : ℕ)
    (divisor : ∀ l : (I → k) →ₗ[k] k, (∃ x, l (v (q (f x))) ≠ 0) →
      ∃ D : X →₀ ℕ, (∀ x, D x ≠ 0 ↔ l (v (q (f x))) = 0) ∧
        ∑ x ∈ D.support, D x = degree)
    (c : ℝ) (hc : 1 ≤ c)
    (ggk : ∀ Δ : AddSubgroup Y,
      FiniteDimensional ℚ (Submodule.span ℚ (rationalTensor Y '' (Δ : Set Y))) →
      ∃ (points : Finset Y) (group : Y → AddSubgroup Y),
        (points.card : ℝ) ≤ c ^ (1 + finrank ℚ (Submodule.span ℚ
          (rationalTensor Y '' (Δ : Set Y)))) ∧
        (∀ y ∈ Set.range (q ∘ f) ∩ (Δ : Set Y), ∃ z ∈ points, y - z ∈ group z) ∧
        ∀ z ∈ points, IsClosed (group z : Set Y) ∧ IsConnected (group z : Set Y) ∧
          ∀ y : Y, y - z ∈ group z → y ∈ Set.range (q ∘ f))
    (finite : FiniteDimensional ℚ (Submodule.span ℚ
      (rationalTensor Y '' (q '' logPreimage Γ L K))))
    (rank : finrank ℚ (Submodule.span ℚ (rationalTensor Y '' (q '' logPreimage Γ L K)))
      ≤ homRank) :
    (commonZeros Γ f L K).Finite ∧
    ((commonZeros Γ f L K).ncard : ℝ) ≤ degree * c ^ (1 + homRank) := by
  classical
  let Δ := ((Submodule.span K (L '' (Γ : Set A))).toAddSubgroup.comap L).map q
  obtain ⟨points,group,count,cover,cosets⟩ := ggk Δ finite
  obtain ⟨D,hd,ht⟩ := stoll_pullbacks (q ∘ f) (stoll_moving f q hq surj dim generate)
    v nonzero separate degree divisor
  have centres : ∀ x ∈ f ⁻¹' logPreimage Γ L K, (q ∘ f) x ∈ points := by
    intro x hx
    obtain ⟨z,hz,h⟩ := cover (q (f x)) ⟨⟨x,rfl⟩,⟨f x,hx,rfl⟩⟩
    have eq := stoll_coset_trivial f q hf hq surj curve dim generate z (group z)
      (cosets z hz).1 (cosets z hz).2.1 (translate z) (cosets z hz).2.2
    rw [eq,AddSubgroup.mem_bot,sub_eq_zero] at h
    change q (f x) ∈ points
    rw [h]
    exact hz
  rw [commonZeros_eq]
  exact stollBound (q ∘ f) _ points (fun y => (D y).support) (fun y => D y)
    degree _ homRank c hc rank count centres (fun x _ => hd _ x rfl)
    (fun _ _ _ h => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))
    (fun y _ => ht y)

end Q484.Curve

