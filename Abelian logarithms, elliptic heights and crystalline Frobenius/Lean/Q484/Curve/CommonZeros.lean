import Q484.Curve.Stoll
import Q484.Curve.Integration
import Q484.Curve.Order

namespace Q484.Curve

variable {A X Y V : Type*} [AddCommGroup A] [AddCommGroup Y]
  [AddCommGroup V] {K : Type*} [Field K] [Module K V]

def commonZeros (Γ : AddSubgroup A) (f : X → A) (L : A →+ V)
    (k : Type*) [Field k] [Module k V] : Set X :=
  {x | ∀ l : V →ₗ[k] k, Submodule.span k (L '' (Γ : Set A)) ≤ LinearMap.ker l →
    l (L (f x)) = 0}

theorem commonZeros_eq (Γ : AddSubgroup A) (f : X → A) (L : A →+ V) :
    commonZeros Γ f L K = f ⁻¹' logPreimage Γ L K := by
  ext x
  exact detected_by_annihilators _ _

/- §12 lines 4274–4300. Compare any two places. GGK Thm 1.1 and (1.1)
give a finite cover by translates indexed by their centres. For each
nontrivial subgroup on the list, curve irreducibility and dimension one
give 'fills', and dimension of the quotient at least two gives 'proper'.
The generation input only concerns abelian subvarieties on this list. -/
theorem commonZeros_uniform_bound {F W : Type*} [Field F] [AddCommGroup W]
    [Module F W] [FiniteDimensional K V] [FiniteDimensional F W]
    (Γ : AddSubgroup A) (f : X → A) (q : A →+ Y) (L : A →+ V) (M : A →+ W)
    (base : Module.finrank K (Submodule.span K (L '' (Γ : Set A))) =
      Module.finrank F (Submodule.span F (M '' (Γ : Set A))))
    (aug : ∀ a, Module.finrank K (Submodule.span K (insert (L a) (L '' (Γ : Set A)))) =
      Module.finrank F (Submodule.span F (insert (M a) (M '' (Γ : Set A)))))
    (points : Finset Y) (group : Y → AddSubgroup Y)
    (degree rank homRank : ℕ) (c : ℝ) (hc : 1 ≤ c) (hr : rank ≤ homRank)
    (ggk : (points.card : ℝ) ≤ c ^ (1 + rank))
    (cover : ∀ y ∈ Set.range (q ∘ f) ∩ (q '' logPreimage Γ L K),
      ∃ z ∈ points, y - z ∈ group z)
    (fills : ∀ z ∈ points, group z ≠ ⊥ → ∀ x, q (f x) - z ∈ group z)
    (proper : ∀ z ∈ points, group z ≠ ⊥ → group z ≠ ⊤)
    (generates : ∀ z ∈ points, (∀ x y, q (f x) - q (f y) ∈ group z) → group z = ⊤)
    (support : Y → Finset X) (order : Y → X → ℕ)
    (pullback : ∀ y ∈ points, ∀ x, q (f x) = y → x ∈ support y)
    (positive : ∀ y ∈ points, ∀ x ∈ support y, 1 ≤ order y x)
    (total : ∀ y ∈ points, ∑ x ∈ support y, order y x = degree) :
    commonZeros Γ f L K = commonZeros Γ f M F ∧
    (commonZeros Γ f L K).Finite ∧
    ((commonZeros Γ f L K).ncard : ℝ) ≤ degree * c ^ (1 + homRank) := by
  rw [commonZeros_eq, commonZeros_eq]
  refine ⟨congrArg (fun s : Set A => f ⁻¹' s) (common_preimage Γ L M base aug), ?_⟩
  have singleton : ∀ z ∈ points, group z = ⊥ := by
    intro z hz
    by_contra hn
    apply proper z hz hn
    apply generates z hz
    intro x y
    simpa only [sub_sub_sub_cancel_right] using
      (group z).sub_mem (fills z hz hn x) (fills z hz hn y)
  have centres : ∀ x ∈ f ⁻¹' logPreimage Γ L K, (q ∘ f) x ∈ points := by
    intro x hx
    obtain ⟨z, hz, h⟩ := cover (q (f x)) ⟨⟨x, rfl⟩, ⟨f x, hx, rfl⟩⟩
    rw [singleton z hz, AddSubgroup.mem_bot, sub_eq_zero] at h
    change q (f x) ∈ points
    rw [h]
    exact hz
  exact stollBound (q ∘ f) _ points support order degree rank homRank c hc hr ggk
    centres (fun x hx => pullback _ (centres x hx) x rfl) positive total

theorem commonZeros_torsion [CharZero K] (Γ : AddSubgroup A) (f : X → A)
    (q : A →+ Y) (L : A →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (x : X) (n : ℕ) (hn : 0 < n) (torsion : n • q (f x) = 0) :
    x ∈ commonZeros Γ f L K := by
  rw [commonZeros_eq]
  have hm : L (n • f x) ∈ Submodule.span K (L '' (Γ : Set A)) :=
    kernel _ (by rw [map_nsmul, torsion])
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul K] at hm
  have hs := (Submodule.span K (L '' (Γ : Set A))).smul_mem (n : K)⁻¹ hm
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at hs
  exact hs

theorem commonZeros_infinite [CharZero K] (Γ : AddSubgroup A) (f : X → A)
    (q : A →+ Y) (L : A →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (fills : Function.Surjective (q ∘ f))
    (infinite : {y : Y | ∃ n : ℕ, 0 < n ∧ n • y = 0}.Infinite) :
    (commonZeros Γ f L K).Infinite := by
  apply stollThreshold (q ∘ f) _ _ infinite fills
  rintro x ⟨n, hn, h⟩
  exact commonZeros_torsion Γ f q L kernel x n hn h

end Q484.Curve
