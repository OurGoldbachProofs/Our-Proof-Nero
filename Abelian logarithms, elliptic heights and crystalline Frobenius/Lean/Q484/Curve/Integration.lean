import Mathlib

namespace Q484.Curve

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]
  {V : Type*} [AddCommGroup V] [Module K V]

def logPreimage (Γ : AddSubgroup A) (L : A →+ V) (k : Type*) [Field k]
    [Module k V] : Set A :=
  {x | L x ∈ Submodule.span k (L '' (Γ : Set A))}

def divisionSet (Γ : AddSubgroup A) : Set A :=
  {x | ∃ b : ℕ, 0 < b ∧ b • x ∈ Γ}

theorem division_le_log [CharZero K] (Γ : AddSubgroup A) (L : A →+ V) :
    divisionSet Γ ⊆ logPreimage Γ L K := by
  rintro x ⟨b, hb, h⟩
  have hm : L (b • x) ∈ Submodule.span K (L '' (Γ : Set A)) :=
    Submodule.subset_span ⟨_, h, rfl⟩
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul K] at hm
  have hn : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hs := (Submodule.span K (L '' (Γ : Set A))).smul_mem (b : K)⁻¹ hm
  rw [inv_smul_smul₀ hn] at hs
  exact hs

-- §12, last paragraph of the counterexample. The arithmetic inputs still
-- needed are a rational point of infinite order, the geometric CM action,
-- and conjugation fixing rational points and reversing the CM action.
theorem cm_not_divisible (Γ : AddSubgroup A) (I c : A →+ A) (T : A)
    (fixed : ∀ x ∈ Γ, c x = x) (reverse : c (I T) = -I T)
    (square : I (I T) = -T)
    (infinite : ∀ b : ℕ, 0 < b → b • T ≠ 0) :
    I T ∉ divisionSet Γ := by
  rintro ⟨b, hb, h⟩
  have he := fixed _ h
  rw [map_nsmul, reverse, smul_neg] at he
  have hz : (b + b) • I T = 0 := by
    rw [add_smul]
    exact neg_eq_iff_add_eq_zero.mp he
  have hi := congrArg I hz
  rw [map_nsmul, square, smul_neg, map_zero, neg_eq_zero] at hi
  exact infinite (b + b) (by omega) hi

theorem cm_strict [CharZero K] (Γ : AddSubgroup A) (I c : A →+ A) (T : A)
    (hT : T ∈ Γ) (fixed : ∀ x ∈ Γ, c x = x) (reverse : c (I T) = -I T)
    (square : I (I T) = -T)
    (infinite : ∀ b : ℕ, 0 < b → b • T ≠ 0)
    (L : A →+ V) (i : K) (scalar : L (I T) = i • L T) :
    divisionSet Γ ⊂ logPreimage Γ L K := by
  refine ⟨division_le_log Γ L, fun h => cm_not_divisible Γ I c T fixed reverse square infinite (h ?_)⟩
  change L (I T) ∈ Submodule.span K (L '' (Γ : Set A))
  rw [scalar]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT, rfl⟩)

theorem in_logPreimage_iff_rank [FiniteDimensional K V]
    (Γ : AddSubgroup A) (L : A →+ V) (x : A) :
    x ∈ logPreimage Γ L K ↔
      Module.finrank K (Submodule.span K (L '' (Γ : Set A))) =
        Module.finrank K (Submodule.span K (insert (L x) (L '' (Γ : Set A)))) := by
  have inc : Submodule.span K (L '' (Γ : Set A)) ≤
      Submodule.span K (insert (L x) (L '' (Γ : Set A))) :=
    Submodule.span_mono (Set.subset_insert _ _)
  constructor
  · intro hx
    have rev : Submodule.span K (insert (L x) (L '' (Γ : Set A))) ≤
        Submodule.span K (L '' (Γ : Set A)) := by
      apply Submodule.span_le.mpr
      rintro y (rfl | hy)
      · exact hx
      · exact Submodule.subset_span hy
    rw [le_antisymm inc rev]
  · intro he
    change L x ∈ Submodule.span K (L '' (Γ : Set A))
    rw [Submodule.eq_of_le_of_finrank_eq inc he]
    exact Submodule.subset_span (Set.mem_insert _ _)

theorem common_preimage {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional K V] [FiniteDimensional F W]
    (Γ : AddSubgroup A) (L : A →+ V) (M : A →+ W)
    (base : Module.finrank K (Submodule.span K (L '' (Γ : Set A))) =
      Module.finrank F (Submodule.span F (M '' (Γ : Set A))))
    (aug : ∀ x, Module.finrank K (Submodule.span K (insert (L x) (L '' (Γ : Set A)))) =
      Module.finrank F (Submodule.span F (insert (M x) (M '' (Γ : Set A))))) :
    logPreimage Γ L K = logPreimage Γ M F := by
  ext x
  rw [in_logPreimage_iff_rank, in_logPreimage_iff_rank, base, aug]

end Q484.Curve
