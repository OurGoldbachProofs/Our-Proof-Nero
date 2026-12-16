import Mathlib

namespace Q484.Curve

open Module

variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]

/-- A normalized vector of smallest support is fixed by every automorphism.
This form of descent also applies to an infinite algebraic extension. -/
theorem rational_vector_of_stable {ι : Type*} [Fintype ι]
    (fixed : ∀ z : K, (∀ σ : K ≃ₐ[ℚ] K, σ z = z) → ∃ q : ℚ, algebraMap ℚ K q = z)
    (V : Submodule K (ι → K))
    (stable : ∀ (σ : K ≃ₐ[ℚ] K) v, v ∈ V → σ ∘ v ∈ V)
    (hne : V ≠ ⊥) :
    ∃ v ∈ V, v ≠ 0 ∧ ∃ q : ι → ℚ, v = algebraMap ℚ K ∘ q := by
  classical
  let supp := fun v : ι → K => Finset.univ.filter (fun i => v i ≠ 0)
  have hex : ∃ n : ℕ, ∃ v ∈ V, v ≠ 0 ∧ (supp v).card = n := by
    obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨_, v, hv, hn, rfl⟩
  obtain ⟨v, hv, hn, hs⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  change v i ≠ 0 at hi
  let u := (v i)⁻¹ • v
  have hu : u ∈ V := V.smul_mem _ hv
  have hui : u i = 1 := by simp [u, hi]
  have invariant (σ : K ≃ₐ[ℚ] K) : σ ∘ u = u := by
    by_contra h
    let w := σ ∘ u - u
    have hw : w ∈ V := V.sub_mem (stable σ _ hu) hu
    have hw0 : w ≠ 0 := sub_ne_zero.mpr h
    have hlt : supp w ⊂ supp v := by
      constructor
      · intro j hj
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro hj0
        exact hj (by simp [w, u, hj0])
      · intro hsub
        have hw' := hsub (show i ∈ supp v by simp [supp, hi])
        simp [supp, w, hui] at hw'
    have hmin := Nat.find_min' hex (show ∃ a ∈ V, a ≠ 0 ∧ (supp a).card = (supp w).card
      from ⟨w, hw, hw0, rfl⟩)
    exact (Finset.card_lt_card hlt).not_ge (hs.le.trans hmin)
  choose q hq using fun j => fixed (u j) (fun σ => congrFun (invariant σ) j)
  refine ⟨u, hu, ?_, q, funext fun j => (hq j).symm⟩
  intro h
  simp [h] at hui

private theorem zero_of_preserved_projection {E : Type*} [AddCommGroup E] [Module L E]
    [FiniteDimensional L E] (W U : Submodule L E)
    (h : finrank L (W.map U.mkQ) = finrank L W) (x : E) (hx : x ∈ W) (hu : x ∈ U) :
    x = 0 := by
  let f := U.mkQ.comp W.subtype
  have hr : LinearMap.range f = W.map U.mkQ := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have hdim := f.finrank_range_add_finrank_ker
  rw [hr, h] at hdim
  have hzero : finrank L (LinearMap.ker f) = 0 :=
    Nat.add_left_cancel (hdim.trans (Nat.add_zero _).symm)
  have hk : LinearMap.ker f = ⊥ :=
    Submodule.eq_of_le_of_finrank_eq (bot_le : ⊥ ≤ LinearMap.ker f) (by simp [hzero]) |>.symm
  have hm : (⟨x, hx⟩ : W) ∈ LinearMap.ker f := (Submodule.Quotient.mk_eq_zero U).mpr hu
  rw [hk] at hm
  exact congrArg Subtype.val (show (⟨x, hx⟩ : W) = 0 from hm)

/-- §11, lines 4171–4178, used in §12, line 4355. Projecting a low-rank
logarithm space modulo a rational line preserves rank, so that line
meets the space trivially. -/
theorem low_factor_zero {ι : Type*} [Fintype ι]
    (fixed : ∀ z : K, (∀ σ : K ≃ₐ[ℚ] K, σ z = z) → ∃ q : ℚ, algebraMap ℚ K q = z)
    (V : Submodule K (ι → K)) (W : Submodule L (ι → L)) (r : ℕ)
    (stable : ∀ (σ : K ≃ₐ[ℚ] K) v, v ∈ V → σ ∘ v ∈ V)
    (compare : ∀ v, v ∈ V ↔ algebraMap K L ∘ v ∈ W)
    (rank : finrank L W = min r (Fintype.card ι))
    (project : ∀ v : ι → K, v ≠ 0 → (∃ q : ι → ℚ, v = algebraMap ℚ K ∘ q) →
      finrank L (W.map (Submodule.span L {algebraMap K L ∘ v}).mkQ) =
        min r (Fintype.card ι - 1))
    (low : r < Fintype.card ι) : V = ⊥ := by
  by_contra h
  obtain ⟨v, hv, hn, hq⟩ := rational_vector_of_stable fixed V stable h
  let U := Submodule.span L {algebraMap K L ∘ v}
  have he : finrank L (W.map U.mkQ) = finrank L W := by
    unfold U
    rw [project v hn hq, rank, min_eq_left (Nat.le_sub_one_of_lt low), min_eq_left low.le]
  have hz := zero_of_preserved_projection W U he _ ((compare v).mp hv)
    (Submodule.subset_span (Set.mem_singleton _))
  apply hn
  ext j
  apply (algebraMap K L).injective
  simpa using congrFun hz j

/-- The tangent space of a subproduct, in coordinates of the isogeny. -/
def factorSpace {I : Type*} (K : Type*) [Field K] (ι : I → Type*) (s : Set I) :
    Submodule K (∀ i, ι i → K) where
  carrier := {x | ∀ i, i ∉ s → x i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro x y hx hy i hi
    simp only [Pi.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro a x hx i hi
    simp only [Pi.smul_apply, hx i hi, smul_zero]

/-- §12, lines 4350–4355. Each index corresponds to one simple factor,
including repeated copies. The isogeny supplies the product coordinates,
the subproduct Lie spaces and the factorwise comparison. -/
theorem high_factors {I : Type*} (ι : I → Type*) [∀ i, Fintype (ι i)] (r : I → ℕ)
    (fixed : ∀ z : K, (∀ σ : K ≃ₐ[ℚ] K, σ z = z) → ∃ q : ℚ, algebraMap ℚ K q = z)
    (V H : Submodule K (∀ i, ι i → K)) (W : ∀ i, Submodule L (ι i → L))
    (A : ∀ i, Submodule K (ι i → K))
    (product : ∀ x, x ∈ V ↔ ∀ i, x i ∈ A i)
    (stable : ∀ i (σ : K ≃ₐ[ℚ] K) v, v ∈ A i → σ ∘ v ∈ A i)
    (compare : ∀ i v, v ∈ A i ↔ algebraMap K L ∘ v ∈ W i)
    (rank : ∀ i, finrank L (W i) = min (r i) (Fintype.card (ι i)))
    (project : ∀ i, ∀ v : ι i → K, v ≠ 0 → (∃ q : ι i → ℚ, v = algebraMap ℚ K ∘ q) →
      finrank L ((W i).map (Submodule.span L {algebraMap K L ∘ v}).mkQ) =
        min (r i) (Fintype.card (ι i) - 1))
    (isLie : Submodule K (∀ i, ι i → K) → Prop)
    (subproducts : ∀ s : Set I, isLie (factorSpace K ι s))
    (contained : H ≤ V) (maximal : ∀ U, isLie U → U ≤ V → U ≤ H) :
    V = H ∧ H = factorSpace K ι {i | Fintype.card (ι i) ≤ r i} ∧
      ((∀ i, r i < Fintype.card (ι i)) → V = ⊥) := by
  have eq : V = factorSpace K ι {i | Fintype.card (ι i) ≤ r i} := by
    ext x
    rw [product]
    constructor
    · intro hx i hi
      have low : r i < Fintype.card (ι i) := lt_of_not_ge hi
      have h := hx i
      rw [low_factor_zero fixed (A i) (W i) (r i) (stable i) (compare i)
        (rank i) (project i) low] at h
      exact h
    · intro hx i
      by_cases h : Fintype.card (ι i) ≤ r i
      · have full : W i = ⊤ := by
          apply Submodule.eq_of_le_of_finrank_eq le_top
          rw [rank, min_eq_right h, finrank_top, Module.finrank_pi]
        rw [compare, full]
        exact Submodule.mem_top
      · rw [hx i h]
        exact (A i).zero_mem
  have hVH := le_antisymm (maximal V (by rw [eq]; exact subproducts _) le_rfl) contained
  refine ⟨hVH, hVH.symm.trans eq, ?_⟩
  intro low
  rw [eq]
  apply bot_unique
  intro x hx
  change x = 0
  exact funext fun i => hx i (not_le.mpr (low i))

end Q484.Curve
