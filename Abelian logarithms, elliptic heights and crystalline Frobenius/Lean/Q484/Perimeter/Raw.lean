import Q484.Perimeter.Conclusion

namespace Q484.Perimeter
open Q484.Spectral (cartesianLength)
open scoped Classical
noncomputable section

/-- The unscaled price laws of a spectral space, restricted to nonzero
tensors and injective finite placements. The arbitrary output at zero
is never compared. The second law identifies the price after adjoining
one-dimensional legs to the binary diagonal. -/
structure Raw (𝕜 : Type) [Field 𝕜] (Δ : Set (ℝ × ℝ) → ℝ) where
  cost : ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ) (D : S → Type)
    [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ
  mono : ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ), Function.Injective p →
    ∀ (D E : S → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
      (M : ∀ i, Matrix (D i) (E i) 𝕜) (V : (∀ i, E i) → 𝕜),
      V ≠ 0 → Scalar.contractSites M V ≠ 0 →
      cost S p D (Scalar.contractSites M V) ≤ cost S p E V
  binary : ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ), Function.Injective p →
    ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
      (Scalar.fullDiagonal I (Fin 2)) = Δ (p '' I)

namespace Raw
variable {𝕜 : Type} [Field 𝕜] {Δ : Set (ℝ × ℝ) → ℝ} (R : Raw 𝕜 Δ)

private theorem binary_nonzero {S : Type} (I : Set S) :
    Scalar.fullDiagonal (𝕜 := 𝕜) I (Fin 2) ≠ 0 := by
  intro h
  have e := congrFun h (fun _ _ => 0)
  rw [Scalar.fullDiagonal, ite_eq_left ⟨0, fun _ _ => rfl⟩] at e
  exact one_ne_zero e

include R in
theorem restrict [CharZero 𝕜] {S : Type} [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (I J : Set S) (hi : I.Nonempty) (h : I ⊆ J) :
    Δ (p '' I) ≤ Δ (p '' J) := by
  have hM := Scalar.discard_fullDiagonal (𝕜 := 𝕜) I J h hi
  have hV := R.mono S p hp _ _ (Scalar.discardMatrix I J h)
    (Scalar.fullDiagonal J (Fin 2)) (binary_nonzero J)
    (by rw [hM]; exact binary_nonzero I)
  rwa [hM, R.binary S p hp I hi, R.binary S p hp J (hi.mono h)] at hV

include R in
theorem positive [CharZero 𝕜] (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    (t : Set (ℝ × ℝ)) (ht : t.Finite) (hn : t.Nontrivial) : 0 < Δ t := by
  obtain ⟨a,ha,b,hb,hab⟩ := hn
  let _ := ht.fintype
  let p : ↥t → ℝ × ℝ := Subtype.val
  let u : ↥t := ⟨a,ha⟩
  let v : ↥t := ⟨b,hb⟩
  have h := R.restrict p Subtype.val_injective {u,v} Set.univ
    (Set.insert_nonempty _ _) (Set.subset_univ _)
  have hr : Set.range p = t := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact i.property
    · intro hy
      exact ⟨⟨y,hy⟩,rfl⟩
  rw [Set.image_univ, hr, Set.image_insert_eq, Set.image_singleton, pair] at h
  apply lt_of_lt_of_le _ h
  change 0 < cartesianLength a b
  unfold cartesianLength
  apply Real.sqrt_pos.mpr
  by_cases e : a.1 = b.1
  · have e' : a.2 ≠ b.2 := fun f => hab (Prod.ext e f)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr e'))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) (sq_nonneg _)

def represents (G : Scalar.WholePlane 𝕜 Δ) : Prop :=
  ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) (D : S → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → 𝕜), V ≠ 0 →
    R.cost S p D V = Δ (Set.range p) *
      (Real.log ((G.atSites S p hp ap).value D V) / Real.log 2)

theorem bits (G : Scalar.WholePlane 𝕜 Δ) (rep : R.represents G) : G.bits := by
  intro S inst dec p hp ap I hi
  exact (rep S p hp ap _ _ (binary_nonzero I)).symm.trans (R.binary S p hp I hi)

theorem perimeter [CharZero 𝕜] (G : Scalar.WholePlane 𝕜 Δ) (rep : R.represents G)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) : ExternalFlatPrice Δ :=
  perimeter_of_bits G (R.bits G rep) (R.positive pair) pair
end Raw
end
end Q484.Perimeter

#print axioms Q484.Perimeter.Raw.positive
#print axioms Q484.Perimeter.Raw.perimeter
