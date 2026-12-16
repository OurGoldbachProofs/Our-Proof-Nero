import Q484.AddChange.LetterEnvelope

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.AddChange
open Q484.Geometry Q484.Smooth Q484.Readout Q484.Local
set_option maxHeartbeats 2400000

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)

/-- The source index can include the inverse shift of each frequency.
The auxiliary predicate retains every simultaneous conjugate decomposition. -/
theorem letterFamily {W Y : Type}
    (I : FullGrid (Fin n) N → Ideal (𝓞 L))
    (A : FullGrid (Fin n) N → InfinitePlace L → ℝ) (bits D a b₀ J m₀ : ℕ)
    {B δ₀ r M₁ Hf Ha : ℝ} (hb : 0 < b₀) (hr : 0 < r) (hr' : r ≤ 1)
    (hM : 1 ≤ M₁) (hB : 0 ≤ B) (hI : ∀ x, I x ≠ ⊥)
    (hf : ∀ x, normalizedLogNorm (I x) ≤ Hf)
    (ha : ∀ x v, 0 ≤ A x v) (hc : ∀ x, coefficientCost ∅ (fun _ => 0) (A x) ≤ Ha)
    (hh : ∀ x (v : InfinitePlace L), rowHeight C Q label x v.embedding ≤ 2 * Real.exp (A x v))
    (source : W → Y → FullGrid (Fin n) N)
    (δ : W → ℂ) (hδ : ∀ w, ‖δ w‖ ≤ δ₀)
    (extra : W → Matrix Y Y L → Prop)
    (h : ∀ w, ∃ U : Matrix Y Y L,
      (∀ y z, IdealClears (letterIdeal (I (source w y)) bits D a b₀ J) (U y z)) ∧
      (∀ (ψ : L →+* ℂ) y z, ‖ψ (U y z)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
          (B * Real.exp ‖δ w‖ + 2 / (2 : ℝ)^bits)) *
        ((rowHeight C Q label (source w y) ψ * 2 ^ n)^D /
          rowGridRadius C Q label (source w y) ψ r M₁ m₀ ^ J)) ∧
      extra w U) :
    ∃ U : W → Matrix Y Y L, (∀ w, extra w (U w)) ∧
      ∀ x, jointEnvelope (K := L)
        (fun q => ∃ w y z, source w y = x ∧ U w y z = q)
        (letterCost bits D a b₀ J n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
          m₀ B δ₀ r M₁ Hf Ha) := by
  choose U clear bound hex using h
  refine ⟨U,hex,fun x => ?_⟩
  apply letterEnvelope C Q label x (I x) (A x) bits D a b₀ J m₀
    hb hr hr' hM hB (hI x) (hf x) (ha x) (hc x) (hh x)
  · rintro _ ⟨w,y,z,rfl,rfl⟩
    exact clear w y z
  · rintro ψ _ ⟨w,y,z,rfl,rfl⟩
    exact ⟨δ w,hδ w,bound w ψ y z⟩

end Q484.AddChange
