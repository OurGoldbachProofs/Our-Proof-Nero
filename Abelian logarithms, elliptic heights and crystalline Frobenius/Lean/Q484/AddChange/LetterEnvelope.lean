import Q484.AddChange.LetterSum
import Q484.AddChange.LetterIdeal
import Q484.AddChange.LetterArch
import Q484.AddChange.IdealEnvelope

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.AddChange
open Q484.Geometry Q484.Smooth Q484.Readout Q484.Local
set_option maxHeartbeats 2400000

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)

noncomputable def letterCost (bits D a b₀ J n card m₀ : ℕ) (B δ₀ r M₁ Hf Ha : ℝ) :=
  (bits * Real.log 2 + (D + (a : ℝ) * J) * Hf +
    J * Real.log (b₀ : ℝ) + J * Real.log (J : ℝ)) +
  (letterArchCost D J bits n card m₀ B δ₀ r M₁ + ((D : ℝ) + J * m₀) * Ha)

theorem letterEnvelope (x : FullGrid (Fin n) N)
    (I : Ideal (𝓞 L)) (A : InfinitePlace L → ℝ) (bits D a b₀ J m₀ : ℕ)
    {B δ₀ r M₁ Hf Ha : ℝ} (hb : 0 < b₀) (hr : 0 < r) (hr' : r ≤ 1)
    (hM : 1 ≤ M₁) (hB : 0 ≤ B) (hI : I ≠ ⊥) (hf : normalizedLogNorm I ≤ Hf)
    (ha : ∀ v, 0 ≤ A v) (hc : coefficientCost ∅ (fun _ => 0) A ≤ Ha)
    (hh : ∀ v : InfinitePlace L, rowHeight C Q label x v.embedding ≤ 2 * Real.exp (A v))
    (family : L → Prop)
    (clear : ∀ z, family z → IdealClears (letterIdeal I bits D a b₀ J) z)
    (bound : ∀ (ψ : L →+* ℂ) z, family z → ∃ δ : ℂ, ‖δ‖ ≤ δ₀ ∧ ‖ψ z‖ ≤
      (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
       (B * Real.exp ‖δ‖ + 2 / (2 : ℝ)^bits)) *
      ((rowHeight C Q label x ψ * 2 ^ n)^D / rowGridRadius C Q label x ψ r M₁ m₀ ^ J)) :
    jointEnvelope family (letterCost bits D a b₀ J n
      (Fintype.card (Unit ⊕ (Option (Fin n) × ρ))) m₀ B δ₀ r M₁ Hf Ha) := by
  obtain ⟨hne,hcost⟩ := letterIdeal_bounds hI hf bits D a b₀ J hb
  let U := letterArchCost D J bits n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
    m₀ B δ₀ r M₁
  have hu : 0 ≤ U := letterArchCost_nonneg _ _ _ _ _ _ _ _ _ _ hB hr hr' hM
  have hd : 0 ≤ (D:ℝ) + J * m₀ := by positivity
  let w := fun v => U + ((D:ℝ) + J * m₀) * A v
  have hw (v : InfinitePlace L) (z : L) (hz : family z) :
      ‖v.embedding z‖ ≤ Real.exp (w v) := by
    obtain ⟨δ,hδ,hz'⟩ := bound v.embedding z hz
    exact hz'.trans (letterArch C Q label x v.embedding D J bits m₀
      (ha v) (hh v) hr hr' hM hB hδ)
  exact (ideal_joint_envelope _ hne family clear w
    (fun v => add_nonneg hu (mul_nonneg hd (ha v))) hw).mono
    (fun _ h => h) (add_le_add hcost (letterSum A hc U _ hd))

end Q484.AddChange
