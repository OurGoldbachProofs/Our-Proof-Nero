import Q473Plus.Exact.ColumnBasisNormalized
import Q473Plus.FixedLaw
import Q473Plus.Exact.ColumnBasisIntegral


namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology
variable {p g d : ℕ} [Fact p.Prime]

def RankedSpectrum {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (p m : ℕ) : Prop :=
  ∃ (a : ℕ → Fin (2*A.dim) → ℕ) (r : Fin (2*A.dim) → ℚ)
    (b : Fin (2*A.dim) → ℕ → ℚ) (q : ℕ), 0 < q ∧
    (∀ j, Function.Periodic (b j) q) ∧
    (∀ h, Monotone (a h)) ∧ (∀ j, 0 ≤ r j) ∧
    Fintype.card {j // 0 < r j} = m ∧
    ∀ᶠ h in atTop, Nonempty (PrimaryTower A p h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
      ∀ j, (a h j : ℚ) = r j * 2^h + b j h

theorem ranked_normalized (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    {S : Type} [Finite S]
    (A U : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p])
    (ua : U * A = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin (2*g) → ℤ)
    (r : Fin (2*g) → ℚ) (b : S → Fin (2*g) → ℚ)
    (hr : Monotone r) (pos : ∀ j, 0 ≤ r j)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (L : S → Submodule ℤ_[p] (Fin (2*g) → ℚ_[p]))
    (norm : ∀ᶠ n in atTop,
      ((integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-e n j)) * U)).restrictScalars
            ℤ_[p]) = L (phase n)) :
    RankedSpectrum i.variety p (Fintype.card {j // 0 < r j}) := by
  obtain ⟨a,c,ha,hg,hc,he⟩ :=
    spectrum_of_normalized_lattices analytic i A U ua phase hq cycle e r b hr law L norm
  unfold RankedSpectrum
  rw [i.dimension]
  exact ⟨a,r,c,q,hq,hc,ha,pos,rfl,he.mono (fun n hn => ⟨hg n,hn⟩)⟩

end Q473Plus
