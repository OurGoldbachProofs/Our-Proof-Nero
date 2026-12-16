import Q473Plus.Exact.QuotientSpectrum
import Q473Plus.Exact.ColumnBasisIntegral


namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology
variable {p g d : ℕ} [Fact p.Prime]

theorem spectrum_of_normalized_lattices (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    {S : Type} [Finite S]
    (A U : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p])
    (ua : U * A = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin (2*g) → ℤ)
    (r : Fin (2*g) → ℚ) (b : S → Fin (2*g) → ℚ)
    (hr : Monotone r)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (L : S → Submodule ℤ_[p] (Fin (2*g) → ℚ_[p]))
    (norm : ∀ᶠ n in atTop,
      ((integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-e n j)) * U)).restrictScalars
            ℤ_[p]) = L (phase n)) :
    ∃ (a : ℕ → Fin (2*g) → ℕ) (c : Fin (2*g) → ℕ → ℚ),
      (∀ n, Monotone (a n)) ∧
      (∀ n, Nonempty (PrimaryTower i.variety p n ≃+ (∀ j, ZMod (p ^ a n j)))) ∧
      (∀ j, Function.Periodic (c j) q) ∧
      ∀ᶠ n in atTop, ∀ j, (a n j : ℚ) = r j * 2^n + c j n := by
  classical
  let P := fun s => ∃ B V : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p],
    B * V = 1 ∧ L s = columnLattice B
  have pick (s : S) : ∃ B V : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p],
      B * V = 1 ∧ (P s → L s = columnLattice B) := by
    by_cases h : P s
    · obtain ⟨B,V,bv,hl⟩ := h
      exact ⟨B,V,bv,fun _ => hl⟩
    · exact ⟨1,1,one_mul _,fun hp => (h hp).elim⟩
  choose B V bv hc using pick
  refine spectrum_of_columns analytic i (fun _ => A) B (fun _ => U) V
    (fun _ => ua) bv phase hq cycle e r b hr law ?_
  have h := phaseColumnForm phase A U (mul_eq_one_comm.mp ua) e
    (fun n => (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
      (actualCoordinates analytic p i)).range n).map integralInclusion) B
  apply Eventually.mono (h ?_) (fun n hn => hn.symm)
  filter_upwards [norm] with n hn
  refine hn.trans (hc (phase n) ?_)
  unfold P
  rw [← hn]
  exact columnBasis_normalized _ (primaryFullRank i.variety (actualCoordinates analytic p i) n)
    A U ua (fun j => -e n j)

end Q473Plus
