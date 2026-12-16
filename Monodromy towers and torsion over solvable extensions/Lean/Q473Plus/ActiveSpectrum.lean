import Q473Plus.ActiveCoordinates
import Q473Plus.Exact.ColumnBasisGeneratorSpectrum
import Q473Plus.FixedLaw

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology

variable {p g d : ℕ} [Fact p.Prime]

theorem active_spectrum (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    {S I J : Type} [Finite S] [Fintype I] [Finite J]
    (A U : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p]) (ua : U * A = 1)
    (u : ℕ → S) {q : ℕ} (hq : 0 < q) (cycle : ∀ᶠ n in atTop, u (n+q) = u n)
    (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : I → ℕ → ℚ)
    (pos : ∀ k, 0 ≤ ρ k) (per : ∀ k, Function.Periodic (β k) q)
    (depth : ∀ k, ∀ᶠ n in atTop, (D n k : ℚ) = ρ k * 2^n + β k n)
    (T : Fin (2*g) → Finset I) (ht : ∀ j, (T j).Nonempty)
    (sorted : Monotone (fun j => (T j).inf' (ht j) ρ))
    (v : S → J → I → Fin (2*g) → ℚ_[p]) (t : I → Fin (2*g))
    (active : ∀ k, k ∈ T (t k))
    (gen : ∀ᶠ n in atTop, (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range fun j => ∑ k, (p : ℚ_[p]) ^ D n k • v (u n) j k))
    (support : ∀ s j k l, (U *ᵥ v s j k) l ≠ 0 → T l = T (t k))
    (W : Submodule ℤ_[p] (Fin (2*g) → ℚ_[p])) (hw : (W : Set (Fin (2*g) → ℚ_[p])) ∈ 𝓝 0)
    (inside : ∀ᶠ n in atTop, W ≤
      ((integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-((T j).inf' (ht j) (D n)))) * U)).restrictScalars
            ℤ_[p])) :
    LocalSpectrum i.variety p := by
  obtain ⟨phase,b,c,hp,hu,hd,hc⟩ := active_refinement u hq cycle D ρ β per depth T ht
  let e (n : ℕ) (j : Fin (2*g)) := (T j).inf' (ht j) (D n)
  let r (j : Fin (2*g)) := (T j).inf' (ht j) ρ
  have inc (k : I) : r (t k) ≤ ρ k := Finset.inf'_le _ (active k)
  have scale : ∀ᶠ n in atTop, ∀ j k l, (U *ᵥ v (phase n).1 j k) l ≠ 0 →
      e n l = e n (t k) := by
    apply Eventually.of_forall
    intro n j k l h
    unfold e
    simp only [support _ _ _ _ h]
  obtain ⟨a,z,ha,hg,hz,he⟩ := spectrum_of_generators analytic i A U ua phase hq hp e r c
    sorted hc (fun s => v s.1) t D ρ b inc hd (by simpa only [hu] using gen) scale W hw inside
  unfold LocalSpectrum
  rw [i.dimension]
  exact ⟨a,r,z,q,hq,hz,ha,fun j => Finset.le_inf' (ht j) _ (fun k _ => pos k),
    he.mono (fun n hn => ⟨hg n,hn⟩)⟩
end Q473Plus
