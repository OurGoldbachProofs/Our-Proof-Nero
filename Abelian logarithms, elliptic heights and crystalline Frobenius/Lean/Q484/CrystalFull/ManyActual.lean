import Q484.CrystalFull.ManyPool
import Q484.CrystalFull.ManyQuotient

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Stopping Finset
open scoped Classical
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

set_option maxHeartbeats 1200000 in
theorem reduction_from_tate_counts {h : ℕ}
    (F : Set (Words σ h → ℤ)) (l n : ℕ) (hd : Fintype.card (Words σ h) ≤ 2^n)
    (hf : ∀ f ∈ F, ∀ i, |f i| ≤ (2:ℤ)^l)
    (tests : Finset (Fin 5 → ℤ)) (P : Nat.Primes → Prop)
    (pool : Finset ℕ) [inst : ∀ p : ↥pool, Fact p.val.Prime]
    (hgood : ∀ p : ↥pool, P ⟨p.val,(inst p).out⟩)
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (Words σ h → ZMod p.val))
    [∀ p : ↥pool, Fintype (B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)]
    (hc : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (T : ℕ)
    (cost : testMass σ h tests * (2^l * 2^((n+l)*Fintype.card (Words σ h)+1)) ≤ 2^T)
    (many : 2 * ((n+l)*Fintype.card (Words σ h) +
      ((n+l)*Fintype.card (Words σ h) + T)) ≤ pool.card)
    (hne : pool.Nonempty)
    {r k : ℕ} {b x c a D : ℝ} (size : 8 * (r * k) ≤ pool.card)
    (low : ∀ p ∈ pool, b ≤ 1 / (p : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r)
    (upper : letI := poolFintype d h pool
             let W := fun p : ↥pool => reducedEquationLattice p.val F
             let Z := ∀ p : ↥pool, B p →ₗ[ZMod p.val] W p
             ∀ z : Z, 3 * (Fintype.card Z *
               (univ.filter (fun g => complementEvent W B hc (poolAction d h pool) r g z)).card) <
               Fintype.card (poolGalois d h pool).range * successThreshold c a D (Fintype.card Z)) :
    Nonempty (ReductionWindow d P h (equationSpace ℂ F) tests) := by
  letI := poolFintype d h pool
  refine reduction_from_complements d F l n hd hf tests P pool hgood B hc
    (poolAction d h pool) ?_ T cost many hne size low h0 h1 hx budget upper
  intro p g
  obtain ⟨t,ht⟩ := poolAction_agree d h pool g
  exact ⟨t,ht p⟩

end
end Q484.CrystalFull
