import Q484.Stopping.MovingTests
import Q484.Stopping.ScalarPool

namespace Q484.Stopping
open scoped Classical
open Finset

theorem prime_tests_scaled {κ G : Type} [Fintype κ] [Group G] [Fintype G]
    (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (hm : ∃ v ∈ equationSpace ℂ F, T v ∉ equationSpace ℂ F)
    (R M d : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ d)
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (hc : 2 * d ≤ pool.card) (hne : pool.Nonempty)
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    [∀ p : ↥pool, Fintype (B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)]
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (hρ : ∀ p : ↥pool, ∃ (g : G) (c : ZMod p.val), ∀ v : κ → ZMod p.val,
      (A.map (Int.castRingHom (ZMod p.val))).mulVec v = c • ρ p g v)
    {r k : ℕ} {b x c a D : ℝ} (size : 8 * (r * k) ≤ pool.card)
    (low : ∀ p ∈ pool, b ≤ 1 / (p : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r) :
    ∃ u : Finset ↥pool, u.Nonempty ∧
      (∀ i ∈ u, (univ : Finset G).card ≤ 2 * (univ.filter (fun g =>
        movesAt (fun p : ↥pool => reducedEquationLattice p.val F) ρ g i)).card) ∧
      (∀ g ∈ (univ : Finset G), u.card ≤ 4 * (u.filter
        (movesAt (fun p : ↥pool => reducedEquationLattice p.val F) ρ g)).card →
        successThreshold c a D (Fintype.card (∀ p : ↥pool,
          B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)) ≤
          (univ.filter (complementEvent (fun p : ↥pool => reducedEquationLattice p.val F)
            B h ρ r g)).card) := by
  have hp (p : ℕ) (hmem : p ∈ pool) : p.Prime :=
    (inferInstance : Fact (⟨p,hmem⟩ : ↥pool).val.Prime).out
  obtain ⟨t,ht,hs,hmv⟩ := scalarMovement_pool F A T hT hm R M d hR hA hsize pool hp hc hne
  refine moving_tests (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ t ht
    (by simpa using hs) ?_ (by simpa using size) ?_ h0 h1 hx budget
  · intro p hpt
    obtain ⟨v,hv,hn⟩ := hmv p hpt
    obtain ⟨g,z,hg⟩ := hρ p
    refine ⟨g,?_⟩
    unfold movesAt
    intro he
    apply hn
    rw [hg v]
    apply (reducedEquationLattice p.val F).smul_mem
    change (reducedEquationLattice p.val F).map (ρ p g).toLinearMap = reducedEquationLattice p.val F at he
    rw [← he]
    exact ⟨v,hv,rfl⟩
  · intro p
    rw [ZMod.card]
    exact low p.val p.property

theorem prime_tests {κ G : Type} [Fintype κ] [Group G] [Fintype G]
    (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (hm : ∃ v ∈ equationSpace ℂ F, T v ∉ equationSpace ℂ F)
    (R M d : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ d)
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (hc : 2 * d ≤ pool.card) (hne : pool.Nonempty)
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
    [∀ p : ↥pool, Fintype (B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)]
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val)))
    (hρ : ∀ p : ↥pool, ∃ g : G, ∀ v : κ → ZMod p.val,
      ρ p g v = (A.map (Int.castRingHom (ZMod p.val))).mulVec v)
    {r k : ℕ} {b x c a D : ℝ} (size : 8 * (r * k) ≤ pool.card)
    (low : ∀ p ∈ pool, b ≤ 1 / (p : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r) :
    ∃ u : Finset ↥pool, u.Nonempty ∧
      (∀ i ∈ u, (univ : Finset G).card ≤ 2 * (univ.filter (fun g =>
        movesAt (fun p : ↥pool => reducedEquationLattice p.val F) ρ g i)).card) ∧
      (∀ g ∈ (univ : Finset G), u.card ≤ 4 * (u.filter
        (movesAt (fun p : ↥pool => reducedEquationLattice p.val F) ρ g)).card →
        successThreshold c a D (Fintype.card (∀ p : ↥pool,
          B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)) ≤
          (univ.filter (complementEvent (fun p : ↥pool => reducedEquationLattice p.val F)
            B h ρ r g)).card) := by
  refine prime_tests_scaled F A T hT hm R M d hR hA hsize pool hc hne B h ρ ?_
    size low h0 h1 hx budget
  intro p
  obtain ⟨g,hg⟩ := hρ p
  exact ⟨g,1,fun v => by rw [one_smul, hg]⟩

end Q484.Stopping
