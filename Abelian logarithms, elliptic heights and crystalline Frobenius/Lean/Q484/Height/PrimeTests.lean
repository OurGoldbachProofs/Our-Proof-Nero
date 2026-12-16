import Q484.Height.MarkTestCount
import Q484.Stopping.PrimeTests

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Finset
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem marked_prime_tests (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (k : ℕ) (a₀ : MarkIndex I J → ℤ) :
    let T := tensorAction k (markMatrix fst snd (e:ℂ) (n:ℂ)
      (fun i => ((a₀ (.inl (i,0)) : ℂ), (a₀ (.inl (i,1)) : ℂ)))
      (fun j => (a₀ (.inr j) : ℂ)))
    ∃ (A : Matrix (MarkWord I J k) (MarkWord I J k) ℤ) (q : ℕ),
      (∀ x, (A.map (Int.castRingHom ℂ)).mulVec x = (n:ℂ)^k • T x) ∧
      ∀ (w : Col I J → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ) (j l : ℕ),
      (∀ i < j, H i ≤ (2:ℤ)^l) →
      let F := stageForms (symmetryForms (Col I J) k) (pureCoordinates k w) H ε j
      (∃ x ∈ equationSpace ℂ F, T x ∉ equationSpace ℂ F) →
      ∀ {G : Type} [Group G] [Fintype G]
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (hc : 2 * (q + l*(Fintype.card (MarkWord I J k)+1)) ≤ pool.card) (hne : pool.Nonempty)
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((MarkWord I J k) → ZMod p.val))
    [∀ p : ↥pool, Fintype (B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)]
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* (((MarkWord I J k) → ZMod p.val) ≃ₗ[ZMod p.val] ((MarkWord I J k) → ZMod p.val)))
    (hρ : ∀ p : ↥pool, ∃ (g : G) (c : ZMod p.val), ∀ v : (MarkWord I J k) → ZMod p.val,
      (A.map (Int.castRingHom (ZMod p.val))).mulVec v = c • ρ p g v)
    {r u₀ : ℕ} {b x c a D : ℝ} (size : 8 * (r * u₀) ≤ pool.card)
    (low : ∀ p ∈ pool, b ≤ 1 / (p : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ u₀ * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r),
    ∃ u : Finset ↥pool, u.Nonempty ∧
      (∀ i ∈ u, (univ : Finset G).card ≤ 2 * (univ.filter (fun g =>
        movesAt (fun p : ↥pool => reducedEquationLattice p.val F) ρ g i)).card) ∧
      (∀ g ∈ (univ : Finset G), u.card ≤ 4 * (u.filter
        (movesAt (fun p : ↥pool => reducedEquationLattice p.val F) ρ g)).card →
        successThreshold c a D (Fintype.card (∀ p : ↥pool,
          B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)) ≤
          (univ.filter (complementEvent (fun p : ↥pool => reducedEquationLattice p.val F)
            B h ρ r g)).card) := by
  intro T
  obtain ⟨A,M,hA,he⟩ := mark_test_matrix fst snd e n hn k a₀
  obtain ⟨q,hq⟩ := movement_bits (Fintype.card (MarkWord I J k)) M
  refine ⟨A,q,he,?_⟩
  intro w H ε j l hH F hm G _ _ pool _ hc hne B _ h ρ hρ r u₀ b x c a D size low h0 h1 hx budget
  let L := (A.map (Int.castRingHom ℂ)).mulVecLin
  have hl : ∀ v : MarkWord I J k → ℤ, L (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ) := by
    intro v
    funext i
    change ((A.map (Int.castRingHom ℂ)).mulVec (fun j => (v j : ℂ))) i = _
    simp [Matrix.mulVec, dotProduct]
  have hmove : ∃ x ∈ equationSpace ℂ F, L x ∉ equationSpace ℂ F := by
    obtain ⟨y,hy,hout⟩ := hm
    refine ⟨y,hy,fun hmem => hout ?_⟩
    change (A.map (Int.castRingHom ℂ)).mulVec y ∈ equationSpace ℂ F at hmem
    rw [he] at hmem
    have hz : (n:ℂ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn)
    simpa only [inv_smul_smul₀ hz] using (equationSpace ℂ F).smul_mem ((n:ℂ)^k)⁻¹ hmem
  have hR := pure_stage_hb k w H ε j (2^l) (one_le_pow₀ (by decide))
    (fun i hi => by simpa using hH i hi)
  exact prime_tests_scaled F A L hl hmove _ M _ hR hA (hq l) pool hc hne B h ρ hρ
    size low h0 h1 hx budget

end Q484.Height
