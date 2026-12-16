import Q484.Quant.Matching
import Q484.Stopping.PrimeTests
import Q484.Stopping.Stability

namespace Q484.Quant
open Q484.Stopping Filter Finset
open scoped Classical

theorem prime_invariance {β L a c : ℝ} (hb : 0 < β) (hb' : β < 1)
    (hl : 0 < L) (hc : 0 < c) (hg : L * β < a) (V : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ {κ G : Type} [Fintype κ] [Group G] [Fintype G]
    (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))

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
    (hcount : c * y / Real.log y ≤ pool.card)
    (hbound : ∀ p ∈ pool, (p : ℝ) ≤ 2 * y)
    (upper : ∀ z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F,
      ((univ.filter (fun g => complementEvent
        (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ (groupCount β y) g z)).card : ℝ)
        / (univ : Finset G).card ≤ V * stageD β L y ^ (-a)),
    ∀ v ∈ equationSpace ℂ F, T v ∈ equationSpace ℂ F := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    group_budget hb hb' hl hc hg (3 * V + 1)] with y hy hbudget
  intro κ G _ _ _ F A T hT R M d hR hA hsize pool hp hcard hne B _ h ρ hρ hcount hbound upper v hv
  by_contra hm
  obtain ⟨k,x,hk,h0,h1,hx,hbgt⟩ := hbudget pool.card hcount
  have low : ∀ p ∈ pool, 1 / (2 * y) ≤ 1 / (p : ℝ) := by
    intro p hp'
    have hprime : p.Prime := (hp ⟨p,hp'⟩).out
    exact one_div_le_one_div_of_le (by exact_mod_cast hprime.pos) (hbound p hp')
  obtain ⟨t,ht,hmov,he⟩ := prime_tests_scaled F A T hT ⟨v,hv,hm⟩ R M d hR hA hsize
    pool hcard hne B h ρ hρ hk low h0 h1 hx hbgt
  let E := complementEvent (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ (groupCount β y)
  have hD : 0 < stageD β L y := Real.rpow_pos_of_pos hy _
  have hu := matching_upper (A := V) (a := a) univ univ E hD univ_nonempty univ_nonempty
    (fun z _ => upper z)
  obtain ⟨z,hz,hle⟩ := common_complement_count univ t univ
    (successThreshold (3 * V + 1) (2 * a) (stageD β L y) _)
    (movesAt (fun p : ↥pool => reducedEquationLattice p.val F) ρ) E ht univ_nonempty hmov he
  exact (hu z hz).not_ge hle

end Q484.Quant
