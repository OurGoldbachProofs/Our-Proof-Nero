import Q484.General.NodeSection
import Q484.General.FilteredPrime
import Q484.General.Tests
import Q484.General.Grid
import Q484.General.DenseSelection

namespace Q484.General
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
variable {κ θ ι K : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    [Fintype ι] [DecidableEq ι] [Field K]

theorem sample_section_at {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
    (T : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℤ)) (choice : ℕ → I) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ i z, ∃ u : θ i → ℂ,
      Z z = ((T i).map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (Φ : (κ → ℂ) →L[ℂ] ℂ)
    (c : ℂ) (ha : aeval a f ≠ 0) (hc : c ≠ 0)
    (read : ∀ z, Φ (Z z) = c * aeval z f)
    (u₁ u₂ : ι → ℂ) (hi : LinearIndependent ℂ ![Z u₁, Z u₂])
    (bound : ℕ)
    (hT : ∀ i, (T i).det ≠ 0) (e : κ) (initial : Set (κ → ℤ))
    {p k b d : ℕ} (hd : d = Fintype.card κ)
    {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (P : ℕ → Finset ℕ) [∀ r, ∀ p : ↥(P r), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧ δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (sel : ∀ᶠ r in atTop, Q484.General.DenseSelectedAt e h initial k p b d r (j r) (q r) (P r))
    {exponent : ℝ} (hb : 0 < b) (hexp : 1 / (b : ℝ) ≤ exponent) (A : ℝ)
    {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) (κ → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val))),
      (∀ i, ∀ u : θ i → ℤ, ((T i).map (MvPolynomial.eval u)).det ≠ 0 → ∀ᶠ r in atTop, choice r = i → ∀ p : ↥(P r), ∃ (g : G r) (c : ZMod p.val),
        ∀ z : κ → ZMod p.val,
          (((T i).map (MvPolynomial.eval u)).map (Int.castRingHom (ZMod p.val))).mulVec z = c • ρ r p g z) →
      (∀ᶠ r in atTop, ∀ z : ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤ A * (degree b r (j r) : ℝ)^(-exponent)) →
    let W := fun r => equationSpace ℂ (F r)
    let m := fun r => sampledIndex (F r) (P r) (q r)
    ∃ (i : I) (R : ℕ → ℕ), Tendsto R atTop atTop ∧ (∀ n, choice (R n) = i) ∧
      ∀ᶠ r in Filter.map R atTop,
        (∀ z ∈ W r, ∀ x : θ i → ℂ,
          ((T i).map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec z ∈ W r) ∧
        2 ≤ finrank ℂ (W r) ∧ W r ⊓ LinearMap.ker Φ.toLinearMap < W r ∧
        ∀ (z : ι → ℂ) (d : ℂ), ‖z‖ ≤ (m r:ℝ)^bound → ‖d‖ ≤ (m r:ℝ)^bound →
          ∃ y ∈ W r ⊓ LinearMap.ker Φ.toLinearMap,
            ‖d • (Z z - (aeval z f / aeval a f) • Z a) - y‖ ≤ ((2:ℝ)^((m r)^4))⁻¹ := by
  intro F V B _ compl ρ action upper W m
  have hj := sel.mono fun _ hr => hr.stage
  have hm := eventually_prime_set hb hj hδ P (by
    filter_upwards [hp] with r hr
    exact ⟨fun p h => ⟨(primeWindow_mem (hr.1 h)).1.le,(primeWindow_mem (hr.1 h)).2.1⟩,
      fun p h => (primeWindow_mem (hr.1 h)).2.2,hr.2⟩)
  have hpos : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hle : Real.log 2 / 20 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have frequent : ∃ i, ∃ᶠ r in atTop, choice r = i := by
    by_contra! hn
    have hz : ∀ᶠ r in atTop, ∀ i, choice r ≠ i := eventually_all.mpr hn
    obtain ⟨r,hr⟩ := hz.exists
    exact hr _ rfl
  obtain ⟨i,hi'⟩ := frequent
  have hex (n : ℕ) : ∃ r, n ≤ r ∧ choice r = i := by
    obtain ⟨r,hr,hn⟩ := (hi'.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨r,hn,hr⟩
  choose R hR hcR using hex
  have ht : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_id
  have stable : ∀ᶠ r in Filter.map R atTop, ∀ z ∈ W r, ∀ x : θ i → ℂ,
      ((T i).map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec z ∈ W r := by
    apply eventual_matrix_invariance (T i) (hT i) _ W
    intro u hu
    refine filtered_prime_stable _ ht F ((T i).map (eval u)) hd hj (sel.mono fun _ hr => hr.rows)
      hb hexp A P (mul_pos hδ hpos) (mul_le_one₀ hδ1 hpos.le hle) ?_
      B compl ρ (show ∀ᶠ r in Filter.map R atTop, _ from
        eventually_map.mpr ((ht.eventually (action i u hu)).mono fun n hn => hn (hcR n))) upper
    filter_upwards [hp,hm,primeWindow_supply hb hj] with r hh hm' hw
    refine ⟨fun p h => (primeWindow_mem (hh.1 h)).2.1,?_,hm'.1⟩
    rw [mul_assoc δ, mul_div_assoc δ]
    exact (mul_le_mul_of_nonneg_left hw.1 hδ.le).trans hh.2
  refine ⟨i,R,ht,hcR,stable.and ?_⟩
  obtain ⟨s, hs, _⟩ := orbit i u₁
  obtain ⟨t, ht', _⟩ := orbit i u₂
  have hind : LinearIndependent ℂ ![orbitMap (T i) s h, orbitMap (T i) t h] := by
    rw [hs, ht'] at hi
    exact hi
  have hdim := hN.eventually (eventually_two_images (h := h) _ _ hind)
  have sizes : ∀ᶠ r in atTop, stageSize d (level b d r) (j r) ≤ m r ∧
      m r ≤ 2*stageSize d (level b d r) (j r) := by
    filter_upwards [sel] with r hr
    obtain ⟨_,_,_,hl,hu,_⟩ := hr.sampling
    exact ⟨hl,hu⟩
  apply eventually_map.mpr
  refine Eventually.and ?_ (node_section (T i) h Z C D (orbit i) f a Φ c ha hc read
    bound _ (m ∘ R) (W ∘ R) (hN.comp ht) (ht.eventually sizes) (eventually_map.mp stable)
    (ht.eventually (sel.mono fun _ hr => hr.close)))
  filter_upwards [ht.eventually hdim,ht.eventually sel,eventually_map.mp stable] with n hr hn inv
  exact hr _ (fun v hv => inv v hv s) (fun v hv => inv v hv t) hn.close

end Q484.General
