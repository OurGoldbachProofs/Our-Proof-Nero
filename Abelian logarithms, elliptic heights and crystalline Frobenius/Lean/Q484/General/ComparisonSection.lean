import Q484.General.ModelSection
import Q484.General.FilteredBudget
namespace Q484.General
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Q484.Upper Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
theorem comparison_section_at {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
    (T : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℤ)) (choice : ℕ → I) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ i z, ∃ u : θ i → ℂ,
      Z z = ((T i).map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (Φ : (κ → ℂ) →L[ℂ] ℂ)
    (φ : (κ → ℚ) →ₗ[ℚ] ℚ)
    (compatible : ∀ x : κ → ℚ, φ x = 0 → Φ (fun i => (x i : ℂ)) = 0)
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
    {exponent : ℝ} (hb : 0 < b) (hexp : 1 / (b : ℝ) ≤ exponent)     {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ r, Field (L r)] [∀ r, NumberField (L r)]
    [∀ r, Algebra K (L r)] [∀ r, IsScalarTower ℚ K (L r)]
    [∀ r, FiniteDimensional K (L r)] [∀ r, IsGalois K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] :
    let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (κ → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l))
      (ρ : ∀ r, ∀ l : ↥(P r), (L r ≃ₐ[K] L r) →*
        ((κ → ZMod l.val) ≃ₗ[ZMod l.val] (κ → ZMod l.val))),
      (∀ i, ∀ u : θ i → ℤ, ((T i).map (MvPolynomial.eval u)).det ≠ 0 → ∀ᶠ r in atTop, choice r = i → ∀ p : ↥(P r), ∃ (g : L r ≃ₐ[K] L r) (c : ZMod p.val),
        ∀ z : κ → ZMod p.val,
          (((T i).map (MvPolynomial.eval u)).map (Int.castRingHom (ZMod p.val))).mulVec z = c • ρ r p g z) →
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (L r ≃ₐ[K] L r) →* CoordinateAut κ (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          Nonempty (NodeOrbitData e (P r) haux hdv (F r) (B r) (h r) σ
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((Q484.Scales.degree b r (j r) : ℝ)^(-exponent)))) →
    let W := fun r => equationSpace ℂ (F r)
    let m := fun r => sampledIndex (F r) (P r) (q r)
    ∃ (i : I) (R : ℕ → ℕ), Tendsto R atTop atTop ∧ (∀ n, choice (R n) = i) ∧
      ∀ᶠ r in Filter.map R atTop,
        (∀ z ∈ W r, ∀ x : θ i → ℂ,
          ((T i).map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec z ∈ W r) ∧
        2 ≤ finrank ℂ (W r) ∧ W r ⊓ LinearMap.ker Φ.toLinearMap < W r ∧
        (∀ (z : ι → ℂ) (d : ℂ), ‖z‖ ≤ (m r:ℝ)^bound → ‖d‖ ≤ (m r:ℝ)^bound →
          ∃ y ∈ W r ⊓ LinearMap.ker Φ.toLinearMap,
            ‖d • (Z z - (aeval z f / aeval a f) • Z a) - y‖ ≤ ((2:ℝ)^((m r)^4))⁻¹) ∧
      let F := F r
      let U := equationSpace ℚ F ⊓ LinearMap.ker φ
      finrank ℚ U < finrank ℚ (equationSpace ℚ F) ∧
      (∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (rationalLattice U),
        (∀ i y, |(B i : κ → ℤ) y| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
        U = Submodule.span ℚ (Set.range fun i => fun y => ((B i : κ → ℤ) y : ℚ))) ∧
      ∀ {N : ℕ} [NeZero N] (hqN : q r ∣ N) (hdiv : ∀ l : ↥(P r), l.val ∣ N)
        {G : Type} [Group G]
        (B : ∀ l : ↥(P r), Submodule (ZMod l.val) (κ → ZMod l.val))
        (hB : ∀ l : ↥(P r), IsCompl (reducedEquationLattice l.val F) (B l))
        (σ : G →* CoordinateAut κ N) (g : G)
        (z : ∀ l : ↥(P r), B l →ₗ[ZMod l.val] reducedEquationLattice l.val F)
        (D : ℕ), D ≤ (∏ l ∈ P r, l) →
        FrequencyBudget ((samplingSubgroup e (P r) hqN hdiv (fun l => pulledGraph (hB l) (z l))).map
          (σ g).toAddEquiv.toAddMonoidHom)
          ((rationalLattice U).toAddSubgroup.map (reduceIntegral N)) D := by
  intro F N V B compl ρ action models W m
  obtain ⟨i,R,ht,hchoice,hs⟩ := model_section_at θ T choice h Z C D orbit f a Φ c ha hc read
    u₁ u₂ hi bound hT e initial hd hN P hδ hδ1 hp sel hb hexp (K := K) (L := L)
    B compl ρ action models
  obtain ⟨u,hu,_⟩ := orbit i a
  have hn : Φ (orbitMap (T i) u h) ≠ 0 := by
    rw [orbitMap_apply, ← hu, read]
    exact mul_ne_zero hc ha
  have hf := filtered_section_budget (Filter.map R atTop) ht φ Φ compatible h
    (orbitMap (T i) u) hn e initial hb hd hN P sel
    (hs.mono fun _ hr x hx => hr.1 x hx u)
  refine ⟨i,R,ht,hchoice,?_⟩
  filter_upwards [hs,hf] with r hr hb'
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,hb'⟩

end Q484.General
