import Q484.Upper.PairedTrace
import Q484.Readout.PowerDisc
import Q484.Spectral.NetworkExclusion
import Q484.Spectral.NetworkSaving
import Q484.Spectral.FactorExpense

namespace Q484.Upper
open Q484.Spectral Q484.Readout Q484.Criterion Real NumberField
open scoped NumberField Classical

abbrev EdgeAllocation (J : Type) [Fintype J] (s : ℕ) (x : ℕ → ℝ) (U C H : ℝ) :=
  {f : J → ℝ // ∑ j, f j = ∑ i : Fin (s+1), edgeExpense s x U C H i.val}

noncomputable def chainAllocation (s : ℕ) (x : ℕ → ℝ) (U C H : ℝ) :
    EdgeAllocation (Fin s ⊕ Bool) s x U C H :=
  ⟨factorExpense s (edgeExpense s x U C H), factorExpense_sum s _⟩

noncomputable def equivAllocation {J : Type} [Fintype J] {s : ℕ} (index : J ≃ Fin (s+1))
    (x : ℕ → ℝ) (U C H : ℝ) : EdgeAllocation J s x U C H :=
  ⟨fun j => edgeExpense s x U C H (index j).val,
    index.sum_comp (fun i : Fin (s+1) => edgeExpense s x U C H i.val)⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem firstAlternative {K G Ω J : Type} [Fintype J] [Field K] [NumberField K]
    (f : G → (K →ₐ[ℚ] ℂ)) (hf : Function.Injective f)
    (i : K) (hi : ∀ g, f g i = Complex.I) (bad : Finset G) (e : G) (he : e ∉ bad)
    (threshold : ℝ)
    (L : ℕ) [Nonempty Ω]
    (s d t : ℕ) (hd : 0 < d) (diam a U γ : ℝ) (ha : 0 < a)
    (φ : Ω → SiteTensor s d t → ℝ)
    (ψ : Ω → (((i : ChainSites s) → (Fin (2 * L + 1) × Bool) × siteBasis s d t i) → ℂ) → ℝ)
    (unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) ((Fin (2 * L + 1) × Bool) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1)
    (add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j))
    (atg : twoErrorAt (identityPower s d t) (planeValue φ a) diam a)
    (X : ChainEntries s d t → K) (p : K → ChainEntries s d t → Polynomial GaussianInt)
    (b q : ℕ) (hb : 0 < (b : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers K) → Subring K)
    (frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ u : RingOfIntegers K, u ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K u * r = algebraMap (RingOfIntegers K) K y)
    (tol D : ℝ) (hD : 0 < D) (hbig : (b : ℝ) * D ≤ q)
    (htol : tol < 1) (hsmall : (3 / log 2) * tol + D⁻¹ < 1)
    (hu : 8 ≤ U) (ht : U ^ 100 ≤ t)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (N : ℕ) (hL : L ≤ 2 ^ N) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2)
    (hp : ∀ ξ j, (p ξ j).natDegree ≤ 2*L)
    (E : Fin t × J → ExtendedSites s → Type) [∀ r i, Fintype (E r i)]
    (M : K → Fin (2*L+1) → Bool → ∀ i, Matrix (extendedBasis s d t i) (∀ r, E r i) ℂ)
    (T : K → Fin (2*L+1) → Bool → ∀ r, ((i : ExtendedSites s) → E r i) → ℂ)
    (eval : ∀ ξ j k, extendTensor (signedEvaluation (p ξ) L (laurentNodes L j) k) =
      contractSites (M ξ j k) (siteProduct (T ξ j k)))
    (χ : Ω → ExtendedTensor s d t → ℝ)
    (trivial : ∀ ω V, χ ω (extendTensor V) = φ ω V)
    (ρ : Ω → ((∀ i, ∀ r, E r i) → ℂ) → ℝ)
    (σ : Ω → ∀ r, (((i : ExtendedSites s) → E r i) → ℂ) → ℝ)
    (netmono : ∀ ω (P : ∀ i, Matrix (extendedBasis s d t i) (∀ r, E r i) ℂ) V,
      χ ω (contractSites P V) ≤ ρ ω V)
    (mult : ∀ ω V, ρ ω (siteProduct V) = ∏ r, σ ω r (V r))
    (x : ℕ → ℝ) (C H data : ℝ)
    (hs : (s : ℝ) ≤ U) (h0 : x 0 = 0) (hend : x s = 1 / 2)
    (hx : ∀ i < s, 0 ≤ x (i+1) ∧ 1/2 - (U ^ 3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2)
    (hmono : ∀ i < s, x i ≤ x (i+1))
    (hdim : C + H ≤ (s : ℝ) + data + (U ^ 100)⁻¹) (hgap : 1 ≤ (s : ℝ) - 2 * H)
    (index : EdgeAllocation J s x U C H)
    (nonneg : ∀ ξ ω j k r, 0 ≤ σ ω r (T ξ j k r))
    (edge : ∀ ξ ω j k r, σ ω r (T ξ j k r) ≤ exp (index.val r.2 * log 2 / a))
    (scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V) 
    (cover : CenteredDiscCover K)
    {Λ : Type} [Fintype Λ] (base : Λ → K) (path : ChainEntries s d t → Fin t → Λ)
    (hpath : ∀ j, X j = ∏ z, base (path j z)) (hbase : ∃ j, base j ≠ 0) (hX : ∃ j, X j ≠ 0)
    (hR : ∀ m : Ideal (𝓞 K), ∀ y : 𝓞 K, algebraMap (𝓞 K) K y ∈ R m)
    (models : (K →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (ChainEntries s d t))
    (P δ B err roundErr : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B) (he' : 0 ≤ err) :
    let I := shiftFraction q X hX
    let Y := identityPower s d t
    let Z := fun ξ j => dyadicTrunc (gaussianSupport L (p ξ j)) (gaussianRealCoeff L (p ξ j)) b
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    logb 2 (Module.finrank ℚ K : ℝ) + logb 2 |(NumberField.discr K : ℝ)| /
      (Module.finrank ℚ K : ℝ) + q + t * (logb 2 (FractionalIdeal.absNorm (shiftFraction 0 base hbase) : ℝ) /
        (Module.finrank ℚ K : ℝ)) + q ≤ threshold * 2 * (P / 3) →
    (∀ τ ∈ paired f bad, ‖embeddedArray X τ - models τ‖ ≤ err) →
    (∀ τ ∉ paired f bad, models τ = 0 ∧ ‖embeddedArray X τ‖ ≤ B) →
    ‖traceVector Y - traceVector (fun j => (f e (X j)).re)‖ ≤ δ →
    (∀ ξ ∈ I, (∀ τ ∈ paired f bad, ‖τ ξ‖ ≤ (2 : ℝ) ^ (P / 3)) →
      ‖(-(∑ τ : K →ₐ[ℚ] ℂ, τ ξ • models τ)) - traceVector (Z ξ)‖ ≤ roundErr) →
    δ + (Module.finrank ℚ K : ℝ) *
      ((2 : ℝ) ^ (-(q : ℝ)) * B + (2 : ℝ) ^ (P / 3) * err) + roundErr ≤ tol →
    (t : ℝ) * ((∑ j ∈ Finset.range s, idealStation (U ^ 20)⁻¹ (x (j+1))) + data) ≤ w →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 →
    (bad.card : ℝ) < threshold * (Module.finrank ℚ K : ℝ) := by
  intro I Y Z A w budget hin hout realErr rounding loss ideal size small
  refine lt_of_not_ge fun h => ?_
  have hdK : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hbgt : discCost I + q ≤ (bad.card : ℝ) * (2 / (Module.finrank ℚ K : ℝ)) * (P / 3) := by
    refine (add_le_add (power_discCost q t base X path hpath hbase hX) (le_refl (q : ℝ))).trans (budget.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    rw [← mul_div_assoc, le_div_iff₀ hdK]
    linarith only [h]
  obtain ⟨ξ,hξ,hsz,approx⟩ := pairedTrace cover I (shiftFraction_ne q X hX) f hf i hi bad e he X Y models q P δ B err
    hP hB he' hbgt hin hout realErr
  have herr := firstTraceFrob X ξ Y (Z ξ) _ approx (rounding ξ hξ hsz) loss
  have saving := networkSaving s t x U C H γ data w hu hs hg h0 hend hx hmono hdim hgap ideal
  rw [← index.property] at saving
  exact networkExclusion (I := J) L s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg
    (fun j => ξ * X j) (p ξ) b q hb hq R frac
    (fun j m _ => by
      obtain ⟨y, hy⟩ := (mem_shiftIdeal q X ξ).mp hξ j
      exact ⟨_, hR m y, hy⟩)
    tol D hD hbig htol hsmall (by linarith only [hu]) ht hg
    N hL haU hN (hp ξ) E (M ξ) (T ξ) (eval ξ) χ trivial ρ σ netmono mult
    index.val (nonneg ξ) (edge ξ) scalar herr saving size small

end Q484.Upper



