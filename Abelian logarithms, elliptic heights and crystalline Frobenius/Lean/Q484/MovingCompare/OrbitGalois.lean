import Q484.MovingCompare.OrbitUpper
import Q484.Scales.Paper
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.MovingCompare
open Q484.Upper
open Q484.Main Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
theorem orbit_galois_upper (E : VectorExtension A)
    {k : ℕ} {τ : ℂ} {U : Matrix Idx Idx ℂ} {v : Idx → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ}
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r))
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (hb : 0 < b) (hk : 0 < k)
    (deg : ℕ) {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord Idx k → ZMod l.val))
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ u, label r u = t)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        letI : NumberField (L r) := towerNumberField K (L r)
        letI : IsGalois K (L r) := towerGalois K (L r)
        let m := sampledIndex (F r) (P r) (q r)
        let event := fun g : L r ≃ₐ[K] L r => FrequencyBudget
          ((samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
            (fun l => pulledGraph (hB r l) (z l))).map
              ((globalOrdered (label r) hi ho (Q r) hf k) g).toAddEquiv.toAddMonoidHom)
          ((integralSolutions (F r)).toAddSubgroup.map (reduceIntegral (N r)))
          ((window b r (j r)) ^ (Q484.Scales.count b r (j r)))
        Q484.Local.complexBallApproximation (L r) ∧
          ((badSet event).Nonempty → Nonempty (OrbitStream event (auxU k m) m deg
            ((m : ℝ)*smoothR m^C) (smoothR m) (precision a m (degree b r (j r)))))) →
      ∀ᶠ r in atTop, ∀ [NeZero (N r)] (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ u, label r u = t)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        letI : NumberField (L r) := towerNumberField K (L r)
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (hB r)
            (fun l => galOrdered (hdv l) (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) g z)).card : ℝ) <
          (degree b r (j r) : ℝ)^(-a) * (Module.finrank ℚ (L r) : ℝ) ∧
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (hB r)
            (fun l => galOrdered (hdv l) (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (L r ≃ₐ[K] L r)).card <
          (Module.finrank ℚ K : ℝ) * (degree b r (j r) : ℝ)^(-a) := by
  intro F P N W label B hB models
  obtain ⟨hy,_⟩ := selected_moduli hb h
  filter_upwards [h, models, hy.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0,
    eventual_orbit_upper (selected_scales hb h).1 hk ha hC deg]
    with r hs hm hy' hr upper
  intro _ hdv hi ho hf z
  letI : NumberField (L r) := towerNumberField K (L r)
  letI : IsGalois K (L r) := towerGalois K (L r)
  obtain ⟨_,_,_,_,_,_,haux,_,_⟩ := hs.sampling
  obtain ⟨fw,cert⟩ := hm haux hdv hi ho hf z
  have hc : 0 < Q484.Scales.count b r (j r) := pow_pos hr _
  have bound := upper (F := K) (K := L r) planes fw _ cert
  have hsub : ((univ.filter (fun g : L r ≃ₐ[K] L r =>
      complementEvent (W r) (B r) (hB r)
        (fun l => galOrdered (hdv l) (label r) hi ho (Q r) hf k)
        (Q484.Scales.count b r (j r)) g z)).card : ℝ) ≤
      ((badSet (fun g : L r ≃ₐ[K] L r => FrequencyBudget
        ((samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
          (fun l => pulledGraph (hB r l) (z l))).map
            ((globalOrdered (label r) hi ho (Q r) hf k) g).toAddEquiv.toAddMonoidHom)
        ((integralSolutions (F r)).toAddSubgroup.map (reduceIntegral (N r)))
        ((window b r (j r)) ^ (Q484.Scales.count b r (j r))))).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro g hg
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply actual_event_budget (fun _ : Fin k => (Sum.inl () : Letter Idx))
      (P r) haux hdv (F r) (B r) (hB r) (globalOrdered (label r) hi ho (Q r) hf k)
      _ z _ hc hy' (fun _ hl => (primeWindow_mem hl).1.le) g
    simp only [globalOrdered_reduce]
    exact (mem_filter.mp hg).2
  exact ⟨hsub.trans_lt bound.1,
    (div_le_div_of_nonneg_right hsub (by positivity)).trans_lt bound.2⟩

end Q484.MovingCompare

