import Q484.Criterion.RationalSection
import Q484.Stopping.SelectedSection
import Q484.Stopping.SelectedBudget
import Q484.Main.Level

namespace Q484.Main
open Q484.Readout Q484.Criterion Q484.Stopping Q484.Scales Q484.Upper
open Module MvPolynomial Filter
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

set_option maxHeartbeats 1400000

theorem selected_readout {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hU : U.det ≠ 0)
    (v : ι → ℂ) (f : MvPolynomial ι ℚ) (hf : f ≠ 0) (D : ℕ)
    {p b t : ℕ} (hp : p.Prime) (hb : 0 < b) (ht : 2 ≤ t) (hdeg : f.totalDegree ≤ t) :
    let k := Fintype.card ι * t
    let d := Fintype.card (Fin k → Letter ι)
    ∃ (a : ι → ℤ) (c : (Fin k → Letter ι) → ℚ) (j q : ℕ → ℕ),
      aeval (fun i => (a i : ℂ)) f ≠ 0 ∧
      (∀ x, continuousRationalFunctional ℂ c (sample k τ U x) = U.det ^ t * aeval x f) ∧
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) ∧
      let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
      let P := fun r => primeWindowSet (window b r (j r))
      (∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : ι → ℂ,
        tensorShear k x z ∈ equationSpace ℂ (F r)) →
      ∀ᶠ r in atTop,
        let m := sampledIndex (F r) (P r) (q r)
        let V := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
        finrank ℚ V < finrank ℚ (equationSpace ℚ (F r)) ∧
        (∃ n : ℕ, ∃ B : Module.Basis (Fin n) ℤ (rationalLattice V),
          (∀ i y, |(B i : TensorWord ι k → ℤ) y| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
          V = Submodule.span ℚ (Set.range fun i => fun y =>
            ((B i : TensorWord ι k → ℤ) y : ℚ))) ∧
        (∀ L : ℕ, L ≤ m^D → ∃ y : Option (ι → Fin L) → PowerSpace ι k,
          (∀ i, y i ∈ equationSpace ℂ (F r)) ∧ (∀ i, continuousRationalFunctional ℂ c (y i) = 0) ∧
          ∀ i, ‖gridJet k τ U f a i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) ∧
        let N := m ^ k
        0 < N ∧ ∃ (hqN : q r ∣ N) (hd : ∀ l : ↥(P r), l.val ∣ N),
          ∀ [NeZero N] (G : Type) [Group G]
            (B : ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
            (h : ∀ l : ↥(P r), IsCompl (reducedEquationLattice l.val (F r)) (B l))
            (σ : G →* CoordinateAut (TensorWord ι k) N) (g : G)
            (z : ∀ l : ↥(P r), B l →ₗ[ZMod l.val] reducedEquationLattice l.val (F r)),
            FrequencyBudget ((samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter ι))
              (P r) hqN hd (fun l => pulledGraph (h l) (z l))).map
                (σ g).toAddEquiv.toAddMonoidHom)
              ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (degree b r (j r)) := by
  intro k d
  have hk : 0 < k := Nat.mul_pos Fintype.card_pos (by omega)
  obtain ⟨a, ha⟩ := integralAnchor (K := ℂ) f hf
  obtain ⟨c, hc⟩ := sample_readout f t hdeg τ U
  obtain ⟨j,q,hN,hD,h⟩ := selected_sequence hk hτ U v hp (d := d) rfl hb
  refine ⟨a,c,j,q,ha,hc,hN,hD,h,?_⟩
  intro F P stable
  have near := selected_sections hτ U v f a (continuousRationalFunctional ℂ c)
    (U.det ^ t) (pow_ne_zero t hU) ha hc D hN h stable
  have basis := selected_section_basis τ U v hb (d := d) rfl (rationalFunctional ℚ c)
  filter_upwards [near,basis,selected_smaller_budget hb h] with r hn hB hfreq
  obtain ⟨hpos,hqN,hd,hbound⟩ := hfreq
  have hr := rational_section_rank (F r) c hn.1
  refine ⟨hr,hB (j r),hn.2,hpos,hqN,hd,?_⟩
  intro _ G _ B hcompl σ g z
  exact hbound G B hcompl σ g z _ hr

end Q484.Main

