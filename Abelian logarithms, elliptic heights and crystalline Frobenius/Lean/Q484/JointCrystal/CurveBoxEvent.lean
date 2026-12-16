import Q484.JointCrystal.CurveBoxResolution
import Q484.JointCrystal.CurveBoxSampling
import Q484.JointCrystal.CurveStableData
namespace Q484.JointCrystal
open Q484.Upper Q484.Height Q484.Crystal Q484.General
open Q484.Main (sampledIndex integralSolutions)
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem curveBoxEvent {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d k : ℕ}
    (h : Fin d ≃ Col I (PairIndex I))
    (u v₀ : Matrix (Fin 2) (Fin 2) ℂ) (hu : u.det ≠ 0) (hv : v₀.det ≠ 0)
    (mark : MarkIndex I (PairIndex I) → ℂ) (cross : Cross I (PairIndex I) ℂ)
    {e : Fin k → Col I (PairIndex I)}
    {initial : Set ((Fin k → Col I (PairIndex I)) → ℤ)}
    {p b c : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (tensorPower k (rawFrame u v₀ mark))
      initial k p b c r (j r) (q r) (pool r))
    (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) (C z : ℝ) (d₀ : ℕ)
    (hz : 2*((k:ℝ)+65) ≤ z) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z) :
    ∀ᶠ r in atTop,
      let F := stageSystem (tensorPower k (rawFrame u v₀ mark)) initial c (level b c) (cutoff b) r (j r)
      let P := pool r
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let N := m^k
      let R := smoothR m
      let β := Fin ⌈X m^3⌉₊
      let J := jetOrder m
      let J₀ := m*⌈R⌉₊^(k+65)
      let side := ⌊(m:ℝ)*(D:ℝ)^(2*a)*R^C⌋₊
      let Wmax := (2:ℝ)^((m:ℝ)*R^((d₀+10:ℕ):ℝ))
      let tol := (2:ℝ)^(-3*precision a m D)
      let M := fun _ : Fin k => curveBoxBasis h u v₀ mark cross
      let direction := pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)
      ∃ (w : ℕ) (A : Matrix (Fin k → Col I (PairIndex I)) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Col I (PairIndex I)) ℤ),
      0 < w ∧ w ≤ c ∧ B * A = 1 ∧ (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) ∧
      (Q484.Criterion.ColumnMap N A).range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) ∧
      ∀ (enum : Fin c ≃ (Fin k → Col I (PairIndex I))),
      ∀ [NeZero N] {T K : Type}
        [Field K] [NumberField K] {k₃ : ℕ}
        (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)],
      let G := Multiplicative (Fin d → ZMod N)
      let full := collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)
      let X₀ := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      let Ξ := T × ((Fin k → ℤ) ⊕ Finset (Fin k))
      ∀ [∀ l : ↥P, Fact l.val.Prime] (haux : q r ∣ N) (hd : ∀ l : ↥P, l.val ∣ N)
        (W : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Col I (PairIndex I)) → ZMod l.val))
        (hc : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (W l))
        (f : ∀ l : ↥P, W l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
      let S₀ := samplingSubgroup e P haux hd (fun l => pulledGraph (hc l) (f l))
      S₀.index = m ∧ ¬ p ∣ m ∧
      (∀ [Fintype S₀], sampledBounds (tensorPower k (rawFrame u v₀ mark)) m k N S₀) ∧
      ∀ {Γ : Type} [Group Γ] (σ : Γ →* CoordinateAut (Fin k → Col I (PairIndex I)) N)
        (e₀ : ℤ), Nonempty (ActualColumnImage I k e₀ P hd σ) →
      ∀ (g : Γ) (t y : ℕ), 0 < t → 0 < y → (∀ l ∈ P, y ≤ l) →
      complementEvent (fun l : ↥P => reducedEquationLattice l.val F) W hc
        (fun l => reduceRepresentation (hd l) σ) t g f →
      let Sg := S₀.map (σ g).toAddEquiv.toAddMonoidHom
      g ≠ 1 ∧ Sg.index = m ∧ y^t ≤ (Sg ⊔ (Q484.Criterion.ColumnMap N A).range).index ∧
      ∀ (t₀ : T) (Z : Ξ → Matrix X₀ X₀ K) (ψ : K →+* ℂ),
      BoxStageInput (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        (Equiv.arrowCongr (Equiv.refl (Fin k)) h) Sg P₀ ψ M direction side ⌈R⌉₊ tol Z Wmax →

      BoxResolution (k := k₃) (m := m) (J := J) (J₀ := J₀) (G := G)
        Sg P₀ ψ tol Z A enum D a C (10*z) R := by

  filter_upwards [curveBoxResolution h u v₀ hu hv mark cross hb hs hk ha C z d₀ hz hz', hs]
    with r run sel
  intro F P m D N R β J J₀ side Wmax tol M direction
  obtain ⟨w,A,B,hw,hw',hBA,hA,hQ,hmod,res⟩ := run
  refine ⟨w,A,B,hw,hw',hBA,hA,hQ,hmod,?_⟩
  intro enum hn T K _ _ k₃ P₀ _ _ G full X₀ Ξ primes haux hd W hc f S₀
  obtain ⟨hi,hp,hbnd,_⟩ := curveBoxSampling (Γ := Unit) sel haux hd W hc f
  refine ⟨hi,hp,hbnd,?_⟩
  intro Γ _ σ e₀ hσ g t y ht hy hl he Sg
  obtain ⟨act⟩ := hσ
  obtain ⟨hne,hfreq⟩ := actual_event_budget e P haux hd F W hc σ t f y ht hy hl g he
  refine ⟨hne,(latticeIndex S₀ (σ g).toAddEquiv).trans hi,?_,?_⟩
  · rw [hmod]
    exact hfreq.1
  · intro t₀ Z ψ model
    obtain ⟨ρ,hrep⟩ : ∃ ρ : Γ →* CoordinateAut (Col I (PairIndex I)) N,
        σ = wordRepresentation k ρ := ⟨_,act.word⟩
    have hSg : Sg = S₀.map (wordRepresentation k ρ g).toAddEquiv.toAddMonoidHom := by
      unfold Sg
      rw [hrep]
    change FrequencyBudget Sg _ _ at hfreq
    rw [hSg] at model hfreq ⊢
    exact res enum (k₃ := k₃) P₀ S₀ hi ρ g t₀ Z ψ model hfreq
end Q484.JointCrystal

