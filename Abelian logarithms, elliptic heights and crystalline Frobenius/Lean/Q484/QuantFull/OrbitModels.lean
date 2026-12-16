import Q484.Quant.MixedFixedNode
import Q484.QuantFull.Stopped
namespace Q484.QuantTheta
open Q484.Main Q484.Stopping Q484.Mixed Q484.Readout Q484.Quant
open Q484.Upper Q484.Scales Filter
open scoped Classical

variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t d : ℕ} {E : ℝ} {x₀ : ι → L₀}

def OrbitModels (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    [Fintype (F ≃ₐ[K] F)] {k N : ℕ} [NeZero N]
    (rows : Set (TensorWord ι k → ℤ)) (y β lam a : ℝ) (q : ℕ)
    (act : (F ≃ₐ[K] F) →* CoordinateAut (TensorWord ι k) N) : Prop :=
    let P := primeWindowSet ⌊y⌋₊
    let W := fun l : ↥P => reducedEquationLattice l.val rows
    ∀ (haux : q ∣ N) (hdv : ∀ l : ↥P, l.val ∣ N),
    ∃ (B : ∀ l : ↥P, Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
      (hB : ∀ l, IsCompl (W l) (B l)),
    ∀ z : ∀ l : ↥P, B l →ₗ[ZMod l.val] W l,
      Nonempty (NodeOrbitData (fun _ : Fin k => (Sum.inl () : Letter ι)) P haux hdv
        rows B hB act (groupCount β y) ⌈y⌉₊ z ((⌈stageD β lam y⌉₊ : ℝ) ^ (-a)))

theorem stoppedDivisors {seq : QuantitativeInput r t E x₀} {A C : ℝ}
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ} {stage q M : ℕ → ℕ}
    (stop : Stopped seq A C τ U v p stage q M) :
    let N := fun n => M n ^ (Fintype.card ι * r)
    let y := fun n => seq.powerStage A n (stage n)
    ∀ᶠ n in atTop, 0 < N n ∧ q n ∣ N n ∧ ∀ l : ↥(primeWindowSet ⌊y n⌋₊), l.val ∣ N n := by
  intro N y
  unfold Stopped at stop
  filter_upwards [stop] with n h
  obtain ⟨_,hm,_,_,_,_,cond,_⟩ := h
  obtain ⟨_,_,_,_,_,hp,hq,hd,_⟩ := cond
  unfold N
  rw [hm]
  exact ⟨hp,hq,hd⟩

#print axioms stoppedDivisors
end Q484.QuantTheta

