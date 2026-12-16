import Q484.Local.TransportLift
import Q484.Local.LiftArch

namespace Q484.Local

/-- Lines 1000–1015. A single common denominator, and rank and error
at each receiving place. FW is invoked with one target at a time. -/
theorem joint_lift {K V I : Type*} [Field K] [NumberField K] [Fintype I]
    (J : V → Type*) [∀ v, Fintype (J v)] (F : V → Type*)
    [∀ v, NormedField (F v)] [∀ v, Algebra K (F v)]
    (ultra : ∀ v, ∀ x y : F v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p e : ℕ) (hp : 0 < p) (L P disc : ℝ) (hL : 0 < L)
    (w : V → ℝ) (hw : ∀ v, w v ≤ 1)
    (hn : ∀ v, ‖(p : F v)‖ = (p : ℝ)⁻¹)
    (hlog : ∀ v, ‖(p : F v)‖ = Real.exp (-L * Real.log 2))
    (E : ∀ v, Matrix I I (F v))
    (A : ∀ v, Matrix I (J v) (F v)) (B : ∀ v, Matrix (J v) I (F v))
    (factor : ∀ v, E v = A v * B v) (dim : ∀ v, Fintype.card (J v) ≤ (E v).rank)
    (ha : ∀ v i k, ‖(p : F v) ^ e * A v i k‖ ≤ 1)
    (hb : ∀ v k j, ‖(p : F v) ^ e * B v k j‖ ≤ 1) :
    let u := 2 * e + ⌈40 * P / L⌉₊ + 1
    (∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, IsIntegral ℤ x ∧ ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R) →
    ∃ lift : V → Matrix I I K,
      (∀ v i j, IsIntegral ℤ ((p : K) ^ (2 * e) * lift v i j)) ∧
      (∀ v i j (σ : K →+* ℂ), ‖σ (lift v i j)‖ ≤
        (Fintype.card (J v) : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        ∀ i j, ‖(E v - (lift v).map (algebraMap K (F v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  intro u fw
  obtain ⟨U, W, hu, hw', denom⟩ :=
    global_scaled_lift J F p e u hp w hw disc hn fw A B ha hb
  refine ⟨fun v => Matrix.of fun i j =>
    ∑ k, U v i k / (p : K) ^ e * (W v k j / (p : K) ^ e), denom,
    lift_arch_entries p e u disc U W (fun v i k => (hu v i k).2.2)
      (fun v k j => (hw' v k j).2.2), ?_⟩
  intro v
  exact transport_scaled_lift (ultra v) p e hp hL (hn v) (hlog v)
    (E v) (A v) (B v) (U v) (W v) (factor v) (dim v) (ha v) (hb v)
    (fun i k => (hu v i k).2.1) (fun k j => (hw' v k j).2.1)

end Q484.Local
