import Q484.MixedFull.LiftSample

namespace Q484.CompareFull
open Q484.Local Q484.Smooth Q484.Tensor MvPolynomial
open scoped NumberField

variable {K I R W : Type} [Field K] [NumberField K]

theorem receiveLeft (left : R → W → Matrix I I K) (H budget : ℝ)
    (hH : H ≤ budget * Real.log 2)
    (joint : jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z) H) :
    ∃ den : Ideal (𝓞 K), den ≠ ⊥ ∧ normalizedLogNorm den ≤ budget * Real.log 2 ∧
      ∀ r w i j, IdealClears den (left r w i j) := by
  obtain ⟨den,hne,hcost,clear⟩ := joint.ideal
  exact ⟨den,hne,hcost.trans hH,fun r w i j => clear _ ⟨r,w,i,j,rfl⟩⟩

variable {P V : Type} [Fintype V] [DecidableEq V]

/-- One coefficient ideal works for every place, register, frequency,
matrix entry and integral evaluation point. -/
theorem receiveJoint
    (places : Finset P) (poly : P → R → W → Matrix I I (MvPolynomial V K))
    (degree : ℕ) (H budget B M : ℝ) (hH : H ≤ budget * Real.log 2)
    (hb : 1 ≤ B) (hm : 0 ≤ M)
    (size : ((degree : ℝ)+1)^Fintype.card V * (M * (B^degree)^Fintype.card V) ≤ (2:ℝ)^budget)
    (joint : jointEnvelope (K := K) (fun z => ∃ v ∈ places, ∃ r w i j d,
      (poly v r w i j).coeff d = z) H)
    (hd : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ degree)
    (arch : ∀ v ∈ places, ∀ (τ : K →+* ℂ) r w i j d,
      ‖τ ((poly v r w i j).coeff d)‖ ≤ M) :
    ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧ normalizedLogNorm D ≤ budget * Real.log 2 ∧
    ∀ v ∈ places, ∀ x : V → ℤ, (∀ a, |(x a : ℝ)| ≤ B) →
    let letters := fun r w => (poly v r w).map (eval (fun a => (x a : K)))
    (∀ r w i j, IdealClears D (letters r w i j)) ∧
    ∀ r w (τ : K →+* ℂ) i j, ‖τ (letters r w i j)‖ ≤ (2:ℝ)^budget := by
  obtain ⟨D,hD,hcost,clear⟩ := joint.ideal
  refine ⟨D,hD,hcost.trans hH,?_⟩
  intro v hv x hx letters
  constructor
  · intro r w i j
    exact waveIntegerNodeDen D (poly v r w i j) x
      (fun d => clear _ ⟨v,hv,r,w,i,j,d,rfl⟩)
  · intro r w τ i j
    exact (sample_joint_arch τ (poly v r w i j) x hm hb hx
      (fun d _ => arch v hv τ r w i j d) (hd v hv r w i j)).trans size

theorem receiveSample {m gridPower sz : ℕ}
    (places : Finset P) (poly : P → R → W → Matrix I I (MvPolynomial V K))
    (degree : ℕ) (H budget M : ℝ) (hH : H ≤ budget * Real.log 2)
    (hb : 1 ≤ (m:ℝ)^gridPower) (hm : 0 ≤ M)
    (size : ((degree : ℝ)+1)^Fintype.card V * (M * (((m:ℝ)^gridPower)^degree)^Fintype.card V) ≤ (2:ℝ)^budget)
    (joint : jointEnvelope (K := K) (fun z => ∃ v ∈ places, ∃ r w i j d,
      (poly v r w i j).coeff d = z) H)
    (hd : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ degree)
    (arch : ∀ v ∈ places, ∀ (τ : K →+* ℂ) r w i j d,
      ‖τ ((poly v r w i j).coeff d)‖ ≤ M)
    (grid : P → V → Fin sz → ℤ)
    (hgrid : ∀ v ∈ places, ∀ a j, (grid v a j).natAbs ≤ m^gridPower) :
    let left₁ := fun v (i : V → Fin sz) r w =>
      (poly v r w).map (eval (fun a => (grid v a (i a) : K)))
    ∀ v ∈ places, ∀ i, ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ budget * Real.log 2 ∧
      (∀ r w x y, IdealClears D (left₁ v i r w x y)) ∧
      ∀ r w (τ : K →+* ℂ) x y, ‖τ (left₁ v i r w x y)‖ ≤ (2:ℝ)^budget := by
  obtain ⟨D,hD,hcost,hall⟩ := receiveJoint places poly degree H budget ((m:ℝ)^gridPower)
    M hH hb hm size joint hd arch
  intro left₁ v hv i
  refine ⟨D,hD,hcost,hall v hv (fun a => grid v a (i a)) ?_⟩
  intro a
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hgrid v hv a (i a)

end Q484.CompareFull
