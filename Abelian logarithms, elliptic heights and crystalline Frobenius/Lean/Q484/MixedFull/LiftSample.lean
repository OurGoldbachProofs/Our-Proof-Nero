import Q484.Local.EnvelopeIdeal
import Q484.Tensor.CartesianWhole
import Q484.Tensor.Joint
import Q484.MixedFull.RightGrid

namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.Tensor MvPolynomial
open scoped NumberField

theorem liftSample_arch {F I V : Type} [Field F] [Fintype I]
    (π : Equiv.Perm I) (raw : Matrix I I (MvPolynomial V F)) (U lift : Matrix I I F)
    (σ : F →+* ℂ) (M B : ℝ) (hb : 0 ≤ B)
    (hc : ∀ i j d, ‖σ (((raw * U.map C : Matrix I I (MvPolynomial V F)) i j).coeff d)‖ ≤ M)
    (hl : ∀ i j, ‖σ (lift i j)‖ ≤ B) (i j : I) (d : V →₀ ℕ) :
    ‖σ ((rightGrid π raw U lift i j).coeff d)‖ ≤ M + B := by
  classical
  rw [rightGrid, waveShear_polynomial, Matrix.add_apply, MvPolynomial.coeff_add,
    Matrix.map_apply, coeff_C, map_add]
  refine (norm_add_le _ _).trans (add_le_add (hc (π i) (π j) d) ?_)
  split
  · exact hl i j
  · simpa using hb

theorem liftSample {F I V Ω P : Type} [Field F] [NumberField F] [Fintype V] [DecidableEq V]
    (places : Finset P) (replacement : P → Ω → Matrix I I (MvPolynomial V F))
    (degree : ℕ) (H budget B M : ℝ) (hH : H ≤ budget * Real.log 2)
    (hb : 1 ≤ B) (hm : 0 ≤ M)
    (size : ((degree : ℝ)+1)^Fintype.card V * (M * (B^degree)^Fintype.card V) ≤ (2:ℝ)^budget)
    (joint : jointEnvelope (K := F) (fun z => ∃ s : ↥places × Ω, ∃ i j d,
      (replacement s.1.val s.2 i j).coeff d = z) H)
    (hd : ∀ v ∈ places, ∀ u i j, (replacement v u i j).totalDegree ≤ degree)
    (arch : ∀ v ∈ places, ∀ (σ : F →ₐ[ℚ] ℂ) u i j d,
      ‖σ ((replacement v u i j).coeff d)‖ ≤ M) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ budget * Real.log 2 ∧
    ∀ v ∈ places, ∀ x : V → ℤ, (∀ a, |(x a : ℝ)| ≤ B) →
    let letters := fun u => (replacement v u).map (eval (fun a => (x a : F)))
    (∀ u i j, IdealClears D (letters u i j)) ∧
    ∀ (σ : F →ₐ[ℚ] ℂ) u i j, ‖σ (letters u i j)‖ ≤ (2:ℝ)^budget := by
  obtain ⟨D,hD,hcost,clear⟩ := joint.ideal
  refine ⟨D,hD,hcost.trans hH,?_⟩
  intro v hv x hx letters
  constructor
  · intro u i j
    exact waveIntegerNodeDen D (replacement v u i j) x
      (fun d => clear _ ⟨(⟨v,hv⟩,u),i,j,d,rfl⟩)
  · intro σ u i j
    exact (sample_joint_arch σ.toRingHom (replacement v u i j) x hm hb hx
      (fun d _ => arch v hv σ u i j d) (hd v hv u i j)).trans size

end Q484.Mixed
