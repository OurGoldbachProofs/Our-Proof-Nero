import Q484.MixedFull.LiftBound
import Q484.MixedFull.RightNodes

namespace Q484.Mixed
open Q484.Local MvPolynomial IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

theorem liftFamily {F I V Ω P : Type} [Field F] [NumberField F] [Fintype I]
    [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime]
    (places : Finset P) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, IsUltrametricDist (K v)] [∀ v, NormedAlgebra ℚ_[p] (K v)]
    (embed : ∀ v, F →+* K v) (point : ∀ v, V → K v)
    (prime : ↥places → HeightOneSpectrum (𝓞 F))
    (compat : ∀ v a, ‖embed v a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (dense : ∀ v, DenseRange (embed v)) (fw : complexBallApproximation F)
    (π : P → Equiv.Perm I) (raw : Ω → Matrix I I (MvPolynomial V F))
    (A : Ω → Matrix I I F) (R U : Matrix I I F)
    (original : ∀ v, Ω → Matrix I I (K v)) (deleted degree : ℕ) (H prec cost : ℝ)
    (hH : 0 ≤ H) (hp : 0 ≤ prec)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (hu : ∀ v u, ((A u).map (embed v) - original v u).rank ≤ deleted)
    (hZ : ∀ v u i j, ‖embed v ((A u * R) i j)‖ ≤ (2:ℝ)^H) :
    let sample := fun (v : ↥places) u => ((waveShear (π v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    let corrected := fun s : ↥places × Ω =>
      waveShear (π s.1.val) (raw s.2) * (waveShear (π s.1.val) U).map C
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * prec / (Real.log p / Real.log 2)⌉₊ + 1
    (∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40 * prec)) →
    (∀ v u i j, ‖(sample v u * (waveShear (π v.val) U).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    jointEnvelope (K := F) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost →
    ∃ lift : P → Ω → Matrix I I F,
    let replacement := fun v u => rightGrid (π v) (raw u) U (lift v u)
    (∀ (v : ↥places) u i j (σ : F →+* ℂ), ‖σ (lift v.val u i j)‖ ≤
      (Fintype.card I : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2) ∧
    jointEnvelope (K := F) (fun z => ∃ s : ↥places × Ω, ∃ i j d,
      (replacement s.1.val s.2 i j).coeff d = z)
      (cost + (2 * (e:ℝ) * Real.log p + Real.log (max 1 ((Fintype.card I : ℝ) *
        (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2))) + Real.log 2) ∧
    (∀ v ∈ places, ∀ u i j, (replacement v u i j).totalDegree ≤ degree) ∧
    (∀ v u i j, ‖embed v ((A u * R) i j) -
      eval (point v) (MvPolynomial.map (embed v) (replacement v.val u i j))‖ ≤ (2:ℝ)^(-40*prec)) ∧
    ∀ v ∈ places, ∀ u (x : V → F) (σ : F →+* ℂ),
      (((replacement v u).map (eval x)).map σ -
        ((waveShear (π v) (raw u)).map (eval x)).map σ).rank ≤
        deleted + (1 - R).rank + 2 * (1 - U).rank := by
  intro sample corrected e m ht hc hcost
  let E := fun s : ↥places × Ω => (A s.2 * R).map (embed s.1) - original s.1 s.2 +
      sample s.1 s.2 * (1 - (waveShear (π s.1.val) U).map (embed s.1))
  have hE (s : ↥places × Ω) : ∀ i j, ‖E s i j‖ ≤ (2:ℝ)^H := by
    exact correction_size (fun _ _ => IsUltrametricDist.norm_add_le_max _ _)
      ((A s.2 * R).map (embed s.1)) (original s.1 s.2) (sample s.1 s.2)
      ((waveShear (π s.1.val) U).map (embed s.1)) _ (hZ s.1 s.2) (hc s.1 s.2)
      (fun i j => (ht s.1 s.2 i j).trans (Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by linarith)))
  let _ : ∀ v, Algebra F (K v) := fun v => (embed v).toAlgebra
  obtain ⟨L,hr,hl,ha,hjoint⟩ := liftBound (F := F) p (fun s : ↥places × Ω => K s.1)
    (fun s => prime s.1) (fun s => compat s.1) (fun s => dense s.1) fw H prec hH E hE
  let lift := fun (v : P) (u : Ω) => if h : v ∈ places then L (⟨v,h⟩,u) else 0
  have eq (v : ↥places) (u : Ω) : lift v.val u = L (v,u) := dite_eq_left v.property
  refine ⟨lift,?_⟩
  intro replacement
  refine ⟨?_,?_⟩
  · intro v u i j σ
    rw [eq]
    exact ha (v,u) i j σ
  constructor
  · have h := family_corrected_envelope corrected L _ _ hcost hjoint
    have eq' (s : ↥places × Ω) : replacement s.1.val s.2 =
        corrected s + (L s).map C := by
      unfold replacement rightGrid
      rw [eq]
    simp only [eq']
    exact h
  · refine rightGrid_family places K embed point π raw A R U lift original deleted degree
      ((2:ℝ)^(-40*prec)) hd hu ?_ ht ?_
    · intro v u
      rw [eq]
      exact hr (v,u)
    · intro v u i j
      rw [eq]
      exact hl (v,u) i j

end Q484.Mixed
