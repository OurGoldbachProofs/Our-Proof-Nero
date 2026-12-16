import Q484.MixedFull.LiftFamily
import Q484.Mixed.ClosurePadic
import Q484.AddChange.LetterSum
import Q484.Local.ReceivingCorrection

namespace Q484.Mixed
open Q484.Local MvPolynomial IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

theorem liftClosure {F I V Ω P : Type} [Field F] [NumberField F] [Fintype I]
    [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime]
    {B L : Type} [Field B] [Algebra B F] [NontriviallyNormedField L]
    [Algebra B L] [NormedAlgebra ℚ_[p] L]
    (places : Finset P) (σ : ↥places → F →ₐ[B] L)
    (point : ∀ v, V → closureField (σ v))
    (prime : ↥places → HeightOneSpectrum (𝓞 F))
    (compat : ∀ v a, ‖σ v a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (fw : complexBallApproximation F)
    (π : P → Equiv.Perm I) (raw : Ω → Matrix I I (MvPolynomial V F))
    (A : Ω → Matrix I I F) (R U : Matrix I I F)
    (original : ∀ v, Ω → Matrix I I (closureField (σ v))) (deleted degree : ℕ) (H prec cost : ℝ)
    (hH : 0 ≤ H) (hp : 0 ≤ prec)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (M G : ℝ) (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hbound : max M ((2:ℝ)^(-40 * prec)) * G ≤ (2:ℝ)^H)
    (ho : ∀ v u i j, ‖original v u i j‖ ≤ M)
    (hU : ∀ v i j, ‖σ v (U i j)‖ ≤ G)
    (hcost : jointEnvelope (K := F) (fun z => ∃ u i j d,
      ((raw u * U.map C : Matrix I I (MvPolynomial V F)) i j).coeff d = z) cost)
    (hu : ∀ v u, ((A u).map (closureFieldMap (σ v)).toRingHom - original v u).rank ≤ deleted)
    (hZ : ∀ v u i j, ‖σ v ((A u * R) i j)‖ ≤ (2:ℝ)^H) :
    let embed := fun v => (closureFieldMap (σ v)).toRingHom
    let sample := fun (v : ↥places) u => ((waveShear (π v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * prec / (Real.log p / Real.log 2)⌉₊ + 1
    (∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40 * prec)) →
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
  intro embed sample e m ht
  let _ : ∀ v, NormedAlgebra ℚ_[p] (closureField (σ v)) := fun v => closureFieldPadicAlgebra p (σ v)
  let _ : ∀ v, IsUltrametricDist (closureField (σ v)) := fun v => closureField_ultrametric p (σ v)
  refine liftFamily p places (fun v => closureField (σ v)) embed point prime
    (fun v a => compat v a) (fun v => closureFieldMap_dense (σ v)) fw π raw A R U original
    deleted degree H prec cost hH hp hd hu (fun v u i j => hZ v u i j) ht ?_ ?_
  · intro v u i j
    exact receiving_correction (fun _ _ => IsUltrametricDist.norm_add_le_max _ _)
      (π v.val) (π v.val) (original v u) (sample v u) (U.map (embed v))
      M ((2:ℝ)^(-40 * prec)) G H hM hG hbound (fun a b => hU v a b)
      (ho v u) (ht v u) i j
  · refine hcost.mono ?_ le_rfl
    rintro z ⟨s,i,j,d,rfl⟩
    refine ⟨s.2,π s.1.val i,π s.1.val j,d,?_⟩
    exact congrArg (fun X : Matrix I I (MvPolynomial V F) => (X i j).coeff d)
      (waveShear_polynomial (π s.1.val) (raw s.2) U).symm

end Q484.Mixed
