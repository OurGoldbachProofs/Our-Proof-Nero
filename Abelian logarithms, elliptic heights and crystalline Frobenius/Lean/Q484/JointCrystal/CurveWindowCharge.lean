import Q484.JointCrystal.CurveWindowReceiving
import Q484.Quant.SmallResidual
import Q484.HeightGrid.ReceivingPaths
namespace Q484.JointCrystal
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 1800000 in
theorem curve_window_charge (receiving : Prop)
    {F I J V : Type} [Fintype J] [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] :
    let s := primesOverFinset place (𝓞 F)
    let R := Q484.Upper.nodeRing F
    let K := receiveField F prime place
    let σ := fun v : ↥s => algebraMap F (K v)
    ∀    (t d : ℕ) (p : ∀ v, Matrix I J (MvPolynomial V (K v)))
    (hp : ∀ v i j, (p v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (nodes : ∀ v, V → Fin (t * d + 1) → K v)
    (hnodes : ∀ v a, Function.Injective (nodes v a))
    (M : ∀ v, Matrix I J (K v)) (B : ↥s → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hB : ∀ v, 1 ≤ B v)
    (hf : ∀ v i j, ‖M v i j‖ ≤ B v)

    (he : receiving → ∀ v i j, ‖M v i j - eval (x v) (p v i j)‖ ≤ (2 : ℝ) ^ (-30 * P) * B v)
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) →
      (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ v ij, σ v (A ij) = pathTensor (M v) ij.1 ij.2)
    (hT : ∀ v a ij, σ v (T v.val a ij) =
      pathTensor ((p v).map (eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (q : ℕ) (ξ : F)
    (charge : ↥s → ℝ)
    (hcost : ∀ v, ‖σ v ξ‖ * (B v * B v ^ t) ≤ (2 : ℝ) ^ charge v)
    (hq : ∀ v, charge v + q ≤ 30 * P)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ v ((2 : F) ^ q)‖)
    (valid : Ideal (RingOfIntegers F) → (V → Fin (t*d+1)) → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧ valid v i z)
    (hshift : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      ∃ u : RingOfIntegers F, u ∉ m ∧ algebraMap (RingOfIntegers F) F u * ξ ∈
        Q484.Readout.shiftIdeal q A),
    ∃ data : Residues receiving F ((Fin t → I) × (Fin t → J)) q R,
      data.A = (fun j => ξ * A j / 2 ^ q) ∧ data.ξ = 2 ^ q ∧ data.s = s ∧
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
        rawTraceArray data.s data.samples data.ξ data.A data.lift data.T = rawTraceArray s (fun _ => Finset.univ) ξ A lift T ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  intro s R K σ t d p hp x nodes hnodes M B P hP hB hf he A T hA hT q ξ charge hcost hq hnorm valid select hshift
  refine curve_window_receiving receiving prime place t d p hp x nodes hnodes M B
    (fun v => (2 : ℝ) ^ (-30 * P) * B v) hB
    (fun v => mul_pos (by positivity) (zero_lt_one.trans_le (hB v))) hf ?_ he
    A T hA hT q ξ ?_ valid select hshift
  · intro h v i j
    have hh := receive_ultra F prime place v (M v i j) (-(M v i j - eval (x v) (p v i j)))
    rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at hh
    refine hh.trans (max_le (hf v i j) ((he h v i j).trans ?_))
    exact mul_le_of_le_one_left (zero_le_one.trans (hB v))
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  · intro v
    have hc : ‖σ v ξ‖ * (B v ^ (0+1 : ℕ) * (B v ^ (0+1 : ℕ)) ^ t) ≤ (2 : ℝ) ^ charge v := by
      simpa using hcost v
    simpa using Q484.Quant.small_path_scale (n := 0) hc (hq v) (hnorm v)

end Q484.JointCrystal
