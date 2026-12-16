import Q484.JointCrystal.CurveWindowLocal
import Q484.Division.ReceiveFW
import Q484.HeightGrid.ReceivingPaths
namespace Q484.JointCrystal
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 1800000 in
theorem curve_window_receiving (receiving : Prop)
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
    (M : ∀ v, Matrix I J (K v)) (B δ : ↥s → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v)
    (hf : ∀ v i j, ‖M v i j‖ ≤ B v)
    (hg : receiving → ∀ v i j, ‖eval (x v) (p v i j)‖ ≤ B v)
    (he : receiving → ∀ v i j, ‖M v i j - eval (x v) (p v i j)‖ ≤ δ v)
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) →
      (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ v ij, σ v (A ij) = pathTensor (M v) ij.1 ij.2)
    (hT : ∀ v a ij, σ v (T v.val a ij) =
      pathTensor ((p v).map (eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (q : ℕ) (ξ : F)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ t) ≤ ‖σ v ((2 : F) ^ q)‖)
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
  intro s R K σ t d p hp x nodes hnodes M B δ hB hd hf hg he A T hA hT q ξ hscale valid select hshift
  let bound := fun v : ↥s => 1 + ∑ i, ∑ ij, ‖σ v (T v.val i ij)‖
  have hm (v : ↥s) : 0 < bound v := by
    unfold bound
    positivity
  have hsize (v : ↥s) i ij : ‖σ v (T v.val i ij)‖ ≤ bound v := by
    unfold bound
    apply le_add_of_nonneg_of_le zero_le_one
    apply le_trans _ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun j _ => norm_nonneg _)) (Finset.mem_univ i))
    exact Finset.single_le_sum (fun k _ => norm_nonneg _) (Finset.mem_univ ij)
  exact curve_window_local_data receiving s R K σ (receive_dense F prime place)
    (receive_ultra F prime place) (receive_hr F prime place) t d p hp x nodes hnodes
    M B δ hB hd hf hg he A T hA hT q ξ bound hm hsize hscale
    (receive_places_maximal F place) (Q484.Upper.nodeRing_loc F) valid select hshift

end Q484.JointCrystal

