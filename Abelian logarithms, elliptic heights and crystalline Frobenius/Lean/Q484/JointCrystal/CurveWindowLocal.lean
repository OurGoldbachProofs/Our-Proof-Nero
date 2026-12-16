import Q484.Readout.ShiftIdeal
import Q484.Criterion.SampleLifts
import Q484.JointCrystal.Arithmetic
import Q484.Tensor.AllResidual

namespace Q484.JointCrystal

open Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

/-- Choose a common grid coefficient array, then lift it simultaneously
at all places. The lift and denominator inputs are independent of the
analytic estimates used to choose the grid coefficients. -/
theorem curve_window_local_data (receiving : Prop)
    {F I J V : Type} [Fintype J] [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t d : ℕ) (p : ∀ v, Matrix I J (MvPolynomial V (K v)))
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
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ v a ij, ‖σ v (T v.val a ij)‖ ≤ bound v)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ t) ≤ ‖σ v ((2 : F) ^ q)‖)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (valid : Ideal (RingOfIntegers F) → (V → Fin (t*d+1)) → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧ valid v i z)
    (hshift : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      ∃ u : RingOfIntegers F, u ∉ m ∧ algebraMap (RingOfIntegers F) F u * ξ ∈
        Q484.Readout.shiftIdeal q A) :
    ∃ data : Residues receiving F ((Fin t → I) × (Fin t → J)) q R,
      data.A = (fun j => ξ * A j / 2 ^ q) ∧ data.ξ = 2 ^ q ∧ data.s = s ∧
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
        rawTraceArray data.s data.samples data.ξ data.A data.lift data.T = rawTraceArray s (fun _ => Finset.univ) ξ A lift T ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  classical
  have choice : ∃ c : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
      receiving → ∀ m ∈ s, m.IsMaximal → ∀ ij, localMultiple (2 ^ q) (R m : Set F)
        (ξ * (A ij - ∑ a, c m a * T m a ij)) := by
    by_cases hz : receiving
    · obtain ⟨c,hc⟩ := all_grid_residual s R K σ hσ ultra hr t d p hp x nodes hnodes
        M B δ hB hd hf (hg hz) (he hz) A T hA hT q ξ bound hm hsize hscale
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  obtain ⟨c,hc⟩ := choice
  obtain ⟨lift, hzero, hcong,hvalid⟩ := sample_grid_lifts q ξ s R T hs loc valid select c
  refine ⟨{
    L := V → Fin (t * d + 1)
    s := s
    samples := fun _ => Finset.univ
    ξ := 2 ^ q
    A := fun j => ξ * A j / 2 ^ q
    lift := lift
    T := T
    c := fun m i => ξ * c m i / 2 ^ q
    D := fun m v i => sampleDenominator (R m) (T v i)
    hden := fun _ _ _ _ _ _ _ hb j => hb j
    hzero := fun m hm' v hv hne i _ => hzero m hm' v hv hne i
    hcong := ?_
    hres := ?_
    hξ := fun m _ _ => ⟨1, (R m).one_mem, (mul_one _).symm⟩
    hA := ?_
  }, rfl, rfl, rfl, lift, ?_,hvalid⟩
  · intro m hms hmax i _
    rw [mul_div_cancel₀ _ (pow_ne_zero q (two_ne_zero : (2 : F) ≠ 0))]
    exact hcong m hms hmax i
  · intro h m hms hmax j
    rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero q (two_ne_zero : (2 : F) ≠ 0)), Finset.mul_sum]
    have hz := hc h m hms hmax j
    rw [mul_sub, Finset.mul_sum] at hz
    simp only [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero q (two_ne_zero : (2 : F) ≠ 0))]
    simpa only [← mul_assoc] using hz
  · intro m hmax hms j
    obtain ⟨u,hu,h⟩ := hshift m hmax hms
    obtain ⟨z,hz⟩ := (Q484.Readout.mem_shiftIdeal q A _).mp h j
    have hu' : algebraMap (RingOfIntegers F) F u ≠ 0 := by
      intro he
      exact hu ((IsFractionRing.injective (RingOfIntegers F) F (he.trans (map_zero _).symm)).symm ▸ m.zero_mem)
    rw [show ξ * A j / 2 ^ q = algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u by
      apply (div_eq_div_iff (pow_ne_zero q two_ne_zero) hu').mpr
      rw [mul_comm _ (algebraMap _ _ u), ← mul_assoc, hz, mul_comm]]
    exact loc m hmax z u hu
  · funext j
    unfold rawTraceArray
    rw [mul_div_cancel₀ _ (pow_ne_zero q (two_ne_zero : (2 : F) ≠ 0))]

end Q484.JointCrystal

