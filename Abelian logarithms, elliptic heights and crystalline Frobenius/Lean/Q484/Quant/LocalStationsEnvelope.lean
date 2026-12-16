import Q484.Local.GridWaveConclusion
import Q484.Tensor.WaveAssembly
import Q484.Quant.SmallResidual

namespace Q484.Quant
open NumberField MvPolynomial Q484.Tensor Q484.Criterion Q484.Smooth Q484.Local Q484.Spectral
open scoped NumberField Classical

def WaveOpEnvelope {F I V : Type} [Field F] [NumberField F] [Fintype I]
    {m₀ s₀ : ℕ} (y : ℝ) (s : Finset (Ideal (𝓞 F))) (p : ℕ) (H P : ℝ)
    (block rawBits rows : ℕ) (A Hbudget : ℝ)
    (op : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F)) : Prop :=
  let L := Real.log p / Real.log 2
  let e := ⌈H / L⌉₊
  let m := 2 * e + ⌈40 * P / L⌉₊ + 1
  jointEnvelope (K := F) (fun z => ∃ v : ↥s, ∃ u : waveDomain m₀ s₀ y, ∃ i j d,
    (op v.val u.1.1 u.1.2 i j).coeff d = z)
    ((rawBits + Hbudget + Real.log ((block.factorial : ℝ) ^ rows) / Real.log 2 + A) * Real.log 2 +
      (2 * (e : ℝ) * Real.log p + Real.log (max 1
        ((Fintype.card I : ℝ) * (Real.exp (ballThreshold F) * (p : ℝ) ^ m / (p : ℝ) ^ e) ^ 2))) +
      Real.log 2)

set_option maxHeartbeats 2500000 in
/-- Pass the actual common greedy correction and lifts through the weighted
stations and the endpoint matrices. The returned polynomial is over F. -/
theorem selected_station_endpoints_envelope {F I J V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] {m₀ s₀ : ℕ} (y : ℝ)
    (s : Finset (Ideal (𝓞 F))) (K : ↥s → Type) [∀ v, NormedField (K v)]
    [∀ v, Algebra F (K v)] [∀ v, IsUltrametricDist (K v)]
    (ultra : ∀ v, ∀ a b : K v, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (p : ℕ) (H P : ℝ)
    (Z : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I F)
    (π : Ideal (𝓞 F) → Equiv.Perm I) (block rawBits rows d : ℕ)
    (A Hbudget : ℝ) (original : ∀ v, waveDomain m₀ s₀ y → Matrix I I (K v))
    (x : ∀ v, V → K v) (m : ℝ) (hm : 0 ≤ m) (small : m ≤ 10 * P)
    (cost : Matrix I I F → Prop)
    (raw : (Fin (m₀*s₀) × Bool) → ℤ → Matrix I I (MvPolynomial V F))
    (hg : gridWaveConclusion y s K p H P Z π block rawBits rows d A Hbudget
      original x m cost raw)
    (bits : ℕ) (u : Fin (m₀*s₀) × Bool → ℕ → ℤ)
    (w : Fin (m₀*s₀) × Bool → ℕ → F) (c : Fin (m₀*s₀) × Bool → Matrix I I F)
    (out : Matrix J I F) (input : Matrix I J F)
    (hw : ∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t k))
    (hc : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (c t i j))
    (ho : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (hu : ∀ t k, k ∈ waveIndices y → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊) :
    let σ := fun v => algebraMap F (K v)
    let shift := fun v t z => waveShear (π v) (raw t z)
    let ops := (fun t => ∑ k ∈ waveIndices y, w t k • Z t (u t k)) + c
    let endpoint := sliceMatrix ops word out input
    let B := ((2 : ℝ) ^ (2*m)) ^ (m₀*s₀ + 2)
    (∀ v, (‖σ v (2 : F)‖⁻¹)^bits ≤ (2 : ℝ)^m) →
    (∀ v (r : waveDomain m₀ s₀ y) i j, ‖σ v (Z r.1.1 r.1.2 i j)‖ ≤ (2 : ℝ)^m) →
    (∀ v (r : waveDomain m₀ s₀ y) i j, ‖(original v r -
      ((shift v.val r.1.1 r.1.2).map (MvPolynomial.map (σ v))).map (eval (x v))) i j‖ ≤
        (2 : ℝ)^(-40*P)) →
    (∀ v (r : waveDomain m₀ s₀ y) i j, ‖original v r i j‖ ≤ (2 : ℝ)^m) →
    ∃ U : Matrix I I F, cost U ∧
    ∃ lift : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I F,
      let op : Ideal (𝓞 F) → Fin (m₀*s₀) × Bool → ℤ → Matrix I I (MvPolynomial V F) :=
        fun v t z => shift v t z * (waveShear (π v) U).map C + (lift v t z).map C
      let poly := fun v t =>
        (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op v t (u t k)) + (c t).map C
      let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
      WaveOpEnvelope (m₀ := m₀) (s₀ := s₀) y s p H P block rawBits rows A Hbudget op ∧
      (∀ v i j, (MvPolynomial.map (σ v) (term v.val i j)).totalDegree ≤ (m₀*s₀ + 2)*d) ∧
      ∀ v i j, localPair B ((2 : ℝ)^(-30*P) * B) (σ v (endpoint i j))
        (eval (x v) (MvPolynomial.map (σ v) (term v.val i j))) := by
  intro σ shift ops endpoint B hbits hz ht horig
  unfold gridWaveConclusion at hg
  obtain ⟨U, hcost, rest⟩ := hg hz ht horig
  obtain ⟨lift, _, hshift, hdeg, _, _, _, _, _, _, _, _, _, henv, _⟩ := rest
  refine ⟨U, hcost, lift, ?_⟩
  intro op poly term
  refine ⟨henv, ?_⟩
  have hb : 1 ≤ (2 : ℝ)^(2*m) := Real.one_le_rpow (by norm_num) (by positivity)
  have hb' (v : ↥s) : (‖σ v (2 : F)‖⁻¹)^bits ≤ (2 : ℝ)^(2*m) :=
    (hbits v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hmap (v : ↥s) :
      (term v.val).map (MvPolynomial.map (σ v)) =
        sliceMatrix (fun z => (poly v.val z).map (MvPolynomial.map (σ v))) word
          ((out.map (σ v)).map C) ((input.map (σ v)).map C) := by
    unfold term
    rw [sliceMatrix_map]
    congr 1 <;> ext i j : 1 <;> simp
  constructor
  · intro v i j
    change (((term v.val).map (MvPolynomial.map (σ v))) i j).totalDegree ≤ _
    rw [hmap]
    exact sliceMatrix_degree_const _ word _ _ (fun a => (word_length a).le)
      (sliceShiftDegree (σ v) d y u w c (shift v.val)
        (fun _ _ => waveShear (π v.val) U) (lift v.val)
        (fun t k hk => hdeg v t _ (hu t k hk))) i j
  · intro v i j
    have hop : ∀ t l r, localPair ((2 : ℝ)^(2*m)) ((2 : ℝ)^(-(30*P)))
        (σ v (ops t l r)) (eval (x v) (MvPolynomial.map (σ v) (poly v.val t l r))) := by
      intro t l r
      apply sliceShiftPair_budget small
      refine sliceShiftPair (σ v) (ultra v) bits ((2 : ℝ)^m) ((2 : ℝ)^m) P
        (hbits v) le_rfl y u w Z c (fun a k _ => hw a k) hc (x v)
        (shift v.val) (fun _ _ => waveShear (π v.val) U) (lift v.val)
        (fun a k hk => hshift v a _ (hu a k hk)) ?_ t l r
      intro a k hk
      ext l r : 1
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum,
        map_mul, MvPolynomial.map_C]
    change localPair B _ ((endpoint.map (σ v)) i j)
      (eval (x v) (((term v.val).map (MvPolynomial.map (σ v))) i j))
    unfold endpoint
    rw [hmap, sliceMatrix_map]
    have hp := slicePair (ultra v) (fun t => (ops t).map (σ v))
      (fun t => (poly v.val t).map (MvPolynomial.map (σ v))) word
      (out.map (σ v)) (input.map (σ v)) (x v) hb
      (by positivity : 0 ≤ (2 : ℝ)^(-(30*P))) (fun a => (word_length a).le) hop
      (fun l r => rounded_scalar (σ v) (rounded_integral (σ v))
        (rounded_denominator (σ v) bits (hb' v)) (ho l r))
      (fun l r => rounded_scalar (σ v) (rounded_integral (σ v))
        (rounded_denominator (σ v) bits (hb' v)) (hi l r)) i j
    refine ⟨hp.1, hp.2.1, hp.2.2.trans ?_⟩
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_succ _)) (by positivity)

end Q484.Quant


