import Q484.Upper.ShiftedArray
import Q484.Upper.GridCost
import Q484.Smooth.JointGridFull
import Q484.Smooth.GridFromShifts

namespace Q484.Upper
open Q484.Smooth Q484.Spectral Q484.Compression
open scoped NumberField

set_option maxHeartbeats 2400000 in
theorem shiftedFull {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type}
    {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    [Nonempty (sliceData H m N s)]
    (σ : K →+* ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ F j)
    (A : ∀ j, Matrix (Y j) (F j) ℂ) (D : ∀ j, Matrix (F j) (Y j) ℂ)
    {b : Fin m → ℝ}
    (hda : ∀ j, D j * A j = 1) (had : ∀ j, A j * D j = 1)
    (ha : ∀ j i k, ‖A j i k‖ ≤ b j) (hd' : ∀ j i k, ‖D j i k‖ ≤ b j)
    (x : ℝ) (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    (Z : Fin (m*s) × Bool → ℤ → Matrix I I K)
    {δ B ρ : ℝ} {U M P r T : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (piMatrix (waveTerm f A D t u)) - E t u).rank : ℝ) ≤ ρ)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (Z t u i j)‖ ≤ δ)
    (hM : (∏ j, ((N : ℝ) * b j)) ≤ 2^M)
    (hsmall : ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T)
    (hrank : ∀ t : Fin (m*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          ∏ k ∈ Finset.univ.erase (gridActive t), (Fintype.card (Y k) : ℝ)) +
          (waveIndices x).card * ρ ≤ r)
    (hrd : r ≤ 2^U) (hbits : P+U+(2*U+2*M+T+1)+4 ≤ bits)
    (hd : Fintype.card I ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hu : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ P)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3) {d : ℕ} (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (data : Fin d ≃ sliceData H m N s)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥)
    (hden : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, IdealClears J (Z t u i j))
    (hB : 0 ≤ B) (hall : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ (τ : K →+* ℂ) i j, ‖τ (Z t u i j)‖ ≤ B) :
    ∃ u : Fin (m*s) × Bool → ℕ → ℤ,
      (∀ t k, k ∈ waveIndices x → |u t k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) ∧
    ∃ v : Fin (m*s) × Bool → ℕ → K,
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (v t k)) ∧
      (∀ t k (τ : K →+* ℂ), ‖τ (v t k)‖ ≤ 1 + 2 / (2 : ℝ)^bits) ∧
    ∃ C : Fin (m*s) × Bool → Matrix I I K,
    ∃ out : Matrix (sliceEndpoint H m N s) I K, ∃ input : Matrix I (sliceEndpoint H m N s) K,
      (∀ t (τ : K →+* ℂ), ((C t).map τ).rank ≤ r) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)})^2) (C t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (input j k)) ∧
      (∀ t (τ : K →+* ℂ) j k, ‖τ (C t j k)‖ ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (out j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      (∀ τ : K →+* ℂ, ∀ j k, ‖τ (input j k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits) ∧
      let letters := fun a : (Fin (m*s) × Bool) × ↥(waveIndices x) => Z a.1 (u a.1 a.2)
      ∃ terms : Fin (m*s) × Bool → List (K × List ((Fin (m*s) × Bool) × ↥(waveIndices x))),
        (sliceK ((fun t => ∑ k ∈ waveIndices x, v t k • Z t (u t k)) + C) word out input ∘
          gridIndex w data =
          fieldArray letters terms C (word ∘ w) (out.submatrix (gridEnd w data) id)
            (input.submatrix id (gridEnd w data))) ∧
        (∀ (τ : K →+* ℂ) (n : ℕ) (R : ℝ), 0 ≤ R → ∀ a,
          stationCost n R ((terms a).map fun c => (τ c.1, c.2)) ≤
            ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * ((n : ℝ) * 2 * R))) ∧
        (∀ a, (terms a).length = (waveIndices x).card ∧ ∀ c ∈ terms a, c.2.length = 1) ∧
        arrayNorm ((fun j => σ (fieldArray letters terms C (word ∘ w)
          (out.submatrix (gridEnd w data) id) (input.submatrix id (gridEnd w data)) j)) -
          identityEntry (m*s) d) ≤
            1 / (2 : ℝ)^(U^400) * arrayNorm (identityEntry (m*s) d) ∧
        let base := fieldArray letters terms C (word ∘ w)
          (out.submatrix (gridEnd w data) id) (input.submatrix id (gridEnd w data))
        (∃ j, base j ≠ 0) ∧
        ∃ G : Ideal (𝓞 K), G ≠ ⊥ ∧
          normalizedLogNorm G = 2 * (bits * Real.log 2) +
            ((m*s : ℕ) : ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm J) ∧
          (∀ j, IdealClears G (base j)) ∧
          ∀ (τ : K →+* ℂ) j, ‖τ (base j)‖ ≤
            (Fintype.card I : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
            (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
              (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(m*s) := by
  obtain ⟨u,hu',v,hv,hv',C,out,input,hcR,hc,ho,hi,hc',ho',hi',terms,eq,cost,len,err⟩ :=
    shiftedArray σ ii hii bits e f A D hda had ha hd' x E Z hE he
      (fun t u h => hall t u h σ) hM hsmall hsize hrank hrd hbits hd hn hu hm hp hx hx' w data
  have hd' : 0 < d := by
    let a := data.symm (Classical.choice (inferInstance : Nonempty (sliceData H m N s)))
    exact lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  refine ⟨u,hu',v,hv,hv',C,out,input,hcR,hc,ho,hi,hc',ho',hi',terms,eq,cost,len,err,
    grid_relative_nonzero (by omega : 0 < U) hd' σ _ err,?_⟩
  have h := grid_joint_size (waveIndices x) v (fun t k => Z t (u t k)) C out input
    (natCast_span_ne_bot (by positivity : 0 < (2:ℕ)^bits)) hJ hv
    (fun t k hk => hden t _ (hu' t k hk)) hc ho hi
    (by positivity : 0 ≤ 1 + 2 / (2 : ℝ)^bits) hB
    (by positivity : 0 ≤ (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
      (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))
    (by positivity : 0 ≤ 2^M + 2 / (2 : ℝ)^bits)
    hv' (fun t k hk => hall t _ (hu' t k hk)) hc' ho' hi'
  obtain ⟨G,hG,hlog,den,size⟩ := h
  refine ⟨G,hG,?_,?_,?_⟩
  · simp only [normalizedLogNorm_natCast] at hlog
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hlog
  · rw [← eq]
    exact fun j => den (gridIndex w data j)
  · rw [← eq]
    exact fun τ j => size τ (gridIndex w data j)

end Q484.Upper

