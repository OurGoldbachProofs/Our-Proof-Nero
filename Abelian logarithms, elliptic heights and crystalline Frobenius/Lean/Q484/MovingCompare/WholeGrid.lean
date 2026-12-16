import Q484.MovingCompare.CostShift
import Q484.Upper.WholeFull
namespace Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Spectral Q484.Compression
open scoped NumberField
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
theorem wholeFull_grid {H m N s : ℕ} [NeZero N] {Y F : Type}
    {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y]
    [Fintype F] [DecidableEq F]
    [Nonempty (sliceData H m N s)]
    (σ : K →ₐ[ℚ] ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
    (e : I ≃ Fin H × Y) (f : (Fin m → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    {b : ℝ}
    (hda : D * A = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ b) (hd' : ∀ i k, ‖D i k‖ ≤ b)
    (x : ℝ) (E : Fin (m*s) × Bool → ℤ → Matrix I I ℂ)
    (Z : Fin (m*s) × Bool → ℤ → Matrix I I K)
    {δ B ρ : ℝ} {U M P r T : ℕ}
    (hE : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ)
    (he : ∀ t u, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖E t u i j - σ (Z t u i j)‖ ≤ δ)
    (hM : (N : ℝ)^m * b ≤ 2^M)
    (hsmall : ((waveIndices x).card : ℝ) * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1))
    (hsize : ((waveIndices x).card : ℝ) * (δ + B) ≤ 2^T)
    (hrank : ∀ t : Fin (m*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m-1)) +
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
      ∀ (τ : K →+* ℂ) i j, ‖τ (Z t u i j)‖ ≤ B)
    {W : ℝ} {L : ℕ} (hδ : 0 ≤ δ) (hdl : d ≤ 2^L) (hnl : 3*(m*s)+2*L ≤ 2*U)
    (hJlog : normalizedLogNorm J ≤ W * Real.log 2)
    (hW : ((U+U*(m*s+1)+(bits+2)*2+(bits*2+5)*(m*s)+1 : ℕ) : ℝ) ≤ W) :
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
        Nonempty (GridInput σ base U W) := by
  obtain ⟨u,hu',v,hv,hv',C,out,input,hcR,hc,ho,hi,hc',ho',hi',terms,eq,cost,len,err,
      hbase,G,hG,hlog,den,size⟩ :=
    wholeFull σ.toRingHom ii hii bits e f A D hda ha hd' x E Z hE he
      hM hsmall hsize hrank hrd hbits hd hn hu hm hp hx hx' w data J hJ hden hB hall
  have hdp : 0 < d := by
    let a := data.symm (Classical.choice (inferInstance : Nonempty (sliceData H m N s)))
    exact lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  have hbW : (bits : ℝ) ≤ W := by
    refine le_trans ?_ hW
    exact_mod_cast (show bits ≤ U+U*(m*s+1)+(bits+2)*2+(bits*2+5)*(m*s)+1 by omega)
  have hcount := shifted_count hdl hnl
  refine ⟨u,hu',v,hv,hv',C,out,input,hcR,hc,ho,hi,hc',ho',hi',terms,eq,cost,len,err,
    hbase,⟨⟨hdp,hcount,_,?_,?_,size,err,bits,G,J,hG,den,hbW,hJlog,hlog⟩⟩⟩
  · positivity
  · exact shifted_size hcount hd hrd (by omega) (by omega) (by omega)
      (Nat.cast_nonneg _) hB hδ hsize hW

end Q484.MovingCompare

