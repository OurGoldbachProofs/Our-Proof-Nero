import Q484.MovingCompare.Grid

namespace Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Spectral Q484.Compression
open scoped NumberField

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem shifted_count {n d L U : ℕ} (hd : d ≤ 2^L) (hn : 3*n+2*L ≤ 2*U) :
    Real.sqrt (Fintype.card (Entry n d)) ≤ (2 : ℝ)^U := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  have hc : Fintype.card (Entry n d) ≤ (2^U : ℕ)^2 := by
    simp only [Entry, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast hc

theorem shifted_size {n U bits M T r card : ℕ} {W B δ count wave : ℝ}
    (hc : count ≤ (2 : ℝ)^U) (hcard : card ≤ 2^(U/2))
    (hrd : r ≤ 2^U) (hu : U ≤ bits) (hm : M ≤ bits)
    (ht : 2*U+2*M+T+1 ≤ bits)
    (hw : 0 ≤ wave) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hsize : wave * (δ+B) ≤ 2^T)
    (hW : ((U+U*(n+1)+(bits+2)*2+(bits*2+5)*n+1 : ℕ) : ℝ) ≤ W) :
    count * ((card : ℝ)^(n+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
      (wave * ((1 + 2 / (2 : ℝ)^bits) * B) +
       (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^n)
      + 1 ≤ (2 : ℝ)^W := by
  have hp {a b : ℕ} (h : a ≤ b) : (2 : ℝ)^a ≤ 2^b :=
    pow_le_pow_right₀ (by norm_num) h
  have hb : (1 : ℝ) ≤ 2^bits := one_le_pow₀ (by norm_num)
  have hf : 2 / (2 : ℝ)^bits ≤ 2 := div_le_self (by norm_num) hb
  have h1 : (card : ℝ) ≤ 2^U := by
    exact_mod_cast hcard.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self U 2))
  have h2 : (2 : ℝ)^M + 2 / (2 : ℝ)^bits ≤ 2^(bits+2) := by
    rw [pow_add]; linarith only [hp hm, hf, hb]
  have h3 : wave * B ≤ 2^bits :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) hw).trans
      (hsize.trans (hp (by omega)))
  have h4 : (r : ℝ) ≤ 2^bits := (show (r : ℝ) ≤ 2^U by exact_mod_cast hrd).trans (hp hu)
  have h5 : (2 : ℝ)^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits ≤ 4 * 2^bits := by
    linarith only [hp ht, hf, hb]
  have h6 : 1 + 2 / (2 : ℝ)^bits ≤ 3 := by linarith only [hf]
  have h7 : wave * ((1 + 2 / (2 : ℝ)^bits) * B) +
       (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits)
       ≤ 2^(bits*2+5) := by
    rw [pow_add (2 : ℝ) (bits*2) 5, pow_mul (2 : ℝ) bits 2, mul_left_comm wave]
    have hw' := mul_le_mul h6 h3 (mul_nonneg hw hB) (by norm_num)
    have hr' := mul_le_mul (mul_le_mul h4 h6 (by positivity) (by positivity)) h5
      (by positivity) (by positivity)
    nlinarith only [hw',hr',hb, sq_nonneg ((2 : ℝ)^bits)]
  have hall := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (card : ℝ)^(n+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
      (wave * ((1 + 2 / (2 : ℝ)^bits) * B) +
       (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^n by positivity)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hW)
  rw [Real.rpow_natCast]
  have hsum : (1 : ℝ) ≤ 2^(U+U*(n+1)+(bits+2)*2+(bits*2+5)*n) := one_le_pow₀ (by norm_num)
  conv_rhs => rw [pow_succ, mul_two]
  refine add_le_add (hall.trans ?_) hsum
  conv_rhs =>
    rw [pow_add, pow_add, pow_add, pow_mul (2 : ℝ) U (n+1),
      pow_mul (2 : ℝ) (bits+2) 2, pow_mul (2 : ℝ) (bits*2+5) n]
    rw [mul_assoc ((2 : ℝ)^U) _ _, mul_assoc ((2 : ℝ)^U) _ _]
  gcongr

theorem shiftedFull_grid {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type}
    {K I : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    [Nonempty (sliceData H m N s)]
    (σ : K →ₐ[ℚ] ℂ) (ii : K) (hii : σ ii = Complex.I) (bits : ℕ)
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
    shiftedFull σ.toRingHom ii hii bits e f A D hda had ha hd' x E Z hE he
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
