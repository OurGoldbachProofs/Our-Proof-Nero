import Q484.HeightGrid.OrbitPolynomial
import Q484.HeightGrid.WordEndpoint

namespace Q484.HeightGrid
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
open Q484.MovingCompare Q484.General Q484.Criterion Matrix MvPolynomial
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s H N : ℕ}
    {X : Type} [Fintype X] [DecidableEq X] {Ξ W : Type}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

noncomputable section

variable {D : Type}

def weightedLetters (base : Ξ → D → Matrix X X K) (weight : Ξ → D → MvPolynomial W K)
    (S : Finset D) (q : Ξ) : Matrix X X (MvPolynomial W K) :=
  ∑ j ∈ S, weight q j • (base q j).map C

def sampledLetters (base : Ξ → D → Matrix X X K) (weight : Ξ → D → MvPolynomial W K)
    (S : Finset D) (node : W → K) (q : Ξ) : Matrix X X K :=
  ∑ j ∈ S, eval node (weight q j) • base q j

omit [NumberField K] [Fintype X] [DecidableEq X] in
theorem weightedLetters_eval (base : Ξ → D → Matrix X X K) (weight : Ξ → D → MvPolynomial W K)
    (S : Finset D) (node : W → K) (q : Ξ) :
    (weightedLetters base weight S q).map (eval node) = sampledLetters base weight S node q := by
  ext i j : 1
  simp only [weightedLetters, sampledLetters, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, eval_C]

def sampledOps (letters : Ξ → Matrix X X (MvPolynomial W K))
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (t : Fin (m*s) × Bool) (j : ℕ) := ((digits t (u t j)).map letters).prod

omit [NumberField K] in
theorem sampled_origin (base : Ξ → D → Matrix X X K) (weight : Ξ → D → MvPolynomial W K)
    (S : Finset D) (origin : W → K) (h : ∀ q, sampledLetters base weight S origin q = Z q)
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (out : Matrix (sliceEndpoint H m N s) X K) (input : Matrix X (sliceEndpoint H m N s) K) :
    let op := sampledOps (weightedLetters base weight S) digits u
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W K) • op t j) + (c t).map C
    ∀ l k, (sliceMatrix poly word (out.map C) (input.map C)).map (eval origin) l k =
      sliceK ((fun t => ∑ j ∈ waveIndices x, w t j • ((digits t (u t j)).map Z).prod) + c)
        word out input (l.1,l.2,k) := by
  exact orbit_slice_eval origin out input _ w c u
    (orbit_word_eval (digits := digits) origin (weightedLetters base weight S)
      (fun q => (weightedLetters_eval base weight S origin q).trans (h q)) u)

omit [NumberField K] in
theorem sampled_out_expansion {T : Type} [Fintype T]
    (node : W → K) (scale : K) (poly : Fin (m*s) × Bool → Matrix X X (MvPolynomial W K))
    (out : T → Matrix (sliceEndpoint H m N s) X K) (weight : T → K)
    (input : Matrix X (sliceEndpoint H m N s) K)
    (l : sliceWords m s × sliceEndpoint H m N s) (k : sliceEndpoint H m N s) :
    (scale • (sliceMatrix poly word ((∑ b, weight b • out b).map C) (input.map C)).map (eval node)) l k =
      ∑ b, eval node (C scale * sliceMatrix poly word ((out b).map C) (input.map C) l k) * weight b := by
  have hout : (∑ b, weight b • out b).map (C : K →+* MvPolynomial W K) =
      ∑ b, (C (weight b) : MvPolynomial W K) • (out b).map (C : K →+* MvPolynomial W K) := by
    ext i j : 1
    simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_sum]
  rw [hout]
  simp only [sliceMatrix, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply, map_sum, map_mul, eval_C, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  ring

open Q484.Height Q484.Crystal Q484.Readout

theorem sampled_exact_endpoint {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I J → Fin L) (y : MarkPower I J r)
    (σ : K →ₐ[ℚ] ℂ) (scale : K)
    (poly : Fin (m*s) × Bool → Matrix X X (MvPolynomial (MarkParam I J) K))
    (out : Word I J r → Matrix (sliceEndpoint H m N s) X K)
    (input : Matrix X (sliceEndpoint H m N s) K)
    (l : sliceWords m s × sliceEndpoint H m N s) (k : sliceEndpoint H m N s) :
    let node := fun j => gridNode K (i j)
    let ops := fun t => ((poly t).map (eval node)).map σ
    let left := fun b => σ scale • (out b).map σ
    let P := fun b => C scale * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k
    Q484.Tensor.sliceMatrix ops word (wordEndpoint row col r a U n hn Ω hτ i left y)
      (input.map σ) l k = correctedSite row col r a σ U n hn Ω hτ i P y := by
  intro node ops left P
  rw [Q484.Tensor.sliceMatrix_sliceK]
  refine wordEndpoint_apply row col r a U n hn Ω hτ i left y σ P
    ((word l.1).map ops).prod (input.map σ) l.2 k ?_
  intro b
  have h₁ : ((out b).map C).map (eval node) = out b := by ext; simp
  have h₂ : (input.map C).map (eval node) = input := by ext; simp
  have hh := Q484.Tensor.sliceMatrix_map (eval node) poly word ((out b).map C) (input.map C)
  rw [h₁,h₂] at hh
  have hh' := congrArg (fun M => M.map σ.toRingHom) hh
  rw [Q484.Tensor.sliceMatrix_map σ.toRingHom] at hh'
  have hv := congrArg (fun M => M l k) hh'
  simp only [Matrix.map_apply] at hv
  change _ = σ (eval node (C scale * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k))
  rw [map_mul, eval_C, map_mul]
  change _ = σ scale * σ.toRingHom (eval node _)
  rw [hv]
  simp only [left, ops, Q484.Tensor.sliceMatrix, Matrix.of_apply, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
  rfl

theorem orbit_sampled_register {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I J → Fin L) (y : MarkPower I J r)
    (base : Ξ → D → Matrix X X K) (coef : Ξ → D → MvPolynomial (MarkParam I J) K)
    (S : Finset D) (scale : K)
    (out : Word I J r → Matrix (sliceEndpoint H m N s) X K)
    (input : Matrix X (sliceEndpoint H m N s) K)
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (weight : Word I J r → K) (err : Word I J r → ℝ) (mismatch tol : ℝ)
    (hword : ∀ b, ‖tensorAction (2*r)
      (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some i)) n hn Ω U hτ)⁻¹) y b -
      orbitEmbedding τ g (weight b)‖ ≤ err b) :
    let node := fun j => gridNode K (i j)
    let op := sampledOps (weightedLetters base coef S) digits u
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial (MarkParam I J) K) • op t j) + (c t).map C
    let P := fun l k b => C scale * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k
    ∀ (v : OrbitLetters τ g x (sampledLetters base coef S node) digits)
    (fee rank digits₀ : ℕ)
    (hrank : ∀ t z, ((digits t z).map fun l => (v.error l).rank).sum ≤ fee ∧
      (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
        ((digits t z).map v.cost).sum ≤ fee)
    (hc : ∀ t, ((c t).map (orbitEmbedding τ g)).rank ≤ rank)
    (R δ coreBound cap entryBound budget tolerance : ℝ)
    (hU : 0 ≤ v.U) (hV : 0 ≤ v.V) (hR : 0 ≤ R) (hd : 0 ≤ δ) (hb : 0 ≤ coreBound)
    (he : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card X : ℝ)^(digits t (u t j)).length *
        ((digits t (u t j)).length + 1 : ℕ) * v.digitSize^(digits t (u t j)).length * v.digitError)) ≤ δ)
    (ha : ∀ t i j, ‖(((∑ l ∈ waveIndices x, (C (w t l) : MvPolynomial (MarkParam I J) K) • op t l) +
      (c t).map C).map (eval node)).map (orbitEmbedding τ g) i j‖ + δ ≤ R)
    (ho : ∀ i j, ‖(orbitEmbedding τ g scale • (∑ b, weight b • out b).map (orbitEmbedding τ g)) i j‖ ≤ R)
    (hi : ∀ i j, ‖input.map (orbitEmbedding τ g) i j‖ ≤ R)
    (hcore : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card v.H : ℝ) * v.matrixSize)^(digits t (u t j)).length) ≤ coreBound)
    (hbudget : (Fintype.card X : ℝ)^2 * v.U * R * v.V + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v.U * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * v.V) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits₀ ≤ entryBound) (hdigits : cap ≤ 2^digits₀)
    (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tol)
    (hsum : ∀ l k, (∑ b, ‖orbitEmbedding τ g (eval node (P l k b))‖ * err b) ≤ mismatch)
    (hpaid : mismatch + tol ≤ tolerance),
    RegisterModel v.H v.I H m N s (Fintype.card v.A) digits₀
      (rank + (waveIndices x).card * (fee + fee)) entryBound budget tolerance
      (Matrix.of fun l k => correctedSite row col r a (orbitEmbedding τ g) U n hn Ω hτ i (P l k) y) := by
  intro node op poly P v fee rank digits₀ hrank hc R δ coreBound cap entryBound budget tolerance
    hU hV hR hd hb he ha ho hi hcore hbudget hleft hright hcap hentry hdigits htol hsum hpaid
  refine orbit_corrected_register row col r a (orbitEmbedding τ g) U n hn Ω hτ i P y
    weight err mismatch _ (sampled_out_expansion node scale poly out weight input) hword hsum ?_ hpaid
  exact orbit_polynomial_model v node scale (∑ b, weight b • out b) input op w c u hu
    (orbit_word_eval (digits := digits) node (weightedLetters base coef S)
      (weightedLetters_eval base coef S node) u)
    fee rank digits₀ hrank hc R δ coreBound cap entryBound budget tol
    hU hV hR hd hb he ha ho hi hcore hbudget hleft hright hcap hentry hdigits htol

end
end Q484.HeightGrid
