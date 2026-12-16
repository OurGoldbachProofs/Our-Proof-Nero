import Q484.HeightGrid.PolynomialExclusion
import Q484.MovingCompare.OrbitLetters
import Q484.Compression.OrbitWordRank
import Q484.Compression.ProductBounds
import Q484.Tensor.OrbitSelection
import Q484.General.PolynomialWordEval
import Q484.MovingCompare.OrbitStream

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

private theorem orbit_block_bound (V : Ξ → Matrix X X ℂ)
    (w : List Ξ) {b : ℝ} (h : ∀ a ∈ w, ∀ i j, ‖V a i j‖ ≤ b) (i j : X) :
    ‖(w.map V).prod i j‖ ≤ ((Fintype.card X : ℝ) * b)^w.length := by
  induction w generalizing i j with
  | nil => by_cases he : i = j <;> simp [he]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    exact (productEntry_norm_le (h a (by simp))
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))) i j).trans (by apply le_of_eq; ring)

theorem orbit_polynomial_model (v : OrbitLetters τ g x Z digits)
    (node : W → K) (scale : K)
    (out : Matrix (sliceEndpoint H m N s) X K) (input : Matrix X (sliceEndpoint H m N s) K)
    (op : Fin (m*s) × Bool → ℕ → Matrix X X (MvPolynomial W K))
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (hop : ∀ t j, j ∈ waveIndices x →
      (op t j).map (eval node) = ((digits t (u t j)).map Z).prod)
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
    (ha : ∀ t i j, ‖(((∑ l ∈ waveIndices x, (C (w t l) : MvPolynomial W K) • op t l) +
      (c t).map C).map (eval node)).map (orbitEmbedding τ g) i j‖ + δ ≤ R)
    (ho : ∀ i j, ‖(orbitEmbedding τ g scale • out.map (orbitEmbedding τ g)) i j‖ ≤ R)
    (hi : ∀ i j, ‖input.map (orbitEmbedding τ g) i j‖ ≤ R)
    (hcore : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card v.H : ℝ) * v.matrixSize)^(digits t (u t j)).length) ≤ coreBound)
    (hbudget : (Fintype.card X : ℝ)^2 * v.U * R * v.V + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v.U * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * v.V) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits₀ ≤ entryBound) (hdigits : cap ≤ 2^digits₀)
    (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W K) • op t j) + (c t).map C
    RegisterModel v.H v.I H m N s (Fintype.card v.A) digits₀
      (rank + (waveIndices x).card * (fee + fee)) entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval node)).map (orbitEmbedding τ g)) := by
  refine polynomial_register_model v.i v.p v.hip (orbitEmbedding τ g).toRingHom node scale out input op w c
    (fun t j => ((digits t (u t j)).map v.core).prod)
    (fun t j b => ((digits t (u t j)).map fun l => v.M l b).prod)
    (fun _ _ => fee) (fun _ _ => fee)
    (fun t j => (Fintype.card X : ℝ)^(digits t (u t j)).length *
      ((digits t (u t j)).length + 1 : ℕ) * v.digitSize^(digits t (u t j)).length * v.digitError)
    (waveIndices x) ?_ ?_ R δ hd he ha ho hi v.V v.U coreBound cap entryBound budget digits₀
    (rank + (waveIndices x).card * (fee + fee)) hV hU hR hb v.hV v.hU
    (fun t j => ((Fintype.card v.H : ℝ) * v.matrixSize)^(digits t (u t j)).length)
    ?_ hcore ?_ hbudget hleft hright hcap hentry hdigits tolerance htol
  · intro t j hj
    have h := v.split t (u t j) (hu t j hj)
    obtain ⟨model,hr,hm⟩ := orbitWordSelection (orbitEmbedding τ g).toRingHom Z
      v.core v.error v.ε (digits t (u t j)) v.digitSize v.digitError v.hDigit v.hError
      (fun l hl => (h l hl).1) (fun l hl i k => ((h l hl).2 i k).1)
      (fun l hl i k => ((h l hl).2 i k).2.1) (fun l hl i k => ((h l hl).2 i k).2.2)
    rw [hop t j hj]
    refine ⟨-(((digits t (u t j)).map v.core).prod - model),
      ((digits t (u t j)).map Z).prod.map (orbitEmbedding τ g).toRingHom - model, by abel, ?_, ?_⟩
    · have hn (Y : Matrix X X ℂ) : (-Y).rank ≤ Y.rank := by
        simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix X X ℂ) Y
      exact (hn _).trans (hr.trans (hrank t (u t j)).1)
    · intro i k
      rw [Matrix.sub_apply, norm_sub_rev]
      exact hm i k
  · intro t j hj
    refine le_trans ?_ (hrank t (u t j)).2
    simpa using orbit_word_rank v.i v.p v.hip
      (fun l : {l // l ∈ digits t (u t j)} => v.core l.val)
      (fun l => v.M l.val) (fun l => v.cost l.val)
      (fun l => v.grid t (u t j) (hu t j hj) l.val l.property) (digits t (u t j)).attach
  · intro t j hj b
    exact orbit_block_bound (fun l => v.M l b) (digits t (u t j))
      (fun l hl => v.hM t (u t j) (hu t j hj) l hl b)
  · intro t
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_add]
    have ht : ((c t).map (orbitEmbedding τ g).toRingHom).rank ≤ rank := hc t
    omega

omit [NumberField K] in
theorem orbit_word_eval (node : W → K) (letters : Ξ → Matrix X X (MvPolynomial W K))
    (hl : ∀ l, (letters l).map (eval node) = Z l) (u : Fin (m*s) × Bool → ℕ → ℤ) :
    ∀ t j, j ∈ waveIndices x →
      ((digits t (u t j)).map letters).prod.map (eval node) = ((digits t (u t j)).map Z).prod := by
  intro t j _
  rw [polynomial_word_eval, show (fun l => (letters l).map (eval node)) = Z from funext hl]

omit [NumberField K] in
theorem orbit_slice_eval (node : W → K)
    (out : Matrix (sliceEndpoint H m N s) X K) (input : Matrix X (sliceEndpoint H m N s) K)
    (op : Fin (m*s) × Bool → ℕ → Matrix X X (MvPolynomial W K))
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hop : ∀ t j, j ∈ waveIndices x →
      (op t j).map (eval node) = ((digits t (u t j)).map Z).prod) :
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial W K) • op t j) + (c t).map C
    ∀ l k, (sliceMatrix poly word (out.map C) (input.map C)).map (eval node) l k =
      sliceK ((fun t => ∑ j ∈ waveIndices x, w t j • ((digits t (u t j)).map Z).prod) + c)
        word out input (l.1,l.2,k) := by
  intro poly l k
  have hp : (fun t => (poly t).map (eval node)) =
      (fun t => ∑ j ∈ waveIndices x, w t j • ((digits t (u t j)).map Z).prod) + c := by
    funext t
    ext i j : 1
    simp only [poly, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_sum, map_mul, eval_C, Pi.add_apply]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro q hq
    rw [← hop t q hq, Matrix.map_apply]
  have h₁ : (out.map C).map (eval node) = out := by ext; simp
  have h₂ : (input.map C).map (eval node) = input := by ext; simp
  rw [sliceMatrix_map, hp, h₁, h₂, sliceMatrix_sliceK]

open Q484.Height Q484.Crystal Q484.Readout

theorem orbit_corrected_register {I J Core Rep : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
    (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ) (σ : K →ₐ[ℚ] ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I J → Fin L)
    (P : (sliceWords m s × sliceEndpoint H m N s) → sliceEndpoint H m N s →
      Word I J r → MvPolynomial (MarkParam I J) K) (y : MarkPower I J r)
    (weight : Word I J r → K) (err : Word I J r → ℝ) (mismatch : ℝ)
    (value : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) K)
    (hexact : ∀ l k, value l k = ∑ w, eval (fun j => gridNode K (i j)) (P l k w) * weight w)
    (hword : ∀ w, ‖tensorAction (2*r)
      (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some i)) n hn Ω U hτ)⁻¹) y w -
      σ (weight w)‖ ≤ err w)
    (hsum : ∀ l k, (∑ w, ‖σ (eval (fun j => gridNode K (i j)) (P l k w))‖ * err w) ≤ mismatch)
    {copies bits width : ℕ} {entryBound budget tol tolerance : ℝ}
    (h : RegisterModel Core Rep H m N s copies bits width entryBound budget tol (value.map σ))
    (htol : mismatch + tol ≤ tolerance) :
    RegisterModel Core Rep H m N s copies bits width entryBound budget tolerance
      (Matrix.of fun l k => correctedSite row col r a σ U n hn Ω hτ i (P l k) y) := by
  obtain ⟨blocks, change, right, left, model, h₁, h₂, h₃, h₄, h₅, he, hm⟩ := h
  refine ⟨blocks, change, right, left, model, h₁, h₂, h₃, h₄, h₅, ?_, hm⟩
  intro l k
  have hh := correctedSite_wordwise row col r a σ U n hn Ω hτ i (P l k) y
    weight err mismatch (value l k) (hexact l k) hword (hsum l k)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hh (he l k)).trans htol)

open scoped Classical
variable [Fintype (K ≃ₐ[F] K)]

theorem stream_polynomial_model {event : (K ≃ₐ[F] K) → Prop} {time base degree : ℕ}
    {size radius prec : ℝ} (p : OrbitStream event time base degree size radius prec)
    (b : ↥(badSet event))
    (node : W → K) (scale : K)
    (out : Matrix (sliceEndpoint p.H p.n p.N₀ p.l) p.X K) (input : Matrix p.X (sliceEndpoint p.H p.n p.N₀ p.l) K)
    (op : Fin (p.n*p.l) × Bool → ℕ → Matrix p.X p.X (MvPolynomial W K))
    (w : Fin (p.n*p.l) × Bool → ℕ → K) (c : Fin (p.n*p.l) × Bool → Matrix p.X p.X K)
    (u : Fin (p.n*p.l) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices p.x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊p.x^3/2⌋₊)
    (hop : ∀ t j, j ∈ waveIndices p.x →
      (op t j).map (eval node) = ((p.digits t (u t j)).map p.Z).prod)
    (digits₀ : ℕ)
    (hc : ∀ t, ((c t).map (orbitEmbedding p.τ b.val)).rank ≤ p.r)
    (R δ coreBound cap entryBound budget tolerance : ℝ)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) (hb : 0 ≤ coreBound)
    (he : ∀ t, (∑ j ∈ waveIndices p.x, ‖orbitEmbedding p.τ b.val (w t j)‖ *
      ((Fintype.card p.X : ℝ)^(p.digits t (u t j)).length *
        ((p.digits t (u t j)).length + 1 : ℕ) * ((2:ℝ)^size)^(p.digits t (u t j)).length * ((2:ℝ)^(-(7/4:ℝ)*prec)))) ≤ δ)
    (ha : ∀ t i j, ‖(((∑ l ∈ waveIndices p.x, (C (w t l) : MvPolynomial W K) • op t l) +
      (c t).map C).map (eval node)).map (orbitEmbedding p.τ b.val) i j‖ + δ ≤ R)
    (ho : ∀ i j, ‖(orbitEmbedding p.τ b.val scale • out.map (orbitEmbedding p.τ b.val)) i j‖ ≤ R)
    (hi : ∀ i j, ‖input.map (orbitEmbedding p.τ b.val) i j‖ ≤ R)
    (hcore : ∀ t, (∑ j ∈ waveIndices p.x, ‖orbitEmbedding p.τ b.val (w t j)‖ *
      ((Fintype.card (p.v b).H : ℝ) * ((2:ℝ)^size))^(p.digits t (u t j)).length) ≤ coreBound)
    (hbudget : (Fintype.card p.X : ℝ)^2 * (p.v b).U * R * (p.v b).V + coreBound ≤ budget)
    (hleft : (Fintype.card p.X : ℝ) * ((p.v b).U * R) ≤ cap)
    (hright : (Fintype.card p.X : ℝ) * (R * (p.v b).V) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits₀ ≤ entryBound) (hdigits : cap ≤ 2^digits₀)
    (htol : (Fintype.card p.X : ℝ) * R * ((Fintype.card p.X : ℝ)^(p.n*p.l) *
      ((p.n*p.l+1 : ℕ) : ℝ) * R^(p.n*p.l)) * δ ≤ tolerance) :
    let poly := fun t => (∑ j ∈ waveIndices p.x, (C (w t j) : MvPolynomial W K) • op t j) + (c t).map C
    LetterVolume (p.n*p.l) p.d time (Fintype.card (p.v b).A) (Fintype.card (p.v b).I)
      (Fintype.card (p.v b).H) (p.r + (waveIndices p.x).card * (p.cap b + p.cap b)) ∧
    RegisterModel (p.v b).H (p.v b).I p.H p.n p.N₀ p.l (Fintype.card (p.v b).A) digits₀
      (p.r + (waveIndices p.x).card * (p.cap b + p.cap b)) entryBound budget tolerance
      ((scale • (sliceMatrix poly word (out.map C) (input.map C)).map (eval node)).map (orbitEmbedding p.τ b.val)) := by
  intro poly
  refine ⟨p.volume b, ?_⟩
  refine orbit_polynomial_model (p.v b) node scale out input op w c u hu hop
    (p.cap b) p.r digits₀ (p.hrank b) hc R δ coreBound cap entryBound budget tolerance
    (p.hU₀ b) (p.hV₀ b) hR hd hb ?_ ha ho hi ?_ hbudget hleft hright hcap hentry hdigits htol
  · intro t
    refine le_trans (Finset.sum_le_sum ?_) (he t)
    intro j _
    have hs : 0 ≤ (p.v b).digitSize := zero_le_one.trans (p.v b).hDigit
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (p.hsize b) _) (by positivity))
        (p.herr b) (p.v b).hError (by positivity)) (norm_nonneg _)
  · intro t
    refine le_trans (Finset.sum_le_sum ?_) (hcore t)
    intro j _
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (p.hM₀ b))
        (mul_le_mul_of_nonneg_left (p.hmatrix b) (Nat.cast_nonneg _)) _) (norm_nonneg _)

theorem stream_endpoint_cost {event : (K ≃ₐ[F] K) → Prop} {time base degree : ℕ}
    {size radius prec : ℝ} (p : OrbitStream event time base degree size radius prec)
    (b : ↥(badSet event)) {R coreBound budget cap : ℝ} (hR : 0 ≤ R)
    (hbudget : (Fintype.card p.X : ℝ)^2 * 2^(p.height/3) * R * 2^(p.height/3) + coreBound ≤ budget)
    (hend : (Fintype.card p.X : ℝ) * (2^(p.height/3) * R) ≤ cap) :
    (Fintype.card p.X : ℝ)^2 * (p.v b).U * R * (p.v b).V + coreBound ≤ budget ∧
    (Fintype.card p.X : ℝ) * ((p.v b).U * R) ≤ cap ∧
    (Fintype.card p.X : ℝ) * (R * (p.v b).V) ≤ cap := by
  refine ⟨le_trans ?_ hbudget, le_trans ?_ hend, le_trans ?_ hend⟩
  · exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (p.hU b) (by positivity)) hR)
        (p.hV b) (p.hV₀ b) (by positivity)) le_rfl
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (p.hU b) hR) (Nat.cast_nonneg _)
  · rw [mul_comm R]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (p.hV b) hR) (Nat.cast_nonneg _)

end Q484.HeightGrid
