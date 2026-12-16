import Q484.Criterion.LocalAssembly
import Q484.Tensor.LocalPath

namespace Q484.Quant
open NumberField MvPolynomial Q484.Spectral Q484.Tensor Q484.Criterion

/-- Keep the actual residual estimate, including at a nonzero parameter. -/
structure SmallLocalData {K : Type*} [Field K] (fp : K) (F J : Type)
    [Field F] [NumberField F] (q : ℕ) (R : Ideal (RingOfIntegers F) → Subring F)
    where
  L : Type
  s : Finset (Ideal (RingOfIntegers F))
  samples : Ideal (RingOfIntegers F) → Finset L
  ξ : F
  A : J → F
  lift : Ideal (RingOfIntegers F) → L → F
  T : Ideal (RingOfIntegers F) → L → J → F
  c : Ideal (RingOfIntegers F) → L → F
  D : ∀ M : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → L → Submodule (R M) F
  hden : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ v ∈ s, ∀ i ∈ samples v,
      ∀ d ∈ D M v i, ∀ j, d * T v i j ∈ R M
  hzero : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ v ∈ s, v ≠ M → ∀ i ∈ samples v,
      localMultiple (2 ^ q) (D M v i : Set F) (lift v i)
  hcong : ∀ M : Ideal (RingOfIntegers F), M ∈ s → M.IsMaximal → ∀ i ∈ samples M,
      localMultiple (2 ^ q) (D M M i : Set F) (ξ * c M i - lift M i)
  hres : fp = 0 → ∀ M : Ideal (RingOfIntegers F), M ∈ s → M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (R M : Set F)
        (ξ * (A j - ∑ i ∈ samples M, c M i * T M i j))
  hout : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → M ∉ s → ∀ j,
      localMultiple (2 ^ q) (R M : Set F) (ξ * A j)
  residual : ∀ M : Ideal (RingOfIntegers F), M ∈ s → M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (R M : Set F)
        (ξ * (A j - ∑ i ∈ samples M, c M i * T M i j))

def SmallLocalData.X {K : Type*} [Field K] {fp : K} {F J : Type}
    [Field F] [NumberField F] {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F}
    (B : SmallLocalData fp F J q R) : J → F :=
  rawTraceArray B.s B.samples B.ξ B.A B.lift B.T

theorem SmallLocalData.unconditional {K : Type*} [Field K] {fp : K} {F J : Type}
    [Field F] [NumberField F] {q : ℕ} {R : Ideal (RingOfIntegers F) → Subring F}
    (B : SmallLocalData fp F J q R) (j : J) :
    ∀ M : Ideal (RingOfIntegers F), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set F) (B.X j) := by
  classical
  intro M hM
  unfold SmallLocalData.X rawTraceArray
  by_cases hs : M ∈ B.s
  · exact selected_trace_mem B.s M hs B.samples (B.D M) B.lift (fun v i => B.T v i j)
      B.ξ (B.A j) (B.c M) (B.residual M hs hM j) (B.hcong M hs hM) (B.hzero M hM)
      (fun v hv i hi d hd => B.hden M hM v hv i hi d hd j)
  · have hm := B.hout M hM hs j
    exact unselected_trace_mem B.s B.samples (B.D M) B.lift (fun v i => B.T v i j) hm
      (fun v hv => B.hzero M hM v hv (fun e => hs (e ▸ hv)))
      (fun v hv i hi d hd => B.hden M hM v hv i hi d hd j)

/-- Choose a common grid coefficient array, then lift it simultaneously
at all places. The lift and denominator inputs are independent of the
analytic estimates used to choose the grid coefficients. -/
theorem assemble_small_selected_grid {P : Type*} [Field P] (fp : P)
    {F I J V : Type} [Field F] [NumberField F]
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
    (hg : ∀ v i j, ‖eval (x v) (p v i j)‖ ≤ B v)
    (he : ∀ v i j, ‖M v i j - eval (x v) (p v i j)‖ ≤ δ v)
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) →
      (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ v ij, σ v (A ij) = pathTensor (M v) ij.1 ij.2)
    (hT : ∀ v a ij, σ v (T v.val a ij) =
      pathTensor ((p v).map (eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ v a ij, ‖σ v (T v.val a ij)‖ ≤ bound v)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ t) ≤ ‖σ v ((2 : F) ^ q)‖)
    (D : ∀ m : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → Submodule (R m) F)
    (hden : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, ∀ i,
      ∀ b ∈ D m v i, ∀ j, b * T v i j ∈ R m)
    (valid : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F → Prop)
    (hlift : ∀ c : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
        (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, v ≠ m → ∀ i,
          localMultiple (2 ^ q) (D m v i : Set F) (lift v i)) ∧
        (∀ m : Ideal (RingOfIntegers F), m ∈ s → m.IsMaximal → ∀ i,
          localMultiple (2 ^ q) (D m m i : Set F) (ξ * c m i - lift m i)) ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i))
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      localMultiple (2 ^ q) (R m : Set F) ξ)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s → ∀ j, A j ∈ R m) :
    ∃ data : SmallLocalData fp F ((Fin t → I) × (Fin t → J)) q R,
      data.A = A ∧ data.ξ = ξ ∧ data.s = s ∧
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ A lift T ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  obtain ⟨c, hc⟩ := all_grid_residual s R K σ hσ ultra hr t d p hp x nodes hnodes
    M B δ hB hd hf hg he A T hA hT q ξ bound hm hsize hscale
  obtain ⟨lift, hzero, hcong, hvalid⟩ := hlift c
  exact ⟨{
    L := V → Fin (t * d + 1)
    s := s
    samples := fun _ => Finset.univ
    ξ := ξ
    A := A
    lift := lift
    T := T
    c := c
    D := D
    hden := fun m hm' v hv i _ => hden m hm' v hv i
    hzero := fun m hm' v hv hne i _ => hzero m hm' v hv hne i
    hcong := fun m hs hm' i _ => hcong m hs hm' i
    hres := fun _ => hc
    residual := hc
    hout := by
      intro M hm hs j
      obtain ⟨b, hb, he⟩ := hξ M hm hs
      exact ⟨b * A j, (R M).mul_mem hb (hint M hm hs j), by rw [he, mul_assoc]⟩
  }, rfl, rfl, rfl, lift, rfl, hvalid⟩




theorem assemble_small_grid_local_data {P : Type*} [Field P] (fp : P)
    {F I J V : Type} [Field F] [NumberField F]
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
    (hg : ∀ v i j, ‖eval (x v) (p v i j)‖ ≤ B v)
    (he : ∀ v i j, ‖M v i j - eval (x v) (p v i j)‖ ≤ δ v)
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) →
      (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ v ij, σ v (A ij) = pathTensor (M v) ij.1 ij.2)
    (hT : ∀ v a ij, σ v (T v.val a ij) =
      pathTensor ((p v).map (eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ v a ij, ‖σ v (T v.val a ij)‖ ≤ bound v)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ t) ≤ ‖σ v ((2 : F) ^ q)‖)
    (D : ∀ m : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → Submodule (R m) F)
    (hden : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, ∀ i,
      ∀ b ∈ D m v i, ∀ j, b * T v i j ∈ R m)
    (hlift : ∀ c : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
        (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, v ≠ m → ∀ i,
          localMultiple (2 ^ q) (D m v i : Set F) (lift v i)) ∧
        (∀ m : Ideal (RingOfIntegers F), m ∈ s → m.IsMaximal → ∀ i,
          localMultiple (2 ^ q) (D m m i : Set F) (ξ * c m i - lift m i)))
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      localMultiple (2 ^ q) (R m : Set F) ξ)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s → ∀ j, A j ∈ R m) :
    ∃ data : SmallLocalData fp F ((Fin t → I) × (Fin t → J)) q R,
      data.A = A ∧ data.ξ = ξ ∧ data.s = s ∧
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ A lift T := by
  have hvalid : ∀ c : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
        (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, v ≠ m → ∀ i,
          localMultiple (2 ^ q) (D m v i : Set F) (lift v i)) ∧
        (∀ m : Ideal (RingOfIntegers F), m ∈ s → m.IsMaximal → ∀ i,
          localMultiple (2 ^ q) (D m m i : Set F) (ξ * c m i - lift m i)) ∧
        ∀ v ∈ s, ∀ _i : V → Fin (t * d + 1), True := by
    intro c
    obtain ⟨l, hl, hc⟩ := hlift c
    exact ⟨l, hl, hc, fun _ _ _ => trivial⟩
  obtain ⟨data,ha,hx,hs,l,heq,_⟩ := assemble_small_selected_grid fp s R K σ hσ ultra hr
    t d p hp x nodes hnodes M B δ hB hd hf hg he A T hA hT q ξ bound hm hsize hscale
    D hden (fun _ _ _ => True) hvalid hξ hint
  exact ⟨data,ha,hx,hs,l,heq⟩

theorem assemble_small_selected_path {P : Type*} [Field P] (fp : P) {F I J V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t d n : ℕ) (L : ∀ v, List (Matrix I I (MvPolynomial V (K v))))
    (D : ∀ v, Matrix I J (MvPolynomial V (K v)))
    (hn : ∀ v, (L v).length = n)
    (hL : ∀ v, ∀ P ∈ L v, ∀ i j, (P i j).totalDegree ≤ d)
    (hD : ∀ v i j, (D v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (nodes : ∀ v, V → Fin (t * ((n + 1) * d) + 1) → K v)
    (hnodes : ∀ v a, Function.Injective (nodes v a))
    (W : ∀ v, List (Matrix I I (K v))) (E : ∀ v, Matrix I J (K v))
    (B δ : ↥s → ℝ) (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v)
    (hw : ∀ v, List.Forall₂ (fun (Y : Matrix I I (K v))
      (P : Matrix I I (MvPolynomial V (K v))) =>
      ∀ i j, localPair (B v) (δ v) (Y i j) (eval (x v) (P i j))) (W v) (L v))
    (he : ∀ v i j, localPair (B v) (δ v) (E v i j) (eval (x v) (D v i j)))
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) →
      (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ v ij, σ v (A ij) = pathTensor ((W v).prod * E v) ij.1 ij.2)
    (hT : ∀ v a ij, σ v (T v.val a ij) =
      pathTensor (((L v).prod * D v).map (eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ v a ij, ‖σ v (T v.val a ij)‖ ≤ bound v)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ n * (B v ^ (n+1)) ^ t) ≤
      ‖σ v ((2 : F) ^ q)‖)
    (den : ∀ m : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) → Submodule (R m) F)
    (hden : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, ∀ i,
      ∀ b ∈ den m v i, ∀ j, b * T v i j ∈ R m)
    (valid : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) → F → Prop)
    (hlift : ∀ c : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) → F,
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) → F,
        (∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ v ∈ s, v ≠ m → ∀ i,
          localMultiple (2 ^ q) (den m v i : Set F) (lift v i)) ∧
        (∀ m : Ideal (RingOfIntegers F), m ∈ s → m.IsMaximal → ∀ i,
          localMultiple (2 ^ q) (den m m i : Set F) (ξ * c m i - lift m i)) ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i))
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      localMultiple (2 ^ q) (R m : Set F) ξ)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s → ∀ j, A j ∈ R m) :
    ∃ data : SmallLocalData fp F ((Fin t → I) × (Fin t → J)) q R,
      data.A = A ∧ data.ξ = ξ ∧ data.s = s ∧
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ A lift T ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  have hpair := fun v => localPathBounds (ultra v) (L v) (D v) (W v) (E v)
    (x v) (zero_le_one.trans (hB v)) (hd v).le (hw v) (he v)
  simp only [hn] at hpair
  refine assemble_small_selected_grid fp s R K σ hσ ultra hr t ((n+1)*d)
    (fun v => (L v).prod * D v) ?_ x nodes hnodes (fun v => (W v).prod * E v)
    (fun v => B v ^ (n+1)) (fun v => δ v * B v ^ n)
    (fun v => one_le_pow₀ (hB v))
    (fun v => mul_pos (hd v) (pow_pos (zero_lt_one.trans_le (hB v)) n))
    (fun v i j => (hpair v i j).1) (fun v i j => (hpair v i j).2.1)
    (fun v i j => (hpair v i j).2.2) A T hA hT q ξ bound hm hsize hscale den hden valid hlift hξ hint
  intro v i j
  simpa only [hn] using polynomialPathDegree (L v) (D v) d (hL v) (hD v) i j

end Q484.Quant




