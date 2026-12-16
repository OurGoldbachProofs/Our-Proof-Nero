import Q484.Tensor.AllResidual

namespace Q484.Criterion

open NumberField MvPolynomial Q484.Spectral Q484.Tensor

/-- Choose a common grid coefficient array, then lift it simultaneously
at all places. The lift and denominator inputs are independent of the
analytic estimates used to choose the grid coefficients. -/
theorem assemble_selected_grid {P : Type*} [Field P] (fp : P)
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
    ∃ data : LocalData fp F ((Fin t → I) × (Fin t → J)) q R,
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
    hξ := hξ
    hA := hint
  }, rfl, rfl, rfl, lift, rfl, hvalid⟩

end Q484.Criterion

