import Q484.Tensor.SelectedPath
import Q484.Criterion.SampleLifts

namespace Q484.Criterion

open NumberField MvPolynomial Q484.Tensor Q484.Spectral

theorem assemble_path_lifts {P : Type*} [Field P] (fp : P) {F I J V : Type} [Field F] [NumberField F]
    [Fintype J] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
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
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (valid : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧ valid v i z)
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      localMultiple (2 ^ q) (R m : Set F) ξ)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s → ∀ j, A j ∈ R m) :
    ∃ data : LocalData fp F ((Fin t → I) × (Fin t → J)) q R,
      data.A = A ∧ data.ξ = ξ ∧ data.s = s ∧
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ A lift T ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  exact assemble_selected_path fp s R K σ hσ ultra hr t d n L D hn hL hD x nodes hnodes
    W E B δ hB hd hw he A T hA hT q ξ bound hm hsize hscale
    (fun m v i => sampleDenominator (R m) (T v i))
    (fun _ _ _ _ _ _ hb j => hb j) valid
    (sample_grid_lifts q ξ s R T hs loc valid select) hξ hint

end Q484.Criterion
