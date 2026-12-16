import Q484.Tensor.WordScale
import Q484.Tensor.WordDegree
import Q484.Tensor.ValueLifts

namespace Q484.Tensor
open NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxHeartbeats 1800000 in
theorem assemble_word_lifts {P : Type*} [Field P] (fp : P) {F I J V Z U W : Type} [Field F] [NumberField F]
    [Fintype J] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t b r : ℕ) (zs : List Z) (a : Z → Finset W) (w : Z → W → F) (c : Z → Matrix I I F)
    (letters : Z → W → List U) (last : Z → W → U)
    (op : U → Matrix I I F) (sample : Ideal (RingOfIntegers F) → U → Matrix I I (MvPolynomial V F))
    (ae : Finset W) (we : W → F) (ce : Matrix I J F) (letr : W → List U)
    (E : W → Matrix I J F) (D : Ideal (RingOfIntegers F) → W → Matrix I J (MvPolynomial V F))
    (grid : Ideal (RingOfIntegers F) → V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1) → F) :


    let words := zs.map fun z => weightedWords (a z) (w z) (c z) (letters z) op
      (fun k => op (last z k))
    let endpoint := weightedWords ae we ce letr op E
    let poly := fun v : Ideal (RingOfIntegers F) => zs.map fun z => weightedWords (a z) (fun k => C (w z k))
      ((c z).map C) (letters z) (sample v) (fun k => sample v (last z k))
    let term := fun v : Ideal (RingOfIntegers F) => weightedWords ae (fun k => C (we k)) (ce.map C) letr (sample v) (D v)
    let nodes := fun (v : ↥s) (u : V) (r : Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) => σ v (grid v.val u r)
    let A := fun ij : (Fin t → I) × (Fin t → J) => pathTensor (words.prod * endpoint) ij.1 ij.2
    let T := fun (v : Ideal (RingOfIntegers F)) (a : V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) (ij : (Fin t → I) × (Fin t → J)) =>
      pathTensor (((poly v).prod * term v).map (eval (fun u => grid v u (a u)))) ij.1 ij.2
    ∀
    (x : ∀ v, V → K v) (hnodes : ∀ v a, Function.Injective (nodes v a))
    (M ε : ↥s → ℝ) (hM : ∀ v, 1 ≤ M v) (hε : ∀ v, 0 < ε v)
    (hl : ∀ z k, k ∈ a z → (letters z k).length ≤ r)
    (hle : ∀ k ∈ ae, (letr k).length ≤ r)
    (hw : ∀ v z k, k ∈ a z → ‖σ v (w z k)‖ ≤ M v)
    (hc : ∀ v z i j, ‖σ v (c z i j)‖ ≤ M v * M v ^ (r+1))
    (hwe : ∀ v k, k ∈ ae → ‖σ v (we k)‖ ≤ M v)
    (hce : ∀ v i j, ‖σ v (ce i j)‖ ≤ M v * M v ^ (r+1))
    (ha : ∀ v u i j, localPair (M v) (ε v) (σ v (op u i j))
      (eval (x v) (MvPolynomial.map (σ v) (sample v.val u i j))))
    (he : ∀ v k, k ∈ ae → ∀ i j, localPair (M v) (ε v) (σ v (E k i j))
      (eval (x v) (MvPolynomial.map (σ v) (D v.val k i j))))
    (hdeg : ∀ v u i j, (MvPolynomial.map (σ v) (sample v.val u i j)).totalDegree ≤ b)
    (hde : ∀ v k, k ∈ ae → ∀ i j, (MvPolynomial.map (σ v) (D v.val k i j)).totalDegree ≤ b)


    (q : ℕ) (ξ : F)

    (hscale : ∀ v, ‖σ v ξ‖ * ((M v * (ε v * M v ^ r)) * (M v * M v ^ (r+1)) ^ zs.length * ((M v * M v ^ (r+1)) ^ (zs.length+1)) ^ t) ≤
      ‖σ v ((2 : F) ^ q)‖)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (valid : Ideal (RingOfIntegers F) → (V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧ valid v i z)
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      localMultiple (2 ^ q) (R m : Set F) ξ)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s → ∀ j, A j ∈ R m),
    ∃ data : LocalData fp F ((Fin t → I) × (Fin t → J)) q R,
      data.A = A ∧ data.ξ = ξ ∧ data.s = s ∧
      ∃ lift : Ideal (RingOfIntegers F) → (V → Fin (t * ((zs.length + 1) * ((r+1)*b)) + 1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ A lift T ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  intro words endpoint poly term nodes A T x hnodes M ε hM hε hl hle hw hc hwe hce
    ha he hdeg hde q ξ hscale hs loc valid select hξ hint
  choose bound hm hsize using fun v : ↥s => grid_bound (fun a ij => σ v (T v.val a ij))
  let B := fun v : ↥s => M v * M v ^ (r+1)
  let δ := fun v : ↥s => M v * (ε v * M v ^ r)
  have hb : ∀ v, 1 ≤ B v := fun v => one_le_mul_of_one_le_of_one_le (hM v) (one_le_pow₀ (hM v))
  have hd : ∀ v, 0 < δ v := fun v => mul_pos (zero_lt_one.trans_le (hM v))
    (mul_pos (hε v) (pow_pos (zero_lt_one.trans_le (hM v)) _))
  refine assemble_value_lifts fp s R K σ hσ ultra hr t ((r+1)*b) zs.length words endpoint poly term grid
    ?_ ?_ ?_ x hnodes B δ hb hd
    (fun v => weightedWords_chain (σ v) (ultra v) zs a w c letters last op (sample v.val)
      (x v) (hM v) (hε v).le (hw v) (hc v) hl (ha v))
    (fun v => weightedWords_pair (σ v) (ultra v) ae we ce letr op E (sample v.val) (D v.val)
      (x v) (hM v) (hε v).le (hwe v) (hce v) hle (ha v) (he v))
    q ξ bound hm hsize hscale hs loc valid select hξ hint
  · intro v
    simp [poly]
  · intro v P hP i j
    obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hP
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact weightedWords_map_degree (σ v) (a z) (w z) (c z) (letters z)
      (sample v.val) (fun k => sample v.val (last z k)) r b (hl z) (hdeg v)
      (fun k _ => hdeg v (last z k)) i j
  · intro v i j
    exact weightedWords_map_degree (σ v) ae we ce letr (sample v.val) (D v.val)
      r b hle (hdeg v) (hde v) i j

end Q484.Tensor
