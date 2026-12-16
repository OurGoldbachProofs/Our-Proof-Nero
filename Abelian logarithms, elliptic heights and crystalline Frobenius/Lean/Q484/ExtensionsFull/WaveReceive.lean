import Q484.ExtensionsFull.CommonDenLetters
import Q484.HeightGrid.MarkWordError
import Q484.Upper.PolyWordEval

namespace Q484.ExtensionsFull
open Q484.Smooth Q484.Criterion Q484.Tensor Q484.HeightGrid Q484.Upper MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000

variable {F K I V Ξ : Type} [Field F] [NormedField K] [IsUltrametricDist K]
  [Fintype I] [DecidableEq I] {n d L : ℕ} {W C₀ B δ : ℝ}

private theorem receiveWord (embed : F →+* K) (point : V → K)
    (realLetters : Ξ → Matrix I I F) (letters : Ξ → Matrix I I (MvPolynomial V F))
    (l : List Ξ) (hlen : l.length ≤ L)
    (hdeg : ∀ q ∈ l, ∀ i j, (letters q i j).totalDegree ≤ d)
    (hreal : ∀ q ∈ l, ∀ i j, ‖embed (realLetters q i j)‖ ≤ B)
    (herr : ∀ q ∈ l, ∀ i j, ‖embed (realLetters q i j) -
      eval point (MvPolynomial.map embed (letters q i j))‖ ≤ δ)
    (hB : 1 ≤ B) (hd : 0 ≤ δ) (hd₁ : δ ≤ 1) (i j : I) :
    ((l.map letters).prod i j).totalDegree ≤ L*d ∧
    ‖embed ((l.map realLetters).prod i j)‖ ≤ B^L ∧
    ‖embed ((l.map realLetters).prod i j) -
      eval point (MvPolynomial.map embed ((l.map letters).prod i j))‖ ≤ δ * B^L := by
  let φ := (eval point).comp (MvPolynomial.map embed)
  let M := fun q : {q // q ∈ l} => (realLetters q.val).map embed
  let D := fun q : {q // q ∈ l} => (letters q.val).map φ
  have hm : ∀ q i j, ‖M q i j‖ ≤ B := fun q => hreal q.val q.property
  have he : ∀ q i j, ‖M q i j - D q i j‖ ≤ δ := fun q => herr q.val q.property
  have hh : ∀ q i j, ‖D q i j‖ ≤ B := by
    intro q a b
    have eq : D q a b = M q a b + -(M q a b - D q a b) := by abel
    rw [eq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hm q a b) (by rw [norm_neg]; exact (he q a b).trans (hd₁.trans hB)))
  have deg := polyWordDegree (fun q : {q // q ∈ l} => letters q.val) l.attach
    (fun q => hdeg q.val q.property) i j
  rw [List.attach_map_val, List.length_attach] at deg
  refine ⟨deg.trans (Nat.mul_le_mul_right _ hlen), ?_⟩
  change ‖((l.map realLetters).prod.map embed) i j‖ ≤ _ ∧
    ‖((l.map realLetters).prod.map embed) i j - ((l.map letters).prod.map φ) i j‖ ≤ _
  rw [polyWordMap, polyWordMap]
  have hb := mark_word_bound hB hm l.attach i j
  have ha := mark_word_error hB hd hm hh he l.attach i j
  have attached (g : Ξ → Matrix I I K) : l.attach.map (fun q => g q.val) = l.map g := by
    rw [List.attach_map_val]
  have ma : l.attach.map M = l.map (fun q => (realLetters q).map embed) := attached (fun q => (realLetters q).map embed)
  have da : l.attach.map D = l.map (fun q => (letters q).map φ) := attached (fun q => (letters q).map φ)
  rw [ma, List.length_attach] at hb
  rw [ma, da, List.length_attach] at ha
  exact ⟨hb.trans (pow_le_pow_right₀ hB hlen),
    ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hlen) hd)⟩

theorem waveReceive (embed : F →+* K) (point : V → K) (x : ℝ)
    (u : Fin n × Bool → ℕ → ℤ) (w : Fin n × Bool → ℕ → F)
    (c : Fin n × Bool → Matrix I I F)
    (realLetters : Ξ → Matrix I I F) (letters : Ξ → Matrix I I (MvPolynomial V F))
    (digitsOf : Fin n × Bool → ℤ → List Ξ)
    (hw : ∀ t k, ‖embed (w t k)‖ ≤ W) (hc : ∀ t i j, ‖embed (c t i j)‖ ≤ C₀)
    (hlen : ∀ t k, k ∈ waveIndices x → (digitsOf t (u t k)).length ≤ L)
    (hdeg : ∀ t k, k ∈ waveIndices x → ∀ q ∈ digitsOf t (u t k), ∀ i j,
      (letters q i j).totalDegree ≤ d)
    (hreal : ∀ t k, k ∈ waveIndices x → ∀ q ∈ digitsOf t (u t k), ∀ i j,
      ‖embed (realLetters q i j)‖ ≤ B)
    (herr : ∀ t k, k ∈ waveIndices x → ∀ q ∈ digitsOf t (u t k), ∀ i j,
      ‖embed (realLetters q i j) - eval point (MvPolynomial.map embed (letters q i j))‖ ≤ δ)
    (hW : 0 ≤ W) (hC : 0 ≤ C₀) (hB : 1 ≤ B) (hd : 0 ≤ δ) (hd₁ : δ ≤ 1) :
    let op : Fin n × Bool → ℤ → Matrix I I (MvPolynomial V F) := fun t z => ((digitsOf t z).map letters).prod
    let poly : Fin n × Bool → Matrix I I (MvPolynomial V F) := fun t => (∑ k ∈ waveIndices x, (C (w t k) : MvPolynomial V F) • op t (u t k)) +
      (c t).map C
    let ops : Fin n × Bool → Matrix I I F := fun t => (∑ k ∈ waveIndices x, w t k • ((digitsOf t (u t k)).map realLetters).prod) + c t
    (∀ t i j, (poly t i j).totalDegree ≤ L*d) ∧
    (∀ t i j, ‖embed (ops t i j)‖ ≤ max (W*B^L) C₀) ∧
    ∀ t i j, ‖embed (ops t i j) - eval point (MvPolynomial.map embed (poly t i j))‖ ≤ W*(δ*B^L) := by
  intro op poly ops
  have hb := zero_le_one.trans hB
  have h t k hk := receiveWord embed point realLetters letters _ (hlen t k hk)
    (hdeg t k hk) (hreal t k hk) (herr t k hk) hB hd hd₁
  refine ⟨?_,?_,?_⟩
  · intro t i j
    simp only [poly, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact (h t k hk i j).1)
  · intro t i j
    simp only [ops, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_sum, map_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (hc t i j))
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro k hk
    rw [norm_mul]
    exact mul_le_mul (hw t k) (h t k hk i j).2.1 (norm_nonneg _) hW
  · intro t i j
    simp only [ops, poly, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, map_add, map_sum, map_mul, MvPolynomial.map_C, eval_C,
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro k hk
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (hw t k) (h t k hk i j).2.2 (norm_nonneg _) hW

#print axioms waveReceive
end Q484.ExtensionsFull

