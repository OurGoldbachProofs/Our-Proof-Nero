import Q484.Quant.DiscNodeHeight
import Q484.Quant.Support
import Q484.Tensor.SliceMatrix
import Q484.Smooth.SliceWord

namespace Q484.Quant
open Q484.Scales Q484.Local Q484.Tensor Q484.Readout Q484.Smooth NumberField Module Filter MvPolynomial
open scoped Classical

variable {V F I J : Type} [Field F] [Fintype V] [Fintype I] [DecidableEq I]

private theorem disc_finite_sum [NumberField F] (v : FinitePlace F)
    {T : Type} (s : Finset T) (f : T → F) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x ∈ s, v (f x) ≤ B) : v (∑ x ∈ s, f x) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (map_add_le_max v _ _).trans (max_le (hf x (by simp))
      (ih (fun y hy => hf y (by simp [hy]))))

private theorem disc_slice_step {A : Type} (v : F → ℝ)
    (M : Matrix A I (MvPolynomial V F)) (L : Matrix I J (MvPolynomial V F))
    (d : ℕ) (a b X Y : ℝ) (hx : 0 < X) (hy : 0 < Y)
    (hz : v 0 = 0) (hmul : ∀ x y, v (x*y) = v x * v y) (hn : ∀ x, 0 ≤ v x)
    (hs : ∀ (f : I → F) (B : ℝ), 0 ≤ B → (∀ x, v (f x) ≤ B) →
      v (∑ x, f x) ≤ X * B)
    (ht : ∀ (p : MvPolynomial V F), p.totalDegree ≤ d → ∀ (f : (V →₀ ℕ) → F)
      (B : ℝ), 0 ≤ B → (∀ x ∈ p.support, v (f x) ≤ B) →
      v (∑ x ∈ p.support, f x) ≤ Y * B)
    (hd : ∀ i j, (M i j).totalDegree ≤ d)
    (hM : ∀ i j r, v ((M i j).coeff r) ≤ Real.exp a)
    (hL : ∀ i j r, v ((L i j).coeff r) ≤ Real.exp b)
    (i : A) (j : J) (r : V →₀ ℕ) :
    v (((M * L) i j).coeff r) ≤ Real.exp (a + Real.log (X*Y) + b) := by
  rw [Matrix.mul_apply, coeff_sum, Real.exp_add, Real.exp_add, Real.exp_log (mul_pos hx hy),
    show Real.exp a * (X*Y) * Real.exp b = X * (Y * (Real.exp a * Real.exp b)) by ring]
  apply hs _ _ (by positivity)
  intro k
  conv_lhs => rw [(M i k).as_sum, Finset.sum_mul, coeff_sum]
  apply ht (M i k) (hd i k) _ _ (by positivity)
  intro u _
  rw [coeff_monomial_mul']
  split
  · rw [hmul]
    exact mul_le_mul (hM _ _ _) (hL _ _ _) (hn _) (Real.exp_pos _).le
  · rw [hz]
    positivity

set_option maxHeartbeats 1200000 in
private theorem disc_slice_local {n d : ℕ} (v : F → ℝ)
    (ops : Fin n × Bool → Matrix I I (MvPolynomial V F))
    (out : Matrix J I (MvPolynomial V F)) (input : Matrix I J (MvPolynomial V F))
    (a X Y : ℝ) (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (hz : v 0 = 0) (hmul : ∀ x y, v (x*y) = v x * v y) (hn : ∀ x, 0 ≤ v x)
    (hs : ∀ (f : I → F) (B : ℝ), 0 ≤ B → (∀ x, v (f x) ≤ B) →
      v (∑ x, f x) ≤ X * B)
    (ht : ∀ (p : MvPolynomial V F), p.totalDegree ≤ d → ∀ (f : (V →₀ ℕ) → F)
      (B : ℝ), 0 ≤ B → (∀ x ∈ p.support, v (f x) ≤ B) →
      v (∑ x ∈ p.support, f x) ≤ Y * B)
    (hd : ∀ z i j, (ops z i j).totalDegree ≤ d)
    (ho : ∀ i j, (out i j).totalDegree ≤ d)
    (hm : ∀ z i j r, v ((ops z i j).coeff r) ≤ Real.exp a)
    (hu : ∀ i j r, v ((out i j).coeff r) ≤ Real.exp a)
    (hi : ∀ i j r, v ((input i j).coeff r) ≤ Real.exp a)
    (p : (Fin n → Bool) × J) (j : J) (r : V →₀ ℕ) :
    v ((sliceMatrix ops word out input p j).coeff r) ≤
      Real.exp ((a + Real.log (X*Y)) * ((n + 2 : ℕ) : ℝ)) := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  have h (l : List (Fin n × Bool)) : ∀ i j r,
      v ((((l.map ops).prod * input) i j).coeff r) ≤
        Real.exp ((a + Real.log (X*Y)) * ((l.length + 1 : ℕ) : ℝ)) := by
    induction l with
    | nil =>
      intro i j r
      simp only [List.map_nil, List.prod_nil, Matrix.one_mul, List.length_nil,
        zero_add, Nat.cast_one, mul_one]
      exact (hi _ _ _).trans (Real.exp_le_exp.mpr
        (le_add_of_nonneg_right (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hx hy))))
    | cons z l ih =>
      intro i j r
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, List.length_cons]
      refine (disc_slice_step v (ops z) _ d a _ X Y hx' hy' hz hmul hn hs ht
        (hd z) (hm z) ih i j r).trans ?_
      apply Real.exp_le_exp.mpr
      push_cast
      exact le_of_eq (by ring)
  refine (disc_slice_step v out _ d a _ X Y hx' hy' hz hmul hn hs ht ho hu
    (h (word p.1)) p.2 j r).trans ?_
  apply Real.exp_le_exp.mpr
  rw [word_length]
  push_cast
  exact le_of_eq (by ring)


variable [NumberField F]

set_option maxHeartbeats 1800000 in
theorem disc_slice_envelope {n d : ℕ}
    (ops : Fin n × Bool → Matrix I I (MvPolynomial V F))
    (out : Matrix J I (MvPolynomial V F)) (input : Matrix I J (MvPolynomial V F))
    (hd : ∀ z i j, (ops z i j).totalDegree ≤ d)
    (ho : ∀ i j, (out i j).totalDegree ≤ d)
    {H : ℝ} (he : jointEnvelope (K := F) (fun x =>
      (∃ z i j r, (ops z i j).coeff r = x) ∨ (∃ i j r, (out i j).coeff r = x) ∨
      (∃ i j r, (input i j).coeff r = x)) H) :
    jointEnvelope (K := F) (fun x => ∃ i j r, (sliceMatrix ops word out input i j).coeff r = x)
      ((H + Real.log (((Fintype.card I : ℝ)+1) * ((d : ℝ)+1)^Fintype.card V)) *
        ((n+2 : ℕ) : ℝ)) := by
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := he
  let X := (Fintype.card I : ℝ)+1
  let Y := ((d : ℝ)+1)^Fintype.card V
  have hx : 1 ≤ X := by unfold X; simp
  have hy : 1 ≤ Y := one_le_pow₀ (by simp)
  have hlog := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hx hy)
  let N : ℝ := ((n+2 : ℕ) : ℝ)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨fun v => f v * N, fun v => (a v + Real.log (X*Y)) * N,
    fun v => mul_nonneg (hf v) hn, fun v => mul_nonneg (add_nonneg (ha v) hlog) hn,
    ?_, ?_, ?_⟩
  · rintro v _ ⟨i,j,r,rfl⟩
    have h := disc_slice_local v ops out input (f v) 1 1 le_rfl le_rfl (map_zero v)
      (fun x y => map_mul v x y) (fun x => NonnegHomClass.apply_nonneg v x)
      (fun g B hb hg => by rw [one_mul]; exact disc_finite_sum v _ g hb (fun x _ => hg x))
      (fun p _ g B hb hg => by rw [one_mul]; exact disc_finite_sum v _ g hb hg)
      hd ho (fun z i j r => cf v _ (.inl ⟨z,i,j,r,rfl⟩))
      (fun i j r => cf v _ (.inr (.inl ⟨i,j,r,rfl⟩)))
      (fun i j r => cf v _ (.inr (.inr ⟨i,j,r,rfl⟩))) i j r
    simpa only [one_mul, Real.log_one, add_zero] using h
  · rintro v _ ⟨i,j,r,rfl⟩
    refine disc_slice_local (fun x => ‖v.embedding x‖) ops out input (a v) X Y hx hy
      (by simp) (by intros; simp [norm_mul]) (fun _ => norm_nonneg _) ?_ ?_
      hd ho (fun z i j r => ca v _ (.inl ⟨z,i,j,r,rfl⟩))
      (fun i j r => ca v _ (.inr (.inl ⟨i,j,r,rfl⟩)))
      (fun i j r => ca v _ (.inr (.inr ⟨i,j,r,rfl⟩))) i j r
    · intro g B hb hg
      rw [map_sum]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun x _ => hg x)).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb
    · intro p hp g B hb hg
      rw [map_sum]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hg).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hb
      unfold Y
      exact_mod_cast supportCardBound p hp
  · intro s
    have hscale : coefficientCost s (fun v => f v * N)
        (fun v => (a v + Real.log (X*Y)) * N) =
        coefficientCost s f (fun v => a v + Real.log (X*Y)) * N := by
      simp only [coefficientCost, add_mul, Finset.sum_mul, div_mul_eq_mul_div, mul_assoc]
    rw [hscale]
    apply mul_le_mul_of_nonneg_right _ hn
    simp only [coefficientCost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul, ← add_assoc]
    exact add_le_add (cc s) le_rfl


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem disc_height_slice_nat {m D : ℕ → ℕ} (h : PaperScale m D)
    {l : ℕ} (hl : 0 < l) {α a : ℝ} (hα : 0 < α) (hαa : α ≤ a)
    (k e exponent : ℕ) (B C : ℝ) :
    ∀ᶠ i in atTop,
      ∀ {F I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ k : ℕ) : ℝ) ^ e →
      ∀ (places : Finset (Ideal (𝓞 F))) (t : ℕ), 0 < t →
      (t : ℝ) ≤ (auxU l (m i) : ℝ)^100 →
      ∀ (H rows N s g : ℕ), g ≤ m i ^ exponent →
      ∀ (ops : Ideal (𝓞 F) → Fin (rows*s) × Bool → Matrix I I (MvPolynomial V F))
        (out : Matrix (sliceEndpoint H rows N s) I F)
        (input : Matrix I (sliceEndpoint H rows N s) F) (d : ℕ) (Hc : ℝ),
      (((rows*s+2)*d : ℕ) : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      (Hc + Real.log (((Fintype.card I : ℝ)+1) * ((d : ℝ)+1)^Fintype.card V)) *
        ((rows*s+2 : ℕ) : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C →
      (∀ v ∈ places, ∀ z x y, (ops v z x y).totalDegree ≤ d) →
      (∀ v ∈ places, jointEnvelope (K := F) (fun x =>
        (∃ z i j r, (ops v z i j).coeff r = x) ∨
        (∃ i j r, (MvPolynomial.C (out i j) : MvPolynomial V F).coeff r = x) ∨
        (∃ i j r, (MvPolynomial.C (input i j) : MvPolynomial V F).coeff r = x)) Hc) →
      ∀ radius b : ℝ, 1 ≤ radius → 1 ≤ b →
      ∀ v ∈ places, ∀ n : V → Fin g,
        let term := sliceMatrix (ops v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
        ∀ ht : ∃ j, stationTensor t (term.map (eval (fun x => ((n x).val : F)))) j ≠ 0,
        discCost (shiftFraction (upperQ α (m i) (D i))
          (stationTensor t (term.map (eval (fun x => ((n x).val : F))))) ht) ≤
          precision ((a + α) / 2) (m i) (D i) * radius ^ (b - 1) := by
  filter_upwards [disc_height_station_nat (V := V) h hl hα hαa k e exponent B C] with i hi
  intro F I _ _ _ _ hf places t ht htu H rows N s g hsize ops out input d Hc hd hC hdeg hcoeff
  exact hi hf places t ht htu H rows N s g hsize
    (fun v => sliceMatrix (ops v) word (out.map MvPolynomial.C) (input.map MvPolynomial.C))
    ((rows*s+2)*d) _ hd hC
    (fun v hv => sliceMatrix_degree_const (ops v) word out input
      (fun w => (word_length w).le) (hdeg v hv))
    (fun v hv => disc_slice_envelope (ops v) (out.map MvPolynomial.C)
      (input.map MvPolynomial.C) (hdeg v hv) (by simp) (hcoeff v hv))

end Q484.Quant
