import Q484.Tensor.CartesianWhole
import Q484.Smooth.GridDenNorm

namespace Q484.ExtensionsFull
open NumberField Q484.Smooth Q484.Criterion Q484.Tensor MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000

variable {F I J V S : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
  {D E : Ideal (𝓞 F)}

private theorem clearConstant {a : F} (h : IdealClears D a) (e : V →₀ ℕ) :
    IdealClears D ((C a : MvPolynomial V F).coeff e) := by
  rw [coeff_C]
  split
  · exact h
  · exact fun _ _ => ⟨0, by simp⟩

private theorem clearPolyMul {p q : MvPolynomial V F}
    (hp : ∀ e, IdealClears D (p.coeff e)) (hq : ∀ e, IdealClears E (q.coeff e))
    (e : V →₀ ℕ) : IdealClears (D * E) ((p*q).coeff e) := by
  rw [MvPolynomial.coeff_mul]
  exact IdealClears.sum fun b _ => (hp b.1).mul (hq b.2)

private theorem clearInput (A : S → Matrix I I (MvPolynomial V F))
    (B : Matrix I J (MvPolynomial V F)) (l : List S)
    (hB : ∀ i j e, IdealClears D ((B i j).coeff e))
    (hA : ∀ t ∈ l, ∀ i j e, IdealClears E ((A t i j).coeff e)) :
    ∀ i j e, IdealClears (E^l.length * D) ((((l.map A).prod * B) i j).coeff e) := by
  induction l with
  | nil => simpa only [List.length_nil, pow_zero, one_mul, List.map_nil, List.prod_nil,
      Matrix.one_mul] using hB
  | cons t l ih =>
    intro i j e
    rw [List.length_cons, pow_succ', mul_assoc, List.map_cons, List.prod_cons,
      Matrix.mul_assoc, Matrix.mul_apply, MvPolynomial.coeff_sum]
    exact IdealClears.sum fun k _ => clearPolyMul (hA t (by simp) i k)
      (ih (fun z hz => hA z (List.mem_cons_of_mem _ hz)) k j) e

theorem commonDenLetters (E : Ideal (𝓞 F)) (A : S → Matrix I I (MvPolynomial V F))
    (l : List S) {n : ℕ} (hl : l.length ≤ n)
    (hA : ∀ t ∈ l, ∀ i j e, IdealClears E ((A t i j).coeff e)) (i j : I) (e : V →₀ ℕ) :
    IdealClears (E^n) (((l.map A).prod i j).coeff e) := by
  have hid : ∀ i j e, IdealClears (1 : Ideal (𝓞 F))
      (((1 : Matrix I I (MvPolynomial V F)) i j).coeff e) := by
    intro a b d
    rw [Matrix.one_apply]
    split
    · simpa only [map_one] using clearConstant
        (show IdealClears (1 : Ideal (𝓞 F)) (1 : F) from fun r _ => ⟨r, mul_one _⟩) d
    · exact fun _ _ => ⟨0, by simp⟩
  have h := clearInput (J := I) A 1 l hid hA i j e
  rw [mul_one, Matrix.mul_one] at h
  exact h.restrict (Ideal.pow_le_pow_right hl)

theorem commonDen [Fintype V] {n : ℕ} (D E : Ideal (𝓞 F)) (x : ℝ)
    (u : Fin n × Bool → ℕ → ℤ) (w : Fin n × Bool → ℕ → F)
    (c : Fin n × Bool → Matrix I I F)
    (op : Fin n × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (out : Matrix J I F) (input : Matrix I J F)
    (hw : ∀ t k, IdealClears D (w t k)) (hc : ∀ t i j, IdealClears (D^2) (c t i j))
    (ho : ∀ i j, IdealClears D (out i j)) (hi : ∀ i j, IdealClears D (input i j))
    (he : ∀ t k, k ∈ waveIndices x → ∀ i j e, IdealClears E ((op t (u t k) i j).coeff e)) :
    let poly := fun t => (∑ k ∈ waveIndices x, (C (w t k) : MvPolynomial V F) • op t (u t k)) +
      (c t).map C
    let term := sliceMatrix poly word (out.map C) (input.map C)
    let G := D * ((D^2 * E)^n * D)
    (∀ i j e, IdealClears G ((term i j).coeff e)) ∧
    (∀ y : V → ℤ, ∀ i j, IdealClears G ((term.map (eval (fun v => (y v : F)))) i j)) ∧
    ∀ (a : 𝓞 F) (y : V → ℤ) i j, IdealClears G
      ((algebraMap (𝓞 F) F a • term.map (eval (fun v => (y v : F)))) i j) := by
  intro poly term G
  have hp : ∀ t i j e, IdealClears (D^2 * E) ((poly t i j).coeff e) := by
    intro t i j e
    dsimp only [poly]
    rw [Matrix.add_apply, Matrix.sum_apply, Matrix.map_apply, MvPolynomial.coeff_add,
      MvPolynomial.coeff_sum]
    refine IdealClears.add (IdealClears.sum ?_) ((clearConstant (hc t i j) e).restrict Ideal.mul_le_left)
    intro k hk
    rw [Matrix.smul_apply, smul_eq_mul, coeff_C_mul]
    have hd : D^2 ≤ D := by rw [pow_two]; exact Ideal.mul_le_left
    exact ((hw t k).restrict hd).mul (he t k hk i j e)
  have ht : ∀ i j e, IdealClears G ((term i j).coeff e) := by
    intro i j e
    unfold term sliceMatrix
    rw [Matrix.of_apply, Matrix.mul_apply, MvPolynomial.coeff_sum]
    refine IdealClears.sum fun k _ => ?_
    have h := clearInput poly (input.map C) (word i.1)
      (fun a b => clearConstant (hi a b)) (fun t _ => hp t) k j
    rw [word_length] at h
    exact clearPolyMul (clearConstant (ho i.2 k)) h e
  have hy (y : V → ℤ) (i j) : IdealClears G ((term.map (eval (fun v => (y v : F)))) i j) :=
    waveIntegerNodeDen G (term i j) y (ht i j)
  refine ⟨ht,hy,?_⟩
  intro a y i j r hr
  obtain ⟨b,hb⟩ := hy y i j r hr
  refine ⟨a*b,?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, ← hb]
  exact mul_left_comm _ _ _

theorem commonDenHeight (D E : Ideal (𝓞 F)) (n : ℕ) (hd : D ≠ ⊥) (he : E ≠ ⊥) :
    D * ((D^2 * E)^n * D) ≠ ⊥ ∧
    normalizedLogNorm (D * ((D^2 * E)^n * D)) =
      2 * normalizedLogNorm D + n * (2 * normalizedLogNorm D + normalizedLogNorm E) :=
  ⟨mul_ne_zero hd (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hd) he)) hd),
    grid_den_norm D E n hd he⟩

#print axioms commonDen
#print axioms commonDenLetters
#print axioms commonDenHeight
end Q484.ExtensionsFull
