import Q484.Tensor.FixedLetters
import Q484.Smooth.Principal

namespace Q484.Tensor
open MvPolynomial Q484.Smooth NumberField

variable {I F T V Fourier Proper Full Shift G : Type*} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype T]

private theorem clear_add_letter {D : Ideal (𝓞 F)} {x y : F}
    (hx : IdealClears D x) (hy : IdealClears D y) : IdealClears D (x+y) := by
  intro a ha
  obtain ⟨b,hb⟩ := hx a ha
  obtain ⟨c,hc⟩ := hy a ha
  exact ⟨b+c, by rw [mul_add, hb, hc, map_add]⟩

private theorem clear_pow_letter (φ : MvPolynomial T F →+* F)
    (A : Matrix I I (MvPolynomial T F)) (D : Ideal (𝓞 F))
    (ha : ∀ i j, IdealClears D (φ (A i j))) (n : ℕ) :
    ∀ i j, IdealClears (D ^ n) (φ ((A ^ n) i j)) := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero A, Matrix.one_apply]
    split
    · rw [map_one]
      exact fun a _ => ⟨a,mul_one _⟩
    · rw [map_zero]
      exact fun a _ => ⟨0,by simp⟩
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, map_sum]
    refine IdealClears.sum fun k _ => ?_
    rw [map_mul]
    exact (ih i k).mul (ha k j)

theorem clear_coupling_letter (φ : MvPolynomial T F →+* F)
    (hc : ∀ c, φ (C c) = c)
    (ff pp : Matrix I I F) (fc : T → Matrix I I F) (cut N : ℕ)
    (D W E : Ideal (𝓞 F)) (hcut : cut - 1 ≤ N)
    (hff : ∀ i j, IdealClears D (ff i j)) (hpp : ∀ i j, IdealClears W (pp i j))
    (hfc : ∀ t i j, IdealClears W (fc t i j)) (hx : ∀ t, IdealClears E (φ (X t)))
    (i j : I) : IdealClears (D * (Ideal.span {(N.factorial : 𝓞 F)} * (E * W)^N))
      (φ (couplingPolynomial ff pp fc cut i j)) := by
  let A : Matrix I I (MvPolynomial T F) :=
    pp.map C + ∑ t, (X t : MvPolynomial T F) •
      ((fc t).map C : Matrix I I (MvPolynomial T F))
  have ha : ∀ k l, IdealClears (E * W) (φ (A k l)) := by
    intro k l
    simp only [A, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, map_add, map_sum, hc]
    refine clear_add_letter ((hpp k l).restrict Ideal.mul_le_right) (IdealClears.sum fun t _ => ?_)
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, hc]
    exact (hx t).mul (hfc t k l)
  rw [couplingPolynomial, Matrix.mul_apply, map_sum]
  refine IdealClears.sum fun k _ => ?_
  rw [map_mul, Matrix.map_apply, hc, Matrix.sum_apply, map_sum]
  refine (hff i k).mul (IdealClears.sum fun n hn => ?_)
  have hlt := Finset.mem_range.mp hn
  have hle : n ≤ N := by omega
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hc]
  refine IdealClears.mul ?_ ((clear_pow_letter φ A (E*W) ha n k j).restrict
    (Ideal.pow_le_pow_right hle))
  apply idealClears_natCast
  obtain ⟨q,hq⟩ := Nat.factorial_dvd_factorial hle
  have hne : (n.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hq, Nat.cast_mul, mul_comm (n.factorial : F), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hm : ∀ r : ℕ, (r : F) ∈ (integralClosure ℤ F).toSubring := by
    intro r
    induction r with
    | zero => simpa using (integralClosure ℤ F).toSubring.zero_mem
    | succ r ih => simpa using (integralClosure ℤ F).toSubring.add_mem ih (integralClosure ℤ F).toSubring.one_mem
  exact hm q

theorem station_letters_clear_separated
    (a : Fourier → Matrix I I F) (b : Proper → Matrix I I F)
    (ff pp : Full → Matrix I I F) (fc : Full → T → Matrix I I F) (cut : Full → ℕ)
    (h : T → F) (H : T → MvPolynomial V F) (grid : G → V → F)
    (A : Shift → Matrix I I F) (sample : Shift → Matrix I I (MvPolynomial V F))
    (correction lift : Shift → Matrix I I F) (N : ℕ) (D W E S R : Ideal (𝓞 F))
    (hcut : ∀ u, cut u - 1 ≤ N)
    (ha : ∀ u i j, IdealClears D (a u i j)) (hb : ∀ u i j, IdealClears D (b u i j))
    (hff : ∀ u i j, IdealClears D (ff u i j)) (hpp : ∀ u i j, IdealClears W (pp u i j))
    (hfc : ∀ u t i j, IdealClears W (fc u t i j)) (hh : ∀ t, IdealClears E (h t))
    (hH : ∀ x t, IdealClears E (eval (grid x) (H t)))
    (hA : ∀ u i j, IdealClears S (A u i j))
    (hs : ∀ x u i j, IdealClears S (eval (grid x) (sample u i j)))
    (hr : ∀ u i j, IdealClears R (correction u i j))
    (hl : ∀ u i j, IdealClears S (lift u i j)) :
    let P := fun u => couplingPolynomial (ff u) (pp u) (fc u) (cut u)
    let L := (D * (Ideal.span {(N.factorial : 𝓞 F)} * (E * W)^N)) * (S * R)
    ∀ u i j, IdealClears L (geometricLetter a b P h A u i j) ∧
      ∀ x, IdealClears L (eval (grid x) (sampledLetter a b P H sample correction lift u i j)) := by
  intro P L u i j
  have hd : L ≤ D := Ideal.mul_le_left.trans Ideal.mul_le_left
  have hsr : L ≤ S * R := Ideal.mul_le_right
  cases u with
  | fourier t =>
    exact ⟨(ha t i j).restrict hd, fun x => by
      simpa only [sampledLetter, Matrix.map_apply, eval_C] using (ha t i j).restrict hd⟩
  | proper t =>
    exact ⟨(hb t i j).restrict hd, fun x => by
      simpa only [sampledLetter, Matrix.map_apply, eval_C] using (hb t i j).restrict hd⟩
  | full t =>
    constructor
    · exact (clear_coupling_letter (eval h) (by simp) (ff t) (pp t) (fc t) (cut t) N D W E
        (hcut t) (hff t) (hpp t) (hfc t) (by simpa using hh) i j).restrict Ideal.mul_le_left
    · intro x
      exact (clear_coupling_letter ((eval (grid x)).comp (eval₂Hom C H)) (by simp)
        (ff t) (pp t) (fc t) (cut t) N D W E (hcut t) (hff t) (hpp t) (hfc t)
        (by simpa only [RingHom.comp_apply, eval₂Hom_X'] using hH x) i j).restrict Ideal.mul_le_left
  | shift t =>
    refine ⟨(hA t i j).restrict (hsr.trans Ideal.mul_le_left), fun x => ?_⟩
    simp only [sampledLetter, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
      map_add, map_sum, map_mul, eval_C]
    refine clear_add_letter (IdealClears.restrict ?_ hsr)
      ((hl t i j).restrict (hsr.trans Ideal.mul_le_left))
    exact IdealClears.sum fun k _ => (hs x t i k).mul (hr t k j)

theorem station_letters_clear
    (a : Fourier → Matrix I I F) (b : Proper → Matrix I I F)
    (ff pp : Full → Matrix I I F) (fc : Full → T → Matrix I I F) (cut : Full → ℕ)
    (h : T → F) (H : T → MvPolynomial V F) (grid : G → V → F)
    (A : Shift → Matrix I I F) (sample : Shift → Matrix I I (MvPolynomial V F))
    (correction lift : Shift → Matrix I I F) (N : ℕ) (D E S R : Ideal (𝓞 F))
    (hcut : ∀ u, cut u - 1 ≤ N)
    (ha : ∀ u i j, IdealClears D (a u i j)) (hb : ∀ u i j, IdealClears D (b u i j))
    (hff : ∀ u i j, IdealClears D (ff u i j)) (hpp : ∀ u i j, IdealClears D (pp u i j))
    (hfc : ∀ u t i j, IdealClears D (fc u t i j)) (hh : ∀ t, IdealClears E (h t))
    (hH : ∀ x t, IdealClears E (eval (grid x) (H t)))
    (hA : ∀ u i j, IdealClears S (A u i j))
    (hs : ∀ x u i j, IdealClears S (eval (grid x) (sample u i j)))
    (hr : ∀ u i j, IdealClears R (correction u i j))
    (hl : ∀ u i j, IdealClears S (lift u i j)) :
    let P := fun u => couplingPolynomial (ff u) (pp u) (fc u) (cut u)
    let L := (D * (Ideal.span {(N.factorial : 𝓞 F)} * (E * D)^N)) * (S * R)
    ∀ u i j, IdealClears L (geometricLetter a b P h A u i j) ∧
      ∀ x, IdealClears L (eval (grid x) (sampledLetter a b P H sample correction lift u i j)) := by
  exact station_letters_clear_separated a b ff pp fc cut h H grid A sample correction lift
    N D D E S R hcut ha hb hff hpp hfc hh hH hA hs hr hl

end Q484.Tensor



