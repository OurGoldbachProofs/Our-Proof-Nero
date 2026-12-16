import Q484.Signed.CMMarkJetError
import Q484.Signed.CMMarkPolynomial

namespace Q484.Signed
open MvPolynomial

variable {K X V F : Type} [NormedField K] [Field F] {rank : X → ℕ}
    {A B C δ : ℝ} {P Q : Matrix X X K}

private theorem jetBoundMono (h : CMJetBound rank A B P) (hc : A ≤ C) (hb : 0 ≤ B) :
    CMJetBound rank C B P :=
  ⟨h.zero, fun i j => (h.bound i j).trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hb _))⟩

theorem CMJetError.mono (h : CMJetError rank A B δ P Q) (hc : A ≤ C)
    (hb : 0 ≤ B) (hδ : 0 ≤ δ) : CMJetError rank C B δ P Q :=
  ⟨jetBoundMono h.left hc hb, jetBoundMono h.right hc hb,
    jetBoundMono h.diff (mul_le_mul_of_nonneg_right hc hδ) hb⟩

variable [IsUltrametricDist K]

private theorem jetBoundSum {M : V → Matrix X X K} (s : Finset V)
    (h : ∀ x ∈ s, CMJetBound rank A B (M x)) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    CMJetBound rank A B (∑ x ∈ s, M x) := by
  constructor
  · intro i j hij
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun x hx => (h x hx).zero i j hij
  · intro i j
    rw [Matrix.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      (fun x hx => (h x hx).bound i j)

theorem CMJetError.sum {M D : V → Matrix X X K} (s : Finset V)
    (h : ∀ x ∈ s, CMJetError rank A B δ (M x) (D x))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hδ : 0 ≤ δ) :
    CMJetError rank A B δ (∑ x ∈ s, M x) (∑ x ∈ s, D x) := by
  refine ⟨jetBoundSum s (fun x hx => (h x hx).left) ha hb,
    jetBoundSum s (fun x hx => (h x hx).right) ha hb, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact jetBoundSum s (fun x hx => (h x hx).diff) (mul_nonneg ha hδ) hb

variable [Fintype X] [DecidableEq X]

theorem CMJetError.word {M D : V → Matrix X X K}
    (h : ∀ x, CMJetError rank A B δ (M x) (D x)) (h₀ : CMJetError rank C B δ P Q)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hb : 0 ≤ B) (hδ : 0 ≤ δ) (w : List V) :
    CMJetError rank (A^w.length*C) B δ ((w.map M).prod * P) ((w.map D).prod * Q) := by
  induction w with
  | nil => simpa using h₀
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Matrix.mul_assoc]
    rw [pow_succ', mul_assoc]
    exact (h x).mul ih ha (by positivity) hb hδ

theorem cm_mark_jet_error_scalar (z : K) (hz : ‖z‖ ≤ C) (hb : 0 ≤ B) (hδ : 0 ≤ δ) :
    CMJetError rank C B δ (z • (1 : Matrix X X K)) (z • (1 : Matrix X X K)) := by
  have hc := (norm_nonneg _).trans hz
  have h : CMJetBound rank C B (z • (1 : Matrix X X K)) := by
    constructor
    · intro i j hij
      have hne : i ≠ j := fun he => (ne_of_lt hij) (congrArg rank he)
      simp [Matrix.one_apply, hne]
    · intro i j
      by_cases he : i = j
      · subst j
        simpa using hz
      · simp only [Matrix.smul_apply, Matrix.one_apply, if_neg he, smul_zero, norm_zero]
        positivity
  refine ⟨h,h,?_⟩
  rw [sub_self]
  exact ⟨fun _ _ _ => rfl, fun i j => by rw [Matrix.zero_apply, norm_zero]; positivity⟩

theorem cm_mark_jet_error_polynomial (q : MvPolynomial V F) (σ : F →+* K)
    (M D : V → Matrix X X K) (hM : ∀ x, CMJetError rank A B δ (M x) (D x))
    (hσ : ∀ m ∈ q.support, ‖σ (q.coeff m)‖ ≤ C)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    CMJetError rank (A^q.totalDegree*C) B δ
      (∑ m ∈ q.support, σ (q.coeff m) • ((cmLetterList m).map M).prod)
      (∑ m ∈ q.support, σ (q.coeff m) • ((cmLetterList m).map D).prod) := by
  have hA₀ := zero_le_one.trans hA
  refine CMJetError.sum q.support ?_ (by positivity) hB hδ
  intro m hm
  have hw := CMJetError.word hM (cm_mark_jet_error_scalar _ (hσ m hm) hB hδ)
    hA₀ hC hB hδ (cmLetterList m)
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one] at hw
  exact hw.mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hA (cmLetterList_length q m hm)) hC) hB hδ

end Q484.Signed
