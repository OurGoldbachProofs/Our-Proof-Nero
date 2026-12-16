import Q484.Smooth.MultiJet

namespace Q484.Smooth
open MvPolynomial
noncomputable section
variable {d J : ℕ}

def simplexExponent (a : JetIndex d J) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a.val

def simplexInverse (p : JetIndex d J → MvPolynomial (Fin d) ℂ) :
    Matrix (JetIndex d J) (JetIndex d J) ℂ :=
  Matrix.of fun i a => (p i).coeff (simplexExponent a) *
    ∏ k, ((a.val k).factorial : ℂ)

def simplexSample (z : JetIndex d J → Fin d → ℂ) :
    Matrix (JetIndex d J) (JetIndex d J) ℂ :=
  Matrix.of fun a b => multiJetColumn J (z b) a

theorem simplex_eval_sum (p : MvPolynomial (Fin d) ℂ) (hp : p.totalDegree < J)
    (z : Fin d → ℂ) :
    eval z p = ∑ a : JetIndex d J, p.coeff (simplexExponent a) * ∏ k, z k ^ a.val k := by
  classical
  let s := Finset.univ.image (simplexExponent (d := d) (J := J))
  have hs : p.support ⊆ s := by
    intro e he
    have hd : jetDegree (fun k => e k) < J := by
      have hsum : (∑ k ∈ e.support, e k) = ∑ k, e k := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        simpa using hk
      unfold jetDegree
      rw [← hsum]
      exact (le_totalDegree he).trans_lt hp
    exact Finset.mem_image.mpr ⟨⟨fun k => e k, hd⟩, Finset.mem_univ _,
      Finsupp.ext fun _ => rfl⟩
  rw [MvPolynomial.eval_eq]
  calc
    _ = ∑ e ∈ s, p.coeff e * ∏ k ∈ e.support, z k ^ e k := by
      apply Finset.sum_subset hs
      intro e _ he
      simp [show p.coeff e = 0 by simpa [MvPolynomial.mem_support_iff] using he]
    _ = _ := by
      unfold s
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro a _
        congr 1
        change (∏ k ∈ (simplexExponent a).support, z k ^ simplexExponent a k) =
          ∏ k, z k ^ simplexExponent a k
        apply Finset.prod_subset (Finset.subset_univ _)
        intro k _ hk
        simp [show simplexExponent a k = 0 by simpa using hk]
      · intro a _ b _ hab
        exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective hab)

theorem simplexInverse_entry (z : JetIndex d J → Fin d → ℂ)
    (p : JetIndex d J → MvPolynomial (Fin d) ℂ) (hp : ∀ i, (p i).totalDegree < J)
    (he : ∀ i j, eval (z j) (p i) = if i = j then 1 else 0) (i j : JetIndex d J) :
    (∑ a, simplexInverse p i a * multiJetColumn J (z j) a) = if i = j then 1 else 0 := by
  rw [← he, simplex_eval_sum _ (hp i)]
  apply Finset.sum_congr rfl
  intro a _
  rw [simplexInverse, Matrix.of_apply, multiJetColumn, jetCoeff, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem simplexInverse_both (z : JetIndex d J → Fin d → ℂ)
    (p : JetIndex d J → MvPolynomial (Fin d) ℂ) (hp : ∀ i, (p i).totalDegree < J)
    (he : ∀ i j, eval (z j) (p i) = if i = j then 1 else 0) :
    simplexInverse p * simplexSample z = 1 ∧ simplexSample z * simplexInverse p = 1 := by
  suffices h : simplexInverse p * simplexSample z = 1 from ⟨h, mul_eq_one_comm.mp h⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact simplexInverse_entry z p hp he i j

end
end Q484.Smooth
