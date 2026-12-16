import Q473Plus.Surface.Total
import Q473Plus.Surface.Squares

namespace Q473Plus.Surface
open QuadraticAlgebra Q473Plus.Exact Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem principal_lattices (hp : 2 < p) (hD : IsUnit D) :
    ∃ x : QuadraticAlgebra ℤ_[p] D 0, (p : ℤ_[p]) ∣ x.im ∧ ∀ L r : ℕ, 2 ≤ L → 4*L ≤ r →
      (∀ h : ℕ, layer (matBracket ℤ_[p])
        (scaledF D ((p : ℤ_[p])^L) p x.re x.im (p : ℤ_[p]) r) h =
        scaledF D ((p : ℤ_[p])^L) p (x^(2^h)).re (x^(2^h)).im p (r*2^h)) ∧
      ∀ h : ℕ, 0 < h →
        ((surfaceProduct D ((p : ℤ_[p])^L) p (x^(2^h)).re (x^(2^h)).im 1 (-p)).toAddSubgroup.map
        (fourScale p (r*2^h))).relIndex (surfaceP D ((p : ℤ_[p])^L) 1 (-p)).toAddSubgroup =
        p^(4*r*2^h-7*L+1+correction p L h) := by
  obtain ⟨x,hx,rel,principal⟩ := quad_principal_exists hp hD
  have dvd : (p : ℤ_[p]) ∣ x.im := by
    have H := principal_imaginary hp x hx principal (by decide : (1 : ℕ) ≠ 0)
    simp only [multiplicity_one_right,pow_one,zero_add] at H
    exact H.1
  refine ⟨x,dvd,?_⟩
  intro L r hL hr
  constructor
  · intro h
    apply square_layers hp _ _ _ x hx _ _ r h
    · rw [← pow_mul]
      exact dvd_pow_self _ (by omega)
    · obtain ⟨u,_,hu⟩ := principal
      intro i
      exact principal_real x ⟨u,hu⟩ _
    · have H := principal_imaginary hp x hx principal (by decide : (1 : ℕ) ≠ 0)
      simp only [multiplicity_one_right,pow_one,zero_add] at H
      obtain ⟨u,hu⟩ := H.1
      have he := H.2
      rw [hu] at he
      obtain ⟨e,he⟩ := he
      exact ⟨u,isUnit_iff_exists_inv.mpr ⟨e,mul_left_cancel₀ (NeZero.ne (p : ℤ_[p]))
        (by rw [← mul_assoc,← he,mul_one])⟩,hu⟩
  · intro h hh
    let v : QuadraticAlgebra ℤ_[p] D 0 := ⟨1,-p⟩
    have hv : IsUnit v.norm := by rw [unit_residue]; simp [v,norm_def]
    have e : x*v = star v := by
      change x * (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) = _
      rw [rel]
      apply QuadraticAlgebra.ext <;> simp [v]
    exact total_exponent hp x v hx hv e principal L r h hL hr hh

end Q473Plus.Surface

