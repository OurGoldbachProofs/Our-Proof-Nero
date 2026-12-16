import Mathlib

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

variable {L : Type*} [Field L] (B : ValuationSubring L)

private theorem trace_inverse_small (z : L) (hz : z ∉ B) :
    ∃ a : B, B.toSubring.subtype a = z⁻¹ ∧ residue B a = 0 := by
  have nz : z ≠ 0 := by intro e; exact hz (e.symm ▸ B.zero_mem)
  let a : B := ⟨z⁻¹,(B.mem_or_inv_mem z).resolve_left hz⟩
  refine ⟨a,rfl,Ideal.Quotient.eq_zero_iff_mem.mpr ?_⟩
  change ¬ IsUnit a
  rintro ⟨u,hu⟩
  have e := congrArg B.toSubring.subtype u.val_inv
  rw [hu,map_mul,map_one] at e
  change z⁻¹ * ((↑(u⁻¹) : B) : L) = 1 at e
  have eq := congrArg (fun w : L => z * w) e
  simp only [← mul_assoc, mul_inv_cancel₀ nz, one_mul, mul_one] at eq
  exact hz (eq ▸ (↑(u⁻¹) : B).property)

theorem trace_residue_ratios (E : WeierstrassCurve B) (x y : L)
    (h : (E.map B.toSubring.subtype).toAffine.Nonsingular x y)
    (hn : ¬ ∃ a b : B, B.toSubring.subtype a = x ∧ B.toSubring.subtype b = y) :
    x ∉ B ∧ y ∉ B ∧ ∃ u v : B, B.toSubring.subtype u = x/y ∧
      B.toSubring.subtype v = y⁻¹ ∧ residue B u = 0 ∧ residue B v = 0 := by
  have e := h.1
  rw [equation_iff] at e
  change y^2 + (E.a₁ : L)*x*y + (E.a₃ : L)*y =
    x^3 + (E.a₂ : L)*x^2 + (E.a₄ : L)*x + (E.a₆ : L) at e
  have hx : x ∉ B := by
    intro mx
    let a : B := ⟨x,mx⟩
    have hy : y ∉ B := fun my => hn ⟨a,⟨y,my⟩,rfl,rfl⟩
    have ny : y ≠ 0 := by intro ey; subst y; exact hy B.zero_mem
    let b : B := ⟨y⁻¹,(B.mem_or_inv_mem y).resolve_left hy⟩
    let t : B := (a^3 + E.a₂*a^2 + E.a₄*a + E.a₆)*b - E.a₁*a - E.a₃
    apply hy
    have et : (t : L) = y := by
      change (x^3 + (E.a₂ : L)*x^2 + (E.a₄ : L)*x + (E.a₆ : L))*y⁻¹ -
        (E.a₁ : L)*x - (E.a₃ : L) = y
      field_simp
      linear_combination -e
    exact et ▸ t.property
  have nx : x ≠ 0 := by intro ex; subst x; exact hx B.zero_mem
  let c : B := ⟨x⁻¹,(B.mem_or_inv_mem x).resolve_left hx⟩
  have ht : y/x ∉ B := by
    intro mt
    let t : B := ⟨y/x,mt⟩
    let d : B := t^2 + E.a₁*t + E.a₃*t*c - E.a₂ - E.a₄*c - E.a₆*c^2
    apply hx
    have ed : (d : L) = x := by
      change (y/x)^2 + (E.a₁ : L)*(y/x) + (E.a₃ : L)*(y/x)*x⁻¹ -
        (E.a₂ : L) - (E.a₄ : L)*x⁻¹ - (E.a₆ : L)*(x⁻¹)^2 = x
      field_simp
      linear_combination e
    exact ed ▸ d.property
  have hy : y ∉ B := by
    intro my
    apply ht
    rw [div_eq_mul_inv]
    exact ((⟨y,my⟩ : B) * c).property
  obtain ⟨u,hu,eu⟩ := trace_inverse_small B _ ht
  obtain ⟨v,hv,ev⟩ := trace_inverse_small B _ hy
  rw [inv_div] at hu
  exact ⟨hx,hy,u,v,hu,hv,eu,ev⟩

end Q484.Crystal
