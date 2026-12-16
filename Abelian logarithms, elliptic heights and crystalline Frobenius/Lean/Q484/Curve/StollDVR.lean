import Q484.Curve.StollDivisor

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
noncomputable section
variable {k : Type} [Field k] (C : Over (Spec (.of k))) [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

abbrev stollStalk (x : Pts) := C.left.presheaf.stalk (pointSupport C x)

set_option maxHeartbeats 800000 in
theorem stoll_dvr_divisor {I : Type*} [Algebra k F]

    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (res : ∀ x : Pts, stollStalk C x →+* k) (param : ∀ x, res x (π x) = 0)
    (D : Pts →₀ ℤ) (principal : Fˣ → Pts →₀ ℤ)
    (productFormula : ∀ r, stollDegree (principal r) = 0)
    (mul : ∀ a b, principal (a * b) = principal a + principal b)
    (normalized : ∀ x (u : (stollStalk C x)ˣ) (n : ℕ) (r : Fˣ),
      r.val = algebraMap (stollStalk C x) F (u.val * π x ^ n) → principal r x = n)
    (frame : Pts → Fˣ) (localEq : ∀ x, principal (frame x) x = D x)
    (s : ((I → k) →ₗ[k] k) →ₗ[k] F) (v : Pts → I → k)
    (germ : ∀ x : Pts, ((I → k) →ₗ[k] k) → stollStalk C x)
    (glue : ∀ x l, algebraMap (stollStalk C x) F (germ x l) = (frame x).val * s l)
    (value : ∀ x l, res x (germ x l) = l (v x)) :
    ∀ l : (I → k) →ₗ[k] k, (∃ x, l (v x) ≠ 0) →
      ∃ E : Pts →₀ ℕ, (∀ x, E x ≠ 0 ↔ l (v x) = 0) ∧
        ∑ x ∈ E.support, E x = (stollDegree D).toNat := by
  have ord (l) (r : Fˣ) (h : s l = r.val) (x : Pts) :
      0 ≤ D x + principal r x ∧ (D x + principal r x = 0 ↔ l (v x) ≠ 0) := by
    have hn : germ x l ≠ 0 := by
      intro hz
      have hh := glue x l
      rw [hz,map_zero,h] at hh
      exact (mul_ne_zero (frame x).ne_zero r.ne_zero) hh.symm
    obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn (irr x)
    have he := normalized x u n (frame x * r) (by rw [← hu,glue,h]; rfl)
    rw [mul,Finsupp.add_apply,localEq] at he
    rw [he,← value,hu,map_mul,map_pow,param]
    cases n with
    | zero => simp [(u.isUnit.map (res x)).ne_zero]
    | succ n => simp; omega
  refine stoll_section_divisor C D principal productFormula s v ?_
    (fun l r h x => (ord l r h x).1) (fun l r h x => (ord l r h x).2)
  intro l h x
  have hz : germ x l = 0 := by
    apply IsFractionRing.injective (stollStalk C x) F
    rw [glue,h,mul_zero,map_zero]
  rw [← value,hz,map_zero]

end
end Q484.Curve

