import Q484.Curve.StollRank
import Q484.Geometry.Zariski

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
noncomputable section

def stollDegree {X : Type*} : (X →₀ ℤ) →+ ℤ where
  toFun D := D.sum (fun _ n => n)
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem stoll_effective {X : Type*} (D P : X →₀ ℤ) (hp : stollDegree P = 0)
    (he : ∀ x, 0 ≤ D x + P x) :
    ∃ E : X →₀ ℕ, (∀ x, (E x : ℤ) = D x + P x) ∧
      ∑ x ∈ E.support, E x = (stollDegree D).toNat := by
  classical
  let E := (D + P).mapRange Int.toNat rfl
  have hc (x : X) : (E x : ℤ) = D x + P x := Int.toNat_of_nonneg (he x)
  have hs : E.support = (D + P).support := by
    ext x
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,Finsupp.add_apply]
    have := hc x
    omega
  refine ⟨E,hc,?_⟩
  have h : ((∑ x ∈ E.support, E x : ℕ) : ℤ) = stollDegree D := by
    calc
      _ = stollDegree (D + P) := by
        rw [Nat.cast_sum,hs]
        exact Finset.sum_congr rfl (fun x _ => hc x)
      _ = _ := by rw [map_add,hp,add_zero]
  omega

variable {k : Type} [Field k] (C : Over (Spec (.of k))) [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

/-- In the divisor presentation of a line bundle on a smooth proper curve,
a rational section r of O(D) has local order D(x) + ordₓ(r). The principal
divisor product formula is the arithmetic input. -/
theorem stoll_section_divisor {I : Type*} [Algebra k C.left.functionField]
    (D : Pts →₀ ℤ) (principal : C.left.functionFieldˣ → Pts →₀ ℤ)
    (productFormula : ∀ r, stollDegree (principal r) = 0)
    (s : ((I → k) →ₗ[k] k) →ₗ[k] C.left.functionField)
    (v : Pts → I → k)
    (zero : ∀ l, s l = 0 → ∀ x, l (v x) = 0)
    (regular : ∀ l (r : C.left.functionFieldˣ), s l = r.val →
      ∀ x, 0 ≤ D x + principal r x)
    (evaluate : ∀ l (r : C.left.functionFieldˣ), s l = r.val →
      ∀ x, D x + principal r x = 0 ↔ l (v x) ≠ 0) :
    ∀ l : (I → k) →ₗ[k] k, (∃ x, l (v x) ≠ 0) →
      ∃ E : Pts →₀ ℕ, (∀ x, E x ≠ 0 ↔ l (v x) = 0) ∧
        ∑ x ∈ E.support, E x = (stollDegree D).toNat := by
  rintro l ⟨x,hx⟩
  have hn : s l ≠ 0 := fun h => hx (zero l h x)
  let r := Units.mk0 (s l) hn
  obtain ⟨E,hE,hd⟩ := stoll_effective D (principal r) (productFormula r) (regular l r rfl)
  refine ⟨E,fun y => ?_,hd⟩
  have h : E y = 0 ↔ l (v y) ≠ 0 := by
    rw [← evaluate l r rfl y,← hE]
    simp
  exact (not_congr h).trans not_not

end
end Q484.Curve

