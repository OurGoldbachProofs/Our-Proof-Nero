import Q473Plus.SinglePrime
import Q473.DepthBridge.GeometricQuotient

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge
variable {K : Type} [Field K] [NumberField K] {A B : AbelianVariety K}

noncomputable def solvableMap (f : GroundMap A B) : SolTorsion A →+ SolTorsion B where
  toFun x := ⟨f.pts x.val, by
    refine ⟨fun σ hσ => ?_,?_⟩
    · exact (f.equivariant σ x.val).symm.trans (congrArg f.pts (x.property.1 σ hσ))
    · obtain ⟨n,hn,hx⟩ := x.property.2
      exact ⟨n,hn,by rw [← map_nsmul,hx,map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero f.pts)
  map_add' x y := Subtype.ext (map_add f.pts x.val y.val)

theorem away_of_quotient {p : ℕ} [Fact p.Prime]
    (f : GroundMap A B) (u : GroundMap B A) (sur : Function.Surjective f.pts)
    (comp : ∀ x, u.pts (f.pts x) = p • x)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0) :
    ∀ l : ℕ, l.Prime → l ≠ p → ∀ y : SolTorsion B, l • y = 0 → y = 0 := by
  intro l hl ne y hy
  have h := away l hl ne (solvableMap u y) (by rw [← map_nsmul,hy,map_zero])
  have hp : p • y = 0 := by
    have e : f.pts (u.pts y.val) = p • y.val := by
      obtain ⟨x,hx⟩ := sur y.val
      rw [← hx,comp,map_nsmul]
    exact Subtype.ext (e.symm.trans (congrArg f.pts
      (congrArg (fun z : SolTorsion A => z.val) h) |>.trans (map_zero f.pts)))
  have one : addOrderOf y ∣ 1 := by
    have gcd : l.gcd p = 1 := (Nat.coprime_primes hl (Fact.out : p.Prime)).mpr ne
    rw [← gcd]
    exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hy) (addOrderOf_dvd_of_nsmul_eq_zero hp)
  simpa [Nat.eq_one_of_dvd_one one] using addOrderOf_nsmul_eq_zero y

end Q473Plus

