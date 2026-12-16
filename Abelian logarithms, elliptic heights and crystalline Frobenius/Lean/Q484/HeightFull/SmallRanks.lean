import Q484.HeightFull.Projection

namespace Q484.Height

variable {p : ℕ} [Fact p.Prime] {I T Y : Type*}
  [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Y] [Module ℤ_[p] Y]

theorem kernel_rank_zero [IsEmpty I]
    (φ : ((I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (ht : Function.Injective (fun t : T => φ (0,t))) :
    Subsingleton (LinearMap.ker φ) := by
  constructor
  rintro ⟨⟨x,t⟩,hx⟩ ⟨⟨y,s⟩,hy⟩
  have ex : x = 0 := Subsingleton.elim _ _
  have ey : y = 0 := Subsingleton.elim _ _
  subst x
  subst y
  apply Subtype.ext
  exact Prod.ext rfl (ht ((LinearMap.mem_ker.mp hx).trans (LinearMap.mem_ker.mp hy).symm))

theorem kernel_rank_one [Fintype I] [IsEmpty I]
    (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (q : Option I → ℚ_[p]) (a : ℕ)
    (ht : Function.Injective (fun t : T => φ (0,t)))
    (hk : ∀ y, log y = 0 → (p : ℤ_[p]) ^ a • y = 0)
    (hq : ∀ x t, log (φ (x,t)) = ∑ i, q i * algebraMap ℤ_[p] ℚ_[p] (x i))
    (hn : q none ≠ 0) :
    Subsingleton (LinearMap.ker φ) := by
  constructor
  intro x y
  exact (kernelTail_full φ log q a ht hk hq hn).1 (Subsingleton.elim _ _)

end Q484.Height
