import Q473Plus.Elliptic.Action
import Q473Plus.Elliptic.Open

noncomputable section
namespace Q473Plus.Elliptic
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem nilpotent_span (L : Submodule ℚ_[p] (Triple ℚ_[p])) (c : ℚ_[p]) (hc : c ≠ 0)
    (mem : ∀ x : Triple ℚ_[p], matrix x * matrix x = 0 →
      ‖x.1‖ ≤ 1 → ‖x.2.1‖ ≤ 1 → ‖x.2.2‖ ≤ 1 → c • x ∈ L) : L = ⊤ := by
  have unscale (x : Triple ℚ_[p]) (hx : c • x ∈ L) : x ∈ L := by
    simpa only [inv_smul_smul₀ hc] using L.smul_mem c⁻¹ hx
  have E : ((0,1,0) : Triple ℚ_[p]) ∈ L := by
    apply unscale
    apply mem <;> simp [matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have F : ((0,0,1) : Triple ℚ_[p]) ∈ L := by
    apply unscale
    apply mem <;> simp [matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have H : ((1,1,-1) : Triple ℚ_[p]) ∈ L := by
    apply unscale
    apply mem <;> simp [matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  apply top_unique
  rintro ⟨a,b,d⟩ _
  have eq : a • ((1,1,-1) : Triple ℚ_[p]) + (b-a) • ((0,1,0) : Triple ℚ_[p]) +
      (d+a) • ((0,0,1) : Triple ℚ_[p]) = (a,b,d) := by ext <;> simp
  rw [← eq]
  exact L.add_mem (L.add_mem (L.smul_mem _ H) (L.smul_mem _ E)) (L.smul_mem _ F)

variable {G : Type*} [Group G]

theorem fullLogSpan (B D : ℕ → Subgroup G) (e n : ℕ) (hn : 0 < n)
    (start : B n ≤ D 0)
    (lombardo : ∀ k, 0 < k → B (2*k + 2*e) ≤ ⁅B k,B k⁆)
    (derived : ∀ j, ⁅D j,D j⁆ ≤ D (j+1))
    (ρ : G → Matrix (Fin 2) (Fin 2) ℚ_[p]) (log : G → Triple ℚ_[p])
    (principal : ∀ k : ℕ, 0 < k → ∀ x : Triple ℚ_[p], matrix x * matrix x = 0 →
      ‖x.1‖ ≤ 1 → ‖x.2.1‖ ≤ 1 → ‖x.2.2‖ ≤ 1 →
      ∃ g ∈ B k, ρ g = 1 + (p : ℚ_[p])^k • matrix x)
    (truncation : ∀ g (k : ℕ), 0 < k → ∀ x : Triple ℚ_[p], matrix x * matrix x = 0 →
      ρ g = 1 + (p : ℚ_[p])^k • matrix x → log g = (p : ℚ_[p])^k • x)
    (j : ℕ) :
    Submodule.span ℚ_[p] (Submodule.span ℤ_[p] (log '' (D j : Set G)) :
      Set (Triple ℚ_[p])) = ⊤ := by
  obtain ⟨k,hk,h⟩ := derivedCongruence B D e n hn start lombardo derived j
  apply nilpotent_span _ ((p : ℚ_[p])^k)
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero))
  intro x hx ha hb hc
  obtain ⟨g,hg,eq⟩ := principal k hk x hx ha hb hc
  exact Submodule.subset_span (Submodule.subset_span ⟨g,h hg,truncation g k hk x hx eq⟩)

end Q473Plus.Elliptic
