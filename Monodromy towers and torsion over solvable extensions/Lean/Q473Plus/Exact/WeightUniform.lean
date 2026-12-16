import Q473Plus.Exact.RealizationLayers
import Q473.Limit.Derived

namespace Q473Plus.Exact.Words
open Q473Plus.Lie
open scoped commutatorElement
variable {p n r : ℕ} [Fact p.Prime]

/-- Pstrągowski, Math 291Y, Thms. 8.8, 17.10 and Prop. 17.6, together with
González-Sánchez, On p-saturable groups, Cor. 4.7. The map is the ordinary
matrix exponential on the depth-two lattice. Its values elsewhere are unused. -/
def uniformMatrixTheorem (p n : ℕ) [Fact p.Prime]
    (e : Matrix (Fin n) (Fin n) ℤ_[p] → (Matrix (Fin n) (Fin n) ℤ_[p])ˣ) : Prop :=
  ∀ M : Submodule ℤ_[p] (Matrix (Fin n) (Fin n) ℤ_[p]),
    Module.Finite ℤ_[p] M → Module.Free ℤ_[p] M →
    (∀ x ∈ M, ∀ i j, (p : ℤ_[p])^2 ∣ x i j) →
    (∀ x ∈ M, ∀ y ∈ M, matrixBracket ℤ_[p] n x y ∈ scaled (p : ℤ_[p]) 2 M) →
    ∃ U : Subgroup (Matrix (Fin n) (Fin n) ℤ_[p])ˣ, CompactSpace U ∧
      ∀ h, U.subtype '' (closure (Subgroup.derivedSeries U h : Set U)) =
        e '' (layer (matrixBracket ℤ_[p] n) M h : Set _)

theorem weightDepthTwo (hr : 30*n ≤ r) (x : Matrix (Fin n) (Fin n) ℤ_[p])
    (hx : x ∈ weightSL (p : ℤ_[p]) n r) (i j : Fin n) :
    (p : ℤ_[p])^2 ∣ x i j := by
  have hd : 2 ≤ cost r i j := by
    have h := (cost_le r i j _).mp le_rfl
    by_contra! bad
    have := Nat.mul_le_mul_right n (show cost r i j ≤ 1 by omega)
    omega
  exact dvd_trans (pow_dvd_pow _ hd) (hx.2 i j)

theorem weightUniform
    (e : Matrix (Fin n) (Fin n) ℤ_[p] → (Matrix (Fin n) (Fin n) ℤ_[p])ˣ)
    (external : uniformMatrixTheorem p n e) (hn : 3 ≤ n) (odd : Odd n)
    (cop : Nat.Coprime r n) (hr : 30*n ≤ r) :
    ∃ U : Subgroup (Matrix (Fin n) (Fin n) ℤ_[p])ˣ, CompactSpace U ∧
      ∀ h, U.subtype '' closure (Subgroup.derivedSeries U h : Set U) =
        e '' (weightSL (p : ℤ_[p]) n (r*2^h) : Set _) := by
  let M := weightSL (p : ℤ_[p]) n r
  have power : ∀ x ∈ M, ∀ y ∈ M, matrixBracket ℤ_[p] n x y ∈ scaled (p : ℤ_[p]) 2 M := by
    intro x hx y hy
    obtain ⟨z,hz,he⟩ := weight_power (p : ℤ_[p]) (NeZero.ne _) r hr x hx y hy
    refine ⟨_,M.smul_mem ((p : ℤ_[p])^10) hz,?_⟩
    change (p : ℤ_[p])^2 • (p : ℤ_[p])^10 • z = _
    rw [← mul_smul,← pow_add]
    exact he
  obtain ⟨U,hU,h⟩ := external M (by infer_instance) (by infer_instance)
    (weightDepthTwo hr) power
  refine ⟨U,hU,fun k => ?_⟩
  rw [h]
  unfold M
  rw [weight_layers _ _ hn odd cop]

end Q473Plus.Exact.Words
