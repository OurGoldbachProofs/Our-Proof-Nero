import Q473Plus.Exact.DynkinSum

namespace Q473Plus.Exact
open Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A I : Type*} [NormedAddCommGroup A]
    [NormedSpace ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [CompleteSpace A] [NonarchimedeanAddGroup A]

theorem dynkinTail (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A) (fg : P.FG)
    (power : ∀ x ∈ P, ∀ y ∈ P, B x y ∈ scaled (p : ℤ_[p]) 12 P)
    (x y : A) (hx : x ∈ P) (hy : y ∈ P)
    (f : I → A) (j : I → ℕ) (finite : ∀ n, (j ⁻¹' {n}).Finite)
    (terms : let L := Submodule.span ℤ_[p] ({x,y} : Set A)
      ∀ i, ∃ u ∈ L, ∃ v ∈ L, ∃ zs : List A, (∀ z ∈ zs, z ∈ L) ∧
      ∃ (m : List ℕ) (k d : ℕ), m.sum = j i ∧ zs.length + 2 = j i ∧ 0 < k ∧
        k ≤ j i ∧ 3 ≤ j i ∧ d = j i*k*(m.map Nat.factorial).prod ∧
        (d : ℤ_[p]) • f i = nested B u v zs) :
    HasSum f (∑' i, f i) ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i) := by
  have sub : Submodule.span ℤ_[p] ({x,y} : Set A) ≤ P := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · rw [Set.mem_singleton_iff.mp hz]
      exact hy
  constructor
  · apply Summable.hasSum
    apply dynkinSummable B jac P fg power f j finite
    intro i
    obtain ⟨u,hu,v,hv,zs,hz,h⟩ := terms i
    exact ⟨u,sub hu,v,sub hv,zs,fun z hmem => sub (hz z hmem),h⟩
  · intro i
    obtain ⟨u,hu,v,hv,zs,hz,m,k,d,hm,hl,hk,hkj,hj,hd,ht⟩ := terms i
    exact ⟨u,hu,v,hv,zs,hz,m,j i,k,d,hm,hl,hk,hkj,hj,hd,by simpa using ht⟩

end Q473Plus.Exact
