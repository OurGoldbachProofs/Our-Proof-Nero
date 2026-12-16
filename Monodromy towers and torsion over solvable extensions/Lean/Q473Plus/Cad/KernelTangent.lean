import Q473Plus.Cad.ModuloCenter
import Q473Plus.Cad.ActualFactors

open Filter Topology LieAlgebra

namespace Q473Plus.Cad

variable {k A G L V : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [Algebra ℚ A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [LieRing V] [LieAlgebra k V] [IsSemisimple k V]

theorem kernel_tangent_le (ρ : G →* Aˣ) (H N : Subgroup G)
    (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L) (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore k ρ H)
    (hspan : Submodule.span k (Set.range f) = curveSpace k ρ ⊤)
    (hf : ∀ g ∈ N, ∀ y ∈ retainedSum D, (ρ g : A) * f y = f y * (ρ g : A))
    (u : V →ₗ[k] A) (hu : LinearMap.range u = curveSpace k ρ ⊤)
    (hb : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x) :
    curveSpace k ρ N ≤ tangentCore k ρ H := by
  have hi := tangentCore_ideal ρ H (curveSpace k ρ H) (fun _ => Iff.rfl)
  have ht (x : V) : u x ∈ curveSpace k ρ ⊤ := by rw [← hu]; exact ⟨x, rfl⟩
  let J : LieIdeal k V :=
    { (tangentCore k ρ H).comap u with
      lie_mem := by
        intro x y hy
        change u ⁅x,y⁆ ∈ tangentCore k ρ H
        rw [hb]
        exact hi.2 _ _ (ht x) hy }
  intro X hX
  obtain ⟨c, hc, cc, mc, dc⟩ := (show groupTangent k ρ N X from hX)
  have htop : X ∈ curveSpace k ρ ⊤ :=
    ⟨c, hc, cc, Eventually.of_forall (fun _ => Subgroup.mem_top _), dc⟩
  have hzero (y : L) (hy : y ∈ retainedSum D) : X * f y = f y * X := by
    have he : (fun t => (ρ (c t) : A) * f y) =ᶠ[𝓝 (0 : k)]
        (fun t => f y * (ρ (c t) : A)) := mc.mono fun t h => hf _ h y hy
    exact ((dc.mul_const (f y)).congr_of_eventuallyEq he.symm).unique (dc.const_mul (f y))
  have hcomm (Y : A) (hY : Y ∈ curveSpace k ρ ⊤) : X * Y - Y * X ∈ tangentCore k ρ H := by
    rw [← hspan] at hY
    induction hY using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      have hh : y ∈ retainedSum D ⊔ D := by rw [retained_sup]; exact LieSubmodule.mem_top _
      obtain ⟨a, ha, b, hb', rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hh
      rw [map_add, mul_add, add_mul, hzero a ha, add_sub_add_left_eq_sub]
      exact hi.2 _ _ htop ((hd b).1 hb')
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact (tangentCore k ρ H).add_mem hx hy
    | smul c y _ hy =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact (tangentCore k ρ H).smul_mem c hy
  rw [← hu] at htop
  obtain ⟨v, rfl⟩ := htop
  change v ∈ J
  apply central_modulo J v
  intro w
  change u ⁅v,w⁆ ∈ tangentCore k ρ H
  rw [hb]
  exact hcomm _ (ht w)

end Q473Plus.Cad
