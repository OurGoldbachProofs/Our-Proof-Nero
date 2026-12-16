import Q473Plus.Exact.MatrixGenerated
import Q473Plus.Exact.ExponentialCompact

namespace Q473Plus.Exact
open NormedSpace Q473Plus.Cad Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A V : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A] [TotallyDisconnectedSpace Aˣ]
    [AddCommGroup V] [Module ℤ_[p] V]

theorem embeddedChart {I : Type*} (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ι : V →ₗ[ℤ_[p]] A) (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B (ι x) (ι y) = ι (b x y))
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A)
    (small : ∀ x ∈ P, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ P, matrixLog hr (exp x) = x)
    (series : ∀ x ∈ P, ∀ y ∈ P, ∃ (w t : A) (f : I → A),
      exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = B x y ∧
      HasSum f (w-t) ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (M : Submodule ℤ_[p] V) (fg : M.FG)
    (power : ∀ x ∈ M, ∀ y ∈ M, b x y ∈ scaled (p : ℤ_[p]) 12 M)
    (H : Subgroup Aˣ) (closed : IsClosed (H : Set Aˣ))
    (right : ∀ g ∈ H, exp (matrixLog hr g.val) = g.val)
    (bound : ∀ g ∈ H, matrixLog hr g.val ∈ P)
    (span : Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) '' (H : Set Aˣ)) = M.map ι) :
    ∀ g : Aˣ, g ∈ H ↔ ∃ x ∈ M, exp (ι x) = g.val := by
  have le : M.map ι ≤ P := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact bound g hg
  have pow : ∀ x ∈ M.map ι, ∀ y ∈ M.map ι, B x y ∈ scaled (p : ℤ_[p]) 12 (M.map ι) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := power x hx y hy
    change (p : ℤ_[p])^12 • z = b x y at e
    refine ⟨ι z,⟨z,hz,rfl⟩,?_⟩
    change (p : ℤ_[p])^12 • ι z = B (ι x) (ι y)
    rw [br,← e,map_smul]
  have mem := matrixGenerated (I := I) hr (M.map ι) (fg.map ι)
    (fun x hx => small x (le hx)) (fun x hx => left x (le hx)) B jac pow
    (by
      intro x hx y hy
      obtain ⟨w,t,f,he,ht,hs,hf⟩ := series x (le hx) y (le hy)
      have sub : Submodule.span ℤ_[p] {x,y} ≤ M.map ι := by
        apply Submodule.span_le.mpr
        intro a ha
        rcases (Set.mem_insert_iff.mp ha) with rfl | h
        · exact hx
        · rw [Set.mem_singleton_iff] at h
          exact h.symm ▸ hy
      refine ⟨w,t,f,he,ht,hs,fun i => ?_⟩
      obtain ⟨a,ha,c,hc,zs,hzs,tail⟩ := hf i
      exact ⟨a,sub ha,c,sub hc,zs,fun z hz => sub (hzs z hz),tail⟩)
    (exponentialCompact _ (fg.map ι) (fun x hx => small x (le hx))) H closed right span
  intro g
  rw [mem]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact ⟨x,hx,he⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨_,⟨x,hx,rfl⟩,he⟩

end Q473Plus.Exact
